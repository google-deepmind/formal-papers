module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Bases

import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Normed.Module.Bases.Basic

/-!
# Biorthogonal, Minimal, Markushevich, and Auerbach Systems

This module develops the foundational linear-algebraic and Banach-analytic theory of biorthogonal
systems, bounded biorthogonal systems, Auerbach systems, minimal families, fundamental families,
total dual families, Markushevich bases, and half-biorthogonal systems over arbitrary index types.

Over any semiring $R$ and $R$-module $M$, an algebraic biorthogonal system $(x_i, f_i)$ forces
linear independence of $(x_i)$ (and of $(f_i)$ over a commutative semiring), and over a nontrivial
semiring forces all vectors and functionals to be nonzero and injectively indexed. Over a
nontrivially normed field $\mathbb{k}$, continuous biorthogonality yields quantitative lower bounds
$1 \le \lVert f_i \rVert \lVert x_i \rVert$ and $1 \le \lVert f_i \rVert \lVert x_i - x_j \rVert$
($i \ne j$), discrete induced topology on $\{x_i : i \in \iota\}$, countability of $\iota$ in every
separable seminormed space, and $1$-separation of linearly ordered half-biorthogonal families
bounded in dual norm by $1$. Over $\mathbb{R}$ or $\mathbb{C}$, the analytic Hahn--Banach theorem
on quotient spaces identifies minimal families with primal parts of continuous biorthogonal systems
achieving exact reciprocal-distance dual norms $\lVert f_i \rVert = \mathrm{dist}(x_i,
\mathrm{span}\{x_j : j \ne i\})^{-1}$, and the countable pigeonhole principle extracts an
uncountable unit-vector bounded biorthogonal subsystem from every uncountable biorthogonal system.
Generalized Schauder bases and real orthonormal families provide canonical Markushevich and
Auerbach bridges, paired with nontrivial positive and negative witnesses on $\mathbb{R}^2$.

## Main declarations

- `Module.IsBiorthogonal`, `Module.IsHalfBiorthogonal`,
  `Module.IsBiorthogonal.linearIndependent_left`,
  `Module.IsBiorthogonal.linearIndependent_right`,
  `Module.IsBiorthogonal.linearIndependent_right_op`
- `NormedSpace.IsBiorthogonal`, `NormedSpace.IsBoundedBiorthogonal`, `NormedSpace.IsAuerbach`,
  `NormedSpace.IsMinimalFamily`, `NormedSpace.IsFundamental`, `NormedSpace.IsTotalDual`,
  `NormedSpace.IsMarkushevichBasis`, `NormedSpace.IsHalfBiorthogonal`
- `NormedSpace.IsBiorthogonal.one_le_norm_mul_norm_sub`,
  `NormedSpace.IsBiorthogonal.inv_le_norm_sub_of_norm_le`,
  `NormedSpace.IsAuerbach.one_le_norm_sub`,
  `NormedSpace.IsHalfBiorthogonal.one_le_norm_sub_of_norm_le_one`
- `NormedSpace.IsBiorthogonal.isMinimalFamily`,
  `NormedSpace.IsMinimalFamily.infDist_span_pos`,
  `NormedSpace.IsMinimalFamily.exists_isBiorthogonal_norm_eq`,
  `NormedSpace.exists_isBiorthogonal_iff_isMinimalFamily`
- `NormedSpace.IsBiorthogonal.discreteTopology_range`,
  `NormedSpace.IsBiorthogonal.countable_of_separableSpace`,
  `NormedSpace.IsBiorthogonal.not_separableSpace_of_uncountable`,
  `NormedSpace.IsBiorthogonal.exists_uncountable_unit_isBoundedBiorthogonal`
- `GeneralSchauderBasis.isBiorthogonal`, `GeneralSchauderBasis.isMarkushevichBasis`,
  `Orthonormal.isAuerbach_innerSL`, `OrthonormalBasis.isMarkushevichBasis_innerSL`
-/

public section

open Filter Set Topology

/-! ### Algebraic biorthogonality over semirings -/

namespace Module

section Semiring

variable {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An indexed pair of vectors `x : ι → M` and algebraic linear forms `f : ι → Module.Dual R M` is
**biorthogonal** if `f i (x i) = 1` for every `i` and `f i (x j) = 0` whenever `i ≠ j`. -/
def IsBiorthogonal (x : ι → M) (f : ι → Module.Dual R M) : Prop :=
  (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → f i (x j) = 0

theorem isBiorthogonal_def (x : ι → M) (f : ι → Module.Dual R M) :
    IsBiorthogonal x f = ((∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → f i (x j) = 0) := by rfl

@[simp, grind =] theorem isBiorthogonal_iff {x : ι → M} {f : ι → Module.Dual R M} :
    IsBiorthogonal x f ↔ (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → f i (x j) = 0 := by rfl

/-- Diagonal evaluation `f i (x i) = 1` of an algebraic biorthogonal pair. -/
theorem IsBiorthogonal.apply_same {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) (i : ι) : f i (x i) = 1 := h.1 i

/-- Off-diagonal vanishing `f i (x j) = 0` (`i ≠ j`) of an algebraic biorthogonal pair. -/
theorem IsBiorthogonal.apply_ne {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) {i j : ι} (hij : i ≠ j) : f i (x j) = 0 := h.2 i j hij

/-- Kronecker-delta evaluation of an algebraic biorthogonal pair under decidable index equality. -/
theorem IsBiorthogonal.apply_eq_ite [DecidableEq ι] {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) (i j : ι) : f i (x j) = if i = j then 1 else 0 := by
  split_ifs with hij
  · exact hij ▸ h.apply_same i
  · exact h.apply_ne hij

/-- Pulling back an algebraic biorthogonal system along an injection preserves biorthogonality. -/
theorem IsBiorthogonal.comp_injective {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) {g : κ → ι} (hg : Function.Injective g) :
    IsBiorthogonal (x ∘ g) (f ∘ g) :=
  ⟨fun k ↦ h.apply_same (g k), fun _ _ hk ↦ h.apply_ne (hg.ne hk)⟩

private lemma eval_linearCombination_left {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) (a : ι →₀ R) (i : ι) :
    f i (Finsupp.linearCombination R x a) = a i := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  have hsum : ∑ j ∈ a.support, f i (a j • x j) =
      ∑ j ∈ a.support, if i = j then a j else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, h.apply_eq_ite, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hsum, Finset.sum_ite_eq]
  by_cases hi : i ∈ a.support <;> simp [hi, Finsupp.notMem_support_iff.mp]

/-- The primal vectors of an algebraic biorthogonal system over any semiring are linearly
independent. -/
theorem IsBiorthogonal.linearIndependent_left {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) : LinearIndependent R x := fun a b hab ↦ by
  ext i
  rw [← eval_linearCombination_left h a i, ← eval_linearCombination_left h b i, hab]

private lemma eval_linearCombination_right_op {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) (a : ι →₀ Rᵐᵒᵖ) (j : ι) :
    (Finsupp.linearCombination Rᵐᵒᵖ f a) (x j) = (a j).unop := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  have hsum : ∑ i ∈ a.support, (a i • f i) (x j) =
      ∑ i ∈ a.support, if i = j then (a i).unop else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.smul_apply, h.apply_eq_ite, MulOpposite.smul_eq_mul_unop,
        ite_mul, one_mul, zero_mul]
  rw [hsum, Finset.sum_ite_eq']
  by_cases hj : j ∈ a.support <;> simp [hj, Finsupp.notMem_support_iff.mp]

/-- Over any (possibly noncommutative) semiring `R`, the dual linear forms of an algebraic
biorthogonal system are right-`R`-linearly independent (`LinearIndependent Rᵐᵒᵖ f`). -/
theorem IsBiorthogonal.linearIndependent_right_op {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) : LinearIndependent Rᵐᵒᵖ f := fun a b hab ↦ by
  ext j
  apply MulOpposite.unop_injective
  rw [← eval_linearCombination_right_op h a j, ← eval_linearCombination_right_op h b j, hab]

end Semiring

section HalfBiorthogonalModule

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- An indexed pair `(x, f)` in `M × Module.Dual R M` over a type equipped with `<` is
algebraically **half-biorthogonal** (lower-triangular) if `f i (x i) = 1` for every `i` and
`f i (x j) = 0` whenever `j < i`. -/
def IsHalfBiorthogonal [LT ι] (x : ι → M) (f : ι → Module.Dual R M) : Prop :=
  (∀ i, f i (x i) = 1) ∧ ∀ i j, j < i → f i (x j) = 0

theorem isHalfBiorthogonal_def [LT ι] (x : ι → M) (f : ι → Module.Dual R M) :
    IsHalfBiorthogonal x f = ((∀ i, f i (x i) = 1) ∧ ∀ i j, j < i → f i (x j) = 0) := by rfl

@[simp, grind =]
theorem isHalfBiorthogonal_iff [LT ι] {x : ι → M} {f : ι → Module.Dual R M} :
    IsHalfBiorthogonal x f ↔ (∀ i, f i (x i) = 1) ∧ ∀ i j, j < i → f i (x j) = 0 := by rfl

/-- Every algebraic biorthogonal system over a preordered index type is half-biorthogonal. -/
theorem IsBiorthogonal.isHalfBiorthogonal [Preorder ι] {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) : IsHalfBiorthogonal x f :=
  ⟨h.apply_same, fun _ _ hji ↦ h.apply_ne hji.ne'⟩

end HalfBiorthogonalModule

section CommSemiring

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
private lemma eval_linearCombination_right {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) (a : ι →₀ R) (j : ι) :
    (Finsupp.linearCombination R f a) (x j) = a j := by
  classical
  rw [Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  have hsum : ∑ i ∈ a.support, (a i • f i) (x j) =
      ∑ i ∈ a.support, if i = j then a i else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [LinearMap.smul_apply, h.apply_eq_ite, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [hsum, Finset.sum_ite_eq']
  by_cases hj : j ∈ a.support <;> simp [hj, Finsupp.notMem_support_iff.mp]

/-- The dual linear forms of an algebraic biorthogonal system over any commutative semiring are
linearly independent. -/
theorem IsBiorthogonal.linearIndependent_right {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) : LinearIndependent R f := fun a b hab ↦ by
  ext j
  rw [← eval_linearCombination_right h a j, ← eval_linearCombination_right h b j, hab]

end CommSemiring

section NontrivialSemiring

variable {R M ι : Type*} [Semiring R] [Nontrivial R] [AddCommMonoid M] [Module R M]

/-- Over a nontrivial semiring, every primal vector in an algebraic biorthogonal system is
nonzero. -/
theorem IsBiorthogonal.ne_zero_left {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) (i : ι) : x i ≠ 0 := fun hx ↦
  one_ne_zero (by rw [← h.apply_same i, hx, map_zero])

/-- Over a nontrivial semiring, every dual functional in an algebraic biorthogonal system is
nonzero. -/
theorem IsBiorthogonal.ne_zero_right {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) (i : ι) : f i ≠ 0 := fun hf ↦
  one_ne_zero (by rw [← h.apply_same i, hf, LinearMap.zero_apply])

/-- Over a nontrivial semiring, the primal map `x : ι → M` of an algebraic biorthogonal system is
injective. -/
theorem IsBiorthogonal.injective_left {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) : Function.Injective x := fun i j hij ↦ by
  by_contra hne
  exact one_ne_zero (by rw [← h.apply_same i, hij, h.apply_ne hne])

/-- Over a nontrivial semiring, the dual map `f : ι → Module.Dual R M` of an algebraic biorthogonal
system is injective. -/
theorem IsBiorthogonal.injective_right {x : ι → M} {f : ι → Module.Dual R M}
    (h : IsBiorthogonal x f) : Function.Injective f := fun i j hij ↦ by
  by_contra hne
  exact one_ne_zero (by rw [← h.apply_same i, hij, h.apply_ne (Ne.symm hne)])

end NontrivialSemiring

end Module

/-! ### Normed biorthogonal, Auerbach, minimal, Markushevich, and half-biorthogonal systems -/

namespace NormedSpace

section ExplicitFieldDefs

variable (𝕜 : Type*) {E ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- An indexed family `x : ι → E` in a seminormed `𝕜`-space is **minimal** (topologically free) if
no `x i` lies in the closure of the `𝕜`-linear span of `{x j : j ≠ i}`. -/
def IsMinimalFamily (x : ι → E) : Prop :=
  ∀ i, x i ∉ (Submodule.span 𝕜 (x '' {i}ᶜ)).topologicalClosure

theorem isMinimalFamily_def (x : ι → E) :
    IsMinimalFamily 𝕜 x = ∀ i, x i ∉ (Submodule.span 𝕜 (x '' {i}ᶜ)).topologicalClosure := by rfl

/-- An indexed family `x : ι → E` in a seminormed `𝕜`-space is **fundamental** (complete /
topologically spanning) if the `𝕜`-linear span of its range is dense in `E`. -/
def IsFundamental (x : ι → E) : Prop :=
  (Submodule.span 𝕜 (Set.range x)).topologicalClosure = ⊤

theorem isFundamental_def (x : ι → E) :
    IsFundamental 𝕜 x = ((Submodule.span 𝕜 (Set.range x)).topologicalClosure = ⊤) := by rfl

end ExplicitFieldDefs

section Seminormed

variable {𝕜 E ι κ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

@[simp, grind =]
theorem isMinimalFamily_iff {x : ι → E} :
    IsMinimalFamily 𝕜 x ↔ ∀ i, x i ∉ (Submodule.span 𝕜 (x '' {i}ᶜ)).topologicalClosure := by rfl

@[simp, grind =] theorem isFundamental_iff {x : ι → E} :
    IsFundamental 𝕜 x ↔ (Submodule.span 𝕜 (Set.range x)).topologicalClosure = ⊤ := by rfl

/-- Continuous **biorthogonality** of a vector family `x : ι → E` and a continuous dual family
`f : ι → StrongDual 𝕜 E`, requiring `f i (x i) = 1` and `f i (x j) = 0` for `i ≠ j`. -/
def IsBiorthogonal (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → f i (x j) = 0

theorem isBiorthogonal_def (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsBiorthogonal x f = ((∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → f i (x j) = 0) := by rfl

@[simp, grind =] theorem isBiorthogonal_iff {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsBiorthogonal x f ↔ (∀ i, f i (x i) = 1) ∧ ∀ i j, i ≠ j → f i (x j) = 0 := by rfl

/-- Forgetting continuity of the dual functionals sends a continuous biorthogonal system to an
algebraic `Module.IsBiorthogonal` system. -/
theorem IsBiorthogonal.toModule {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) : Module.IsBiorthogonal x (fun i ↦ (f i : E →ₗ[𝕜] 𝕜)) := h

/-- Diagonal evaluation `f i (x i) = 1` of a continuous biorthogonal system. -/
theorem IsBiorthogonal.apply_same {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) (i : ι) : f i (x i) = 1 := h.1 i

/-- Off-diagonal vanishing `f i (x j) = 0` (`i ≠ j`) of a continuous biorthogonal system. -/
theorem IsBiorthogonal.apply_ne {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) {i j : ι} (hij : i ≠ j) : f i (x j) = 0 := h.2 i j hij

/-- Kronecker-delta evaluation of a continuous biorthogonal system under decidable index
equality. -/
theorem IsBiorthogonal.apply_eq_ite [DecidableEq ι] {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) (i j : ι) :
    f i (x j) = if i = j then 1 else 0 := h.toModule.apply_eq_ite i j

/-- Pulling back a continuous biorthogonal system along an injection preserves biorthogonality. -/
theorem IsBiorthogonal.comp_injective {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) {g : κ → ι} (hg : Function.Injective g) :
    IsBiorthogonal (x ∘ g) (f ∘ g) :=
  ⟨fun k ↦ h.apply_same (g k), fun _ _ hk ↦ h.apply_ne (hg.ne hk)⟩

/-- Restricting a continuous biorthogonal system to a subset `J : Set ι` yields a continuous
biorthogonal system indexed by `J`. -/
theorem IsBiorthogonal.subtype_restrict {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) (J : Set ι) :
    IsBiorthogonal (fun i : J ↦ x i.val) (fun i : J ↦ f i.val) :=
  h.comp_injective Subtype.val_injective

/-- Rescaling `x i` by `(c i)⁻¹` and `f i` by `c i` for nonzero scalars `c i : 𝕜` preserves
continuous biorthogonality. -/
theorem IsBiorthogonal.smul_inv_left_smul_right {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) {c : ι → 𝕜} (hc : ∀ i, c i ≠ 0) :
    IsBiorthogonal (fun i ↦ (c i)⁻¹ • x i) (fun i ↦ c i • f i) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [smul_apply, map_smul, h.apply_same i, smul_eq_mul, smul_eq_mul, mul_one,
      mul_inv_cancel₀ (hc i)]
  · rw [smul_apply, map_smul, h.apply_ne hij, smul_zero, smul_zero]

/-- Operator-norm lower bound `1 ≤ ‖f i‖ * ‖x i‖` for any index of a continuous biorthogonal
system. -/
theorem IsBiorthogonal.one_le_norm_mul_norm {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) (i : ι) : 1 ≤ ‖f i‖ * ‖x i‖ :=
  calc
    (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
    _ = ‖f i (x i)‖ := by rw [h.apply_same i]
    _ ≤ ‖f i‖ * ‖x i‖ := (f i).le_opNorm (x i)

/-- Every primal vector of a continuous biorthogonal system has strictly positive seminorm. -/
theorem IsBiorthogonal.norm_pos_left {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) (i : ι) : 0 < ‖x i‖ := by
  by_contra hx
  linarith [h.one_le_norm_mul_norm i,
    mul_nonpos_of_nonneg_of_nonpos (norm_nonneg (f i)) (not_lt.mp hx)]

/-- Every dual functional of a continuous biorthogonal system has strictly positive operator
norm. -/
theorem IsBiorthogonal.norm_pos_right {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) (i : ι) : 0 < ‖f i‖ := by
  by_contra hf
  linarith [h.one_le_norm_mul_norm i,
    mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hf) (norm_nonneg (x i))]

/-- Pairwise separation bound `1 ≤ ‖f i‖ * ‖x i - x j‖` for distinct indices `i ≠ j` in a
continuous biorthogonal system. -/
theorem IsBiorthogonal.one_le_norm_mul_norm_sub {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) {i j : ι} (hij : i ≠ j) : 1 ≤ ‖f i‖ * ‖x i - x j‖ :=
  calc
    (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
    _ = ‖f i (x i - x j)‖ := by rw [map_sub, h.apply_same i, h.apply_ne hij, sub_zero]
    _ ≤ ‖f i‖ * ‖x i - x j‖ := (f i).le_opNorm (x i - x j)

/-- Metric separation `K⁻¹ ≤ ‖x i - x j‖` for `i ≠ j` whenever `‖f i‖ ≤ K` with `0 < K`. -/
theorem IsBiorthogonal.inv_le_norm_sub_of_norm_le {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) {i j : ι} {K : ℝ} (hK : 0 < K) (hf : ‖f i‖ ≤ K) (hij : i ≠ j) :
    K⁻¹ ≤ ‖x i - x j‖ := by
  rw [inv_le_iff_one_le_mul₀' hK]
  exact (h.one_le_norm_mul_norm_sub hij).trans
    (mul_le_mul_of_nonneg_right hf (norm_nonneg (x i - x j)))

/-- A continuous biorthogonal system `(x, f)` is **(M, K)-bounded** if `‖x i‖ ≤ M` and `‖f i‖ ≤ K`
for every `i : ι`. -/
def IsBoundedBiorthogonal (M K : ℝ) (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  IsBiorthogonal x f ∧ (∀ i, ‖x i‖ ≤ M) ∧ ∀ i, ‖f i‖ ≤ K

theorem isBoundedBiorthogonal_def (M K : ℝ) (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsBoundedBiorthogonal M K x f =
      (IsBiorthogonal x f ∧ (∀ i, ‖x i‖ ≤ M) ∧ ∀ i, ‖f i‖ ≤ K) := by rfl

@[simp, grind =] theorem isBoundedBiorthogonal_iff {M K : ℝ} {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsBoundedBiorthogonal M K x f ↔
      IsBiorthogonal x f ∧ (∀ i, ‖x i‖ ≤ M) ∧ ∀ i, ‖f i‖ ≤ K := by rfl

/-- Underlying continuous biorthogonality of a bounded biorthogonal system. -/
theorem IsBoundedBiorthogonal.isBiorthogonal {M K : ℝ} {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBoundedBiorthogonal M K x f) : IsBiorthogonal x f := h.1

/-- On a nonempty index type, the bounds of an `(M, K)`-bounded biorthogonal system satisfy
`1 ≤ K * M`. -/
theorem IsBoundedBiorthogonal.one_le_mul [Nonempty ι] {M K : ℝ} {x : ι → E}
    {f : ι → StrongDual 𝕜 E} (h : IsBoundedBiorthogonal M K x f) : 1 ≤ K * M := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (h.isBiorthogonal.one_le_norm_mul_norm i).trans
    (mul_le_mul (h.2.2 i) (h.2.1 i) (norm_nonneg (x i)) ((norm_nonneg (f i)).trans (h.2.2 i)))

/-- An **Auerbach system** in a seminormed `𝕜`-space is a continuous biorthogonal system `(x, f)`
with unit primal seminorms `‖x i‖ = 1` and unit dual operator norms `‖f i‖ = 1`. -/
def IsAuerbach (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  IsBiorthogonal x f ∧ (∀ i, ‖x i‖ = 1) ∧ ∀ i, ‖f i‖ = 1

theorem isAuerbach_def (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsAuerbach x f = (IsBiorthogonal x f ∧ (∀ i, ‖x i‖ = 1) ∧ ∀ i, ‖f i‖ = 1) := by rfl

@[simp, grind =] theorem isAuerbach_iff {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsAuerbach x f ↔ IsBiorthogonal x f ∧ (∀ i, ‖x i‖ = 1) ∧ ∀ i, ‖f i‖ = 1 := by rfl

/-- Underlying continuous biorthogonality of an Auerbach system. -/
theorem IsAuerbach.isBiorthogonal {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsAuerbach x f) : IsBiorthogonal x f := h.1

/-- Every Auerbach system is `(1, 1)`-bounded biorthogonal. -/
theorem IsAuerbach.isBoundedBiorthogonal {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsAuerbach x f) : IsBoundedBiorthogonal 1 1 x f :=
  ⟨h.1, fun i ↦ (h.2.1 i).le, fun i ↦ (h.2.2 i).le⟩

/-- Distinct primal vectors of an Auerbach system are at distance at least `1`. -/
theorem IsAuerbach.one_le_norm_sub {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsAuerbach x f) {i j : ι} (hij : i ≠ j) : 1 ≤ ‖x i - x j‖ := by
  simpa using h.isBiorthogonal.inv_le_norm_sub_of_norm_le zero_lt_one (h.2.2 i).le hij

/-- A dual family `f : ι → StrongDual 𝕜 E` is **total** (point-separating) if `v = 0` is the only
vector annihilated by every `f i`. -/
def IsTotalDual (f : ι → StrongDual 𝕜 E) : Prop :=
  ∀ v : E, (∀ i, f i v = 0) → v = 0

theorem isTotalDual_def (f : ι → StrongDual 𝕜 E) :
    IsTotalDual f = ∀ v : E, (∀ i, f i v = 0) → v = 0 := by rfl

@[simp, grind =] theorem isTotalDual_iff {f : ι → StrongDual 𝕜 E} :
    IsTotalDual f ↔ ∀ v : E, (∀ i, f i v = 0) → v = 0 := by rfl

/-- A total dual family separates points of `E`. -/
theorem IsTotalDual.eq_of_forall_apply_eq {f : ι → StrongDual 𝕜 E}
    (h : IsTotalDual f) {u v : E} (huv : ∀ i, f i u = f i v) : u = v :=
  sub_eq_zero.mp <| h (u - v) fun i ↦ by rw [map_sub, huv i, sub_self]

/-- A **Markushevich basis** (M-basis) of `E` is a continuous biorthogonal system `(x, f)` whose
primal family `x` has dense linear span (`IsFundamental 𝕜 x`) and whose dual family `f` separates
points (`IsTotalDual f`). -/
def IsMarkushevichBasis (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  IsBiorthogonal x f ∧ IsFundamental 𝕜 x ∧ IsTotalDual f

theorem isMarkushevichBasis_def (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsMarkushevichBasis x f = (IsBiorthogonal x f ∧ IsFundamental 𝕜 x ∧ IsTotalDual f) := by rfl

@[simp, grind =] theorem isMarkushevichBasis_iff {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsMarkushevichBasis x f ↔ IsBiorthogonal x f ∧ IsFundamental 𝕜 x ∧ IsTotalDual f := by rfl

/-- Underlying continuous biorthogonality of a Markushevich basis. -/
theorem IsMarkushevichBasis.isBiorthogonal {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsMarkushevichBasis x f) : IsBiorthogonal x f := h.1

/-- Underlying dense-span fundamentality of a Markushevich basis. -/
theorem IsMarkushevichBasis.isFundamental {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsMarkushevichBasis x f) : IsFundamental 𝕜 x := h.2.1

/-- Underlying total dual property of a Markushevich basis. -/
theorem IsMarkushevichBasis.isTotalDual {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsMarkushevichBasis x f) : IsTotalDual f := h.2.2

/-- Every continuous biorthogonal system has a minimal primal family: for each `i`, the closed
hyperplane `ker (f i)` contains `span {x j : j ≠ i}` while `f i (x i) = 1 ≠ 0`. -/
theorem IsBiorthogonal.isMinimalFamily {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) : IsMinimalFamily 𝕜 x := by
  intro i hmem
  have hle : Submodule.span 𝕜 (x '' {i}ᶜ) ≤ LinearMap.ker (f i : E →ₗ[𝕜] 𝕜) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact h.apply_ne (Ne.symm hj)
  have hzero : f i (x i) = 0 :=
    Submodule.topologicalClosure_minimal _ hle (f i).isClosed_ker hmem
  exact one_ne_zero (h.apply_same i ▸ hzero)

/-- The range `{x i : i ∈ ι}` of any continuous biorthogonal system carries the discrete induced
subspace topology, since `(f i)⁻¹' {0}ᶜ` isolates `x i` inside `range x`. -/
theorem IsBiorthogonal.discreteTopology_range {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) : DiscreteTopology (Set.range x) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, i, rfl⟩
  have hopen : IsOpen ((Subtype.val : Set.range x → E) ⁻¹' ((f i) ⁻¹' ({0}ᶜ : Set 𝕜))) :=
    (isOpen_compl_singleton.preimage (f i).continuous).preimage continuous_subtypeVal
  convert hopen using 1
  ext ⟨_, j, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_compl_iff, Subtype.ext_iff]
  refine ⟨fun hxj ↦ ?_, fun hne ↦ ?_⟩
  · rw [hxj, h.apply_same i]
    exact one_ne_zero
  · by_contra hxj
    exact hne (h.apply_ne fun heq ↦ hxj (heq ▸ rfl))

/-- In a separable seminormed space, the index type of every continuous biorthogonal system is
countable. -/
theorem IsBiorthogonal.countable_of_separableSpace [TopologicalSpace.SeparableSpace E]
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsBiorthogonal x f) : Countable ι := by
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have : DiscreteTopology (Set.range x) := h.discreteTopology_range
  have : Countable (Set.range x) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hinj : Function.Injective (Set.rangeFactorization x) := fun _ _ hij ↦
    h.toModule.injective_left (congrArg Subtype.val hij)
  exact hinj.countable

/-- Any seminormed space admitting an uncountable continuous biorthogonal system is
nonseparable. -/
theorem IsBiorthogonal.not_separableSpace_of_uncountable {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) (hι : ¬ Countable ι) : ¬ TopologicalSpace.SeparableSpace E :=
  fun hsep ↦
    have : TopologicalSpace.SeparableSpace E := hsep
    hι h.countable_of_separableSpace

end Seminormed

section HalfBiorthogonalLT

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [LT ι]

/-- An indexed pair `(x, f)` over a type equipped with `<` is **half-biorthogonal** (lower
triangular) if `f i (x i) = 1` for every `i` and `f i (x j) = 0` whenever `j < i`. -/
def IsHalfBiorthogonal (x : ι → E) (f : ι → StrongDual 𝕜 E) : Prop :=
  (∀ i, f i (x i) = 1) ∧ ∀ i j, j < i → f i (x j) = 0

theorem isHalfBiorthogonal_def (x : ι → E) (f : ι → StrongDual 𝕜 E) :
    IsHalfBiorthogonal x f = ((∀ i, f i (x i) = 1) ∧ ∀ i j, j < i → f i (x j) = 0) := by rfl

@[simp, grind =] theorem isHalfBiorthogonal_iff {x : ι → E} {f : ι → StrongDual 𝕜 E} :
    IsHalfBiorthogonal x f ↔ (∀ i, f i (x i) = 1) ∧ ∀ i j, j < i → f i (x j) = 0 := by rfl

/-- Forgetting continuity sends a continuous half-biorthogonal system to an algebraic
`Module.IsHalfBiorthogonal` system. -/
theorem IsHalfBiorthogonal.toModule {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsHalfBiorthogonal x f) : Module.IsHalfBiorthogonal x (fun i ↦ (f i : E →ₗ[𝕜] 𝕜)) := h

/-- Ordered separation bound `1 ≤ ‖f i‖ * ‖x i - x j‖` whenever `j < i` in a half-biorthogonal
system. -/
theorem IsHalfBiorthogonal.one_le_norm_mul_norm_sub_of_lt {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsHalfBiorthogonal x f) {i j : ι} (hji : j < i) : 1 ≤ ‖f i‖ * ‖x i - x j‖ :=
  calc
    (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
    _ = ‖f i (x i - x j)‖ := by rw [map_sub, h.1 i, h.2 i j hji, sub_zero]
    _ ≤ ‖f i‖ * ‖x i - x j‖ := (f i).le_opNorm (x i - x j)

end HalfBiorthogonalLT

section HalfBiorthogonalPreorder

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [Preorder ι]

/-- Every continuous biorthogonal system over a preordered index type is half-biorthogonal. -/
theorem IsBiorthogonal.isHalfBiorthogonal {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsBiorthogonal x f) : IsHalfBiorthogonal x f :=
  ⟨h.apply_same, fun _ _ hji ↦ h.apply_ne hji.ne'⟩

end HalfBiorthogonalPreorder

section HalfBiorthogonalLinearOrder

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] [LinearOrder ι]

/-- Over a linearly ordered index type, any half-biorthogonal system whose functionals satisfy
`‖f i‖ ≤ 1` has `1`-separated primal vectors `1 ≤ ‖x i - x j‖` for all `i ≠ j`. -/
theorem IsHalfBiorthogonal.one_le_norm_sub_of_norm_le_one {x : ι → E} {f : ι → StrongDual 𝕜 E}
    (h : IsHalfBiorthogonal x f) (hf : ∀ i, ‖f i‖ ≤ 1) {i j : ι} (hij : i ≠ j) :
    1 ≤ ‖x i - x j‖ := by
  rcases hij.lt_or_gt with hlt | hgt
  · have hbound := (h.one_le_norm_mul_norm_sub_of_lt hlt).trans
      (mul_le_mul_of_nonneg_right (hf j) (norm_nonneg (x j - x i)))
    rwa [one_mul, norm_sub_rev] at hbound
  · have hbound := (h.one_le_norm_mul_norm_sub_of_lt hgt).trans
      (mul_le_mul_of_nonneg_right (hf i) (norm_nonneg (x i - x j)))
    rwa [one_mul] at hbound

end HalfBiorthogonalLinearOrder

/-! ### Hahn–Banach minimal-family characterization and uncountable bounded normalization -/

section RCLikeNormed

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Every minimal family `x : ι → E` in a normed space has strictly positive distance from each
`x i` to the linear span of the remaining vectors `{x j : j ≠ i}`. -/
theorem IsMinimalFamily.infDist_span_pos {x : ι → E} (hx : IsMinimalFamily 𝕜 x) (i : ι) :
    0 < Metric.infDist (x i) (Submodule.span 𝕜 (x '' {i}ᶜ) : Set E) := by
  let S : Submodule 𝕜 E := Submodule.span 𝕜 (x '' {i}ᶜ)
  have hd_ne : Metric.infDist (x i) (S : Set E) ≠ 0 := fun hd0 ↦ hx i <| by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    exact (Metric.mem_closure_iff_infDist_zero ⟨0, S.zero_mem⟩).mpr hd0
  exact lt_of_le_of_ne Metric.infDist_nonneg hd_ne.symm

/-- **Hahn–Banach minimal-family theorem**: every minimal family `x : ι → E` over an `RCLike`
field satisfies `0 < Metric.infDist (x i) (Submodule.span 𝕜 (x '' {i}ᶜ))` and admits a
continuous biorthogonal dual family `f : ι → StrongDual 𝕜 E` achieving the exact minimal
operator norm `‖f i‖ = (Metric.infDist (x i) (Submodule.span 𝕜 (x '' {i}ᶜ)))⁻¹` for every
`i : ι`. -/
theorem IsMinimalFamily.exists_isBiorthogonal_norm_eq {x : ι → E} (hx : IsMinimalFamily 𝕜 x) :
    ∃ f : ι → StrongDual 𝕜 E, IsBiorthogonal x f ∧
      (∀ i, 0 < Metric.infDist (x i) (Submodule.span 𝕜 (x '' {i}ᶜ) : Set E)) ∧
      ∀ i, ‖f i‖ = (Metric.infDist (x i) (Submodule.span 𝕜 (x '' {i}ᶜ) : Set E))⁻¹ := by
  have hex : ∀ i : ι, ∃ fi : StrongDual 𝕜 E,
      fi (x i) = 1 ∧ (∀ j, i ≠ j → fi (x j) = 0) ∧
        ‖fi‖ = (Metric.infDist (x i) (Submodule.span 𝕜 (x '' {i}ᶜ) : Set E))⁻¹ := by
    intro i
    let S : Submodule 𝕜 E := Submodule.span 𝕜 (x '' {i}ᶜ)
    let Y : Submodule 𝕜 E := S.topologicalClosure
    let π : E →L[𝕜] E ⧸ Y := Y.mkQL
    let d : ℝ := Metric.infDist (x i) (S : Set E)
    have hnorm_pi : ‖π (x i)‖ = d := by
      change ‖(x i : E ⧸ Y.toAddSubgroup)‖ = d
      rw [QuotientAddGroup.norm_mk]
      change Metric.infDist (x i) (Y : Set E) = d
      rw [Submodule.topologicalClosure_coe, Metric.infDist_closure]
    have hd_ne : d ≠ 0 := fun hd0 ↦ hx i <| by
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
      exact (Metric.mem_closure_iff_infDist_zero ⟨0, S.zero_mem⟩).mpr hd0
    have hd_pos : 0 < d := lt_of_le_of_ne Metric.infDist_nonneg hd_ne.symm
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector 𝕜 (π (x i)) (hnorm_pi ▸ hd_ne)
    let fi : StrongDual 𝕜 E := ((d : 𝕜)⁻¹) • (g.comp π)
    have hfi_self : fi (x i) = 1 := by
      simp only [fi, smul_apply, ContinuousLinearMap.comp_apply, hg_val, hnorm_pi, smul_eq_mul]
      exact inv_mul_cancel₀ (RCLike.ofReal_ne_zero.mpr hd_ne)
    have hfi_ker : ∀ y ∈ Y, fi y = 0 := fun y hy ↦ by
      have hpy : π y = 0 := (Submodule.Quotient.mk_eq_zero Y).mpr hy
      simp [fi, hpy]
    have hfi_ne : ∀ j, i ≠ j → fi (x j) = 0 := fun j hij ↦
      hfi_ker (x j) (Submodule.le_topologicalClosure S (Submodule.subset_span ⟨j, hij.symm, rfl⟩))
    refine ⟨fi, hfi_self, hfi_ne, le_antisymm ?_ ?_⟩
    · have hcomp_le : ‖g.comp π‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
          calc
            ‖(g.comp π) v‖ ≤ ‖g‖ * ‖π v‖ := g.le_opNorm (π v)
            _ = 1 * ‖(Submodule.Quotient.mk v : E ⧸ Y)‖ := by rw [hg_norm]; rfl
            _ ≤ 1 * ‖v‖ := by gcongr; exact Submodule.Quotient.norm_mk_le Y v
      calc
        ‖fi‖ = ‖(d : 𝕜)⁻¹‖ * ‖g.comp π‖ := norm_smul _ _
        _ = d⁻¹ * ‖g.comp π‖ := by rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hd_pos]
        _ ≤ d⁻¹ * 1 := mul_le_mul_of_nonneg_left hcomp_le (inv_nonneg.mpr hd_pos.le)
        _ = d⁻¹ := mul_one _
    · have hfi_pos : 0 < ‖fi‖ := by
        have h1 : (1 : ℝ) ≤ ‖fi‖ * ‖x i‖ :=
          calc
            (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
            _ = ‖fi (x i)‖ := by rw [hfi_self]
            _ ≤ ‖fi‖ * ‖x i‖ := fi.le_opNorm (x i)
        by_contra hnp
        linarith [mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hnp) (norm_nonneg (x i))]
      refine inv_le_of_inv_le₀ hfi_pos ((Metric.le_infDist ⟨0, S.zero_mem⟩).mpr fun y hy ↦ ?_)
      rw [inv_le_iff_one_le_mul₀' hfi_pos, dist_eq_norm]
      calc
        (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
        _ = ‖fi (x i - y)‖ := by
          rw [map_sub, hfi_self, hfi_ker y (Submodule.le_topologicalClosure S hy), sub_zero]
        _ ≤ ‖fi‖ * ‖x i - y‖ := fi.le_opNorm (x i - y)
  choose f hf_self hf_ne hf_norm using hex
  exact ⟨f, ⟨hf_self, hf_ne⟩, hx.infDist_span_pos, hf_norm⟩

/-- Over an `RCLike` field, an indexed family `x : ι → E` in a normed space admits a continuous
biorthogonal dual family if and only if `x` is a minimal family. -/
theorem exists_isBiorthogonal_iff_isMinimalFamily {x : ι → E} :
    (∃ f : ι → StrongDual 𝕜 E, IsBiorthogonal x f) ↔ IsMinimalFamily 𝕜 x :=
  ⟨fun ⟨_, hf⟩ ↦ hf.isMinimalFamily,
    fun hx ↦ let ⟨f, hf, _⟩ := hx.exists_isBiorthogonal_norm_eq; ⟨f, hf⟩⟩

/-- Every uncountable continuous biorthogonal system over an `RCLike` field admits an integer
bound `1 ≤ K` (`K : ℕ`) and an uncountable index subset `J : Set ι` on which the unit-rescaled
primal vectors `((‖x i‖ : 𝕜)⁻¹) • x i` and compensated duals `(‖x i‖ : 𝕜) • f i` form a
`(1, K)`-bounded biorthogonal system of unit vectors separated pairwise by `(K : ℝ)⁻¹`. -/
theorem IsBiorthogonal.exists_uncountable_unit_isBoundedBiorthogonal
    {x : ι → E} {f : ι → StrongDual 𝕜 E} (h : IsBiorthogonal x f) (hι : ¬ Countable ι) :
    ∃ (K : ℕ) (J : Set ι), 1 ≤ K ∧ ¬ J.Countable ∧
      IsBoundedBiorthogonal 1 (K : ℝ)
        (fun i : J ↦ ((‖x i.val‖ : 𝕜)⁻¹) • x i.val)
        (fun i : J ↦ (‖x i.val‖ : 𝕜) • f i.val) ∧
      (∀ i : J, ‖((‖x i.val‖ : 𝕜)⁻¹) • x i.val‖ = 1) ∧
      ∀ i j : J, i ≠ j →
        (K : ℝ)⁻¹ ≤ ‖((‖x i.val‖ : 𝕜)⁻¹) • x i.val - ((‖x j.val‖ : 𝕜)⁻¹) • x j.val‖ := by
  have hc_ne : ∀ i : ι, (‖x i‖ : 𝕜) ≠ 0 :=
    fun i ↦ RCLike.ofReal_ne_zero.mpr (h.norm_pos_left i).ne'
  have hunit : ∀ i : ι, ‖((‖x i‖ : 𝕜)⁻¹) • x i‖ = 1 := fun i ↦ by
    have hpos := h.norm_pos_left i
    rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']
  have hbio_all := h.smul_inv_left_smul_right hc_ne
  let B : ℕ → Set ι := fun n ↦ {i : ι | ‖(‖x i‖ : 𝕜) • f i‖ ≤ ((n + 1 : ℕ) : ℝ)}
  have hcover : (⋃ n : ℕ, B n) = Set.univ := by
    ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_ofPred_eq, Nat.cast_add,
      Nat.cast_one]
    obtain ⟨n, hn⟩ := exists_nat_ge ‖(‖x i‖ : 𝕜) • f i‖
    exact ⟨n, hn.trans (by linarith)⟩
  have hex_uncount : ∃ n : ℕ, ¬ (B n).Countable := by
    by_contra hall
    push Not at hall
    exact hι (Set.countable_univ_iff.mp (hcover ▸ Set.countable_iUnion hall))
  obtain ⟨n, hn⟩ := hex_uncount
  have hbio_B : IsBoundedBiorthogonal 1 ((n + 1 : ℕ) : ℝ)
      (fun i : B n ↦ ((‖x i.val‖ : 𝕜)⁻¹) • x i.val)
      (fun i : B n ↦ (‖x i.val‖ : 𝕜) • f i.val) :=
    ⟨hbio_all.subtype_restrict (B n), fun i ↦ (hunit i.val).le, fun i ↦ i.property⟩
  refine ⟨n + 1, B n, Nat.succ_le_succ (Nat.zero_le n), hn, hbio_B, fun i ↦ hunit i.val,
    fun i j hij ↦ hbio_B.isBiorthogonal.inv_le_norm_sub_of_norm_le (by positivity)
      (hbio_B.2.2 i) hij⟩

end RCLikeNormed

end NormedSpace

/-! ### Bridges from generalized Schauder bases and real orthonormal families -/

namespace GeneralSchauderBasis

variable {β 𝕜 X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  {L : SummationFilter β}

/-- The basis vectors and coordinate functionals of any `GeneralSchauderBasis` form a continuous
biorthogonal system. -/
theorem isBiorthogonal (b : GeneralSchauderBasis β 𝕜 X L) :
    NormedSpace.IsBiorthogonal b.basis b.coord := by
  classical
  exact ⟨fun i ↦ by simpa using b.ortho i i, fun i j hij ↦ by simpa [hij] using b.ortho i j⟩

/-- Along any nontrivial summation filter `[L.NeBot]`, every `GeneralSchauderBasis` is a
Markushevich basis. -/
theorem isMarkushevichBasis [L.NeBot] (b : GeneralSchauderBasis β 𝕜 X L) :
    NormedSpace.IsMarkushevichBasis b.basis b.coord := by
  refine ⟨b.isBiorthogonal,
    NormedSpace.isFundamental_iff.mpr
      (Submodule.dense_iff_topologicalClosure_eq_top.mp b.dense_span),
    fun v hv ↦ ?_⟩
  have hproj : (fun A : Finset β ↦ b.proj A v) = fun _ ↦ (0 : X) := by
    ext A
    simp [GeneralSchauderBasis.proj_apply, hv]
  exact tendsto_nhds_unique (hproj ▸ b.tendsto_proj v) tendsto_const_nhds

end GeneralSchauderBasis

namespace Orthonormal

/-- Every real orthonormal family `v : ι → E` paired with its Riesz functionals
`fun i ↦ innerSL ℝ (v i)` forms an Auerbach system. -/
theorem isAuerbach_innerSL {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ι → E} (hv : Orthonormal ℝ v) :
    NormedSpace.IsAuerbach v (fun i ↦ innerSL ℝ (v i)) := by
  refine ⟨⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, hv.1, fun i ↦ ?_⟩
  · rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, hv.1 i, one_pow]
  · rw [innerSL_apply_apply, hv.2 hij]
  · rw [innerSL_apply_norm, hv.1 i]

end Orthonormal

namespace OrthonormalBasis

/-- Every finite real orthonormal basis paired with its Riesz functionals forms a Markushevich
basis. -/
theorem isMarkushevichBasis_innerSL {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b : OrthonormalBasis ι ℝ E) :
    NormedSpace.IsMarkushevichBasis b (fun i ↦ innerSL ℝ (b i)) := by
  refine ⟨b.orthonormal.isAuerbach_innerSL.isBiorthogonal, ?_, fun v hv ↦ ?_⟩
  · rw [NormedSpace.isFundamental_iff, eq_top_iff]
    have hspan : Submodule.span ℝ (Set.range b) = ⊤ := b.toBasis.span_eq
    rw [hspan]
    exact Submodule.le_topologicalClosure ⊤
  · rw [← b.sum_repr' v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi : inner ℝ (b i) v = 0 := hv i
    rw [hi, zero_smul]

end OrthonormalBasis

/-! ### Non-vacuity and non-tautology witnesses on nontrivial carriers -/

namespace Module

/-- Positive witness on `Fin 2 → ℚ` for `Module.IsBiorthogonal`. -/
theorem exists_isBiorthogonal_fin_two_rat :
    ∃ (x : Fin 2 → Fin 2 → ℚ) (f : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)),
      IsBiorthogonal x f :=
  ⟨fun i ↦ Pi.single i 1, fun i ↦ LinearMap.proj i, fun _ ↦ by simp,
    fun _ _ hij ↦ by simp [Pi.single_eq_of_ne hij]⟩

/-- Positive witness on `Fin 2 → ℚ` for `Module.IsHalfBiorthogonal`. -/
theorem exists_isHalfBiorthogonal_fin_two_rat :
    ∃ (x : Fin 2 → Fin 2 → ℚ) (f : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ)),
      IsHalfBiorthogonal x f :=
  let ⟨x, f, h⟩ := exists_isBiorthogonal_fin_two_rat
  ⟨x, f, h.isHalfBiorthogonal⟩

/-- Negative witness on `Fin 2 → ℚ` showing `Module.IsBiorthogonal` and
`Module.IsHalfBiorthogonal` are non-tautological even for nonzero coordinate vectors. -/
theorem exists_forall_not_isBiorthogonal_fin_two_rat :
    ∃ x : Fin 2 → Fin 2 → ℚ, (∀ i, x i ≠ 0) ∧
      (∀ f : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ), ¬ IsBiorthogonal x f) ∧
      ∀ f : Fin 2 → Module.Dual ℚ (Fin 2 → ℚ), ¬ IsHalfBiorthogonal x f := by
  refine ⟨fun _ ↦ Pi.single 0 1, fun _ h0 ↦ ?_, fun _ hf ↦ ?_, fun _ hhalf ↦ ?_⟩
  · have h1 : (1 : ℚ) = 0 := by simpa using congrFun h0 0
    exact one_ne_zero h1
  · exact (by decide : (0 : Fin 2) ≠ 1) (hf.injective_left rfl)
  · exact one_ne_zero (by rw [← hhalf.1 1, hhalf.2 1 0 (by decide : (0 : Fin 2) < 1)])

end Module

namespace NormedSpace

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for `NormedSpace.IsAuerbach` (and hence for
`IsBoundedBiorthogonal` and `IsBiorthogonal`). -/
theorem exists_isAuerbach_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), IsAuerbach x f :=
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  ⟨b, fun i ↦ innerSL ℝ (b i), b.orthonormal.isAuerbach_innerSL⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for `NormedSpace.IsMarkushevichBasis` (and hence
for `IsMinimalFamily`, `IsFundamental`, and `IsTotalDual`). -/
theorem exists_isMarkushevichBasis_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), IsMarkushevichBasis x f :=
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  ⟨b, fun i ↦ innerSL ℝ (b i), b.isMarkushevichBasis_innerSL⟩

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for `NormedSpace.IsHalfBiorthogonal`. -/
theorem exists_isHalfBiorthogonal_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))), IsHalfBiorthogonal x f :=
  let ⟨x, f, h⟩ := exists_isAuerbach_euclideanSpace_fin_two
  ⟨x, f, h.isBiorthogonal.isHalfBiorthogonal⟩

/-- Nonzero unit-norm negative witness on `EuclideanSpace ℝ (Fin 2)` for
`NormedSpace.IsMinimalFamily`. -/
theorem exists_not_isMinimalFamily_euclideanSpace_fin_two :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2),
      (∀ i, ‖x i‖ = 1) ∧ ¬ IsMinimalFamily ℝ x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨fun _ ↦ b 0, fun _ ↦ b.norm_eq_one 0, fun hmin ↦ hmin 0 ?_⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp, rfl⟩)

/-- Nonzero unit-norm negative witness on `EuclideanSpace ℝ (Fin 2)` refuting
`NormedSpace.IsBiorthogonal`, `IsBoundedBiorthogonal`, `IsAuerbach`, `IsMarkushevichBasis`, and
`IsHalfBiorthogonal` for every choice of continuous dual functionals. -/
theorem exists_forall_not_isBiorthogonal_euclideanSpace_fin_two :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2), (∀ i, ‖x i‖ = 1) ∧
      (∀ f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ¬ IsBiorthogonal x f) ∧
      (∀ f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ¬ IsHalfBiorthogonal x f) ∧
      ¬ IsFundamental ℝ x := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨fun _ ↦ b 0, fun _ ↦ b.norm_eq_one 0, fun _ hf ↦ ?_, fun _ hhalf ↦ ?_, fun hfund ↦ ?_⟩
  · exact (by decide : (0 : Fin 2) ≠ 1) (hf.toModule.injective_left rfl)
  · exact one_ne_zero (by rw [← hhalf.1 1, hhalf.2 1 0 (by decide : (0 : Fin 2) < 1)])
  · rw [isFundamental_iff] at hfund
    have hle : Submodule.span ℝ (Set.range (fun _ : Fin 2 ↦ b 0)) ≤
        LinearMap.ker (innerSL ℝ (b 1) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, rfl⟩
      exact b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
    have hcl := Submodule.topologicalClosure_minimal _ hle (innerSL ℝ (b 1)).isClosed_ker
    rw [hfund] at hcl
    have hmem : inner ℝ (b 1) (b 1) = 0 := hcl Submodule.mem_top
    exact one_ne_zero (b.inner_eq_one 1 ▸ hmem)

/-- Nonzero negative witness on `EuclideanSpace ℝ (Fin 2)` for `NormedSpace.IsTotalDual`. -/
theorem exists_not_isTotalDual_euclideanSpace_fin_two :
    ∃ f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i, ‖f i‖ = 1) ∧ ¬ IsTotalDual f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  refine ⟨fun _ ↦ innerSL ℝ (b 0), fun _ ↦ by rw [innerSL_apply_norm, b.norm_eq_one 0],
    fun htot ↦ ?_⟩
  have hb1 : b 1 = 0 := htot (b 1) fun _ ↦ b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have hnorm : ‖b 1‖ = 1 := b.norm_eq_one 1
  rw [hb1, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Plane shear witness: `(((1, 0), π₁ - π₂), ((1, 1), π₂))` on `EuclideanSpace ℝ (Fin 2)` is a
Markushevich basis that is not an Auerbach system. -/
theorem exists_isMarkushevichBasis_not_isAuerbach_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsMarkushevichBasis x f ∧ ¬ IsAuerbach x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![b 0, b 0 + b 1]
  let f : Fin 2 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ![innerSL ℝ (b 0) - innerSL ℝ (b 1), innerSL ℝ (b 1)]
  have h01 : inner ℝ (b 0) (b 1) = 0 := b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  have h10 : inner ℝ (b 1) (b 0) = 0 := b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
  have hbi : IsBiorthogonal x f := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · fin_cases i <;> simp [x, f, inner_add_right, h10]
    · fin_cases i <;> fin_cases j <;> simp [x, f, inner_add_right, h01, h10] at hij ⊢
  have hfund : IsFundamental ℝ x := by
    rw [isFundamental_iff, eq_top_iff]
    refine le_trans ?_ (Submodule.le_topologicalClosure _)
    rw [← b.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · change b 1 ∈ Submodule.span ℝ (Set.range x)
      have hsub : (b 1 : EuclideanSpace ℝ (Fin 2)) = x 1 - x 0 := by simp [x]
      rw [hsub]
      exact sub_mem (Submodule.subset_span ⟨1, rfl⟩) (Submodule.subset_span ⟨0, rfl⟩)
  have htot : IsTotalDual f := by
    intro v hv
    have hv1 : inner ℝ (b 1) v = 0 := by simpa [f] using hv 1
    have hv01 : inner ℝ (b 0) v - inner ℝ (b 1) v = 0 := by simpa [f] using hv 0
    have hv0 : inner ℝ (b 0) v = 0 := by linarith
    rw [← b.sum_repr' v, Fin.sum_univ_two]
    change inner ℝ (b 0) v • b 0 + inner ℝ (b 1) v • b 1 = 0
    simp [hv0, hv1]
  refine ⟨x, f, ⟨hbi, hfund, htot⟩, fun hA ↦ ?_⟩
  have hnorm1 : ‖x 1‖ = 1 := hA.2.1 1
  have hsq : ‖b 0 + b 1‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, b.norm_eq_one 0, b.norm_eq_one 1, h01]
    norm_num
  have hsq1 : ‖b 0 + b 1‖ ^ 2 = 1 := by
    change ‖x 1‖ ^ 2 = 1
    rw [hnorm1, one_pow]
  linarith

/-- One-element plane witness: `((e₁, π₁))` indexed by `Fin 1` in `EuclideanSpace ℝ (Fin 2)` is
an Auerbach system that is neither fundamental nor total (hence not a Markushevich basis). -/
theorem exists_isAuerbach_not_isFundamental_not_isTotalDual_fin_one :
    ∃ (x : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (f : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2))),
      IsAuerbach x f ∧ ¬ IsFundamental ℝ x ∧ ¬ IsTotalDual f ∧ ¬ IsMarkushevichBasis x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ b 0
  let f : Fin 1 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ innerSL ℝ (b 0)
  have hA : IsAuerbach x f :=
    (b.orthonormal.comp (fun _ : Fin 1 ↦ (0 : Fin 2))
      (Function.injective_of_subsingleton _)).isAuerbach_innerSL
  have hnf : ¬ IsFundamental ℝ x := by
    rw [isFundamental_iff]
    intro hfund
    have hle : Submodule.span ℝ (Set.range x) ≤
        LinearMap.ker (innerSL ℝ (b 1) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, rfl⟩
      exact b.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0)
    have hcl := Submodule.topologicalClosure_minimal _ hle (innerSL ℝ (b 1)).isClosed_ker
    rw [hfund] at hcl
    have hmem : inner ℝ (b 1) (b 1) = 0 := hcl Submodule.mem_top
    exact one_ne_zero (b.inner_eq_one 1 ▸ hmem)
  have hnt : ¬ IsTotalDual f := by
    intro htot
    have hb1 : b 1 = 0 := htot (b 1) fun _ ↦ b.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
    have hnorm : ‖b 1‖ = 1 := b.norm_eq_one 1
    rw [hb1, norm_zero] at hnorm
    exact zero_ne_one hnorm
  exact ⟨x, f, hA, hnf, hnt, fun hM ↦ hnf hM.isFundamental⟩

/-- Three-vector plane witness: `(e₁, e₂, e₁ + e₂)` in `EuclideanSpace ℝ (Fin 2)` is fundamental
but not minimal and admits no biorthogonal functionals. -/
theorem exists_isFundamental_not_isMinimalFamily_fin_three :
    ∃ x : Fin 3 → EuclideanSpace ℝ (Fin 2),
      IsFundamental ℝ x ∧ ¬ IsMinimalFamily ℝ x ∧
        ∀ f : Fin 3 → StrongDual ℝ (EuclideanSpace ℝ (Fin 2)), ¬ IsBiorthogonal x f := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![b 0, b 1, b 0 + b 1]
  have hfund : IsFundamental ℝ x := by
    rw [isFundamental_iff, eq_top_iff]
    refine le_trans ?_ (Submodule.le_topologicalClosure _)
    rw [← b.toBasis.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
  have hnmin : ¬ IsMinimalFamily ℝ x := by
    intro hmin
    refine hmin 2 (Submodule.le_topologicalClosure _ ?_)
    change b 0 + b 1 ∈ Submodule.span ℝ (x '' {(2 : Fin 3)}ᶜ)
    exact add_mem (Submodule.subset_span ⟨0, by decide, rfl⟩)
      (Submodule.subset_span ⟨1, by decide, rfl⟩)
  exact ⟨x, hfund, hnmin, fun _ hf ↦ hnmin hf.isMinimalFamily⟩

end NormedSpace
