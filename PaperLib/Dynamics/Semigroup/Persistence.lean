module

public import PaperLib.Dynamics.Semigroup.EventualSemiflow
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Persistence Theory, Weak Repulsion, and Excursion Recovery

Persistence and extinction theory for continuous-time dynamical semigroups and subset semiflows
$(S_t, X)$ relative to a persistence functional $\rho: E \to \mathbb{R}$:
1. Persistence/extinction subsets `positivePersistenceSet` ($X_+$) and `extinctionSet` ($X_0$),
   partitions for $\rho \ge 0$, and `_root_.IsForwardInvariant` / `restrictSemigroup` bridges.
2. Guarded trajectory extrema `trajLimsup` and `trajLiminf` (explicitly guarded against totalized
   `sInf`/`sSup` defaults in $\mathbb{R}$), persistence and weak repulsion predicates, and
   `omegaLimit` / implication bridges.
3. Scalar differential comparisons, linear lower/limit bounds, perturbed convergence to $1$, and
   Smith–Thieme excursion-recovery uniform persistence.
4. Positive, negative, and separation witnesses on `expContractionFlow` ($\gamma \in \{1, 0, -1\}$)
   and nontrivial real normed spaces.

## Main declarations

- `Dynamics.Semigroup.positivePersistenceSet`, `Dynamics.Semigroup.extinctionSet`,
  `IsForwardInvariant.positivePersistenceSet_of_pos`, `IsForwardInvariant.extinctionSet_of_zero`,
  `Dynamics.Semigroup.isContinuousSemigroup_restrictSemigroup_positivePersistenceSet`
- `Dynamics.Semigroup.trajLimsup`, `Dynamics.Semigroup.trajLiminf`,
  `Dynamics.Semigroup.IsUniformlyWeaklyPersistentOn`, `Dynamics.Semigroup.IsUniformlyPersistentOn`,
  `Dynamics.Semigroup.IsWeaklyRhoRepellingPoint`, `Dynamics.Semigroup.IsWeaklyRhoRepellingSet`
- `Dynamics.Semigroup.scalar_linear_lower_bound_of_hasDerivWithinAt`,
  `Dynamics.Semigroup.one_sub_div_le_trajLiminf_of_eventually_deriv_ge`,
  `Dynamics.Semigroup.tendsto_one_of_hasDerivWithinAt_linear_perturbed`,
  `Dynamics.Semigroup.ge_mul_exp_neg_of_excursion_recovery`,
  `Dynamics.Semigroup.isUniformlyPersistentOn_of_excursion_recovery`

## Source correspondence

-: `positivePersistenceSet`,
  `positivePersistenceSet_def`, `mem_positivePersistenceSet_iff`, `positivePersistenceSet_subset`,
  `extinctionSet`, `extinctionSet_def`, `mem_extinctionSet_iff`, `extinctionSet_subset`.
-:
  `disjoint_extinctionSet_positivePersistenceSet`, `extinctionSet_union_positivePersistenceSet`,
  `extinctionSet_eq_diff_positivePersistenceSet`,
  `IsForwardInvariant.positivePersistenceSet_of_pos`, `IsForwardInvariant.extinctionSet_of_zero`,
  `isContinuousSemigroup_restrictSemigroup_positivePersistenceSet`.
-: `trajLimsup`,
  `trajLimsup_def`, `trajLiminf`, `trajLiminf_def`, `trajLimsup_congr`, `trajLiminf_congr`,
  `trajLiminf_le_trajLimsup`, `le_trajLiminf_of_eventually_le`, `trajLiminf_le_of_eventually_le`,
  `le_trajLimsup_of_frequently_le`, `lt_trajLimsup_of_frequently_lt`,
  `trajLimsup_le_of_eventually_le`, `Filter.Tendsto.trajLimsup_eq`, `Filter.Tendsto.trajLiminf_eq`,
  `exists_ge_lt_of_lt_trajLimsup`, `IsUniformlyWeaklyPersistentOn`,
  `isUniformlyWeaklyPersistentOn_iff`, `IsUniformlyPersistentOn`, `isUniformlyPersistentOn_iff`,
  `IsWeaklyRhoRepellingPoint`, `isWeaklyRhoRepellingPoint_iff`, `IsWeaklyRhoRepellingSet`,
  `isWeaklyRhoRepellingSet_iff`.
-:
  `IsUniformlyPersistentOn.isUniformlyWeaklyPersistentOn`,
  `isUniformlyWeaklyPersistentOn_of_cofinal_gt`, `isUniformlyPersistentOn_of_eventually_ge`,
  `IsUniformlyWeaklyPersistentOn.exists_ge_gt`, `isWeaklyRhoRepellingSet_singleton_iff`,
  `isWeaklyRhoRepellingPoint_of_notMem_omegaLimit`,
  `IsUniformlyWeaklyPersistentOn.isWeaklyRhoRepellingSet`,
  `IsUniformlyWeaklyPersistentOn.isWeaklyRhoRepellingPoint`.
-:
  `antitoneOn_Ici_of_hasDerivWithinAt_nonpos`, `le_mul_exp_neg_of_hasDerivWithinAt_le`,
  `mul_exp_neg_le_of_hasDerivWithinAt_ge`, `scalar_linear_lower_bound_of_hasDerivWithinAt`,
  `one_sub_div_le_trajLiminf_of_eventually_deriv_ge`,
  `tendsto_one_of_hasDerivWithinAt_linear_perturbed`.
-:
  `ge_mul_exp_neg_of_excursion_recovery`, `isUniformlyPersistentOn_of_excursion_recovery`.
-:
  `positivePersistenceSet_Ici_zero_id`, `extinctionSet_Ici_zero_id`,
  `isForwardInvariant_positivePersistenceSet_expContractionFlow`,
  `isForwardInvariant_extinctionSet_expContractionFlow`,
  `not_isUniformlyWeaklyPersistentOn_expContractionFlow_one`,
  `not_isUniformlyPersistentOn_expContractionFlow_one`,
  `not_isWeaklyRhoRepellingPoint_expContractionFlow_one`,
  `not_isWeaklyRhoRepellingSet_expContractionFlow_one`,
  `isWeaklyRhoRepellingPoint_expContractionFlow_zero`,
  `isWeaklyRhoRepellingSet_expContractionFlow_zero`,
  `not_isUniformlyWeaklyPersistentOn_expContractionFlow_zero`,
  `not_isUniformlyPersistentOn_expContractionFlow_zero`,
  `isUniformlyPersistentOn_expContractionFlow_zero_Ici_one`,
  `isUniformlyWeaklyPersistentOn_expContractionFlow_zero_Ici_one`,
  `isWeaklyRhoRepellingPoint_expContractionFlow_neg_one`,
  `isWeaklyRhoRepellingSet_expContractionFlow_neg_one`,
  `isUniformlyPersistentOn_expContractionFlow_neg_one_min`,
  `isUniformlyWeaklyPersistentOn_expContractionFlow_neg_one_min`,
  `isUniformlyPersistentOn_expContractionFlow_neg_one_norm_min`.
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Persistence and extinction subsets -/

section PersistenceSets
open Set
variable {α : Type*}

/-- Positive $\rho$-persistence subset $X_+ = \{x \in X : \rho(x) > 0\}$. -/
def positivePersistenceSet (X : Set α) (ρ : α → ℝ) : Set α := {x ∈ X | 0 < ρ x}

lemma positivePersistenceSet_def (X : Set α) (ρ : α → ℝ) :
    positivePersistenceSet X ρ = {x ∈ X | 0 < ρ x} := rfl

@[simp, grind =] lemma mem_positivePersistenceSet_iff {X : Set α} {ρ : α → ℝ} {x : α} :
    x ∈ positivePersistenceSet X ρ ↔ x ∈ X ∧ 0 < ρ x := Iff.rfl

/-- Inclusion $X_+ \subseteq X$. -/
lemma positivePersistenceSet_subset (X : Set α) (ρ : α → ℝ) : positivePersistenceSet X ρ ⊆ X :=
  fun _ hx ↦ hx.1

/-- Boundary $\rho$-extinction subset $X_0 = \{x \in X : \rho(x) = 0\}$. -/
def extinctionSet (X : Set α) (ρ : α → ℝ) : Set α := {x ∈ X | ρ x = 0}

lemma extinctionSet_def (X : Set α) (ρ : α → ℝ) : extinctionSet X ρ = {x ∈ X | ρ x = 0} := rfl

@[simp, grind =] lemma mem_extinctionSet_iff {X : Set α} {ρ : α → ℝ} {x : α} :
    x ∈ extinctionSet X ρ ↔ x ∈ X ∧ ρ x = 0 := Iff.rfl

/-- Inclusion $X_0 \subseteq X$. -/
lemma extinctionSet_subset (X : Set α) (ρ : α → ℝ) : extinctionSet X ρ ⊆ X := fun _ hx ↦ hx.1

/-- Disjointness of $X_0$ and $X_+$. -/
lemma disjoint_extinctionSet_positivePersistenceSet (X : Set α) (ρ : α → ℝ) :
    Disjoint (extinctionSet X ρ) (positivePersistenceSet X ρ) :=
  disjoint_left.mpr fun _ hx₀ hx_pos ↦ by linarith [hx₀.2, hx_pos.2]

/-- Union partition $X_0 \cup X_+ = X$ when $\rho \ge 0$ on $X$. -/
lemma extinctionSet_union_positivePersistenceSet {X : Set α} {ρ : α → ℝ}
    (hρ : ∀ x ∈ X, 0 ≤ ρ x) : extinctionSet X ρ ∪ positivePersistenceSet X ρ = X := by
  ext x; simp only [mem_union, mem_extinctionSet_iff, mem_positivePersistenceSet_iff]
  refine ⟨fun h ↦ h.elim And.left And.left, fun hx ↦ ?_⟩
  exact (eq_or_lt_of_le (hρ x hx)).elim (fun h0 ↦ Or.inl ⟨hx, h0.symm⟩) (fun hp ↦ Or.inr ⟨hx, hp⟩)

/-- Difference identity $X_0 = X \setminus X_+$ when $\rho \ge 0$ on $X$. -/
lemma extinctionSet_eq_diff_positivePersistenceSet {X : Set α} {ρ : α → ℝ}
    (hρ : ∀ x ∈ X, 0 ≤ ρ x) : extinctionSet X ρ = X \ positivePersistenceSet X ρ := by
  ext x
  simp only [mem_extinctionSet_iff, mem_sdiff, mem_positivePersistenceSet_iff, not_and, not_lt]
  exact ⟨fun ⟨hx, h0⟩ ↦ ⟨hx, fun _ ↦ h0.le⟩, fun ⟨hx, hle⟩ ↦ ⟨hx, le_antisymm (hle hx) (hρ x hx)⟩⟩

/-- Forward invariance of $X_+$ when $X$ is forward invariant and $S_t$ preserves $\rho > 0$. -/
lemma _root_.IsForwardInvariant.positivePersistenceSet_of_pos {τ : Type*} [Preorder τ] [Zero τ]
    {S : τ → α → α} {X : Set α} {ρ : α → ℝ} (hX : IsForwardInvariant S X)
    (hρ : ∀ ⦃t : τ⦄, 0 ≤ t → ∀ x ∈ X, 0 < ρ x → 0 < ρ (S t x)) :
    IsForwardInvariant S (positivePersistenceSet X ρ) :=
  fun _ ht x hx ↦ ⟨hX ht hx.1, hρ ht x hx.1 hx.2⟩

/-- Forward invariance of $X_0$ when $X$ is forward invariant and $S_t$ preserves $\rho = 0$. -/
lemma _root_.IsForwardInvariant.extinctionSet_of_zero {τ : Type*} [Preorder τ] [Zero τ]
    {S : τ → α → α} {X : Set α} {ρ : α → ℝ} (hX : IsForwardInvariant S X)
    (hρ : ∀ ⦃t : τ⦄, 0 ≤ t → ∀ x ∈ X, ρ x = 0 → ρ (S t x) = 0) :
    IsForwardInvariant S (extinctionSet X ρ) :=
  fun _ ht x hx ↦ ⟨hX ht hx.1, hρ ht x hx.1 hx.2⟩

end PersistenceSets

section RestrictedPersistenceSemiflow
variable {E : Type*} [TopologicalSpace E]

/-- Restriction of a semiflow on $X$ to the forward-invariant positive persistence set $X_+$. -/
lemma isContinuousSemigroup_restrictSemigroup_positivePersistenceSet
    {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ} (hS : IsSemiflowOn S X) (hX : IsForwardInvariant S X)
    (hρ : ∀ ⦃t : ℝ⦄, 0 ≤ t → ∀ x ∈ X, 0 < ρ x → 0 < ρ (S t x)) :
    IsContinuousSemigroup
      (restrictSemigroup S (positivePersistenceSet X ρ) (hX.positivePersistenceSet_of_pos hρ)) :=
  isContinuousSemigroup_restrictSemigroup (hS.mono (positivePersistenceSet_subset X ρ))
    (hX.positivePersistenceSet_of_pos hρ)

end RestrictedPersistenceSemiflow

/-! ### Guarded asymptotic trajectory extrema -/

section TrajectoryExtrema
open Filter Topology

/-- Asymptotic upper limit $f^\infty = \limsup_{t \to +\infty} f(t)$. -/
noncomputable def trajLimsup (f : ℝ → ℝ) : ℝ := Filter.limsup f Filter.atTop

lemma trajLimsup_def (f : ℝ → ℝ) : trajLimsup f = Filter.limsup f Filter.atTop := rfl

/-- Asymptotic lower limit $f_\infty = \liminf_{t \to +\infty} f(t)$. -/
noncomputable def trajLiminf (f : ℝ → ℝ) : ℝ := Filter.liminf f Filter.atTop

lemma trajLiminf_def (f : ℝ → ℝ) : trajLiminf f = Filter.liminf f Filter.atTop := rfl

lemma trajLimsup_congr {f g : ℝ → ℝ} (h : f =ᶠ[atTop] g) : trajLimsup f = trajLimsup g :=
  Filter.limsup_congr h

lemma trajLiminf_congr {f g : ℝ → ℝ} (h : f =ᶠ[atTop] g) : trajLiminf f = trajLiminf g :=
  Filter.liminf_congr h

/-- Order relation $f_\infty \le f^\infty$ for bounded-above and bounded-below trajectories. -/
lemma trajLiminf_le_trajLimsup {f : ℝ → ℝ} (h_above : IsBoundedUnder (· ≤ ·) atTop f)
    (h_below : IsBoundedUnder (· ≥ ·) atTop f) : trajLiminf f ≤ trajLimsup f :=
  Filter.liminf_le_limsup h_above h_below

/-- Guarded lower bound $a \le f_\infty$ under coboundedness (`IsCoboundedUnder (· ≥ ·)`). -/
lemma le_trajLiminf_of_eventually_le {f : ℝ → ℝ} {a : ℝ}
    (hf : IsCoboundedUnder (· ≥ ·) atTop f) (h : ∀ᶠ t in atTop, a ≤ f t) : a ≤ trajLiminf f :=
  Filter.le_liminf_of_le hf h

/-- Guarded upper bound $f_\infty \le a$ when $f$ is bounded below. -/
lemma trajLiminf_le_of_eventually_le {f : ℝ → ℝ} {a : ℝ}
    (hf : IsBoundedUnder (· ≥ ·) atTop f) (h : ∀ᶠ t in atTop, f t ≤ a) : trajLiminf f ≤ a :=
  Filter.liminf_le_of_le hf fun _ hb ↦ let ⟨_, hbt, hta⟩ := (hb.and h).exists; hbt.trans hta

/-- Guarded lower bound $a \le f^\infty$ from frequent bounds when $f$ is bounded above. -/
lemma le_trajLimsup_of_frequently_le {f : ℝ → ℝ} {a : ℝ}
    (hf : IsBoundedUnder (· ≤ ·) atTop f) (h : ∃ᶠ t in atTop, a ≤ f t) : a ≤ trajLimsup f :=
  Filter.le_limsup_of_frequently_le h hf

/-- Guarded strict lower bound $a < f^\infty$ when $b < f(t)$ frequently and $a < b$. -/
lemma lt_trajLimsup_of_frequently_lt {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IsBoundedUnder (· ≤ ·) atTop f) (h : ∃ᶠ t in atTop, b < f t) : a < trajLimsup f :=
  hab.trans_le (le_trajLimsup_of_frequently_le hf (h.mono fun _ ht ↦ ht.le))

/-- Guarded upper bound $f^\infty \le a$ under coboundedness (`IsCoboundedUnder (· ≤ ·)`). -/
lemma trajLimsup_le_of_eventually_le {f : ℝ → ℝ} {a : ℝ}
    (hf : IsCoboundedUnder (· ≤ ·) atTop f) (h : ∀ᶠ t in atTop, f t ≤ a) : trajLimsup f ≤ a :=
  Filter.limsup_le_of_le hf h

/-- If $f(t) \to a$, then $f^\infty = a$. -/
lemma _root_.Filter.Tendsto.trajLimsup_eq {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    trajLimsup f = a := h.limsup_eq

/-- If $f(t) \to a$, then $f_\infty = a$. -/
lemma _root_.Filter.Tendsto.trajLiminf_eq {f : ℝ → ℝ} {a : ℝ} (h : Tendsto f atTop (𝓝 a)) :
    trajLiminf f = a := h.liminf_eq

/-- Guarded cofinal extraction: $a < f^\infty$ with `IsCoboundedUnder (· ≤ ·)` yields large $t$. -/
lemma exists_ge_lt_of_lt_trajLimsup {f : ℝ → ℝ} {a : ℝ}
    (hf : IsCoboundedUnder (· ≤ ·) atTop f) (h : a < trajLimsup f) (T : ℝ) : ∃ t ≥ T, a < f t :=
  frequently_atTop.mp (Filter.frequently_lt_of_lt_limsup hf h) T

end TrajectoryExtrema

/-! ### Uniform weak persistence, uniform persistence, and weak $\rho$-repulsion -/

section PersistencePredicates
open Filter Topology
variable {E : Type*}

/-- Uniform weak $\rho$-persistence: $\exists \varepsilon > 0$ with
$\limsup_{t \to +\infty} \rho(S_t x) > \varepsilon$ on $X_+$. -/
def IsUniformlyWeaklyPersistentOn (S : ℝ → E → E) (X : Set E) (ρ : E → ℝ) : Prop :=
  ∃ ε > 0, ∀ x ∈ X, 0 < ρ x → ε < Filter.limsup (fun t ↦ ρ (S t x)) Filter.atTop

@[simp, grind =] lemma isUniformlyWeaklyPersistentOn_iff {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ} :
    IsUniformlyWeaklyPersistentOn S X ρ ↔
      ∃ ε > 0, ∀ x ∈ X, 0 < ρ x → ε < Filter.limsup (fun t ↦ ρ (S t x)) Filter.atTop := Iff.rfl

/-- Uniform $\rho$-persistence: $\exists \varepsilon > 0$ with
$\liminf_{t \to +\infty} \rho(S_t x) > \varepsilon$ on $X_+$. -/
def IsUniformlyPersistentOn (S : ℝ → E → E) (X : Set E) (ρ : E → ℝ) : Prop :=
  ∃ ε > 0, ∀ x ∈ X, 0 < ρ x → ε < Filter.liminf (fun t ↦ ρ (S t x)) Filter.atTop

@[simp, grind =] lemma isUniformlyPersistentOn_iff {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ} :
    IsUniformlyPersistentOn S X ρ ↔
      ∃ ε > 0, ∀ x ∈ X, 0 < ρ x → ε < Filter.liminf (fun t ↦ ρ (S t x)) Filter.atTop := Iff.rfl

/-- Uniform $\rho$-persistence implies uniform weak $\rho$-persistence under upper boundedness. -/
theorem IsUniformlyPersistentOn.isUniformlyWeaklyPersistentOn {S : ℝ → E → E} {X : Set E}
    {ρ : E → ℝ} (h : IsUniformlyPersistentOn S X ρ)
    (hbdd : ∀ x ∈ X, 0 < ρ x → Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ρ (S t x))) :
    IsUniformlyWeaklyPersistentOn S X ρ := by
  rcases h with ⟨ε, hε, hlim⟩; refine ⟨ε, hε, fun x hx hρx ↦ ?_⟩
  have hge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (fun t ↦ ρ (S t x)) := by
    by_contra hnot
    have hempty : {a : ℝ | ∀ᶠ t in Filter.atTop, a ≤ ρ (S t x)} = ∅ :=
      Set.ext fun a ↦ ⟨fun ha ↦ hnot ⟨a, ha⟩, False.elim⟩
    have h0 : Filter.liminf (fun t ↦ ρ (S t x)) Filter.atTop = 0 := by
      rw [Filter.liminf_eq, hempty, Real.sSup_empty]
    linarith [hlim x hx hρx]
  exact (hlim x hx hρx).trans_le (Filter.liminf_le_limsup (hbdd x hx hρx) hge)

/-- Uniform weak $\rho$-persistence from a uniform cofinal lower bound and upper boundedness. -/
lemma isUniformlyWeaklyPersistentOn_of_cofinal_gt {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hbdd : ∀ x ∈ X, 0 < ρ x → Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ρ (S t x)))
    (hcofinal : ∀ x ∈ X, 0 < ρ x → ∀ T : ℝ, ∃ t ≥ T, ε < ρ (S t x)) :
    IsUniformlyWeaklyPersistentOn S X ρ :=
  ⟨ε / 2, half_pos hε, fun x hx hρx ↦ lt_trajLimsup_of_frequently_lt (half_lt_self hε)
    (hbdd x hx hρx) (frequently_atTop.mpr (hcofinal x hx hρx))⟩

/-- Uniform $\rho$-persistence from an eventual lower bound under `IsCoboundedUnder (· ≥ ·)`. -/
lemma isUniformlyPersistentOn_of_eventually_ge {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hbdd : ∀ x ∈ X, 0 < ρ x → Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun t ↦ ρ (S t x)))
    (hev : ∀ x ∈ X, 0 < ρ x → ∀ᶠ t in Filter.atTop, ε ≤ ρ (S t x)) :
    IsUniformlyPersistentOn S X ρ :=
  ⟨ε / 2, half_pos hε, fun x hx hρx ↦
    (half_lt_self hε).trans_le (le_trajLiminf_of_eventually_le (hbdd x hx hρx) (hev x hx hρx))⟩

/-- Uniform weak $\rho$-persistence yields arbitrarily large times with
$\rho(S_t x) > \varepsilon$. -/
lemma IsUniformlyWeaklyPersistentOn.exists_ge_gt {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    (h : IsUniformlyWeaklyPersistentOn S X ρ) :
    ∃ ε > 0, ∀ x ∈ X, 0 < ρ x → ∀ T : ℝ, ∃ t ≥ T, ε < ρ (S t x) := by
  rcases h with ⟨ε, hε, hlim⟩; refine ⟨ε, hε, fun x hx hρx T ↦ ?_⟩
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun t ↦ ρ (S t x)) := by
    by_contra hnot
    have hnb : ¬ BddBelow {a : ℝ | ∀ᶠ t in Filter.atTop, ρ (S t x) ≤ a} := fun ⟨b, hb⟩ ↦
      hnot ⟨b, fun a ha ↦ hb ha⟩
    have h0 : Filter.limsup (fun t ↦ ρ (S t x)) Filter.atTop = 0 := by
      rw [Filter.limsup_eq, Real.sInf_of_not_bddBelow hnb]
    linarith [hlim x hx hρx]
  exact exists_ge_lt_of_lt_trajLimsup hcobdd (hlim x hx hρx) T

end PersistencePredicates

section RepulsionPredicates
open Filter Topology
variable {E : Type*} [TopologicalSpace E]

/-- Weak $\rho$-repulsion of a point $z \in E$ on $X$: no trajectory from $X_+$ converges to $z$. -/
def IsWeaklyRhoRepellingPoint (S : ℝ → E → E) (X : Set E) (ρ : E → ℝ) (z : E) : Prop :=
  ∀ x ∈ X, 0 < ρ x → ¬ Tendsto (fun t ↦ S t x) atTop (𝓝 z)

@[simp, grind =] lemma isWeaklyRhoRepellingPoint_iff {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    {z : E} : IsWeaklyRhoRepellingPoint S X ρ z ↔
      ∀ x ∈ X, 0 < ρ x → ¬ Tendsto (fun t ↦ S t x) atTop (𝓝 z) := Iff.rfl

/-- Weak $\rho$-repulsion of $M \subseteq E$ on $X$: no orbit from $X_+$ tends to `nhdsSet M`. -/
def IsWeaklyRhoRepellingSet (S : ℝ → E → E) (X M : Set E) (ρ : E → ℝ) : Prop :=
  ∀ x ∈ X, 0 < ρ x → ¬ Tendsto (fun t ↦ S t x) atTop (nhdsSet M)

@[simp, grind =] lemma isWeaklyRhoRepellingSet_iff {S : ℝ → E → E} {X M : Set E} {ρ : E → ℝ} :
    IsWeaklyRhoRepellingSet S X M ρ ↔
      ∀ x ∈ X, 0 < ρ x → ¬ Tendsto (fun t ↦ S t x) atTop (nhdsSet M) := Iff.rfl

/-- Weak $\rho$-repulsion of a singleton $\{z\}$ is equivalent to weak $\rho$-repulsion of $z$. -/
lemma isWeaklyRhoRepellingSet_singleton_iff {S : ℝ → E → E} {X : Set E}
    {ρ : E → ℝ} {z : E} :
    IsWeaklyRhoRepellingSet S X {z} ρ ↔ IsWeaklyRhoRepellingPoint S X ρ z := by
  simp [isWeaklyRhoRepellingSet_iff, isWeaklyRhoRepellingPoint_iff]

/-- Absence of $z$ from $\omega(\{x\})$ for all $x \in X_+$ makes $z$ weakly $\rho$-repelling. -/
lemma isWeaklyRhoRepellingPoint_of_notMem_omegaLimit {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ}
    {z : E} (hω : ∀ x ∈ positivePersistenceSet X ρ, z ∉ omegaLimit atTop S {x}) :
    IsWeaklyRhoRepellingPoint S X ρ z := fun x hx hρx htend ↦
  hω x ⟨hx, hρx⟩ (mem_omegaLimit_of_tendsto tendsto_natCast_atTop_atTop
    (Eventually.of_forall fun _ ↦ rfl) (htend.comp tendsto_natCast_atTop_atTop))

/-- Uniform weak $\rho$-persistence makes any continuous-zero locus $M$ weakly $\rho$-repelling. -/
theorem IsUniformlyWeaklyPersistentOn.isWeaklyRhoRepellingSet {S : ℝ → E → E} {X M : Set E}
    {ρ : E → ℝ} (h : IsUniformlyWeaklyPersistentOn S X ρ)
    (hM : ∀ z ∈ M, ContinuousAt ρ z ∧ ρ z = 0) : IsWeaklyRhoRepellingSet S X M ρ := by
  rcases h with ⟨ε, hε, hlim⟩
  have hρ_M : Tendsto ρ (nhdsSet M) (𝓝 0) := by
    rw [Filter.tendsto_iff_comap, nhdsSet_le]; intro z hz
    rw [← Filter.tendsto_iff_comap]; rcases hM z hz with ⟨hcont, h0⟩
    simpa [h0] using hcont.tendsto
  intro x hx hρx htend
  have hlim0 : Filter.limsup (fun t ↦ ρ (S t x)) atTop = 0 := (hρ_M.comp htend).limsup_eq
  linarith [hlim x hx hρx]

/-- Uniform weak $\rho$-persistence makes any continuity zero of $\rho$ weakly $\rho$-repelling. -/
theorem IsUniformlyWeaklyPersistentOn.isWeaklyRhoRepellingPoint {S : ℝ → E → E} {X : Set E}
    {ρ : E → ℝ} {z : E} (h : IsUniformlyWeaklyPersistentOn S X ρ)
    (hcont : ContinuousAt ρ z) (hz : ρ z = 0) : IsWeaklyRhoRepellingPoint S X ρ z :=
  isWeaklyRhoRepellingSet_singleton_iff.mp
    (h.isWeaklyRhoRepellingSet fun _ hy ↦ by rw [Set.mem_singleton_iff.mp hy]; exact ⟨hcont, hz⟩)

end RepulsionPredicates

/-! ### Scalar differential comparisons and Smith–Thieme excursion recovery -/

section ScalarComparisons
open Set Filter Topology

private lemma hasDerivWithinAt_exp_mul_sub (a t₀ s : ℝ) :
    HasDerivWithinAt (fun u ↦ Real.exp (a * (u - t₀)))
      (a * Real.exp (a * (s - t₀))) (Ici t₀) s := by
  have h1 : HasDerivAt (fun u ↦ a * (u - t₀)) a s := by
    simpa using ((hasDerivAt_id s).sub_const t₀).const_mul a
  simpa [mul_comm] using h1.exp.hasDerivWithinAt

/-- Monotonicity from nonpositive within-derivative on $[t_0, \infty)$. -/
lemma antitoneOn_Ici_of_hasDerivWithinAt_nonpos {f f' : ℝ → ℝ} {t₀ : ℝ}
    (hf : ∀ s ∈ Ici t₀, HasDerivWithinAt f (f' s) (Ici t₀) s)
    (hnonpos : ∀ s ∈ Ici t₀, f' s ≤ 0) : AntitoneOn f (Ici t₀) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀) (f' := f')
    (fun s hs ↦ (hf s hs).continuousWithinAt) ?_ ?_
  · rw [interior_Ici]; exact fun s hs ↦ (hf s (mem_Ioi.mp hs).le).mono Ioi_subset_Ici_self
  · rw [interior_Ici]; exact fun s hs ↦ hnonpos s (mem_Ioi.mp hs).le

/-- Exponential upper bound from $x'(s) \le -a\, x(s)$ on $[t_0, \infty)$. -/
lemma le_mul_exp_neg_of_hasDerivWithinAt_le {x x' : ℝ → ℝ} {t₀ a : ℝ}
    (hx : ∀ s ∈ Ici t₀, HasDerivWithinAt x (x' s) (Ici t₀) s)
    (hle : ∀ s ∈ Ici t₀, x' s ≤ -a * x s) {t : ℝ} (ht : t₀ ≤ t) :
    x t ≤ x t₀ * Real.exp (-a * (t - t₀)) := by
  have hanti : AntitoneOn (fun u ↦ Real.exp (a * (u - t₀)) * x u) (Ici t₀) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos
      (f' := fun s ↦ Real.exp (a * (s - t₀)) * (x' s + a * x s))
      (fun s hs ↦ ((hasDerivWithinAt_exp_mul_sub a t₀ s).mul (hx s hs)).congr_deriv (by ring))
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hle s hs]))
  have hle_u := hanti le_rfl ht ht
  simp only [sub_self, mul_zero, Real.exp_zero, one_mul] at hle_u
  calc x t = Real.exp (-a * (t - t₀)) * (Real.exp (a * (t - t₀)) * x t) := by
          rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-a * (t - t₀)) * x t₀ := mul_le_mul_of_nonneg_left hle_u (Real.exp_pos _).le
    _ = x t₀ * Real.exp (-a * (t - t₀)) := mul_comm _ _

/-- Exponential lower bound from $-a\, x(s) \le x'(s)$ on $[t_0, \infty)$. -/
lemma mul_exp_neg_le_of_hasDerivWithinAt_ge {x x' : ℝ → ℝ} {t₀ a : ℝ}
    (hx : ∀ s ∈ Ici t₀, HasDerivWithinAt x (x' s) (Ici t₀) s)
    (hge : ∀ s ∈ Ici t₀, -a * x s ≤ x' s) {t : ℝ} (ht : t₀ ≤ t) :
    x t₀ * Real.exp (-a * (t - t₀)) ≤ x t := by
  have hneg := le_mul_exp_neg_of_hasDerivWithinAt_le (x := fun u ↦ -x u) (x' := fun u ↦ -x' u)
    (a := a) (fun s hs ↦ (hx s hs).neg) (fun s hs ↦ by linarith [hge s hs]) ht
  linarith

private lemma linear_shift_mul_exp_le {x x' : ℝ → ℝ} {t₀ d c : ℝ} (hd : 0 < d)
    (hx : ∀ s ∈ Ici t₀, HasDerivWithinAt x (x' s) (Ici t₀) s)
    (hge : ∀ s ∈ Ici t₀, d * (1 - x s) - c ≤ x' s) {t : ℝ} (ht : t₀ ≤ t) :
    (x t₀ - (1 - c / d)) * Real.exp (-d * (t - t₀)) ≤ x t - (1 - c / d) :=
  mul_exp_neg_le_of_hasDerivWithinAt_ge (fun s hs ↦ (hx s hs).sub_const (1 - c / d))
    (fun s hs ↦ by
      have h_alg : -d * (x s - (1 - c / d)) = d * (1 - x s) - c := by field_simp [hd.ne']; ring
      rw [h_alg]; exact hge s hs) ht

/-- Scalar linear lower bound: $x'(s) \ge d(1 - x(s)) - c$ ($d > 0$) and
$x(t_0) \ge 1 - \varepsilon$ imply $x(t) \ge 1 - \max(\varepsilon, c / d)$ for $t \ge t_0$. -/
theorem scalar_linear_lower_bound_of_hasDerivWithinAt {x x' : ℝ → ℝ} {t₀ d c ε : ℝ}
    (hd : 0 < d) (hx : ∀ s ∈ Ici t₀, HasDerivWithinAt x (x' s) (Ici t₀) s)
    (hge : ∀ s ∈ Ici t₀, d * (1 - x s) - c ≤ x' s) (ht₀ : 1 - ε ≤ x t₀)
    {t : ℝ} (ht : t₀ ≤ t) : 1 - max ε (c / d) ≤ x t := by
  have hy := linear_shift_mul_exp_le hd hx hge ht; let m := max ε (c / d)
  have hm_ge : 0 ≤ m - c / d := sub_nonneg.mpr (le_max_right ε (c / d))
  have hexp_le : Real.exp (-d * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (sub_nonneg.mpr ht))
  have hm_init : -(m - c / d) ≤ x t₀ - (1 - c / d) := by linarith [le_max_left ε (c / d)]
  have hm_exp : -(m - c / d) ≤ (x t₀ - (1 - c / d)) * Real.exp (-d * (t - t₀)) := by
    calc -(m - c / d) = -(m - c / d) * 1 := (mul_one _).symm
      _ ≤ -(m - c / d) * Real.exp (-d * (t - t₀)) := by nlinarith
      _ ≤ (x t₀ - (1 - c / d)) * Real.exp (-d * (t - t₀)) :=
        mul_le_mul_of_nonneg_right hm_init (Real.exp_pos _).le
  linarith

private lemma tendsto_const_mul_exp_neg_sub_zero {d t₀ C : ℝ} (hd : 0 < d) :
    Tendsto (fun t ↦ C * Real.exp (-d * (t - t₀))) atTop (𝓝 0) := by
  have h_eq : (fun t ↦ C * Real.exp (-d * (t - t₀))) =
      fun t ↦ (C * Real.exp (d * t₀)) * Real.exp (-d * t) := by
    ext t; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  rw [h_eq]; exact tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hd _

/-- Asymptotic lower-limit comparison under `IsCoboundedUnder (· ≥ ·)`. -/
theorem one_sub_div_le_trajLiminf_of_eventually_deriv_ge {x x' : ℝ → ℝ} {t₀ d c : ℝ}
    (hd : 0 < d) (hx : ∀ s ∈ Ici t₀, HasDerivWithinAt x (x' s) (Ici t₀) s)
    (hge : ∀ s ∈ Ici t₀, d * (1 - x s) - c ≤ x' s)
    (hx_bdd : IsCoboundedUnder (· ≥ ·) atTop x) : 1 - c / d ≤ trajLiminf x := by
  refine le_of_forall_lt fun a ha ↦ ?_; let a' := (a + (1 - c / d)) / 2
  have ha' : a' < 1 - c / d := by simp only [a']; linarith
  have hev_err := (Metric.tendsto_nhds.mp (tendsto_const_mul_exp_neg_sub_zero
    (C := x t₀ - (1 - c / d)) (t₀ := t₀) hd)) ((1 - c / d) - a') (sub_pos.mpr ha')
  have hev_le : ∀ᶠ t in atTop, a' ≤ x t := by
    filter_upwards [eventually_ge_atTop t₀, hev_err] with t ht hdist
    have hlow := linear_shift_mul_exp_le hd hx hge ht
    rw [Real.dist_eq, sub_zero, abs_lt] at hdist; linarith [hdist.1]
  exact lt_of_lt_of_le (by simp only [a']; linarith) (le_trajLiminf_of_eventually_le hx_bdd hev_le)

/-- Vanishing linear perturbation: $x' = d(1 - x) + g$ ($d > 0$, $g \to 0$) gives $x \to 1$. -/
theorem tendsto_one_of_hasDerivWithinAt_linear_perturbed {x g : ℝ → ℝ} {t₀ d : ℝ}
    (hd : 0 < d) (hx : ∀ s ∈ Ici t₀, HasDerivWithinAt x (d * (1 - x s) + g s) (Ici t₀) s)
    (hg : Tendsto g atTop (𝓝 0)) : Tendsto x atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hg) (d * (ε / 2))
    (mul_pos hd hε2))
  let T := max t₀ T₁
  have hxT : ∀ s ∈ Ici T, HasDerivWithinAt x (d * (1 - x s) + g s) (Ici T) s :=
    fun s hs ↦ (hx s ((le_max_left t₀ T₁).trans hs)).mono (Ici_subset_Ici.mpr (le_max_left _ _))
  have hgT : ∀ s ∈ Ici T, |g s| < d * (ε / 2) := fun s hs ↦ by
    simpa [Real.dist_eq] using hT₁ s ((le_max_right t₀ T₁).trans hs)
  have hev_up := (Metric.tendsto_nhds.mp (tendsto_const_mul_exp_neg_sub_zero
    (C := x T - (1 + ε / 2)) (t₀ := T) hd)) (ε / 2) hε2
  have hev_lo := (Metric.tendsto_nhds.mp (tendsto_const_mul_exp_neg_sub_zero
    (C := x T - (1 - ε / 2)) (t₀ := T) hd)) (ε / 2) hε2
  filter_upwards [eventually_ge_atTop T, hev_up, hev_lo] with t ht hup hlo
  have h_upper := le_mul_exp_neg_of_hasDerivWithinAt_le (a := d)
    (fun s hs ↦ (hxT s hs).sub_const (1 + ε / 2))
    (fun s hs ↦ by have hgs := (abs_lt.mp (hgT s hs)).2; linarith) ht
  have h_lower := mul_exp_neg_le_of_hasDerivWithinAt_ge (a := d)
    (fun s hs ↦ (hxT s hs).sub_const (1 - ε / 2))
    (fun s hs ↦ by have hgs := (abs_lt.mp (hgT s hs)).1; linarith) ht
  rw [Real.dist_eq, sub_zero, abs_lt] at hup hlo; rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Excursion-recovery lemma** (Smith–Thieme): $I'(s) \ge -\kappa I(s)$,
$I(t_0) \ge \varepsilon_0$, and recovery within $T_{\mathrm{rec}}$ yield
$I(t) \ge \varepsilon_0 e^{-\kappa T_{\mathrm{rec}}}$. -/
theorem ge_mul_exp_neg_of_excursion_recovery {I I' : ℝ → ℝ} {t₀ κ T_rec ε₀ : ℝ}
    (hκ : 0 ≤ κ) (hT : 0 ≤ T_rec) (hε₀ : 0 ≤ ε₀)
    (hI : ∀ s ∈ Ici t₀, HasDerivWithinAt I (I' s) (Ici t₀) s)
    (hge : ∀ s ∈ Ici t₀, -κ * I s ≤ I' s) (ht₀ : ε₀ ≤ I t₀)
    (hrec : ∀ s ≥ t₀, I s < ε₀ → ∃ τ ∈ Icc s (s + T_rec), ε₀ ≤ I τ) {t : ℝ} (ht : t₀ ≤ t) :
    ε₀ * Real.exp (-κ * T_rec) ≤ I t := by
  by_cases hit : ε₀ ≤ I t
  · have hexp_le : Real.exp (-κ * T_rec) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) hT)
    nlinarith
  · push Not at hit; let A : Set ℝ := Icc t₀ t ∩ I ⁻¹' Ici ε₀
    have hI_cont : ContinuousOn I (Icc t₀ t) :=
      fun s hs ↦ (hI s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
    obtain ⟨⟨hs₀_ge, hs₀_le⟩, hs₀_val⟩ : sSup A ∈ A :=
      (hI_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
        ⟨t₀, ⟨le_rfl, ht⟩, ht₀⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
    have h_below : ∀ u ∈ Ioc (sSup A) t, I u < ε₀ := fun u hu ↦ by
      by_contra h_not; push Not at h_not
      exact not_le_of_gt hu.1
        (le_csSup ⟨t, fun _ hs ↦ hs.1.2⟩ ⟨⟨hs₀_ge.trans hu.1.le, hu.2⟩, h_not⟩)
    have h_dur : t ≤ sSup A + T_rec := by
      by_contra h_far; push Not at h_far
      have hs₁_gt : sSup A < (sSup A + (t - T_rec)) / 2 := by linarith
      have hs₁_lt : (sSup A + (t - T_rec)) / 2 < t - T_rec := by linarith
      rcases hrec ((sSup A + (t - T_rec)) / 2) (hs₀_ge.trans hs₁_gt.le)
        (h_below _ ⟨hs₁_gt, by linarith⟩) with ⟨τ, hτ, hIτ⟩
      exact not_le_of_gt (h_below τ ⟨hs₁_gt.trans_le hτ.1, hτ.2.trans (by linarith)⟩) hIτ
    have h_gronwall := mul_exp_neg_le_of_hasDerivWithinAt_ge (t₀ := sSup A) (a := κ)
      (fun s hs ↦ (hI s (hs₀_ge.trans hs)).mono (Ici_subset_Ici.mpr hs₀_ge))
      (fun s hs ↦ hge s (hs₀_ge.trans hs)) hs₀_le
    have hexp_mono : Real.exp (-κ * T_rec) ≤ Real.exp (-κ * (t - sSup A)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc ε₀ * Real.exp (-κ * T_rec) ≤ I (sSup A) * Real.exp (-κ * T_rec) :=
          mul_le_mul_of_nonneg_right hs₀_val (Real.exp_pos _).le
      _ ≤ I (sSup A) * Real.exp (-κ * (t - sSup A)) :=
          mul_le_mul_of_nonneg_left hexp_mono (hε₀.trans hs₀_val)
      _ ≤ I t := h_gronwall

/-- **Smith–Thieme excursion-recovery persistence** on $X$. -/
theorem isUniformlyPersistentOn_of_excursion_recovery {E : Type*}
    {S : ℝ → E → E} {X : Set E} {ρ : E → ℝ} {κ T_rec ε₀ : ℝ}
    (hκ : 0 ≤ κ) (hT : 0 ≤ T_rec) (hε₀ : 0 < ε₀)
    (h_rec : ∀ x ∈ X, 0 < ρ x →
      IsCoboundedUnder (· ≥ ·) atTop (fun t ↦ ρ (S t x)) ∧
        ∃ t₀ : ℝ, ∃ I' : ℝ → ℝ, ε₀ ≤ ρ (S t₀ x) ∧
          (∀ s ∈ Ici t₀, HasDerivWithinAt (fun t ↦ ρ (S t x)) (I' s) (Ici t₀) s) ∧
          (∀ s ∈ Ici t₀, -κ * ρ (S s x) ≤ I' s) ∧
          (∀ s ≥ t₀, ρ (S s x) < ε₀ → ∃ τ ∈ Icc s (s + T_rec), ε₀ ≤ ρ (S τ x))) :
    IsUniformlyPersistentOn S X ρ := by
  refine isUniformlyPersistentOn_of_eventually_ge (ε := ε₀ * Real.exp (-κ * T_rec))
    (mul_pos hε₀ (Real.exp_pos _)) (fun x hx hρx ↦ (h_rec x hx hρx).1) (fun x hx hρx ↦ ?_)
  rcases (h_rec x hx hρx).2 with ⟨t₀, I', ht₀, hI, hge, hrec⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  exact ge_mul_exp_neg_of_excursion_recovery hκ hT hε₀.le hI hge ht₀ hrec ht
end ScalarComparisons

/-! ### Domain-authentic persistence and repulsion witnesses -/

section PersistenceWitnesses
open Set Filter Topology

@[simp] lemma positivePersistenceSet_Ici_zero_id :
    positivePersistenceSet (Ici (0 : ℝ)) id = Ioi 0 :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩

@[simp] lemma extinctionSet_Ici_zero_id : extinctionSet (Ici (0 : ℝ)) id = {0} :=
  Set.ext fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm.le, h⟩⟩

private lemma isForwardInvariant_Ici_zero_expContractionFlow (γ : ℝ) :
    IsForwardInvariant (expContractionFlow (E := ℝ) γ) (Ici (0 : ℝ)) :=
  fun _ _ _ hx ↦ by
    rw [mem_Ici, expContractionFlow_apply, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le hx

/-- Forward invariance of $X_+ = (0, \infty)$ under `expContractionFlow`. -/
lemma isForwardInvariant_positivePersistenceSet_expContractionFlow (γ : ℝ) :
    IsForwardInvariant (expContractionFlow (E := ℝ) γ)
      (positivePersistenceSet (Ici (0 : ℝ)) id) :=
  (isForwardInvariant_Ici_zero_expContractionFlow γ).positivePersistenceSet_of_pos fun _ _ _ _ hx ↦
    by rw [id_eq, expContractionFlow_apply, smul_eq_mul]; exact mul_pos (Real.exp_pos _) hx

/-- Forward invariance of $X_0 = \{0\}$ under `expContractionFlow`. -/
lemma isForwardInvariant_extinctionSet_expContractionFlow (γ : ℝ) :
    IsForwardInvariant (expContractionFlow (E := ℝ) γ) (extinctionSet (Ici (0 : ℝ)) id) :=
  (isForwardInvariant_Ici_zero_expContractionFlow γ).extinctionSet_of_zero fun _ _ _ _ hx ↦
    by rw [id_eq] at hx ⊢; rw [expContractionFlow_apply, smul_eq_mul, hx, mul_zero]

private lemma tendsto_expContractionFlow_one_real (x : ℝ) :
    Tendsto (fun t : ℝ ↦ expContractionFlow (E := ℝ) 1 t x) atTop (𝓝 0) := by
  have h_eq : (fun t : ℝ ↦ expContractionFlow (E := ℝ) 1 t x) =
      fun t : ℝ ↦ x * Real.exp (-1 * t) := by
    ext t; rw [expContractionFlow_apply, smul_eq_mul, mul_comm]
  rw [h_eq]; exact tendsto_const_mul_exp_neg_mul_atTop_nhds_zero zero_lt_one x

private lemma expContractionFlow_zero_fun (x : ℝ) :
    (fun t : ℝ ↦ expContractionFlow (E := ℝ) 0 t x) = fun _ ↦ x := by
  ext t; simp [expContractionFlow_apply]

/-- Negative witness: `expContractionFlow 1` is not uniformly weakly $\mathrm{id}$-persistent. -/
theorem not_isUniformlyWeaklyPersistentOn_expContractionFlow_one :
    ¬ IsUniformlyWeaklyPersistentOn (expContractionFlow (E := ℝ) 1) (Ici 0) id := by
  rintro ⟨ε, hε, hlim⟩
  have h0 : Filter.limsup (fun t ↦ id (expContractionFlow (E := ℝ) 1 t 1)) atTop = 0 :=
    (tendsto_expContractionFlow_one_real 1).limsup_eq
  linarith [hlim 1 zero_le_one zero_lt_one]

/-- Negative witness: `expContractionFlow 1` is not uniformly $\mathrm{id}$-persistent. -/
theorem not_isUniformlyPersistentOn_expContractionFlow_one :
    ¬ IsUniformlyPersistentOn (expContractionFlow (E := ℝ) 1) (Ici 0) id := by
  rintro ⟨ε, hε, hlim⟩
  have h0 : Filter.liminf (fun t ↦ id (expContractionFlow (E := ℝ) 1 t 1)) atTop = 0 :=
    (tendsto_expContractionFlow_one_real 1).liminf_eq
  linarith [hlim 1 zero_le_one zero_lt_one]

/-- Negative witness: $0$ is not weakly $\mathrm{id}$-repelling under `expContractionFlow 1`. -/
theorem not_isWeaklyRhoRepellingPoint_expContractionFlow_one :
    ¬ IsWeaklyRhoRepellingPoint (expContractionFlow (E := ℝ) 1) (Ici 0) id 0 :=
  fun h ↦ h 1 zero_le_one zero_lt_one (tendsto_expContractionFlow_one_real 1)

/-- Negative witness: $\{0\}$ is not weakly $\mathrm{id}$-repelling under `expContractionFlow 1`. -/
theorem not_isWeaklyRhoRepellingSet_expContractionFlow_one :
    ¬ IsWeaklyRhoRepellingSet (expContractionFlow (E := ℝ) 1) (Ici 0) {0} id :=
  fun h ↦ not_isWeaklyRhoRepellingPoint_expContractionFlow_one
    (isWeaklyRhoRepellingSet_singleton_iff.mp h)

/-- Positive witness: $0$ is weakly $\mathrm{id}$-repelling under `expContractionFlow 0`. -/
theorem isWeaklyRhoRepellingPoint_expContractionFlow_zero :
    IsWeaklyRhoRepellingPoint (expContractionFlow (E := ℝ) 0) (Ici 0) id 0 := by
  intro x _ hx htend; rw [expContractionFlow_zero_fun] at htend
  exact absurd (tendsto_nhds_unique tendsto_const_nhds htend) hx.ne'

/-- Positive witness: $\{0\}$ is weakly $\mathrm{id}$-repelling under `expContractionFlow 0`. -/
theorem isWeaklyRhoRepellingSet_expContractionFlow_zero :
    IsWeaklyRhoRepellingSet (expContractionFlow (E := ℝ) 0) (Ici 0) {0} id :=
  isWeaklyRhoRepellingSet_singleton_iff.mpr isWeaklyRhoRepellingPoint_expContractionFlow_zero

/-- Separation witness: `expContractionFlow 0` is not uniformly weakly $\mathrm{id}$-persistent. -/
theorem not_isUniformlyWeaklyPersistentOn_expContractionFlow_zero :
    ¬ IsUniformlyWeaklyPersistentOn (expContractionFlow (E := ℝ) 0) (Ici 0) id := by
  rintro ⟨ε, hε, hlim⟩
  have hsup : Filter.limsup (fun t ↦ id (expContractionFlow (E := ℝ) 0 t (ε / 2)))
      atTop = ε / 2 := by simp only [id_def, expContractionFlow_zero_fun, Filter.limsup_const]
  linarith [hlim (ε / 2) (half_pos hε).le (half_pos hε)]

/-- Separation witness: `expContractionFlow 0` is not uniformly $\mathrm{id}$-persistent. -/
theorem not_isUniformlyPersistentOn_expContractionFlow_zero :
    ¬ IsUniformlyPersistentOn (expContractionFlow (E := ℝ) 0) (Ici 0) id := by
  rintro ⟨ε, hε, hlim⟩
  have hinf : Filter.liminf (fun t ↦ id (expContractionFlow (E := ℝ) 0 t (ε / 2)))
      atTop = ε / 2 := by simp only [id_def, expContractionFlow_zero_fun, Filter.liminf_const]
  linarith [hlim (ε / 2) (half_pos hε).le (half_pos hε)]

/-- Positive witness: `expContractionFlow 0` is uniformly $\mathrm{id}$-persistent on
$[1, \infty)$. -/
theorem isUniformlyPersistentOn_expContractionFlow_zero_Ici_one :
    IsUniformlyPersistentOn (expContractionFlow (E := ℝ) 0) (Ici 1) id := by
  refine ⟨1 / 2, by norm_num, fun x hx _ ↦ ?_⟩
  simp only [id_def, expContractionFlow_zero_fun, Filter.liminf_const]; linarith [mem_Ici.mp hx]

/-- Positive witness: `expContractionFlow 0` is uniformly weakly $\mathrm{id}$-persistent on
$[1, \infty)$. -/
theorem isUniformlyWeaklyPersistentOn_expContractionFlow_zero_Ici_one :
    IsUniformlyWeaklyPersistentOn (expContractionFlow (E := ℝ) 0) (Ici 1) id :=
  isUniformlyPersistentOn_expContractionFlow_zero_Ici_one.isUniformlyWeaklyPersistentOn
    fun x _ _ ↦ ⟨x, eventually_map.mpr <| Eventually.of_forall fun _ ↦ by
      rw [id_eq, expContractionFlow_apply, neg_zero, zero_mul, Real.exp_zero, one_smul]⟩

private lemma tendsto_atTop_expContractionFlow_neg_one {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ expContractionFlow (E := ℝ) (-1) t x) atTop atTop := by
  have h_eq : (fun t : ℝ ↦ expContractionFlow (E := ℝ) (-1) t x) =
      fun t : ℝ ↦ Real.exp t * x := by ext t; simp [expContractionFlow_apply]
  rw [h_eq]; exact Real.tendsto_exp_atTop.atTop_mul_const hx

/-- Positive witness: $0$ is weakly $\mathrm{id}$-repelling under `expContractionFlow (-1)`. -/
theorem isWeaklyRhoRepellingPoint_expContractionFlow_neg_one :
    IsWeaklyRhoRepellingPoint (expContractionFlow (E := ℝ) (-1)) (Ici 0) id 0 := by
  intro x _ hx htend
  have hev1 := (tendsto_atTop_expContractionFlow_neg_one hx).eventually_ge_atTop 1
  have hev2 : ∀ᶠ t : ℝ in atTop, expContractionFlow (E := ℝ) (-1) t x < 1 :=
    (Metric.tendsto_nhds.mp htend) 1 zero_lt_one |>.mono fun _ h ↦ by
      rw [Real.dist_eq, sub_zero, abs_lt] at h; exact h.2
  obtain ⟨_, h1, h2⟩ := (hev1.and hev2).exists; exact not_lt_of_ge h1 h2

/-- Positive witness: $\{0\}$ is weakly $\mathrm{id}$-repelling under `expContractionFlow (-1)`. -/
theorem isWeaklyRhoRepellingSet_expContractionFlow_neg_one :
    IsWeaklyRhoRepellingSet (expContractionFlow (E := ℝ) (-1)) (Ici 0) {0} id :=
  isWeaklyRhoRepellingSet_singleton_iff.mpr isWeaklyRhoRepellingPoint_expContractionFlow_neg_one

/-- Positive witness: `expContractionFlow (-1)` with $\rho(x) = \min(x, 1)$ is uniformly
persistent. -/
theorem isUniformlyPersistentOn_expContractionFlow_neg_one_min :
    IsUniformlyPersistentOn (expContractionFlow (E := ℝ) (-1)) (Ici 0) (fun x ↦ min x 1) := by
  refine ⟨1 / 2, by norm_num, fun x _ hx ↦ ?_⟩
  have ht : Tendsto (fun t : ℝ ↦ min (expContractionFlow (E := ℝ) (-1) t x) 1) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((tendsto_atTop_expContractionFlow_neg_one
      (lt_min_iff.mp hx).1).eventually_ge_atTop 1 |>.mono fun _ h ↦ (min_eq_right h).symm)
  rw [ht.liminf_eq]; norm_num

/-- Positive witness: `expContractionFlow (-1)` with $\rho(x) = \min(x, 1)$ is uniformly weakly
persistent. -/
theorem isUniformlyWeaklyPersistentOn_expContractionFlow_neg_one_min :
    IsUniformlyWeaklyPersistentOn (expContractionFlow (E := ℝ) (-1)) (Ici 0) (fun x ↦ min x 1) :=
  isUniformlyPersistentOn_expContractionFlow_neg_one_min.isUniformlyWeaklyPersistentOn
    fun _ _ _ ↦ ⟨1, eventually_map.mpr <| Eventually.of_forall fun _ ↦ min_le_right _ 1⟩

/-- Positive normed-space witness with $\rho(x) = \min(\|x\|, 1)$. -/
theorem isUniformlyPersistentOn_expContractionFlow_neg_one_norm_min
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsUniformlyPersistentOn (expContractionFlow (E := E) (-1)) univ (fun x ↦ min ‖x‖ 1) := by
  refine ⟨1 / 2, by norm_num, fun x _ hx ↦ ?_⟩
  have htend_norm : Tendsto (fun t : ℝ ↦ ‖expContractionFlow (E := E) (-1) t x‖) atTop atTop := by
    have h_eq : (fun t : ℝ ↦ ‖expContractionFlow (E := E) (-1) t x‖) =
        fun t : ℝ ↦ Real.exp t * ‖x‖ := by ext t; rw [norm_expContractionFlow, neg_neg, one_mul]
    rw [h_eq]; exact Real.tendsto_exp_atTop.atTop_mul_const (lt_min_iff.mp hx).1
  have htend_min : Tendsto (fun t : ℝ ↦ min ‖expContractionFlow (E := E) (-1) t x‖ 1)
      atTop (𝓝 1) :=
    tendsto_const_nhds.congr'
      (htend_norm.eventually_ge_atTop 1 |>.mono fun _ h ↦ (min_eq_right h).symm)
  rw [htend_min.liminf_eq]; norm_num

end PersistenceWitnesses
end Dynamics.Semigroup
