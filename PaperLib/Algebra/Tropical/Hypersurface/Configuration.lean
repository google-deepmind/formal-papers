module

public import PaperLib.Algebra.Tropical.Hypersurface.Defs

import Mathlib.Algebra.BigOperators.WithTop
import Mathlib.Algebra.Tropical.BigOperators

/-!
# Configuration-Indexed Tropical Hypersurfaces, Normal Cell Cones, and Polynomial Bridges

This module develops configuration-indexed tropical evaluations, active maximizers, normal cell
cones, invariance laws, and bidirectional bridges with support-indexed `TropicalPolynomial` over
$\mathbb{R}^n$:

1. **Configuration-Indexed Tropical Evaluation and Normal Cell Cones**:
   `intConfigToReal`, `tropTermEval`, `maxTropEval`, `IsTropMaximizer`, `tropConfigHypersurface`,
   `zeroTropConfigHypersurface`, `tropSystemSolutionSet`, `polyhedralLiftPoint`, `normalCellCone`,
   edge-hyperplane equations, normal cell convexity and closedness, negation transport
   `negRingEquivMinTropical_maxTropEval`, and shift/positive-scaling invariance.
2. **Bidirectional Configuration-Polynomial Bridges**:
   `ofConfig`, `supportFinsetOfSet`, `supportConfig`, `coeffConfig`, identifying configuration
   hypersurfaces, evaluations, and normal cell cones with support-indexed tropical polynomials.

## Main declarations

- `TropicalPolynomial.intConfigToReal`, `TropicalPolynomial.tropTermEval`,
  `TropicalPolynomial.maxTropEval`, `TropicalPolynomial.IsTropMaximizer`,
  `TropicalPolynomial.tropConfigHypersurface`, `TropicalPolynomial.zeroTropConfigHypersurface`,
  `TropicalPolynomial.tropSystemSolutionSet`, `TropicalPolynomial.polyhedralLiftPoint`,
  `TropicalPolynomial.normalCellCone`
- `TropicalPolynomial.ofConfig`, `TropicalPolynomial.supportFinsetOfSet`,
  `TropicalPolynomial.supportConfig`, `TropicalPolynomial.coeffConfig`,
  `TropicalPolynomial.hypersurface_ofConfig`, `TropicalPolynomial.closedCell_ofConfig`,
  `TropicalPolynomial.tropConfigHypersurface_supportConfig`,
  `TropicalPolynomial.normalCellCone_supportConfig`

## References

* Shelby Cox, Mark Curiel, *The tropical polytope is the set of all weighted tropical
  Fermat-Weber points*, arXiv:2310.07732 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ConfigurationIndexedTropical

open Set

namespace TropicalPolynomial

variable {n m k : ℕ}

private lemma continuous_dotProduct_const (v : Fin n → ℝ) :
    Continuous (fun x : Fin n → ℝ ↦ dotProduct v x) :=
  continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i)

/-- Cast an integer exponent configuration $A : \mathrm{Fin}\,m \to \mathbb{Z}^n$ into
$\mathbb{R}^n$ via `intVecToReal`. -/
def intConfigToReal (A : Fin m → Fin n → ℤ) : Fin m → Fin n → ℝ := fun j ↦ intVecToReal (A j)

/-- Defining formula for `intConfigToReal`. -/
lemma intConfigToReal_def (A : Fin m → Fin n → ℤ) (j : Fin m) :
    intConfigToReal A j = intVecToReal (A j) := rfl

/-- Entrywise evaluation formula for `intConfigToReal`. -/
@[simp, grind =] lemma intConfigToReal_apply (A : Fin m → Fin n → ℤ) (j : Fin m) (i : Fin n) :
    intConfigToReal A j i = (A j i : ℝ) := rfl

/-- Affine tropical term evaluation $\tau_{A,\omega}(x, j) = \omega_j + \langle A_j, x \rangle$. -/
def tropTermEval (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m) : ℝ :=
  ω j + dotProduct (A j) x

/-- Pointwise evaluation formula for `tropTermEval`. -/
@[simp, grind =] lemma tropTermEval_apply (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin m) : tropTermEval A ω x j = ω j + dotProduct (A j) x := rfl

/-- Configuration-indexed tropical polynomial evaluation in `MaxTropical (WithBot ℝ)`. -/
noncomputable def maxTropEval (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    MaxTropical (WithBot ℝ) :=
  ∑ j : Fin m, MaxTropical.trop ((tropTermEval A ω x j : ℝ) : WithBot ℝ)

/-- Pointwise evaluation formula for `maxTropEval`. -/
@[simp, grind =] lemma maxTropEval_apply (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    maxTropEval A ω x =
      ∑ j : Fin m, MaxTropical.trop ((tropTermEval A ω x j : ℝ) : WithBot ℝ) := rfl

/-- On an empty configuration (`m = 0`), `maxTropEval` equals the tropical zero `0`. -/
lemma maxTropEval_fin_zero (A : Fin 0 → Fin n → ℝ) (ω : Fin 0 → ℝ) (x : Fin n → ℝ) :
    maxTropEval A ω x = 0 := Finset.sum_empty

/-- Active tropical maximizer predicate $\forall r,\; \omega_r + \langle A_r, x \rangle \le
\omega_j + \langle A_j, x \rangle$. -/
def IsTropMaximizer (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m) : Prop :=
  ∀ r : Fin m, ω r + dotProduct (A r) x ≤ ω j + dotProduct (A j) x

/-- Equivalence unfolding `TropicalPolynomial.IsTropMaximizer`. -/
@[simp, grind =] lemma isTropMaximizer_iff {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ}
    {x : Fin n → ℝ} {j : Fin m} :
    IsTropMaximizer A ω x j ↔ ∀ r : Fin m, ω r + dotProduct (A r) x ≤ ω j + dotProduct (A j) x :=
  Iff.rfl

/-- Configuration-indexed tropical hypersurface $T(A, \omega) \subseteq \mathbb{R}^n$. -/
def tropConfigHypersurface (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) : Set (Fin n → ℝ) :=
  {x | ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ IsTropMaximizer A ω x j₁ ∧ IsTropMaximizer A ω x j₂}

/-- Defining formula for `tropConfigHypersurface`. -/
lemma tropConfigHypersurface_def (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) :
    tropConfigHypersurface A ω =
      {x | ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ IsTropMaximizer A ω x j₁ ∧ IsTropMaximizer A ω x j₂} := rfl

/-- Membership characterization for `tropConfigHypersurface`. -/
@[simp, grind =] lemma mem_tropConfigHypersurface_iff {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ}
    {x : Fin n → ℝ} : x ∈ tropConfigHypersurface A ω ↔
      ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧ IsTropMaximizer A ω x j₁ ∧ IsTropMaximizer A ω x j₂ := Iff.rfl

/-- Zero-coefficient tropical configuration hypersurface $T(A) = T(A, 0) \subseteq
\mathbb{R}^n$. -/
def zeroTropConfigHypersurface (A : Fin m → Fin n → ℝ) : Set (Fin n → ℝ) :=
  tropConfigHypersurface A 0

/-- Defining formula for `zeroTropConfigHypersurface`. -/
lemma zeroTropConfigHypersurface_def (A : Fin m → Fin n → ℝ) :
    zeroTropConfigHypersurface A = tropConfigHypersurface A 0 := rfl

/-- Membership characterization for `zeroTropConfigHypersurface`. -/
@[simp, grind =] lemma mem_zeroTropConfigHypersurface_iff {A : Fin m → Fin n → ℝ} {x : Fin n → ℝ} :
    x ∈ zeroTropConfigHypersurface A ↔ x ∈ tropConfigHypersurface A 0 := Iff.rfl

/-- Common solution set $\bigcap_{i : \mathrm{Fin}\,k} T(A_i, \omega_i)$ of a finite system of
configuration-indexed tropical hypersurfaces. -/
def tropSystemSolutionSet {m : Fin k → ℕ} (A : ∀ i : Fin k, Fin (m i) → Fin n → ℝ)
    (ω : ∀ i : Fin k, Fin (m i) → ℝ) : Set (Fin n → ℝ) :=
  ⋂ i : Fin k, tropConfigHypersurface (A i) (ω i)

/-- Membership in `tropSystemSolutionSet A ω` holds iff `x ∈ tropConfigHypersurface (A i) (ω i)`
for every `i`. -/
@[simp] lemma mem_tropSystemSolutionSet_iff {m : Fin k → ℕ}
    {A : ∀ i : Fin k, Fin (m i) → Fin n → ℝ} {ω : ∀ i : Fin k, Fin (m i) → ℝ} {x : Fin n → ℝ} :
    x ∈ tropSystemSolutionSet A ω ↔ ∀ i : Fin k, x ∈ tropConfigHypersurface (A i) (ω i) :=
  Set.mem_iInter

/-- Tropicalizing a single affine term `tropTermEval A ω x j` factors as a tropical monomial
product. -/
lemma trop_tropTermEval_eq_mul_prod (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin m) :
    MaxTropical.trop ((tropTermEval A ω x j : ℝ) : WithBot ℝ) =
      MaxTropical.trop ((ω j : ℝ) : WithBot ℝ) *
        ∏ i : Fin n, MaxTropical.trop ((A j i * x i : ℝ) : WithBot ℝ) := by
  apply MaxTropical.untrop_injective
  simp only [tropTermEval_apply, dotProduct, MaxTropical.untrop_mul, MaxTropical.untrop_trop,
    MaxTropical.untrop_prod]
  rw [← WithBot.coe_sum, ← WithBot.coe_add]

/-- Expansion of `maxTropEval` as the finite sum of tropical monomial products. -/
theorem maxTropEval_eq_sum_mul_prod (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    maxTropEval A ω x =
      ∑ j : Fin m, MaxTropical.trop ((ω j : ℝ) : WithBot ℝ) *
        ∏ i : Fin n, MaxTropical.trop ((A j i * x i : ℝ) : WithBot ℝ) := by
  simp_rw [maxTropEval_apply, trop_tropTermEval_eq_mul_prod]

/-- Untropicalizing `maxTropEval A ω x` yields the finite `WithBot ℝ` supremum of term values. -/
lemma untrop_maxTropEval_eq_sup (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    MaxTropical.untrop (maxTropEval A ω x) =
      Finset.univ.sup (fun j : Fin m ↦ ((tropTermEval A ω x j : ℝ) : WithBot ℝ)) := by
  rw [maxTropEval_apply, MaxTropical.Finset.untrop_sum']; rfl

/-- On a nonempty configuration, untropicalizing `maxTropEval A ω x` yields the `WithBot ℝ` cast
of the real finite supremum `Finset.univ.sup'`. -/
lemma untrop_maxTropEval_eq_coe_sup' [Nonempty (Fin m)] (A : Fin m → Fin n → ℝ)
    (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    MaxTropical.untrop (maxTropEval A ω x) =
      ((Finset.univ.sup' Finset.univ_nonempty (tropTermEval A ω x) : ℝ) : WithBot ℝ) := by
  rw [untrop_maxTropEval_eq_sup, Finset.coe_sup']; rfl

/-- Every tropicalized term value is bounded above by `maxTropEval A ω x`. -/
lemma trop_tropTermEval_le_maxTropEval (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ)
    (x : Fin n → ℝ) (j : Fin m) :
    MaxTropical.trop ((tropTermEval A ω x j : ℝ) : WithBot ℝ) ≤ maxTropEval A ω x := by
  rw [← MaxTropical.untrop_le_iff, MaxTropical.untrop_trop, untrop_maxTropEval_eq_sup]
  exact Finset.le_sup (f := fun k : Fin m ↦ ((tropTermEval A ω x k : ℝ) : WithBot ℝ))
    (Finset.mem_univ j)

/-- An index $j \in \mathrm{Fin}\,m$ satisfies `IsTropMaximizer` at $x$ iff its tropicalized term
equals `maxTropEval A ω x`. -/
theorem isTropMaximizer_iff_trop_eq_maxTropEval {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ}
    {x : Fin n → ℝ} {j : Fin m} :
    IsTropMaximizer A ω x j ↔
      MaxTropical.trop ((tropTermEval A ω x j : ℝ) : WithBot ℝ) = maxTropEval A ω x := by
  rw [le_antisymm_iff, and_iff_right (trop_tropTermEval_le_maxTropEval A ω x j),
    ← MaxTropical.untrop_le_iff, MaxTropical.untrop_trop, untrop_maxTropEval_eq_sup,
    Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, WithBot.coe_le_coe, tropTermEval_apply,
    isTropMaximizer_iff]

/-- Semiring characterization of `tropConfigHypersurface`: $x \in T(A, \omega)$ iff two distinct
indices attain `maxTropEval A ω x`. -/
theorem mem_tropConfigHypersurface_iff_exists_ne_trop_eq_maxTropEval
    {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ} {x : Fin n → ℝ} :
    x ∈ tropConfigHypersurface A ω ↔ ∃ j₁ j₂ : Fin m, j₁ ≠ j₂ ∧
      MaxTropical.trop ((tropTermEval A ω x j₁ : ℝ) : WithBot ℝ) = maxTropEval A ω x ∧
      MaxTropical.trop ((tropTermEval A ω x j₂ : ℝ) : WithBot ℝ) = maxTropEval A ω x := by
  simp_rw [mem_tropConfigHypersurface_iff, isTropMaximizer_iff_trop_eq_maxTropEval]

/-- Negation semiring isomorphism transports `maxTropEval` to the min-plus tropical sum. -/
theorem negRingEquivMinTropical_maxTropEval (A : Fin m → Fin n → ℝ)
    (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    MaxTropical.negRingEquivMinTropical (maxTropEval A ω x) =
      ∑ j : Fin m, MinTropical.trop ((-tropTermEval A ω x j : ℝ) : WithTop ℝ) := by
  rw [maxTropEval_apply, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ MaxTropical.negRingEquivMinTropical_apply_coe _

/-- Whenever $\mathrm{Fin}\,m$ is nonempty, every $x \in \mathbb{R}^n$ admits an active
maximizer. -/
theorem exists_isTropMaximizer [Nonempty (Fin m)] (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ)
    (x : Fin n → ℝ) : ∃ j : Fin m, IsTropMaximizer A ω x j := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
    (fun k : Fin m ↦ ω k + dotProduct (A k) x) Finset.univ_nonempty
  exact ⟨j, fun k ↦ hj k (Finset.mem_univ k)⟩

/-- Any two active tropical maximizers at $x$ attain equal affine term values. -/
lemma eq_of_isTropMaximizer {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ} {x : Fin n → ℝ}
    {j₁ j₂ : Fin m} (h₁ : IsTropMaximizer A ω x j₁) (h₂ : IsTropMaximizer A ω x j₂) :
    ω j₁ + dotProduct (A j₁) x = ω j₂ + dotProduct (A j₂) x := le_antisymm (h₂ j₁) (h₁ j₂)

/-- Edge-hyperplane duality: simultaneous active maximizers $j_1, j_2$ satisfy
$\langle A_{j_2} - A_{j_1}, x \rangle = \omega_{j_1} - \omega_{j_2}$. -/
theorem dotProduct_sub_eq_of_isTropMaximizer {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ}
    {x : Fin n → ℝ} {j₁ j₂ : Fin m} (h₁ : IsTropMaximizer A ω x j₁)
    (h₂ : IsTropMaximizer A ω x j₂) :
    dotProduct (A j₂ - A j₁) x = ω j₁ - ω j₂ := by
  have heq := eq_of_isTropMaximizer h₁ h₂; rw [sub_dotProduct]; linarith

/-- Converse of edge-hyperplane duality. -/
theorem isTropMaximizer_of_dotProduct_sub_eq {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ}
    {x : Fin n → ℝ} {j₁ j₂ : Fin m} (h₁ : IsTropMaximizer A ω x j₁)
    (heq : dotProduct (A j₂ - A j₁) x = ω j₁ - ω j₂) : IsTropMaximizer A ω x j₂ := by
  intro r; have hr := h₁ r; rw [sub_dotProduct] at heq; linarith

/-- Two-point tropical hypersurface equation
$\langle A_1 - A_0, x \rangle = \omega_0 - \omega_1$. -/
theorem mem_tropConfigHypersurface_fin_two_iff (A : Fin 2 → Fin n → ℝ) (ω : Fin 2 → ℝ)
    (x : Fin n → ℝ) :
    x ∈ tropConfigHypersurface A ω ↔ dotProduct (A 1 - A 0) x = ω 0 - ω 1 := by
  refine ⟨fun ⟨j₁, j₂, hne, h₁, h₂⟩ ↦ ?_, fun heq ↦ ?_⟩
  · fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · exact dotProduct_sub_eq_of_isTropMaximizer h₁ h₂
    · exact dotProduct_sub_eq_of_isTropMaximizer h₂ h₁
    · exact absurd rfl hne
  · rw [sub_dotProduct] at heq
    refine ⟨0, 1, by decide, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;> dsimp <;> linarith

/-- Polyhedral lift point $(A_j, \omega_j) \in \mathbb{R}^{n+1}$. -/
def polyhedralLiftPoint (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (j : Fin m) : Fin (n + 1) → ℝ :=
  Fin.snoc (A j) (ω j)

/-- Defining formula for `polyhedralLiftPoint`. -/
lemma polyhedralLiftPoint_def (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (j : Fin m) :
    polyhedralLiftPoint A ω j = Fin.snoc (A j) (ω j) := rfl

/-- First $n$ coordinates of `polyhedralLiftPoint A ω j` recover `A j`. -/
@[simp] lemma polyhedralLiftPoint_castSucc (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (j : Fin m)
    (i : Fin n) : polyhedralLiftPoint A ω j (Fin.castSucc i) = A j i := by
  simp [polyhedralLiftPoint]

/-- Last coordinate of `polyhedralLiftPoint A ω j` recovers `ω j`. -/
@[simp] lemma polyhedralLiftPoint_last (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (j : Fin m) :
    polyhedralLiftPoint A ω j (Fin.last n) = ω j := by simp [polyhedralLiftPoint]

/-- Polyhedral normal cell $C_{A,\omega}(S) = \{x \mid \forall j \in S,\;
\mathrm{IsTropMaximizer}\,A\,\omega\,x\,j\}$. -/
def normalCellCone (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (S : Set (Fin m)) : Set (Fin n → ℝ) :=
  {x | ∀ j ∈ S, IsTropMaximizer A ω x j}

/-- Defining formula for `normalCellCone`. -/
lemma normalCellCone_def (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (S : Set (Fin m)) :
    normalCellCone A ω S = {x | ∀ j ∈ S, IsTropMaximizer A ω x j} := rfl

/-- Membership characterization for `normalCellCone`. -/
@[simp, grind =] lemma mem_normalCellCone_iff {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ}
    {S : Set (Fin m)} {x : Fin n → ℝ} :
    x ∈ normalCellCone A ω S ↔ ∀ j ∈ S, IsTropMaximizer A ω x j := Iff.rfl

/-- Every normal cell cone $C_{A,\omega}(S) \subseteq \mathbb{R}^n$ is convex. -/
theorem convex_normalCellCone (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (S : Set (Fin m)) :
    Convex ℝ (normalCellCone A ω S) := by
  intro x hx y hy a b ha hb hab j hj r
  have ha' := mul_le_mul_of_nonneg_left (hx j hj r) ha
  have hb' := mul_le_mul_of_nonneg_left (hy j hj r) hb
  have habr : (a + b) * ω r = ω r := by rw [hab, one_mul]
  have habj : (a + b) * ω j = ω j := by rw [hab, one_mul]
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; linarith

/-- Every normal cell cone $C_{A,\omega}(S) \subseteq \mathbb{R}^n$ is topologically closed. -/
theorem isClosed_normalCellCone (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (S : Set (Fin m)) :
    IsClosed (normalCellCone A ω S) := by
  have h_eq : normalCellCone A ω S =
      ⋂ j ∈ S, ⋂ r : Fin m, {x : Fin n → ℝ | ω r + dotProduct (A r) x ≤ ω j + dotProduct (A j) x} :=
    by ext x; simp [normalCellCone, IsTropMaximizer]
  rw [h_eq]
  exact isClosed_biInter fun j _ ↦ isClosed_iInter fun r ↦ isClosed_le
    (continuous_const.add (continuous_dotProduct_const (A r)))
    (continuous_const.add (continuous_dotProduct_const (A j)))

/-- Decomposition of $T(A, \omega)$ into pair normal cell cones over distinct index pairs. -/
theorem tropConfigHypersurface_eq_biUnion_normalCellCone (A : Fin m → Fin n → ℝ)
    (ω : Fin m → ℝ) :
    tropConfigHypersurface A ω =
      ⋃ (j₁ : Fin m) (j₂ : Fin m) (_ : j₁ ≠ j₂), normalCellCone A ω {j₁, j₂} := by
  ext x
  simp only [mem_tropConfigHypersurface_iff, mem_iUnion, mem_normalCellCone_iff, mem_insert_iff,
    mem_singleton_iff, forall_eq_or_imp, forall_eq, exists_prop]

/-- Shifting all coefficients $\omega_r$ by a constant $c$ preserves `IsTropMaximizer`. -/
lemma isTropMaximizer_add_const_iff (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (c : ℝ)
    (x : Fin n → ℝ) (j : Fin m) :
    IsTropMaximizer A (fun r ↦ ω r + c) x j ↔ IsTropMaximizer A ω x j :=
  forall_congr' fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Shifting all coefficients $\omega_j$ by $c \in \mathbb{R}$ leaves `tropConfigHypersurface`
invariant. -/
theorem tropConfigHypersurface_add_const (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) (c : ℝ) :
    tropConfigHypersurface A (fun j ↦ ω j + c) = tropConfigHypersurface A ω := by
  ext x; simp only [mem_tropConfigHypersurface_iff, isTropMaximizer_add_const_iff]

/-- Scaling $(A, \omega)$ by $c > 0$ preserves `IsTropMaximizer`. -/
lemma isTropMaximizer_smul_pos_iff (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) {c : ℝ}
    (hc : 0 < c) (x : Fin n → ℝ) (j : Fin m) :
    IsTropMaximizer (c • A) (c • ω) x j ↔ IsTropMaximizer A ω x j := by
  simp only [isTropMaximizer_iff, Pi.smul_apply, smul_dotProduct, smul_eq_mul]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Scaling $(A, \omega)$ by $c > 0$ leaves `tropConfigHypersurface` invariant. -/
theorem tropConfigHypersurface_smul_pos (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) {c : ℝ}
    (hc : 0 < c) : tropConfigHypersurface (c • A) (c • ω) = tropConfigHypersurface A ω := by
  ext x; simp only [mem_tropConfigHypersurface_iff, isTropMaximizer_smul_pos_iff A ω hc]

end TropicalPolynomial

end ConfigurationIndexedTropical

section ConfigPolynomialBridges

open Set

namespace TropicalPolynomial

variable {n m : ℕ}

/-- Support-indexed `TropicalPolynomial` associated to $(A, \omega)$. -/
noncomputable def ofConfig (A : Fin m → Fin n → ℝ) (ω : Fin m → ℝ) : TropicalPolynomial n where
  support := by classical exact Finset.univ.image A
  coeff w := by classical exact if h : ∃ j : Fin m, A j = w then ω (Classical.choose h) else 0

/-- Membership in `(ofConfig A ω).support` holds iff `w = A j` for some `j`. -/
@[simp, grind =] lemma mem_support_ofConfig {A : Fin m → Fin n → ℝ} {ω : Fin m → ℝ}
    {w : Fin n → ℝ} : w ∈ (ofConfig A ω).support ↔ ∃ j : Fin m, A j = w := by
  classical simp [ofConfig]

/-- For injective $A$, the coefficient of `ofConfig A ω` at $A_j$ equals $\omega_j$. -/
lemma coeff_ofConfig_apply {A : Fin m → Fin n → ℝ} (hA : Function.Injective A)
    (ω : Fin m → ℝ) (j : Fin m) : (ofConfig A ω).coeff (A j) = ω j := by
  have hex : ∃ k : Fin m, A k = A j := ⟨j, rfl⟩
  simp only [ofConfig, dite_eq_left_of_eq_true (eq_true hex)]
  exact congrArg ω (hA (Classical.choose_spec hex))

/-- For injective $A$, monomial evaluation of `ofConfig A ω` agrees with `tropTermEval`. -/
theorem monomialEval_ofConfig {A : Fin m → Fin n → ℝ} (hA : Function.Injective A)
    (ω : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    (ofConfig A ω).monomialEval (A j) x = tropTermEval A ω x j := by
  rw [monomialEval_apply, coeff_ofConfig_apply hA, tropTermEval_apply, dotProduct_comm]

/-- For injective $A$, active monomials of `ofConfig A ω` correspond to active maximizers. -/
theorem mem_activeMonomials_ofConfig_iff {A : Fin m → Fin n → ℝ} (hA : Function.Injective A)
    (ω : Fin m → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    A j ∈ (ofConfig A ω).activeMonomials x ↔ IsTropMaximizer A ω x j := by
  rw [mem_activeMonomials, isTropMaximizer_iff]
  simp only [mem_support_ofConfig, exists_apply_eq_apply, true_and, forall_exists_index,
    forall_apply_eq_imp_iff]
  refine forall_congr' fun k ↦ ?_
  rw [coeff_ofConfig_apply hA, coeff_ofConfig_apply hA, dotProduct_comm x (A k),
    dotProduct_comm x (A j)]

/-- For injective $A$, `(ofConfig A ω).hypersurface = tropConfigHypersurface A ω`. -/
theorem hypersurface_ofConfig {A : Fin m → Fin n → ℝ} (hA : Function.Injective A)
    (ω : Fin m → ℝ) : (ofConfig A ω).hypersurface = tropConfigHypersurface A ω := by
  ext x
  rw [mem_hypersurface_iff, ← Nat.lt_iff_add_one_le, Finset.one_lt_card_iff,
    mem_tropConfigHypersurface_iff]
  refine ⟨fun ⟨w₁, w₂, hw₁, hw₂, hne⟩ ↦ ?_, fun ⟨j₁, j₂, hne, h₁, h₂⟩ ↦ ?_⟩
  · obtain ⟨j₁, rfl⟩ := mem_support_ofConfig.mp (mem_activeMonomials.mp hw₁).1
    obtain ⟨j₂, rfl⟩ := mem_support_ofConfig.mp (mem_activeMonomials.mp hw₂).1
    exact ⟨j₁, j₂, fun h ↦ hne (congrArg A h),
      (mem_activeMonomials_ofConfig_iff hA ω x j₁).mp hw₁,
      (mem_activeMonomials_ofConfig_iff hA ω x j₂).mp hw₂⟩
  · exact ⟨A j₁, A j₂, (mem_activeMonomials_ofConfig_iff hA ω x j₁).mpr h₁,
      (mem_activeMonomials_ofConfig_iff hA ω x j₂).mpr h₂, fun h ↦ hne (hA h)⟩

/-- On nonempty `Fin m`, `eval` of `ofConfig A ω` agrees with `Finset.sup'` of `tropTermEval`. -/
theorem eval_ofConfig_eq_sup' [Nonempty (Fin m)] {A : Fin m → Fin n → ℝ}
    (hA : Function.Injective A) (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    (ofConfig A ω).eval x = Finset.univ.sup' Finset.univ_nonempty (tropTermEval A ω x) := by
  have hne : (ofConfig A ω).support.Nonempty :=
    let ⟨j₀⟩ := ‹Nonempty (Fin m)›; ⟨A j₀, mem_support_ofConfig.mpr ⟨j₀, rfl⟩⟩
  rw [eval_eq_sup' hne]
  refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · obtain ⟨j, rfl⟩ := mem_support_ofConfig.mp hw
    rw [coeff_ofConfig_apply hA, dotProduct_comm x (A j)]
    exact Finset.le_sup' (tropTermEval A ω x) (Finset.mem_univ j)
  · rw [tropTermEval_apply, dotProduct_comm (A j) x, ← coeff_ofConfig_apply hA ω j]
    exact Finset.le_sup' (fun w ↦ (ofConfig A ω).coeff w + dotProduct x w)
      (mem_support_ofConfig.mpr ⟨j, rfl⟩)

/-- Tropicalizing `eval` of `ofConfig A ω` on nonempty `Fin m` recovers `maxTropEval`. -/
theorem trop_eval_ofConfig [Nonempty (Fin m)] {A : Fin m → Fin n → ℝ}
    (hA : Function.Injective A) (ω : Fin m → ℝ) (x : Fin n → ℝ) :
    MaxTropical.trop (((ofConfig A ω).eval x : ℝ) : WithBot ℝ) = maxTropEval A ω x :=
  MaxTropical.untrop_injective <| by
    rw [MaxTropical.untrop_trop, eval_ofConfig_eq_sup' hA, untrop_maxTropEval_eq_coe_sup']

/-- Finite exponent subset $\{A_j \mid j \in S\} \subseteq \mathbb{R}^n$. -/
noncomputable def supportFinsetOfSet (A : Fin m → Fin n → ℝ) (S : Set (Fin m)) :
    Finset (Fin n → ℝ) := by classical exact (Finset.univ.filter (· ∈ S)).image A

/-- Membership in `supportFinsetOfSet A S` holds iff `w = A j` for some `j ∈ S`. -/
@[simp, grind =] lemma mem_supportFinsetOfSet {A : Fin m → Fin n → ℝ} {S : Set (Fin m)}
    {w : Fin n → ℝ} : w ∈ supportFinsetOfSet A S ↔ ∃ j ∈ S, A j = w := by
  classical simp [supportFinsetOfSet]

/-- For injective $A$,
`(ofConfig A ω).closedCell (supportFinsetOfSet A S) = normalCellCone A ω S`. -/
theorem closedCell_ofConfig {A : Fin m → Fin n → ℝ} (hA : Function.Injective A)
    (ω : Fin m → ℝ) (S : Set (Fin m)) :
    (ofConfig A ω).closedCell (supportFinsetOfSet A S) = normalCellCone A ω S := by
  ext x; rw [mem_closedCell, mem_normalCellCone_iff]
  refine ⟨fun hx j hj k ↦ ?_, fun hx w hw w' hw' ↦ ?_⟩
  · have hle := hx (A j) (mem_supportFinsetOfSet.mpr ⟨j, hj, rfl⟩) (A k)
      (mem_support_ofConfig.mpr ⟨k, rfl⟩)
    rwa [coeff_ofConfig_apply hA, coeff_ofConfig_apply hA, dotProduct_comm x (A k),
      dotProduct_comm x (A j)] at hle
  · obtain ⟨j, hj, rfl⟩ := mem_supportFinsetOfSet.mp hw
    obtain ⟨k, rfl⟩ := mem_support_ofConfig.mp hw'
    rw [coeff_ofConfig_apply hA, coeff_ofConfig_apply hA, dotProduct_comm x (A k),
      dotProduct_comm x (A j)]
    exact hx j hj k

/-- Canonical injective enumeration `Fin f.support.card → Fin n → ℝ` of `f.support`. -/
noncomputable def supportConfig (f : TropicalPolynomial n) : Fin f.support.card → Fin n → ℝ :=
  fun j ↦ (f.support.equivFin.symm j).val

/-- Coefficient tuple `Fin f.support.card → ℝ` induced by `f.coeff` along `f.supportConfig`. -/
noncomputable def coeffConfig (f : TropicalPolynomial n) : Fin f.support.card → ℝ :=
  fun j ↦ f.coeff (f.supportConfig j)

/-- Pointwise evaluation formula for `TropicalPolynomial.coeffConfig`. -/
@[simp] lemma coeffConfig_apply (f : TropicalPolynomial n) (j : Fin f.support.card) :
    f.coeffConfig j = f.coeff (f.supportConfig j) := rfl

/-- `f.supportConfig` is injective. -/
theorem supportConfig_injective (f : TropicalPolynomial n) : Function.Injective f.supportConfig :=
  fun _ _ h ↦ f.support.equivFin.symm.injective (Subtype.ext h)

/-- Term evaluation along `(f.supportConfig, f.coeffConfig)` agrees with `f.monomialEval`. -/
theorem tropTermEval_supportConfig (f : TropicalPolynomial n) (x : Fin n → ℝ)
    (j : Fin f.support.card) :
    tropTermEval f.supportConfig f.coeffConfig x j = f.monomialEval (f.supportConfig j) x := by
  simp [tropTermEval, coeffConfig, dotProduct_comm]

/-- Active maximizers of `(f.supportConfig, f.coeffConfig)` correspond to `f.activeMonomials`. -/
theorem isTropMaximizer_supportConfig_iff (f : TropicalPolynomial n) (x : Fin n → ℝ)
    (j : Fin f.support.card) :
    IsTropMaximizer f.supportConfig f.coeffConfig x j ↔
      f.supportConfig j ∈ f.activeMonomials x := by
  rw [isTropMaximizer_iff, mem_activeMonomials]
  refine ⟨fun h ↦ ⟨(f.support.equivFin.symm j).property, fun w' hw' ↦ ?_⟩, fun h k ↦ ?_⟩
  · have h' := h (f.support.equivFin ⟨w', hw'⟩)
    simp only [supportConfig, coeffConfig, Equiv.symm_apply_apply] at h'
    rwa [dotProduct_comm x w', dotProduct_comm x]
  · simpa only [coeffConfig, dotProduct_comm] using
      h.2 (f.supportConfig k) (f.support.equivFin.symm k).property

/-- `tropConfigHypersurface f.supportConfig f.coeffConfig = f.hypersurface`. -/
theorem tropConfigHypersurface_supportConfig (f : TropicalPolynomial n) :
    tropConfigHypersurface f.supportConfig f.coeffConfig = f.hypersurface := by
  rw [← hypersurface_ofConfig f.supportConfig_injective]
  have hsup : (ofConfig f.supportConfig f.coeffConfig).support = f.support := by
    ext w; rw [mem_support_ofConfig]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (f.support.equivFin.symm j).property,
      fun hw ↦ ⟨f.support.equivFin ⟨w, hw⟩, by simp [supportConfig]⟩⟩
  ext x; simp only [mem_hypersurface_iff]
  have hact : (ofConfig f.supportConfig f.coeffConfig).activeMonomials x = f.activeMonomials x := by
    ext w; simp only [mem_activeMonomials, hsup]
    refine and_congr_right fun hw ↦ forall_congr' fun w' ↦ imp_congr_right fun hw' ↦ ?_
    obtain ⟨j, rfl⟩ : ∃ j, f.supportConfig j = w :=
      ⟨f.support.equivFin ⟨w, hw⟩, by simp [supportConfig]⟩
    obtain ⟨k, rfl⟩ : ∃ k, f.supportConfig k = w' :=
      ⟨f.support.equivFin ⟨w', hw'⟩, by simp [supportConfig]⟩
    rw [coeff_ofConfig_apply f.supportConfig_injective,
      coeff_ofConfig_apply f.supportConfig_injective]; rfl
  rw [hact]

/-- When `f.support` is nonempty, tropicalizing `f.eval x` recovers `maxTropEval`. -/
theorem trop_eval_eq_maxTropEval_supportConfig (f : TropicalPolynomial n)
    (hf : f.support.Nonempty) (x : Fin n → ℝ) :
    MaxTropical.trop ((f.eval x : ℝ) : WithBot ℝ) =
      maxTropEval f.supportConfig f.coeffConfig x := by
  have : Nonempty (Fin f.support.card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hf)
  apply MaxTropical.untrop_injective
  rw [MaxTropical.untrop_trop, untrop_maxTropEval_eq_coe_sup', WithBot.coe_inj, eval_eq_sup' hf]
  refine le_antisymm (Finset.sup'_le _ _ fun w hw ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · have hj : f.supportConfig (f.support.equivFin ⟨w, hw⟩) = w := by simp [supportConfig]
    simpa only [tropTermEval_apply, coeffConfig, hj, dotProduct_comm] using
      Finset.le_sup' (tropTermEval f.supportConfig f.coeffConfig x)
        (Finset.mem_univ (f.support.equivFin ⟨w, hw⟩))
  · rw [tropTermEval_apply, coeffConfig, dotProduct_comm]
    exact Finset.le_sup' (fun w ↦ f.coeff w + dotProduct x w) (f.support.equivFin.symm j).property

/-- For $B \subseteq \mathrm{supp}(f)$, `normalCellCone` on the preimage index set equals
`f.closedCell B`. -/
theorem normalCellCone_supportConfig (f : TropicalPolynomial n) {B : Finset (Fin n → ℝ)}
    (hB : B ⊆ f.support) :
    normalCellCone f.supportConfig f.coeffConfig {j | f.supportConfig j ∈ B} = f.closedCell B := by
  ext x; rw [mem_normalCellCone_iff, mem_closedCell]
  refine ⟨fun hx w hw w' hw' ↦ ?_, fun hx j hj k ↦ ?_⟩
  · have hj : f.supportConfig (f.support.equivFin ⟨w, hB hw⟩) = w := by simp [supportConfig]
    have hm := hx (f.support.equivFin ⟨w, hB hw⟩) (by simpa only [mem_ofPred_eq, hj] using hw)
      (f.support.equivFin ⟨w', hw'⟩)
    simp only [supportConfig, coeffConfig, Equiv.symm_apply_apply] at hm
    rwa [dotProduct_comm x w', dotProduct_comm x w]
  · simpa only [coeffConfig, dotProduct_comm] using
      hx (f.supportConfig j) hj (f.supportConfig k) (f.support.equivFin.symm k).property

end TropicalPolynomial

end ConfigPolynomialBridges
