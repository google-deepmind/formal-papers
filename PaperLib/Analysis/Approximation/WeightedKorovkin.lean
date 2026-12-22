module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Lattice

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Quadratically Weighted Continuous Function Spaces and Gadzhiev's Weighted Korovkin Theorem

Quadratically weighted continuous function spaces $C_{x^2}[0, \infty)$ (`QuadWeightedSpace`) and
$C_{x^2}^*[0, \infty)$ (`QuadWeightedSpace.starSubmodule`), Gadzhiev's (1976) weighted Korovkin
theorem for positive linear operators on $C_{x^2}[0, \infty)$, compact-interval uniform Korovkin
convergence on arbitrary compact subintervals $[a, b] \subseteq [0, \infty)$, and concrete
positive and sharpness witnesses strictly under standard Lean axioms.

## Main declarations
- `ContinuousMap.weightedQuadNorm`, `ContinuousMap.IsQuadBounded`, `ContinuousMap.HasQuadLimit`,
  with definitional, characterization, and algebraic stability lemmas.
- `ContinuousMap.QuadWeightedSpace`, its `FunLike`, `AddCommGroup`, `Module ℝ`, `PartialOrder`,
  `IsOrderedAddMonoid`, `Lattice`, `NormedAddCommGroup`, and `NormedSpace ℝ` instances, together
  with `QuadWeightedSpace.norm_def`, `QuadWeightedSpace.norm_le_iff`,
  `QuadWeightedSpace.abs_apply_le_norm_mul`, `QuadWeightedSpace.apply_sub_le`, and
  `QuadWeightedSpace.abs_apply_le_of_mem`.
- Canonical test monomials `QuadWeightedSpace.one`, `QuadWeightedSpace.id`, `QuadWeightedSpace.sq`,
  the bounded-function embedding `QuadWeightedSpace.ofBounded`, and the weighted-limit submodule
  `QuadWeightedSpace.starSubmodule`.
- `PositiveLinearMap.tendsto_quadWeighted_of_mem_starSubmodule` (Gadzhiev's 1976 weighted
  Korovkin theorem) and `PositiveLinearMap.tendsto_uniformOn_Icc_of_quadWeighted` (with its
  norm-convergence corollary `PositiveLinearMap.tendsto_uniformOn_Icc_of_tendsto_quadWeighted`).
- `PositiveLinearMap.exists_nontrivial_quadWeighted_korovkin_witness` and
  `PositiveLinearMap.exists_posLinearMap_seq_quadWeighted_not_tendsto`.
## References
* Prashantkumar Patel, *Some Approximation Properties of New Families of Positive Linear
  Operators*, arXiv:1904.08635 (2019) (CC0 1.0). -/

@[expose] public section

open Filter Set
open scoped Topology BoundedContinuousFunction

namespace ContinuousMap

section QuadWeightPrimitives

/-- The quadratic weight norm `sup_{x ≥ 0} |f x| / (1 + x ^ 2)` of a function on `[0, ∞)`. -/
noncomputable def weightedQuadNorm (f : Set.Ici (0 : ℝ) → ℝ) : ℝ :=
  sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦ |f x| / (1 + (x : ℝ) ^ 2))

/-- Definitional equation for `ContinuousMap.weightedQuadNorm`. -/
lemma weightedQuadNorm_def (f : Set.Ici (0 : ℝ) → ℝ) :
    weightedQuadNorm f = sSup (Set.range fun x : Set.Ici (0 : ℝ) ↦ |f x| / (1 + (x : ℝ) ^ 2)) :=
  rfl

/-- A function `f : [0, ∞) → ℝ` is quadratically bounded if `|f x| / (1 + x ^ 2)` is uniformly
bounded on `[0, ∞)`. -/
def IsQuadBounded (f : Set.Ici (0 : ℝ) → ℝ) : Prop :=
  ∃ C : ℝ, ∀ x : Set.Ici (0 : ℝ), |f x| ≤ C * (1 + (x : ℝ) ^ 2)

/-- Definitional characterization of `ContinuousMap.IsQuadBounded`. -/
lemma isQuadBounded_iff (f : Set.Ici (0 : ℝ) → ℝ) :
    IsQuadBounded f ↔ ∃ C : ℝ, ∀ x : Set.Ici (0 : ℝ), |f x| ≤ C * (1 + (x : ℝ) ^ 2) :=
  Iff.rfl

/-- A function `f : [0, ∞) → ℝ` has a finite quadratic limit at infinity if
`f x / (1 + x ^ 2)` converges to a finite real limit as `x → ∞`. -/
def HasQuadLimit (f : Set.Ici (0 : ℝ) → ℝ) : Prop :=
  ∃ ℓ : ℝ, Tendsto (fun x : Set.Ici (0 : ℝ) ↦ f x / (1 + (x : ℝ) ^ 2)) atTop (𝓝 ℓ)

/-- Definitional characterization of `ContinuousMap.HasQuadLimit`. -/
lemma hasQuadLimit_iff (f : Set.Ici (0 : ℝ) → ℝ) :
    HasQuadLimit f ↔
      ∃ ℓ : ℝ, Tendsto (fun x : Set.Ici (0 : ℝ) ↦ f x / (1 + (x : ℝ) ^ 2)) atTop (𝓝 ℓ) :=
  Iff.rfl

private lemma one_add_sq_pos (x : ℝ) : 0 < 1 + x ^ 2 := by positivity

private lemma one_add_sq_ne_zero (x : ℝ) : 1 + x ^ 2 ≠ 0 := (one_add_sq_pos x).ne'

/-- Equivalence between `IsQuadBounded f` and upper boundedness of the weighted ratio range. -/
theorem isQuadBounded_iff_bddAbove (f : Set.Ici (0 : ℝ) → ℝ) :
    IsQuadBounded f ↔
      BddAbove (Set.range fun x : Set.Ici (0 : ℝ) ↦ |f x| / (1 + (x : ℝ) ^ 2)) := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨C, ?_⟩, fun ⟨C, hC⟩ ↦ ⟨C, fun x ↦ ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact (div_le_iff₀ (one_add_sq_pos (x : ℝ))).mpr (hC x)
  · exact (div_le_iff₀ (one_add_sq_pos (x : ℝ))).mp (hC ⟨x, rfl⟩)

/-- `weightedQuadNorm f` is always nonnegative. -/
theorem weightedQuadNorm_nonneg (f : Set.Ici (0 : ℝ) → ℝ) : 0 ≤ weightedQuadNorm f :=
  Real.sSup_nonneg <| by rintro _ ⟨x, rfl⟩; exact div_nonneg (abs_nonneg _) (one_add_sq_pos _).le

@[simp, grind =]
theorem weightedQuadNorm_zero : weightedQuadNorm (0 : Set.Ici (0 : ℝ) → ℝ) = 0 :=
  le_antisymm (Real.sSup_le (by rintro _ ⟨x, rfl⟩; simp) le_rfl) (weightedQuadNorm_nonneg 0)

/-- Pointwise weighted ratio bound `|f x| / (1 + x ^ 2) ≤ weightedQuadNorm f` for quadratically
bounded `f`. -/
theorem abs_div_one_add_sq_le_weightedQuadNorm {f : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f)
    (x : Set.Ici (0 : ℝ)) : |f x| / (1 + (x : ℝ) ^ 2) ≤ weightedQuadNorm f :=
  le_csSup ((isQuadBounded_iff_bddAbove f).mp hf) ⟨x, rfl⟩

/-- Pointwise bound `|f x| ≤ weightedQuadNorm f * (1 + x ^ 2)` for quadratically bounded `f`. -/
theorem abs_le_weightedQuadNorm_mul {f : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f)
    (x : Set.Ici (0 : ℝ)) : |f x| ≤ weightedQuadNorm f * (1 + (x : ℝ) ^ 2) :=
  (div_le_iff₀ (one_add_sq_pos (x : ℝ))).mp (abs_div_one_add_sq_le_weightedQuadNorm hf x)

/-- Upper-bound characterization of `weightedQuadNorm f` for quadratically bounded `f`. -/
theorem weightedQuadNorm_le_iff {f : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f) {C : ℝ}
    (hC : 0 ≤ C) :
    weightedQuadNorm f ≤ C ↔ ∀ x : Set.Ici (0 : ℝ), |f x| ≤ C * (1 + (x : ℝ) ^ 2) := by
  refine ⟨fun h x ↦ (abs_le_weightedQuadNorm_mul hf x).trans
      (mul_le_mul_of_nonneg_right h (one_add_sq_pos (x : ℝ)).le), fun h ↦ ?_⟩
  refine Real.sSup_le ?_ hC
  rintro _ ⟨x, rfl⟩
  exact (div_le_iff₀ (one_add_sq_pos (x : ℝ))).mpr (h x)

/-- Negation invariance of `weightedQuadNorm`. -/
@[simp, grind =]
theorem weightedQuadNorm_neg (f : Set.Ici (0 : ℝ) → ℝ) :
    weightedQuadNorm (-f) = weightedQuadNorm f := by
  simp only [weightedQuadNorm_def, Pi.neg_apply, abs_neg]

/-- Absolute homogeneity of `weightedQuadNorm`. -/
@[simp, grind =]
theorem weightedQuadNorm_smul (c : ℝ) (f : Set.Ici (0 : ℝ) → ℝ) :
    weightedQuadNorm (c • f) = |c| * weightedQuadNorm f := by
  rw [weightedQuadNorm_def, weightedQuadNorm_def, ← smul_eq_mul,
    ← Real.sSup_smul_of_nonneg (abs_nonneg c)]
  congr 1; ext r
  simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, Pi.smul_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨|f x| / (1 + (x : ℝ) ^ 2), ⟨x, rfl⟩, ?_⟩,
    fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, ?_⟩⟩
  · rw [← hx, abs_mul, mul_div_assoc]
  · rw [← hx, abs_mul, mul_div_assoc]

/-- Triangle inequality for `weightedQuadNorm` on quadratically bounded functions. -/
theorem weightedQuadNorm_add_le {f g : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f)
    (hg : IsQuadBounded g) :
    weightedQuadNorm (f + g) ≤ weightedQuadNorm f + weightedQuadNorm g := by
  refine Real.sSup_le ?_ (add_nonneg (weightedQuadNorm_nonneg f) (weightedQuadNorm_nonneg g))
  rintro _ ⟨x, rfl⟩
  calc
    |(f + g) x| / (1 + (x : ℝ) ^ 2)
        = |f x + g x| / (1 + (x : ℝ) ^ 2) := rfl
    _ ≤ (|f x| + |g x|) / (1 + (x : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (abs_add_le _ _) (one_add_sq_pos (x : ℝ)).le
    _ = |f x| / (1 + (x : ℝ) ^ 2) + |g x| / (1 + (x : ℝ) ^ 2) := add_div _ _ _
    _ ≤ weightedQuadNorm f + weightedQuadNorm g :=
        add_le_add (abs_div_one_add_sq_le_weightedQuadNorm hf x)
          (abs_div_one_add_sq_le_weightedQuadNorm hg x)

/-- `IsQuadBounded` holds for the zero function. -/
theorem isQuadBounded_zero : IsQuadBounded (0 : Set.Ici (0 : ℝ) → ℝ) := ⟨0, fun x ↦ by simp⟩

/-- `IsQuadBounded` is closed under addition. -/
theorem IsQuadBounded.add {f g : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f)
    (hg : IsQuadBounded g) : IsQuadBounded (f + g) := by
  obtain ⟨C₁, h₁⟩ := hf; obtain ⟨C₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, fun x ↦ ?_⟩
  calc
    |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
    _ ≤ C₁ * (1 + (x : ℝ) ^ 2) + C₂ * (1 + (x : ℝ) ^ 2) := add_le_add (h₁ x) (h₂ x)
    _ = (C₁ + C₂) * (1 + (x : ℝ) ^ 2) := by ring

/-- `IsQuadBounded` is closed under negation. -/
theorem IsQuadBounded.neg {f : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f) :
    IsQuadBounded (-f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun x ↦ by simpa using hC x⟩

/-- `IsQuadBounded` is closed under subtraction. -/
theorem IsQuadBounded.sub {f g : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f)
    (hg : IsQuadBounded g) : IsQuadBounded (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- `IsQuadBounded` is closed under scalar multiplication. -/
theorem IsQuadBounded.smul {f : Set.Ici (0 : ℝ) → ℝ} (c : ℝ) (hf : IsQuadBounded f) :
    IsQuadBounded (c • f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨|c| * C, fun x ↦ ?_⟩
  change |c * f x| ≤ |c| * C * (1 + (x : ℝ) ^ 2)
  rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

/-- `IsQuadBounded` is closed under pointwise supremum. -/
theorem IsQuadBounded.sup {f g : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f)
    (hg : IsQuadBounded g) : IsQuadBounded (f ⊔ g) := by
  obtain ⟨C₁, h₁⟩ := hf; obtain ⟨C₂, h₂⟩ := hg
  refine ⟨max C₁ C₂, fun x ↦ ?_⟩
  have hle1 := (h₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (one_add_sq_pos _).le)
  have hle2 := (h₂ x).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (one_add_sq_pos _).le)
  change |max (f x) (g x)| ≤ max C₁ C₂ * (1 + (x : ℝ) ^ 2)
  rcases max_choice (f x) (g x) with h | h <;> rw [h]
  · exact hle1
  · exact hle2

/-- `IsQuadBounded` is closed under pointwise infimum. -/
theorem IsQuadBounded.inf {f g : Set.Ici (0 : ℝ) → ℝ} (hf : IsQuadBounded f)
    (hg : IsQuadBounded g) : IsQuadBounded (f ⊓ g) := by
  obtain ⟨C₁, h₁⟩ := hf; obtain ⟨C₂, h₂⟩ := hg
  refine ⟨max C₁ C₂, fun x ↦ ?_⟩
  have hle1 := (h₁ x).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (one_add_sq_pos _).le)
  have hle2 := (h₂ x).trans (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (one_add_sq_pos _).le)
  change |min (f x) (g x)| ≤ max C₁ C₂ * (1 + (x : ℝ) ^ 2)
  rcases min_choice (f x) (g x) with h | h <;> rw [h]
  · exact hle1
  · exact hle2

/-- `HasQuadLimit` holds for the zero function. -/
theorem hasQuadLimit_zero : HasQuadLimit (0 : Set.Ici (0 : ℝ) → ℝ) := ⟨0, by simp⟩

/-- `HasQuadLimit` is closed under addition. -/
theorem HasQuadLimit.add {f g : Set.Ici (0 : ℝ) → ℝ} (hf : HasQuadLimit f)
    (hg : HasQuadLimit g) : HasQuadLimit (f + g) := by
  obtain ⟨ℓ₁, h₁⟩ := hf; obtain ⟨ℓ₂, h₂⟩ := hg
  exact ⟨ℓ₁ + ℓ₂, (h₁.add h₂).congr fun x ↦ by simp [Pi.add_apply, add_div]⟩

/-- `HasQuadLimit` is closed under scalar multiplication. -/
theorem HasQuadLimit.smul {f : Set.Ici (0 : ℝ) → ℝ} (c : ℝ) (hf : HasQuadLimit f) :
    HasQuadLimit (c • f) := by
  obtain ⟨ℓ, hℓ⟩ := hf
  exact ⟨c * ℓ, (hℓ.const_mul c).congr fun x ↦ by simp [Pi.smul_apply, mul_div_assoc]⟩

private lemma isCompact_Ici_le (R : ℝ) : IsCompact {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ R} := by
  have heq : {x : Set.Ici (0 : ℝ) | (x : ℝ) ≤ R} =
      ((↑) : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc 0 R := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun hx ↦ ⟨x.property, hx⟩, fun hx ↦ hx.2⟩
  rw [heq]
  exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc

/-- Any continuous function `f : C([0, ∞), ℝ)` with a finite quadratic limit at infinity is
quadratically bounded. -/
theorem isQuadBounded_of_hasQuadLimit (f : C(Set.Ici (0 : ℝ), ℝ)) (hf : HasQuadLimit f) :
    IsQuadBounded f := by
  obtain ⟨ℓ, hℓ⟩ := hf
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp hℓ) 1 one_pos
  have hcont : Continuous (fun x : Set.Ici (0 : ℝ) ↦ |f x| / (1 + (x : ℝ) ^ 2)) := by
    refine (continuous_abs.comp f.continuous).div ?_ fun x ↦ one_add_sq_ne_zero (x : ℝ)
    fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_Ici_le (R : ℝ)).image hcont).bddAbove
  refine ⟨max M (|ℓ| + 1), fun x ↦ ?_⟩
  refine (div_le_iff₀ (one_add_sq_pos (x : ℝ))).mp ?_
  by_cases hxR : R ≤ x
  · have hlt := hR x hxR
    rw [Real.dist_eq] at hlt
    have habs : |f x / (1 + (x : ℝ) ^ 2)| ≤ |ℓ| + 1 := by
      have htri := abs_sub_abs_le_abs_sub (f x / (1 + (x : ℝ) ^ 2)) ℓ; linarith
    rw [abs_div, abs_of_pos (one_add_sq_pos (x : ℝ))] at habs
    exact habs.trans (le_max_right M (|ℓ| + 1))
  · exact (hM ⟨x, le_of_not_ge hxR, rfl⟩).trans (le_max_left M (|ℓ| + 1))

end QuadWeightPrimitives

/-! ### The Quadratically Weighted Space $C_{x^2}[0, \infty)$ -/

/-- The quadratically weighted continuous function space $C_{x^2}[0, \infty)$ consisting of
continuous functions `f : [0, ∞) → ℝ` with `sup_{x ≥ 0} |f x| / (1 + x ^ 2) < ∞`. -/
@[ext]
structure QuadWeightedSpace where
  /-- The underlying continuous map on `[0, ∞)`. -/
  toContinuousMap : C(Set.Ici (0 : ℝ), ℝ)
  /-- Quadratic growth bound `∃ C, ∀ x ≥ 0, |f x| ≤ C * (1 + x ^ 2)`. -/
  bounded' : IsQuadBounded toContinuousMap

namespace QuadWeightedSpace

/-- Function coercion viewing `f : QuadWeightedSpace` as a function `[0, ∞) → ℝ`. -/
instance : FunLike QuadWeightedSpace (Set.Ici (0 : ℝ)) ℝ where
  coe f := f.toContinuousMap
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

/-- `QuadWeightedSpace` functions are continuous maps on `[0, ∞)`. -/
instance : ContinuousMapClass QuadWeightedSpace (Set.Ici (0 : ℝ)) ℝ where
  map_continuous f := f.toContinuousMap.continuous

/-- Pointwise extensionality for `QuadWeightedSpace`. -/
@[ext]
theorem ext_apply {f g : QuadWeightedSpace} (h : ∀ x : Set.Ici (0 : ℝ), f x = g x) : f = g :=
  DFunLike.ext f g h

@[simp]
theorem coe_toContinuousMap (f : QuadWeightedSpace) :
    (f.toContinuousMap : Set.Ici (0 : ℝ) → ℝ) = f := rfl

@[simp, grind =]
theorem mk_apply (f : C(Set.Ici (0 : ℝ), ℝ)) (hf : IsQuadBounded f) (x : Set.Ici (0 : ℝ)) :
    (⟨f, hf⟩ : QuadWeightedSpace) x = f x := rfl

/-- Every element of `QuadWeightedSpace` is continuous. -/
protected theorem continuous (f : QuadWeightedSpace) : Continuous f := f.toContinuousMap.continuous

/-- Every element of `QuadWeightedSpace` is quadratically bounded. -/
protected theorem isQuadBounded (f : QuadWeightedSpace) : IsQuadBounded f := f.bounded'

/-- Zero element of `QuadWeightedSpace`. -/
instance : Zero QuadWeightedSpace where
  zero := ⟨0, isQuadBounded_zero⟩

/-- Pointwise addition on `QuadWeightedSpace`. -/
instance : Add QuadWeightedSpace where
  add f g := ⟨f.toContinuousMap + g.toContinuousMap, f.bounded'.add g.bounded'⟩

/-- Pointwise negation on `QuadWeightedSpace`. -/
instance : Neg QuadWeightedSpace where
  neg f := ⟨-f.toContinuousMap, f.bounded'.neg⟩

/-- Pointwise subtraction on `QuadWeightedSpace`. -/
instance : Sub QuadWeightedSpace where
  sub f g := ⟨f.toContinuousMap - g.toContinuousMap, f.bounded'.sub g.bounded'⟩

/-- Pointwise real scalar multiplication on `QuadWeightedSpace`. -/
instance : SMul ℝ QuadWeightedSpace where
  smul c f := ⟨c • f.toContinuousMap, f.bounded'.smul c⟩

@[simp, grind =]
theorem zero_apply (x : Set.Ici (0 : ℝ)) : (0 : QuadWeightedSpace) x = 0 := rfl

@[simp, grind =]
theorem add_apply (f g : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) : (f + g) x = f x + g x := rfl

@[simp, grind =]
theorem neg_apply (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) : (-f) x = -f x := rfl

@[simp, grind =]
theorem sub_apply (f g : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) : (f - g) x = f x - g x := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    (c • f) x = c * f x := rfl

/-- Additive commutative group structure on `QuadWeightedSpace`. -/
instance : AddCommGroup QuadWeightedSpace where
  add_assoc f g h := ext_apply fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := ext_apply fun x ↦ zero_add (f x)
  add_zero f := ext_apply fun x ↦ add_zero (f x)
  add_comm f g := ext_apply fun x ↦ add_comm (f x) (g x)
  neg_add_cancel f := ext_apply fun x ↦ neg_add_cancel (f x)
  sub_eq_add_neg f g := ext_apply fun x ↦ sub_eq_add_neg (f x) (g x)
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- Real vector space structure on `QuadWeightedSpace`. -/
instance : Module ℝ QuadWeightedSpace where
  one_smul f := ext_apply fun x ↦ one_mul (f x)
  mul_smul a b f := ext_apply fun x ↦ mul_assoc a b (f x)
  smul_zero a := ext_apply fun _ ↦ mul_zero a
  smul_add a f g := ext_apply fun x ↦ mul_add a (f x) (g x)
  add_smul a b f := ext_apply fun x ↦ add_mul a b (f x)
  zero_smul f := ext_apply fun x ↦ zero_mul (f x)

/-- Pointwise partial order on `QuadWeightedSpace`. -/
instance : PartialOrder QuadWeightedSpace :=
  PartialOrder.lift (fun f : QuadWeightedSpace ↦ (f : Set.Ici (0 : ℝ) → ℝ)) DFunLike.coe_injective

/-- Pointwise characterization of `f ≤ g` in `QuadWeightedSpace`. -/
theorem le_def {f g : QuadWeightedSpace} : f ≤ g ↔ ∀ x : Set.Ici (0 : ℝ), f x ≤ g x := Iff.rfl

/-- `QuadWeightedSpace` is an ordered additive monoid under pointwise order. -/
instance : IsOrderedAddMonoid QuadWeightedSpace where
  add_le_add_left _ _ hfg h x := add_le_add_left (hfg x) (h x)

/-- Pointwise supremum on `QuadWeightedSpace`. -/
instance : Max QuadWeightedSpace where
  max f g := ⟨f.toContinuousMap ⊔ g.toContinuousMap, f.bounded'.sup g.bounded'⟩

/-- Pointwise infimum on `QuadWeightedSpace`. -/
instance : Min QuadWeightedSpace where
  min f g := ⟨f.toContinuousMap ⊓ g.toContinuousMap, f.bounded'.inf g.bounded'⟩

@[simp, grind =]
theorem sup_apply (f g : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) : (f ⊔ g) x = f x ⊔ g x := rfl

@[simp, grind =]
theorem inf_apply (f g : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) : (f ⊓ g) x = f x ⊓ g x := rfl

/-- Lattice structure on `QuadWeightedSpace` given by pointwise `sup` and `inf`. -/
instance : Lattice QuadWeightedSpace :=
  DFunLike.coe_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =]
theorem abs_apply (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) : |f| x = |f x| := rfl

/-- Quadratic weighted norm on `QuadWeightedSpace`, equal to `weightedQuadNorm f`. -/
noncomputable instance : Norm QuadWeightedSpace := ⟨fun f ↦ weightedQuadNorm f⟩

/-- Definitional formula `‖f‖ = weightedQuadNorm f` on `QuadWeightedSpace`. -/
theorem norm_def (f : QuadWeightedSpace) : ‖f‖ = weightedQuadNorm f := rfl

/-- Normed additive commutative group structure on `QuadWeightedSpace`. -/
noncomputable instance : NormedAddCommGroup QuadWeightedSpace :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun f ↦ weightedQuadNorm f
      map_zero' := weightedQuadNorm_zero
      add_le' := fun f g ↦ weightedQuadNorm_add_le f.isQuadBounded g.isQuadBounded
      neg' := fun f ↦ weightedQuadNorm_neg f
      eq_zero_of_map_eq_zero' := fun f hf ↦ by
        refine ext_apply fun x ↦ ?_
        have hle : |f x| ≤ 0 * (1 + (x : ℝ) ^ 2) := by
          simpa [hf] using abs_le_weightedQuadNorm_mul f.isQuadBounded x
        rw [zero_mul] at hle
        exact abs_nonpos_iff.mp hle }

/-- Real normed vector space structure on `QuadWeightedSpace`. -/
noncomputable instance : NormedSpace ℝ QuadWeightedSpace where
  norm_smul_le c f := by
    change weightedQuadNorm (c • f : QuadWeightedSpace) ≤ ‖c‖ * weightedQuadNorm f
    have heq : (⇑(c • f : QuadWeightedSpace) : Set.Ici (0 : ℝ) → ℝ) = c • (⇑f) := rfl
    rw [heq, weightedQuadNorm_smul, Real.norm_eq_abs]

/-- Upper-bound characterization of the norm on `QuadWeightedSpace`. -/
theorem norm_le_iff {f : QuadWeightedSpace} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x : Set.Ici (0 : ℝ), |f x| ≤ C * (1 + (x : ℝ) ^ 2) :=
  weightedQuadNorm_le_iff f.isQuadBounded hC

/-- Pointwise weighted ratio bound `|f x| / (1 + x ^ 2) ≤ ‖f‖`. -/
theorem abs_div_one_add_sq_le_norm (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    |f x| / (1 + (x : ℝ) ^ 2) ≤ ‖f‖ :=
  abs_div_one_add_sq_le_weightedQuadNorm f.isQuadBounded x

/-- Pointwise bound `|f x| ≤ ‖f‖ * (1 + x ^ 2)`. -/
theorem abs_apply_le_norm_mul (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    |f x| ≤ ‖f‖ * (1 + (x : ℝ) ^ 2) :=
  abs_le_weightedQuadNorm_mul f.isQuadBounded x

/-- Pointwise difference bound `|f x - g x| ≤ ‖f - g‖ * (1 + x ^ 2)`. -/
theorem apply_sub_le (f g : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    |f x - g x| ≤ ‖f - g‖ * (1 + (x : ℝ) ^ 2) :=
  abs_apply_le_norm_mul (f - g) x

/-- Pointwise bound on a bounded interval `x ∈ [a, b]`: `|f x| ≤ ‖f‖ * (1 + max |a| |b| ^ 2)`. -/
theorem abs_apply_le_of_mem (f : QuadWeightedSpace) {a b : ℝ} {x : Set.Ici (0 : ℝ)}
    (hx : (x : ℝ) ∈ Set.Icc a b) :
    |f x| ≤ ‖f‖ * (1 + max |a| |b| ^ 2) := by
  have hxR : |(x : ℝ)| ≤ max |a| |b| :=
    abs_le.mpr ⟨(by linarith [le_max_left |a| |b|, neg_abs_le a] : -max |a| |b| ≤ a).trans hx.1,
      hx.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
  have hsq : (x : ℝ) ^ 2 ≤ max |a| |b| ^ 2 := by
    rw [← sq_abs (x : ℝ)]; exact pow_le_pow_left₀ (abs_nonneg _) hxR 2
  exact (abs_apply_le_norm_mul f x).trans
    (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg f))

/-- Construct an element of `QuadWeightedSpace` from a continuous function with a finite quadratic
limit at infinity. -/
def ofHasQuadLimit (f : C(Set.Ici (0 : ℝ), ℝ)) (hf : HasQuadLimit f) : QuadWeightedSpace :=
  ⟨f, isQuadBounded_of_hasQuadLimit f hf⟩

@[simp, grind =]
theorem ofHasQuadLimit_apply (f : C(Set.Ici (0 : ℝ), ℝ)) (hf : HasQuadLimit f)
    (x : Set.Ici (0 : ℝ)) : ofHasQuadLimit f hf x = f x := rfl

/-! ### Canonical Test Monomials, Bounded Embedding, and $C_{x^2}^*[0, \infty)$ -/

/-- The constant function `1` in `QuadWeightedSpace`. -/
def one : QuadWeightedSpace where
  toContinuousMap := 1
  bounded' := ⟨1, fun x ↦ by
    change |(1 : ℝ)| ≤ 1 * (1 + (x : ℝ) ^ 2)
    rw [abs_one, one_mul]; nlinarith [sq_nonneg (x : ℝ)]⟩

/-- The coordinate function `x ↦ x` in `QuadWeightedSpace`. -/
def id : QuadWeightedSpace where
  toContinuousMap := ContinuousMap.restrict (Set.Ici (0 : ℝ)) (.id ℝ)
  bounded' := ⟨1, fun x ↦ by
    change |(x : ℝ)| ≤ 1 * (1 + (x : ℝ) ^ 2)
    rw [abs_of_nonneg x.property, one_mul]; nlinarith [sq_nonneg ((x : ℝ) - 1)]⟩

/-- The quadratic monomial `x ↦ x ^ 2` in `QuadWeightedSpace`. -/
def sq : QuadWeightedSpace where
  toContinuousMap := ContinuousMap.restrict (Set.Ici (0 : ℝ)) (.id ℝ) ^ 2
  bounded' := ⟨1, fun x ↦ by
    change |(x : ℝ) ^ 2| ≤ 1 * (1 + (x : ℝ) ^ 2)
    rw [abs_of_nonneg (sq_nonneg _), one_mul]; linarith⟩

@[simp, grind =]
theorem one_apply (x : Set.Ici (0 : ℝ)) : one x = 1 := rfl

@[simp, grind =]
theorem id_apply (x : Set.Ici (0 : ℝ)) : id x = (x : ℝ) := rfl

@[simp, grind =]
theorem sq_apply (x : Set.Ici (0 : ℝ)) : sq x = (x : ℝ) ^ 2 := rfl

/-- The positive linear embedding of bounded continuous functions `(Set.Ici 0 →ᵇ ℝ)` into
`QuadWeightedSpace`. -/
noncomputable def ofBounded : (Set.Ici (0 : ℝ) →ᵇ ℝ) →ₚ[ℝ] QuadWeightedSpace where
  toFun f := ⟨f.toContinuousMap, ⟨‖f‖, fun x ↦ by
    have hfx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
    exact hfx.trans (le_mul_of_one_le_right (norm_nonneg f) (by nlinarith [sq_nonneg (x : ℝ)]))⟩⟩
  map_add' _ _ := ext_apply fun _ ↦ rfl
  map_smul' _ _ := ext_apply fun _ ↦ rfl
  monotone' _ _ hfg x := hfg x

@[simp, grind =]
theorem ofBounded_apply (f : Set.Ici (0 : ℝ) →ᵇ ℝ) (x : Set.Ici (0 : ℝ)) :
    ofBounded f x = f x := rfl

/-- Contractive bound `‖ofBounded f‖ ≤ ‖f‖` for the bounded-function embedding. -/
theorem norm_ofBounded_le (f : Set.Ici (0 : ℝ) →ᵇ ℝ) : ‖ofBounded f‖ ≤ ‖f‖ := by
  refine (norm_le_iff (norm_nonneg f)).mpr fun x ↦ ?_
  have hfx : |f x| ≤ ‖f‖ := by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x
  exact hfx.trans (le_mul_of_one_le_right (norm_nonneg f) (by nlinarith [sq_nonneg (x : ℝ)]))

/-- The real submodule $C_{x^2}^*[0, \infty) \le C_{x^2}[0, \infty)$ of functions whose weighted
ratio `f x / (1 + x ^ 2)` tends to a finite limit as `x → ∞`. -/
def starSubmodule : Submodule ℝ QuadWeightedSpace where
  carrier := {f : QuadWeightedSpace | HasQuadLimit f}
  add_mem' hf hg := hf.add hg
  zero_mem' := hasQuadLimit_zero
  smul_mem' c _ hf := hf.smul c

/-- Membership characterization for `QuadWeightedSpace.starSubmodule`. -/
@[simp, grind =]
theorem mem_starSubmodule_iff {f : QuadWeightedSpace} :
    f ∈ starSubmodule ↔ HasQuadLimit f := Iff.rfl

private lemma tendsto_coe_Ici_atTop :
    Tendsto (fun x : Set.Ici (0 : ℝ) ↦ (x : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro b
  exact ⟨⟨max 0 b, le_max_left 0 b⟩, fun x hx ↦ (le_max_right 0 b).trans hx⟩

/-- `one ∈ starSubmodule` with quadratic limit `0` at infinity. -/
theorem one_mem_starSubmodule : one ∈ starSubmodule := by
  refine ⟨0, ?_⟩
  have hden : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ 1 + (x : ℝ) ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_coe_Ici_atTop)
  exact ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden).congr fun x ↦ by
    simp [one_apply]

/-- `id ∈ starSubmodule` with quadratic limit `0` at infinity. -/
theorem id_mem_starSubmodule : id ∈ starSubmodule := by
  refine ⟨0, ?_⟩
  have h0 : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ ((x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_coe_Ici_atTop
  have hden : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ 1 + ((x : ℝ))⁻¹ ^ 2) atTop (𝓝 (1 + 0 ^ 2)) :=
    tendsto_const_nhds.add (h0.pow 2)
  have hsq : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ ((x : ℝ))⁻¹ / (1 + ((x : ℝ))⁻¹ ^ 2)) atTop
      (𝓝 (0 / (1 + 0 ^ 2))) := h0.div hden (by norm_num)
  rw [zero_div] at hsq
  refine hsq.congr' ?_
  filter_upwards [eventually_ge_atTop (⟨1, zero_le_one⟩ : Set.Ici (0 : ℝ))] with x hx
  have hxne : (x : ℝ) ≠ 0 := (lt_of_lt_of_le zero_lt_one hx).ne'
  rw [id_apply]
  field_simp [hxne]
  ring

/-- `sq ∈ starSubmodule` with quadratic limit `1` at infinity. -/
theorem sq_mem_starSubmodule : sq ∈ starSubmodule := by
  refine ⟨1, ?_⟩
  have hden : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ 1 + (x : ℝ) ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      tendsto_coe_Ici_atTop)
  have hdiv : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ (1 : ℝ) / (1 + (x : ℝ) ^ 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hinv : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ (1 : ℝ) - 1 / (1 + (x : ℝ) ^ 2)) atTop
      (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hinv
  refine hinv.congr fun x ↦ ?_
  have hpos : 1 + (x : ℝ) ^ 2 ≠ 0 := one_add_sq_ne_zero (x : ℝ)
  rw [sq_apply]
  field_simp [hpos]
  ring

end QuadWeightedSpace
end ContinuousMap

namespace PositiveLinearMap

open ContinuousMap ContinuousMap.QuadWeightedSpace

section QuadWeightedKorovkin

/-- Pointwise absolute-value domination `|L g x| ≤ L |g| x` for positive linear operators on
`QuadWeightedSpace`. -/
theorem abs_apply_le_apply_abs_quadWeighted
    (L : QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace) (g : QuadWeightedSpace)
    (x : Set.Ici (0 : ℝ)) : |L g x| ≤ L |g| x := by
  have hle : L g ≤ L |g| := L.monotone (QuadWeightedSpace.le_def.mpr fun t ↦ le_abs_self (g t))
  have hneg : L (-|g|) ≤ L g :=
    L.monotone (QuadWeightedSpace.le_def.mpr fun t ↦ neg_abs_le (g t))
  rw [map_neg] at hneg
  exact abs_le.mpr ⟨hneg x, hle x⟩

private lemma quad_central_div_le (L : QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace)
    (x : Set.Ici (0 : ℝ)) :
    L (QuadWeightedSpace.sq - (2 * (x : ℝ)) • QuadWeightedSpace.id +
      ((x : ℝ) ^ 2) • QuadWeightedSpace.one) x / (1 + (x : ℝ) ^ 2) ^ 2 ≤
      ‖L QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
        ‖L QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
        ‖L QuadWeightedSpace.one - QuadWeightedSpace.one‖ := by
  have hw : 0 < 1 + (x : ℝ) ^ 2 := by positivity
  have hxw : 2 * (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 1)]
  have hxw' : (x : ℝ) ^ 2 ≤ 1 + (x : ℝ) ^ 2 := by linarith
  have hexp :
      L (QuadWeightedSpace.sq - (2 * (x : ℝ)) • QuadWeightedSpace.id +
        ((x : ℝ) ^ 2) • QuadWeightedSpace.one) x =
      (L QuadWeightedSpace.sq x - (x : ℝ) ^ 2) -
        2 * (x : ℝ) * (L QuadWeightedSpace.id x - (x : ℝ)) +
        (x : ℝ) ^ 2 * (L QuadWeightedSpace.one x - 1) := by
    rw [map_add, map_sub, map_smul, map_smul]
    simp only [QuadWeightedSpace.add_apply, QuadWeightedSpace.sub_apply,
      QuadWeightedSpace.smul_apply]
    ring
  rw [hexp]
  have h1 := apply_sub_le (L QuadWeightedSpace.sq) QuadWeightedSpace.sq x
  have h2 := apply_sub_le (L QuadWeightedSpace.id) QuadWeightedSpace.id x
  have h3 := apply_sub_le (L QuadWeightedSpace.one) QuadWeightedSpace.one x
  have hnum :
      (L QuadWeightedSpace.sq x - (x : ℝ) ^ 2) -
        2 * (x : ℝ) * (L QuadWeightedSpace.id x - (x : ℝ)) +
        (x : ℝ) ^ 2 * (L QuadWeightedSpace.one x - 1) ≤
      (‖L QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
        ‖L QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
        ‖L QuadWeightedSpace.one - QuadWeightedSpace.one‖) * (1 + (x : ℝ) ^ 2) ^ 2 := by
    have ht1 : L QuadWeightedSpace.sq x - (x : ℝ) ^ 2 ≤
        ‖L QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ * (1 + (x : ℝ) ^ 2) ^ 2 := by
      have hw1 : (1 : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg (x : ℝ)]
      have hmul : 1 + (x : ℝ) ^ 2 ≤ (1 + (x : ℝ) ^ 2) ^ 2 := by nlinarith
      exact ((le_abs_self _).trans h1).trans (mul_le_mul_of_nonneg_left hmul (norm_nonneg _))
    have ht2 : -(2 * (x : ℝ) * (L QuadWeightedSpace.id x - (x : ℝ))) ≤
        ‖L QuadWeightedSpace.id - QuadWeightedSpace.id‖ * (1 + (x : ℝ) ^ 2) ^ 2 := by
      have hneg := (neg_le_abs (L QuadWeightedSpace.id x - (x : ℝ))).trans h2
      have hmul := mul_le_mul_of_nonneg_left hneg (mul_nonneg zero_le_two x.property)
      have hmul2 := mul_le_mul_of_nonneg_right hxw
        (mul_nonneg (norm_nonneg (L QuadWeightedSpace.id - QuadWeightedSpace.id)) hw.le)
      calc
        -(2 * (x : ℝ) * (L QuadWeightedSpace.id x - (x : ℝ)))
            = 2 * (x : ℝ) * -(L QuadWeightedSpace.id x - (x : ℝ)) := by ring
        _ ≤ (1 + (x : ℝ) ^ 2) *
              (‖L QuadWeightedSpace.id - QuadWeightedSpace.id‖ * (1 + (x : ℝ) ^ 2)) :=
            hmul.trans hmul2
        _ = ‖L QuadWeightedSpace.id - QuadWeightedSpace.id‖ * (1 + (x : ℝ) ^ 2) ^ 2 := by ring
    have ht3 : (x : ℝ) ^ 2 * (L QuadWeightedSpace.one x - 1) ≤
        ‖L QuadWeightedSpace.one - QuadWeightedSpace.one‖ * (1 + (x : ℝ) ^ 2) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3) (sq_nonneg (x : ℝ))
      have hmul2 := mul_le_mul_of_nonneg_right hxw'
        (mul_nonneg (norm_nonneg (L QuadWeightedSpace.one - QuadWeightedSpace.one)) hw.le)
      exact (hmul.trans hmul2).trans_eq (by ring)
    linarith
  exact (div_le_iff₀ (sq_pos_of_pos hw)).mpr hnum

private lemma poly_weight_bound {R δ x t : ℝ} (hx0 : 0 ≤ x) (ht0 : 0 ≤ t) (hR_pos : 0 < R)
    (hδ_pos : 0 < δ) (hsq_ge : δ ^ 2 ≤ (t - x) ^ 2) (hnot_tail : ¬(R ≤ x ∧ R ≤ t)) :
    (1 + t ^ 2) * (1 + x ^ 2) ≤
      2 * (1 + (1 + (R + 1) ^ 2) ^ 2 / δ ^ 2 + (1 + (R + 1) ^ 2) * (1 + R ^ 2)) *
        (t - x) ^ 2 := by
  have hwx_pos : 0 < 1 + x ^ 2 := by positivity
  by_cases hxR : x ≤ R + 1
  · have hwx_le : 1 + x ^ 2 ≤ 1 + (R + 1) ^ 2 := by
      have : x ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ hx0 hxR 2; linarith
    have h1t : 1 + t ^ 2 ≤ 2 * (1 + x ^ 2) + 2 * (t - x) ^ 2 := by
      nlinarith [sq_nonneg (t - 2 * x)]
    have hdiv : 1 ≤ (t - x) ^ 2 / δ ^ 2 := (one_le_div (sq_pos_of_pos hδ_pos)).mpr hsq_ge
    have htermA : 2 * (1 + x ^ 2) ^ 2 ≤
        2 * ((1 + (R + 1) ^ 2) ^ 2 / δ ^ 2) * (t - x) ^ 2 := by
      have hsqA := pow_le_pow_left₀ hwx_pos.le hwx_le 2
      calc
        2 * (1 + x ^ 2) ^ 2 ≤ 2 * (1 + (R + 1) ^ 2) ^ 2 * 1 := by linarith
        _ ≤ 2 * (1 + (R + 1) ^ 2) ^ 2 * ((t - x) ^ 2 / δ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = 2 * ((1 + (R + 1) ^ 2) ^ 2 / δ ^ 2) * (t - x) ^ 2 := by ring
    have htermB : 2 * (t - x) ^ 2 * (1 + x ^ 2) ≤
        2 * ((1 + (R + 1) ^ 2) * (1 + R ^ 2)) * (t - x) ^ 2 := by
      have h1R : 1 ≤ 1 + R ^ 2 := by nlinarith [sq_nonneg R]
      have hwx_le' := hwx_le.trans (le_mul_of_one_le_right (by positivity) h1R)
      have hmul : 2 * (1 + x ^ 2) ≤ 2 * ((1 + (R + 1) ^ 2) * (1 + R ^ 2)) := by linarith
      calc
        2 * (t - x) ^ 2 * (1 + x ^ 2) = (2 * (1 + x ^ 2)) * (t - x) ^ 2 := by ring
        _ ≤ 2 * ((1 + (R + 1) ^ 2) * (1 + R ^ 2)) * (t - x) ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    have hprod : (1 + t ^ 2) * (1 + x ^ 2) ≤
        2 * (1 + x ^ 2) ^ 2 + 2 * (t - x) ^ 2 * (1 + x ^ 2) := by
      calc
        (1 + t ^ 2) * (1 + x ^ 2)
            ≤ (2 * (1 + x ^ 2) + 2 * (t - x) ^ 2) * (1 + x ^ 2) :=
            mul_le_mul_of_nonneg_right h1t hwx_pos.le
        _ = 2 * (1 + x ^ 2) ^ 2 + 2 * (t - x) ^ 2 * (1 + x ^ 2) := by ring
    have hnonneg_extra : 0 ≤ 2 * 1 * (t - x) ^ 2 := by positivity
    linarith
  · push Not at hxR
    have htR : t < R := lt_of_not_ge fun ht ↦ hnot_tail ⟨by linarith, ht⟩
    have hgap : (1 : ℝ) ≤ x - t := by linarith
    have hsq1 : (1 : ℝ) ≤ (t - x) ^ 2 := by nlinarith
    have h1x : 1 + x ^ 2 ≤ 2 * (1 + t ^ 2) + 2 * (t - x) ^ 2 := by
      nlinarith [sq_nonneg (x - 2 * t)]
    have hwt_le : 1 + t ^ 2 ≤ 1 + R ^ 2 := by
      have : t ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ht0 htR.le 2; linarith
    have hwx_bound : 1 + x ^ 2 ≤ (2 * (1 + R ^ 2) + 2) * (t - x) ^ 2 := by
      have hA : 2 * (1 + t ^ 2) ≤ 2 * (1 + R ^ 2) * (t - x) ^ 2 := by
        calc
          2 * (1 + t ^ 2) ≤ 2 * (1 + R ^ 2) * 1 := by linarith
          _ ≤ 2 * (1 + R ^ 2) * (t - x) ^ 2 := mul_le_mul_of_nonneg_left hsq1 (by positivity)
      linarith
    have hprod : (1 + t ^ 2) * (1 + x ^ 2) ≤
        (1 + R ^ 2) * (2 * (1 + R ^ 2) + 2) * (t - x) ^ 2 := by
      calc
        (1 + t ^ 2) * (1 + x ^ 2)
            ≤ (1 + R ^ 2) * ((2 * (1 + R ^ 2) + 2) * (t - x) ^ 2) :=
            mul_le_mul hwt_le hwx_bound hwx_pos.le (by positivity)
        _ = (1 + R ^ 2) * (2 * (1 + R ^ 2) + 2) * (t - x) ^ 2 := by ring
    have hcoeff : (1 + R ^ 2) * (2 * (1 + R ^ 2) + 2) ≤
        2 * (1 + (1 + (R + 1) ^ 2) ^ 2 / δ ^ 2 + (1 + (R + 1) ^ 2) * (1 + R ^ 2)) := by
      have h1 : 1 + R ^ 2 + 1 ≤ 1 + (R + 1) ^ 2 := by nlinarith [hR_pos]
      have h2 : (1 + R ^ 2) * (2 * (1 + R ^ 2) + 2) ≤ 2 * (1 + (R + 1) ^ 2) * (1 + R ^ 2) := by
        nlinarith [h1, show 0 ≤ 1 + R ^ 2 by positivity]
      have hnonneg : 0 ≤ (1 + (R + 1) ^ 2) ^ 2 / δ ^ 2 := by positivity
      nlinarith
    exact hprod.trans (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _))

private lemma quadWeighted_global_majorant {f : QuadWeightedSpace} (hf : f ∈ starSubmodule)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t : Set.Ici (0 : ℝ),
      |f t - (f x / (1 + (x : ℝ) ^ 2)) * (1 + (t : ℝ) ^ 2)| ≤
        ε * (1 + (t : ℝ) ^ 2) + C * ((t : ℝ) - (x : ℝ)) ^ 2 / (1 + (x : ℝ) ^ 2) := by
  let g : Set.Ici (0 : ℝ) → ℝ := fun u ↦ f u / (1 + (u : ℝ) ^ 2)
  have hg_cont : Continuous g := by
    refine f.continuous.div ?_ fun u ↦ by positivity
    fun_prop
  obtain ⟨ℓ, hℓ⟩ := hf
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hℓ) (ε / 2) (half_pos hε)
  let R : ℝ := max (R₀ : ℝ) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR_ge : (R₀ : ℝ) ≤ R := le_max_left _ _
  have htail : ∀ u v : Set.Ici (0 : ℝ), R ≤ (u : ℝ) → R ≤ (v : ℝ) → |g u - g v| < ε := by
    intro u v hu hv
    have hdu := hR₀ u (hR_ge.trans hu)
    have hdv := hR₀ v (hR_ge.trans hv)
    rw [Real.dist_eq] at hdu hdv
    calc
      |g u - g v| = |(g u - ℓ) - (g v - ℓ)| := by ring_nf
      _ ≤ |g u - ℓ| + |g v - ℓ| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdu hdv
      _ = ε := add_halves ε
  let K : Set (Set.Ici (0 : ℝ)) := {u : Set.Ici (0 : ℝ) | (u : ℝ) ≤ R + 1}
  have hK_comp : IsCompact K := by
    have heq : K = ((↑) : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc 0 (R + 1) := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, K]
      exact ⟨fun hu ↦ ⟨u.property, hu⟩, fun hu ↦ hu.2⟩
    rw [heq]
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn) ε hε
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  let M : ℝ := ‖f‖
  have hM0 : 0 ≤ M := norm_nonneg f
  have hgx_le : ∀ u : Set.Ici (0 : ℝ), |g u| ≤ M := fun u ↦ by
    dsimp [g]; rw [abs_div, abs_of_pos (by positivity : 0 < 1 + (u : ℝ) ^ 2)]
    exact abs_div_one_add_sq_le_norm f u
  let C : ℝ := 4 * M * (1 + (1 + (R + 1) ^ 2) ^ 2 / δ ^ 2 + (1 + (R + 1) ^ 2) * (1 + R ^ 2))
  refine ⟨C, by positivity, fun x t ↦ ?_⟩
  have hrewrite : f t - g x * (1 + (t : ℝ) ^ 2) = (g t - g x) * (1 + (t : ℝ) ^ 2) := by
    dsimp [g]
    have hwt : 1 + (t : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hwt]
  rw [hrewrite, abs_mul, abs_of_pos (by positivity : 0 < 1 + (t : ℝ) ^ 2)]
  by_cases htail_case : R ≤ (x : ℝ) ∧ R ≤ (t : ℝ)
  · have hlt := htail t x htail_case.2 htail_case.1
    have h1 := mul_le_mul_of_nonneg_right hlt.le (by positivity : 0 ≤ 1 + (t : ℝ) ^ 2)
    have h2 : 0 ≤ C * ((t : ℝ) - (x : ℝ)) ^ 2 / (1 + (x : ℝ) ^ 2) := by positivity
    linarith
  · by_cases htx : |(t : ℝ) - (x : ℝ)| < δ
    · have hlt : |g t - g x| < ε := by
        have hxK : x ∈ K := by
          by_cases hxR : (x : ℝ) ≤ R
          · exact hxR.trans (by linarith)
          · push Not at hxR
            have htR : (t : ℝ) < R := lt_of_not_ge fun ht ↦ htail_case ⟨hxR.le, ht⟩
            have h1 : (x : ℝ) - (t : ℝ) < δ :=
              (le_abs_self ((x : ℝ) - (t : ℝ))).trans_lt (by simpa [abs_sub_comm] using htx)
            exact show (x : ℝ) ≤ R + 1 by linarith
        have htK : t ∈ K := by
          by_cases htR : (t : ℝ) ≤ R
          · exact htR.trans (by linarith)
          · push Not at htR
            have hxR : (x : ℝ) < R := lt_of_not_ge fun hx ↦ htail_case ⟨hx, htR.le⟩
            have h1 : (t : ℝ) - (x : ℝ) < δ := (le_abs_self _).trans_lt htx
            exact show (t : ℝ) ≤ R + 1 by linarith
        have hdist : dist t x < δ₀ := by
          rw [Subtype.dist_eq, Real.dist_eq]; exact htx.trans_le hδ_le0
        simpa [Real.dist_eq] using hδ₀ t htK x hxK hdist
      have h1 := mul_le_mul_of_nonneg_right hlt.le (by positivity : 0 ≤ 1 + (t : ℝ) ^ 2)
      have h2 : 0 ≤ C * ((t : ℝ) - (x : ℝ)) ^ 2 / (1 + (x : ℝ) ^ 2) := by positivity
      linarith
    · have hge : δ ≤ |(t : ℝ) - (x : ℝ)| := not_lt.mp htx
      have hsq_ge : δ ^ 2 ≤ ((t : ℝ) - (x : ℝ)) ^ 2 := by
        rw [← sq_abs ((t : ℝ) - (x : ℝ))]; exact pow_le_pow_left₀ hδ_pos.le hge 2
      have hdiff : |g t - g x| ≤ 2 * M :=
        (abs_sub _ _).trans ((add_le_add (hgx_le t) (hgx_le x)).trans_eq (by ring))
      have hwx_pos : 0 < 1 + (x : ℝ) ^ 2 := by positivity
      have hdom : |g t - g x| * (1 + (t : ℝ) ^ 2) ≤
          C * ((t : ℝ) - (x : ℝ)) ^ 2 / (1 + (x : ℝ) ^ 2) := by
        rw [le_div_iff₀ hwx_pos]
        have hstep1 : |g t - g x| * (1 + (t : ℝ) ^ 2) * (1 + (x : ℝ) ^ 2) ≤
            2 * M * ((1 + (t : ℝ) ^ 2) * (1 + (x : ℝ) ^ 2)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hdiff (by positivity)
        have hkey := poly_weight_bound x.property t.property hR_pos hδ_pos hsq_ge htail_case
        exact hstep1.trans ((mul_le_mul_of_nonneg_left hkey (by positivity : 0 ≤ 2 * M)).trans_eq
          (by dsimp [C]; ring))
      linarith [show 0 ≤ ε * (1 + (t : ℝ) ^ 2) by positivity]

/-- **Gadzhiev's (1976) Weighted Korovkin Theorem**: for a sequence of positive linear operators
`L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace`, if `L n` converges in `QuadWeightedSpace` to
`one`, `id`, and `sq` respectively, then `L n f → f` in `QuadWeightedSpace` for every
`f ∈ QuadWeightedSpace.starSubmodule`. -/
theorem tendsto_quadWeighted_of_mem_starSubmodule
    (L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace)
    (h1 : Tendsto (fun n ↦ L n QuadWeightedSpace.one) atTop (𝓝 QuadWeightedSpace.one))
    (hid : Tendsto (fun n ↦ L n QuadWeightedSpace.id) atTop (𝓝 QuadWeightedSpace.id))
    (hsq : Tendsto (fun n ↦ L n QuadWeightedSpace.sq) atTop (𝓝 QuadWeightedSpace.sq))
    {f : QuadWeightedSpace} (hf : f ∈ QuadWeightedSpace.starSubmodule) :
    Tendsto (fun n ↦ L n f) atTop (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h1 hid hsq ⊢
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC0, hmaj⟩ := quadWeighted_global_majorant hf (ε := ε / 4) (by positivity)
  let M : ℝ := ‖f‖
  have hM0 : 0 ≤ M := norm_nonneg f
  let err : ℕ → ℝ := fun n ↦
    (M + ε / 4) * (‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ +
      ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖) +
    C * (‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
      ‖L n QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
      ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖)
  have herr_tendsto : Tendsto err atTop (𝓝 0) := by
    have hsum1 : Tendsto (fun n ↦
        ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ +
          ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖) atTop (𝓝 0) := by
      simpa using h1.add hsq
    have hsum2 : Tendsto (fun n ↦
        ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
          ‖L n QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
          ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖) atTop (𝓝 0) := by
      simpa using (hsq.add hid).add h1
    simpa [err] using (hsum1.const_mul (M + ε / 4)).add (hsum2.const_mul C)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp herr_tendsto) (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  have herr_lt : err n < ε / 2 := by
    have hdn := hN n hn
    rw [Real.dist_eq, sub_zero] at hdn
    exact (le_abs_self _).trans_lt hdn
  have hnorm_le : ‖L n f - f‖ ≤ ε / 4 + err n := by
    have hrhs0 : 0 ≤ ε / 4 + err n := by
      have h10 : 0 ≤ err n := by dsimp [err]; positivity
      linarith
    refine (norm_le_iff hrhs0).mpr fun x ↦ ?_
    have hwx_pos : 0 < 1 + (x : ℝ) ^ 2 := by positivity
    let gx : ℝ := f x / (1 + (x : ℝ) ^ 2)
    have hgx_le : |gx| ≤ M := by
      dsimp [gx]; rw [abs_div, abs_of_pos hwx_pos]
      exact abs_div_one_add_sq_le_norm f x
    let w : QuadWeightedSpace := QuadWeightedSpace.one + QuadWeightedSpace.sq
    let qx : QuadWeightedSpace :=
      QuadWeightedSpace.sq - (2 * (x : ℝ)) • QuadWeightedSpace.id +
        ((x : ℝ) ^ 2) • QuadWeightedSpace.one
    have hpt : |f - gx • w| ≤ (ε / 4) • w + (C / (1 + (x : ℝ) ^ 2)) • qx := by
      rw [QuadWeightedSpace.le_def]; intro t
      simp only [QuadWeightedSpace.abs_apply, QuadWeightedSpace.sub_apply,
        QuadWeightedSpace.smul_apply, QuadWeightedSpace.add_apply, one_apply, sq_apply, w, qx]
      have hqid : QuadWeightedSpace.id t = (t : ℝ) := QuadWeightedSpace.id_apply t
      have hqeq : (t : ℝ) ^ 2 - 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 * 1 =
          ((t : ℝ) - (x : ℝ)) ^ 2 := by ring
      calc
        |f t - gx * (1 + (t : ℝ) ^ 2)|
            ≤ (ε / 4) * (1 + (t : ℝ) ^ 2) +
                C * ((t : ℝ) - (x : ℝ)) ^ 2 / (1 + (x : ℝ) ^ 2) := hmaj x t
        _ = (ε / 4) * (1 + (t : ℝ) ^ 2) +
              C / (1 + (x : ℝ) ^ 2) *
                ((t : ℝ) ^ 2 - 2 * (x : ℝ) * QuadWeightedSpace.id t + (x : ℝ) ^ 2 * 1) := by
            rw [hqid, hqeq]; ring
    have hL_rem : |L n (f - gx • w) x| ≤
        (ε / 4) * L n w x + (C / (1 + (x : ℝ) ^ 2)) * L n qx x := by
      calc
        |L n (f - gx • w) x| ≤ L n |f - gx • w| x := abs_apply_le_apply_abs_quadWeighted (L n) _ x
        _ ≤ L n ((ε / 4) • w + (C / (1 + (x : ℝ) ^ 2)) • qx) x := (L n).monotone hpt x
        _ = (ε / 4) * L n w x + (C / (1 + (x : ℝ) ^ 2)) * L n qx x := by
            rw [map_add, map_smul, map_smul]
            simp only [QuadWeightedSpace.add_apply, QuadWeightedSpace.smul_apply]
    have hdecomp : L n f x - f x = gx * (L n w x - (1 + (x : ℝ) ^ 2)) + L n (f - gx • w) x := by
      rw [map_sub, map_smul, QuadWeightedSpace.sub_apply, QuadWeightedSpace.smul_apply]
      have hsub : f x = gx * (1 + (x : ℝ) ^ 2) := by
        dsimp [gx]; have hwx_ne : 1 + (x : ℝ) ^ 2 ≠ 0 := hwx_pos.ne'; field_simp [hwx_ne]
      conv_lhs => rw [hsub]
      ring
    have hLw_sub : |L n w x - (1 + (x : ℝ) ^ 2)| ≤
        (‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ +
          ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖) * (1 + (x : ℝ) ^ 2) := by
      have hw_eq : L n w x - (1 + (x : ℝ) ^ 2) =
          (L n QuadWeightedSpace.one x - 1) + (L n QuadWeightedSpace.sq x - (x : ℝ) ^ 2) := by
        dsimp [w]; rw [map_add]; simp only [QuadWeightedSpace.add_apply]; ring
      rw [hw_eq]
      calc
        |(L n QuadWeightedSpace.one x - 1) + (L n QuadWeightedSpace.sq x - (x : ℝ) ^ 2)|
            ≤ |L n QuadWeightedSpace.one x - 1| + |L n QuadWeightedSpace.sq x - (x : ℝ) ^ 2| :=
            abs_add_le _ _
        _ ≤ ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ * (1 + (x : ℝ) ^ 2) +
              ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ * (1 + (x : ℝ) ^ 2) :=
            add_le_add (apply_sub_le (L n QuadWeightedSpace.one) QuadWeightedSpace.one x)
              (apply_sub_le (L n QuadWeightedSpace.sq) QuadWeightedSpace.sq x)
        _ = (‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ +
              ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖) * (1 + (x : ℝ) ^ 2) := by ring
    have hLw_le : L n w x ≤ (1 + (‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ +
        ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖)) * (1 + (x : ℝ) ^ 2) := by
      linarith [(le_abs_self _).trans hLw_sub]
    have hLqx_le : (C / (1 + (x : ℝ) ^ 2)) * L n qx x ≤
        C * (‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
          ‖L n QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
          ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖) * (1 + (x : ℝ) ^ 2) := by
      have hdiv := quad_central_div_le (L n) x
      have hmul : L n qx x / (1 + (x : ℝ) ^ 2) ≤
          (‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
            ‖L n QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
            ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖) * (1 + (x : ℝ) ^ 2) := by
        have h1' := (div_le_iff₀ (sq_pos_of_pos hwx_pos)).mp hdiv
        rw [div_le_iff₀ hwx_pos]
        exact h1'.trans_eq (by ring)
      calc
        (C / (1 + (x : ℝ) ^ 2)) * L n qx x = C * (L n qx x / (1 + (x : ℝ) ^ 2)) := by ring
        _ ≤ C * ((‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
              ‖L n QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
              ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖) * (1 + (x : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hmul hC0
        _ = C * (‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖ +
              ‖L n QuadWeightedSpace.id - QuadWeightedSpace.id‖ +
              ‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖) * (1 + (x : ℝ) ^ 2) := by ring
    have hmain : |L n f x - f x| ≤ |gx| * |L n w x - (1 + (x : ℝ) ^ 2)| +
        (ε / 4) * L n w x + (C / (1 + (x : ℝ) ^ 2)) * L n qx x := by
      rw [hdecomp]
      calc
        |gx * (L n w x - (1 + (x : ℝ) ^ 2)) + L n (f - gx • w) x|
            ≤ |gx * (L n w x - (1 + (x : ℝ) ^ 2))| + |L n (f - gx • w) x| := abs_add_le _ _
        _ = |gx| * |L n w x - (1 + (x : ℝ) ^ 2)| + |L n (f - gx • w) x| := by rw [abs_mul]
        _ ≤ |gx| * |L n w x - (1 + (x : ℝ) ^ 2)| +
              ((ε / 4) * L n w x + (C / (1 + (x : ℝ) ^ 2)) * L n qx x) :=
            add_le_add le_rfl hL_rem
        _ = |gx| * |L n w x - (1 + (x : ℝ) ^ 2)| +
              (ε / 4) * L n w x + (C / (1 + (x : ℝ) ^ 2)) * L n qx x := by ring
    have hterm1 : |gx| * |L n w x - (1 + (x : ℝ) ^ 2)| ≤
        M * (‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ +
          ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖) * (1 + (x : ℝ) ^ 2) :=
      (mul_le_mul hgx_le hLw_sub (abs_nonneg _) hM0).trans_eq (by ring)
    have hterm2 : (ε / 4) * L n w x ≤
        (ε / 4) * (1 + (‖L n QuadWeightedSpace.one - QuadWeightedSpace.one‖ +
          ‖L n QuadWeightedSpace.sq - QuadWeightedSpace.sq‖)) * (1 + (x : ℝ) ^ 2) :=
      (mul_le_mul_of_nonneg_left hLw_le (by positivity : 0 ≤ ε / 4)).trans_eq (by ring)
    have hfinal : |L n f x - f x| ≤ (ε / 4 + err n) * (1 + (x : ℝ) ^ 2) := by
      have hsum := add_le_add (add_le_add hterm1 hterm2) hLqx_le
      exact hmain.trans (hsum.trans_eq (by dsimp [err]; ring))
    simpa [QuadWeightedSpace.sub_apply] using hfinal
  linarith

/-! ### Compact-Interval Uniform Korovkin Convergence for `QuadWeightedSpace` Operators -/

private lemma compact_interval_quad_majorant (f : QuadWeightedSpace) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : Set.Ici (0 : ℝ), (x : ℝ) ∈ Set.Icc a b →
      ∀ t : Set.Ici (0 : ℝ), |f t - f x| ≤ ε + C * ((t : ℝ) - (x : ℝ)) ^ 2 := by
  let K : Set (Set.Ici (0 : ℝ)) := {u : Set.Ici (0 : ℝ) | (u : ℝ) ≤ b + 1}
  have hK_comp : IsCompact K := by
    have heq : K = ((↑) : Set.Ici (0 : ℝ) → ℝ) ⁻¹' Set.Icc 0 (b + 1) := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, K]
      exact ⟨fun hu ↦ ⟨u.property, hu⟩, fun hu ↦ hu.2⟩
    rw [heq]
    exact isClosed_Ici.isClosedEmbedding_subtypeVal.isCompact_preimage isCompact_Icc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    (hK_comp.uniformContinuousOn_of_continuous f.continuous.continuousOn) ε hε
  let δ : ℝ := min δ₀ 1
  have hδ_pos : 0 < δ := lt_min hδ₀_pos one_pos
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have hδ_le0 : δ ≤ δ₀ := min_le_left _ _
  let M : ℝ := ‖f‖
  have hM0 : 0 ≤ M := norm_nonneg f
  let C : ℝ := M * (2 + 3 * (1 + b ^ 2) / δ ^ 2)
  refine ⟨C, by positivity, fun x hx t ↦ ?_⟩
  by_cases htx : |(t : ℝ) - (x : ℝ)| < δ
  · have hxK : x ∈ K := hx.2.trans (by linarith)
    have htK : t ∈ K := by
      have h1 : (t : ℝ) - (x : ℝ) < δ := (le_abs_self _).trans_lt htx
      exact show (t : ℝ) ≤ b + 1 by linarith [hx.2, hδ_le1]
    have hdist : dist t x < δ₀ := by
      rw [Subtype.dist_eq, Real.dist_eq]; exact htx.trans_le hδ_le0
    have hlt : |f t - f x| < ε := by simpa [Real.dist_eq] using hδ₀ t htK x hxK hdist
    linarith [show 0 ≤ C * ((t : ℝ) - (x : ℝ)) ^ 2 by positivity]
  · have hge : δ ≤ |(t : ℝ) - (x : ℝ)| := not_lt.mp htx
    have hsq_ge : δ ^ 2 ≤ ((t : ℝ) - (x : ℝ)) ^ 2 := by
      rw [← sq_abs ((t : ℝ) - (x : ℝ))]; exact pow_le_pow_left₀ hδ_pos.le hge 2
    have hdiv : 1 ≤ ((t : ℝ) - (x : ℝ)) ^ 2 / δ ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ_pos)).mpr hsq_ge
    have hx_le : (x : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith [hx.1, hx.2, ha, hab]
    have hft := abs_apply_le_norm_mul f t
    have hfx := abs_apply_le_norm_mul f x
    have h1t : 1 + (t : ℝ) ^ 2 ≤ 2 * (1 + (x : ℝ) ^ 2) + 2 * ((t : ℝ) - (x : ℝ)) ^ 2 := by
      nlinarith [sq_nonneg ((t : ℝ) - 2 * (x : ℝ))]
    have hsum_w : (1 + (t : ℝ) ^ 2) + (1 + (x : ℝ) ^ 2) ≤
        3 * (1 + b ^ 2) + 2 * ((t : ℝ) - (x : ℝ)) ^ 2 := by linarith
    have h3b : 3 * (1 + b ^ 2) ≤ (3 * (1 + b ^ 2) / δ ^ 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by
      calc
        3 * (1 + b ^ 2) = 3 * (1 + b ^ 2) * 1 := (mul_one _).symm
        _ ≤ 3 * (1 + b ^ 2) * (((t : ℝ) - (x : ℝ)) ^ 2 / δ ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (3 * (1 + b ^ 2) / δ ^ 2) * ((t : ℝ) - (x : ℝ)) ^ 2 := by ring
    have hcomb : |f t - f x| ≤ C * ((t : ℝ) - (x : ℝ)) ^ 2 := by
      calc
        |f t - f x| ≤ |f t| + |f x| := abs_sub _ _
        _ ≤ M * (1 + (t : ℝ) ^ 2) + M * (1 + (x : ℝ) ^ 2) := add_le_add hft hfx
        _ = M * ((1 + (t : ℝ) ^ 2) + (1 + (x : ℝ) ^ 2)) := by ring
        _ ≤ M * ((3 * (1 + b ^ 2) / δ ^ 2) * ((t : ℝ) - (x : ℝ)) ^ 2 +
              2 * ((t : ℝ) - (x : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hM0
        _ = C * ((t : ℝ) - (x : ℝ)) ^ 2 := by dsimp [C]; ring
    linarith

/-- **Compact-interval Korovkin theorem for `QuadWeightedSpace` operators**: if a sequence of
positive linear operators `L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace` converges uniformly
on `[a, b] ⊆ [0, ∞)` for the three test monomials `one`, `id`, and `sq`, then `L n f → f` uniformly
on `[a, b]` for **every** `f : QuadWeightedSpace` (with no limit-at-infinity hypothesis). -/
theorem tendsto_uniformOn_Icc_of_quadWeighted
    (L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h1 : TendstoUniformlyOn (fun n x ↦ L n QuadWeightedSpace.one x)
      (fun x ↦ QuadWeightedSpace.one x) atTop {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b})
    (hid : TendstoUniformlyOn (fun n x ↦ L n QuadWeightedSpace.id x)
      (fun x ↦ QuadWeightedSpace.id x) atTop {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b})
    (hsq : TendstoUniformlyOn (fun n x ↦ L n QuadWeightedSpace.sq x)
      (fun x ↦ QuadWeightedSpace.sq x) atTop {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b})
    (f : QuadWeightedSpace) :
    TendstoUniformlyOn (fun n x ↦ L n f x) (fun x ↦ f x) atTop
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} := by
  rw [Metric.tendstoUniformlyOn_iff] at h1 hid hsq ⊢
  intro ε hε
  obtain ⟨C, hC0, hmaj⟩ := compact_interval_quad_majorant f ha hab (ε := ε / 4) (by positivity)
  let B : ℝ := ‖f‖ * (1 + max |a| |b| ^ 2)
  have hB0 : 0 ≤ B := by positivity
  let K : ℝ := B + ε / 4 + C * (1 + 2 * b + b ^ 2) + 1
  have hK_pos : 0 < K := by
    have hb0 : 0 ≤ b := ha.trans hab
    have : 0 ≤ 1 + 2 * b + b ^ 2 := by positivity
    positivity
  let η : ℝ := ε / (2 * K)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  filter_upwards [h1 η hη_pos, hid η hη_pos, hsq η hη_pos] with n hn1 hnid hnsq x hx
  have hfx_le : |f x| ≤ B := abs_apply_le_of_mem f hx
  have hx0 : 0 ≤ (x : ℝ) := x.property
  have hxb : (x : ℝ) ≤ b := hx.2
  have hd1 : |L n QuadWeightedSpace.one x - 1| < η := by
    have h := hn1 x hx; rwa [Real.dist_eq, abs_sub_comm, one_apply] at h
  have hdid : |L n QuadWeightedSpace.id x - (x : ℝ)| < η := by
    have h := hnid x hx
    rwa [Real.dist_eq, abs_sub_comm, QuadWeightedSpace.id_apply] at h
  have hdsq : |L n QuadWeightedSpace.sq x - (x : ℝ) ^ 2| < η := by
    have h := hnsq x hx; rwa [Real.dist_eq, abs_sub_comm, sq_apply] at h
  let qx : QuadWeightedSpace :=
    QuadWeightedSpace.sq - (2 * (x : ℝ)) • QuadWeightedSpace.id +
      ((x : ℝ) ^ 2) • QuadWeightedSpace.one
  have hpt : |f - f x • QuadWeightedSpace.one| ≤
      (ε / 4) • QuadWeightedSpace.one + C • qx := by
    rw [QuadWeightedSpace.le_def]; intro t
    simp only [QuadWeightedSpace.abs_apply, QuadWeightedSpace.sub_apply,
      QuadWeightedSpace.smul_apply, QuadWeightedSpace.add_apply, one_apply, sq_apply, qx]
    have hqid : QuadWeightedSpace.id t = (t : ℝ) := QuadWeightedSpace.id_apply t
    have hqeq : (t : ℝ) ^ 2 - 2 * (x : ℝ) * (t : ℝ) + (x : ℝ) ^ 2 * 1 =
        ((t : ℝ) - (x : ℝ)) ^ 2 := by ring
    calc
      |f t - f x * 1| ≤ ε / 4 + C * ((t : ℝ) - (x : ℝ)) ^ 2 := by
          rw [mul_one]; exact hmaj x hx t
      _ = ε / 4 * 1 +
            C * ((t : ℝ) ^ 2 - 2 * (x : ℝ) * QuadWeightedSpace.id t + (x : ℝ) ^ 2 * 1) := by
          rw [hqid, hqeq]; ring
  have hL_rem : |L n (f - f x • QuadWeightedSpace.one) x| ≤
      (ε / 4) * L n QuadWeightedSpace.one x + C * L n qx x := by
    calc
      |L n (f - f x • QuadWeightedSpace.one) x|
          ≤ L n |f - f x • QuadWeightedSpace.one| x :=
          abs_apply_le_apply_abs_quadWeighted (L n) _ x
      _ ≤ L n ((ε / 4) • QuadWeightedSpace.one + C • qx) x := (L n).monotone hpt x
      _ = (ε / 4) * L n QuadWeightedSpace.one x + C * L n qx x := by
          rw [map_add, map_smul, map_smul]
          simp only [QuadWeightedSpace.add_apply, QuadWeightedSpace.smul_apply]
  have hdecomp : L n f x - f x =
      f x * (L n QuadWeightedSpace.one x - 1) + L n (f - f x • QuadWeightedSpace.one) x := by
    rw [map_sub, map_smul, QuadWeightedSpace.sub_apply, QuadWeightedSpace.smul_apply]
    ring
  have hLqx : L n qx x ≤ (1 + 2 * b + b ^ 2) * η := by
    have hexp : L n qx x = (L n QuadWeightedSpace.sq x - (x : ℝ) ^ 2) -
        2 * (x : ℝ) * (L n QuadWeightedSpace.id x - (x : ℝ)) +
        (x : ℝ) ^ 2 * (L n QuadWeightedSpace.one x - 1) := by
      dsimp [qx]; rw [map_add, map_sub, map_smul, map_smul]
      simp only [QuadWeightedSpace.add_apply, QuadWeightedSpace.sub_apply,
        QuadWeightedSpace.smul_apply]; ring
    rw [hexp]
    have ht1 : L n QuadWeightedSpace.sq x - (x : ℝ) ^ 2 ≤ η := (le_abs_self _).trans hdsq.le
    have ht2 : -(2 * (x : ℝ) * (L n QuadWeightedSpace.id x - (x : ℝ))) ≤ 2 * b * η := by
      have hneg := (neg_le_abs _).trans hdid.le
      calc
        -(2 * (x : ℝ) * (L n QuadWeightedSpace.id x - (x : ℝ)))
            = 2 * (x : ℝ) * -(L n QuadWeightedSpace.id x - (x : ℝ)) := by ring
        _ ≤ 2 * (x : ℝ) * η := mul_le_mul_of_nonneg_left hneg (mul_nonneg zero_le_two hx0)
        _ ≤ 2 * b * η := mul_le_mul_of_nonneg_right (by linarith) hη_pos.le
    have ht3 : (x : ℝ) ^ 2 * (L n QuadWeightedSpace.one x - 1) ≤ b ^ 2 * η := by
      have hx2 : (x : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith [hx0, hxb]
      calc
        (x : ℝ) ^ 2 * (L n QuadWeightedSpace.one x - 1)
            ≤ (x : ℝ) ^ 2 * η :=
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans hd1.le) (sq_nonneg _)
        _ ≤ b ^ 2 * η := mul_le_mul_of_nonneg_right hx2 hη_pos.le
    linarith
  have hLn1_le : L n QuadWeightedSpace.one x ≤ 1 + η := by
    linarith [(le_abs_self _).trans hd1.le]
  have hmain : |L n f x - f x| ≤ B * η + (ε / 4) * (1 + η) + C * ((1 + 2 * b + b ^ 2) * η) := by
    rw [hdecomp]
    have h1' : |f x * (L n QuadWeightedSpace.one x - 1)| ≤ B * η := by
      rw [abs_mul]; exact mul_le_mul hfx_le hd1.le (abs_nonneg _) hB0
    have h2' := mul_le_mul_of_nonneg_left hLn1_le (by positivity : 0 ≤ ε / 4)
    have h3' := mul_le_mul_of_nonneg_left hLqx hC0
    have htri := abs_add_le (f x * (L n QuadWeightedSpace.one x - 1))
      (L n (f - f x • QuadWeightedSpace.one) x)
    linarith
  have hKη : (B + ε / 4 + C * (1 + 2 * b + b ^ 2)) * η < ε / 2 := by
    have hlt : B + ε / 4 + C * (1 + 2 * b + b ^ 2) < K := by dsimp [K]; linarith
    have hmul := mul_lt_mul_of_pos_right hlt hη_pos
    have hKeq : K * η = ε / 2 := by dsimp [η]; field_simp [hK_pos.ne']
    linarith
  rw [Real.dist_eq, abs_sub_comm]; linarith

/-- Corollary of `tendsto_uniformOn_Icc_of_quadWeighted`: norm convergence on the three test
monomials `one`, `id`, `sq` in `QuadWeightedSpace` implies uniform convergence on every compact
interval `[a, b] ⊆ [0, ∞)` for every `f : QuadWeightedSpace`. -/
theorem tendsto_uniformOn_Icc_of_tendsto_quadWeighted
    (L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (h1 : Tendsto (fun n ↦ L n QuadWeightedSpace.one) atTop (𝓝 QuadWeightedSpace.one))
    (hid : Tendsto (fun n ↦ L n QuadWeightedSpace.id) atTop (𝓝 QuadWeightedSpace.id))
    (hsq : Tendsto (fun n ↦ L n QuadWeightedSpace.sq) atTop (𝓝 QuadWeightedSpace.sq))
    (f : QuadWeightedSpace) :
    TendstoUniformlyOn (fun n x ↦ L n f x) (fun x ↦ f x) atTop
      {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} := by
  have toUnif : ∀ g : QuadWeightedSpace,
      Tendsto (fun n ↦ L n g) atTop (𝓝 g) →
      TendstoUniformlyOn (fun n x ↦ L n g x) (fun x ↦ g x) atTop
        {x : Set.Ici (0 : ℝ) | (x : ℝ) ∈ Set.Icc a b} := by
    intro g hg
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop] at hg
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    let R : ℝ := 1 + max |a| |b| ^ 2
    have hR_pos : 0 < R := by positivity
    obtain ⟨N, hN⟩ := hg (ε / R) (div_pos hε hR_pos)
    filter_upwards [eventually_ge_atTop N] with n hn x hx
    have hdn := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdn
    have hpt : |L n g x - g x| ≤ ‖L n g - g‖ * R := abs_apply_le_of_mem (L n g - g) hx
    rw [Real.dist_eq, abs_sub_comm]
    calc
      |L n g x - g x| ≤ ‖L n g - g‖ * R := hpt
      _ < (ε / R) * R := mul_lt_mul_of_pos_right hdn hR_pos
      _ = ε := div_mul_cancel₀ ε hR_pos.ne'
  exact tendsto_uniformOn_Icc_of_quadWeighted L ha hab
    (toUnif _ h1) (toUnif _ hid) (toUnif _ hsq) f

/-! ### Positive and Sharpness Witnesses -/

private lemma tendsto_inv_add_one : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

private lemma tendsto_quadWeighted_of_linear_sq_inv_bound
    {seq : ℕ → QuadWeightedSpace} {g : QuadWeightedSpace} {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ n : ℕ, ∀ x : Set.Ici (0 : ℝ),
      |seq n x - g x| ≤
        (c * (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) ^ 2) * (1 + (x : ℝ) ^ 2)) :
    Tendsto seq atTop (𝓝 g) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n : ℕ ↦ c * (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) ^ 2)
      atTop (𝓝 (c * 0 + 0 ^ 2)) :=
    (tendsto_inv_add_one.const_mul c).add (tendsto_inv_add_one.pow 2)
  rw [mul_zero, zero_pow two_ne_zero, add_zero] at hlim
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ (norm_le_iff (by positivity)).mpr fun x ↦ by
      rw [QuadWeightedSpace.sub_apply]; exact hbound n x)
    hlim

private noncomputable def compQuadWeighted (u : ℕ → Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hu_cont : ∀ n, Continuous (u n)) (n : ℕ) :
    QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace where
  toFun f :=
    ⟨⟨fun x : Set.Ici (0 : ℝ) ↦
        ((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * f (u n x),
      by
        refine (Continuous.div ?_ ?_ fun x ↦ by positivity).mul (f.continuous.comp (hu_cont n)) <;>
          fun_prop⟩,
      ⟨‖f‖, fun x ↦ by
        change |((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * f (u n x)| ≤ ‖f‖ * (1 + (x : ℝ) ^ 2)
        rw [abs_mul, abs_of_pos (by positivity : 0 < (1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2))]
        have hfx := abs_apply_le_norm_mul f (u n x)
        have hpos : 0 < 1 + (u n x : ℝ) ^ 2 := by positivity
        calc
          (1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2) * |f (u n x)|
              ≤ (1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2) * (‖f‖ * (1 + (u n x : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hfx (by positivity)
          _ = ‖f‖ * (1 + (x : ℝ) ^ 2) := by field_simp [hpos.ne']⟩⟩
  map_add' f g := ext_apply fun x ↦ by
    change ((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * (f (u n x) + g (u n x)) =
      ((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * f (u n x) +
        ((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * g (u n x)
    ring
  map_smul' c f := ext_apply fun x ↦ by
    change ((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * (c * f (u n x)) =
      c * (((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * f (u n x))
    ring
  monotone' _ _ hfg x := mul_le_mul_of_nonneg_left (hfg (u n x)) (by positivity)

private lemma compQuadWeighted_apply (u : ℕ → Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ))
    (hu_cont : ∀ n, Continuous (u n)) (n : ℕ) (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    compQuadWeighted u hu_cont n f x =
      ((1 + (x : ℝ) ^ 2) / (1 + (u n x : ℝ) ^ 2)) * f (u n x) := rfl

private noncomputable def shiftQuadOp (n : ℕ) : QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace :=
  compQuadWeighted
    (fun k x ↦ ⟨(x : ℝ) + 1 / ((k : ℝ) + 1), add_nonneg x.property (by positivity)⟩)
    (fun _ ↦ Continuous.subtype_mk (continuous_subtypeVal.add continuous_const) _) n

private lemma shiftQuadOp_apply (n : ℕ) (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    shiftQuadOp n f x = ((1 + (x : ℝ) ^ 2) / (1 + ((x : ℝ) + 1 / ((n : ℝ) + 1)) ^ 2)) *
      f ⟨(x : ℝ) + 1 / ((n : ℝ) + 1), add_nonneg x.property (by positivity)⟩ := rfl

private lemma shiftQuadOp_tendsto_one :
    Tendsto (fun n ↦ shiftQuadOp n QuadWeightedSpace.one) atTop (𝓝 QuadWeightedSpace.one) := by
  refine tendsto_quadWeighted_of_linear_sq_inv_bound (c := 2) (by norm_num) fun n x ↦ ?_
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < 1 + ((x : ℝ) + h) ^ 2 := by positivity
  have hval : shiftQuadOp n QuadWeightedSpace.one x - QuadWeightedSpace.one x =
      -(h * (2 * (x : ℝ) + h)) / (1 + ((x : ℝ) + h) ^ 2) := by
    rw [shiftQuadOp_apply, one_apply, one_apply]
    change ((1 + (x : ℝ) ^ 2) / (1 + ((x : ℝ) + h) ^ 2)) * 1 - 1 = _; field_simp [hpos.ne']; ring
  have hx0 : 0 ≤ (x : ℝ) := x.property
  rw [hval, abs_div, abs_neg, abs_of_nonneg (mul_nonneg hh0 (by linarith)),
    abs_of_pos hpos, div_le_iff₀ hpos]
  have h2x : 2 * (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 1)]
  have h1w : (1 : ℝ) ≤ 1 + ((x : ℝ) + h) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) + h)]
  have h1 : h * (2 * (x : ℝ) + h) ≤ (2 * h + h ^ 2) * (1 + (x : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (x : ℝ)]
  exact (by simpa [h] using h1.trans (le_mul_of_one_le_right (by positivity) h1w))

private lemma shiftQuadOp_tendsto_id :
    Tendsto (fun n ↦ shiftQuadOp n QuadWeightedSpace.id) atTop (𝓝 QuadWeightedSpace.id) := by
  refine tendsto_quadWeighted_of_linear_sq_inv_bound (c := 3) (by norm_num) fun n x ↦ ?_
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < 1 + ((x : ℝ) + h) ^ 2 := by positivity
  have hval : shiftQuadOp n QuadWeightedSpace.id x - QuadWeightedSpace.id x =
      h * (1 - (x : ℝ) ^ 2 - (x : ℝ) * h) / (1 + ((x : ℝ) + h) ^ 2) := by
    rw [shiftQuadOp_apply, QuadWeightedSpace.id_apply, QuadWeightedSpace.id_apply]
    change ((1 + (x : ℝ) ^ 2) / (1 + ((x : ℝ) + h) ^ 2)) * ((x : ℝ) + h) - (x : ℝ) = _
    field_simp [hpos.ne']; ring
  rw [hval, abs_div, abs_mul, abs_of_nonneg hh0, abs_of_pos hpos, div_le_iff₀ hpos]
  have hx0 : 0 ≤ (x : ℝ) := x.property
  have habs : |1 - (x : ℝ) ^ 2 - (x : ℝ) * h| ≤ 1 + (x : ℝ) ^ 2 + (x : ℝ) * h := by
    rw [abs_le]; constructor <;> nlinarith
  have hx_le : (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 1)]
  have h1w : (1 : ℝ) ≤ 1 + ((x : ℝ) + h) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) + h)]
  have h1 : h * |1 - (x : ℝ) ^ 2 - (x : ℝ) * h| ≤ (3 * h + h ^ 2) * (1 + (x : ℝ) ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left habs hh0]
  exact (by simpa [h] using h1.trans (le_mul_of_one_le_right (by positivity) h1w))

private lemma shiftQuadOp_tendsto_sq :
    Tendsto (fun n ↦ shiftQuadOp n QuadWeightedSpace.sq) atTop (𝓝 QuadWeightedSpace.sq) := by
  refine tendsto_quadWeighted_of_linear_sq_inv_bound (c := 2) (by norm_num) fun n x ↦ ?_
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < 1 + ((x : ℝ) + h) ^ 2 := by positivity
  have hval : shiftQuadOp n QuadWeightedSpace.sq x - QuadWeightedSpace.sq x =
      h * (2 * (x : ℝ) + h) / (1 + ((x : ℝ) + h) ^ 2) := by
    rw [shiftQuadOp_apply, sq_apply, sq_apply]
    change ((1 + (x : ℝ) ^ 2) / (1 + ((x : ℝ) + h) ^ 2)) * ((x : ℝ) + h) ^ 2 - (x : ℝ) ^ 2 = _
    field_simp [hpos.ne']; ring
  have hx0 : 0 ≤ (x : ℝ) := x.property
  rw [hval, abs_div, abs_of_nonneg (mul_nonneg hh0 (by linarith)),
    abs_of_pos hpos, div_le_iff₀ hpos]
  have h2x : 2 * (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 1)]
  have h1w : (1 : ℝ) ≤ 1 + ((x : ℝ) + h) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) + h)]
  have h1 : h * (2 * (x : ℝ) + h) ≤ (2 * h + h ^ 2) * (1 + (x : ℝ) ^ 2) := by
    nlinarith [sq_nonneg (x : ℝ)]
  exact (by simpa [h] using h1.trans (le_mul_of_one_le_right (by positivity) h1w))

/-- Non-vacuity positive witness for Gadzhiev's weighted Korovkin theorem: there exists a sequence
of non-identity positive linear operators on `QuadWeightedSpace` converging on the three test
monomials `one`, `id`, `sq` and hence on all of `QuadWeightedSpace.starSubmodule`. -/
theorem exists_nontrivial_quadWeighted_korovkin_witness :
    ∃ L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace,
      (∀ n, L n ≠ PositiveLinearMap.id ℝ QuadWeightedSpace) ∧
      Tendsto (fun n ↦ L n QuadWeightedSpace.one) atTop (𝓝 QuadWeightedSpace.one) ∧
      Tendsto (fun n ↦ L n QuadWeightedSpace.id) atTop (𝓝 QuadWeightedSpace.id) ∧
      Tendsto (fun n ↦ L n QuadWeightedSpace.sq) atTop (𝓝 QuadWeightedSpace.sq) ∧
      ∀ f ∈ QuadWeightedSpace.starSubmodule, Tendsto (fun n ↦ L n f) atTop (𝓝 f) := by
  refine ⟨shiftQuadOp, fun n hEq ↦ ?_, shiftQuadOp_tendsto_one, shiftQuadOp_tendsto_id,
    shiftQuadOp_tendsto_sq, fun f hf ↦ tendsto_quadWeighted_of_mem_starSubmodule shiftQuadOp
      shiftQuadOp_tendsto_one shiftQuadOp_tendsto_id shiftQuadOp_tendsto_sq hf⟩
  have h0 : shiftQuadOp n QuadWeightedSpace.one ⟨0, le_rfl⟩ =
      QuadWeightedSpace.one ⟨0, le_rfl⟩ :=
    DFunLike.congr_fun (DFunLike.congr_fun hEq QuadWeightedSpace.one) ⟨0, le_rfl⟩
  rw [shiftQuadOp_apply, one_apply, one_apply] at h0
  change (1 + (0 : ℝ) ^ 2) / (1 + (0 + 1 / ((n : ℝ) + 1)) ^ 2) * 1 = 1 at h0
  have hpos : (0 : ℝ) < (1 / ((n : ℝ) + 1)) ^ 2 := by positivity
  have hden : (1 : ℝ) < 1 + (0 + 1 / ((n : ℝ) + 1)) ^ 2 := by nlinarith
  have hlt : (1 + (0 : ℝ) ^ 2) / (1 + (0 + 1 / ((n : ℝ) + 1)) ^ 2) * 1 < 1 := by
    rw [show (1 + (0 : ℝ) ^ 2) / (1 + (0 + 1 / ((n : ℝ) + 1)) ^ 2) * 1 =
      1 / (1 + (0 + 1 / ((n : ℝ) + 1)) ^ 2) by ring]
    exact (div_lt_one (by positivity)).mpr hden
  linarith

private noncomputable def dilateQuadOp (n : ℕ) : QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace :=
  compQuadWeighted
    (fun k x ↦ ⟨(1 + 1 / ((k : ℝ) + 1)) * (x : ℝ), mul_nonneg (by positivity) x.property⟩)
    (fun _ ↦ Continuous.subtype_mk (continuous_const.mul continuous_subtypeVal) _) n

private lemma dilateQuadOp_apply (n : ℕ) (f : QuadWeightedSpace) (x : Set.Ici (0 : ℝ)) :
    dilateQuadOp n f x = ((1 + (x : ℝ) ^ 2) / (1 + ((1 + 1 / ((n : ℝ) + 1)) * (x : ℝ)) ^ 2)) *
      f ⟨(1 + 1 / ((n : ℝ) + 1)) * (x : ℝ), mul_nonneg (by positivity) x.property⟩ := rfl

private lemma dilateQuadOp_tendsto_one :
    Tendsto (fun n ↦ dilateQuadOp n QuadWeightedSpace.one) atTop (𝓝 QuadWeightedSpace.one) := by
  refine tendsto_quadWeighted_of_linear_sq_inv_bound (c := 2) (by norm_num) fun n x ↦ ?_
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < 1 + ((1 + h) * (x : ℝ)) ^ 2 := by positivity
  have hval : dilateQuadOp n QuadWeightedSpace.one x - QuadWeightedSpace.one x =
      -((2 * h + h ^ 2) * (x : ℝ) ^ 2) / (1 + ((1 + h) * (x : ℝ)) ^ 2) := by
    rw [dilateQuadOp_apply, one_apply, one_apply]
    change ((1 + (x : ℝ) ^ 2) / (1 + ((1 + h) * (x : ℝ)) ^ 2)) * 1 - 1 = _
    field_simp [hpos.ne']; ring
  rw [hval, abs_div, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (2 * h + h ^ 2) * (x : ℝ) ^ 2),
    abs_of_pos hpos, div_le_iff₀ hpos]
  have h1w : (1 : ℝ) ≤ 1 + ((1 + h) * (x : ℝ)) ^ 2 :=
    by nlinarith [sq_nonneg ((1 + h) * (x : ℝ))]
  have h1 : (2 * h + h ^ 2) * (x : ℝ) ^ 2 ≤ (2 * h + h ^ 2) * (1 + (x : ℝ) ^ 2) := by
    nlinarith [show 0 ≤ 2 * h + h ^ 2 by positivity]
  exact (by simpa [h] using h1.trans (le_mul_of_one_le_right (by positivity) h1w))

private lemma dilateQuadOp_tendsto_id :
    Tendsto (fun n ↦ dilateQuadOp n QuadWeightedSpace.id) atTop (𝓝 QuadWeightedSpace.id) := by
  refine tendsto_quadWeighted_of_linear_sq_inv_bound (c := 2) (by norm_num) fun n x ↦ ?_
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < 1 + ((1 + h) * (x : ℝ)) ^ 2 := by positivity
  have hval : dilateQuadOp n QuadWeightedSpace.id x - QuadWeightedSpace.id x =
      h * (x : ℝ) * (1 - (1 + h) * (x : ℝ) ^ 2) / (1 + ((1 + h) * (x : ℝ)) ^ 2) := by
    rw [dilateQuadOp_apply, QuadWeightedSpace.id_apply, QuadWeightedSpace.id_apply]
    change ((1 + (x : ℝ) ^ 2) / (1 + ((1 + h) * (x : ℝ)) ^ 2)) * ((1 + h) * (x : ℝ)) - (x : ℝ) = _
    field_simp [hpos.ne']; ring
  rw [hval, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have hx0 : 0 ≤ (x : ℝ) := x.property
  have h1 : |1 - (1 + h) * (x : ℝ) ^ 2| ≤ 1 + (1 + h) * (x : ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x : ℝ)]
  have hx1 : (x : ℝ) ≤ 1 + (x : ℝ) ^ 2 := by nlinarith [sq_nonneg ((x : ℝ) - 1)]
  have hwx : 1 + (1 + h) * (x : ℝ) ^ 2 ≤ 1 + ((1 + h) * (x : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (x : ℝ)]
  calc
    |h * (x : ℝ) * (1 - (1 + h) * (x : ℝ) ^ 2)|
        = h * (x : ℝ) * |1 - (1 + h) * (x : ℝ) ^ 2| := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg hh0 hx0)]
    _ ≤ h * (x : ℝ) * (1 + (1 + h) * (x : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hh0 hx0)
    _ ≤ h * (1 + (x : ℝ) ^ 2) * (1 + ((1 + h) * (x : ℝ)) ^ 2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hx1 hh0) hwx (by positivity) (by positivity)
    _ ≤ (2 * (1 / ((n : ℝ) + 1)) + (1 / ((n : ℝ) + 1)) ^ 2) *
          (1 + (x : ℝ) ^ 2) * (1 + ((1 + h) * (x : ℝ)) ^ 2) := by
        change _ ≤ (2 * h + h ^ 2) * (1 + (x : ℝ) ^ 2) * (1 + ((1 + h) * (x : ℝ)) ^ 2)
        nlinarith [sq_nonneg h, show 0 ≤ (1 + (x : ℝ) ^ 2) * (1 + ((1 + h) * (x : ℝ)) ^ 2) by
          positivity]

private lemma dilateQuadOp_tendsto_sq :
    Tendsto (fun n ↦ dilateQuadOp n QuadWeightedSpace.sq) atTop (𝓝 QuadWeightedSpace.sq) := by
  refine tendsto_quadWeighted_of_linear_sq_inv_bound (c := 2) (by norm_num) fun n x ↦ ?_
  let h : ℝ := 1 / ((n : ℝ) + 1)
  have hh0 : 0 ≤ h := by positivity
  have hpos : 0 < 1 + ((1 + h) * (x : ℝ)) ^ 2 := by positivity
  have hval : dilateQuadOp n QuadWeightedSpace.sq x - QuadWeightedSpace.sq x =
      (2 * h + h ^ 2) * (x : ℝ) ^ 2 / (1 + ((1 + h) * (x : ℝ)) ^ 2) := by
    rw [dilateQuadOp_apply, sq_apply, sq_apply]
    change ((1 + (x : ℝ) ^ 2) / (1 + ((1 + h) * (x : ℝ)) ^ 2)) * ((1 + h) * (x : ℝ)) ^ 2 -
      (x : ℝ) ^ 2 = _; field_simp [hpos.ne']; ring
  rw [hval, abs_div, abs_of_nonneg (by positivity : 0 ≤ (2 * h + h ^ 2) * (x : ℝ) ^ 2),
    abs_of_pos hpos, div_le_iff₀ hpos]
  have h1w : (1 : ℝ) ≤ 1 + ((1 + h) * (x : ℝ)) ^ 2 := by nlinarith [sq_nonneg ((1 + h) * (x : ℝ))]
  have h1 : (2 * h + h ^ 2) * (x : ℝ) ^ 2 ≤ (2 * h + h ^ 2) * (1 + (x : ℝ) ^ 2) := by
    nlinarith [show 0 ≤ 2 * h + h ^ 2 by positivity]
  exact (by simpa [h] using h1.trans (le_mul_of_one_le_right (by positivity) h1w))

private noncomputable def oscQuadFun : QuadWeightedSpace where
  toContinuousMap := ⟨fun x : Set.Ici (0 : ℝ) ↦ (1 + (x : ℝ) ^ 2) * Real.cos (Real.pi * (x : ℝ)),
    by fun_prop⟩
  bounded' := ⟨1, fun x ↦ by
    change |(1 + (x : ℝ) ^ 2) * Real.cos (Real.pi * (x : ℝ))| ≤ 1 * (1 + (x : ℝ) ^ 2)
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 + (x : ℝ) ^ 2), one_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)).trans_eq
      (mul_one _)⟩

private lemma oscQuadFun_apply (x : Set.Ici (0 : ℝ)) :
    oscQuadFun x = (1 + (x : ℝ) ^ 2) * Real.cos (Real.pi * (x : ℝ)) := rfl

private lemma oscQuadFun_not_mem_starSubmodule : oscQuadFun ∉ QuadWeightedSpace.starSubmodule := by
  rintro ⟨ℓ, hℓ⟩
  have hratio : ∀ x : Set.Ici (0 : ℝ),
      oscQuadFun x / (1 + (x : ℝ) ^ 2) = Real.cos (Real.pi * (x : ℝ)) := fun x ↦ by
    rw [oscQuadFun_apply]; exact mul_div_cancel_left₀ _ (by positivity : 1 + (x : ℝ) ^ 2 ≠ 0)
  have hcos : Tendsto (fun x : Set.Ici (0 : ℝ) ↦ Real.cos (Real.pi * (x : ℝ))) atTop (𝓝 ℓ) :=
    hℓ.congr hratio
  have heven : Tendsto (fun k : ℕ ↦ (⟨2 * (k : ℝ), mul_nonneg zero_le_two (Nat.cast_nonneg k)⟩ :
      Set.Ici (0 : ℝ))) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (b : ℝ), fun k hk ↦ by
      have hceil : (b : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact Subtype.coe_le_coe.mp (hceil.trans (by linarith))⟩
  have hodd : Tendsto (fun k : ℕ ↦
      (⟨2 * (k : ℝ) + 1, add_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg k)) zero_le_one⟩ :
        Set.Ici (0 : ℝ)))
      atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (b : ℝ), fun k hk ↦ by
      have hceil : (b : ℝ) ≤ (k : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      exact Subtype.coe_le_coe.mp (hceil.trans (by linarith))⟩
  have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 ℓ) :=
    (hcos.comp heven).congr fun k ↦ by
      simp only [Function.comp_apply]
      rw [show Real.pi * (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi]
      simp [pow_mul]
  have hm1 : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 ℓ) :=
    (hcos.comp hodd).congr fun k ↦ by
      simp only [Function.comp_apply]
      rw [show Real.pi * (2 * (k : ℝ) + 1) = ((2 * k + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi]
      simp [pow_add, pow_mul]
  have h1eq : (1 : ℝ) = ℓ := tendsto_nhds_unique tendsto_const_nhds h1
  have hm1eq : (-1 : ℝ) = ℓ := tendsto_nhds_unique tendsto_const_nhds hm1
  linarith

private lemma two_le_norm_dilateQuadOp_oscQuadFun (n : ℕ) :
    2 ≤ ‖dilateQuadOp n oscQuadFun - oscQuadFun‖ := by
  let x : Set.Ici (0 : ℝ) := ⟨(n : ℝ) + 1, add_nonneg (Nat.cast_nonneg n) zero_le_one⟩
  have hnorm := abs_div_one_add_sq_le_norm (dilateQuadOp n oscQuadFun - oscQuadFun) x
  have ha_mul : (1 + 1 / ((n : ℝ) + 1)) * (x : ℝ) = (n : ℝ) + 2 := by
    change (1 + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) = (n : ℝ) + 2
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]; ring
  have heval : (dilateQuadOp n oscQuadFun x - oscQuadFun x) / (1 + (x : ℝ) ^ 2) =
      Real.cos (Real.pi * ((n : ℝ) + 2)) - Real.cos (Real.pi * ((n : ℝ) + 1)) := by
    have hwx_ne : 1 + (x : ℝ) ^ 2 ≠ 0 := by positivity
    rw [dilateQuadOp_apply, oscQuadFun_apply]
    have hsub_pt : (⟨(1 + 1 / ((n : ℝ) + 1)) * (x : ℝ), mul_nonneg (by positivity) x.property⟩ :
        Set.Ici (0 : ℝ)) = ⟨(n : ℝ) + 2, add_nonneg (Nat.cast_nonneg n) (by norm_num)⟩ :=
      Subtype.ext ha_mul
    rw [hsub_pt, oscQuadFun_apply]
    have hden : 1 + ((n : ℝ) + 2) ^ 2 ≠ 0 := by positivity
    have hxval : (x : ℝ) = (n : ℝ) + 1 := rfl
    rw [ha_mul]
    field_simp [hden, hwx_ne]
    rw [hxval, mul_comm Real.pi ((n : ℝ) + 1)]
  have hcos_diff : |Real.cos (Real.pi * ((n : ℝ) + 2)) - Real.cos (Real.pi * ((n : ℝ) + 1))| = 2 :=
    by
      rw [show Real.pi * ((n : ℝ) + 2) = Real.pi * ((n : ℝ) + 1) + Real.pi by ring,
        Real.cos_add_pi,
        show -Real.cos (Real.pi * ((n : ℝ) + 1)) - Real.cos (Real.pi * ((n : ℝ) + 1)) =
          -(2 * Real.cos (Real.pi * ((n : ℝ) + 1))) by ring,
        abs_neg, abs_mul, abs_of_nonneg zero_le_two,
        show Real.pi * ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi, abs_pow, abs_neg, abs_one, one_pow, mul_one]
  have hsub : |(dilateQuadOp n oscQuadFun - oscQuadFun) x| / (1 + (x : ℝ) ^ 2) = 2 := by
    rw [QuadWeightedSpace.sub_apply, ← abs_of_pos (by positivity : 0 < 1 + (x : ℝ) ^ 2),
      ← abs_div, heval, hcos_diff]
  linarith

/-- **Sharpness counterexample for Gadzhiev's weighted Korovkin theorem**: the subspace condition
`f ∈ QuadWeightedSpace.starSubmodule` cannot be dropped. There exist positive linear operators
`L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace` and `f : QuadWeightedSpace` with
`f ∉ starSubmodule` such that `L n` converges to `one`, `id`, and `sq` in `QuadWeightedSpace`,
yet `2 ≤ ‖L n f - f‖` for all `n` (so `L n f` fails to converge to `f`). -/
theorem exists_posLinearMap_seq_quadWeighted_not_tendsto :
    ∃ (L : ℕ → QuadWeightedSpace →ₚ[ℝ] QuadWeightedSpace) (f : QuadWeightedSpace),
      f ∉ QuadWeightedSpace.starSubmodule ∧
      Tendsto (fun n ↦ L n QuadWeightedSpace.one) atTop (𝓝 QuadWeightedSpace.one) ∧
      Tendsto (fun n ↦ L n QuadWeightedSpace.id) atTop (𝓝 QuadWeightedSpace.id) ∧
      Tendsto (fun n ↦ L n QuadWeightedSpace.sq) atTop (𝓝 QuadWeightedSpace.sq) ∧
      (∀ n, 2 ≤ ‖L n f - f‖) ∧
      ¬ Tendsto (fun n ↦ L n f) atTop (𝓝 f) := by
  refine ⟨dilateQuadOp, oscQuadFun, oscQuadFun_not_mem_starSubmodule, dilateQuadOp_tendsto_one,
    dilateQuadOp_tendsto_id, dilateQuadOp_tendsto_sq, two_le_norm_dilateQuadOp_oscQuadFun, ?_⟩
  intro htend
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend 1 one_pos
  have hlt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hlt
  linarith [two_le_norm_dilateQuadOp_oscQuadFun N]

end QuadWeightedKorovkin
end PositiveLinearMap
