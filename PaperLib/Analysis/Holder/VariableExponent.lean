module

public import TauCeti.Analysis.Holder.Normed

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Topology.MetricSpace.Holder

/-!
# Variable-Exponent Bounded Hölder Spaces

Global variable-exponent Hölder seminorms and the Banach space `TauCeti.VariableHolderSpace`
($C_b^{0,\alpha(\cdot)}(X, Y)$) of bounded continuous maps for $\alpha \colon X \to \mathbb{R}$
from a metric space $X$ to a real normed vector space $Y$.

## Main declarations

- `TauCeti.eVarHolderSeminorm`, `TauCeti.MemVarHolder`, `TauCeti.nnVarHolderSeminorm`,
  `TauCeti.varHolderSeminorm`, `TauCeti.varHolderSeminorm_eq_sSup`: variable-exponent seminorms.
- `TauCeti.varHolderSubmodule`, `TauCeti.VariableHolderSpace`,
  `TauCeti.VariableHolderSpace.constLIE`: Banach space $C_b^{0,\alpha(\cdot)}(X, Y)$ and canonical
  linear isometry with `TauCeti.HolderSpace` for constant $\alpha \in \mathbb{R}_{\ge 0}$.
- `TauCeti.VariableHolderSpace.ofExponentLeCLM`, `TauCeti.le_of_iSup_ofReal_div_lt_one`,
  `TauCeti.VariableHolderSpace.varHolderSeminorm_le_interpolate`,
  `TauCeti.VariableHolderSpace.tendsto_ofExponentLeCLM`: scale inclusion and interpolation.
- `TauCeti.VariableHolderSpace.exists_nonconst_variableHolderSpace_real`,
  `TauCeti.exists_memVarHolder_and_not_memVarHolder`,
  `TauCeti.forall_memVarHolder_iff_of_jump_at_zero`: non-vacuity and scale-separation witnesses.

## References

* Piotr Michał Bies, Michał Gaczkowski, Przemysław Górka, *Maximal operator in Hölder spaces*,
  arXiv:2303.16713 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti
universe u v

/-! ### Variable-exponent Hölder seminorms on pseudometric targets -/
section PseudoMetricSpace
variable {X : Type u} {Y : Type v} [MetricSpace X] [PseudoMetricSpace Y]
/-- Extended `ℝ≥0∞`-valued variable-exponent Hölder seminorm of `f : X → Y` for `α : X → ℝ`. -/
def eVarHolderSeminorm (α : X → ℝ) (f : X → Y) : ℝ≥0∞ :=
  ⨆ (x : X) (y : X) (_ : x ≠ y), ENNReal.ofReal (dist (f x) (f y) / dist x y ^ α x)

/-- Global variable-exponent Hölder membership predicate for `α : X → ℝ` and `f : X → Y`. -/
def MemVarHolder (α : X → ℝ) (f : X → Y) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃x y : X⦄, x ≠ y → dist (f x) (f y) ≤ C * dist x y ^ α x

/-- `ℝ≥0`-valued variable-exponent Hölder seminorm (defaulting to `0` at `⊤`). -/
def nnVarHolderSeminorm (α : X → ℝ) (f : X → Y) : ℝ≥0 := (eVarHolderSeminorm α f).toNNReal

/-- Real-valued variable-exponent Hölder seminorm (defaulting to `0` at `⊤`). -/
def varHolderSeminorm (α : X → ℝ) (f : X → Y) : ℝ := (nnVarHolderSeminorm α f : ℝ)

/-- Explicit supremum formula for `eVarHolderSeminorm`. -/
theorem eVarHolderSeminorm_def (α : X → ℝ) (f : X → Y) : eVarHolderSeminorm α f =
    ⨆ (x : X) (y : X) (_ : x ≠ y), ENNReal.ofReal (dist (f x) (f y) / dist x y ^ α x) := by rfl

/-- Explicit existential characterization of `MemVarHolder`. -/
theorem memVarHolder_def (α : X → ℝ) (f : X → Y) : MemVarHolder α f ↔
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃x y : X⦄, x ≠ y → dist (f x) (f y) ≤ C * dist x y ^ α x := by rfl

/-- Explicit formula for `nnVarHolderSeminorm`. -/
theorem nnVarHolderSeminorm_def (α : X → ℝ) (f : X → Y) :
    nnVarHolderSeminorm α f = (eVarHolderSeminorm α f).toNNReal := by rfl

/-- Explicit formula for `varHolderSeminorm`. -/
theorem varHolderSeminorm_def (α : X → ℝ) (f : X → Y) :
    varHolderSeminorm α f = (nnVarHolderSeminorm α f : ℝ) := by rfl

/-- The real variable-exponent Hölder seminorm is nonnegative. -/
theorem varHolderSeminorm_nonneg (α : X → ℝ) (f : X → Y) : 0 ≤ varHolderSeminorm α f :=
  NNReal.coe_nonneg _

@[simp, grind =] theorem eVarHolderSeminorm_const (α : X → ℝ) (c : Y) :
    eVarHolderSeminorm α (Function.const X c) = 0 := by simp [eVarHolderSeminorm_def]

@[simp, grind =] theorem eVarHolderSeminorm_zero [Zero Y] (α : X → ℝ) :
    eVarHolderSeminorm α (0 : X → Y) = 0 := eVarHolderSeminorm_const α 0

@[simp] theorem eVarHolderSeminorm_of_subsingleton [Subsingleton X] (α : X → ℝ) (f : X → Y) :
    eVarHolderSeminorm α f = 0 := by
  rw [eVarHolderSeminorm_def]; exact le_antisymm
    (iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ (hxy (Subsingleton.elim x y)).elim) zero_le

@[simp, grind =] theorem nnVarHolderSeminorm_const (α : X → ℝ) (c : Y) :
    nnVarHolderSeminorm α (Function.const X c) = 0 := by simp [nnVarHolderSeminorm_def]

@[simp, grind =] theorem nnVarHolderSeminorm_zero [Zero Y] (α : X → ℝ) :
    nnVarHolderSeminorm α (0 : X → Y) = 0 := nnVarHolderSeminorm_const α 0

@[simp] theorem nnVarHolderSeminorm_of_subsingleton [Subsingleton X] (α : X → ℝ) (f : X → Y) :
    nnVarHolderSeminorm α f = 0 := by simp [nnVarHolderSeminorm_def]

@[simp, grind =] theorem varHolderSeminorm_const (α : X → ℝ) (c : Y) :
    varHolderSeminorm α (Function.const X c) = 0 := by simp [varHolderSeminorm_def]

@[simp, grind =] theorem varHolderSeminorm_zero [Zero Y] (α : X → ℝ) :
    varHolderSeminorm α (0 : X → Y) = 0 := varHolderSeminorm_const α 0

@[simp] theorem varHolderSeminorm_of_subsingleton [Subsingleton X] (α : X → ℝ) (f : X → Y) :
    varHolderSeminorm α f = 0 := by simp [varHolderSeminorm_def]

@[simp] theorem memVarHolder_const (α : X → ℝ) (c : Y) : MemVarHolder α (Function.const X c) :=
  ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩

@[simp] theorem memVarHolder_zero [Zero Y] (α : X → ℝ) : MemVarHolder α (0 : X → Y) :=
  memVarHolder_const α 0

@[simp] theorem memVarHolder_of_subsingleton [Subsingleton X] (α : X → ℝ) (f : X → Y) :
    MemVarHolder α f := ⟨0, le_rfl, fun x y hxy ↦ (hxy (Subsingleton.elim x y)).elim⟩

/-- Upper bound on `eVarHolderSeminorm` from a pointwise difference-quotient bound. -/
theorem eVarHolderSeminorm_le_of_forall {α : X → ℝ} {f : X → Y} {C : ℝ}
    (h : ∀ ⦃x y : X⦄, x ≠ y → dist (f x) (f y) ≤ C * dist x y ^ α x) :
    eVarHolderSeminorm α f ≤ ENNReal.ofReal C := by
  rw [eVarHolderSeminorm_def]; exact iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦
    ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.2 hxy) (α x))).2 (h hxy))

private theorem dist_le_varHolderSeminorm_of_lt_top {α : X → ℝ} {f : X → Y}
    (hlt : eVarHolderSeminorm α f < ⊤) {x y : X} (hxy : x ≠ y) :
    dist (f x) (f y) ≤ varHolderSeminorm α f * dist x y ^ α x := by
  refine (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.2 hxy) (α x))).1
    ((ENNReal.ofReal_le_ofReal_iff (varHolderSeminorm_nonneg α f)).1 ?_)
  rw [varHolderSeminorm_def, nnVarHolderSeminorm_def, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toNNReal hlt.ne, eVarHolderSeminorm_def]
  exact le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl)

/-- Membership in `MemVarHolder α` is equivalent to `eVarHolderSeminorm α f < ⊤`. -/
theorem memVarHolder_iff_eVarHolderSeminorm_lt_top {α : X → ℝ} {f : X → Y} :
    MemVarHolder α f ↔ eVarHolderSeminorm α f < ⊤ :=
  ⟨fun ⟨_, _, hC⟩ ↦ (eVarHolderSeminorm_le_of_forall hC).trans_lt ENNReal.ofReal_lt_top,
    fun hlt ↦ ⟨varHolderSeminorm α f, varHolderSeminorm_nonneg α f, fun _ _ ↦
      dist_le_varHolderSeminorm_of_lt_top hlt⟩⟩

/-- Variable-exponent Hölder bound `dist (f x) (f y) ≤ varHolderSeminorm α f * dist x y ^ α x`. -/
theorem dist_le_varHolderSeminorm_mul_rpow {α : X → ℝ} {f : X → Y} (hf : MemVarHolder α f)
    {x y : X} (hxy : x ≠ y) : dist (f x) (f y) ≤ varHolderSeminorm α f * dist x y ^ α x :=
  dist_le_varHolderSeminorm_of_lt_top (memVarHolder_iff_eVarHolderSeminorm_lt_top.1 hf) hxy

/-- Symmetrized variable-exponent Hölder bound with `min (dist x y ^ α x) (dist x y ^ α y)`. -/
theorem dist_le_varHolderSeminorm_mul_min_rpow {α : X → ℝ} {f : X → Y} (hf : MemVarHolder α f)
    {x y : X} (hxy : x ≠ y) :
    dist (f x) (f y) ≤ varHolderSeminorm α f * min (dist x y ^ α x) (dist x y ^ α y) := by
  rw [mul_min_of_nonneg _ _ (varHolderSeminorm_nonneg α f)]
  exact le_min (dist_le_varHolderSeminorm_mul_rpow hf hxy)
    (by rw [dist_comm (f x), dist_comm x]; exact dist_le_varHolderSeminorm_mul_rpow hf hxy.symm)

/-- Least-constant bound for `varHolderSeminorm` from pointwise bounds across `x ≠ y`. -/
theorem varHolderSeminorm_le_of_forall {α : X → ℝ} {f : X → Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ⦃x y : X⦄, x ≠ y → dist (f x) (f y) ≤ C * dist x y ^ α x) :
    varHolderSeminorm α f ≤ C := by
  have hlt := memVarHolder_iff_eVarHolderSeminorm_lt_top.1 ⟨C, hC, h⟩
  refine (ENNReal.ofReal_le_ofReal_iff hC).1 ?_
  rw [varHolderSeminorm_def, nnVarHolderSeminorm_def, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toNNReal hlt.ne]
  exact eVarHolderSeminorm_le_of_forall h

/-- Least-constant bound for `varHolderSeminorm` from symmetrized minimum-power bounds. -/
theorem varHolderSeminorm_le_of_forall_min {α : X → ℝ} {f : X → Y} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ ⦃x y : X⦄, x ≠ y → dist (f x) (f y) ≤ C * min (dist x y ^ α x) (dist x y ^ α y)) :
    varHolderSeminorm α f ≤ C :=
  varHolderSeminorm_le_of_forall hC fun _ _ hxy ↦
    (h hxy).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hC)

/-- On a nontrivial metric space `X`, the set of real variable-exponent quotients is nonempty. -/
theorem nonempty_varHolderQuotients [Nontrivial X] (α : X → ℝ) (f : X → Y) :
    {q : ℝ | ∃ x y : X, x ≠ y ∧ q = dist (f x) (f y) / dist x y ^ α x}.Nonempty :=
  let ⟨x, y, hxy⟩ := exists_pair_ne X; ⟨_, x, y, hxy, rfl⟩

/-- When `MemVarHolder α f` holds, the set of real difference quotients is bounded above. -/
theorem MemVarHolder.bddAbove_varHolderQuotients {α : X → ℝ} {f : X → Y} (hf : MemVarHolder α f) :
    BddAbove {q : ℝ | ∃ x y : X, x ≠ y ∧ q = dist (f x) (f y) / dist x y ^ α x} := by
  refine ⟨varHolderSeminorm α f, ?_⟩; rintro _ ⟨x, y, hxy, rfl⟩
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.2 hxy) (α x))).2
    (dist_le_varHolderSeminorm_mul_rpow hf hxy)

/-- Guarded `sSup` characterization of `varHolderSeminorm` on a nontrivial metric space `X`. -/
theorem varHolderSeminorm_eq_sSup [Nontrivial X] {α : X → ℝ} {f : X → Y}
    (hf : MemVarHolder α f) : varHolderSeminorm α f =
      sSup {q : ℝ | ∃ x y : X, x ≠ y ∧ q = dist (f x) (f y) / dist x y ^ α x} := by
  have hbdd := hf.bddAbove_varHolderQuotients
  refine le_antisymm ?_ (csSup_le (nonempty_varHolderQuotients α f) fun _ ⟨x, y, hxy, hq⟩ ↦ hq ▸
    (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.2 hxy) (α x))).2
      (dist_le_varHolderSeminorm_mul_rpow hf hxy))
  obtain ⟨x₀, y₀, hxy₀⟩ := exists_pair_ne X
  refine varHolderSeminorm_le_of_forall
    ((div_nonneg dist_nonneg (Real.rpow_nonneg dist_nonneg _)).trans
      (le_csSup hbdd ⟨x₀, y₀, hxy₀, rfl⟩))
    fun x y hxy ↦ (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.2 hxy) (α x))).1
      (le_csSup hbdd ⟨x, y, hxy, rfl⟩)

@[simp] theorem eVarHolderSeminorm_const_exp (α : ℝ≥0) (f : X → Y) :
    eVarHolderSeminorm (fun _ : X ↦ (α : ℝ)) f = eHolderNorm α f :=
  (eHolderNorm_eq_iSup_dist (r := α) (f := f)).symm

@[simp] theorem nnVarHolderSeminorm_const_exp (α : ℝ≥0) (f : X → Y) :
    nnVarHolderSeminorm (fun _ : X ↦ (α : ℝ)) f = nnHolderNorm α f :=
  congrArg ENNReal.toNNReal (eVarHolderSeminorm_const_exp α f)

@[simp] theorem varHolderSeminorm_const_exp (α : ℝ≥0) (f : X → Y) :
    varHolderSeminorm (fun _ : X ↦ (α : ℝ)) f = (nnHolderNorm α f : ℝ) :=
  congrArg NNReal.toReal (nnVarHolderSeminorm_const_exp α f)

@[simp] theorem memVarHolder_const_exp_iff (α : ℝ≥0) (f : X → Y) :
    MemVarHolder (fun _ : X ↦ (α : ℝ)) f ↔ MemHolder α f := by
  rw [memVarHolder_iff_eVarHolderSeminorm_lt_top, eVarHolderSeminorm_const_exp, eHolderNorm_lt_top]
end PseudoMetricSpace

/-! ### Subadditivity and homogeneity on normed additive groups -/

section NormedAddCommGroup
variable {X : Type u} {Y : Type v} [MetricSpace X] [NormedAddCommGroup Y]
/-- Closure of `MemVarHolder` under pointwise addition. -/
protected theorem MemVarHolder.add {α : X → ℝ} {f g : X → Y}
    (hf : MemVarHolder α f) (hg : MemVarHolder α g) : MemVarHolder α (f + g) :=
  let ⟨Cf, hCf0, hCf⟩ := hf; let ⟨Cg, hCg0, hCg⟩ := hg
  ⟨Cf + Cg, add_nonneg hCf0 hCg0, fun x y hxy ↦ (dist_add_add_le (f x) (g x) (f y) (g y)).trans
    ((add_le_add (hCf hxy) (hCg hxy)).trans_eq (add_mul Cf Cg _).symm)⟩

/-- Closure of `MemVarHolder` under pointwise negation. -/
protected theorem MemVarHolder.neg {α : X → ℝ} {f : X → Y} (hf : MemVarHolder α f) :
    MemVarHolder α (-f) :=
  let ⟨C, hC0, hC⟩ := hf; ⟨C, hC0, fun _ _ hxy ↦ by simpa [dist_neg_neg] using hC hxy⟩

@[simp, grind =] theorem memVarHolder_neg_iff {α : X → ℝ} {f : X → Y} :
    MemVarHolder α (-f) ↔ MemVarHolder α f := ⟨fun h ↦ neg_neg f ▸ h.neg, MemVarHolder.neg⟩

/-- Closure of `MemVarHolder` under pointwise subtraction. -/
protected theorem MemVarHolder.sub {α : X → ℝ} {f g : X → Y}
    (hf : MemVarHolder α f) (hg : MemVarHolder α g) : MemVarHolder α (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Closure of `MemVarHolder` under scalar multiplication. -/
protected theorem MemVarHolder.smul {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 Y] [IsBoundedSMul 𝕜 Y]
    {α : X → ℝ} {f : X → Y} (c : 𝕜) (hf : MemVarHolder α f) : MemVarHolder α (c • f) :=
  let ⟨C, hC0, hC⟩ := hf
  ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC0, fun x y hxy ↦ (dist_smul_le c (f x) (f y)).trans
    ((mul_le_mul_of_nonneg_left (hC hxy) (norm_nonneg c)).trans_eq (mul_assoc _ _ _).symm)⟩

/-- Subadditivity of `eVarHolderSeminorm`. -/
theorem eVarHolderSeminorm_add_le (α : X → ℝ) (f g : X → Y) :
    eVarHolderSeminorm α (f + g) ≤ eVarHolderSeminorm α f + eVarHolderSeminorm α g := by
  rw [eVarHolderSeminorm_def]; refine iSup_le fun x ↦ iSup_le fun y ↦ iSup_le fun hxy ↦ ?_
  have hpos : 0 < dist x y ^ α x := Real.rpow_pos_of_pos (dist_pos.2 hxy) (α x)
  refine (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
    (dist_add_add_le (f x) (g x) (f y) (g y)) hpos.le).trans_eq (add_div _ _ _))).trans ?_
  rw [ENNReal.ofReal_add (div_nonneg dist_nonneg hpos.le) (div_nonneg dist_nonneg hpos.le)]
  exact add_le_add (le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl))
    (le_iSup₂_of_le x y (le_iSup_of_le hxy le_rfl))

/-- Subadditivity of `varHolderSeminorm` for maps in `MemVarHolder α`. -/
theorem varHolderSeminorm_add_le {α : X → ℝ} {f g : X → Y}
    (hf : MemVarHolder α f) (hg : MemVarHolder α g) :
    varHolderSeminorm α (f + g) ≤ varHolderSeminorm α f + varHolderSeminorm α g :=
  varHolderSeminorm_le_of_forall
    (add_nonneg (varHolderSeminorm_nonneg α f) (varHolderSeminorm_nonneg α g)) fun x y hxy ↦
      (dist_add_add_le (f x) (g x) (f y) (g y)).trans <|
        (add_le_add (dist_le_varHolderSeminorm_mul_rpow hf hxy)
          (dist_le_varHolderSeminorm_mul_rpow hg hxy)).trans_eq (add_mul _ _ _).symm

@[simp, grind =] theorem eVarHolderSeminorm_neg (α : X → ℝ) (f : X → Y) :
    eVarHolderSeminorm α (-f) = eVarHolderSeminorm α f := by
  simp only [eVarHolderSeminorm_def, Pi.neg_apply, dist_neg_neg]

@[simp, grind =] theorem nnVarHolderSeminorm_neg (α : X → ℝ) (f : X → Y) :
    nnVarHolderSeminorm α (-f) = nnVarHolderSeminorm α f := by simp [nnVarHolderSeminorm_def]

@[simp, grind =] theorem varHolderSeminorm_neg (α : X → ℝ) (f : X → Y) :
    varHolderSeminorm α (-f) = varHolderSeminorm α f := by simp [varHolderSeminorm_def]

/-- Subadditivity of `varHolderSeminorm` for differences of maps in `MemVarHolder α`. -/
theorem varHolderSeminorm_sub_le {α : X → ℝ} {f g : X → Y}
    (hf : MemVarHolder α f) (hg : MemVarHolder α g) :
    varHolderSeminorm α (f - g) ≤ varHolderSeminorm α f + varHolderSeminorm α g := by
  rw [sub_eq_add_neg, ← varHolderSeminorm_neg α g]; exact varHolderSeminorm_add_le hf hg.neg
section SMul
variable {𝕜 : Type*} [SeminormedRing 𝕜] [Module 𝕜 Y] [NormSMulClass 𝕜 Y]
@[simp, grind =] theorem eVarHolderSeminorm_smul (c : 𝕜) (α : X → ℝ) (f : X → Y) :
    eVarHolderSeminorm α (c • f) = ‖c‖₊ * eVarHolderSeminorm α f := by
  simp only [eVarHolderSeminorm_def, ENNReal.mul_iSup]
  refine iSup_congr fun x ↦ iSup_congr fun y ↦ iSup_congr fun _ ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, dist_smul₀, mul_div_assoc,
    ENNReal.ofReal_mul (norm_nonneg c), ← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

@[simp, grind =] theorem nnVarHolderSeminorm_smul (c : 𝕜) (α : X → ℝ) (f : X → Y) :
    nnVarHolderSeminorm α (c • f) = ‖c‖₊ * nnVarHolderSeminorm α f := by
  rw [nnVarHolderSeminorm_def, nnVarHolderSeminorm_def, eVarHolderSeminorm_smul,
    ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]

@[simp, grind =] theorem varHolderSeminorm_smul (c : 𝕜) (α : X → ℝ) (f : X → Y) :
    varHolderSeminorm α (c • f) = ‖c‖ * varHolderSeminorm α f := by simp [varHolderSeminorm_def]
end SMul
end NormedAddCommGroup

/-! ### Ratio supremum helpers and the Banach space `VariableHolderSpace` -/

/-- If `0 < α x`, `0 ≤ β x`, and `(⨆ x : X, ENNReal.ofReal (β x / α x)) < 1`, there exists a
uniform ratio bound `θ ∈ [0, 1)` with `β x / α x ≤ θ` for all `x : X`. -/
theorem exists_mem_Ico_le_of_iSup_ofReal_div_lt_one {X : Type*} {α β : X → ℝ}
    (hα : ∀ x, 0 < α x) (hβ : ∀ x, 0 ≤ β x)
    (hsup : (⨆ x : X, ENNReal.ofReal (β x / α x)) < 1) :
    ∃ θ ∈ Ico (0 : ℝ) 1, ∀ x, β x / α x ≤ θ := by
  set e : ℝ≥0∞ := ⨆ x : X, ENNReal.ofReal (β x / α x)
  have he_top : e ≠ ⊤ := (hsup.trans_le le_top).ne
  refine ⟨e.toReal, ⟨ENNReal.toReal_nonneg, ?_⟩, fun x ↦ ?_⟩
  · simpa using (ENNReal.toReal_lt_toReal he_top ENNReal.one_ne_top).2 hsup
  · rw [← ENNReal.toReal_ofReal (div_nonneg (hβ x) (hα x).le)]
    exact ENNReal.toReal_mono he_top (le_iSup (fun y ↦ ENNReal.ofReal (β y / α y)) x)

/-- If `0 < α x`, `0 ≤ β x`, and `(⨆ x : X, ENNReal.ofReal (β x / α x)) < 1`, then `β x ≤ α x`. -/
theorem le_of_iSup_ofReal_div_lt_one {X : Type*} {α β : X → ℝ}
    (hα : ∀ x, 0 < α x) (hβ : ∀ x, 0 ≤ β x)
    (hsup : (⨆ x : X, ENNReal.ofReal (β x / α x)) < 1) : ∀ x, β x ≤ α x :=
  let ⟨_, hθ_mem, hθ⟩ := exists_mem_Ico_le_of_iSup_ofReal_div_lt_one hα hβ hsup
  fun x ↦ (div_le_one (hα x)).1 ((hθ x).trans hθ_mem.2.le)

/-- The `ℝ`-submodule of bounded continuous maps satisfying `MemVarHolder α`. -/
def varHolderSubmodule {X : Type u} (α : X → ℝ) (Y : Type v) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] : Submodule ℝ (X →ᵇ Y) where
  carrier := {f | MemVarHolder α (f : X → Y)}
  zero_mem' := memVarHolder_zero α
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

@[simp, grind =] theorem mem_varHolderSubmodule_iff {X : Type u} {Y : Type v} {α : X → ℝ}
    [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →ᵇ Y) :
    f ∈ varHolderSubmodule α Y ↔ MemVarHolder α (f : X → Y) := by rfl

/-- The Banach space $C_b^{0,\alpha(\cdot)}(X, Y)$ of bounded continuous variable-exponent Hölder
functions equipped with `‖f‖ = ‖f.toBoundedContinuousFunction‖ + varHolderSeminorm α f`. -/
structure VariableHolderSpace {X : Type u} (α : X → ℝ) (Y : Type v) [MetricSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The underlying bounded continuous variable-exponent Hölder function. -/
  toVarHolderSubmodule : varHolderSubmodule α Y

namespace VariableHolderSpace
variable {X : Type u} {Y : Type v} [MetricSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

section Basic
variable {α : X → ℝ}
/-- Coercion of a `VariableHolderSpace` element to a bare function `X → Y`. -/
instance instCoeFun : CoeFun (VariableHolderSpace α Y) fun _ ↦ X → Y :=
    ⟨fun f ↦ f.toVarHolderSubmodule.val⟩

/-- The underlying bounded continuous function. -/
def toBoundedContinuousFunction (f : VariableHolderSpace α Y) : X →ᵇ Y := f.toVarHolderSubmodule.val

/-- Construct an element of `VariableHolderSpace α Y` from `f : X →ᵇ Y` and `MemVarHolder α f`. -/
def ofBoundedContinuousFunction (f : X →ᵇ Y) (hf : MemVarHolder α (f : X → Y)) :
    VariableHolderSpace α Y := ⟨⟨f, hf⟩⟩

@[simp, grind =] theorem toBoundedContinuousFunction_ofBoundedContinuousFunction (f : X →ᵇ Y)
    (hf : MemVarHolder α (f : X → Y)) :
    (ofBoundedContinuousFunction f hf).toBoundedContinuousFunction = f := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_apply (f : VariableHolderSpace α Y) (x : X) :
    f.toBoundedContinuousFunction x = f x := by rfl

@[simp, grind =] theorem coe_toBoundedContinuousFunction (f : VariableHolderSpace α Y) :
    (f.toBoundedContinuousFunction : X → Y) = f := by rfl

@[simp, grind =] theorem ofBoundedContinuousFunction_apply (f : X →ᵇ Y)
    (hf : MemVarHolder α (f : X → Y)) (x : X) : ofBoundedContinuousFunction f hf x = f x := by rfl

/-- Every element of `VariableHolderSpace α Y` is continuous on `X`, even when `α x ≤ 0`. -/
theorem continuous (f : VariableHolderSpace α Y) : Continuous (f : X → Y) :=
  f.toBoundedContinuousFunction.continuous

/-- Every element of `VariableHolderSpace α Y` satisfies `MemVarHolder α`. -/
theorem memVarHolder (f : VariableHolderSpace α Y) : MemVarHolder α (f : X → Y) :=
  f.toVarHolderSubmodule.property

private theorem memVarHolder_bcf (f : VariableHolderSpace α Y) :
    MemVarHolder α (f.toBoundedContinuousFunction : X → Y) := f.toVarHolderSubmodule.property

/-- Pointwise extensionality on `VariableHolderSpace α Y`. -/
@[ext] theorem ext {f g : VariableHolderSpace α Y} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; congr 1; apply Subtype.ext; ext x; exact h x

/-- The forgetful map to `X →ᵇ Y` is injective. -/
theorem toBoundedContinuousFunction_injective :
    Function.Injective (toBoundedContinuousFunction : VariableHolderSpace α Y → X →ᵇ Y) :=
  fun _ _ h ↦ ext fun x ↦ DFunLike.congr_fun h x

private theorem norm_apply_le_bcf (f : VariableHolderSpace α Y) (x : X) :
    ‖f x‖ ≤ ‖f.toBoundedContinuousFunction‖ := f.toBoundedContinuousFunction.norm_coe_le_norm x

instance : Zero (VariableHolderSpace α Y) := ⟨⟨0⟩⟩

instance : Add (VariableHolderSpace α Y) :=
    ⟨fun f g ↦ ⟨f.toVarHolderSubmodule + g.toVarHolderSubmodule⟩⟩

instance : Neg (VariableHolderSpace α Y) := ⟨fun f ↦ ⟨-f.toVarHolderSubmodule⟩⟩

instance : Sub (VariableHolderSpace α Y) :=
    ⟨fun f g ↦ ⟨f.toVarHolderSubmodule - g.toVarHolderSubmodule⟩⟩

instance : SMul ℝ (VariableHolderSpace α Y) := ⟨fun c f ↦ ⟨c • f.toVarHolderSubmodule⟩⟩

instance : SMul ℕ (VariableHolderSpace α Y) := ⟨fun n f ↦ ⟨n • f.toVarHolderSubmodule⟩⟩

instance : SMul ℤ (VariableHolderSpace α Y) := ⟨fun n f ↦ ⟨n • f.toVarHolderSubmodule⟩⟩

section AlgSimp
variable (f g : VariableHolderSpace α Y) (c : ℝ) (x : X) (n : ℕ) (m : ℤ)
@[simp, grind =] theorem toBoundedContinuousFunction_zero :
    (0 : VariableHolderSpace α Y).toBoundedContinuousFunction = 0 := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_add : (f + g).toBoundedContinuousFunction =
    f.toBoundedContinuousFunction + g.toBoundedContinuousFunction := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_neg :
    (-f).toBoundedContinuousFunction = -f.toBoundedContinuousFunction := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_sub : (f - g).toBoundedContinuousFunction =
    f.toBoundedContinuousFunction - g.toBoundedContinuousFunction := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_smul :
    (c • f).toBoundedContinuousFunction = c • f.toBoundedContinuousFunction := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_nsmul :
    (n • f).toBoundedContinuousFunction = n • f.toBoundedContinuousFunction := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_zsmul :
    (m • f).toBoundedContinuousFunction = m • f.toBoundedContinuousFunction := by rfl

@[simp, grind =] theorem zero_apply : (0 : VariableHolderSpace α Y) x = 0 := by rfl

@[simp, grind =] theorem add_apply : (f + g) x = f x + g x := by rfl

@[simp, grind =] theorem neg_apply : (-f) x = -f x := by rfl

@[simp, grind =] theorem sub_apply : (f - g) x = f x - g x := by rfl

@[simp, grind =] theorem smul_apply : (c • f) x = c • f x := by rfl
end AlgSimp

instance : AddCommGroup (VariableHolderSpace α Y) :=
  Function.Injective.addCommGroup toBoundedContinuousFunction toBoundedContinuousFunction_injective
    toBoundedContinuousFunction_zero toBoundedContinuousFunction_add toBoundedContinuousFunction_neg
    toBoundedContinuousFunction_sub (fun f n ↦ toBoundedContinuousFunction_nsmul f n)
    (fun f m ↦ toBoundedContinuousFunction_zsmul f m)

instance : Module ℝ (VariableHolderSpace α Y) :=
  Function.Injective.module ℝ
    ({ toFun := toBoundedContinuousFunction, map_zero' := toBoundedContinuousFunction_zero,
       map_add' := toBoundedContinuousFunction_add } : VariableHolderSpace α Y →+ (X →ᵇ Y))
    toBoundedContinuousFunction_injective fun c f ↦ toBoundedContinuousFunction_smul f c

/-- The supremum-plus-seminorm norm `‖f‖_∞ + [f]_{α(·)}` on `VariableHolderSpace α Y`. -/
instance instNorm : Norm (VariableHolderSpace α Y) where
  norm f := ‖f.toBoundedContinuousFunction‖ + varHolderSeminorm α (f : X → Y)

/-- Explicit formula for the norm on `VariableHolderSpace α Y`. -/
theorem norm_def (f : VariableHolderSpace α Y) :
    ‖f‖ = ‖f.toBoundedContinuousFunction‖ + varHolderSeminorm α (f : X → Y) := by rfl

/-- Normed additive commutative group structure on `VariableHolderSpace α Y`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (VariableHolderSpace α Y) :=
  let core : NormedSpace.Core ℝ (VariableHolderSpace α Y) :=
    { norm_nonneg := fun f ↦
        add_nonneg (norm_nonneg f.toBoundedContinuousFunction) (varHolderSeminorm_nonneg α f)
      norm_smul := fun c f ↦ by
        rw [norm_def, norm_def, toBoundedContinuousFunction_smul,
          show ((c • f : VariableHolderSpace α Y) : X → Y) = c • (f : X → Y) from rfl,
          norm_smul, varHolderSeminorm_smul, Real.norm_eq_abs, ← mul_add]
      norm_triangle := fun f g ↦ by
        rw [norm_def, norm_def, norm_def, toBoundedContinuousFunction_add,
          show ((f + g : VariableHolderSpace α Y) : X → Y) = f + g from rfl]
        linarith [norm_add_le f.toBoundedContinuousFunction g.toBoundedContinuousFunction,
          varHolderSeminorm_add_le f.memVarHolder g.memVarHolder]
      norm_eq_zero_iff := fun f ↦ by
        refine ⟨fun hf ↦ ext fun x ↦ norm_eq_zero.mp ?_, fun h ↦ by
          rw [h, norm_def, toBoundedContinuousFunction_zero, norm_zero,
            show ((0 : VariableHolderSpace α Y) : X → Y) = 0 from rfl,
            varHolderSeminorm_zero, add_zero]⟩
        exact le_antisymm ((norm_apply_le_bcf f x).trans (by
          rw [norm_def] at hf; linarith [varHolderSeminorm_nonneg α (f : X → Y)]))
          (norm_nonneg (f x)) }
  NormedAddCommGroup.ofCore core

/-- Real normed vector space structure on `VariableHolderSpace α Y`. -/
instance instNormedSpace : NormedSpace ℝ (VariableHolderSpace α Y) where
  toModule := inferInstance
  norm_smul_le c f := by
    rw [norm_def, norm_def, toBoundedContinuousFunction_smul,
      show ((c • f : VariableHolderSpace α Y) : X → Y) = c • (f : X → Y) from rfl,
      norm_smul, varHolderSeminorm_smul, ← mul_add]

/-- The supremum norm is bounded by `‖f‖`. -/
theorem norm_toBoundedContinuousFunction_le (f : VariableHolderSpace α Y) :
    ‖f.toBoundedContinuousFunction‖ ≤ ‖f‖ := le_add_of_nonneg_right (varHolderSeminorm_nonneg α f)

/-- The variable-exponent Hölder seminorm is bounded by `‖f‖`. -/
theorem varHolderSeminorm_le_norm (f : VariableHolderSpace α Y) :
    varHolderSeminorm α (f : X → Y) ≤ ‖f‖ :=
  le_add_of_nonneg_left (norm_nonneg f.toBoundedContinuousFunction)

/-- Every point evaluation is bounded in norm by `‖f‖`. -/
theorem norm_apply_le_norm (f : VariableHolderSpace α Y) (x : X) : ‖f x‖ ≤ ‖f‖ :=
  (norm_apply_le_bcf f x).trans f.norm_toBoundedContinuousFunction_le

/-- Pointwise Hölder bound with `varHolderSeminorm α f` for `x ≠ y`. -/
theorem dist_apply_le_varHolderSeminorm_mul_rpow (f : VariableHolderSpace α Y) {x y : X}
    (hxy : x ≠ y) : dist (f x) (f y) ≤ varHolderSeminorm α (f : X → Y) * dist x y ^ α x :=
  dist_le_varHolderSeminorm_mul_rpow f.memVarHolder hxy

/-- Pointwise Hölder bound with `‖f‖` for `x ≠ y`. -/
theorem dist_apply_le_norm_mul_rpow (f : VariableHolderSpace α Y) {x y : X} (hxy : x ≠ y) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y ^ α x :=
  (f.dist_apply_le_varHolderSeminorm_mul_rpow hxy).trans
    (mul_le_mul_of_nonneg_right f.varHolderSeminorm_le_norm (Real.rpow_nonneg dist_nonneg _))

/-- Symmetrized pointwise Hölder bound with `‖f‖` for `x ≠ y`. -/
theorem dist_apply_le_norm_mul_min_rpow (f : VariableHolderSpace α Y) {x y : X} (hxy : x ≠ y) :
    dist (f x) (f y) ≤ ‖f‖ * min (dist x y ^ α x) (dist x y ^ α y) :=
  (dist_le_varHolderSeminorm_mul_min_rpow f.memVarHolder hxy).trans
    (mul_le_mul_of_nonneg_right f.varHolderSeminorm_le_norm
      (le_min (Real.rpow_nonneg dist_nonneg _) (Real.rpow_nonneg dist_nonneg _)))

/-- A constant map viewed as an element of `VariableHolderSpace α Y`. -/
def const (c : Y) : VariableHolderSpace α Y :=
  ofBoundedContinuousFunction (BoundedContinuousFunction.const X c) (memVarHolder_const α c)

@[simp, grind =] theorem toBoundedContinuousFunction_const (c : Y) :
    (const (α := α) c).toBoundedContinuousFunction = BoundedContinuousFunction.const X c := by rfl

@[simp, grind =] theorem const_apply (c : Y) (x : X) : const (α := α) c x = c := by rfl

/-- The `VariableHolderSpace` norm of a constant is at most the norm of its value. -/
theorem norm_const_le (c : Y) : ‖const (α := α) c‖ ≤ ‖c‖ := by
  rw [norm_def, show ((const (α := α) c : VariableHolderSpace α Y) : X → Y) =
      Function.const X c from rfl, varHolderSeminorm_const, add_zero,
    toBoundedContinuousFunction_const]
  exact BoundedContinuousFunction.norm_const_le c

@[simp] theorem norm_const [Nonempty X] (c : Y) : ‖const (α := α) c‖ = ‖c‖ :=
  let ⟨x⟩ := ‹Nonempty X›
  le_antisymm (norm_const_le c) (by simpa using (const (α := α) c).norm_apply_le_norm x)

@[simp, grind =] theorem const_zero : const (α := α) (0 : Y) = 0 := ext fun _ ↦ rfl

@[simp, grind =] theorem const_add (c d : Y) :
    const (α := α) (c + d) = const c + const d := ext fun _ ↦ rfl

@[simp, grind =] theorem const_smul (c : ℝ) (d : Y) :
    const (α := α) (c • d) = c • const d := ext fun _ ↦ rfl

/-- Constant functions as a continuous `ℝ`-linear map `Y →L[ℝ] VariableHolderSpace α Y`. -/
def constCLM : Y →L[ℝ] VariableHolderSpace α Y :=
  LinearMap.mkContinuous { toFun := const, map_add' := const_add, map_smul' := const_smul }
    1 fun c ↦ by simpa using norm_const_le (α := α) c

@[simp, grind =] theorem constCLM_apply (c : Y) : constCLM (α := α) c = const c := by rfl

/-- `constCLM` has operator norm at most `1`. -/
theorem norm_constCLM_le_one : ‖constCLM (α := α) (Y := Y)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Forgetful inclusion `VariableHolderSpace α Y →L[ℝ] (X →ᵇ Y)` of operator norm at most `1`. -/
def toBoundedContinuousFunctionCLM : VariableHolderSpace α Y →L[ℝ] (X →ᵇ Y) :=
  LinearMap.mkContinuous
    { toFun := toBoundedContinuousFunction, map_add' := toBoundedContinuousFunction_add,
      map_smul' := fun c f ↦ toBoundedContinuousFunction_smul f c }
    1 fun f ↦ by simpa using f.norm_toBoundedContinuousFunction_le

@[simp, grind =] theorem toBoundedContinuousFunctionCLM_apply (f : VariableHolderSpace α Y) :
    toBoundedContinuousFunctionCLM f = f.toBoundedContinuousFunction := by rfl

/-- Forgetting the variable-exponent Hölder seminorm has operator norm at most `1`. -/
theorem norm_toBoundedContinuousFunctionCLM_le_one :
    ‖toBoundedContinuousFunctionCLM (α := α) (Y := Y)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Point evaluation at `x : X` as a continuous linear map on `VariableHolderSpace α Y`. -/
def evalCLM (x : X) : VariableHolderSpace α Y →L[ℝ] Y :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp toBoundedContinuousFunctionCLM

@[simp, grind =] theorem evalCLM_apply (x : X) (f : VariableHolderSpace α Y) :
    evalCLM x f = f x := by rfl

/-- Point evaluation at `x : X` has operator norm at most `1`. -/
theorem norm_evalCLM_le_one (x : X) : ‖evalCLM (α := α) (Y := Y) x‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by simpa using f.norm_apply_le_norm x

private theorem dist_sub_limit_le_of_tendsto {u : ℕ → VariableHolderSpace α Y} {F : X →ᵇ Y}
    (hF : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop (𝓝 F))
    {N : ℕ} {C : ℝ} (hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ C) {x y : X} (hxy : x ≠ y) :
    dist (F x - u N x) (F y - u N y) ≤ C * dist x y ^ α x := by
  have hx := ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto F).comp hF
  have hy := ((BoundedContinuousFunction.evalCLM ℝ y).continuous.tendsto F).comp hF
  refine le_of_tendsto ((hx.sub tendsto_const_nhds).dist (hy.sub tendsto_const_nhds)) ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simpa only [Function.comp_apply, BoundedContinuousFunction.evalCLM_apply,
    toBoundedContinuousFunction_apply, sub_apply] using
    ((u n - u N).dist_apply_le_norm_mul_rpow hxy).trans
      (mul_le_mul_of_nonneg_right (hbound n hn) (Real.rpow_nonneg dist_nonneg _))

/-- Completeness: `VariableHolderSpace α Y` is a Banach space whenever `Y` is complete. -/
instance instCompleteSpace [CompleteSpace Y] : CompleteSpace (VariableHolderSpace α Y) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    obtain ⟨F, hF⟩ := cauchySeq_tendsto_of_complete <|
      (toBoundedContinuousFunctionCLM (α := α) (Y := Y)).uniformContinuous.comp_cauchySeq hu
    rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N₀, hN₀⟩
    have hbound₀ : ∀ n ≥ N₀, ‖u n - u N₀‖ ≤ 1 := fun n hn ↦ by
      simpa only [dist_eq_norm] using (hN₀ n hn N₀ le_rfl).le
    have hsub₀ : MemVarHolder α (fun x ↦ F x - u N₀ x) :=
      ⟨1, zero_le_one, fun _ _ hxy ↦ dist_sub_limit_le_of_tendsto hF hbound₀ hxy⟩
    let limF : VariableHolderSpace α Y := ofBoundedContinuousFunction F
      ((funext fun x ↦ sub_add_cancel (F x) (u N₀ x)) ▸ hsub₀.add (u N₀).memVarHolder)
    refine ⟨limF, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
    rcases Metric.cauchySeq_iff.mp hu (ε / 4) (by linarith) with ⟨N, hN⟩
    have hbound : ∀ n ≥ N, ‖u n - u N‖ ≤ ε / 4 := fun n hn ↦ by
      simpa only [dist_eq_norm] using (hN n hn N le_rfl).le
    have hsemN : varHolderSeminorm α ((limF - u N : VariableHolderSpace α Y) : X → Y) ≤ ε / 4 :=
      varHolderSeminorm_le_of_forall (by linarith) fun _ _ hxy ↦ by
        simpa [limF] using dist_sub_limit_le_of_tendsto hF hbound hxy
    have hsupN : ‖(limF - u N).toBoundedContinuousFunction‖ ≤ ε / 4 := by
      rw [toBoundedContinuousFunction_sub, toBoundedContinuousFunction_ofBoundedContinuousFunction,
        ← dist_eq_norm]
      refine le_of_tendsto (hF.dist tendsto_const_nhds) ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simpa only [dist_eq_norm, Function.comp_apply, toBoundedContinuousFunctionCLM_apply,
        ← toBoundedContinuousFunction_sub] using
        ((u n - u N).norm_toBoundedContinuousFunction_le).trans (hbound n hn)
    refine ⟨N, fun n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hlimN : ‖u N - limF‖ ≤ ε / 2 := by rw [norm_sub_rev, norm_def]; linarith
    linarith [norm_sub_le_norm_sub_add_norm_sub (u n) (u N) limF, hbound n hn]
end Basic

/-! ### Constant-exponent linear isometry equivalence with `TauCeti.HolderSpace` -/

/-- Canonical surjective `ℝ`-linear isometry identifying `VariableHolderSpace` for a constant
exponent `fun _ : X ↦ (α : ℝ)` (`α : ℝ≥0`) with `TauCeti.HolderSpace α X Y`. -/
def constLIE (α : ℝ≥0) : VariableHolderSpace (fun _ : X ↦ (α : ℝ)) Y ≃ₗᵢ[ℝ] HolderSpace α X Y where
  toFun f := HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
    ((memVarHolder_const_exp_iff α (f.toBoundedContinuousFunction : X → Y)).1 f.memVarHolder_bcf)
  map_add' _ _ := HolderSpace.ext fun _ ↦ by simp
  map_smul' _ _ := HolderSpace.ext fun _ ↦ by simp
  invFun g := ofBoundedContinuousFunction g.toBoundedContinuousFunction
    ((memVarHolder_const_exp_iff α (g.toBoundedContinuousFunction : X → Y)).2 g.memHolder)
  left_inv _ := ext fun _ ↦ by simp
  right_inv _ := HolderSpace.ext fun _ ↦ by simp
  norm_map' f := by
    change ‖HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction _‖ = ‖f‖
    rw [HolderSpace.norm_def, norm_def,
      HolderSpace.toBoundedContinuousFunction_ofBoundedContinuousFunction,
      coe_toBoundedContinuousFunction, varHolderSeminorm_const_exp]

@[simp] theorem constLIE_apply (α : ℝ≥0) (f : VariableHolderSpace (fun _ : X ↦ (α : ℝ)) Y)
    (x : X) : constLIE α f x = f x := by simp [constLIE]

@[simp] theorem constLIE_symm_apply (α : ℝ≥0) (g : HolderSpace α X Y) (x : X) :
    (constLIE α).symm g x = g x := by
  change ofBoundedContinuousFunction g.toBoundedContinuousFunction _ x = g x; simp

@[simp] theorem toBoundedContinuousFunction_constLIE (α : ℝ≥0)
    (f : VariableHolderSpace (fun _ : X ↦ (α : ℝ)) Y) :
    (constLIE α f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  simp [constLIE]

@[simp] theorem toBoundedContinuousFunction_constLIE_symm (α : ℝ≥0) (g : HolderSpace α X Y) :
    ((constLIE α).symm g).toBoundedContinuousFunction = g.toBoundedContinuousFunction := by rfl

/-! ### Unbounded-domain scale inclusion and multiplicative seminorm interpolation -/

section ScaleAndInterpolation
variable {α β γ : X → ℝ}
private theorem dist_le_add_two_mul_norm_mul_rpow (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) {x y : X} (hxy : x ≠ y) : dist (f x) (f y) ≤
      (varHolderSeminorm α (f : X → Y) + 2 * ‖f.toBoundedContinuousFunction‖) * dist x y ^ β x := by
  have hd : 0 < dist x y := dist_pos.2 hxy
  have hsem0 : 0 ≤ varHolderSeminorm α (f : X → Y) := varHolderSeminorm_nonneg α f
  have hrpow0 : 0 ≤ dist x y ^ β x := Real.rpow_nonneg hd.le _
  rw [add_mul]; rcases le_or_gt (dist x y) 1 with hd1 | hd1
  · have h1 := (f.dist_apply_le_varHolderSeminorm_mul_rpow hxy).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (hβα x)) hsem0)
    linarith [mul_nonneg (mul_nonneg zero_le_two (norm_nonneg f.toBoundedContinuousFunction))
      hrpow0]
  · have hosc : dist (f x) (f y) ≤ 2 * ‖f.toBoundedContinuousFunction‖ :=
      (dist_le_norm_add_norm (f x) (f y)).trans
        (by linarith [norm_apply_le_bcf f x, norm_apply_le_bcf f y])
    have h2 := hosc.trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hd1.le (hβ0 x)))
    linarith [mul_nonneg hsem0 hrpow0]

/-- Every `f : VariableHolderSpace α Y` satisfies `MemVarHolder β f` when `0 ≤ β x ≤ α x`. -/
theorem memVarHolder_of_le (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) : MemVarHolder β (f : X → Y) :=
  ⟨varHolderSeminorm α (f : X → Y) + 2 * ‖f.toBoundedContinuousFunction‖,
    add_nonneg (varHolderSeminorm_nonneg α f) (mul_nonneg zero_le_two (norm_nonneg _)),
    fun _ _ hxy ↦ dist_le_add_two_mul_norm_mul_rpow hβ0 hβα f hxy⟩

/-- Unbounded-domain scale-one seminorm bound `[f]_β ≤ [f]_α + 2 ‖f‖_∞` for `0 ≤ β x ≤ α x`. -/
theorem varHolderSeminorm_le_add_two_mul_norm (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) : varHolderSeminorm β (f : X → Y) ≤
      varHolderSeminorm α (f : X → Y) + 2 * ‖f.toBoundedContinuousFunction‖ :=
  varHolderSeminorm_le_of_forall
    (add_nonneg (varHolderSeminorm_nonneg α f) (mul_nonneg zero_le_two (norm_nonneg _)))
    fun _ _ hxy ↦ dist_le_add_two_mul_norm_mul_rpow hβ0 hβα f hxy

private theorem memVarHolder_bcf_of_le (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) : MemVarHolder β (f.toBoundedContinuousFunction : X → Y) := by
  rw [coe_toBoundedContinuousFunction]; exact f.memVarHolder_of_le hβ0 hβα

private theorem norm_ofExponentLe_le (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) :
    ‖ofBoundedContinuousFunction f.toBoundedContinuousFunction
        (memVarHolder_bcf_of_le hβ0 hβα f)‖ ≤ 3 * ‖f‖ := by
  have hsem := f.varHolderSeminorm_le_add_two_mul_norm hβ0 hβα
  have hcoe : ((ofBoundedContinuousFunction f.toBoundedContinuousFunction
      (memVarHolder_bcf_of_le hβ0 hβα f) : VariableHolderSpace β Y) : X → Y) = f := rfl
  rw [norm_def, norm_def f, toBoundedContinuousFunction_ofBoundedContinuousFunction, hcoe]
  linarith [norm_nonneg f.toBoundedContinuousFunction, varHolderSeminorm_nonneg α (f : X → Y)]

/-- Continuous `ℝ`-linear exponent-lowering inclusion
`VariableHolderSpace α Y →L[ℝ] VariableHolderSpace β Y` of norm at most `3` when `0 ≤ β ≤ α`. -/
def ofExponentLeCLM (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x) :
    VariableHolderSpace α Y →L[ℝ] VariableHolderSpace β Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofBoundedContinuousFunction f.toBoundedContinuousFunction
        (memVarHolder_bcf_of_le hβ0 hβα f)
      map_add' := fun _ _ ↦ ext fun _ ↦ rfl, map_smul' := fun _ _ ↦ ext fun _ ↦ rfl }
    3 (norm_ofExponentLe_le hβ0 hβα)

@[simp, grind =] theorem ofExponentLeCLM_apply (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) (x : X) : ofExponentLeCLM hβ0 hβα f x = f x := by rfl

@[simp, grind =] theorem toBoundedContinuousFunction_ofExponentLeCLM (hβ0 : ∀ x, 0 ≤ β x)
    (hβα : ∀ x, β x ≤ α x) (f : VariableHolderSpace α Y) :
    (ofExponentLeCLM hβ0 hβα f).toBoundedContinuousFunction = f.toBoundedContinuousFunction := by
  rfl

/-- Coercion to `X → Y` commutes with `ofExponentLeCLM`. -/
theorem coe_ofExponentLeCLM (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) : (ofExponentLeCLM hβ0 hβα f : X → Y) = f := by rfl

/-- `ofExponentLeCLM` is injective. -/
theorem ofExponentLeCLM_injective (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x) :
    Function.Injective (ofExponentLeCLM (Y := Y) hβ0 hβα) :=
  fun _ _ h ↦ ext fun x ↦ by simpa using congrArg (fun k : VariableHolderSpace β Y ↦ k x) h

/-- `ofExponentLeCLM` has operator norm at most `3`. -/
theorem norm_ofExponentLeCLM_le (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x) :
    ‖ofExponentLeCLM (Y := Y) hβ0 hβα‖ ≤ 3 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- Every `f : VariableHolderSpace α Y` satisfies `‖ofExponentLeCLM hβ0 hβα f‖ ≤ 3 * ‖f‖`. -/
theorem norm_ofExponentLeCLM_apply_le (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (f : VariableHolderSpace α Y) : ‖ofExponentLeCLM hβ0 hβα f‖ ≤ 3 * ‖f‖ :=
  ((ofExponentLeCLM hβ0 hβα).le_opNorm f).trans
    (mul_le_mul_of_nonneg_right (norm_ofExponentLeCLM_le hβ0 hβα) (norm_nonneg f))

@[simp] theorem ofExponentLeCLM_rfl (hα0 : ∀ x, 0 ≤ α x) :
    ofExponentLeCLM (Y := Y) hα0 (fun _ ↦ le_rfl) =
      ContinuousLinearMap.id ℝ (VariableHolderSpace α Y) := by ext; simp

@[simp] theorem ofExponentLeCLM_comp (hγ0 : ∀ x, 0 ≤ γ x) (hγβ : ∀ x, γ x ≤ β x)
    (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x) :
    (ofExponentLeCLM (Y := Y) hγ0 hγβ).comp (ofExponentLeCLM hβ0 hβα) =
      ofExponentLeCLM hγ0 (fun x ↦ (hγβ x).trans (hβα x)) := by ext; simp

/-- **Multiplicative variable-exponent seminorm interpolation.** When `0 < α x`, `0 ≤ β x`, and
`β x / α x ≤ θ` (`θ ∈ [0, 1]`), any `g` with `varHolderSeminorm α g ≤ M` (`1 ≤ M`) and
`2 * ‖g.toBoundedContinuousFunction‖ ≤ 1` satisfies
`varHolderSeminorm β g ≤ M ^ θ * (2 * ‖g.toBoundedContinuousFunction‖) ^ (1 - θ)`. -/
theorem varHolderSeminorm_le_interpolate (hα : ∀ x, 0 < α x) (hβ : ∀ x, 0 ≤ β x) {θ : ℝ}
    (hθ_mem : θ ∈ Icc (0 : ℝ) 1) (hθ : ∀ x, β x / α x ≤ θ) {g : VariableHolderSpace α Y} {M : ℝ}
    (hM1 : 1 ≤ M) (hM : varHolderSeminorm α (g : X → Y) ≤ M)
    (hsup : 2 * ‖g.toBoundedContinuousFunction‖ ≤ 1) :
    varHolderSeminorm β (g : X → Y) ≤ M ^ θ * (2 * ‖g.toBoundedContinuousFunction‖) ^ (1 - θ) := by
  set S : ℝ := 2 * ‖g.toBoundedContinuousFunction‖ with hS_def
  have hS0 : 0 ≤ S := mul_nonneg zero_le_two (norm_nonneg _)
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  have hRHS0 : 0 ≤ M ^ θ * S ^ (1 - θ) :=
    mul_nonneg (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hS0 _)
  rcases hS0.eq_or_lt with hS_zero | hS_pos
  · have hg0 : (g : X → Y) = 0 := funext fun x ↦ norm_le_zero_iff.1 <|
      (norm_apply_le_bcf g x).trans_eq (by linarith [norm_nonneg g.toBoundedContinuousFunction])
    rw [hg0, varHolderSeminorm_zero]; exact hRHS0
  · refine varHolderSeminorm_le_of_forall hRHS0 fun x y hxy ↦ ?_
    have hd : 0 < dist x y := dist_pos.2 hxy
    rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ dist (g x) (g y)) with hδ0 | hδ_pos
    · rw [← hδ0]; exact mul_nonneg hRHS0 (Real.rpow_nonneg hd.le _)
    · set δ : ℝ := dist (g x) (g y); set t : ℝ := β x / α x
      have ht0 : 0 ≤ t := div_nonneg (hβ x) (hα x).le; have htθ : t ≤ θ := hθ x
      have hδ_α : δ ≤ M * dist x y ^ α x := (g.dist_apply_le_varHolderSeminorm_mul_rpow hxy).trans
        (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hd.le _))
      have hδ_S : δ ≤ S := (dist_le_norm_add_norm (g x) (g y)).trans
        (by rw [hS_def]; linarith [norm_apply_le_bcf g x, norm_apply_le_bcf g y])
      have hpow1 : δ ^ t ≤ M ^ t * dist x y ^ β x :=
        (Real.rpow_le_rpow hδ_pos.le hδ_α ht0).trans_eq <|
          (Real.mul_rpow hM0 (Real.rpow_nonneg hd.le _)).trans <| by
            rw [← Real.rpow_mul hd.le, mul_div_cancel₀ _ (hα x).ne']
      have hpow2 : δ ^ (1 - t) ≤ S ^ (1 - t) :=
        Real.rpow_le_rpow hδ_pos.le hδ_S (sub_nonneg.2 (htθ.trans hθ_mem.2))
      calc δ = δ ^ t * δ ^ (1 - t) := by rw [← Real.rpow_add hδ_pos, add_sub_cancel, Real.rpow_one]
        _ ≤ (M ^ t * dist x y ^ β x) * S ^ (1 - t) :=
            mul_le_mul hpow1 hpow2 (Real.rpow_nonneg hδ_pos.le _)
              (mul_nonneg (Real.rpow_nonneg hM0 _) (Real.rpow_nonneg hd.le _))
        _ = (M ^ t * S ^ (1 - t)) * dist x y ^ β x := by ring
        _ ≤ (M ^ θ * S ^ (1 - θ)) * dist x y ^ β x :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (Real.rpow_le_rpow_of_exponent_le hM1 htθ)
                (Real.rpow_le_rpow_of_exponent_ge hS_pos hsup (sub_le_sub_left htθ 1))
                (Real.rpow_nonneg hS0 _) (Real.rpow_nonneg hM0 _)) (Real.rpow_nonneg hd.le _)

/-- **Uniform-gap sequential convergence in `VariableHolderSpace`.** Norm-bounded sequences in
`VariableHolderSpace α Y` converging in `X →ᵇ Y` converge in `VariableHolderSpace β Y` whenever
`(⨆ x : X, ENNReal.ofReal (β x / α x)) < 1` with `0 < α x` and `0 ≤ β x`. -/
theorem tendsto_ofExponentLeCLM (hα : ∀ x, 0 < α x) (hβ0 : ∀ x, 0 ≤ β x) (hβα : ∀ x, β x ≤ α x)
    (hsup : (⨆ x : X, ENNReal.ofReal (β x / α x)) < 1)
    {u : ℕ → VariableHolderSpace α Y} {g : VariableHolderSpace α Y} (hbdd : ∃ B : ℝ, ∀ n, ‖u n‖ ≤ B)
    (hconv : Tendsto (fun n ↦ (u n).toBoundedContinuousFunction) atTop
      (𝓝 g.toBoundedContinuousFunction)) :
    Tendsto (fun n ↦ ofExponentLeCLM hβ0 hβα (u n)) atTop (𝓝 (ofExponentLeCLM hβ0 hβα g)) := by
  obtain ⟨θ, ⟨hθ0, hθ1⟩, hθ⟩ := exists_mem_Ico_le_of_iSup_ofReal_div_lt_one hα hβ0 hsup
  obtain ⟨B, hB⟩ := hbdd; have h1θ : 0 < 1 - θ := sub_pos.2 hθ1
  set M : ℝ := max 1 (max B 0 + ‖g‖)
  have hsem_le : ∀ n, varHolderSeminorm α ((u n - g : VariableHolderSpace α Y) : X → Y) ≤ M :=
    fun n ↦ ((u n - g).varHolderSeminorm_le_norm).trans <| (norm_sub_le (u n) g).trans <|
      (add_le_add ((hB n).trans (le_max_left B 0)) le_rfl).trans (le_max_right _ _)
  have hs : Tendsto (fun n ↦ ‖(u n - g).toBoundedContinuousFunction‖) atTop (𝓝 0) := by
    simpa only [toBoundedContinuousFunction_sub, ← dist_eq_norm] using
      tendsto_iff_dist_tendsto_zero.1 hconv
  set Φ : ℝ → ℝ := fun s ↦ s + M ^ θ * (2 * s) ^ (1 - θ)
  have hΦ_cont : ContinuousAt Φ 0 := continuousAt_id.add <| continuousAt_const.mul <|
    (Real.continuousAt_rpow_const _ _ (Or.inr h1θ.le)).comp
      (continuousAt_const.mul continuousAt_id)
  have hΦ0 : Φ 0 = 0 := by simp [Φ, Real.zero_rpow h1θ.ne']
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hΦ0 ▸ hΦ_cont.tendsto.comp hs) (Eventually.of_forall fun _ ↦ dist_nonneg) ?_
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn
  rw [dist_eq_norm, ← map_sub, norm_def, toBoundedContinuousFunction_ofExponentLeCLM,
    coe_ofExponentLeCLM]
  exact add_le_add le_rfl (varHolderSeminorm_le_interpolate hα hβ0 ⟨hθ0, hθ1.le⟩ hθ
    (le_max_left _ _) (hsem_le n) (by linarith))
end ScaleAndInterpolation
end VariableHolderSpace

/-! ### Concrete variable-exponent non-vacuity and scale-separation witnesses on `ℝ` -/
section RealWitnesses
/-- Non-vacuity witness on `ℝ`: `α x = 1 / 2 + 1 / (4 * (1 + x ^ 2))` is genuinely non-constant
and `VariableHolderSpace α ℝ` contains a non-constant bounded profile (`f 0 ≠ f (Real.pi / 2)`). -/
theorem VariableHolderSpace.exists_nonconst_variableHolderSpace_real :
    let α : ℝ → ℝ := fun x ↦ 1 / 2 + 1 / (4 * (1 + x ^ 2))
    α 0 ≠ α 1 ∧ ∃ f : VariableHolderSpace α ℝ, f 0 ≠ f (Real.pi / 2) := by
  intro α; refine ⟨by norm_num [α], ?_⟩
  have hα0 : ∀ x, 0 ≤ α x := fun x ↦ by dsimp [α]; positivity
  have hα1 : ∀ x, α x ≤ (fun _ : ℝ ↦ ((1 : ℝ≥0) : ℝ)) x := fun x ↦ by
    have hfrac : 1 / (4 * (1 + x ^ 2)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg x])
    change 1 / 2 + 1 / (4 * (1 + x ^ 2)) ≤ ((1 : ℝ≥0) : ℝ); rw [NNReal.coe_one]; linarith
  let sinBCF : ℝ →ᵇ ℝ := .ofNormedAddCommGroup Real.sin Real.continuous_sin 1
    fun x ↦ (Real.norm_eq_abs _).trans_le (Real.abs_sin_le_one x)
  have hsin_mem : MemHolder 1 (sinBCF : ℝ → ℝ) := Real.lipschitzWith_sin.holderWith.memHolder
  let f₁ : HolderSpace 1 ℝ ℝ := HolderSpace.ofBoundedContinuousFunction sinBCF hsin_mem
  refine ⟨ofExponentLeCLM hα0 hα1 ((constLIE 1).symm f₁), ?_⟩; dsimp only [f₁]
  rw [ofExponentLeCLM_apply, ofExponentLeCLM_apply, constLIE_symm_apply, constLIE_symm_apply,
    HolderSpace.ofBoundedContinuousFunction_apply, HolderSpace.ofBoundedContinuousFunction_apply]
  simp [sinBCF]

private theorem not_memVarHolder_of_eq_rpow_near_zero {α : ℝ → ℝ} {f : ℝ → ℝ} {γ r : ℝ}
    (hr : 0 < r) (hγα : γ < α 0) (hf0 : f 0 = 0)
    (hfr : ∀ y, 0 < y → y ≤ r → f y = y ^ γ) : ¬ MemVarHolder α f := by
  rintro ⟨C, hC0, hC⟩
  set δ : ℝ := α 0 - γ with hδ_def; have hδ : 0 < δ := sub_pos.2 hγα
  have hC2 : 0 < C + 2 := by linarith
  set y : ℝ := min r ((C + 2) ^ (-1 / δ))
  have hy_pos : 0 < y := lt_min hr (Real.rpow_pos_of_pos hC2 _)
  have hy_pow : y ^ δ ≤ (C + 2)⁻¹ :=
    (Real.rpow_le_rpow hy_pos.le (min_le_right _ _) hδ.le).trans_eq <|
      (Real.rpow_mul hC2.le _ _).symm.trans <| by rw [div_mul_cancel₀ _ hδ.ne', Real.rpow_neg_one]
  have hy_α : y ^ α 0 ≤ y ^ γ * (C + 2)⁻¹ := by
    rw [show α 0 = γ + δ by rw [hδ_def]; ring, Real.rpow_add hy_pos]
    exact mul_le_mul_of_nonneg_left hy_pow (Real.rpow_pos_of_pos hy_pos γ).le
  have hyγ_pos : 0 < y ^ γ := Real.rpow_pos_of_pos hy_pos γ
  have hbound := hC hy_pos.ne
  rw [hf0, hfr y hy_pos (min_le_left _ _), Real.dist_eq, zero_sub, abs_neg, abs_of_pos hyγ_pos,
    Real.dist_eq, zero_sub, abs_neg, abs_of_pos hy_pos] at hbound
  have hstep : y ^ γ ≤ C / (C + 2) * y ^ γ :=
    hbound.trans ((mul_le_mul_of_nonneg_left hy_α hC0).trans_eq (by ring))
  nlinarith [mul_lt_mul_of_pos_right ((div_lt_one hC2).2 (by linarith) : C / (C + 2) < 1) hyγ_pos]

private theorem exists_truncated_rpow_bcf {α : ℝ → ℝ} {γ r : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hr0 : 0 < r) (hr1 : r ≤ 1) (hγα : γ < α 0) :
    ∃ f : ℝ →ᵇ ℝ, HolderWith 1 ⟨γ, hγ0.le⟩ (f : ℝ → ℝ) ∧ (∀ x, ‖f x‖ ≤ 1) ∧
      (∀ x, r ≤ |x| → f x = r ^ γ) ∧ ¬ MemVarHolder α (f : ℝ → ℝ) := by
  let γnn : ℝ≥0 := ⟨γ, hγ0.le⟩
  have hγnn0 : 0 < γnn := by exact_mod_cast hγ0
  have hγnn1 : γnn ≤ 1 := by exact_mod_cast hγ1
  have hhold : HolderWith 1 γnn (fun x : ℝ ↦ min (‖x‖ ^ (γnn : ℝ)) (r ^ (γnn : ℝ))) := by
    have h := (LipschitzWith.id.min_const (r ^ (γnn : ℝ))).holderWith.comp
      (holderWith_norm_rpow (E := ℝ) hγnn1)
    rwa [NNReal.one_rpow, mul_one, one_mul] at h
  have hbdd : ∀ x : ℝ, ‖min (‖x‖ ^ (γnn : ℝ)) (r ^ (γnn : ℝ))‖ ≤ 1 := fun x ↦ by
    rw [Real.norm_of_nonneg
      (le_min (Real.rpow_nonneg (norm_nonneg x) _) (Real.rpow_nonneg hr0.le _))]
    exact (min_le_right _ _).trans (Real.rpow_le_one hr0.le hr1 hγ0.le)
  let f : ℝ →ᵇ ℝ := .ofNormedAddCommGroup _ (hhold.continuous hγnn0) 1 hbdd
  refine ⟨f, hhold, hbdd, fun x hxr ↦ ?_, ?_⟩
  · change min (‖x‖ ^ γ) (r ^ γ) = r ^ γ; rw [Real.norm_eq_abs]
    exact min_eq_right (Real.rpow_le_rpow hr0.le hxr hγ0.le)
  · refine not_memVarHolder_of_eq_rpow_near_zero hr0 hγα ?_ fun y hy0 hyr ↦ ?_
    · change min (‖(0 : ℝ)‖ ^ γ) (r ^ γ) = 0
      rw [norm_zero, Real.zero_rpow hγ0.ne', min_eq_left (Real.rpow_nonneg hr0.le _)]
    · change min (‖y‖ ^ γ) (r ^ γ) = y ^ γ; rw [Real.norm_of_nonneg hy0.le]
      exact min_eq_left (Real.rpow_le_rpow hy0.le hyr hγ0.le)

/-- **Scale separation via truncated `|x| ^ β 0` when `β` attains an upper bound at `0`.**
Whenever `0 < β 0 < α 0`, `0 ≤ β x ≤ β 0`, and `β 0 ≤ 1`, a truncated cusp of exponent `β 0`
belongs to `MemVarHolder β` on `ℝ` while failing `MemVarHolder α`. -/
theorem exists_memVarHolder_and_not_memVarHolder_of_le_at_zero {α β : ℝ → ℝ}
    (hβ0 : ∀ x, 0 ≤ β x) (hβ_le : ∀ x, β x ≤ β 0) (h0β : 0 < β 0) (hlt : β 0 < α 0)
    (hβ1 : β 0 ≤ 1) :
    ∃ f : ℝ →ᵇ ℝ, MemVarHolder β (f : ℝ → ℝ) ∧ ¬ MemVarHolder α (f : ℝ → ℝ) := by
  obtain ⟨f, hhold, _, _, hnot⟩ := exists_truncated_rpow_bcf h0β hβ1 one_pos le_rfl hlt
  let γnn : ℝ≥0 := ⟨β 0, h0β.le⟩
  let fγ : HolderSpace γnn ℝ ℝ := HolderSpace.ofBoundedContinuousFunction f hhold.memHolder
  have hle' : ∀ x, β x ≤ (fun _ : ℝ ↦ (γnn : ℝ)) x := hβ_le
  let gβ := VariableHolderSpace.ofExponentLeCLM hβ0 hle'
    ((VariableHolderSpace.constLIE γnn).symm fγ)
  have hgβ : (gβ : ℝ → ℝ) = f := funext fun x ↦ by simp [gβ, fγ]
  exact ⟨f, hgβ ▸ gβ.memVarHolder, hnot⟩

/-- **Pointwise strict scale separation for variable exponents on `ℝ`.** If `0 ≤ β x ≤ 1` for all
`x : ℝ`, `β` is continuous at `0`, and `β 0 < α 0`, there exists `f : ℝ →ᵇ ℝ` satisfying
`MemVarHolder β f` and `¬ MemVarHolder α f`. -/
theorem exists_memVarHolder_and_not_memVarHolder {α β : ℝ → ℝ}
    (hβ0 : ∀ x, 0 ≤ β x) (hβ1 : ∀ x, β x ≤ 1) (hβ_cont : ContinuousAt β 0)
    (hlt : β 0 < α 0) :
    ∃ f : ℝ →ᵇ ℝ, MemVarHolder β (f : ℝ → ℝ) ∧ ¬ MemVarHolder α (f : ℝ → ℝ) := by
  rcases eq_or_lt_of_le (hβ1 0) with hβ0_eq1 | hβ0_lt1
  · exact exists_memVarHolder_and_not_memVarHolder_of_le_at_zero hβ0
      (fun x ↦ hβ0_eq1 ▸ hβ1 x) (hβ0_eq1 ▸ one_pos) hlt (hβ0_eq1 ▸ le_rfl)
  · set γ : ℝ := (β 0 + min (α 0) 1) / 2 with hγ_def
    have hγ0 : 0 < γ := by rw [hγ_def]; linarith [hβ0 0, lt_min hlt hβ0_lt1]
    have hγ1 : γ ≤ 1 := by rw [hγ_def]; linarith [min_le_right (α 0) 1]
    have hβγ : β 0 < γ := by rw [hγ_def]; linarith [lt_min hlt hβ0_lt1]
    have hγα : γ < α 0 := by rw [hγ_def]; linarith [min_le_left (α 0) 1, lt_min hlt hβ0_lt1]
    obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.1 hβ_cont (γ - β 0) (sub_pos.2 hβγ)
    have hβ_near : ∀ x, |x| < δ → β x ≤ γ := fun x hx ↦ by
      have hd : dist (β x) (β 0) < γ - β 0 := hδ (by simpa [Real.dist_eq] using hx)
      rw [Real.dist_eq] at hd; linarith [(le_abs_self (β x - β 0)).trans hd.le]
    set r : ℝ := min (δ / 2) (1 / 2)
    have hr0 : 0 < r := lt_min (half_pos hδ0) (by norm_num)
    have hr1 : r ≤ 1 := (min_le_right _ _).trans (by norm_num)
    have h2r : 2 * r ≤ δ := by linarith [min_le_left (δ / 2) (1 / 2)]
    have h2div : 0 < 2 / r := by positivity
    obtain ⟨f, hf_hold, hfn, hf_const, hnot⟩ := exists_truncated_rpow_bcf hγ0 hγ1 hr0 hr1 hγα
    have hf_osc : ∀ x y, dist (f x) (f y) ≤ 2 := fun x y ↦
      (dist_le_norm_add_norm (f x) (f y)).trans (by linarith [hfn x, hfn y])
    refine ⟨f, ⟨2 + 2 / r, by positivity, fun x y hxy ↦ ?_⟩, hnot⟩
    have hd_pos : 0 < dist x y := dist_pos.2 hxy
    have hrpow0 : 0 ≤ dist x y ^ β x := Real.rpow_nonneg hd_pos.le _
    by_cases hxδ : |x| < δ
    · rcases le_or_gt (dist x y) 1 with hd1 | hd1
      · have h1 := hf_hold.dist_le x y; rw [NNReal.coe_one, one_mul] at h1
        exact (h1.trans (Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (hβ_near x hxδ))).trans <|
          (one_mul (dist x y ^ β x)).symm.le.trans <|
            mul_le_mul_of_nonneg_right (by linarith) hrpow0
      · exact (hf_osc x y).trans <|
          (le_mul_of_one_le_right zero_le_two (Real.one_le_rpow hd1.le (hβ0 x))).trans <|
            mul_le_mul_of_nonneg_right (by linarith) hrpow0
    · push Not at hxδ; by_cases hyr : r ≤ |y|
      · rw [hf_const x (by linarith), hf_const y hyr, dist_self]; positivity
      · push Not at hyr
        have hdr : r ≤ dist x y := by rw [Real.dist_eq]; linarith [abs_sub_abs_le_abs_sub x y]
        have hr_pow : r ≤ dist x y ^ β x := by
          rcases le_or_gt (dist x y) 1 with hd1 | hd1
          · exact hdr.trans <| (Real.rpow_one (dist x y)).symm.le.trans <|
              Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (hβ1 x)
          · exact hr1.trans (Real.one_le_rpow hd1.le (hβ0 x))
        calc dist (f x) (f y) ≤ 2 := hf_osc x y
          _ = 2 / r * r := by field_simp [hr0.ne']
          _ ≤ 2 / r * dist x y ^ β x := mul_le_mul_of_nonneg_left hr_pow h2div.le
          _ ≤ (2 + 2 / r) * dist x y ^ β x := mul_le_mul_of_nonneg_right (by linarith) hrpow0

/-- **Sharpness of continuity of `β` at `0` in pointwise scale separation.** For the discontinuous
exponents `β x = if x = 0 then 1 / 4 else 3 / 4` and `α x = if x = 0 then 1 / 2 else 3 / 4`, one
has `0 < β 0 < α 0 < 1` and `0 ≤ β x ≤ α x ≤ 1` everywhere, yet
`MemVarHolder β f ↔ MemVarHolder α f` for every bounded continuous function `f : ℝ →ᵇ ℝ`. -/
theorem forall_memVarHolder_iff_of_jump_at_zero :
    let β : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 4 else 3 / 4
    let α : ℝ → ℝ := fun x ↦ if x = 0 then 1 / 2 else 3 / 4
    0 < β 0 ∧ β 0 < α 0 ∧ α 0 < 1 ∧ (∀ x, 0 ≤ β x ∧ β x ≤ α x ∧ α x ≤ 1) ∧
      ∀ f : ℝ →ᵇ ℝ, MemVarHolder β (f : ℝ → ℝ) ↔ MemVarHolder α (f : ℝ → ℝ) := by
  intro β α
  have hβ0 : ∀ x, 0 ≤ β x := fun x ↦ by dsimp [β]; split_ifs <;> norm_num
  have hα0 : ∀ x, 0 ≤ α x := fun x ↦ by dsimp [α]; split_ifs <;> norm_num
  have hβα : ∀ x, β x ≤ α x := fun x ↦ by dsimp [β, α]; split_ifs <;> norm_num
  have hα34 : ∀ x, α x ≤ (fun _ : ℝ ↦ (3 / 4 : ℝ)) x := fun x ↦ by
    dsimp [α]; split_ifs <;> norm_num
  refine ⟨by norm_num [β], by norm_num [β, α], by norm_num [α],
    fun x ↦ ⟨hβ0 x, hβα x, (hα34 x).trans (by norm_num)⟩, fun f ↦ ⟨fun hfβ ↦ ?_, fun hfα ↦ ?_⟩⟩
  · have hf34 : MemVarHolder (fun _ : ℝ ↦ (3 / 4 : ℝ)) (f : ℝ → ℝ) := by
      refine ⟨varHolderSeminorm β (f : ℝ → ℝ), varHolderSeminorm_nonneg β f, fun x y hxy ↦ ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; have hβy : β y = 3 / 4 := by simp [β, hxy.symm]
        exact (dist_le_varHolderSeminorm_mul_min_rpow hfβ hxy).trans
          (mul_le_mul_of_nonneg_left (hβy ▸ min_le_right _ _) (varHolderSeminorm_nonneg β f))
      · have hβx : β x = 3 / 4 := by simp [β, hx0]
        exact hβx ▸ dist_le_varHolderSeminorm_mul_rpow hfβ hxy
    exact (VariableHolderSpace.ofBoundedContinuousFunction f hf34).memVarHolder_of_le hα0 hα34
  · exact (VariableHolderSpace.ofBoundedContinuousFunction f hfα).memVarHolder_of_le hβ0 hβα
end RealWitnesses
end TauCeti
