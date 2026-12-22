module

public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Two-Parameter Hölder Spaces

This module constructs the Banach space of two-parameter $\gamma$-Hölder maps
$A: T \times T \to E$ over a pseudometric space $T$ with values in a real normed space $E$,
equipped with the optimal $\gamma$-Hölder norm $\|A\|_\gamma$. Unlike single-parameter Hölder
spaces—which require quotienting by constants or pinning at a basepoint—two-parameter
$\gamma$-Hölder maps vanish automatically along the diagonal whenever $\gamma > 0$ (and are
bounded when $\gamma = 0$), so $\|A\|_\gamma$ is directly a norm that is complete whenever $E$
is complete.

## Main declarations

- `RoughPath.TwoParamHolderWith`, `RoughPath.MemTwoParamHolder`,
  `RoughPath.nnTwoParamHolderNorm`, `RoughPath.twoParamHolderSubmodule`: two-parameter
  $\gamma$-Hölder regularity $\|A(s, t)\| \le C \, d(s, t)^\gamma$, optimal constant
  `nnTwoParamHolderNorm`, sharp attainment
  (`RoughPath.MemTwoParamHolder.twoParamHolderWith_nnTwoParamHolderNorm`,
  `RoughPath.nnTwoParamHolderNorm_le_iff`), and the $\mathbb{R}$-submodule of two-parameter
  $\gamma$-Hölder maps.
- `RoughPath.TwoParamHolderSpace`: the normed (and Banach when $E$ is complete) space of
  two-parameter $\gamma$-Hölder maps, with `FunLike`, `@[ext]`, `NormedAddCommGroup`,
  `NormedSpace ℝ`, `CompleteSpace`, `RoughPath.TwoParamHolderSpace.norm_apply_le`,
  `RoughPath.TwoParamHolderSpace.diag_eq_zero`, and continuous evaluation
  `RoughPath.TwoParamHolderSpace.evalCLM`.
- `RoughPath.exists_twoParamHolderWith_ne_zero`, `RoughPath.exists_memTwoParamHolder_ne_zero`,
  `RoughPath.exists_twoParamHolderSpace_ne_zero`,
  `RoughPath.not_memTwoParamHolder_const_one_of_pos`, `RoughPath.exists_not_twoParamHolderWith`:
  domain-authentic positive and negative nontriviality witnesses on $\mathbb{R}$.

## Source correspondence

-
  `RoughPath.TwoParamHolderWith`, `RoughPath.MemTwoParamHolder`,
  `RoughPath.nnTwoParamHolderNorm`, `RoughPath.twoParamHolderSubmodule`,
  `RoughPath.TwoParamHolderSpace`, `RoughPath.TwoParamHolderSpace.evalCLM`.
-
  `RoughPath.TwoParamHolderWith`, `RoughPath.twoParamHolderWith_def`,
  `RoughPath.twoParamHolderWith_iff`, `RoughPath.MemTwoParamHolder`,
  `RoughPath.memTwoParamHolder_def`, `RoughPath.memTwoParamHolder_iff`,
  `RoughPath.nnTwoParamHolderNorm`, `RoughPath.nnTwoParamHolderNorm_def`,
  `RoughPath.twoParamHolderSubmodule`, `RoughPath.twoParamHolderSubmodule_def`,
  `RoughPath.mem_twoParamHolderSubmodule_iff`, `RoughPath.TwoParamHolderSpace`,
  `RoughPath.TwoParamHolderSpace.ofMem`, `RoughPath.TwoParamHolderSpace.ofMem_def`,
  `RoughPath.TwoParamHolderSpace.ofMem_apply`, `RoughPath.TwoParamHolderSpace.ofHolderWith`,
  `RoughPath.TwoParamHolderSpace.ofHolderWith_def`,
  `RoughPath.TwoParamHolderSpace.ofHolderWith_apply`.
-
  `RoughPath.MemTwoParamHolder.twoParamHolderWith_nnTwoParamHolderNorm`,
  `RoughPath.TwoParamHolderWith.nnTwoParamHolderNorm_le`, `RoughPath.nnTwoParamHolderNorm_le_iff`,
  `RoughPath.TwoParamHolderSpace.instNormedAddCommGroup`,
  `RoughPath.TwoParamHolderSpace.instNormedSpace`, `RoughPath.TwoParamHolderSpace.norm_apply_le`,
  `RoughPath.TwoParamHolderSpace.diag_eq_zero`, `RoughPath.TwoParamHolderSpace.evalCLM`,
  `RoughPath.TwoParamHolderSpace.evalCLM_def`, `RoughPath.TwoParamHolderSpace.evalCLM_apply`,
  `RoughPath.TwoParamHolderSpace.norm_evalCLM_le`,
  `RoughPath.TwoParamHolderSpace.instCompleteSpace`.
-/

@[expose] public section

open scoped NNReal

namespace RoughPath

universe u v

/-! ### Two-parameter $\gamma$-Hölder predicates, optimal seminorm, and submodule -/

section TwoParamHolderPredicates

variable {T : Type u} {E : Type v} [PseudoMetricSpace T] [SeminormedAddCommGroup E]

/-- A two-parameter map $A : T \times T \to E$ is two-parameter $\gamma$-Hölder with constant
$C \ge 0$ if $\|A(s, t)\| \le C \, d(s, t)^\gamma$ for all $s, t \in T$. -/
def TwoParamHolderWith (C γ : ℝ≥0) (A : T × T → E) : Prop :=
  ∀ s t : T, ‖A (s, t)‖ ≤ (C : ℝ) * dist s t ^ (γ : ℝ)

/-- Definitional expansion of `RoughPath.TwoParamHolderWith`. -/
theorem twoParamHolderWith_def (C γ : ℝ≥0) (A : T × T → E) :
    TwoParamHolderWith C γ A = (∀ s t : T, ‖A (s, t)‖ ≤ (C : ℝ) * dist s t ^ (γ : ℝ)) :=
  rfl

@[simp, grind =]
theorem twoParamHolderWith_iff {C γ : ℝ≥0} {A : T × T → E} :
    TwoParamHolderWith C γ A ↔ ∀ s t : T, ‖A (s, t)‖ ≤ (C : ℝ) * dist s t ^ (γ : ℝ) :=
  Iff.rfl

/-- A two-parameter map $A : T \times T \to E$ belongs to the two-parameter $\gamma$-Hölder class
if it admits some finite constant $C \ge 0$ satisfying `RoughPath.TwoParamHolderWith`. -/
def MemTwoParamHolder (γ : ℝ≥0) (A : T × T → E) : Prop :=
  ∃ C : ℝ≥0, TwoParamHolderWith C γ A

/-- Definitional expansion of `RoughPath.MemTwoParamHolder`. -/
theorem memTwoParamHolder_def (γ : ℝ≥0) (A : T × T → E) :
    MemTwoParamHolder γ A = (∃ C : ℝ≥0, TwoParamHolderWith C γ A) :=
  rfl

@[simp, grind =]
theorem memTwoParamHolder_iff {γ : ℝ≥0} {A : T × T → E} :
    MemTwoParamHolder γ A ↔ ∃ C : ℝ≥0, TwoParamHolderWith C γ A :=
  Iff.rfl

/-- Any map satisfying `RoughPath.TwoParamHolderWith` belongs to `RoughPath.MemTwoParamHolder`. -/
theorem TwoParamHolderWith.memTwoParamHolder {C γ : ℝ≥0} {A : T × T → E}
    (hA : TwoParamHolderWith C γ A) : MemTwoParamHolder γ A :=
  ⟨C, hA⟩

/-- Monotonicity of `RoughPath.TwoParamHolderWith` in the constant $C$. -/
theorem TwoParamHolderWith.mono {C₁ C₂ γ : ℝ≥0} {A : T × T → E}
    (hA : TwoParamHolderWith C₁ γ A) (hC : C₁ ≤ C₂) : TwoParamHolderWith C₂ γ A := fun s t ↦
  (hA s t).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hC)
    (Real.rpow_nonneg dist_nonneg _))

/-- The optimal $\gamma$-Hölder constant
$\inf \{C \ge 0 \mid \forall s, t \in T,\, \|A(s, t)\| \le C \, d(s, t)^\gamma\}$ in
$\mathbb{R}_{\ge 0}$. -/
noncomputable def nnTwoParamHolderNorm (γ : ℝ≥0) (A : T × T → E) : ℝ≥0 :=
  sInf {C : ℝ≥0 | TwoParamHolderWith C γ A}

/-- Definitional expansion of `RoughPath.nnTwoParamHolderNorm`. -/
theorem nnTwoParamHolderNorm_def (γ : ℝ≥0) (A : T × T → E) :
    nnTwoParamHolderNorm γ A = sInf {C : ℝ≥0 | TwoParamHolderWith C γ A} :=
  rfl

/-- Every admissible constant $C$ bounds `RoughPath.nnTwoParamHolderNorm` from above. -/
theorem TwoParamHolderWith.nnTwoParamHolderNorm_le {C γ : ℝ≥0} {A : T × T → E}
    (hC : TwoParamHolderWith C γ A) : nnTwoParamHolderNorm γ A ≤ C :=
  csInf_le (OrderBot.bddBelow _) hC

/-- Every map $A$ satisfying `RoughPath.MemTwoParamHolder` attains its optimal two-parameter
$\gamma$-Hölder constant `RoughPath.nnTwoParamHolderNorm`. -/
theorem MemTwoParamHolder.twoParamHolderWith_nnTwoParamHolderNorm {γ : ℝ≥0} {A : T × T → E}
    (hA : MemTwoParamHolder γ A) :
    TwoParamHolderWith (nnTwoParamHolderNorm γ A) γ A := by
  intro s t
  set d : ℝ := dist s t ^ (γ : ℝ)
  by_cases hd : d = 0
  · obtain ⟨C, hC⟩ := hA
    have h0 : ‖A (s, t)‖ ≤ 0 := by simpa [d, hd] using hC s t
    simpa [d, hd] using h0
  · have hd_pos : 0 < d := lt_of_le_of_ne (Real.rpow_nonneg dist_nonneg _) (Ne.symm hd)
    rw [← div_le_iff₀ hd_pos]
    let q : ℝ≥0 := ⟨‖A (s, t)‖ / d, div_nonneg (norm_nonneg _) hd_pos.le⟩
    have hne : {C : ℝ≥0 | TwoParamHolderWith C γ A}.Nonempty := hA
    change (q : ℝ) ≤ (nnTwoParamHolderNorm γ A : ℝ)
    exact_mod_cast le_csInf hne fun C hC ↦ by
      change (q : ℝ) ≤ (C : ℝ)
      exact (div_le_iff₀ hd_pos).mpr (hC s t)

/-- For a two-parameter $\gamma$-Hölder map $A$, `nnTwoParamHolderNorm γ A ≤ C` holds if and only
if $C$ is an admissible $\gamma$-Hölder constant for $A$. -/
theorem nnTwoParamHolderNorm_le_iff {γ C : ℝ≥0} {A : T × T → E} (hA : MemTwoParamHolder γ A) :
    nnTwoParamHolderNorm γ A ≤ C ↔ TwoParamHolderWith C γ A :=
  ⟨fun hle ↦ hA.twoParamHolderWith_nnTwoParamHolderNorm.mono hle,
    fun hC ↦ hC.nnTwoParamHolderNorm_le⟩

@[simp high]
theorem twoParamHolderWith_zero (C γ : ℝ≥0) : TwoParamHolderWith C γ (0 : T × T → E) := fun s t ↦ by
  simp only [Pi.zero_apply, norm_zero]
  exact mul_nonneg C.coe_nonneg (Real.rpow_nonneg dist_nonneg _)

@[simp high]
theorem memTwoParamHolder_zero (γ : ℝ≥0) : MemTwoParamHolder γ (0 : T × T → E) :=
  ⟨0, twoParamHolderWith_zero 0 γ⟩

@[simp, grind =]
theorem nnTwoParamHolderNorm_zero (γ : ℝ≥0) : nnTwoParamHolderNorm γ (0 : T × T → E) = 0 :=
  nonpos_iff_eq_zero.mp (twoParamHolderWith_zero 0 γ).nnTwoParamHolderNorm_le

/-- Pointwise addition of two-parameter $\gamma$-Hölder maps adds their constants. -/
theorem TwoParamHolderWith.add {C₁ C₂ γ : ℝ≥0} {A B : T × T → E}
    (hA : TwoParamHolderWith C₁ γ A) (hB : TwoParamHolderWith C₂ γ B) :
    TwoParamHolderWith (C₁ + C₂) γ (A + B) := fun s t ↦ by
  calc
    ‖(A + B) (s, t)‖ ≤ ‖A (s, t)‖ + ‖B (s, t)‖ := norm_add_le _ _
    _ ≤ (C₁ : ℝ) * dist s t ^ (γ : ℝ) + (C₂ : ℝ) * dist s t ^ (γ : ℝ) :=
      add_le_add (hA s t) (hB s t)
    _ = ((C₁ + C₂ : ℝ≥0) : ℝ) * dist s t ^ (γ : ℝ) := by rw [NNReal.coe_add, add_mul]

/-- Closure of `RoughPath.MemTwoParamHolder` under pointwise addition. -/
theorem MemTwoParamHolder.add {γ : ℝ≥0} {A B : T × T → E}
    (hA : MemTwoParamHolder γ A) (hB : MemTwoParamHolder γ B) :
    MemTwoParamHolder γ (A + B) := by
  obtain ⟨C₁, hC₁⟩ := hA
  obtain ⟨C₂, hC₂⟩ := hB
  exact (hC₁.add hC₂).memTwoParamHolder

/-- Subadditivity of `RoughPath.nnTwoParamHolderNorm` for two-parameter $\gamma$-Hölder maps. -/
theorem MemTwoParamHolder.nnTwoParamHolderNorm_add_le {γ : ℝ≥0} {A B : T × T → E}
    (hA : MemTwoParamHolder γ A) (hB : MemTwoParamHolder γ B) :
    nnTwoParamHolderNorm γ (A + B) ≤ nnTwoParamHolderNorm γ A + nnTwoParamHolderNorm γ B :=
  (hA.twoParamHolderWith_nnTwoParamHolderNorm.add
    hB.twoParamHolderWith_nnTwoParamHolderNorm).nnTwoParamHolderNorm_le

/-- Pointwise negation preserves `RoughPath.TwoParamHolderWith` with the same constant. -/
theorem TwoParamHolderWith.neg {C γ : ℝ≥0} {A : T × T → E} (hA : TwoParamHolderWith C γ A) :
    TwoParamHolderWith C γ (-A) := fun s t ↦ by
  simpa only [Pi.neg_apply, norm_neg] using hA s t

/-- Pointwise negation preserves and reflects `RoughPath.TwoParamHolderWith`. -/
theorem twoParamHolderWith_neg_iff {C γ : ℝ≥0} {A : T × T → E} :
    TwoParamHolderWith C γ (-A) ↔ TwoParamHolderWith C γ A :=
  ⟨fun h ↦ neg_neg A ▸ h.neg, TwoParamHolderWith.neg⟩

/-- Closure of `RoughPath.MemTwoParamHolder` under pointwise negation. -/
theorem MemTwoParamHolder.neg {γ : ℝ≥0} {A : T × T → E} (hA : MemTwoParamHolder γ A) :
    MemTwoParamHolder γ (-A) := by
  obtain ⟨C, hC⟩ := hA
  exact hC.neg.memTwoParamHolder

@[simp, grind =]
theorem nnTwoParamHolderNorm_neg (γ : ℝ≥0) (A : T × T → E) :
    nnTwoParamHolderNorm γ (-A) = nnTwoParamHolderNorm γ A := by
  simp only [nnTwoParamHolderNorm_def, twoParamHolderWith_neg_iff]

/-- Pointwise subtraction of two-parameter $\gamma$-Hölder maps adds their constants. -/
theorem TwoParamHolderWith.sub {C₁ C₂ γ : ℝ≥0} {A B : T × T → E}
    (hA : TwoParamHolderWith C₁ γ A) (hB : TwoParamHolderWith C₂ γ B) :
    TwoParamHolderWith (C₁ + C₂) γ (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Closure of `RoughPath.MemTwoParamHolder` under pointwise subtraction. -/
theorem MemTwoParamHolder.sub {γ : ℝ≥0} {A B : T × T → E}
    (hA : MemTwoParamHolder γ A) (hB : MemTwoParamHolder γ B) :
    MemTwoParamHolder γ (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

end TwoParamHolderPredicates

section TwoParamHolderSMul

variable {T : Type u} {E : Type v} [PseudoMetricSpace T] [SeminormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- Scalar multiplication scales the two-parameter $\gamma$-Hölder constant by $\|c\|_+$. -/
theorem TwoParamHolderWith.smul {C γ : ℝ≥0} {A : T × T → E}
    (c : ℝ) (hA : TwoParamHolderWith C γ A) :
    TwoParamHolderWith (‖c‖₊ * C) γ (c • A) := fun s t ↦ by
  calc
    ‖(c • A) (s, t)‖ = ‖c‖ * ‖A (s, t)‖ := norm_smul c (A (s, t))
    _ ≤ ‖c‖ * ((C : ℝ) * dist s t ^ (γ : ℝ)) :=
      mul_le_mul_of_nonneg_left (hA s t) (norm_nonneg c)
    _ = ((‖c‖₊ * C : ℝ≥0) : ℝ) * dist s t ^ (γ : ℝ) := by
      rw [NNReal.coe_mul, coe_nnNorm, mul_assoc]

/-- Closure of `RoughPath.MemTwoParamHolder` under real scalar multiplication. -/
theorem MemTwoParamHolder.smul {γ : ℝ≥0} {A : T × T → E} (c : ℝ) (hA : MemTwoParamHolder γ A) :
    MemTwoParamHolder γ (c • A) := by
  obtain ⟨C, hC⟩ := hA
  exact (hC.smul c).memTwoParamHolder

/-- Absolute homogeneity of `RoughPath.nnTwoParamHolderNorm` for two-parameter $\gamma$-Hölder
maps. -/
theorem MemTwoParamHolder.nnTwoParamHolderNorm_smul {γ : ℝ≥0} {A : T × T → E}
    (c : ℝ) (hA : MemTwoParamHolder γ A) :
    nnTwoParamHolderNorm γ (c • A) = ‖c‖₊ * nnTwoParamHolderNorm γ A := by
  by_cases hc : c = 0
  · subst hc
    simp
  · refine le_antisymm
      (hA.twoParamHolderWith_nnTwoParamHolderNorm.smul c).nnTwoParamHolderNorm_le ?_
    have hinv : nnTwoParamHolderNorm γ (c⁻¹ • (c • A)) ≤
        ‖c⁻¹‖₊ * nnTwoParamHolderNorm γ (c • A) :=
      ((hA.smul c).twoParamHolderWith_nnTwoParamHolderNorm.smul c⁻¹).nnTwoParamHolderNorm_le
    rw [inv_smul_smul₀ hc, nnNorm_inv] at hinv
    have hpos : 0 < ‖c‖₊ := nnNorm_pos.mpr hc
    calc
      ‖c‖₊ * nnTwoParamHolderNorm γ A
          ≤ ‖c‖₊ * (‖c‖₊⁻¹ * nnTwoParamHolderNorm γ (c • A)) :=
        mul_le_mul_of_nonneg_left hinv bot_le
      _ = nnTwoParamHolderNorm γ (c • A) := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end TwoParamHolderSMul

/-- The $\mathbb{R}$-submodule of two-parameter $\gamma$-Hölder maps inside $T \times T \to E$. -/
def twoParamHolderSubmodule (γ : ℝ≥0) (T : Type u) (E : Type v) [PseudoMetricSpace T]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] : Submodule ℝ (T × T → E) where
  carrier := {A | MemTwoParamHolder γ A}
  zero_mem' := memTwoParamHolder_zero γ
  add_mem' := fun hA hB ↦ hA.add hB
  smul_mem' := fun c _ hA ↦ hA.smul c

/-- Definitional expansion of the carrier of `RoughPath.twoParamHolderSubmodule`. -/
theorem twoParamHolderSubmodule_def (γ : ℝ≥0) (T : Type u) (E : Type v) [PseudoMetricSpace T]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    (twoParamHolderSubmodule γ T E : Set (T × T → E)) = {A | MemTwoParamHolder γ A} :=
  rfl

@[simp, grind =]
theorem mem_twoParamHolderSubmodule_iff {T : Type u} {E : Type v} [PseudoMetricSpace T]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {γ : ℝ≥0} {A : T × T → E} :
    A ∈ twoParamHolderSubmodule γ T E ↔ MemTwoParamHolder γ A :=
  Iff.rfl

/-! ### The two-parameter $\gamma$-Hölder Banach space -/

/-- The space $\mathcal{C}_2^\gamma(T, E)$ of two-parameter $\gamma$-Hölder maps
$A : T \times T \to E$, equipped with the optimal $\gamma$-Hölder norm $\|A\|_\gamma$. -/
structure TwoParamHolderSpace (γ : ℝ≥0) (T : Type u) (E : Type v) [PseudoMetricSpace T]
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying element of `RoughPath.twoParamHolderSubmodule`. -/
  toSubmodule : twoParamHolderSubmodule γ T E

namespace TwoParamHolderSpace

section Algebraic

variable {γ : ℝ≥0} {T : Type u} {E : Type v} [PseudoMetricSpace T]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Coercion of `TwoParamHolderSpace γ T E` to functions $T \times T \to E$. -/
instance instFunLike : FunLike (TwoParamHolderSpace γ T E) (T × T) E where
  coe A := A.toSubmodule.val
  coe_injective A B h := by
    cases A
    cases B
    congr 1
    exact Subtype.ext h

@[simp]
theorem coe_toSubmodule (A : TwoParamHolderSpace γ T E) :
    (A.toSubmodule : T × T → E) = (A : T × T → E) := rfl

/-- Construct an element of `TwoParamHolderSpace` from `MemTwoParamHolder`. -/
def ofMem (A : T × T → E) (hA : MemTwoParamHolder γ A) : TwoParamHolderSpace γ T E := ⟨⟨A, hA⟩⟩

/-- Definitional expansion of `TwoParamHolderSpace.ofMem`. -/
theorem ofMem_def (A : T × T → E) (hA : MemTwoParamHolder γ A) : ofMem A hA = ⟨⟨A, hA⟩⟩ := rfl

@[simp, grind =]
theorem ofMem_apply (A : T × T → E) (hA : MemTwoParamHolder γ A) (st : T × T) :
    ofMem A hA st = A st := rfl

/-- Construct an element of `TwoParamHolderSpace` from a concrete `TwoParamHolderWith` bound. -/
def ofHolderWith (C : ℝ≥0) (A : T × T → E) (hA : TwoParamHolderWith C γ A) :
    TwoParamHolderSpace γ T E :=
  ofMem A hA.memTwoParamHolder

/-- Definitional expansion of `TwoParamHolderSpace.ofHolderWith`. -/
theorem ofHolderWith_def (C : ℝ≥0) (A : T × T → E) (hA : TwoParamHolderWith C γ A) :
    ofHolderWith C A hA = ofMem A hA.memTwoParamHolder := rfl

@[simp, grind =]
theorem ofHolderWith_apply (C : ℝ≥0) (A : T × T → E) (hA : TwoParamHolderWith C γ A)
    (st : T × T) : ofHolderWith C A hA st = A st := rfl

/-- Every element of `TwoParamHolderSpace` satisfies `MemTwoParamHolder`. -/
theorem memTwoParamHolder (A : TwoParamHolderSpace γ T E) :
    MemTwoParamHolder γ (A : T × T → E) := A.toSubmodule.property

/-- Every element of `TwoParamHolderSpace` satisfies `TwoParamHolderWith` with its optimal
seminorm. -/
theorem twoParamHolderWith (A : TwoParamHolderSpace γ T E) :
    TwoParamHolderWith (nnTwoParamHolderNorm γ (A : T × T → E)) γ (A : T × T → E) :=
  A.memTwoParamHolder.twoParamHolderWith_nnTwoParamHolderNorm

/-- Two elements of `TwoParamHolderSpace` are equal when they agree at every pair in
$T \times T$. -/
@[ext]
theorem ext {A B : TwoParamHolderSpace γ T E} (h : ∀ st : T × T, A st = B st) : A = B :=
  DFunLike.ext A B h

/-- Zero element of `TwoParamHolderSpace`. -/
instance instZero : Zero (TwoParamHolderSpace γ T E) := ⟨⟨0⟩⟩

/-- Pointwise addition on `TwoParamHolderSpace`. -/
instance instAdd : Add (TwoParamHolderSpace γ T E) := ⟨fun A B ↦ ⟨A.toSubmodule + B.toSubmodule⟩⟩

/-- Pointwise negation on `TwoParamHolderSpace`. -/
instance instNeg : Neg (TwoParamHolderSpace γ T E) := ⟨fun A ↦ ⟨-A.toSubmodule⟩⟩

/-- Pointwise subtraction on `TwoParamHolderSpace`. -/
instance instSub : Sub (TwoParamHolderSpace γ T E) := ⟨fun A B ↦ ⟨A.toSubmodule - B.toSubmodule⟩⟩

/-- Natural-number scalar multiplication on `TwoParamHolderSpace`. -/
instance instSMulNat : SMul ℕ (TwoParamHolderSpace γ T E) := ⟨fun n A ↦ ⟨n • A.toSubmodule⟩⟩

/-- Integer scalar multiplication on `TwoParamHolderSpace`. -/
instance instSMulInt : SMul ℤ (TwoParamHolderSpace γ T E) := ⟨fun n A ↦ ⟨n • A.toSubmodule⟩⟩

/-- Real scalar multiplication on `TwoParamHolderSpace`. -/
instance instSMulReal : SMul ℝ (TwoParamHolderSpace γ T E) := ⟨fun c A ↦ ⟨c • A.toSubmodule⟩⟩

@[simp, grind =]
theorem coe_zero : ((0 : TwoParamHolderSpace γ T E) : T × T → E) = 0 := rfl

@[simp, grind =]
theorem coe_add (A B : TwoParamHolderSpace γ T E) :
    ((A + B : TwoParamHolderSpace γ T E) : T × T → E) = (A : T × T → E) + (B : T × T → E) := rfl

@[simp, grind =]
theorem coe_neg (A : TwoParamHolderSpace γ T E) :
    ((-A : TwoParamHolderSpace γ T E) : T × T → E) = -(A : T × T → E) := rfl

@[simp, grind =]
theorem coe_sub (A B : TwoParamHolderSpace γ T E) :
    ((A - B : TwoParamHolderSpace γ T E) : T × T → E) = (A : T × T → E) - (B : T × T → E) := rfl

@[simp, grind =]
theorem coe_nsmul (n : ℕ) (A : TwoParamHolderSpace γ T E) :
    ((n • A : TwoParamHolderSpace γ T E) : T × T → E) = n • (A : T × T → E) := rfl

@[simp, grind =]
theorem coe_zsmul (n : ℤ) (A : TwoParamHolderSpace γ T E) :
    ((n • A : TwoParamHolderSpace γ T E) : T × T → E) = n • (A : T × T → E) := rfl

@[simp, grind =]
theorem coe_smul (c : ℝ) (A : TwoParamHolderSpace γ T E) :
    ((c • A : TwoParamHolderSpace γ T E) : T × T → E) = c • (A : T × T → E) := rfl

@[simp, grind =]
theorem zero_apply (st : T × T) : (0 : TwoParamHolderSpace γ T E) st = 0 := rfl

@[simp, grind =]
theorem add_apply (A B : TwoParamHolderSpace γ T E) (st : T × T) : (A + B) st = A st + B st := rfl

@[simp, grind =]
theorem neg_apply (A : TwoParamHolderSpace γ T E) (st : T × T) : (-A) st = -A st := rfl

@[simp, grind =]
theorem sub_apply (A B : TwoParamHolderSpace γ T E) (st : T × T) : (A - B) st = A st - B st := rfl

@[simp, grind =]
theorem nsmul_apply (n : ℕ) (A : TwoParamHolderSpace γ T E) (st : T × T) :
    (n • A) st = n • A st := rfl

@[simp, grind =]
theorem zsmul_apply (n : ℤ) (A : TwoParamHolderSpace γ T E) (st : T × T) :
    (n • A) st = n • A st := rfl

@[simp, grind =]
theorem smul_apply (c : ℝ) (A : TwoParamHolderSpace γ T E) (st : T × T) :
    (c • A) st = c • A st := rfl

/-- Additive commutative group structure on `TwoParamHolderSpace`. -/
instance instAddCommGroup : AddCommGroup (TwoParamHolderSpace γ T E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun A n ↦ coe_nsmul n A) (fun A n ↦ coe_zsmul n A)

/-- Real vector space structure on `TwoParamHolderSpace`. -/
instance instModule : Module ℝ (TwoParamHolderSpace γ T E) :=
  DFunLike.coe_injective.module ℝ
    ({ toFun := fun A : TwoParamHolderSpace γ T E ↦ (A : T × T → E)
       map_zero' := coe_zero
       map_add' := coe_add } : TwoParamHolderSpace γ T E →+ (T × T → E))
    coe_smul

end Algebraic

section Normed

variable {γ : ℝ≥0} {T : Type u} {E : Type v} [PseudoMetricSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Optimal $\gamma$-Hölder norm $\|A\|_\gamma$ on `TwoParamHolderSpace`. -/
noncomputable instance instNorm : Norm (TwoParamHolderSpace γ T E) where
  norm A := (nnTwoParamHolderNorm γ (A : T × T → E) : ℝ)

/-- Definitional expansion of the norm on `TwoParamHolderSpace`. -/
theorem norm_def (A : TwoParamHolderSpace γ T E) :
    ‖A‖ = (nnTwoParamHolderNorm γ (A : T × T → E) : ℝ) := rfl

/-- Normed additive commutative group structure on `TwoParamHolderSpace`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (TwoParamHolderSpace γ T E) :=
  let core : NormedSpace.Core ℝ (TwoParamHolderSpace γ T E) :=
    { norm_nonneg := fun A ↦ NNReal.coe_nonneg _
      norm_smul := fun c A ↦ by
        simp only [norm_def, coe_smul, A.memTwoParamHolder.nnTwoParamHolderNorm_smul c,
          NNReal.coe_mul, coe_nnNorm]
      norm_triangle := fun A B ↦ by
        simp only [norm_def, coe_add]
        exact_mod_cast A.memTwoParamHolder.nnTwoParamHolderNorm_add_le B.memTwoParamHolder
      norm_eq_zero_iff := fun A ↦ by
        constructor
        · intro h0
          ext ⟨s, t⟩
          have hbound := A.twoParamHolderWith s t
          rw [← norm_def, h0, zero_mul] at hbound
          exact norm_le_zero_iff.mp hbound
        · rintro rfl
          simp [norm_def] }
  NormedAddCommGroup.ofCore core

/-- Real normed space structure on `TwoParamHolderSpace`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (TwoParamHolderSpace γ T E) where
  toModule := inferInstance
  norm_smul_le c A := by
    simp only [norm_def, coe_smul, A.memTwoParamHolder.nnTwoParamHolderNorm_smul c,
      NNReal.coe_mul, coe_nnNorm, le_rfl]

@[simp]
theorem nnnorm_eq (A : TwoParamHolderSpace γ T E) :
    ‖A‖₊ = nnTwoParamHolderNorm γ (A : T × T → E) := NNReal.eq (norm_def A)

/-- Sharp pointwise Hölder bound $\|A(s, t)\| \le \|A\|_\gamma \, d(s, t)^\gamma$. -/
theorem norm_apply_le (A : TwoParamHolderSpace γ T E) (s t : T) :
    ‖A (s, t)‖ ≤ ‖A‖ * dist s t ^ (γ : ℝ) :=
  A.twoParamHolderWith s t

/-- Upper bound on the two-parameter $\gamma$-Hölder norm from a concrete Hölder constant. -/
theorem norm_le_of_twoParamHolderWith {A : TwoParamHolderSpace γ T E} {C : ℝ≥0}
    (hC : TwoParamHolderWith C γ (A : T × T → E)) : ‖A‖ ≤ (C : ℝ) := by
  rw [norm_def]
  exact_mod_cast hC.nnTwoParamHolderNorm_le

/-- When $\gamma > 0$, every $A \in \mathcal{C}_2^\gamma(T, E)$ vanishes along the diagonal. -/
theorem diag_eq_zero (A : TwoParamHolderSpace γ T E) (hγ : 0 < γ) (t : T) : A (t, t) = 0 := by
  have h := A.norm_apply_le t t
  rw [dist_self, Real.zero_rpow (NNReal.coe_ne_zero.mpr hγ.ne'), mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- Evaluation at $(s, t) \in T \times T$ as a continuous $\mathbb{R}$-linear map on
`TwoParamHolderSpace γ T E`. -/
noncomputable def evalCLM (s t : T) : TwoParamHolderSpace γ T E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A (s, t), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    (dist s t ^ (γ : ℝ))
    fun A ↦ by rw [mul_comm]; exact A.norm_apply_le s t

/-- Definitional expansion of `TwoParamHolderSpace.evalCLM`. -/
theorem evalCLM_def (s t : T) :
    evalCLM (γ := γ) (E := E) s t =
      LinearMap.mkContinuous
        { toFun := fun A ↦ A (s, t), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        (dist s t ^ (γ : ℝ))
        (fun A ↦ by rw [mul_comm]; exact A.norm_apply_le s t) := rfl

@[simp, grind =]
theorem evalCLM_apply (s t : T) (A : TwoParamHolderSpace γ T E) : evalCLM s t A = A (s, t) := rfl

/-- The operator norm of `TwoParamHolderSpace.evalCLM s t` is at most $d(s, t)^\gamma$. -/
theorem norm_evalCLM_le (s t : T) :
    ‖evalCLM (γ := γ) (E := E) s t‖ ≤ dist s t ^ (γ : ℝ) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg dist_nonneg _) _

private theorem twoParamHolderWith_sub_limit {u : ℕ → TwoParamHolderSpace γ T E} {A : T × T → E}
    (hlim : ∀ s t : T, Filter.Tendsto (fun n ↦ u n (s, t)) Filter.atTop (nhds (A (s, t))))
    {N : ℕ} {C : ℝ≥0} (hbound : ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ ≤ (C : ℝ))
    {n : ℕ} (hn : n ≥ N) :
    TwoParamHolderWith C γ (fun st ↦ u n st - A st) := fun s t ↦ by
  have hconv : Filter.Tendsto (fun m ↦ ‖u n (s, t) - u m (s, t)‖) Filter.atTop
      (nhds ‖u n (s, t) - A (s, t)‖) :=
    (tendsto_const_nhds.sub (hlim s t)).norm
  refine le_of_tendsto hconv ?_
  filter_upwards [Filter.eventually_ge_atTop N] with m hm
  calc
    ‖u n (s, t) - u m (s, t)‖ = ‖(u n - u m) (s, t)‖ := rfl
    _ ≤ ‖u n - u m‖ * dist s t ^ (γ : ℝ) := (u n - u m).norm_apply_le s t
    _ ≤ (C : ℝ) * dist s t ^ (γ : ℝ) :=
      mul_le_mul_of_nonneg_right (hbound n hn m hm) (Real.rpow_nonneg dist_nonneg _)

/-- When $E$ is a Banach space, `TwoParamHolderSpace γ T E` is a Banach space. -/
noncomputable instance instCompleteSpace [CompleteSpace E] :
    CompleteSpace (TwoParamHolderSpace γ T E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hpt : ∀ s t : T, ∃ y : E,
        Filter.Tendsto (fun n ↦ u n (s, t)) Filter.atTop (nhds y) := fun s t ↦
      cauchySeq_tendsto_of_complete
        ((evalCLM (γ := γ) (E := E) s t).uniformContinuous.comp_cauchySeq hu)
    choose A hA using fun st : T × T ↦ hpt st.1 st.2
    have hlim : ∀ s t : T, Filter.Tendsto (fun n ↦ u n (s, t)) Filter.atTop (nhds (A (s, t))) :=
      fun s t ↦ hA (s, t)
    rcases Metric.cauchySeq_iff.mp hu 1 zero_lt_one with ⟨N₀, hN₀⟩
    have hbound₀ : ∀ n ≥ N₀, ∀ m ≥ N₀, ‖u n - u m‖ ≤ ((1 : ℝ≥0) : ℝ) := fun n hn m hm ↦ by
      simpa only [dist_eq_norm, NNReal.coe_one] using (hN₀ n hn m hm).le
    have hsub₀ : MemTwoParamHolder γ (fun st ↦ u N₀ st - A st) :=
      (twoParamHolderWith_sub_limit hlim hbound₀ le_rfl).memTwoParamHolder
    have hA_mem : MemTwoParamHolder γ A := by
      have heq : A = (u N₀ : T × T → E) - fun st ↦ u N₀ st - A st :=
        funext fun st ↦ (sub_sub_cancel (u N₀ st) (A st)).symm
      rw [heq]
      exact (u N₀).memTwoParamHolder.sub hsub₀
    refine ⟨ofMem A hA_mem, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    rcases Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε) with ⟨N, hN⟩
    let C : ℝ≥0 := ⟨ε / 2, (half_pos hε).le⟩
    have hC : (C : ℝ) = ε / 2 := rfl
    have hbound : ∀ n ≥ N, ∀ m ≥ N, ‖u n - u m‖ ≤ (C : ℝ) := fun n hn m hm ↦ by
      rw [hC, ← dist_eq_norm]
      exact (hN n hn m hm).le
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    calc
      ‖u n - ofMem A hA_mem‖ ≤ (C : ℝ) :=
        norm_le_of_twoParamHolderWith (twoParamHolderWith_sub_limit hlim hbound hn)
      _ < ε := by rw [hC]; exact half_lt_self hε

end Normed

end TwoParamHolderSpace

/-! ### Domain-authentic `[Nontrivial]` witnesses -/

section Witnesses

/-- Positive nontrivial witness on $\mathbb{R}$: the Euclidean chord $(s, t) \mapsto t - s$ is
nonzero and two-parameter $1$-Hölder with constant $1$. -/
theorem exists_twoParamHolderWith_ne_zero :
    ∃ A : ℝ × ℝ → ℝ, A ≠ 0 ∧ TwoParamHolderWith 1 1 A := by
  refine ⟨fun st ↦ st.2 - st.1, ?_, fun s t ↦ ?_⟩
  · intro h
    have h01 := congrFun h (0, 1)
    norm_num at h01
  · simp [Real.dist_eq, abs_sub_comm]

/-- Positive nontrivial witness for `RoughPath.MemTwoParamHolder` on $\mathbb{R}$. -/
theorem exists_memTwoParamHolder_ne_zero :
    ∃ A : ℝ × ℝ → ℝ, A ≠ 0 ∧ MemTwoParamHolder 1 A := by
  obtain ⟨A, hne, hA⟩ := exists_twoParamHolderWith_ne_zero
  exact ⟨A, hne, hA.memTwoParamHolder⟩

/-- Positive nontrivial witness for `RoughPath.TwoParamHolderSpace` on $\mathbb{R}$: the Euclidean
chord $(s, t) \mapsto t - s$ defines a nonzero element of `TwoParamHolderSpace 1 ℝ ℝ`. -/
theorem exists_twoParamHolderSpace_ne_zero :
    ∃ A : TwoParamHolderSpace 1 ℝ ℝ, A ≠ 0 := by
  obtain ⟨A, hne, hA⟩ := exists_twoParamHolderWith_ne_zero
  refine ⟨TwoParamHolderSpace.ofHolderWith 1 A hA, fun h0 ↦ hne ?_⟩
  ext st
  simpa using congrArg (fun B : TwoParamHolderSpace 1 ℝ ℝ ↦ B st) h0

/-- Negative witness on $\mathbb{R}$: for any positive exponent $\gamma > 0$, the constant function
$1$ fails `RoughPath.MemTwoParamHolder` because it does not vanish on the diagonal. -/
theorem not_memTwoParamHolder_const_one_of_pos {γ : ℝ≥0} (hγ : 0 < γ) :
    ¬ MemTwoParamHolder γ (fun _ : ℝ × ℝ ↦ (1 : ℝ)) := by
  rintro ⟨C, hC⟩
  have h0 := hC 0 0
  rw [dist_self, Real.zero_rpow (NNReal.coe_ne_zero.mpr hγ.ne'), mul_zero] at h0
  norm_num at h0

/-- Negative witness for `RoughPath.TwoParamHolderWith` on $\mathbb{R}$. -/
theorem exists_not_twoParamHolderWith (C : ℝ≥0) :
    ∃ A : ℝ × ℝ → ℝ, ¬ TwoParamHolderWith C 1 A :=
  ⟨fun _ ↦ 1, fun h ↦ not_memTwoParamHolder_const_one_of_pos zero_lt_one h.memTwoParamHolder⟩

/-- Positive `[Nontrivial]` witness for `RoughPath.TwoParamHolderWith`. -/
example : ∃ (T E : Type) (pm : PseudoMetricSpace T) (ng : SeminormedAddCommGroup E)
    (A : T × T → E), Nontrivial T ∧ Nontrivial E ∧ @TwoParamHolderWith T E pm ng 1 1 A := by
  obtain ⟨A, _, hA⟩ := exists_twoParamHolderWith_ne_zero
  exact ⟨ℝ, ℝ, inferInstance, inferInstance, A, inferInstance, inferInstance, hA⟩

/-- Negative `[Nontrivial]` witness for `RoughPath.TwoParamHolderWith`. -/
example : ∃ (T E : Type) (pm : PseudoMetricSpace T) (ng : SeminormedAddCommGroup E)
    (A : T × T → E), Nontrivial T ∧ Nontrivial E ∧ ¬ @TwoParamHolderWith T E pm ng 1 1 A := by
  obtain ⟨A, hA⟩ := exists_not_twoParamHolderWith 1
  exact ⟨ℝ, ℝ, inferInstance, inferInstance, A, inferInstance, inferInstance, hA⟩

/-- Positive `[Nontrivial]` witness for `RoughPath.MemTwoParamHolder`. -/
example : ∃ (T E : Type) (pm : PseudoMetricSpace T) (ng : SeminormedAddCommGroup E)
    (A : T × T → E), Nontrivial T ∧ Nontrivial E ∧ @MemTwoParamHolder T E pm ng 1 A := by
  obtain ⟨A, _, hA⟩ := exists_memTwoParamHolder_ne_zero
  exact ⟨ℝ, ℝ, inferInstance, inferInstance, A, inferInstance, inferInstance, hA⟩

/-- Negative `[Nontrivial]` witness for `RoughPath.MemTwoParamHolder`. -/
example : ∃ (T E : Type) (pm : PseudoMetricSpace T) (ng : SeminormedAddCommGroup E)
    (A : T × T → E), Nontrivial T ∧ Nontrivial E ∧ ¬ @MemTwoParamHolder T E pm ng 1 A :=
  ⟨ℝ, ℝ, inferInstance, inferInstance, fun _ ↦ 1, inferInstance, inferInstance,
    not_memTwoParamHolder_const_one_of_pos zero_lt_one⟩

end Witnesses

end RoughPath
