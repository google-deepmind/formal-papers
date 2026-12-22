module

public import PaperLib.Analysis.AnalyticOMinimality.OMinimalStructure.Basic
public import PaperLib.ModelTheory.LinearOrder.EffectiveQE
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import PaperLib.Analysis.AnalyticOMinimality.Monotonicity
import Mathlib.Topology.Instances.Irrational

/-!
# First-Order Real Expansions, Function Families, and Existential Elimination

Foundational first-order model-theoretic and geometric expansion vocabulary for expansions
$\mathbb{R}_{\mathcal{F}} = (\mathbb{R}, +, \cdot, \le, (r)_{r \in \mathbb{R}}, \mathcal{F})$
of the real ordered field by arity-graded function families $\mathcal{F} = (\mathcal{F}_n)_n$:
canonical function families, signature `FirstOrder.Language.realExpansion` and complete theory
`realExpansionTheory`, parameter elimination and monotonicity, term functions, quantifier-free and
existential ($\Sigma_1$) definability (`IsTermFun`, `IsQFDefinableIn`, `IsExistentialDefinableIn`),
structural formula induction and geometric o-minimal structure definability bridges,
the complement criterion for existential definable-set elimination, (under standard Lean axioms)
Tarski–Seidenberg
base cases for `Real.emptyFunctionFamily`, and sharpness under standard Lean axioms
counterexamples for
`Real.sinFunctionFamily`.

## Main declarations

- `Real.FunctionFamily`, `Real.FunctionFamily.union`, `Real.unitCube`, `Real.compactBox`,
  `Real.emptyFunctionFamily`, `Real.sinUnaryFun`, `Real.sinFunctionFamily`, `Real.expUnaryFun`,
  `Real.expFunctionFamily`, `Real.logUnaryFun`, `Real.logFunctionFamily`, `Real.powerUnaryFun`,
  `Real.powerFunctionFamily`, `Real.restrictedAnalyticFamily`, `Real.anPowerFamily`,
  `Real.anExpFamily`, `Real.anExpLogFamily`, `Real.mvPolynomialFamily`.
- `FirstOrder.Language.RealExpansionFunc`, `RealExpansionRel`, `realExpansion`,
  `instStructureRealExpansion`, `realExpansionTheory`, `withConstantsToRealExpansion`,
  `realExpansion_definable_iff_empty`, `realExpansion_definable_mono`.
- `FirstOrder.Language.IsTermFun`, `basicSublevelSet`, `IsQFDefinableIn`,
  `isTermFun_iff_exists_term`, `realExpansion_isQFDefinable_iff_isQFDefinableIn`,
  `isQFDefinableIn_emptyFunctionFamily_iff`, `definable_graph_empty_of_isTermFun`,
  `definable_graph_univ_of_mem_family`.
- `FirstOrder.Language.IsExistentialDefinableIn`, `HasExistentialDefinableElimination`,
  `of_boundedFormula_realExpansion`, `of_definable_realExpansion`,
  `hasExistentialDefinableElimination_iff_compl_closed`,
  `isModelComplete_of_hasQuantifierElimination_realExpansionTheory`,
  `isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory`,
  `hasExistentialDefinableElimination_of_hasQuantifierElimination`.
- `FirstOrder.Language.isOMinimal_realExpansion_empty`,
  `hasQuantifierElimination_realExpansionTheory_empty`, `isModelComplete_realExpansionTheory_empty`,
  `hasExistentialDefinableElimination_empty`, `not_isOMinimal_realExpansion_sin`,
  `not_hasQuantifierElimination_sin_to_empty`, `not_hasExistentialDefinableElimination_sin`.
- `Real.isDefinable_of_boundedFormula_realExpansion`,
  `Real.isDefinable_of_definable_realExpansion`,
  `Real.isOMinimal_realExpansion_of_isQFDefinableIn`.
-/

@[expose] public section

namespace Real

/-! ### 1. Arity-Graded Real Function Families -/

/-- Arity-graded family of total functions $(\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}$. -/
abbrev FunctionFamily : Type := ∀ n : ℕ, Set ((Fin n → ℝ) → ℝ)

/-- Arity-wise union of two real function families. -/
def FunctionFamily.union (F₁ F₂ : Real.FunctionFamily) : Real.FunctionFamily := fun n ↦ F₁ n ∪ F₂ n

lemma FunctionFamily.union_def (F₁ F₂ : Real.FunctionFamily) :
    F₁.union F₂ = fun n ↦ F₁ n ∪ F₂ n := rfl

@[simp, grind =] lemma FunctionFamily.mem_union_iff {F₁ F₂ : Real.FunctionFamily} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} : f ∈ (F₁.union F₂) n ↔ f ∈ F₁ n ∨ f ∈ F₂ n := Iff.rfl

/-- The closed unit cube $[-1, 1]^n \subseteq (\mathrm{Fin}\,n \to \mathbb{R})$. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1

lemma unitCube_def (n : ℕ) : unitCube n = Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1 := rfl

@[simp, grind =] lemma mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i : Fin n, -1 ≤ x i ∧ x i ≤ 1 := by simp [unitCube, Pi.le_def, forall_and]

/-- The compact coordinate box $\prod_i [a_i, b_i] \subseteq (\mathrm{Fin}\,m \to \mathbb{R})$. -/
def compactBox {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i)

lemma compactBox_def {m : ℕ} (a b : Fin m → ℝ) :
    compactBox a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := rfl

@[simp, grind =] lemma mem_compactBox_iff {m : ℕ} {a b x : Fin m → ℝ} :
    x ∈ compactBox a b ↔ ∀ i : Fin m, a i ≤ x i ∧ x i ≤ b i := by
  simp [compactBox, Pi.le_def, forall_and]

/-- The empty arity-graded function family $\varnothing$. -/
def emptyFunctionFamily : Real.FunctionFamily := fun _ ↦ ∅

lemma emptyFunctionFamily_def : emptyFunctionFamily = fun _ ↦ ∅ := rfl

@[simp, grind =] lemma emptyFunctionFamily_apply (n : ℕ) : emptyFunctionFamily n = ∅ := rfl

/-- Unary sine function $x \mapsto \sin(x_0)$ on `Fin 1 → ℝ`. -/
noncomputable def sinUnaryFun (x : Fin 1 → ℝ) : ℝ := Real.sin (x 0)

lemma sinUnaryFun_def : sinUnaryFun = fun x : Fin 1 → ℝ ↦ Real.sin (x 0) := rfl

@[simp, grind =] lemma sinUnaryFun_apply (x : Fin 1 → ℝ) : sinUnaryFun x = Real.sin (x 0) := rfl

/-- The arity-graded function family $\mathcal{F}_{\sin}$ generated by `Real.sinUnaryFun`. -/
noncomputable def sinFunctionFamily : Real.FunctionFamily | 1 => {sinUnaryFun} | _ => ∅

lemma sinFunctionFamily_def : sinFunctionFamily = fun | 1 => {sinUnaryFun} | _ => ∅ := rfl

@[simp, grind =] lemma sinFunctionFamily_zero : sinFunctionFamily 0 = ∅ := rfl

@[simp, grind =] lemma sinFunctionFamily_add_two (n : ℕ) : sinFunctionFamily (n + 2) = ∅ := rfl

lemma sinFunctionFamily_of_ne_one {n : ℕ} (hn : n ≠ 1) : sinFunctionFamily n = ∅ := by
  rcases n with _ | _ | n; exacts [rfl, (hn rfl).elim, rfl]

@[simp, grind =] lemma mem_sinFunctionFamily_one_iff {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ sinFunctionFamily 1 ↔ f = sinUnaryFun := Iff.rfl

lemma sinUnaryFun_mem_sinFunctionFamily : sinUnaryFun ∈ sinFunctionFamily 1 := rfl

/-- Unary exponential function $x \mapsto \exp(x_0)$ on `Fin 1 → ℝ`. -/
noncomputable def expUnaryFun (x : Fin 1 → ℝ) : ℝ := Real.exp (x 0)

lemma expUnaryFun_def : expUnaryFun = fun x : Fin 1 → ℝ ↦ Real.exp (x 0) := rfl

@[simp, grind =] lemma expUnaryFun_apply (x : Fin 1 → ℝ) : expUnaryFun x = Real.exp (x 0) := rfl

/-- The arity-graded function family $\mathcal{F}_{\exp}$ generated by `Real.expUnaryFun`. -/
noncomputable def expFunctionFamily : Real.FunctionFamily | 1 => {expUnaryFun} | _ => ∅

lemma expFunctionFamily_def : expFunctionFamily = fun | 1 => {expUnaryFun} | _ => ∅ := rfl

@[simp, grind =] lemma expFunctionFamily_zero : expFunctionFamily 0 = ∅ := rfl

@[simp, grind =] lemma expFunctionFamily_add_two (n : ℕ) : expFunctionFamily (n + 2) = ∅ := rfl

lemma expFunctionFamily_of_ne_one {n : ℕ} (hn : n ≠ 1) : expFunctionFamily n = ∅ := by
  rcases n with _ | _ | n; exacts [rfl, (hn rfl).elim, rfl]

@[simp, grind =] lemma mem_expFunctionFamily_one_iff {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ expFunctionFamily 1 ↔ f = expUnaryFun := Iff.rfl

lemma expUnaryFun_mem_expFunctionFamily : expUnaryFun ∈ expFunctionFamily 1 := rfl

/-- Totalized unary logarithm on `Fin 1 → ℝ`, equal to $\log(x_0)$ for $x_0 > 0$ and `0` else. -/
noncomputable def logUnaryFun (x : Fin 1 → ℝ) : ℝ := if 0 < x 0 then Real.log (x 0) else 0

lemma logUnaryFun_def :
    logUnaryFun = fun x : Fin 1 → ℝ ↦ if 0 < x 0 then Real.log (x 0) else 0 := rfl

@[simp, grind =] lemma logUnaryFun_apply (x : Fin 1 → ℝ) :
    logUnaryFun x = if 0 < x 0 then Real.log (x 0) else 0 := rfl

lemma logUnaryFun_of_pos {x : Fin 1 → ℝ} (hx : 0 < x 0) : logUnaryFun x = Real.log (x 0) := by
  simp [hx]

lemma logUnaryFun_of_nonpos {x : Fin 1 → ℝ} (hx : x 0 ≤ 0) : logUnaryFun x = 0 := by
  simp [not_lt.mpr hx]

/-- The arity-graded function family $\mathcal{F}_{\log}$ generated by `Real.logUnaryFun`. -/
noncomputable def logFunctionFamily : Real.FunctionFamily | 1 => {logUnaryFun} | _ => ∅

lemma logFunctionFamily_def : logFunctionFamily = fun | 1 => {logUnaryFun} | _ => ∅ := rfl

@[simp, grind =] lemma logFunctionFamily_zero : logFunctionFamily 0 = ∅ := rfl

@[simp, grind =] lemma logFunctionFamily_add_two (n : ℕ) : logFunctionFamily (n + 2) = ∅ := rfl

lemma logFunctionFamily_of_ne_one {n : ℕ} (hn : n ≠ 1) : logFunctionFamily n = ∅ := by
  rcases n with _ | _ | n; exacts [rfl, (hn rfl).elim, rfl]

@[simp, grind =] lemma mem_logFunctionFamily_one_iff {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ logFunctionFamily 1 ↔ f = logUnaryFun := Iff.rfl

lemma logUnaryFun_mem_logFunctionFamily : logUnaryFun ∈ logFunctionFamily 1 := rfl

/-- Totalized unary real power function on `Fin 1 → ℝ`: $x_0^r$ for $x_0 > 0$ and `0` else. -/
noncomputable def powerUnaryFun (r : ℝ) (x : Fin 1 → ℝ) : ℝ := if 0 < x 0 then (x 0) ^ r else 0

lemma powerUnaryFun_def (r : ℝ) :
    powerUnaryFun r = fun x : Fin 1 → ℝ ↦ if 0 < x 0 then (x 0) ^ r else 0 := rfl

@[simp, grind =] lemma powerUnaryFun_apply (r : ℝ) (x : Fin 1 → ℝ) :
    powerUnaryFun r x = if 0 < x 0 then (x 0) ^ r else 0 := rfl

lemma powerUnaryFun_of_pos (r : ℝ) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    powerUnaryFun r x = (x 0) ^ r := by simp [hx]

lemma powerUnaryFun_of_nonpos (r : ℝ) {x : Fin 1 → ℝ} (hx : x 0 ≤ 0) :
    powerUnaryFun r x = 0 := by simp [not_lt.mpr hx]

/-- The arity-graded power-function family $\mathcal{F}^K$ for a subfield $K \le \mathbb{R}$. -/
def powerFunctionFamily (K : Subfield ℝ) : Real.FunctionFamily
  | 1 => {f | ∃ r ∈ K, f = powerUnaryFun r} | _ => ∅

lemma powerFunctionFamily_def (K : Subfield ℝ) :
    powerFunctionFamily K = fun | 1 => {f | ∃ r ∈ K, f = powerUnaryFun r} | _ => ∅ := rfl

@[simp, grind =] lemma powerFunctionFamily_zero (K : Subfield ℝ) :
    powerFunctionFamily K 0 = ∅ := rfl

@[simp, grind =] lemma powerFunctionFamily_add_two (K : Subfield ℝ) (n : ℕ) :
    powerFunctionFamily K (n + 2) = ∅ := rfl

lemma powerFunctionFamily_of_ne_one (K : Subfield ℝ) {n : ℕ} (hn : n ≠ 1) :
    powerFunctionFamily K n = ∅ := by rcases n with _ | _ | n; exacts [rfl, (hn rfl).elim, rfl]

@[simp, grind =] lemma mem_powerFunctionFamily_one_iff {K : Subfield ℝ} {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ powerFunctionFamily K 1 ↔ ∃ r ∈ K, f = powerUnaryFun r := Iff.rfl

lemma powerUnaryFun_mem_powerFunctionFamily {K : Subfield ℝ} {r : ℝ} (hr : r ∈ K) :
    powerUnaryFun r ∈ powerFunctionFamily K 1 := ⟨r, hr, rfl⟩

/-- Monotonicity of `Real.powerFunctionFamily` with respect to subfield inclusion. -/
lemma powerFunctionFamily_mono {K₁ K₂ : Subfield ℝ} (hK : K₁ ≤ K₂) (n : ℕ) :
    powerFunctionFamily K₁ n ⊆ powerFunctionFamily K₂ n := by
  rcases n with _ | _ | n
  · exact Set.Subset.rfl
  · rintro f ⟨r, hr, rfl⟩; exact ⟨r, hK hr, rfl⟩
  · exact Set.Subset.rfl

/-- The family $\mathcal{F}_{\mathrm{an}}$ of restricted real-analytic functions: zero-extensions
outside $[-1, 1]^n$ of functions real-analytic on a neighborhood of $[-1, 1]^n$. -/
def restrictedAnalyticFamily : Real.FunctionFamily :=
  fun n ↦ {f | ∃ g : (Fin n → ℝ) → ℝ,
    AnalyticOnNhd ℝ g (unitCube n) ∧ f = (unitCube n).indicator g}

lemma restrictedAnalyticFamily_def :
    restrictedAnalyticFamily = fun n ↦ {f | ∃ g : (Fin n → ℝ) → ℝ,
      AnalyticOnNhd ℝ g (unitCube n) ∧ f = (unitCube n).indicator g} := rfl

@[simp, grind =] lemma mem_restrictedAnalyticFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ restrictedAnalyticFamily n ↔ ∃ g : (Fin n → ℝ) → ℝ,
      AnalyticOnNhd ℝ g (unitCube n) ∧ f = (unitCube n).indicator g := Iff.rfl

/-- The unit-cube zero-extension of any function real-analytic on `Real.unitCube n` belongs to
`Real.restrictedAnalyticFamily n`. -/
lemma indicator_unitCube_mem_restrictedAnalyticFamily {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g (unitCube n)) :
    (unitCube n).indicator g ∈ restrictedAnalyticFamily n := ⟨g, hg, rfl⟩

/-- The restricted analytic power-field family $\mathcal{F}_{\mathrm{an}}^K$. -/
def anPowerFamily (K : Subfield ℝ) : Real.FunctionFamily :=
  restrictedAnalyticFamily.union (powerFunctionFamily K)

lemma anPowerFamily_def (K : Subfield ℝ) :
    anPowerFamily K = restrictedAnalyticFamily.union (powerFunctionFamily K) := rfl

@[simp, grind =] lemma mem_anPowerFamily_iff {K : Subfield ℝ} {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anPowerFamily K n ↔ f ∈ restrictedAnalyticFamily n ∨ f ∈ powerFunctionFamily K n := Iff.rfl

/-- The restricted analytic exponential family $\mathcal{F}_{\mathrm{an}, \exp}$. -/
noncomputable def anExpFamily : Real.FunctionFamily :=
  restrictedAnalyticFamily.union expFunctionFamily

lemma anExpFamily_def : anExpFamily = restrictedAnalyticFamily.union expFunctionFamily := rfl

@[simp, grind =] lemma mem_anExpFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anExpFamily n ↔ f ∈ restrictedAnalyticFamily n ∨ f ∈ expFunctionFamily n := Iff.rfl

/-- The restricted analytic exponential-logarithmic family $\mathcal{F}_{\mathrm{an},\exp,\log}$. -/
noncomputable def anExpLogFamily : Real.FunctionFamily := anExpFamily.union logFunctionFamily

lemma anExpLogFamily_def : anExpLogFamily = anExpFamily.union logFunctionFamily := rfl

@[simp, grind =] lemma mem_anExpLogFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ anExpLogFamily n ↔ f ∈ anExpFamily n ∨ f ∈ logFunctionFamily n := Iff.rfl

/-- The arity-graded family of multivariate real polynomial evaluation functions. -/
def mvPolynomialFamily : Real.FunctionFamily :=
  fun n ↦ {f | ∃ P : MvPolynomial (Fin n) ℝ, f = fun x ↦ MvPolynomial.eval x P}

lemma mvPolynomialFamily_def : mvPolynomialFamily = fun n ↦
    {f | ∃ P : MvPolynomial (Fin n) ℝ, f = fun x ↦ MvPolynomial.eval x P} := rfl

@[simp, grind =] lemma mem_mvPolynomialFamily_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    f ∈ mvPolynomialFamily n ↔ ∃ P : MvPolynomial (Fin n) ℝ, f = fun x ↦ MvPolynomial.eval x P :=
  Iff.rfl

end Real

namespace FirstOrder.Language

open FirstOrder Structure

/-! ### 2. First-Order Signature, Standard Structure, and Parameter Elimination -/

/-- Function symbols for $\mathcal{L}_{\mathcal{F}}$: real constants, `+`, `*`, and $F_n$. -/
inductive RealExpansionFunc (F : Real.FunctionFamily) : ℕ → Type
  /-- Built-in constant symbol for $r \in \mathbb{R}$. -/
  | constSym (r : ℝ) : RealExpansionFunc F 0
  /-- Binary addition symbol $+$. -/
  | addSym : RealExpansionFunc F 2
  /-- Binary multiplication symbol $\cdot$. -/
  | mulSym : RealExpansionFunc F 2
  /-- Function symbol of arity `n` for $f \in F_n$. -/
  | familySym {n : ℕ} (f : (Fin n → ℝ) → ℝ) (hf : f ∈ F n) : RealExpansionFunc F n

/-- Relation symbols for $\mathcal{L}_{\mathcal{F}}$, consisting of binary $\le$. -/
inductive RealExpansionRel : ℕ → Type
  /-- Binary order relation symbol $\le$. -/
  | leSym : RealExpansionRel 2

/-- First-order language $\mathcal{L}_{\mathcal{F}}$ of the real ordered field expanded with all
real constants and function symbols from `F : Real.FunctionFamily`. -/
def realExpansion (F : Real.FunctionFamily) : Language := ⟨RealExpansionFunc F, RealExpansionRel⟩

lemma realExpansion_def (F : Real.FunctionFamily) :
    realExpansion F = ⟨RealExpansionFunc F, RealExpansionRel⟩ := rfl

/-- Canonical interpretation of `FirstOrder.Language.realExpansion F` on $\mathbb{R}$. -/
instance instStructureRealExpansion (F : Real.FunctionFamily) : (realExpansion F).Structure ℝ where
  funMap
    | .constSym r, _ => r | .addSym, x => x 0 + x 1
    | .mulSym, x => x 0 * x 1 | .familySym f _, x => f x
  RelMap | .leSym, x => x 0 ≤ x 1

/-- `FirstOrder.Language.realExpansion F` is an ordered language with order symbol `leSym`. -/
instance instIsOrderedRealExpansion (F : Real.FunctionFamily) :
    (realExpansion F).IsOrdered := ⟨.leSym⟩

/-- The canonical structure of `realExpansion F` on $\mathbb{R}$ interprets `leSym` as `≤`. -/
instance instOrderedStructureRealExpansion (F : Real.FunctionFamily) :
    (realExpansion F).OrderedStructure ℝ := ⟨fun _ ↦ Iff.rfl⟩

/-- Complete first-order theory $T_{\mathcal{F}} = \mathrm{Th}(\mathbb{R}_{\mathcal{F}})$. -/
def realExpansionTheory (F : Real.FunctionFamily) : (realExpansion F).Theory :=
  (realExpansion F).completeTheory ℝ

lemma realExpansionTheory_def (F : Real.FunctionFamily) :
    realExpansionTheory F = (realExpansion F).completeTheory ℝ := rfl

@[simp, grind =] lemma mem_realExpansionTheory_iff {F : Real.FunctionFamily}
    {φ : (realExpansion F).Sentence} :
    φ ∈ realExpansionTheory F ↔ Sentence.Realize (M := ℝ) φ := Iff.rfl

/-- Canonical language homomorphism from `(realExpansion F)[[A]]` into `realExpansion F` mapping
each added constant $a \in A$ to `RealExpansionFunc.constSym a.1`. -/
def withConstantsToRealExpansion (F : Real.FunctionFamily) (A : Set ℝ) :
    (realExpansion F)[[A]] →ᴸ realExpansion F where
  onFunction
    | 0, Sum.inl s => s | 0, Sum.inr a => RealExpansionFunc.constSym a.val
    | _ + 1, Sum.inl s => s | _ + 1, Sum.inr a => a.elim
  onRelation | _, Sum.inl r => r | _, Sum.inr a => a.elim

@[simp, grind =] lemma withConstantsToRealExpansion_onFunction_inl (F : Real.FunctionFamily)
    (A : Set ℝ) {n : ℕ} (s : (realExpansion F).Functions n) :
    (withConstantsToRealExpansion F A).onFunction (Sum.inl s) = s := by cases n <;> rfl

@[simp, grind =] lemma withConstantsToRealExpansion_onFunction_inr_zero (F : Real.FunctionFamily)
    (A : Set ℝ) (a : A) :
    (withConstantsToRealExpansion F A).onFunction (n := 0) (Sum.inr a) =
      RealExpansionFunc.constSym a.val := rfl

@[simp, grind =] lemma withConstantsToRealExpansion_onRelation_inl (F : Real.FunctionFamily)
    (A : Set ℝ) {n : ℕ} (r : (realExpansion F).Relations n) :
    (withConstantsToRealExpansion F A).onRelation (Sum.inl r) = r := rfl

/-- `withConstantsToRealExpansion` is an expansion homomorphism on $\mathbb{R}$. -/
instance instIsExpansionOnWithConstantsToRealExpansion (F : Real.FunctionFamily) (A : Set ℝ) :
    (withConstantsToRealExpansion F A).IsExpansionOn ℝ where
  map_onFunction {n} f _ := by
    rcases n with _ | n <;> rcases f with s | a; exacts [rfl, rfl, rfl, a.elim]
  map_onRelation r _ := by rcases r with r | a; exacts [rfl, a.elim]

private lemma isQF_onBoundedFormula_of_isQF {L₁ L₂ : Language} (ρ : L₁ →ᴸ L₂)
    {α : Type*} {n : ℕ} {φ : L₁.BoundedFormula α n} (hφ : φ.IsQF) :
    (ρ.onBoundedFormula φ).IsQF := by
  induction hφ with
  | falsum => exact BoundedFormula.isQF_bot
  | of_isAtomic hat =>
    rcases hat with ⟨t₁, t₂⟩ | ⟨R, ts⟩
    · exact (BoundedFormula.IsAtomic.equal (ρ.onTerm t₁) (ρ.onTerm t₂)).isQF
    · exact (BoundedFormula.IsAtomic.rel (ρ.onRelation R) (fun i ↦ ρ.onTerm (ts i))).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma realize_relabel_inr_formula {L : Language} {M : Type*} [L.Structure M] {n : ℕ}
    (φ : L.BoundedFormula (Fin n) 0) (x : Fin n → M) :
    (BoundedFormula.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) φ).Realize
      Empty.elim x ↔ Formula.Realize φ x := by
  simp only [Nat.add_zero, BoundedFormula.realize_relabel, Formula.Realize]
  exact congrArg (BoundedFormula.Realize φ x) (Subsingleton.elim _ _) ▸ Iff.rfl

/-- Parameter elimination in `realExpansion F`: $A$-definability coincides with
$\emptyset$-definability for every $A \subseteq \mathbb{R}$. -/
theorem realExpansion_definable_iff_empty {F : Real.FunctionFamily} (A : Set ℝ) {n : ℕ}
    {S : Set (Fin n → ℝ)} :
    A.Definable (realExpansion F) S ↔ (∅ : Set ℝ).Definable (realExpansion F) S := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ?_, fun hS ↦ hS.mono (Set.empty_subset A)⟩
  rw [hφ, Set.empty_definable_iff]
  exact ⟨(withConstantsToRealExpansion F A).onBoundedFormula φ, by
    ext x; simp only [Set.mem_ofPred_eq, Formula.Realize, LHom.realize_onBoundedFormula]⟩

/-- Signature monotonicity for definable sets under arity-wise inclusion of function families. -/
theorem realExpansion_definable_mono {F₁ F₂ : Real.FunctionFamily}
    (hF : ∀ n, F₁ n ⊆ F₂ n) {A : Set ℝ} {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : A.Definable (realExpansion F₁) S) : A.Definable (realExpansion F₂) S := by
  let ρ : realExpansion F₁ →ᴸ realExpansion F₂ :=
    { onFunction := fun _ s ↦ match s with
        | .constSym r => .constSym r | .addSym => .addSym
        | .mulSym => .mulSym | .familySym f hf => .familySym f (hF _ hf)
      onRelation := fun _ r ↦ r }
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp ((realExpansion_definable_iff_empty A).mp hS)
  let _ : ρ.IsExpansionOn ℝ := ⟨fun f _ ↦ by cases f <;> rfl, fun r _ ↦ by cases r; rfl⟩
  exact (realExpansion_definable_iff_empty A).mpr (Set.empty_definable_iff.mpr
    ⟨ρ.onBoundedFormula φ, by
      ext x; simp only [Set.mem_ofPred_eq, Formula.Realize, LHom.realize_onBoundedFormula]⟩)

/-! ### 3. Term Functions and Quantifier-Free Definable Sets -/

/-- Inductive characterization of $\mathcal{L}_{\mathcal{F}}$-term functions
$(\mathrm{Fin}\,n \to \mathbb{R}) \to \mathbb{R}$. -/
inductive IsTermFun (F : Real.FunctionFamily) : ∀ {n : ℕ}, ((Fin n → ℝ) → ℝ) → Prop
  /-- Coordinate projection $x \mapsto x_i$. -/
  | proj {n : ℕ} (i : Fin n) : IsTermFun F (fun x : Fin n → ℝ ↦ x i)
  /-- Constant real function $x \mapsto r$. -/
  | const {n : ℕ} (r : ℝ) : IsTermFun F (fun _ : Fin n → ℝ ↦ r)
  /-- Pointwise sum of term functions. -/
  | add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) (hg : IsTermFun F g) :
      IsTermFun F (fun x ↦ f x + g x)
  /-- Pointwise product of term functions. -/
  | mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) (hg : IsTermFun F g) :
      IsTermFun F (fun x ↦ f x * g x)
  /-- Composition of a family function $f \in F_k$ with $k$ term functions. -/
  | apply {n k : ℕ} (f : (Fin k → ℝ) → ℝ) (hf : f ∈ F k) (g : Fin k → (Fin n → ℝ) → ℝ)
      (hg : ∀ j : Fin k, IsTermFun F (g j)) : IsTermFun F (fun x ↦ f (fun j ↦ g j x))

/-- Every multivariate real polynomial evaluation function is a term function. -/
theorem IsTermFun.of_mvPolynomial (F : Real.FunctionFamily) {n : ℕ} (P : MvPolynomial (Fin n) ℝ) :
    IsTermFun F (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simpa only [MvPolynomial.eval_C] using IsTermFun.const (F := F) (n := n) r
  | add p q ihp ihq => simpa only [map_add] using ihp.add ihq
  | mul_X p i ihp => simpa only [map_mul, MvPolynomial.eval_X] using ihp.mul (IsTermFun.proj i)

section TermAndQF

variable {F : Real.FunctionFamily}

/-- The constant zero function is an $\mathcal{L}_{\mathcal{F}}$-term function. -/
theorem IsTermFun.zero {n : ℕ} : IsTermFun F (fun _ : Fin n → ℝ ↦ (0 : ℝ)) := IsTermFun.const 0

/-- Every function $f \in F_n$ is an $\mathcal{L}_{\mathcal{F}}$-term function. -/
theorem IsTermFun.of_mem {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ F n) : IsTermFun F f :=
  IsTermFun.apply f hf (fun i x ↦ x i) (fun i ↦ IsTermFun.proj i)

/-- Precomposition of a term function with any coordinate map $\sigma : \mathrm{Fin}\,k \to
\mathrm{Fin}\,n$ is a term function. -/
theorem IsTermFun.comp_coord {n k : ℕ} {f : (Fin k → ℝ) → ℝ} (hf : IsTermFun F f)
    (σ : Fin k → Fin n) : IsTermFun F (fun x : Fin n → ℝ ↦ f (x ∘ σ)) := by
  induction hf with
  | proj i => exact IsTermFun.proj (σ i)
  | const r => exact IsTermFun.const r
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | apply h hh _ _ ih => exact IsTermFun.apply h hh _ fun j ↦ ih j

/-- `IsTermFun F f` holds iff `f` is realized by a term of `realExpansion F`. -/
theorem isTermFun_iff_exists_term {n : ℕ} {f : (Fin n → ℝ) → ℝ} :
    IsTermFun F f ↔ ∃ t : (realExpansion F).Term (Fin n), ∀ x : Fin n → ℝ, t.realize x = f x := by
  constructor
  · intro hf
    induction hf with
    | proj i => exact ⟨Term.var i, fun _ ↦ rfl⟩
    | const r => exact ⟨Term.func (RealExpansionFunc.constSym r) Fin.elim0, fun _ ↦ rfl⟩
    | add _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨t₁, ht₁⟩; rcases ih₂ with ⟨t₂, ht₂⟩
      exact ⟨Term.func .addSym ![t₁, t₂], fun x ↦ by
        change t₁.realize x + t₂.realize x = _; simp [ht₁, ht₂]⟩
    | mul _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨t₁, ht₁⟩; rcases ih₂ with ⟨t₂, ht₂⟩
      exact ⟨Term.func .mulSym ![t₁, t₂], fun x ↦ by
        change t₁.realize x * t₂.realize x = _; simp [ht₁, ht₂]⟩
    | apply g hg _ _ ih =>
      choose ts hts using ih
      exact ⟨Term.func (.familySym g hg) ts, fun x ↦ by
        change g (fun j ↦ (ts j).realize x) = _; simp only [hts]⟩
  · rintro ⟨t, ht⟩
    rw [show f = fun x ↦ t.realize x from funext fun x ↦ (ht x).symm]; clear ht
    induction t with
    | var i => exact IsTermFun.proj i
    | func s ts ih =>
      cases s with
      | constSym r => exact IsTermFun.const r
      | addSym => exact (ih 0).add (ih 1)
      | mulSym => exact (ih 0).mul (ih 1)
      | familySym g hg => exact IsTermFun.apply g hg _ ih

end TermAndQF

/-- The basic sublevel set $\{x \in \mathbb{R}^n \mid f(x) \le g(x)\}$. -/
def basicSublevelSet {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) := {x | f x ≤ g x}

lemma basicSublevelSet_def {n : ℕ} (f g : (Fin n → ℝ) → ℝ) :
    basicSublevelSet f g = {x | f x ≤ g x} := rfl

@[simp, grind =] lemma mem_basicSublevelSet_iff {n : ℕ} {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    x ∈ basicSublevelSet f g ↔ f x ≤ g x := Iff.rfl

/-- Boolean algebra of quantifier-free definable subsets of $\mathbb{R}^n$ in `realExpansion F`. -/
inductive IsQFDefinableIn (F : Real.FunctionFamily) {n : ℕ} : Set (Fin n → ℝ) → Prop
  /-- Basic sublevel set $\{x \mid f(x) \le g(x)\}$ of two term functions. -/
  | sublevel {f g : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) (hg : IsTermFun F g) :
      IsQFDefinableIn F (basicSublevelSet f g)
  /-- The empty set is quantifier-free definable. -/
  | empty : IsQFDefinableIn F ∅
  /-- The whole ambient space is quantifier-free definable. -/
  | univ : IsQFDefinableIn F Set.univ
  /-- Closure under complement. -/
  | compl {S : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F S) : IsQFDefinableIn F Sᶜ
  /-- Closure under binary union. -/
  | union {S T : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F S) (hT : IsQFDefinableIn F T) :
      IsQFDefinableIn F (S ∪ T)
  /-- Closure under binary intersection. -/
  | inter {S T : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F S) (hT : IsQFDefinableIn F T) :
      IsQFDefinableIn F (S ∩ T)

section QFLemmas

variable {F : Real.FunctionFamily}

/-- Transporting `IsQFDefinableIn` along set equality. -/
theorem IsQFDefinableIn.of_eq {n : ℕ} {S T : Set (Fin n → ℝ)} (hS : IsQFDefinableIn F S)
    (h : S = T) : IsQFDefinableIn F T := h ▸ hS

/-- The equality locus $\{x \mid f(x) = g(x)\}$ of two term functions is QF-definable. -/
theorem IsQFDefinableIn.eqLocus {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f)
    (hg : IsTermFun F g) : IsQFDefinableIn F {x : Fin n → ℝ | f x = g x} :=
  ((IsQFDefinableIn.sublevel hf hg).inter (IsQFDefinableIn.sublevel hg hf)).of_eq
    (by ext x; simp [le_antisymm_iff])

/-- The strict inequality locus $\{x \mid f(x) < g(x)\}$ of two term functions is QF-definable. -/
theorem IsQFDefinableIn.ltLocus {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f)
    (hg : IsTermFun F g) : IsQFDefinableIn F {x : Fin n → ℝ | f x < g x} :=
  (IsQFDefinableIn.sublevel hg hf).compl.of_eq (by ext x; simp)

/-- Quantifier-free definable sets are closed under coordinate preimages. -/
theorem IsQFDefinableIn.preimage_coord {n k : ℕ} {S : Set (Fin k → ℝ)} (hS : IsQFDefinableIn F S)
    (σ : Fin k → Fin n) : IsQFDefinableIn F {x : Fin n → ℝ | x ∘ σ ∈ S} := by
  induction hS with
  | @sublevel f₁ g₁ hf hg => exact IsQFDefinableIn.sublevel (hf.comp_coord σ) (hg.comp_coord σ)
  | empty => exact IsQFDefinableIn.empty.of_eq (by ext; simp)
  | univ => exact IsQFDefinableIn.univ.of_eq (by ext; simp)
  | compl _ ih => exact ih.compl.of_eq (by ext; simp)
  | union _ _ ih₁ ih₂ => exact (ih₁.union ih₂).of_eq (by ext; simp)
  | inter _ _ ih₁ ih₂ => exact (ih₁.inter ih₂).of_eq (by ext; simp)

private lemma isTermFun_of_term_empty_sum {n : ℕ} (t : (realExpansion F).Term (Empty ⊕ Fin n)) :
    IsTermFun F (fun x : Fin n → ℝ ↦ t.realize (Sum.elim Empty.elim x)) := by
  refine isTermFun_iff_exists_term.mpr ⟨t.relabel (Sum.elim Empty.elim id), fun x ↦ ?_⟩
  rw [Term.realize_relabel]; congr 1; ext (a | i); exacts [a.elim, rfl]

/-- Every quantifier-free bounded formula over `Empty` in `realExpansion F` realizes a set in
`IsQFDefinableIn F`. -/
theorem isQFDefinableIn_of_isQF_boundedFormula {n : ℕ}
    {φ : (realExpansion F).BoundedFormula Empty n} (hφ : φ.IsQF) :
    IsQFDefinableIn F {x : Fin n → ℝ | φ.Realize Empty.elim x} := by
  induction hφ with
  | falsum => exact IsQFDefinableIn.empty.of_eq (by ext; simp [BoundedFormula.Realize])
  | of_isAtomic hat =>
    rcases hat with ⟨t₁, t₂⟩ | ⟨R, ts⟩
    · exact (IsQFDefinableIn.eqLocus (isTermFun_of_term_empty_sum t₁)
        (isTermFun_of_term_empty_sum t₂)).of_eq (by ext x; simp [BoundedFormula.realize_bdEqual])
    · cases R
      exact (IsQFDefinableIn.sublevel (isTermFun_of_term_empty_sum (ts 0))
        (isTermFun_of_term_empty_sum (ts 1))).of_eq
        (by ext x; simp only [mem_basicSublevelSet_iff, Set.mem_ofPred_eq]; rfl)
  | imp _ _ ih₁ ih₂ => exact (ih₁.compl.union ih₂).of_eq (by ext x; simp [imp_iff_not_or])

/-- Quantifier-free $A$-definability in `realExpansion F` coincides with `IsQFDefinableIn F`. -/
theorem realExpansion_isQFDefinable_iff_isQFDefinableIn (A : Set ℝ) {n : ℕ}
    {S : Set (Fin n → ℝ)} : A.IsQFDefinable (realExpansion F) S ↔ IsQFDefinableIn F S := by
  constructor
  · rintro ⟨φ, hφ_qf, rfl⟩
    have hψ_qf := (isQF_onBoundedFormula_of_isQF (withConstantsToRealExpansion F A) hφ_qf).relabel
      (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n))
    exact (isQFDefinableIn_of_isQF_boundedFormula hψ_qf).of_eq <| by
      ext x; simp only [Nat.add_zero, Set.mem_ofPred_eq, realize_relabel_inr_formula,
        Formula.Realize, LHom.realize_onBoundedFormula]
  · intro hS
    induction hS with
    | @sublevel f₁ g₁ hf hg =>
      obtain ⟨t₁, ht₁⟩ := isTermFun_iff_exists_term.mp hf
      obtain ⟨t₂, ht₂⟩ := isTermFun_iff_exists_term.mp hg
      let R₀ : (realExpansion F).Relations 2 := RealExpansionRel.leSym
      let φ₀ : (realExpansion F).Formula (Fin n) := Relations.boundedFormula R₀
        ![t₁.relabel (Sum.inl : Fin n → Fin n ⊕ Fin 0),
          t₂.relabel (Sum.inl : Fin n → Fin n ⊕ Fin 0)]
      refine ⟨((realExpansion F).lhomWithConstants A).onBoundedFormula φ₀,
        isQF_onBoundedFormula_of_isQF _ (BoundedFormula.IsAtomic.rel _ _).isQF, ?_⟩
      ext x; simp only [mem_basicSublevelSet_iff, Set.mem_ofPred_eq, Formula.Realize,
        LHom.realize_onBoundedFormula]
      dsimp only [φ₀]; rw [BoundedFormula.realize_rel]
      change f₁ x ≤ g₁ x ↔
        Term.realize (M := ℝ) _ (t₁.relabel Sum.inl) ≤ Term.realize (M := ℝ) _ (t₂.relabel Sum.inl)
      rw [Term.realize_relabel, Term.realize_relabel]; exact by
        change f₁ x ≤ g₁ x ↔ Term.realize x t₁ ≤ Term.realize x t₂; rw [ht₁ x, ht₂ x]
    | empty => exact Set.isQFDefinable_empty
    | univ => exact Set.isQFDefinable_univ
    | compl _ ih => exact ih.compl
    | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
    | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂

/-- The graph of every $\mathcal{L}_{\mathcal{F}}$-term function is $\emptyset$-definable in
`realExpansion F`. -/
theorem definable_graph_empty_of_isTermFun {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : IsTermFun F f) :
    (∅ : Set ℝ).Definable (realExpansion F)
      {z : Fin (n + 1) → ℝ | z (Fin.last n) = f (Fin.init z)} :=
  ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr
    (IsQFDefinableIn.eqLocus (IsTermFun.proj (Fin.last n)) (hf.comp_coord Fin.castSucc))).definable

/-- The graph of every member function $f \in F_n$ is $\mathbb{R}$-definable in
`realExpansion F`. -/
theorem definable_graph_univ_of_mem_family {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : f ∈ F n) :
    (Set.univ : Set ℝ).Definable (realExpansion F)
      {z : Fin (n + 1) → ℝ | z (Fin.last n) = f (Fin.init z)} :=
  (definable_graph_empty_of_isTermFun (IsTermFun.of_mem hf)).mono (Set.empty_subset _)

end QFLemmas

private lemma exists_mvPolynomial_of_term_empty {γ : Type*}
    (t : (realExpansion Real.emptyFunctionFamily).Term γ) :
    ∃ p : MvPolynomial γ ℝ, ∀ v : γ → ℝ, t.realize v = MvPolynomial.eval v p := by
  induction t with
  | var i => exact ⟨MvPolynomial.X i, fun v ↦ by simp⟩
  | func s ts ih =>
    cases s with
    | constSym r => exact ⟨MvPolynomial.C r, fun v ↦ by simp; rfl⟩
    | addSym =>
      rcases ih 0 with ⟨p₀, hp₀⟩; rcases ih 1 with ⟨p₁, hp₁⟩
      exact ⟨p₀ + p₁, fun v ↦ by change (ts 0).realize v + (ts 1).realize v = _; simp [hp₀, hp₁]⟩
    | mulSym =>
      rcases ih 0 with ⟨p₀, hp₀⟩; rcases ih 1 with ⟨p₁, hp₁⟩
      exact ⟨p₀ * p₁, fun v ↦ by change (ts 0).realize v * (ts 1).realize v = _; simp [hp₀, hp₁]⟩
    | familySym _ hf => exact hf.elim

/-- Quantifier-free definability in `Real.emptyFunctionFamily` coincides with
`TauCeti.IsSemialgebraic`. -/
theorem isQFDefinableIn_emptyFunctionFamily_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    IsQFDefinableIn Real.emptyFunctionFamily S ↔ TauCeti.IsSemialgebraic S := by
  constructor
  · intro hS
    induction hS with
    | sublevel hf hg =>
      obtain ⟨t₁, ht₁⟩ := isTermFun_iff_exists_term.mp hf
      obtain ⟨t₂, ht₂⟩ := isTermFun_iff_exists_term.mp hg
      obtain ⟨P, hP⟩ := exists_mvPolynomial_of_term_empty t₁
      obtain ⟨Q, hQ⟩ := exists_mvPolynomial_of_term_empty t₂
      convert TauCeti.isSemialgebraic_eval_le P Q using 1
      ext x; simp only [mem_basicSublevelSet_iff, Set.mem_ofPred_eq, ← ht₁ x, ← ht₂ x, hP x, hQ x]
    | empty => exact TauCeti.isSemialgebraic_empty
    | univ => exact TauCeti.isSemialgebraic_univ
    | compl _ ih => exact ih.compl
    | union _ _ ih₁ ih₂ => exact ih₁.union ih₂
    | inter _ _ ih₁ ih₂ => exact ih₁.inter ih₂
  · exact fun hS ↦ TauCeti.IsSemialgebraic.induction
      (fun p ↦ IsQFDefinableIn.eqLocus (IsTermFun.of_mvPolynomial _ p) IsTermFun.zero)
      (fun p ↦ IsQFDefinableIn.ltLocus IsTermFun.zero (IsTermFun.of_mvPolynomial _ p))
      (fun _ _ ih ↦ ih.compl) (fun _ _ _ _ ih₁ ih₂ ↦ ih₁.union ih₂) hS

/-! ### 4. Existential Definability and Complement Criterion -/

/-- Existential ($\Sigma_1$) definability in $\mathbb{R}_{\mathcal{F}}$: coordinate projection
along `Fin.append` of a quantifier-free definable set in `IsQFDefinableIn F`. -/
def IsExistentialDefinableIn (F : Real.FunctionFamily) {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (m : ℕ) (A : Set (Fin (n + m) → ℝ)),
    IsQFDefinableIn F A ∧ S = {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A}

lemma isExistentialDefinableIn_def (F : Real.FunctionFamily) {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsExistentialDefinableIn F S =
      (∃ (m : ℕ) (A : Set (Fin (n + m) → ℝ)),
        IsQFDefinableIn F A ∧ S = {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A}) := rfl

@[simp, grind =] lemma isExistentialDefinableIn_iff {F : Real.FunctionFamily} {n : ℕ}
    {S : Set (Fin n → ℝ)} :
    IsExistentialDefinableIn F S ↔
      ∃ (m : ℕ) (A : Set (Fin (n + m) → ℝ)),
        IsQFDefinableIn F A ∧ S = {x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A} := Iff.rfl

private def leftBlockCoord (n m₁ m₂ : ℕ) : Fin (n + m₁) → Fin (n + (m₁ + m₂)) :=
  Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j ↦ Fin.natAdd n (Fin.castAdd m₂ j))

private def rightBlockCoord (n m₁ m₂ : ℕ) : Fin (n + m₂) → Fin (n + (m₁ + m₂)) :=
  Fin.addCases (Fin.castAdd (m₁ + m₂)) (fun j ↦ Fin.natAdd n (Fin.natAdd m₁ j))

private lemma finAppend_comp_leftBlockCoord {n m₁ m₂ : ℕ} (x : Fin n → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) :
    Fin.append x (Fin.append y₁ y₂) ∘ leftBlockCoord n m₁ m₂ = Fin.append x y₁ := by
  ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [leftBlockCoord]

private lemma finAppend_comp_rightBlockCoord {n m₁ m₂ : ℕ} (x : Fin n → ℝ)
    (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ) :
    Fin.append x (Fin.append y₁ y₂) ∘ rightBlockCoord n m₁ m₂ = Fin.append x y₂ := by
  ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [rightBlockCoord]

private lemma exists_finAppend_split {m₁ m₂ : ℕ} (P : (Fin (m₁ + m₂) → ℝ) → Prop) :
    (∃ y : Fin (m₁ + m₂) → ℝ, P y) ↔
      ∃ (y₁ : Fin m₁ → ℝ) (y₂ : Fin m₂ → ℝ), P (Fin.append y₁ y₂) :=
  ⟨fun ⟨y, hy⟩ ↦ ⟨y ∘ Fin.castAdd m₂, y ∘ Fin.natAdd m₁, by
      rwa [show Fin.append (y ∘ Fin.castAdd m₂) (y ∘ Fin.natAdd m₁) = y from by
        ext u; refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) u <;> simp]⟩,
    fun ⟨y₁, y₂, hy⟩ ↦ ⟨Fin.append y₁ y₂, hy⟩⟩

private lemma finAppend_reassoc {n k m : ℕ} (x : Fin n → ℝ) (u : Fin k → ℝ) (y : Fin m → ℝ) :
    Fin.append x (Fin.append u y) ∘ Fin.cast (Nat.add_assoc n k m) =
      Fin.append (Fin.append x u) y := by
  ext i; refine Fin.addCases (fun i₁ ↦ ?_) (fun j ↦ ?_) i
  · rw [Function.comp_apply, Fin.append_left]
    refine Fin.addCases (fun i₀ ↦ ?_) (fun j₀ ↦ ?_) i₁
    · rw [show Fin.cast (Nat.add_assoc n k m) (Fin.castAdd m (Fin.castAdd k i₀)) =
          Fin.castAdd (k + m) i₀ by ext; rfl, Fin.append_left, Fin.append_left]
    · rw [show Fin.cast (Nat.add_assoc n k m) (Fin.castAdd m (Fin.natAdd n j₀)) =
          Fin.natAdd n (Fin.castAdd m j₀) by ext; simp,
        Fin.append_right, Fin.append_left, Fin.append_right]
  · rw [Function.comp_apply, show Fin.cast (Nat.add_assoc n k m) (Fin.natAdd (n + k) j) =
        Fin.natAdd n (Fin.natAdd k j) by ext; simp [Nat.add_assoc],
      Fin.append_right, Fin.append_right, Fin.append_right]

private lemma finAppend_singleton_eq_snoc {n : ℕ} (x : Fin n → ℝ) (t : ℝ) :
    Fin.append x ![t] = Fin.snoc x t := by
  ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
  · rw [Fin.snoc_last, show Fin.last n = Fin.natAdd n 0 by ext; simp, Fin.append_right]; rfl
  · rw [Fin.snoc_castSucc, show i.castSucc = Fin.castAdd 1 i by ext; rfl, Fin.append_left]

section ExistentialClosure

variable {F : Real.FunctionFamily}

/-- Every quantifier-free definable set is existentially definable. -/
theorem IsExistentialDefinableIn.of_isQFDefinableIn {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQFDefinableIn F S) : IsExistentialDefinableIn F S :=
  ⟨0, S, hS, by ext x; simp [show ∀ y : Fin 0 → ℝ, Fin.append x y = x from
    fun y ↦ funext (Fin.append_left x y)]⟩

/-- The empty set is existentially definable. -/
theorem IsExistentialDefinableIn.empty {n : ℕ} :
    IsExistentialDefinableIn F (∅ : Set (Fin n → ℝ)) := of_isQFDefinableIn IsQFDefinableIn.empty

/-- The full space $\mathbb{R}^n$ is existentially definable. -/
theorem IsExistentialDefinableIn.univ {n : ℕ} :
    IsExistentialDefinableIn F (Set.univ : Set (Fin n → ℝ)) :=
  of_isQFDefinableIn IsQFDefinableIn.univ

/-- Transporting `IsExistentialDefinableIn` along set equality. -/
theorem IsExistentialDefinableIn.of_eq {n : ℕ} {S T : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn F S) (h : S = T) : IsExistentialDefinableIn F T := h ▸ hS

/-- Existentially definable sets are closed under binary union. -/
theorem IsExistentialDefinableIn.union {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsExistentialDefinableIn F S₁) (h₂ : IsExistentialDefinableIn F S₂) :
    IsExistentialDefinableIn F (S₁ ∪ S₂) := by
  rcases h₁ with ⟨m₁, A₁, hA₁, rfl⟩; rcases h₂ with ⟨m₂, A₂, hA₂, rfl⟩
  refine ⟨m₁ + m₂, _, (hA₁.preimage_coord (leftBlockCoord n m₁ m₂)).union
    (hA₂.preimage_coord (rightBlockCoord n m₁ m₂)), ?_⟩
  ext x; simp only [Set.mem_union, Set.mem_ofPred_eq, exists_finAppend_split,
    finAppend_comp_leftBlockCoord, finAppend_comp_rightBlockCoord]
  exact ⟨fun h ↦ h.elim (fun ⟨y₁, hy₁⟩ ↦ ⟨y₁, 0, Or.inl hy₁⟩) (fun ⟨y₂, hy₂⟩ ↦ ⟨0, y₂, Or.inr hy₂⟩),
    fun ⟨y₁, y₂, h⟩ ↦ h.elim (fun hy₁ ↦ Or.inl ⟨y₁, hy₁⟩) (fun hy₂ ↦ Or.inr ⟨y₂, hy₂⟩)⟩

/-- Existentially definable sets are closed under binary intersection. -/
theorem IsExistentialDefinableIn.inter {n : ℕ} {S₁ S₂ : Set (Fin n → ℝ)}
    (h₁ : IsExistentialDefinableIn F S₁) (h₂ : IsExistentialDefinableIn F S₂) :
    IsExistentialDefinableIn F (S₁ ∩ S₂) := by
  rcases h₁ with ⟨m₁, A₁, hA₁, rfl⟩; rcases h₂ with ⟨m₂, A₂, hA₂, rfl⟩
  refine ⟨m₁ + m₂, _, (hA₁.preimage_coord (leftBlockCoord n m₁ m₂)).inter
    (hA₂.preimage_coord (rightBlockCoord n m₁ m₂)), ?_⟩
  ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, exists_finAppend_split,
    finAppend_comp_leftBlockCoord, finAppend_comp_rightBlockCoord]
  exact ⟨fun ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩ ↦ ⟨y₁, y₂, hy₁, hy₂⟩,
    fun ⟨y₁, y₂, hy₁, hy₂⟩ ↦ ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩⟩

/-- Existentially definable sets are closed under block projection along `Fin.append`. -/
theorem IsExistentialDefinableIn.proj_append {n k : ℕ} {S : Set (Fin (n + k) → ℝ)}
    (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | ∃ u : Fin k → ℝ, Fin.append x u ∈ S} := by
  rcases hS with ⟨m, A, hA, rfl⟩
  refine ⟨k + m, _, hA.preimage_coord (Fin.cast (Nat.add_assoc n k m)), ?_⟩
  ext x; simp only [Set.mem_ofPred_eq, exists_finAppend_split, finAppend_reassoc]

/-- Existentially definable sets are closed under single-coordinate projection along `Fin.snoc`. -/
theorem IsExistentialDefinableIn.proj_snoc {n : ℕ} {S : Set (Fin (n + 1) → ℝ)}
    (hS : IsExistentialDefinableIn F S) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | ∃ t : ℝ, Fin.snoc x t ∈ S} := by
  refine (hS.proj_append (k := 1)).of_eq <| by
    ext x; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨u, hu⟩ ↦ ⟨u 0, ?_⟩, fun ⟨t, ht⟩ ↦ ⟨![t], by rwa [finAppend_singleton_eq_snoc]⟩⟩
    rwa [show u = ![u 0] from funext fun i ↦ by fin_cases i; rfl, finAppend_singleton_eq_snoc] at hu

/-- Every existentially definable set is $\emptyset$-definable in `realExpansion F`. -/
theorem IsExistentialDefinableIn.definable_empty {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn F S) : (∅ : Set ℝ).Definable (realExpansion F) S := by
  rcases hS with ⟨m, A, hA, rfl⟩
  have hImg := (((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr
    hA).definable).image_comp (Fin.castAdd m)
  convert hImg using 1; ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨Fin.append x y, hy, funext (Fin.append_left x y)⟩,
    fun ⟨g, hg, hgx⟩ ↦ ⟨g ∘ Fin.natAdd n, ?_⟩⟩
  rwa [show Fin.append x (g ∘ Fin.natAdd n) = g from by
    ext u; refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) u
    · rw [Fin.append_left, ← hgx]; rfl
    · rw [Fin.append_right]; rfl]

/-- Every existentially definable set is $\mathbb{R}$-definable in `realExpansion F`. -/
theorem IsExistentialDefinableIn.definable_univ {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn F S) : (Set.univ : Set ℝ).Definable (realExpansion F) S :=
  hS.definable_empty.mono (Set.empty_subset _)

end ExistentialClosure

/-- Existential definable-set elimination: every $\mathbb{R}$-definable subset of $\mathbb{R}^n$
in `realExpansion F` is existentially definable (`IsExistentialDefinableIn F`). -/
def HasExistentialDefinableElimination (F : Real.FunctionFamily) : Prop :=
  ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
    (Set.univ : Set ℝ).Definable (realExpansion F) S → IsExistentialDefinableIn F S

lemma hasExistentialDefinableElimination_def (F : Real.FunctionFamily) :
    HasExistentialDefinableElimination F =
      (∀ (n : ℕ) (S : Set (Fin n → ℝ)),
        (Set.univ : Set ℝ).Definable (realExpansion F) S → IsExistentialDefinableIn F S) := rfl

@[simp, grind =] lemma hasExistentialDefinableElimination_iff {F : Real.FunctionFamily} :
    HasExistentialDefinableElimination F ↔
      ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
        (Set.univ : Set ℝ).Definable (realExpansion F) S → IsExistentialDefinableIn F S := Iff.rfl

section EliminationBridges

variable {F : Real.FunctionFamily}

/-- Structural induction principle for bounded formulas in `realExpansion F`: any family `P` of
subsets of `Fin n → ℝ` containing all quantifier-free definable sets (`IsQFDefinableIn F`) and
closed under complement, binary union, and universal quantification along `Fin.snoc` contains the
realization of every bounded formula over `Empty`. -/
theorem of_boundedFormula_realExpansion {P : ∀ {n : ℕ}, Set (Fin n → ℝ) → Prop}
    (hQF : ∀ {n : ℕ} {S : Set (Fin n → ℝ)}, IsQFDefinableIn F S → P S)
    (hCompl : ∀ {n : ℕ} {S : Set (Fin n → ℝ)}, P S → P Sᶜ)
    (hUnion : ∀ {n : ℕ} {S T : Set (Fin n → ℝ)}, P S → P T → P (S ∪ T))
    (hForall : ∀ {n : ℕ} {S : Set (Fin (n + 1) → ℝ)},
      P S → P {x : Fin n → ℝ | ∀ t : ℝ, Fin.snoc x t ∈ S}) :
    ∀ {n : ℕ} (φ : (realExpansion F).BoundedFormula Empty n),
      P {x : Fin n → ℝ | φ.Realize Empty.elim x}
  | _, .falsum => by
      convert hQF IsQFDefinableIn.empty using 1
      ext; simp [BoundedFormula.Realize]
  | _, .equal t₁ t₂ =>
      hQF (isQFDefinableIn_of_isQF_boundedFormula (BoundedFormula.IsAtomic.equal t₁ t₂).isQF)
  | _, .rel R ts =>
      hQF (isQFDefinableIn_of_isQF_boundedFormula (BoundedFormula.IsAtomic.rel R ts).isQF)
  | _, .imp φ ψ => by
      convert hUnion (hCompl (of_boundedFormula_realExpansion hQF hCompl hUnion hForall φ))
        (of_boundedFormula_realExpansion hQF hCompl hUnion hForall ψ) using 1
      ext x; simp [imp_iff_not_or]
  | _, .all φ => by
      convert hForall (of_boundedFormula_realExpansion hQF hCompl hUnion hForall φ) using 1
      ext x; simp [BoundedFormula.realize_all]

/-- Structural induction principle for first-order definable sets in `realExpansion F`: any family
`P` of subsets of `Fin n → ℝ` containing all quantifier-free definable sets (`IsQFDefinableIn F`)
and closed under complement, binary union, and universal quantification along `Fin.snoc` contains
every `A`-definable set in `realExpansion F`. -/
theorem of_definable_realExpansion {P : ∀ {n : ℕ}, Set (Fin n → ℝ) → Prop}
    (hQF : ∀ {n : ℕ} {S : Set (Fin n → ℝ)}, IsQFDefinableIn F S → P S)
    (hCompl : ∀ {n : ℕ} {S : Set (Fin n → ℝ)}, P S → P Sᶜ)
    (hUnion : ∀ {n : ℕ} {S T : Set (Fin n → ℝ)}, P S → P T → P (S ∪ T))
    (hForall : ∀ {n : ℕ} {S : Set (Fin (n + 1) → ℝ)},
      P S → P {x : Fin n → ℝ | ∀ t : ℝ, Fin.snoc x t ∈ S})
    {A : Set ℝ} {n : ℕ} {S : Set (Fin n → ℝ)} (hS : A.Definable (realExpansion F) S) : P S := by
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp ((realExpansion_definable_iff_empty A).mp hS)
  convert of_boundedFormula_realExpansion hQF hCompl hUnion hForall
    (BoundedFormula.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)) φ) using 1
  ext x; exact (realize_relabel_inr_formula φ x).symm

/-- **Complement Criterion**: `HasExistentialDefinableElimination F` holds iff
`IsExistentialDefinableIn F` is closed under complement in every dimension. -/
theorem hasExistentialDefinableElimination_iff_compl_closed :
    HasExistentialDefinableElimination F ↔
      ∀ (n : ℕ) (S : Set (Fin n → ℝ)),
        IsExistentialDefinableIn F S → IsExistentialDefinableIn F Sᶜ :=
  ⟨fun hElim n S hS ↦ hElim n Sᶜ hS.definable_univ.compl, fun hCompl _ _ hS ↦
    of_definable_realExpansion (fun h ↦ IsExistentialDefinableIn.of_isQFDefinableIn h)
      (fun h ↦ hCompl _ _ h) (fun h₁ h₂ ↦ h₁.union h₂)
      (fun h ↦ (hCompl _ _ (hCompl _ _ h).proj_snoc).of_eq (by ext x; simp)) hS⟩

/-- Quantifier elimination for `realExpansionTheory F` implies model completeness. -/
theorem isModelComplete_of_hasQuantifierElimination_realExpansionTheory
    (hQE : (realExpansionTheory F).HasQuantifierElimination) :
    (realExpansionTheory F).IsModelComplete := hQE.isModelComplete

/-- Under quantifier elimination for `realExpansionTheory F`, $\mathbb{R}$-definable subsets of
$\mathbb{R}^n$ coincide with `IsQFDefinableIn F`. -/
theorem isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory
    (hQE : (realExpansionTheory F).HasQuantifierElimination) {n : ℕ} {S : Set (Fin n → ℝ)} :
    (Set.univ : Set ℝ).Definable (realExpansion F) S ↔ IsQFDefinableIn F S := by
  refine ⟨fun hS ↦ ?_, fun hS ↦
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (Set.univ : Set ℝ)).mpr hS).definable⟩
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp
    ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hS)
  have _ : ℝ ⊨ realExpansionTheory F := by rw [realExpansionTheory]; infer_instance
  obtain ⟨ψ, hψ_qf, hiff⟩ := hQE.structure_of_model ℝ (Fin n) 0 φ
  exact (isQFDefinableIn_of_isQF_boundedFormula
    (hψ_qf.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n)))).of_eq
    (by ext x; exact (realize_relabel_inr_formula ψ x).trans (hiff x _).symm)

/-- Quantifier elimination for `realExpansionTheory F` implies existential elimination. -/
theorem hasExistentialDefinableElimination_of_hasQuantifierElimination
    (hQE : (realExpansionTheory F).HasQuantifierElimination) :
    HasExistentialDefinableElimination F :=
  fun _ _ hS ↦ IsExistentialDefinableIn.of_isQFDefinableIn
    ((isQFDefinableIn_of_hasQuantifierElimination_realExpansionTheory hQE).mp hS)

end EliminationBridges

/-! ### 5. Base Cases (under standard Lean axioms) (`Real.emptyFunctionFamily`) -/

private lemma isSemialgebraic_exists_sumElim_snoc {α : Type*} {n : ℕ}
    {S : Set (α ⊕ Fin (n + 1) → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    TauCeti.IsSemialgebraic
      {x : α ⊕ Fin n → ℝ | ∃ a : ℝ, Sum.elim (x ∘ Sum.inl) (Fin.snoc (x ∘ Sum.inr) a) ∈ S} := by
  let g : α ⊕ Fin (n + 1) → Option (α ⊕ Fin n) :=
    Sum.elim (some ∘ Sum.inl) (Fin.snoc (some ∘ Sum.inr) none)
  have hg : ∀ z : Option (α ⊕ Fin n) → ℝ,
      z ∘ g = Sum.elim (z ∘ some ∘ Sum.inl) (Fin.snoc (z ∘ some ∘ Sum.inr) (z none)) := fun z ↦ by
    simp [g, Sum.comp_elim, Fin.comp_snoc]
  convert (hS.preimage_comp g).image_comp_some using 1
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, hg]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨fun o ↦ o.elim a x, ha, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ ⟨z none, hzx ▸ hz⟩⟩

private lemma isSemialgebraic_setOf_realize_empty {α : Type*} :
    ∀ {n : ℕ} (φ : (realExpansion Real.emptyFunctionFamily).BoundedFormula α n),
      TauCeti.IsSemialgebraic {x : α ⊕ Fin n → ℝ | φ.Realize (x ∘ Sum.inl) (x ∘ Sum.inr)}
  | _, .falsum => by
    convert TauCeti.isSemialgebraic_empty using 1; ext; exact ⟨False.elim, False.elim⟩
  | _, .equal t₁ t₂ => by
    obtain ⟨p₁, hp₁⟩ := exists_mvPolynomial_of_term_empty t₁
    obtain ⟨p₂, hp₂⟩ := exists_mvPolynomial_of_term_empty t₂
    convert TauCeti.isSemialgebraic_eval_eq p₁ p₂ using 1
    ext x; simp only [Set.mem_ofPred_eq, BoundedFormula.Realize, hp₁, hp₂, Sum.elim_comp_inl_inr]
  | _, .rel r ts => by
    cases r
    obtain ⟨p₀, hp₀⟩ := exists_mvPolynomial_of_term_empty (ts 0)
    obtain ⟨p₁, hp₁⟩ := exists_mvPolynomial_of_term_empty (ts 1)
    convert TauCeti.isSemialgebraic_eval_le p₀ p₁ using 1
    ext x; change (ts 0).realize _ ≤ (ts 1).realize _ ↔ _
    simp only [Set.mem_ofPred_eq, hp₀, hp₁, Sum.elim_comp_inl_inr]
  | _, .imp φ₁ φ₂ => by
    simpa [Set.ofPred_or, imp_iff_not_or, Set.compl_ofPred] using
      (isSemialgebraic_setOf_realize_empty φ₁).compl.union (isSemialgebraic_setOf_realize_empty φ₂)
  | _, .all φ => by
    convert (isSemialgebraic_exists_sumElim_snoc
      (isSemialgebraic_setOf_realize_empty φ).compl).compl using 1; ext x; simp

/-- **Tarski–Seidenberg O-Minimality Base Case**: `realExpansion Real.emptyFunctionFamily` is
first-order o-minimal on $\mathbb{R}$. -/
theorem isOMinimal_realExpansion_empty :
    (realExpansion Real.emptyFunctionFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]; intro s hs
  obtain ⟨φ, hφ⟩ := Set.empty_definable_iff.mp
    ((realExpansion_definable_iff_empty (Set.univ : Set ℝ)).mp hs)
  have hSemi : TauCeti.IsSemialgebraic {v : Fin 1 → ℝ | v 0 ∈ s} := by
    rw [hφ]
    convert (isSemialgebraic_setOf_realize_empty φ).preimage_comp
      (Sum.elim id Fin.elim0 : Fin 1 ⊕ Fin 0 → Fin 1) using 1
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Formula.Realize, Function.comp_assoc,
      Sum.elim_comp_inl, Function.comp_id]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  simpa using hSemi.isFiniteUnionOfPointsAndIntervals_fin_one

/-- **Tarski–Seidenberg Quantifier-Elimination Base Case**: the complete theory of $\mathbb{R}$ in
`realExpansion Real.emptyFunctionFamily` admits quantifier elimination. -/
theorem hasQuantifierElimination_realExpansionTheory_empty :
    (realExpansionTheory Real.emptyFunctionFamily).HasQuantifierElimination := by
  rw [realExpansionTheory_def, ← Structure.hasQuantifierElimination_iff_completeTheory,
    Structure.hasQuantifierElimination_iff_fin]
  intro k n φ
  let S : Set (Fin (k + n) → ℝ) := {z | φ.Realize (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd k)}
  have hSemi : TauCeti.IsSemialgebraic S := by
    convert (isSemialgebraic_setOf_realize_empty φ).preimage_comp
      (Sum.elim (Fin.castAdd n) (Fin.natAdd k)) using 1; ext z; rfl
  obtain ⟨ψ₀, hψ₀, hEq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr
      (isQFDefinableIn_emptyFunctionFamily_iff.mpr hSemi))
  let g : Fin (k + n) → Fin k ⊕ Fin n := Fin.addCases Sum.inl Sum.inr
  let ψ : (realExpansion Real.emptyFunctionFamily).BoundedFormula (Fin k) n :=
    (BoundedFormula.relabel g ψ₀).castLE (Nat.add_zero n).le
  refine ⟨ψ, (BoundedFormula.IsQF.relabel hψ₀ g).castLE, fun v xs ↦ ?_⟩
  have hmem : Fin.append v xs ∈ S ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hEq (Fin.append v xs)
  have hS_app : Fin.append v xs ∈ S ↔ φ.Realize v xs := by
    change φ.Realize (Fin.append v xs ∘ Fin.castAdd n) (Fin.append v xs ∘ Fin.natAdd k) ↔ _
    rw [show Fin.append v xs ∘ Fin.castAdd n = v from funext (Fin.append_left v xs),
      show Fin.append v xs ∘ Fin.natAdd k = xs from funext (Fin.append_right v xs)]
  have hrel : ψ.Realize v xs ↔ Formula.Realize ψ₀ (Fin.append v xs) := by
    dsimp only [ψ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero n), BoundedFormula.realize_relabel,
      Formula.Realize, show (Sum.elim v ((xs ∘ Fin.cast (Nat.add_zero n)) ∘ Fin.castAdd 0) ∘ g) =
        Fin.append v xs from by
          ext u; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [g] ]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  exact hS_app.symm.trans (hmem.trans hrel.symm)

/-- **Model-Completeness Base Case**: `realExpansionTheory Real.emptyFunctionFamily` is
model-complete. -/
theorem isModelComplete_realExpansionTheory_empty :
    (realExpansionTheory Real.emptyFunctionFamily).IsModelComplete :=
  isModelComplete_of_hasQuantifierElimination_realExpansionTheory
    hasQuantifierElimination_realExpansionTheory_empty

/-- **Existential-Elimination Base Case**: `Real.emptyFunctionFamily` satisfies existential
definable-set elimination. -/
theorem hasExistentialDefinableElimination_empty :
    HasExistentialDefinableElimination Real.emptyFunctionFamily :=
  hasExistentialDefinableElimination_of_hasQuantifierElimination
    hasQuantifierElimination_realExpansionTheory_empty

/-! ### 6. Sharpness Counterexamples (under standard Lean axioms) (`Real.sinFunctionFamily`) -/

private lemma isQFDefinableIn_sin_zeroLocus :
    IsQFDefinableIn Real.sinFunctionFamily {x : Fin 1 → ℝ | Real.sin (x 0) = 0} :=
  IsQFDefinableIn.eqLocus (IsTermFun.of_mem Real.sinUnaryFun_mem_sinFunctionFamily) IsTermFun.zero

/-- **Sharpness Counterexample (O-Minimality)**: expanding $\mathbb{R}$ by global $\sin$ destroys
first-order o-minimality because $\pi \mathbb{Z}$ is definable. -/
theorem not_isOMinimal_realExpansion_sin :
    ¬ (realExpansion Real.sinFunctionFamily).IsOMinimal ℝ := fun hOmin ↦
  Real.not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero
    (hOmin.isFiniteUnionOfPointsAndIntervals_of_definable₁
      (((realExpansion_isQFDefinable_iff_isQFDefinableIn (Set.univ : Set ℝ)).mpr
        isQFDefinableIn_sin_zeroLocus).definable))

/-- **Sharpness Counterexample (Non-Semialgebraicity)**: the zero locus of $\sin$ is definable in
`realExpansion Real.sinFunctionFamily` yet not in `IsQFDefinableIn Real.emptyFunctionFamily`. -/
theorem not_hasQuantifierElimination_sin_to_empty :
    ∃ S : Set (Fin 1 → ℝ),
      (Set.univ : Set ℝ).Definable (realExpansion Real.sinFunctionFamily) S ∧
        ¬ IsQFDefinableIn Real.emptyFunctionFamily S :=
  ⟨{x : Fin 1 → ℝ | Real.sin (x 0) = 0},
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (Set.univ : Set ℝ)).mpr
      isQFDefinableIn_sin_zeroLocus).definable, fun hqf ↦
    Real.not_isFiniteUnionOfPointsAndIntervals_setOf_sin_eq_zero
      (by simpa using (isQFDefinableIn_emptyFunctionFamily_iff.mp
        hqf).isFiniteUnionOfPointsAndIntervals_fin_one)⟩

private lemma isSigmaCompact_union {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ∪ t) := by
  rw [Set.union_eq_iUnion]; exact isSigmaCompact_iUnion _ fun b ↦ by cases b <;> assumption

private lemma isSigmaCompact_inter {X : Type*} [TopologicalSpace X] [T2Space X] {s t : Set X}
    (hs : IsSigmaCompact s) (ht : IsSigmaCompact t) : IsSigmaCompact (s ∩ t) := by
  rcases hs with ⟨K₁, hK₁, rfl⟩; rcases ht with ⟨K₂, hK₂, rfl⟩
  rw [show (⋃ n, K₁ n) ∩ (⋃ m, K₂ m) = ⋃ p : ℕ × ℕ, K₁ p.1 ∩ K₂ p.2 from by
    ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Prod.exists]
    exact ⟨fun ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ ↦ ⟨n, m, hn, hm⟩, fun ⟨n, m, hn, hm⟩ ↦ ⟨⟨n, hn⟩, ⟨m, hm⟩⟩⟩]
  exact isSigmaCompact_iUnion_of_isCompact _ fun p ↦ (hK₁ p.1).inter_right (hK₂ p.2).isClosed

private lemma continuous_of_isTermFun_sin {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : IsTermFun Real.sinFunctionFamily f) : Continuous f := by
  induction hf with
  | proj i => exact continuous_apply i
  | const _ => exact continuous_const
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | @apply k g hg _ _ ih =>
    match k with
    | 0 => exact hg.elim
    | 1 => rcases Set.mem_singleton_iff.mp hg with rfl; exact Real.continuous_sin.comp (ih 0)
    | _ + 2 => exact hg.elim

private lemma isSigmaCompact_and_compl_of_isQFDefinableIn_sin {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQFDefinableIn Real.sinFunctionFamily S) : IsSigmaCompact S ∧ IsSigmaCompact Sᶜ := by
  induction hS with
  | @sublevel f g hf hg =>
    refine ⟨isSigmaCompact_univ.of_isClosed_subset
      (isClosed_le (continuous_of_isTermFun_sin hf) (continuous_of_isTermFun_sin hg))
      (Set.subset_univ _), ?_⟩
    rw [show (basicSublevelSet f g)ᶜ = ⋃ k : ℕ, {x | g x + (k + 1 : ℝ)⁻¹ ≤ f x} from by
      ext x; simp only [Set.mem_compl_iff, mem_basicSublevelSet_iff, not_le, Set.mem_iUnion,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ let ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
          ⟨k, by simp only [one_div] at hk; linarith⟩,
        fun ⟨k, hk⟩ ↦ by have : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity); linarith⟩]
    exact isSigmaCompact_iUnion _ fun k ↦ isSigmaCompact_univ.of_isClosed_subset
      (isClosed_le ((continuous_of_isTermFun_sin hg).add continuous_const)
        (continuous_of_isTermFun_sin hf)) (Set.subset_univ _)
  | empty => exact ⟨isSigmaCompact_empty, by rw [Set.compl_empty]; exact isSigmaCompact_univ⟩
  | univ => exact ⟨isSigmaCompact_univ, by rw [Set.compl_univ]; exact isSigmaCompact_empty⟩
  | compl _ ih => exact ⟨ih.2, by rw [compl_compl]; exact ih.1⟩
  | union _ _ ih₁ ih₂ =>
    exact ⟨isSigmaCompact_union ih₁.1 ih₂.1,
      by rw [Set.compl_union]; exact isSigmaCompact_inter ih₁.2 ih₂.2⟩
  | inter _ _ ih₁ ih₂ =>
    exact ⟨isSigmaCompact_inter ih₁.1 ih₂.1,
      by rw [Set.compl_inter]; exact isSigmaCompact_union ih₁.2 ih₂.2⟩

private lemma isSigmaCompact_of_isExistentialDefinableIn_sin {S : Set (Fin 1 → ℝ)}
    (hS : IsExistentialDefinableIn Real.sinFunctionFamily S) :
    IsSigmaCompact {t : ℝ | ![t] ∈ S} := by
  rcases hS with ⟨m, A, hA, rfl⟩
  rw [show {t : ℝ | ![t] ∈ {x : Fin 1 → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ A}} =
      Set.image (fun z : Fin (1 + m) → ℝ ↦ z (Fin.castAdd m 0)) A from by
    ext t; simp only [Set.mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨Fin.append ![t] y, hy, Fin.append_left ![t] y 0⟩,
      fun ⟨z, hz, hzt⟩ ↦ ⟨z ∘ Fin.natAdd 1, ?_⟩⟩
    rwa [show Fin.append ![t] (z ∘ Fin.natAdd 1) = z from by
      ext u; refine Fin.addCases (fun i ↦ ?_) (fun _ ↦ ?_) u
      · fin_cases i; rw [Fin.append_left]; exact hzt.symm
      · rw [Fin.append_right]; rfl] ]
  exact (isSigmaCompact_and_compl_of_isQFDefinableIn_sin hA).1.image
    (continuous_apply (Fin.castAdd m 0))

private lemma not_isSigmaCompact_irrational : ¬ IsSigmaCompact {x : ℝ | Irrational x} := by
  rintro ⟨K, hK, hcov⟩
  have hres : (⋂ n : ℕ, (K n)ᶜ) ∈ residual ℝ := countable_iInter_mem.mpr fun n ↦
    residual_of_dense_open (hK n).isClosed.isOpen_compl <| dense_iff_inter_open.mpr
      fun U hU hUne ↦ by
        obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open hU hUne
        refine ⟨(q : ℝ), hq, fun hrK ↦ ?_⟩
        exact (show (q : ℝ) ∈ {x : ℝ | Irrational x} from hcov ▸ Set.mem_iUnion.mpr ⟨n, hrK⟩)
          ⟨q, rfl⟩
  obtain ⟨x, hx₁, hx₂⟩ :=
    (dense_of_mem_residual (Filter.inter_mem hres eventually_residual_irrational)).nonempty
  rw [← hcov, Set.mem_iUnion] at hx₂; rcases hx₂ with ⟨n, hxn⟩
  exact Set.mem_iInter.mp hx₁ n hxn

/-- **Sharpness Counterexample (Existential Elimination)**: `Real.sinFunctionFamily` fails
`HasExistentialDefinableElimination` because $\mathbb{Q}$ is existentially definable via
$\sin(\pi x) = 0$, whereas its complement (the irrationals) is not $\sigma$-compact by Baire
category and hence not existentially definable. -/
theorem not_hasExistentialDefinableElimination_sin :
    ¬ HasExistentialDefinableElimination Real.sinFunctionFamily := by
  intro hElim
  let fPi (i : Fin 3) : (Fin 3 → ℝ) → ℝ := fun z ↦ Real.sin (Real.pi * z i)
  have hfPi (i : Fin 3) : IsTermFun Real.sinFunctionFamily (fPi i) :=
    IsTermFun.apply Real.sinUnaryFun Real.sinUnaryFun_mem_sinFunctionFamily
      ![fun z ↦ Real.pi * z i] fun j ↦ by
        fin_cases j; exact (IsTermFun.const Real.pi).mul (IsTermFun.proj i)
  let A : Set (Fin (1 + 2) → ℝ) :=
    {z : Fin 3 → ℝ | fPi 1 z = 0 ∧ fPi 2 z = 0 ∧ z 2 ≠ 0 ∧ z 2 * z 0 = z 1}
  have hA_qf : IsQFDefinableIn Real.sinFunctionFamily A :=
    (((IsQFDefinableIn.eqLocus (hfPi 1) IsTermFun.zero).inter
      (IsQFDefinableIn.eqLocus (hfPi 2) IsTermFun.zero)).inter
      ((IsQFDefinableIn.eqLocus (IsTermFun.proj 2) IsTermFun.zero).compl.inter
        (IsQFDefinableIn.eqLocus ((IsTermFun.proj 2).mul (IsTermFun.proj 0))
          (IsTermFun.proj 1)))).of_eq
      (by ext z; simp only [A, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]; tauto)
  have hIrr_sig := isSigmaCompact_of_isExistentialDefinableIn_sin
    (hasExistentialDefinableElimination_iff_compl_closed.mp hElim 1 _ ⟨2, A, hA_qf, rfl⟩)
  rw [show {t : ℝ | ![t] ∈ {x : Fin 1 → ℝ | ∃ y : Fin 2 → ℝ, Fin.append x y ∈ A}ᶜ} =
      {t : ℝ | Irrational t} from by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Irrational]; refine not_congr ⟨?_, ?_⟩
    · rintro ⟨y, hsin1, hsin2, hy2_ne, hmul⟩
      obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hsin1
      obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin2
      have hy1 : Fin.append ![t] y 1 = (m : ℝ) :=
        mul_left_cancel₀ Real.pi_ne_zero (hm.symm.trans (mul_comm _ _))
      have hy2 : Fin.append ![t] y 2 = (k : ℝ) :=
        mul_left_cancel₀ Real.pi_ne_zero (hk.symm.trans (mul_comm _ _))
      refine ⟨(m : ℚ) / (k : ℚ), ?_⟩
      push_cast; rw [← hy1, ← hy2, ← hmul,
        show Fin.append ![t] y 0 = t from Fin.append_left ![t] y 0, mul_div_cancel_left₀ t hy2_ne]
    · rintro ⟨q, rfl⟩
      refine ⟨![(q.num : ℝ), (q.den : ℝ)], ?_⟩
      have h0 : Fin.append ![(q : ℝ)] ![(q.num : ℝ), (q.den : ℝ)] 0 = (q : ℝ) :=
        Fin.append_left ![(q : ℝ)] _ 0
      have h1 : Fin.append ![(q : ℝ)] ![(q.num : ℝ), (q.den : ℝ)] 1 = (q.num : ℝ) := by
        simpa using Fin.append_right ![(q : ℝ)] ![(q.num : ℝ), (q.den : ℝ)] 0
      have h2 : Fin.append ![(q : ℝ)] ![(q.num : ℝ), (q.den : ℝ)] 2 = (q.den : ℝ) := by
        simpa using Fin.append_right ![(q : ℝ)] ![(q.num : ℝ), (q.den : ℝ)] 1
      refine ⟨by simp only [fPi, h1, mul_comm Real.pi, Real.sin_int_mul_pi], ?_,
        by rw [h2]; exact Nat.cast_ne_zero.mpr q.den_nz, ?_⟩
      · simp only [fPi, h2]
        rw [show Real.pi * (q.den : ℝ) = ((q.den : ℤ) : ℝ) * Real.pi by push_cast; ring]
        exact Real.sin_int_mul_pi _
      · rw [h0, h1, h2, Rat.cast_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_nz)] ]
    at hIrr_sig
  exact not_isSigmaCompact_irrational hIrr_sig

end FirstOrder.Language

namespace Real

/-! ### 7. Geometric O-Minimal Structure Definability Bridges -/

/-- Every `FirstOrder.Language.realExpansion F`-bounded formula over `Empty` realizes a definable
set in any geometric o-minimal structure `D` containing all quantifier-free definable sets of
`realExpansion F`. -/
theorem isDefinable_of_boundedFormula_realExpansion {D : OMinimalStructure} {F : FunctionFamily}
    (hQF : ∀ {n : ℕ} {S : Set (Fin n → ℝ)},
      FirstOrder.Language.IsQFDefinableIn F S → D.IsDefinable S)
    {n : ℕ} (φ : (FirstOrder.Language.realExpansion F).BoundedFormula Empty n) :
    D.IsDefinable {x : Fin n → ℝ | φ.Realize Empty.elim x} :=
  FirstOrder.Language.of_boundedFormula_realExpansion hQF
    (fun h ↦ h.compl) (fun h₁ h₂ ↦ h₁.union h₂) (fun h ↦ h.forall_snoc) φ

/-- Every `A`-definable set in `FirstOrder.Language.realExpansion F` is definable in any geometric
o-minimal structure `D` containing all quantifier-free definable sets of `realExpansion F`. -/
theorem isDefinable_of_definable_realExpansion {D : OMinimalStructure} {F : FunctionFamily}
    (hQF : ∀ {n : ℕ} {S : Set (Fin n → ℝ)},
      FirstOrder.Language.IsQFDefinableIn F S → D.IsDefinable S)
    {A : Set ℝ} {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : A.Definable (FirstOrder.Language.realExpansion F) S) : D.IsDefinable S :=
  FirstOrder.Language.of_definable_realExpansion hQF
    (fun h ↦ h.compl) (fun h₁ h₂ ↦ h₁.union h₂) (fun h ↦ h.forall_snoc) hS

/-- If every quantifier-free definable set of `FirstOrder.Language.realExpansion F` is definable in
some geometric o-minimal structure `D`, then `realExpansion F` is first-order o-minimal on `ℝ`. -/
theorem isOMinimal_realExpansion_of_isQFDefinableIn {D : OMinimalStructure} {F : FunctionFamily}
    (hQF : ∀ {n : ℕ} {S : Set (Fin n → ℝ)},
      FirstOrder.Language.IsQFDefinableIn F S → D.IsDefinable S) :
    (FirstOrder.Language.realExpansion F).IsOMinimal ℝ :=
  FirstOrder.Language.isOMinimal_iff.mpr fun _ hs ↦ by
    simpa using (isDefinable_of_definable_realExpansion hQF
      hs).isFiniteUnionOfPointsAndIntervals_fin_one

end Real
