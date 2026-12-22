module

public import PaperLib.Analysis.CStarModelTheory.CStarUltraproduct

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Continuous First-Order Syntax, Uniform Continuity, Łoś's Theorem, and Theories of $C^*$-Algebras

This module develops continuous first-order syntax (`Type 0` de Bruijn terms, formulas, and
sentences) for unital $C^*$-algebras, uniform bounds and uniform continuity of formula evaluations
over unit balls across all unital $C^*$-algebras, Łoś's theorem for $C^*$-ultraproducts,
continuous theories and elementary equivalence, syntactic vs. semantic axiomatizability predicates,
and compactness / ultraproduct realization for continuous theories.

## Main declarations

- `CStarAlgebra.CStarTerm`, `CStarAlgebra.CStarFormula`, `CStarAlgebra.CStarSentence`: `Type 0`
  de Bruijn syntax for unital $C^*$-algebra terms, continuous formulas, and sentences.
- `CStarAlgebra.CStarTerm.eval`, `CStarAlgebra.CStarFormula.eval`,
  `CStarAlgebra.CStarFormula.sInfMany`, `CStarAlgebra.CStarSentence.eval`: evaluation of terms,
  iterated `sInf` quantifiers, formulas, and sentences.
- `CStarAlgebra.CStarTerm.bound`, `CStarAlgebra.CStarFormula.evalBound`,
  `CStarAlgebra.CStarFormula.exists_delta_eval_sub_lt`,
  `CStarAlgebra.CStarFormula.uniformContinuousOn_eval`: uniform bounds and uniform continuity.
- `CStarAlgebra.CStarFormula.tendsto_eval_cstarUltraproduct`,
  `CStarAlgebra.CStarFormula.eval_cstarUltraproduct`,
  `CStarAlgebra.CStarSentence.eval_cstarUltraproduct`: **Łoś's theorem** for $C^*$-ultraproducts.
- `CStarAlgebra.cstarTheory`, `CStarAlgebra.ElementarilyEquivalent`,
  `CStarAlgebra.CStarUltrapower.elementarilyEquivalent`,
  `CStarAlgebra.elementarilyEquivalent_of_cstarUltrapower_starAlgEquiv`: continuous theories and
  elementary equivalence.
- `CStarAlgebra.IsAxiomatizedBy`, `CStarAlgebra.IsAxiomatizableClass`,
  `CStarAlgebra.IsSemanticallyAxiomatizableClass`,
  `CStarAlgebra.IsAxiomatizableClass.isSemanticallyAxiomatizableClass`,
  `CStarAlgebra.exists_ultraproduct_elementarilyEquivalent_of_forall_eval_eq_zero`:
  axiomatizability predicates and ultraproduct theory realization.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CStarAlgebra

section Syntax

/-- A $*$-algebra term (noncommutative $*$-polynomial) in `n` de Bruijn variables. -/
inductive CStarTerm (n : ℕ) : Type
  /-- The `k`-th free variable. -/
  | var (k : Fin n) : CStarTerm n
  /-- The additive identity `0`. -/
  | zero : CStarTerm n
  /-- The multiplicative identity `1`. -/
  | one : CStarTerm n
  /-- Addition `t₁ + t₂`. -/
  | add (t₁ t₂ : CStarTerm n) : CStarTerm n
  /-- Additive inverse `-t`. -/
  | neg (t : CStarTerm n) : CStarTerm n
  /-- Multiplication `t₁ * t₂`. -/
  | mul (t₁ t₂ : CStarTerm n) : CStarTerm n
  /-- Involution `t*`. -/
  | star (t : CStarTerm n) : CStarTerm n
  /-- Complex scalar multiplication `c • t`. -/
  | smul (c : ℂ) (t : CStarTerm n) : CStarTerm n

/-- A continuous first-order formula for unital C*-algebras with `n` de Bruijn free variables,
living in `Type 0`. Quantifiers range over the closed unit ball $\{a \in A \mid \|a\| \le 1\}$ and
bind variable `0 : Fin (n + 1)` via `Fin.cons`. -/
inductive CStarFormula : ℕ → Type
  /-- Atomic norm formula $\|t(\bar{x})\|$. -/
  | norm {n : ℕ} (t : CStarTerm n) : CStarFormula n
  /-- Application of a continuous `m`-ary connective `f : (Fin m → ℝ) → ℝ`. -/
  | connective {n m : ℕ} (f : (Fin m → ℝ) → ℝ) (hf : Continuous f)
      (φ : Fin m → CStarFormula n) : CStarFormula n
  /-- Supremum quantifier $\sup_{\|a\| \le 1} \varphi(a, \bar{x})$ over the closed unit ball. -/
  | sSup {n : ℕ} (φ : CStarFormula (n + 1)) : CStarFormula n
  /-- Infimum quantifier $\inf_{\|a\| \le 1} \varphi(a, \bar{x})$ over the closed unit ball. -/
  | sInf {n : ℕ} (φ : CStarFormula (n + 1)) : CStarFormula n

/-- A continuous first-order sentence for unital C*-algebras (`CStarFormula 0`). -/
abbrev CStarSentence : Type := CStarFormula 0

end Syntax

section TermEvaluation

namespace CStarTerm

/-- Evaluate a $*$-algebra term `t : CStarTerm n` in `A` under `ρ : Fin n → A`. -/
def eval (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) : CStarTerm n → A
  | var k => ρ k
  | zero => 0
  | one => 1
  | add t₁ t₂ => t₁.eval A ρ + t₂.eval A ρ
  | neg t => -t.eval A ρ
  | mul t₁ t₂ => t₁.eval A ρ * t₂.eval A ρ
  | star t => Star.star (t.eval A ρ)
  | smul c t => c • t.eval A ρ

@[simp] lemma eval_var (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) (k : Fin n) :
    (var k).eval A ρ = ρ k := rfl

@[simp] lemma eval_zero (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) :
    (zero : CStarTerm n).eval A ρ = 0 := rfl

@[simp] lemma eval_one (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) :
    (one : CStarTerm n).eval A ρ = 1 := rfl

@[simp] lemma eval_add (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A)
    (t₁ t₂ : CStarTerm n) : (add t₁ t₂).eval A ρ = t₁.eval A ρ + t₂.eval A ρ := rfl

@[simp] lemma eval_neg (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) (t : CStarTerm n) :
    (neg t).eval A ρ = -t.eval A ρ := rfl

@[simp] lemma eval_mul (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A)
    (t₁ t₂ : CStarTerm n) : (mul t₁ t₂).eval A ρ = t₁.eval A ρ * t₂.eval A ρ := rfl

@[simp] lemma eval_star (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) (t : CStarTerm n) :
    (star t).eval A ρ = Star.star (t.eval A ρ) := rfl

@[simp] lemma eval_smul (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) (c : ℂ)
    (t : CStarTerm n) : (smul c t).eval A ρ = c • t.eval A ρ := rfl

/-- Every unital $*$-algebra homomorphism commutes with term evaluation. -/
lemma map_eval {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (Φ : A →⋆ₐ[ℂ] B)
    {n : ℕ} (ρ : Fin n → A) (t : CStarTerm n) :
    Φ (t.eval A ρ) = t.eval B (Φ ∘ ρ) := by
  induction t with
  | var _ => rfl
  | zero => exact map_zero Φ
  | one => exact map_one Φ
  | add _ _ ih₁ ih₂ => rw [eval_add, eval_add, map_add, ih₁, ih₂]
  | neg _ ih => rw [eval_neg, eval_neg, map_neg, ih]
  | mul _ _ ih₁ ih₂ => rw [eval_mul, eval_mul, map_mul, ih₁, ih₂]
  | star _ ih => rw [eval_star, eval_star, map_star, ih]
  | smul _ _ ih => rw [eval_smul, eval_smul, map_smul, ih]

/-- Every unital $*$-algebra isomorphism commutes with term evaluation. -/
lemma equiv_eval {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (Φ : A ≃⋆ₐ[ℂ] B)
    {n : ℕ} (ρ : Fin n → A) (t : CStarTerm n) :
    Φ (t.eval A ρ) = t.eval B (Φ ∘ ρ) :=
  map_eval Φ.toStarAlgHom ρ t

@[simp] lemma lp_eval_apply {I : Type*} {A : I → Type*} [∀ i, CStarAlgebra (A i)] {n : ℕ}
    (x : Fin n → CStarLpProduct A) (t : CStarTerm n) (i : I) :
    (t.eval (CStarLpProduct A) x) i = t.eval (A i) (fun k ↦ x k i) :=
  map_eval (CStarLpProduct.projStarAlgHom i) x t

lemma mk_eval {I : Type*} (ω : Ultrafilter I) {A : I → Type*} [∀ i, CStarAlgebra (A i)]
    {n : ℕ} (x : Fin n → CStarLpProduct A) (t : CStarTerm n) :
    CStarUltraproduct.mk ω (t.eval (CStarLpProduct A) x) =
      t.eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)) :=
  map_eval (CStarUltraproduct.quotientStarAlgHom ω A) x t

private lemma norm_one_le_one (A : Type*) [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  obtain (_ | _) := subsingleton_or_nontrivial A
  · simp [Subsingleton.elim (1 : A) 0]
  · exact norm_one.le

/-- Uniform norm bound on `t.eval A ρ` for unit-ball assignments `ρ : Fin n → A`. -/
noncomputable def bound {n : ℕ} : CStarTerm n → ℝ
  | var _ => 1
  | zero => 0
  | one => 1
  | add t₁ t₂ => t₁.bound + t₂.bound
  | neg t => t.bound
  | mul t₁ t₂ => t₁.bound * t₂.bound
  | star t => t.bound
  | smul c t => ‖c‖ * t.bound

lemma bound_nonneg {n : ℕ} (t : CStarTerm n) : 0 ≤ t.bound := by
  induction t <;> simp only [bound] <;> positivity

/-- For any unit-ball assignment `ρ : Fin n → A`, `‖t.eval A ρ‖ ≤ t.bound`. -/
lemma norm_eval_le_bound (A : Type*) [CStarAlgebra A] {n : ℕ} {ρ : Fin n → A}
    (hρ : ∀ k, ‖ρ k‖ ≤ 1) (t : CStarTerm n) :
    ‖t.eval A ρ‖ ≤ t.bound := by
  induction t with
  | var k => exact hρ k
  | zero => simp [bound]
  | one => exact norm_one_le_one A
  | add _ _ ih₁ ih₂ => exact (norm_add_le _ _).trans (add_le_add ih₁ ih₂)
  | neg _ ih => simpa [bound] using ih
  | mul t₁ _ ih₁ ih₂ =>
    exact (norm_mul_le _ _).trans (mul_le_mul ih₁ ih₂ (norm_nonneg _) t₁.bound_nonneg)
  | star _ ih => simpa [bound] using ih
  | smul c _ ih =>
    rw [eval_smul, bound, norm_smul]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg c)

/-- Uniform Lipschitz constant for `t.eval A` on unit-ball assignments `ρ : Fin n → A`. -/
noncomputable def lipConst {n : ℕ} : CStarTerm n → ℝ
  | var _ => 1
  | zero => 0
  | one => 0
  | add t₁ t₂ => t₁.lipConst + t₂.lipConst
  | neg t => t.lipConst
  | mul t₁ t₂ => t₁.lipConst * t₂.bound + t₁.bound * t₂.lipConst
  | star t => t.lipConst
  | smul c t => ‖c‖ * t.lipConst

lemma lipConst_nonneg {n : ℕ} (t : CStarTerm n) : 0 ≤ t.lipConst := by
  induction t with
  | mul t₁ t₂ ih₁ ih₂ =>
    exact add_nonneg (mul_nonneg ih₁ t₂.bound_nonneg) (mul_nonneg t₁.bound_nonneg ih₂)
  | _ => simp only [lipConst]; positivity

/-- Term evaluation is uniformly Lipschitz on unit-ball assignments across all unital
C*-algebras. -/
lemma norm_eval_sub_eval_le (A : Type*) [CStarAlgebra A] {n : ℕ} {ρ₁ ρ₂ : Fin n → A}
    (hρ₁ : ∀ k, ‖ρ₁ k‖ ≤ 1) (hρ₂ : ∀ k, ‖ρ₂ k‖ ≤ 1) {δ : ℝ} (hδ₀ : 0 ≤ δ)
    (hδ : ∀ k, ‖ρ₁ k - ρ₂ k‖ ≤ δ) (t : CStarTerm n) :
    ‖t.eval A ρ₁ - t.eval A ρ₂‖ ≤ t.lipConst * δ := by
  induction t with
  | var k => simpa [lipConst] using hδ k
  | zero => simp [lipConst]
  | one => simp [lipConst]
  | add t₁ t₂ ih₁ ih₂ =>
    have h : (t₁.eval A ρ₁ + t₂.eval A ρ₁) - (t₁.eval A ρ₂ + t₂.eval A ρ₂) =
        (t₁.eval A ρ₁ - t₁.eval A ρ₂) + (t₂.eval A ρ₁ - t₂.eval A ρ₂) := by abel
    rw [eval_add, eval_add, h, lipConst, add_mul]
    exact (norm_add_le _ _).trans (add_le_add ih₁ ih₂)
  | neg _ ih =>
    rw [eval_neg, eval_neg, sub_neg_eq_add, neg_add_eq_sub, ← norm_neg, neg_sub]; exact ih
  | mul t₁ t₂ ih₁ ih₂ =>
    have h : t₁.eval A ρ₁ * t₂.eval A ρ₁ - t₁.eval A ρ₂ * t₂.eval A ρ₂ =
        (t₁.eval A ρ₁ - t₁.eval A ρ₂) * t₂.eval A ρ₁ +
          t₁.eval A ρ₂ * (t₂.eval A ρ₁ - t₂.eval A ρ₂) := by noncomm_ring
    rw [eval_mul, eval_mul, h, lipConst, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h1 := mul_le_mul ih₁ (t₂.norm_eval_le_bound A hρ₁) (norm_nonneg _)
        (mul_nonneg t₁.lipConst_nonneg hδ₀)
      exact (norm_mul_le _ _).trans (by linarith)
    · have h2 := mul_le_mul (t₁.norm_eval_le_bound A hρ₂) ih₂ (norm_nonneg _) t₁.bound_nonneg
      exact (norm_mul_le _ _).trans (by linarith)
  | star _ ih => rw [eval_star, eval_star, ← star_sub, norm_star]; exact ih
  | smul c _ ih =>
    rw [eval_smul, eval_smul, ← smul_sub, norm_smul, lipConst, mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (norm_nonneg c)

end CStarTerm

end TermEvaluation

section FormulaEvaluation

namespace CStarFormula

/-- Evaluate a continuous logic formula `φ : CStarFormula n` in `A` under `ρ : Fin n → A`. -/
noncomputable def eval (A : Type*) [CStarAlgebra A] :
    ∀ {n : ℕ}, (Fin n → A) → CStarFormula n → ℝ
  | _, ρ, norm t => ‖t.eval A ρ‖
  | _, ρ, connective f _ φ => f (fun i ↦ (φ i).eval A ρ)
  | _, ρ, sSup φ => SupSet.sSup ((fun a : A ↦ φ.eval A (Fin.cons a ρ)) '' { a : A | ‖a‖ ≤ 1 })
  | _, ρ, sInf φ => InfSet.sInf ((fun a : A ↦ φ.eval A (Fin.cons a ρ)) '' { a : A | ‖a‖ ≤ 1 })

@[simp] lemma eval_norm (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A) (t : CStarTerm n) :
    (norm t).eval A ρ = ‖t.eval A ρ‖ := rfl

@[simp] lemma eval_connective (A : Type*) [CStarAlgebra A] {n m : ℕ} (ρ : Fin n → A)
    (f : (Fin m → ℝ) → ℝ) (hf : Continuous f) (φ : Fin m → CStarFormula n) :
    (connective f hf φ).eval A ρ = f (fun i ↦ (φ i).eval A ρ) := rfl

@[simp] lemma eval_sSup (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A)
    (φ : CStarFormula (n + 1)) :
    (sSup φ).eval A ρ =
      SupSet.sSup ((fun a : A ↦ φ.eval A (Fin.cons a ρ)) '' { a : A | ‖a‖ ≤ 1 }) := rfl

@[simp] lemma eval_sInf (A : Type*) [CStarAlgebra A] {n : ℕ} (ρ : Fin n → A)
    (φ : CStarFormula (n + 1)) :
    (sInf φ).eval A ρ =
      InfSet.sInf ((fun a : A ↦ φ.eval A (Fin.cons a ρ)) '' { a : A | ‖a‖ ≤ 1 }) := rfl

/-- The closed unit ball $\{a \in A \mid \|a\| \le 1\}$ of any unital C*-algebra is nonempty. -/
lemma unitBall_nonempty (A : Type*) [CStarAlgebra A] :
    ({ a : A | ‖a‖ ≤ 1 } : Set A).Nonempty := ⟨0, by simp⟩

/-- The image of the closed unit ball under any real-valued function is nonempty. -/
lemma image_unitBall_nonempty (A : Type*) [CStarAlgebra A] (g : A → ℝ) :
    (g '' { a : A | ‖a‖ ≤ 1 }).Nonempty := (unitBall_nonempty A).image g

lemma norm_finCons_le {A : Type*} [CStarAlgebra A] {n : ℕ} {ρ : Fin n → A}
    (hρ : ∀ k, ‖ρ k‖ ≤ 1) {a : A} (ha : ‖a‖ ≤ 1) :
    ∀ k : Fin (n + 1), ‖(Fin.cons a ρ : Fin (n + 1) → A) k‖ ≤ 1 := by
  intro k; refine Fin.cases ?_ ?_ k <;> simp [ha, hρ]

/-- Uniform upper bound on `|φ.eval A ρ|` over all unital C*-algebras `A` and unit-ball
assignments `ρ`, computed on connectives via compactness of the product box. -/
noncomputable def evalBound : ∀ {n : ℕ}, CStarFormula n → ℝ
  | _, norm t => t.bound
  | _, connective f _ φ =>
    max (SupSet.sSup ((fun x ↦ |f x|) ''
      Set.pi Set.univ (fun i ↦ Set.Icc (-(φ i).evalBound) (φ i).evalBound))) 0
  | _, sSup φ => φ.evalBound
  | _, sInf φ => φ.evalBound

lemma evalBound_nonneg {n : ℕ} (φ : CStarFormula n) : 0 ≤ φ.evalBound := by
  induction φ with
  | norm t => exact t.bound_nonneg
  | connective _ _ _ => exact le_max_right _ 0
  | sSup _ ih => exact ih
  | sInf _ ih => exact ih

private lemma abs_sSup_image_le {A : Type*} [CStarAlgebra A] {g : A → ℝ} {C : ℝ}
    (hg : ∀ a : A, ‖a‖ ≤ 1 → |g a| ≤ C) :
    |SupSet.sSup (g '' { a : A | ‖a‖ ≤ 1 })| ≤ C := by
  have hne := image_unitBall_nonempty A g
  have hbdd : BddAbove (g '' { a : A | ‖a‖ ≤ 1 }) :=
    ⟨C, by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hg a ha)).2⟩
  rw [abs_le]
  refine ⟨?_, csSup_le hne fun _ ⟨a, ha, h⟩ ↦ h ▸ (abs_le.mp (hg a ha)).2⟩
  obtain ⟨_, a, ha, rfl⟩ := hne
  exact (abs_le.mp (hg a ha)).1.trans (le_csSup hbdd (Set.mem_image_of_mem _ ha))

private lemma abs_sInf_image_le {A : Type*} [CStarAlgebra A] {g : A → ℝ} {C : ℝ}
    (hg : ∀ a : A, ‖a‖ ≤ 1 → |g a| ≤ C) :
    |InfSet.sInf (g '' { a : A | ‖a‖ ≤ 1 })| ≤ C := by
  have hne := image_unitBall_nonempty A g
  have hbdd : BddBelow (g '' { a : A | ‖a‖ ≤ 1 }) :=
    ⟨-C, by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (hg a ha)).1⟩
  rw [abs_le]
  refine ⟨le_csInf hne fun _ ⟨a, ha, h⟩ ↦ h ▸ (abs_le.mp (hg a ha)).1, ?_⟩
  obtain ⟨_, a, ha, rfl⟩ := hne
  exact (csInf_le hbdd (Set.mem_image_of_mem _ ha)).trans (abs_le.mp (hg a ha)).2

/-- For every unital C*-algebra `A` and unit-ball assignment `ρ`, `|φ.eval A ρ| ≤ φ.evalBound`. -/
theorem abs_eval_le_evalBound (A : Type*) [CStarAlgebra A] {n : ℕ} (φ : CStarFormula n)
    {ρ : Fin n → A} (hρ : ∀ k, ‖ρ k‖ ≤ 1) :
    |φ.eval A ρ| ≤ φ.evalBound := by
  induction φ with
  | norm t =>
    rw [eval_norm, evalBound, abs_of_nonneg (norm_nonneg _)]
    exact t.norm_eval_le_bound A hρ
  | connective f hf φ ih =>
    rw [eval_connective, evalBound]
    let K : Set (Fin _ → ℝ) :=
      Set.pi Set.univ fun i ↦ Set.Icc (-(φ i).evalBound) (φ i).evalBound
    have hbdd : BddAbove ((fun x ↦ |f x|) '' K) :=
      ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (continuous_abs.comp hf)).bddAbove
    have hmem : (fun i ↦ (φ i).eval A ρ) ∈ K := fun i _ ↦ abs_le.mp (ih i hρ)
    exact (le_csSup hbdd (Set.mem_image_of_mem _ hmem)).trans (le_max_left _ 0)
  | sSup _ ih => exact abs_sSup_image_le fun _ ha ↦ ih (norm_finCons_le hρ ha)
  | sInf _ ih => exact abs_sInf_image_le fun _ ha ↦ ih (norm_finCons_le hρ ha)

/-- For any unit-ball assignment `ρ`, `{φ.eval A (Fin.cons a ρ) | ‖a‖ ≤ 1}` is bounded above. -/
lemma bddAbove_image_unitBall (A : Type*) [CStarAlgebra A] {n : ℕ}
    (φ : CStarFormula (n + 1)) {ρ : Fin n → A} (hρ : ∀ k, ‖ρ k‖ ≤ 1) :
    BddAbove ((fun a : A ↦ φ.eval A (Fin.cons a ρ)) '' { a : A | ‖a‖ ≤ 1 }) :=
  ⟨φ.evalBound, by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (φ.abs_eval_le_evalBound A
    (norm_finCons_le hρ ha))).2⟩

/-- For any unit-ball assignment `ρ`, `{φ.eval A (Fin.cons a ρ) | ‖a‖ ≤ 1}` is bounded below. -/
lemma bddBelow_image_unitBall (A : Type*) [CStarAlgebra A] {n : ℕ}
    (φ : CStarFormula (n + 1)) {ρ : Fin n → A} (hρ : ∀ k, ‖ρ k‖ ≤ 1) :
    BddBelow ((fun a : A ↦ φ.eval A (Fin.cons a ρ)) '' { a : A | ‖a‖ ≤ 1 }) :=
  ⟨-φ.evalBound, by rintro _ ⟨a, ha, rfl⟩; exact (abs_le.mp (φ.abs_eval_le_evalBound A
    (norm_finCons_le hρ ha))).1⟩

private lemma sSup_image_sub_le {A : Type*} [CStarAlgebra A] {g₁ g₂ : A → ℝ} {η : ℝ}
    (h₂ : BddAbove (g₂ '' { a : A | ‖a‖ ≤ 1 })) (h : ∀ a : A, ‖a‖ ≤ 1 → g₁ a - g₂ a ≤ η) :
    SupSet.sSup (g₁ '' { a : A | ‖a‖ ≤ 1 }) - SupSet.sSup (g₂ '' { a : A | ‖a‖ ≤ 1 }) ≤ η := by
  have hle : SupSet.sSup (g₁ '' { a : A | ‖a‖ ≤ 1 }) ≤
      SupSet.sSup (g₂ '' { a : A | ‖a‖ ≤ 1 }) + η :=
    csSup_le (image_unitBall_nonempty A g₁) fun _ ⟨a, ha, heq⟩ ↦ by
      rw [← heq]; linarith [h a ha, le_csSup h₂ (Set.mem_image_of_mem g₂ ha)]
  linarith

private lemma sInf_image_sub_le {A : Type*} [CStarAlgebra A] {g₁ g₂ : A → ℝ} {η : ℝ}
    (h₁ : BddBelow (g₁ '' { a : A | ‖a‖ ≤ 1 })) (h : ∀ a : A, ‖a‖ ≤ 1 → g₁ a - g₂ a ≤ η) :
    InfSet.sInf (g₁ '' { a : A | ‖a‖ ≤ 1 }) - InfSet.sInf (g₂ '' { a : A | ‖a‖ ≤ 1 }) ≤ η := by
  have hle : InfSet.sInf (g₁ '' { a : A | ‖a‖ ≤ 1 }) - η ≤
      InfSet.sInf (g₂ '' { a : A | ‖a‖ ≤ 1 }) :=
    le_csInf (image_unitBall_nonempty A g₂) fun _ ⟨a, ha, heq⟩ ↦ by
      rw [← heq]; linarith [h a ha, csInf_le h₁ (Set.mem_image_of_mem g₁ ha)]
  linarith

/-- **Uniform Continuity of Continuous Logic Formulas (strict form)**: for every formula
`φ : CStarFormula n` and `ε > 0`, there exists `δ > 0` independent of `A : Type u` such that
unit-ball assignments within `δ` evaluate `φ` strictly within `ε`. -/
theorem exists_delta_eval_sub_lt.{u} {n : ℕ} (φ : CStarFormula n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (A : Type u) [CStarAlgebra A] {ρ₁ ρ₂ : Fin n → A},
      (∀ k, ‖ρ₁ k‖ ≤ 1) → (∀ k, ‖ρ₂ k‖ ≤ 1) →
      (∀ k, ‖ρ₁ k - ρ₂ k‖ < δ) → |φ.eval A ρ₁ - φ.eval A ρ₂| < ε := by
  induction φ generalizing ε with
  | norm t =>
    have hden : 0 < t.lipConst + 1 := add_pos_of_nonneg_of_pos t.lipConst_nonneg zero_lt_one
    have hδ : 0 < ε / (t.lipConst + 1) := div_pos hε hden
    refine ⟨ε / (t.lipConst + 1), hδ, fun A _ ρ₁ ρ₂ hρ₁ hρ₂ hclose ↦ ?_⟩
    have hnorm := t.norm_eval_sub_eval_le A hρ₁ hρ₂ hδ.le fun k ↦ (hclose k).le
    have hlt : t.lipConst * (ε / (t.lipConst + 1)) < ε := by
      have h1 := mul_lt_mul_of_pos_right (lt_add_one t.lipConst) hδ
      rwa [mul_div_cancel₀ _ hden.ne'] at h1
    exact (abs_norm_sub_norm_le _ _).trans_lt (hnorm.trans_lt hlt)
  | @connective n m f hf φ ih =>
    by_cases hm : m = 0
    · subst hm
      refine ⟨1, zero_lt_one, fun A _ ρ₁ ρ₂ _ _ _ ↦ ?_⟩
      have h_eq : (fun i : Fin 0 ↦ (φ i).eval A ρ₁) = fun i : Fin 0 ↦ (φ i).eval A ρ₂ :=
        Subsingleton.elim _ _
      simp [h_eq, hε]
    · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
      let K : Set (Fin m → ℝ) :=
        Set.pi Set.univ fun i ↦ Set.Icc (-(φ i).evalBound) (φ i).evalBound
      have huc : UniformContinuousOn f K :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous hf.continuousOn
      obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      choose δ_i hδ_pos hδ_spec using fun i : Fin m ↦ ih i hη
      let δ : ℝ := Finset.univ.inf' hne δ_i
      refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hδ_pos i, fun A _ ρ₁ ρ₂ hρ₁ hρ₂ hclose ↦ ?_⟩
      rw [eval_connective, eval_connective, ← Real.dist_eq]
      refine hη_spec _ (fun i _ ↦ abs_le.mp ((φ i).abs_eval_le_evalBound A hρ₁))
        _ (fun i _ ↦ abs_le.mp ((φ i).abs_eval_le_evalBound A hρ₂)) ?_
      rw [dist_pi_lt_iff hη]
      intro i
      rw [Real.dist_eq]
      exact hδ_spec i A hρ₁ hρ₂ fun k ↦ (hclose k).trans_le (Finset.inf'_le δ_i (Finset.mem_univ i))
  | sSup φ ih =>
    obtain ⟨δ, hδ, hspec⟩ := ih (half_pos hε)
    refine ⟨δ, hδ, fun A _ ρ₁ ρ₂ hρ₁ hρ₂ hclose ↦ ?_⟩
    have hpt : ∀ a : A, ‖a‖ ≤ 1 →
        |φ.eval A (Fin.cons a ρ₁) - φ.eval A (Fin.cons a ρ₂)| ≤ ε / 2 := fun a ha ↦
      (hspec A (norm_finCons_le hρ₁ ha) (norm_finCons_le hρ₂ ha)
        (Fin.cases (by simpa using hδ) hclose)).le
    have habs : |(sSup φ).eval A ρ₁ - (sSup φ).eval A ρ₂| ≤ ε / 2 := abs_sub_le_iff.mpr
      ⟨sSup_image_sub_le (φ.bddAbove_image_unitBall A hρ₂)
          fun a ha ↦ (abs_sub_le_iff.mp (hpt a ha)).1,
       sSup_image_sub_le (φ.bddAbove_image_unitBall A hρ₁)
          fun a ha ↦ (abs_sub_le_iff.mp (hpt a ha)).2⟩
    exact habs.trans_lt (half_lt_self hε)
  | sInf φ ih =>
    obtain ⟨δ, hδ, hspec⟩ := ih (half_pos hε)
    refine ⟨δ, hδ, fun A _ ρ₁ ρ₂ hρ₁ hρ₂ hclose ↦ ?_⟩
    have hpt : ∀ a : A, ‖a‖ ≤ 1 →
        |φ.eval A (Fin.cons a ρ₁) - φ.eval A (Fin.cons a ρ₂)| ≤ ε / 2 := fun a ha ↦
      (hspec A (norm_finCons_le hρ₁ ha) (norm_finCons_le hρ₂ ha)
        (Fin.cases (by simpa using hδ) hclose)).le
    have habs : |(sInf φ).eval A ρ₁ - (sInf φ).eval A ρ₂| ≤ ε / 2 := abs_sub_le_iff.mpr
      ⟨sInf_image_sub_le (φ.bddBelow_image_unitBall A hρ₁)
          fun a ha ↦ (abs_sub_le_iff.mp (hpt a ha)).1,
       sInf_image_sub_le (φ.bddBelow_image_unitBall A hρ₂)
          fun a ha ↦ (abs_sub_le_iff.mp (hpt a ha)).2⟩
    exact habs.trans_lt (half_lt_self hε)

/-- **Uniform Continuity of Continuous Logic Formulas (non-strict form)**: for every formula `φ`
and `ε > 0`, there exists `δ > 0` independent of `A : Type u` such that unit-ball assignments
within `δ` evaluate `φ` within `ε`. -/
theorem exists_delta_eval_sub_le.{u} {n : ℕ} (φ : CStarFormula n) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (A : Type u) [CStarAlgebra A] {ρ₁ ρ₂ : Fin n → A},
      (∀ k, ‖ρ₁ k‖ ≤ 1) → (∀ k, ‖ρ₂ k‖ ≤ 1) →
      (∀ k, ‖ρ₁ k - ρ₂ k‖ < δ) → |φ.eval A ρ₁ - φ.eval A ρ₂| ≤ ε := by
  obtain ⟨δ, hδ, hspec⟩ := φ.exists_delta_eval_sub_lt.{u} hε
  exact ⟨δ, hδ, fun A _ _ _ hρ₁ hρ₂ hclose ↦ (hspec A hρ₁ hρ₂ hclose).le⟩

/-- For any fixed unital C*-algebra `A`, formula evaluation is uniformly continuous on the closed
unit ball `{ρ : Fin n → A | ∀ k, ‖ρ k‖ ≤ 1}`. -/
theorem uniformContinuousOn_eval (A : Type*) [CStarAlgebra A] {n : ℕ} (φ : CStarFormula n) :
    UniformContinuousOn (fun ρ : Fin n → A ↦ φ.eval A ρ) { ρ : Fin n → A | ∀ k, ‖ρ k‖ ≤ 1 } := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hspec⟩ := φ.exists_delta_eval_sub_lt hε
  refine ⟨δ, hδ, fun ρ₁ hρ₁ ρ₂ hρ₂ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  refine hspec A hρ₁ hρ₂ fun k ↦ ?_
  rw [← dist_eq_norm]
  exact (dist_le_pi_dist ρ₁ ρ₂ k).trans_lt hdist

private lemma image_unitBall_eq_of_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (Φ : A ≃⋆ₐ[ℂ] B) {n : ℕ} {φ : CStarFormula (n + 1)} {ρ : Fin n → A}
    (ih : ∀ ρ' : Fin (n + 1) → A, φ.eval B (Φ ∘ ρ') = φ.eval A ρ') :
    (fun b : B ↦ φ.eval B (Fin.cons b (Φ ∘ ρ))) '' { b : B | ‖b‖ ≤ 1 } =
      (fun a : A ↦ φ.eval A (Fin.cons a ρ)) '' { a : A | ‖a‖ ≤ 1 } := by
  ext r; simp only [Set.mem_image, Set.mem_ofPred]
  constructor
  · rintro ⟨b, hb, rfl⟩
    refine ⟨Φ.symm b, by rwa [StarAlgEquiv.norm_map], ?_⟩
    have h : (Φ ∘ Fin.cons (Φ.symm b) ρ) = Fin.cons b (Φ ∘ ρ) := by
      ext k; refine Fin.cases ?_ (fun _ ↦ rfl) k; simp
    rw [← ih (Fin.cons (Φ.symm b) ρ), h]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨Φ a, by rwa [StarAlgEquiv.norm_map], ?_⟩
    have h : Fin.cons (Φ a) (Φ ∘ ρ) = Φ ∘ Fin.cons a ρ := by
      ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
    rw [h, ih (Fin.cons a ρ)]

/-- Every unital $*$-algebra isomorphism preserves the evaluation of continuous logic formulas. -/
theorem eval_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (Φ : A ≃⋆ₐ[ℂ] B)
    {n : ℕ} (φ : CStarFormula n) (ρ : Fin n → A) :
    φ.eval B (Φ ∘ ρ) = φ.eval A ρ := by
  induction φ with
  | norm t => simp only [eval_norm, ← t.equiv_eval Φ ρ, StarAlgEquiv.norm_map]
  | connective _ _ _ ih => simp only [eval_connective, ih]
  | sSup _ ih => rw [eval_sSup, eval_sSup, image_unitBall_eq_of_starAlgEquiv Φ ih]
  | sInf _ ih => rw [eval_sInf, eval_sInf, image_unitBall_eq_of_starAlgEquiv Φ ih]

/-- Apply `k` iterated unit-ball `sInf` quantifiers to `φ : CStarFormula (n + k)`. -/
def sInfMany {n : ℕ} : ∀ (k : ℕ), CStarFormula (n + k) → CStarFormula n
  | 0, φ => φ
  | k + 1, φ => sInfMany k (.sInf φ)

@[simp] lemma sInfMany_zero {n : ℕ} (φ : CStarFormula n) : sInfMany 0 φ = φ := rfl

@[simp] lemma sInfMany_succ {n k : ℕ} (φ : CStarFormula (n + (k + 1))) :
    sInfMany (k + 1) φ = sInfMany k (.sInf φ) := rfl

/-- Prepend `z : Fin k → α` ahead of `ρ : Fin n → α` as a `Fin (n + k) → α` tuple. -/
def prependFin {α : Type*} {n : ℕ} :
    ∀ {k : ℕ}, (Fin k → α) → (Fin n → α) → Fin (n + k) → α
  | 0, _, ρ => ρ
  | _ + 1, z, ρ => Fin.cons (z 0) (prependFin (z ∘ Fin.succ) ρ)

/-- Index embedding of the `k` quantified variables bound by `sInfMany`. -/
def idxBound {n : ℕ} : ∀ {k : ℕ}, Fin k → Fin (n + k)
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases 0 (Fin.succ ∘ idxBound) i

/-- Index embedding of the `n` free variables left unbound by `sInfMany`. -/
def idxFree {n : ℕ} : ∀ {k : ℕ}, Fin n → Fin (n + k)
  | 0 => _root_.id
  | _ + 1 => Fin.succ ∘ idxFree

lemma prependFin_cons {α : Type*} {n k : ℕ} (a : α) (z : Fin k → α) (ρ : Fin n → α) :
    prependFin (Fin.cons a z) ρ = Fin.cons a (prependFin z ρ) := by
  dsimp only [prependFin]; congr 1

lemma prependFin_comp_idxBound {α : Type*} {n k : ℕ} (z : Fin k → α) (ρ : Fin n → α) :
    prependFin z ρ ∘ idxBound = z := by
  induction k with
  | zero => ext i; exact i.elim0
  | succ _ ih => ext i; exact Fin.cases rfl (fun j ↦ congr_fun (ih (z ∘ Fin.succ)) j) i

lemma prependFin_comp_idxFree {α : Type*} {n k : ℕ} (z : Fin k → α) (ρ : Fin n → α) :
    prependFin z ρ ∘ idxFree = ρ := by
  induction k with
  | zero => rfl
  | succ _ ih => exact ih (z ∘ Fin.succ)

lemma prependFin_elim0_apply {α : Type*} :
    ∀ {k : ℕ} (z : Fin k → α) (i : Fin (0 + k)),
      prependFin z Fin.elim0 i = z (Fin.cast (Nat.zero_add k) i)
  | 0, _, i => i.elim0
  | _ + 1, z, i => by
    refine Fin.cases rfl (fun j ↦ ?_) i
    exact prependFin_elim0_apply (z ∘ Fin.succ) j

lemma norm_prependFin_le {A : Type*} [CStarAlgebra A] {n k : ℕ}
    {z : Fin k → A} (hz : ∀ i, ‖z i‖ ≤ 1) {ρ : Fin n → A} (hρ : ∀ j, ‖ρ j‖ ≤ 1) :
    ∀ i : Fin (n + k), ‖prependFin z ρ i‖ ≤ 1 := by
  induction k with
  | zero => exact hρ
  | succ _ ih => exact norm_finCons_le (ih (fun i ↦ hz i.succ)) (hz 0)

/-- Upper bound on `(sInfMany k φ).eval A ρ` witnessed by a unit-ball tuple `z`. -/
lemma sInfMany_eval_le {A : Type*} [CStarAlgebra A] {n : ℕ} :
    ∀ {k : ℕ} (φ : CStarFormula (n + k)) {ρ : Fin n → A}, (∀ j, ‖ρ j‖ ≤ 1) →
      ∀ {z : Fin k → A}, (∀ i, ‖z i‖ ≤ 1) →
        (sInfMany k φ).eval A ρ ≤ φ.eval A (prependFin z ρ)
  | 0, _, _, _, _, _ => le_rfl
  | k + 1, φ, _, hρ, z, hz => by
    have hz' : ∀ i : Fin k, ‖(z ∘ Fin.succ) i‖ ≤ 1 := fun i ↦ hz i.succ
    exact (sInfMany_eval_le (k := k) (.sInf φ) hρ hz').trans <|
      csInf_le (φ.bddBelow_image_unitBall A (norm_prependFin_le hz' hρ)) ⟨z 0, hz 0, rfl⟩

/-- Lower bound on `(sInfMany k φ).eval A ρ` from a uniform lower bound over unit-ball tuples. -/
lemma le_sInfMany_eval {A : Type*} [CStarAlgebra A] {n : ℕ} :
    ∀ {k : ℕ} (φ : CStarFormula (n + k)) {ρ : Fin n → A} {C : ℝ},
      (∀ z : Fin k → A, (∀ i, ‖z i‖ ≤ 1) → C ≤ φ.eval A (prependFin z ρ)) →
      C ≤ (sInfMany k φ).eval A ρ
  | 0, φ, _, _, hC => by
    rw [sInfMany_zero]; exact hC Fin.elim0 fun i ↦ i.elim0
  | k + 1, φ, _, _, hC => by
    rw [sInfMany_succ]
    refine le_sInfMany_eval (.sInf φ) fun z' hz' ↦ ?_
    rw [eval_sInf]
    refine le_csInf (image_unitBall_nonempty A _) ?_
    rintro _ ⟨a, ha, rfl⟩; dsimp only
    rw [← prependFin_cons]
    exact hC (Fin.cons a z') (norm_finCons_le hz' ha)

/-- Extracting an approximate unit-ball witness from `(sInfMany k φ).eval A ρ < c`. -/
lemma exists_lt_of_sInfMany_eval_lt {A : Type*} [CStarAlgebra A] {n : ℕ} :
    ∀ {k : ℕ} (φ : CStarFormula (n + k)) {ρ : Fin n → A} {c : ℝ},
      (sInfMany k φ).eval A ρ < c →
        ∃ z : Fin k → A, (∀ i, ‖z i‖ ≤ 1) ∧ φ.eval A (prependFin z ρ) < c
  | 0, _, _, _, hlt => ⟨Fin.elim0, fun i ↦ i.elim0, hlt⟩
  | k + 1, φ, _, _, hlt => by
    obtain ⟨z', hz', hlt'⟩ := exists_lt_of_sInfMany_eval_lt (k := k) (.sInf φ) hlt
    obtain ⟨_, ⟨a, ha, rfl⟩, hlt''⟩ :=
      exists_lt_of_csInf_lt (image_unitBall_nonempty A _) hlt'
    exact ⟨Fin.cons a z', norm_finCons_le hz' ha, by rwa [prependFin_cons]⟩

end CStarFormula

namespace CStarSentence

/-- Evaluate a continuous sentence `σ : CStarSentence` in a unital C*-algebra `A`. -/
noncomputable def eval (A : Type*) [CStarAlgebra A] (σ : CStarSentence) : ℝ :=
  CStarFormula.eval A Fin.elim0 σ

lemma eval_def (A : Type*) [CStarAlgebra A] (σ : CStarSentence) :
    σ.eval A = CStarFormula.eval A Fin.elim0 σ := rfl

/-- Every unital $*$-algebra isomorphism preserves the evaluation of continuous sentences. -/
theorem eval_starAlgEquiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] (Φ : A ≃⋆ₐ[ℂ] B)
    (σ : CStarSentence) : σ.eval B = σ.eval A := by
  have h : (Φ ∘ Fin.elim0) = Fin.elim0 := Subsingleton.elim _ _
  simpa only [eval, h] using CStarFormula.eval_starAlgEquiv Φ σ Fin.elim0

end CStarSentence

end FormulaEvaluation

section LosTheorem

open CStarFormula

section Helpers

variable {I : Type*} (ω : Ultrafilter I) (A : I → Type*) [∀ i, CStarAlgebra (A i)]

private lemma tendsto_limUnder_eval {n : ℕ} (φ : CStarFormula n)
    (x : Fin n → CStarLpProduct A) (hx : ∀ k i, ‖x k i‖ ≤ 1) :
    Tendsto (fun i ↦ φ.eval (A i) (fun k ↦ x k i)) (ω : Filter I)
      (𝓝 (limUnder (ω : Filter I) (fun i ↦ φ.eval (A i) (fun k ↦ x k i)))) := by
  have hmem : ∀ᶠ i in (ω : Filter I),
      φ.eval (A i) (fun k ↦ x k i) ∈ Set.Icc (-φ.evalBound) φ.evalBound :=
    Eventually.of_forall fun i ↦ abs_le.mp (φ.abs_eval_le_evalBound (A i) fun k ↦ hx k i)
  obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (ω.map _) hmem
  exact tendsto_nhds_limUnder ⟨y, hy⟩

private lemma norm_mk_le_one {n : ℕ} (x : Fin n → CStarLpProduct A)
    (hx : ∀ k i, ‖x k i‖ ≤ 1) (k : Fin n) : ‖CStarUltraproduct.mk ω (x k)‖ ≤ 1 := by
  rw [CStarUltraproduct.norm_mk]
  exact (ultralimitNorm_le_norm ω (x k)).trans
    (CStarLpProduct.norm_le_of_forall_le zero_le_one (hx k))

private lemma finCons_mk {n : ℕ} (y : CStarLpProduct A) (x : Fin n → CStarLpProduct A) :
    Fin.cons (CStarUltraproduct.mk ω y) (fun k ↦ CStarUltraproduct.mk ω (x k)) =
      fun k ↦ CStarUltraproduct.mk ω ((Fin.cons y x : Fin (n + 1) → CStarLpProduct A) k) := by
  ext k; exact Fin.cases rfl (fun _ ↦ rfl) k

private lemma finCons_coord {n : ℕ} (y : CStarLpProduct A) (x : Fin n → CStarLpProduct A) (i : I) :
    (fun k ↦ (Fin.cons y x : Fin (n + 1) → CStarLpProduct A) k i) =
      Fin.cons (y i) (fun k ↦ x k i) := by
  ext k; exact Fin.cases rfl (fun _ ↦ rfl) k

private lemma eval_sSup_le_limUnder {n : ℕ} (φ : CStarFormula (n + 1))
    (x : Fin n → CStarLpProduct A) (hx : ∀ k i, ‖x k i‖ ≤ 1)
    (ih : ∀ (x' : Fin (n + 1) → CStarLpProduct A), (∀ k i, ‖x' k i‖ ≤ 1) →
      Tendsto (fun i ↦ φ.eval (A i) (fun k ↦ x' k i)) (ω : Filter I)
        (𝓝 (φ.eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x' k))))) :
    (sSup φ).eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)) ≤
      limUnder (ω : Filter I) (fun i ↦ (sSup φ).eval (A i) (fun k ↦ x k i)) := by
  refine csSup_le (image_unitBall_nonempty (CStarUltraproduct ω A) _) ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨y, rfl, hy⟩ := CStarUltraproduct.exists_rep_norm_le_one hq
  dsimp only
  rw [finCons_mk]
  have hyx : ∀ k i, ‖(Fin.cons y x : Fin (n + 1) → CStarLpProduct A) k i‖ ≤ 1 :=
    fun k i ↦ Fin.cases (by simpa using hy i) (fun j ↦ by simpa using hx j i) k
  refine le_of_tendsto_of_tendsto (ih (Fin.cons y x) hyx)
    (tendsto_limUnder_eval ω A (sSup φ) x hx) (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  rw [finCons_coord]
  exact le_csSup (φ.bddAbove_image_unitBall (A i) fun k ↦ hx k i) (Set.mem_image_of_mem _ (hy i))

private lemma limUnder_le_eval_sSup {n : ℕ} (φ : CStarFormula (n + 1))
    (x : Fin n → CStarLpProduct A) (hx : ∀ k i, ‖x k i‖ ≤ 1)
    (ih : ∀ (x' : Fin (n + 1) → CStarLpProduct A), (∀ k i, ‖x' k i‖ ≤ 1) →
      Tendsto (fun i ↦ φ.eval (A i) (fun k ↦ x' k i)) (ω : Filter I)
        (𝓝 (φ.eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x' k))))) :
    limUnder (ω : Filter I) (fun i ↦ (sSup φ).eval (A i) (fun k ↦ x k i)) ≤
      (sSup φ).eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_ex : ∀ i : I, ∃ a : A i, ‖a‖ ≤ 1 ∧
      (sSup φ).eval (A i) (fun k ↦ x k i) - ε ≤ φ.eval (A i) (Fin.cons a (fun k ↦ x k i)) :=
    fun i ↦ by
      obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (image_unitBall_nonempty (A i) _) (sub_lt_self _ hε)
      exact ⟨a, ha, hlt.le⟩
  choose a ha_norm ha_le using h_ex
  let y : CStarLpProduct A := CStarLpProduct.ofFun a ⟨1, ha_norm⟩
  have hy_norm : ‖CStarUltraproduct.mk ω y‖ ≤ 1 := by
    rw [CStarUltraproduct.norm_mk]
    exact (ultralimitNorm_le_norm ω y).trans
      (CStarLpProduct.norm_le_of_forall_le zero_le_one ha_norm)
  have hyx : ∀ k i, ‖(Fin.cons y x : Fin (n + 1) → CStarLpProduct A) k i‖ ≤ 1 :=
    fun k i ↦ Fin.cases (by simpa [y] using ha_norm i) (fun j ↦ by simpa using hx j i) k
  have h1 : limUnder (ω : Filter I) (fun i ↦ (sSup φ).eval (A i) (fun k ↦ x k i)) - ε ≤
      φ.eval (CStarUltraproduct ω A)
        (Fin.cons (CStarUltraproduct.mk ω y) (fun k ↦ CStarUltraproduct.mk ω (x k))) := by
    rw [finCons_mk]
    refine le_of_tendsto_of_tendsto
      ((tendsto_limUnder_eval ω A (sSup φ) x hx).sub tendsto_const_nhds) (ih (Fin.cons y x) hyx)
      (Eventually.of_forall fun i ↦ ?_)
    dsimp only
    rw [finCons_coord]
    exact ha_le i
  have h2 : φ.eval (CStarUltraproduct ω A)
        (Fin.cons (CStarUltraproduct.mk ω y) (fun k ↦ CStarUltraproduct.mk ω (x k))) ≤
      (sSup φ).eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)) :=
    le_csSup (φ.bddAbove_image_unitBall (CStarUltraproduct ω A) (norm_mk_le_one ω A x hx))
      (Set.mem_image_of_mem _ hy_norm)
  linarith

private lemma limUnder_le_eval_sInf {n : ℕ} (φ : CStarFormula (n + 1))
    (x : Fin n → CStarLpProduct A) (hx : ∀ k i, ‖x k i‖ ≤ 1)
    (ih : ∀ (x' : Fin (n + 1) → CStarLpProduct A), (∀ k i, ‖x' k i‖ ≤ 1) →
      Tendsto (fun i ↦ φ.eval (A i) (fun k ↦ x' k i)) (ω : Filter I)
        (𝓝 (φ.eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x' k))))) :
    limUnder (ω : Filter I) (fun i ↦ (sInf φ).eval (A i) (fun k ↦ x k i)) ≤
      (sInf φ).eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)) := by
  refine le_csInf (image_unitBall_nonempty (CStarUltraproduct ω A) _) ?_
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨y, rfl, hy⟩ := CStarUltraproduct.exists_rep_norm_le_one hq
  dsimp only
  rw [finCons_mk]
  have hyx : ∀ k i, ‖(Fin.cons y x : Fin (n + 1) → CStarLpProduct A) k i‖ ≤ 1 :=
    fun k i ↦ Fin.cases (by simpa using hy i) (fun j ↦ by simpa using hx j i) k
  refine le_of_tendsto_of_tendsto (tendsto_limUnder_eval ω A (sInf φ) x hx)
    (ih (Fin.cons y x) hyx) (Eventually.of_forall fun i ↦ ?_)
  dsimp only
  rw [finCons_coord]
  exact csInf_le (φ.bddBelow_image_unitBall (A i) fun k ↦ hx k i) (Set.mem_image_of_mem _ (hy i))

private lemma eval_sInf_le_limUnder {n : ℕ} (φ : CStarFormula (n + 1))
    (x : Fin n → CStarLpProduct A) (hx : ∀ k i, ‖x k i‖ ≤ 1)
    (ih : ∀ (x' : Fin (n + 1) → CStarLpProduct A), (∀ k i, ‖x' k i‖ ≤ 1) →
      Tendsto (fun i ↦ φ.eval (A i) (fun k ↦ x' k i)) (ω : Filter I)
        (𝓝 (φ.eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x' k))))) :
    (sInf φ).eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)) ≤
      limUnder (ω : Filter I) (fun i ↦ (sInf φ).eval (A i) (fun k ↦ x k i)) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have h_ex : ∀ i : I, ∃ a : A i, ‖a‖ ≤ 1 ∧
      φ.eval (A i) (Fin.cons a (fun k ↦ x k i)) ≤ (sInf φ).eval (A i) (fun k ↦ x k i) + ε :=
    fun i ↦ by
      obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ :=
        exists_lt_of_csInf_lt (image_unitBall_nonempty (A i) _) (lt_add_of_pos_right _ hε)
      exact ⟨a, ha, hlt.le⟩
  choose a ha_norm ha_le using h_ex
  let y : CStarLpProduct A := CStarLpProduct.ofFun a ⟨1, ha_norm⟩
  have hy_norm : ‖CStarUltraproduct.mk ω y‖ ≤ 1 := by
    rw [CStarUltraproduct.norm_mk]
    exact (ultralimitNorm_le_norm ω y).trans
      (CStarLpProduct.norm_le_of_forall_le zero_le_one ha_norm)
  have hyx : ∀ k i, ‖(Fin.cons y x : Fin (n + 1) → CStarLpProduct A) k i‖ ≤ 1 :=
    fun k i ↦ Fin.cases (by simpa [y] using ha_norm i) (fun j ↦ by simpa using hx j i) k
  have h1 : φ.eval (CStarUltraproduct ω A)
        (Fin.cons (CStarUltraproduct.mk ω y) (fun k ↦ CStarUltraproduct.mk ω (x k))) ≤
      limUnder (ω : Filter I) (fun i ↦ (sInf φ).eval (A i) (fun k ↦ x k i)) + ε := by
    rw [finCons_mk]
    refine le_of_tendsto_of_tendsto (ih (Fin.cons y x) hyx)
      ((tendsto_limUnder_eval ω A (sInf φ) x hx).add tendsto_const_nhds)
      (Eventually.of_forall fun i ↦ ?_)
    dsimp only
    rw [finCons_coord]
    exact ha_le i
  exact (csInf_le (φ.bddBelow_image_unitBall (CStarUltraproduct ω A) (norm_mk_le_one ω A x hx))
    (Set.mem_image_of_mem _ hy_norm)).trans h1

end Helpers

/-- **Łoś's Theorem for C*-Algebra Ultraproducts (`Tendsto` form)**: coordinate evaluations of `φ`
on unit-ball representatives converge along `ω` to the evaluation in `CStarUltraproduct ω A`. -/
theorem CStarFormula.tendsto_eval_cstarUltraproduct {I : Type*} (ω : Ultrafilter I)
    (A : I → Type*) [∀ i, CStarAlgebra (A i)] {n : ℕ} (φ : CStarFormula n)
    (x : Fin n → CStarLpProduct A) (hx : ∀ k i, ‖x k i‖ ≤ 1) :
    Tendsto (fun i ↦ φ.eval (A i) (fun k ↦ x k i)) (ω : Filter I)
      (𝓝 (φ.eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)))) := by
  induction φ with
  | norm t =>
    simp only [eval_norm, ← t.lp_eval_apply x, ← t.mk_eval ω x, CStarUltraproduct.norm_mk]
    exact tendsto_norm_ultralimitNorm ω (t.eval (CStarLpProduct A) x)
  | connective _ hf _ ih =>
    simp only [eval_connective]
    exact (hf.tendsto _).comp (tendsto_pi_nhds.mpr fun j ↦ ih j x hx)
  | sSup φ ih =>
    rw [le_antisymm (eval_sSup_le_limUnder ω A φ x hx ih) (limUnder_le_eval_sSup ω A φ x hx ih)]
    exact tendsto_limUnder_eval ω A (sSup φ) x hx
  | sInf φ ih =>
    rw [le_antisymm (eval_sInf_le_limUnder ω A φ x hx ih) (limUnder_le_eval_sInf ω A φ x hx ih)]
    exact tendsto_limUnder_eval ω A (sInf φ) x hx

/-- **Łoś's Theorem for C*-Algebra Ultraproducts**: evaluating `φ` in `CStarUltraproduct ω A`
equals the ultralimit along `ω` of coordinate evaluations. -/
theorem CStarFormula.eval_cstarUltraproduct {I : Type*} (ω : Ultrafilter I)
    (A : I → Type*) [∀ i, CStarAlgebra (A i)] {n : ℕ} (φ : CStarFormula n)
    (x : Fin n → CStarLpProduct A) (hx : ∀ k i, ‖x k i‖ ≤ 1) :
    φ.eval (CStarUltraproduct ω A) (fun k ↦ CStarUltraproduct.mk ω (x k)) =
      limUnder (ω : Filter I) (fun i ↦ φ.eval (A i) (fun k ↦ x k i)) :=
  (φ.tendsto_eval_cstarUltraproduct ω A x hx).limUnder_eq.symm

/-- **Łoś's Theorem for Sentences (`Tendsto` form)**: coordinate evaluations of a sentence `σ`
converge along `ω` to `σ.eval (CStarUltraproduct ω A)`. -/
theorem CStarSentence.tendsto_eval_cstarUltraproduct {I : Type*} (ω : Ultrafilter I)
    (A : I → Type*) [∀ i, CStarAlgebra (A i)] (σ : CStarSentence) :
    Tendsto (fun i ↦ σ.eval (A i)) (ω : Filter I) (𝓝 (σ.eval (CStarUltraproduct ω A))) := by
  let x₀ : Fin 0 → CStarLpProduct A := Fin.elim0
  have h₁ : (fun k : Fin 0 ↦ CStarUltraproduct.mk ω (x₀ k)) = Fin.elim0 := Subsingleton.elim _ _
  have h₂ : (fun i : I ↦ CStarFormula.eval (A i) (fun k : Fin 0 ↦ x₀ k i) σ) =
      fun i : I ↦ σ.eval (A i) := by
    ext i; exact congr_arg (fun ρ ↦ CStarFormula.eval (A i) ρ σ) (Subsingleton.elim _ _)
  have h := CStarFormula.tendsto_eval_cstarUltraproduct ω A σ x₀ (fun k ↦ Fin.elim0 k)
  rw [h₁, h₂] at h; exact h

/-- **Łoś's Theorem for Sentences**: `σ.eval (CStarUltraproduct ω A)` equals the ultralimit
`limUnder ω (fun i ↦ σ.eval (A i))`. -/
theorem CStarSentence.eval_cstarUltraproduct {I : Type*} (ω : Ultrafilter I)
    (A : I → Type*) [∀ i, CStarAlgebra (A i)] (σ : CStarSentence) :
    σ.eval (CStarUltraproduct ω A) = limUnder (ω : Filter I) (fun i ↦ σ.eval (A i)) :=
  (σ.tendsto_eval_cstarUltraproduct ω A).limUnder_eq.symm

namespace CStarUltrapower

/-- The diagonal embedding `diagStarAlgHom ω A` preserves formula evaluation on unit-ball
assignments. -/
theorem eval_formula_diagStarAlgHom {I : Type*} (ω : Ultrafilter I) (A : Type*) [CStarAlgebra A]
    {n : ℕ} (φ : CStarFormula n) {ρ : Fin n → A} (hρ : ∀ k, ‖ρ k‖ ≤ 1) :
    φ.eval (CStarUltrapower ω A) (diagStarAlgHom ω A ∘ ρ) = φ.eval A ρ := by
  let x : Fin n → CStarLpProduct (fun _ : I ↦ A) := fun k ↦ CStarLpProduct.diagStarAlgHom I A (ρ k)
  have h_comp : (diagStarAlgHom ω A ∘ ρ) = fun k ↦ CStarUltraproduct.mk ω (x k) := by
    ext k; exact diagStarAlgHom_apply ω (ρ k)
  rw [h_comp, φ.eval_cstarUltraproduct ω (fun _ : I ↦ A) x fun k _ ↦ hρ k]
  exact (tendsto_const_nhds (x := φ.eval A ρ) (f := (ω : Filter I))).limUnder_eq

/-- Evaluating any sentence `σ` in the ultrapower `CStarUltrapower ω A` equals `σ.eval A`. -/
theorem eval_sentence {I : Type*} (ω : Ultrafilter I) (A : Type*) [CStarAlgebra A]
    (σ : CStarSentence) : σ.eval (CStarUltrapower ω A) = σ.eval A := by
  rw [σ.eval_cstarUltraproduct ω (fun _ : I ↦ A)]
  exact (tendsto_const_nhds (x := σ.eval A) (f := (ω : Filter I))).limUnder_eq

end CStarUltrapower

end LosTheorem

section ElementaryEquivalence

universe u v

/-- The continuous theory $\mathrm{Th}(A) = \{ \sigma \mid \sigma^A = 0 \}$ of a unital
C*-algebra `A`. -/
def cstarTheory (A : Type*) [CStarAlgebra A] : Set CStarSentence :=
  { σ : CStarSentence | σ.eval A = 0 }

@[simp] lemma mem_cstarTheory_iff {A : Type*} [CStarAlgebra A] {σ : CStarSentence} :
    σ ∈ cstarTheory A ↔ σ.eval A = 0 := Iff.rfl

/-- Two unital C*-algebras `A : Type u` and `B : Type v` are elementarily equivalent if every
continuous sentence evaluates identically in `A` and `B`. -/
def ElementarilyEquivalent (A : Type u) (B : Type v) [CStarAlgebra A] [CStarAlgebra B] : Prop :=
  ∀ σ : CStarSentence, σ.eval A = σ.eval B

lemma elementarilyEquivalent_iff {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B] :
    ElementarilyEquivalent A B ↔ ∀ σ : CStarSentence, σ.eval A = σ.eval B := Iff.rfl

/-- Subtracting a real constant `r` from a continuous sentence `σ`. -/
def CStarSentence.subConst (σ : CStarSentence) (r : ℝ) : CStarSentence :=
  CStarFormula.connective (fun x : Fin 1 → ℝ ↦ x 0 - r) (by fun_prop) (fun _ ↦ σ)

@[simp] lemma CStarSentence.eval_subConst (A : Type*) [CStarAlgebra A] (σ : CStarSentence)
    (r : ℝ) : (σ.subConst r).eval A = σ.eval A - r := rfl

/-- Elementary equivalence is equivalent to equality of continuous theories. -/
theorem elementarilyEquivalent_iff_cstarTheory_eq {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B] :
    ElementarilyEquivalent A B ↔ cstarTheory A = cstarTheory B := by
  constructor
  · intro h; ext σ; simp [h σ]
  · intro h σ
    have hmem : σ.subConst (σ.eval A) ∈ cstarTheory B := by rw [← h]; simp
    exact (sub_eq_zero.mp hmem).symm

namespace ElementarilyEquivalent

@[refl] lemma refl (A : Type*) [CStarAlgebra A] : ElementarilyEquivalent A A := fun _ ↦ rfl

@[symm] lemma symm {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (h : ElementarilyEquivalent A B) : ElementarilyEquivalent B A := fun σ ↦ (h σ).symm

@[trans] lemma trans {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]
    (hAB : ElementarilyEquivalent A B) (hBC : ElementarilyEquivalent B C) :
    ElementarilyEquivalent A C := fun σ ↦ (hAB σ).trans (hBC σ)

/-- Unital $*$-isomorphic C*-algebras are elementarily equivalent. -/
theorem of_starAlgEquiv {A : Type u} {B : Type v} [CStarAlgebra A] [CStarAlgebra B]
    (Φ : A ≃⋆ₐ[ℂ] B) : ElementarilyEquivalent A B := fun σ ↦ (σ.eval_starAlgEquiv Φ).symm

end ElementarilyEquivalent

/-- Every unital C*-algebra is elementarily equivalent to any of its C*-ultrapowers. -/
theorem CStarUltrapower.elementarilyEquivalent {I : Type*} (ω : Ultrafilter I)
    (A : Type*) [CStarAlgebra A] : ElementarilyEquivalent A (CStarUltrapower ω A) :=
  fun σ ↦ (CStarUltrapower.eval_sentence ω A σ).symm

/-- If two unital C*-algebras have unital $*$-isomorphic ultrapowers, then they are elementarily
equivalent. -/
theorem elementarilyEquivalent_of_cstarUltrapower_starAlgEquiv {I J : Type*}
    {ω₁ : Ultrafilter I} {ω₂ : Ultrafilter J} {A : Type u} {B : Type v}
    [CStarAlgebra A] [CStarAlgebra B]
    (Φ : CStarUltrapower ω₁ A ≃⋆ₐ[ℂ] CStarUltrapower ω₂ B) :
    ElementarilyEquivalent A B :=
  (CStarUltrapower.elementarilyEquivalent ω₁ A).trans
    ((ElementarilyEquivalent.of_starAlgEquiv Φ).trans
      (CStarUltrapower.elementarilyEquivalent ω₂ B).symm)

/-- Coordinatewise elementary equivalence is preserved by C*-ultraproducts. -/
theorem CStarUltraproduct.elementarilyEquivalent_of_forall {I : Type*} (ω : Ultrafilter I)
    {A : I → Type u} {B : I → Type v} [∀ i, CStarAlgebra (A i)] [∀ i, CStarAlgebra (B i)]
    (h : ∀ i, ElementarilyEquivalent (A i) (B i)) :
    ElementarilyEquivalent (CStarUltraproduct ω A) (CStarUltraproduct ω B) := by
  intro σ
  rw [σ.eval_cstarUltraproduct ω A, σ.eval_cstarUltraproduct ω B]
  congr 1; ext i; exact h i σ

end ElementaryEquivalence

section Axiomatizability

universe u

/-- A class `P` of unital C*-algebras in `Type u` is axiomatized by `T ⊆ CStarSentence` if
`P A ↔ T ⊆ cstarTheory A` for every `A : Type u`. -/
def IsAxiomatizedBy (P : ∀ (A : Type u) [CStarAlgebra A], Prop) (T : Set CStarSentence) : Prop :=
  ∀ (A : Type u) [CStarAlgebra A], P A ↔ T ⊆ cstarTheory A

@[simp] lemma isAxiomatizedBy_iff {P : ∀ (A : Type u) [CStarAlgebra A], Prop}
    {T : Set CStarSentence} :
    IsAxiomatizedBy P T ↔ ∀ (A : Type u) [CStarAlgebra A], P A ↔ T ⊆ cstarTheory A := Iff.rfl

/-- A class `P` of unital C*-algebras is syntactically axiomatizable if it is axiomatized by some
set of continuous sentences. -/
def IsAxiomatizableClass (P : ∀ (A : Type u) [CStarAlgebra A], Prop) : Prop :=
  ∃ T : Set CStarSentence, IsAxiomatizedBy P T

@[simp] lemma isAxiomatizableClass_iff {P : ∀ (A : Type u) [CStarAlgebra A], Prop} :
    IsAxiomatizableClass P ↔ ∃ T : Set CStarSentence, IsAxiomatizedBy P T := Iff.rfl

/-- A class `P` of unital C*-algebras in `Type u` is semantically axiomatizable if it is closed
under unital $*$-isomorphisms, C*-ultraproducts, and ultrapower roots over index types in
`Type u`. -/
structure IsSemanticallyAxiomatizableClass (P : ∀ (A : Type u) [CStarAlgebra A], Prop) : Prop where
  /-- Closure under unital $*$-isomorphisms. -/
  of_starAlgEquiv : ∀ {A B : Type u} [CStarAlgebra A] [CStarAlgebra B],
    (A ≃⋆ₐ[ℂ] B) → P A → P B
  /-- Closure under C*-ultraproducts over index types in `Type u`. -/
  cstarUltraproduct : ∀ {I : Type u} (ω : Ultrafilter I) (A : I → Type u)
    [∀ i, CStarAlgebra (A i)], (∀ i, P (A i)) → P (CStarUltraproduct ω A)
  /-- Closure under passing from an ultrapower `B^ω` back to `B`. -/
  of_cstarUltrapower : ∀ {I : Type u} (ω : Ultrafilter I) (B : Type u) [CStarAlgebra B],
    P (CStarUltrapower ω B) → P B


namespace IsAxiomatizableClass

variable {P : ∀ (A : Type u) [CStarAlgebra A], Prop}

/-- An axiomatizable class of unital C*-algebras is invariant under elementary equivalence. -/
theorem of_elementarilyEquivalent (hP : IsAxiomatizableClass P)
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (hAB : ElementarilyEquivalent A B) :
    P A ↔ P B := by
  obtain ⟨T, hT⟩ := hP
  rw [hT A, hT B, elementarilyEquivalent_iff_cstarTheory_eq.mp hAB]

/-- Every syntactically axiomatizable class of unital C*-algebras is semantically
axiomatizable. -/
theorem isSemanticallyAxiomatizableClass (hP : IsAxiomatizableClass P) :
    IsSemanticallyAxiomatizableClass P where
  of_starAlgEquiv Φ hA :=
    (hP.of_elementarilyEquivalent (ElementarilyEquivalent.of_starAlgEquiv Φ)).mp hA
  cstarUltraproduct := fun {I} ω A _ hA ↦ by
    obtain ⟨T, hT⟩ := hP
    rw [hT]
    intro σ hσ
    rw [mem_cstarTheory_iff, σ.eval_cstarUltraproduct ω A]
    have h0 : (fun i ↦ σ.eval (A i)) = fun _ ↦ 0 := by ext i; exact (hT (A i)).mp (hA i) hσ
    rw [h0]
    exact (tendsto_const_nhds (x := (0 : ℝ)) (f := (ω : Filter I))).limUnder_eq
  of_cstarUltrapower := fun ω B _ hB ↦
    (hP.of_elementarilyEquivalent (CStarUltrapower.elementarilyEquivalent ω B)).mpr hB

end IsAxiomatizableClass

/-- A class failing `IsSemanticallyAxiomatizableClass` is not syntactically axiomatizable. -/
theorem not_isAxiomatizableClass_of_not_isSemanticallyAxiomatizableClass
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} (h : ¬ IsSemanticallyAxiomatizableClass P) :
    ¬ IsAxiomatizableClass P :=
  fun hP ↦ h hP.isSemanticallyAxiomatizableClass

/-- A class separating two elementarily equivalent unital C*-algebras is not axiomatizable. -/
theorem not_isAxiomatizableClass_of_elementarilyEquivalent
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} {A B : Type u} [CStarAlgebra A] [CStarAlgebra B]
    (hAB : ElementarilyEquivalent A B) (hPA : P A) (hnB : ¬ P B) :
    ¬ IsAxiomatizableClass P :=
  fun hP ↦ hnB ((hP.of_elementarilyEquivalent hAB).mp hPA)

private noncomputable def finsetErrorSentence (B : Type*) [CStarAlgebra B]
    (F : Finset CStarSentence) : CStarSentence :=
  let e : Fin F.card → CStarSentence := fun j ↦ (F.equivFin.symm j).val
  CStarFormula.connective (fun x : Fin F.card → ℝ ↦ ∑ j : Fin F.card, |x j - (e j).eval B|)
    (by fun_prop) e

private lemma eval_finsetErrorSentence_self (B : Type*) [CStarAlgebra B]
    (F : Finset CStarSentence) : (finsetErrorSentence B F).eval B = 0 := by
  simp [finsetErrorSentence, CStarSentence.eval]

private lemma abs_sub_le_eval_finsetErrorSentence (A B : Type*) [CStarAlgebra A] [CStarAlgebra B]
    (F : Finset CStarSentence) {σ : CStarSentence} (hσ : σ ∈ F) :
    |σ.eval A - σ.eval B| ≤ (finsetErrorSentence B F).eval A := by
  let j : Fin F.card := F.equivFin ⟨σ, hσ⟩
  have hj : (F.equivFin.symm j).val = σ := by simp [j]
  have hle := Finset.single_le_sum (s := Finset.univ)
    (f := fun k : Fin F.card ↦ |((F.equivFin.symm k).val).eval A -
        ((F.equivFin.symm k).val).eval B|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)
  simpa [finsetErrorSentence, CStarSentence.eval, hj] using hle


/-- **Compactness / ultraproduct realization for continuous theories**: if `B : Type u` satisfies
every continuous sentence vanishing on all `A : Type u` with `P A`, then there exist `I : Type u`,
an ultrafilter `ω` on `I`, and a family `A : I → Type u` of unital $C^*$-algebras in `P` whose
ultraproduct is elementarily equivalent to `B`. -/
theorem exists_ultraproduct_elementarilyEquivalent_of_forall_eval_eq_zero
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} {B : Type u} [CStarAlgebra B]
    (hB : ∀ σ : CStarSentence,
      (∀ (A : Type u) [CStarAlgebra A], P A → σ.eval A = 0) → σ.eval B = 0) :
    ∃ (I : Type u) (ω : Ultrafilter I) (A : I → Type u) (inst : ∀ i, CStarAlgebra (A i)),
      (∀ i, @P (A i) (inst i)) ∧
        @ElementarilyEquivalent.{u, u} B (@CStarUltraproduct I ω A inst) _
          (@CStarUltraproduct.instCStarAlgebra I ω A inst) := by
  classical
  have h_approx : ∀ (F : Finset CStarSentence) (n : ℕ),
      ∃ (M : Σ X : Type u, CStarAlgebra X),
        @P M.1 M.2 ∧
          @CStarSentence.eval M.1 M.2 (finsetErrorSentence B F) ≤ (1 : ℝ) / (n + 1 : ℝ) := by
    intro F n
    by_contra h_none; push Not at h_none
    let r : ℝ := (1 : ℝ) / (n + 1 : ℝ)
    let σ₀ : CStarSentence := CStarFormula.connective (fun x : Fin 1 → ℝ ↦ max (r - x 0) 0)
      (by fun_prop) (fun _ ↦ finsetErrorSentence B F)
    have hσ₀ : ∀ (A : Type u) [CStarAlgebra A], P A → σ₀.eval A = 0 := fun A _ hPA ↦ by
      have hgt : r < (finsetErrorSentence B F).eval A := h_none ⟨A, ‹CStarAlgebra A›⟩ hPA
      change max (r - (finsetErrorSentence B F).eval A) 0 = 0
      exact max_eq_right (sub_nonpos.mpr hgt.le)
    have hzero : σ₀.eval B = 0 := hB σ₀ hσ₀
    have hr : 0 < r := by positivity
    have hevalB : σ₀.eval B = r := by
      change max (r - (finsetErrorSentence B F).eval B) 0 = r
      rw [eval_finsetErrorSentence_self, sub_zero, max_eq_left hr.le]
    linarith
  let I : Type u := ULift.{u} (Finset CStarSentence × ℕ)
  choose M hPM hM_err using fun i : I ↦ h_approx i.down.1 i.down.2
  let A : I → Type u := fun i ↦ (M i).1
  let inst : ∀ i, CStarAlgebra (A i) := fun i ↦ (M i).2
  let F₀ : Filter I := Filter.comap ULift.down Filter.atTop
  have hF₀ : F₀.NeBot := Filter.comap_neBot fun {t} ht ↦ by
    obtain ⟨p, hp⟩ := Filter.nonempty_of_mem ht; exact ⟨ULift.up p, hp⟩
  let ω : Ultrafilter I := Ultrafilter.of F₀
  refine ⟨I, ω, A, inst, hPM, fun σ ↦ ?_⟩
  have htB : Tendsto (fun i : I ↦ σ.eval (A i)) (ω : Filter I) (𝓝 (σ.eval B)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    have hmem : ULift.down ⁻¹' Set.Ici (({σ} : Finset CStarSentence), N) ∈ (ω : Filter I) :=
      Ultrafilter.of_le F₀ (Filter.mem_comap.mpr ⟨Set.Ici ({σ}, N), Filter.Ici_mem_atTop _,
        Set.Subset.rfl⟩)
    filter_upwards [hmem] with i hi
    have hN_le : (N : ℝ) + 1 ≤ (i.down.2 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi.2 1
    have hdiv : (1 : ℝ) / ((i.down.2 : ℝ) + 1) ≤ (1 : ℝ) / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hN_le
    rw [Real.dist_eq]
    exact (abs_sub_le_eval_finsetErrorSentence (A i) B i.down.1
      (Finset.singleton_subset_iff.mp hi.1)).trans_lt ((hM_err i).trans_lt (hdiv.trans_lt hN))
  exact (tendsto_nhds_unique (σ.tendsto_eval_cstarUltraproduct ω A) htB).symm

end Axiomatizability

end CStarAlgebra
