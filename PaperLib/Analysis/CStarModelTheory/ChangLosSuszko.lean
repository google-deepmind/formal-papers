module

public import PaperLib.Analysis.CStarModelTheory.ContinuousEmbeddings
public import PaperLib.Analysis.CStarModelTheory.WEP

import Mathlib.Analysis.CStarAlgebra.Hom

/-!
# Existential Embeddings, Elementary Chains, and Continuous Chang–Łoś–Suszko

This module establishes the ultrapower characterization of existential embeddings of unital
$C^*$-algebras, deduces relative weak injectivity of existential embeddings and Lance's weak
expectation property (WEP) and QWEP for existentially closed unital $C^*$-algebras, constructs
$C^*$-inductive limits of chains of injective unital $*$-homomorphisms inside $C^*$-ultraproducts,
proves preservation of elementary embeddings along directed chains with dense union, and proves
the continuous Chang–Łoś–Suszko preservation theorem characterizing $\forall\exists$-axiomatizable
classes of unital $C^*$-algebras.

## Main declarations

- `CStarAlgebra.CStarTerm.rename`, `CStarAlgebra.CStarFormula.rename`,
  `CStarAlgebra.CStarFormula.isExistential_sInfMany`,
  `CStarAlgebra.CStarFormula.IsExistential.exists_max_zero_sub_const`,
  `CStarAlgebra.CStarFormula.IsExistential.exists_min`: variable renaming, existentiality
  of iterated unit-ball infima, and closure of existential formulas under truncated subtraction
  and finite minima.
- `CStarAlgebra.exists_starAlgHom_cstarUltrapower_of_isExistentialCStarEmbedding`,
  `CStarAlgebra.isExistentialCStarEmbedding_of_exists_starAlgHom_cstarUltrapower`,
  `CStarAlgebra.isExistentialCStarEmbedding_iff_exists_starAlgHom_cstarUltrapower`: ultrapower
  characterization of `IsExistentialCStarEmbedding`.
- `CStarAlgebra.IsExistentialCStarEmbedding.isRelativelyWeaklyInjective`,
  `CStarAlgebra.IsExistentiallyClosedCStarAlgebra.hasWEP`,
  `CStarAlgebra.IsExistentiallyClosedCStarAlgebra.hasQWEP`: relative weak injectivity of
  existential embeddings and WEP / QWEP of existentially closed unital $C^*$-algebras.
- `CStarAlgebra.isElementaryCStarEmbedding_of_dense_iUnion_chain`,
  `CStarAlgebra.elementarilyEquivalent_of_dense_iUnion_chain`,
  `CStarAlgebra.exists_cstarInductiveLimit`,
  `CStarAlgebra.not_isElementaryCStarEmbedding_projStarAlgHom`: elementary preservation along
  chains with dense union, concrete $C^*$-inductive limits in `Type u`, and sharpness of
  injectivity.
- `CStarAlgebra.isForallExistsAxiomatizableClass_of_isClosedUnderDirectedSubalgebras`,
  `CStarAlgebra.isForallExistsAxiomatizableClass_iff_isClosedUnderDirectedSubalgebras`: the
  **continuous Chang–Łoś–Suszko theorem** for unital $C^*$-algebras.
-/

public section

open Filter Topology
open scoped ComplexOrder CStarAlgebra

namespace CStarAlgebra

/-! ### 1. Variable renaming, iterated quantifiers, and closure of existential formulas -/

section RenamingAndQuantifiers

namespace CStarTerm

/-- Rename the free de Bruijn variables of a $*$-algebra term along `σ : Fin n → Fin m`. -/
@[expose, simp] def rename {n m : ℕ} (σ : Fin n → Fin m) : CStarTerm n → CStarTerm m
  | var k => var (σ k)
  | zero => zero
  | one => one
  | add t₁ t₂ => add (t₁.rename σ) (t₂.rename σ)
  | neg t => neg (t.rename σ)
  | mul t₁ t₂ => mul (t₁.rename σ) (t₂.rename σ)
  | star t => star (t.rename σ)
  | smul c t => smul c (t.rename σ)

@[simp] lemma rename_id {n : ℕ} (t : CStarTerm n) : t.rename _root_.id = t := by
  induction t <;> simp_all

@[simp] lemma eval_rename (A : Type*) [CStarAlgebra A] {n m : ℕ} (σ : Fin n → Fin m)
    (ρ : Fin m → A) (t : CStarTerm n) : (t.rename σ).eval A ρ = t.eval A (ρ ∘ σ) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ => simp [eval_add, ih₁, ih₂]
  | neg _ ih => simp [eval_neg, ih]
  | mul _ _ ih₁ ih₂ => simp [eval_mul, ih₁, ih₂]
  | star _ ih => simp [eval_star, ih]
  | smul _ _ ih => simp [eval_smul, ih]

end CStarTerm

namespace CStarFormula

/-- Rename the free de Bruijn variables of a continuous logic formula along `σ : Fin n → Fin m`. -/
@[expose] def rename : ∀ {n m : ℕ}, (Fin n → Fin m) → CStarFormula n → CStarFormula m
  | _, _, σ, norm t => norm (t.rename σ)
  | _, _, σ, connective f hf φ => connective f hf (fun i ↦ (φ i).rename σ)
  | _, _, σ, sSup φ => sSup (φ.rename (Fin.cons 0 (Fin.succ ∘ σ)))
  | _, _, σ, sInf φ => sInf (φ.rename (Fin.cons 0 (Fin.succ ∘ σ)))

@[simp] lemma rename_norm {n m : ℕ} (σ : Fin n → Fin m) (t : CStarTerm n) :
    (norm t).rename σ = norm (t.rename σ) := rfl

@[simp] lemma rename_connective {n m k : ℕ} (σ : Fin n → Fin m) (f : (Fin k → ℝ) → ℝ)
    (hf : Continuous f) (φ : Fin k → CStarFormula n) :
    (connective f hf φ).rename σ = connective f hf (fun i ↦ (φ i).rename σ) := rfl

@[simp] lemma rename_sSup {n m : ℕ} (σ : Fin n → Fin m) (φ : CStarFormula (n + 1)) :
    (sSup φ).rename σ = sSup (φ.rename (Fin.cons 0 (Fin.succ ∘ σ))) := rfl

@[simp] lemma rename_sInf {n m : ℕ} (σ : Fin n → Fin m) (φ : CStarFormula (n + 1)) :
    (sInf φ).rename σ = sInf (φ.rename (Fin.cons 0 (Fin.succ ∘ σ))) := rfl

private lemma finCons_zero_succ_id (n : ℕ) :
    (Fin.cons 0 (Fin.succ ∘ _root_.id) : Fin (n + 1) → Fin (n + 1)) = _root_.id := by
  ext k; exact Fin.cases rfl (fun _ ↦ rfl) k

@[simp] lemma rename_id {n : ℕ} (φ : CStarFormula n) : φ.rename _root_.id = φ := by
  induction φ with
  | norm _ => simp
  | connective _ _ _ ih => simp [ih]
  | sSup _ ih => rw [rename_sSup, finCons_zero_succ_id, ih]
  | sInf _ ih => rw [rename_sInf, finCons_zero_succ_id, ih]

@[simp] lemma eval_rename (A : Type*) [CStarAlgebra A] {n m : ℕ} (σ : Fin n → Fin m)
    (ρ : Fin m → A) (φ : CStarFormula n) : (φ.rename σ).eval A ρ = φ.eval A (ρ ∘ σ) := by
  induction φ generalizing m with
  | norm _ => rw [rename_norm, eval_norm, eval_norm, CStarTerm.eval_rename]
  | connective _ _ _ ih => simp only [rename_connective, eval_connective, ih]
  | sSup _ ih =>
    rw [rename_sSup, eval_sSup, eval_sSup]
    congr 2; ext a; rw [ih]; congr 1; ext k; exact Fin.cases rfl (fun _ ↦ rfl) k
  | sInf _ ih =>
    rw [rename_sInf, eval_sInf, eval_sInf]
    congr 2; ext a; rw [ih]; congr 1; ext k; exact Fin.cases rfl (fun _ ↦ rfl) k

/-- Variable renaming preserves quantifier-free continuous formulas. -/
theorem IsQuantifierFree.rename {n m : ℕ} {φ : CStarFormula n} (hφ : φ.IsQuantifierFree)
    (σ : Fin n → Fin m) : (φ.rename σ).IsQuantifierFree := by
  induction hφ with
  | norm t => exact .norm (t.rename σ)
  | connective f hf _ _ ih => exact .connective f hf _ fun i ↦ ih i

/-- Variable renaming preserves existential continuous formulas. -/
theorem IsExistential.rename {n m : ℕ} {φ : CStarFormula n} (hφ : φ.IsExistential)
    (σ : Fin n → Fin m) : (φ.rename σ).IsExistential := by
  induction hφ generalizing m with
  | of_isQuantifierFree hqf => exact .of_isQuantifierFree (hqf.rename σ)
  | sInf _ ih => exact .sInf (ih _)

/-- Iterated `sInfMany` preserves `IsExistential`. -/
theorem isExistential_sInfMany {n : ℕ} :
    ∀ {k : ℕ} {φ : CStarFormula (n + k)}, φ.IsExistential → (sInfMany k φ).IsExistential
  | 0, _, hφ => hφ
  | _ + 1, φ, hφ => isExistential_sInfMany (φ := .sInf φ) (.sInf hφ)

/-- Truncated subtraction `max 0 (φ - c)` preserves existentiality up to equivalence on the unit
ball. -/
theorem IsExistential.exists_max_zero_sub_const {n : ℕ} {φ : CStarFormula n}
    (hφ : φ.IsExistential) (c : ℝ) :
    ∃ ψ : CStarFormula n, ψ.IsExistential ∧
      ∀ (E : Type*) [CStarAlgebra E] (ρ : Fin n → E), (∀ j, ‖ρ j‖ ≤ 1) →
        ψ.eval E ρ = max 0 (φ.eval E ρ - c) := by
  induction hφ with
  | @of_isQuantifierFree _ φ₀ hqf =>
    exact ⟨.connective (fun v : Fin 1 → ℝ ↦ max 0 (v 0 - c)) (by fun_prop) (fun _ ↦ φ₀),
      .of_isQuantifierFree (.connective _ _ _ fun _ ↦ hqf), fun _ _ _ _ ↦ rfl⟩
  | @sInf m φ₁ _ ih =>
    obtain ⟨ψ₁, hψ₁, heval⟩ := ih
    refine ⟨.sInf ψ₁, .sInf hψ₁, fun E _ ρ hρ ↦ ?_⟩
    rw [eval_sInf, eval_sInf]
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let v : ℝ := InfSet.sInf ((fun a ↦ φ₁.eval E (Fin.cons a ρ)) '' {a | ‖a‖ ≤ 1})
      obtain ⟨_, ⟨a, ha, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
        (image_unitBall_nonempty E _) (lt_add_of_pos_right v hε)
      have hle := csInf_le (ψ₁.bddBelow_image_unitBall E hρ) ⟨a, ha, rfl⟩
      dsimp only at hlt hle; rw [heval E (Fin.cons a ρ) (norm_finCons_le hρ ha)] at hle
      change _ ≤ max 0 (v - c) + ε
      exact hle.trans (max_le (by positivity) (by linarith [le_max_right 0 (v - c)]))
    · refine le_csInf (image_unitBall_nonempty E _) ?_
      rintro _ ⟨a, ha, rfl⟩; dsimp only
      rw [heval E (Fin.cons a ρ) (norm_finCons_le hρ ha)]
      exact max_le_max_left 0 (sub_le_sub_right
        (csInf_le (φ₁.bddBelow_image_unitBall E hρ) ⟨a, ha, rfl⟩) c)

private lemma csInf_unitBall_eq_min {E : Type*} [CStarAlgebra E] {m : ℕ}
    {χ₁ ψ₁ : CStarFormula (m + 1)} {ρ : Fin m → E} (hρ : ∀ j, ‖ρ j‖ ≤ 1) (d : ℝ)
    (heval : ∀ a : E, ‖a‖ ≤ 1 → χ₁.eval E (Fin.cons a ρ) = min d (ψ₁.eval E (Fin.cons a ρ))) :
    (sInf χ₁).eval E ρ = min d ((sInf ψ₁).eval E ρ) := by
  rw [eval_sInf, eval_sInf]
  apply le_antisymm
  · refine le_min ?_ ?_
    · have h0 := csInf_le (χ₁.bddBelow_image_unitBall E hρ) ⟨0, by simp, rfl⟩
      exact h0.trans ((heval 0 (by simp)).trans_le (min_le_left _ _))
    · refine le_csInf (image_unitBall_nonempty E _) ?_
      rintro _ ⟨a, ha, rfl⟩; dsimp only
      exact (csInf_le (χ₁.bddBelow_image_unitBall E hρ) ⟨a, ha, rfl⟩).trans
        ((heval a ha).trans_le (min_le_right _ _))
  · refine le_csInf (image_unitBall_nonempty E _) ?_
    rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [heval a ha]
    exact min_le_min_left d (csInf_le (ψ₁.bddBelow_image_unitBall E hρ) ⟨a, ha, rfl⟩)

private lemma exists_isExistential_min_qf_left {n : ℕ} {ψ : CStarFormula n}
    (hψ : ψ.IsExistential) :
    ∀ {φ : CStarFormula n}, φ.IsQuantifierFree →
      ∃ χ : CStarFormula n, χ.IsExistential ∧
        ∀ (E : Type*) [CStarAlgebra E] (ρ : Fin n → E), (∀ j, ‖ρ j‖ ≤ 1) →
          χ.eval E ρ = min (φ.eval E ρ) (ψ.eval E ρ) := by
  induction hψ with
  | @of_isQuantifierFree _ ψ₀ hqf_ψ =>
    intro φ hqf_φ
    exact ⟨.connective (fun v : Fin 2 → ℝ ↦ min (v 0) (v 1)) (by fun_prop)
      (fun j ↦ if j = 0 then φ else ψ₀),
      .of_isQuantifierFree (.connective _ _ _ fun j ↦ by split_ifs <;> assumption),
      fun _ _ _ _ ↦ rfl⟩
  | sInf _ ih =>
    intro φ hqf_φ
    obtain ⟨χ₁, hχ₁, heval⟩ := ih (hqf_φ.rename Fin.succ)
    refine ⟨.sInf χ₁, .sInf hχ₁, fun E _ ρ hρ ↦ csInf_unitBall_eq_min hρ _ fun a ha ↦ ?_⟩
    rw [heval E (Fin.cons a ρ) (norm_finCons_le hρ ha), eval_rename]; rfl

/-- Pointwise minimum `min φ ψ` preserves existentiality up to equivalence on the unit ball. -/
theorem IsExistential.exists_min {n : ℕ} {φ : CStarFormula n} (hφ : φ.IsExistential) :
    ∀ {ψ : CStarFormula n}, ψ.IsExistential →
      ∃ χ : CStarFormula n, χ.IsExistential ∧
        ∀ (E : Type*) [CStarAlgebra E] (ρ : Fin n → E), (∀ j, ‖ρ j‖ ≤ 1) →
          χ.eval E ρ = min (φ.eval E ρ) (ψ.eval E ρ) := by
  induction hφ with
  | of_isQuantifierFree hqf_φ => intro _ hψ; exact exists_isExistential_min_qf_left hψ hqf_φ
  | sInf _ ih =>
    intro ψ hψ
    obtain ⟨χ₁, hχ₁, heval⟩ := ih (hψ.rename Fin.succ)
    refine ⟨.sInf χ₁, .sInf hχ₁, fun E _ ρ hρ ↦ ?_⟩
    rw [min_comm]; refine csInf_unitBall_eq_min hρ _ fun a ha ↦ ?_
    rw [heval E (Fin.cons a ρ) (norm_finCons_le hρ ha), eval_rename, min_comm]; rfl

end CStarFormula

end RenamingAndQuantifiers

/-! ### 2. Shared finite-subset $*$-algebraic defect formulas and ultraproduct assembly -/

section DefectMachinery

private lemma norm_inv_max_norm_one_complex_smul {D : Type*} [CStarAlgebra D] (d : D) :
    ‖(((max ‖d‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • d‖ ≤ 1 := by
  have hpos : 0 < max ‖d‖ 1 := lt_max_of_lt_right zero_lt_one
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le)]
  exact inv_mul_le_one_of_le₀ (le_max_left ‖d‖ 1) hpos.le

private lemma max_norm_one_smul_inv_smul {D : Type*} [CStarAlgebra D] (d : D) :
    ((max ‖d‖ 1 : ℝ) : ℂ) • ((((max ‖d‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • d) = d := by
  have hne : (max ‖d‖ 1 : ℝ) ≠ 0 := (lt_max_of_lt_right zero_lt_one).ne'
  rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hne, Complex.ofReal_one, one_smul]

private lemma mem_map_attach {α β : Type*} (s : Finset α) (a : α) (ha : a ∈ s)
    (g : {q // q ∈ s} → β) : g ⟨a, ha⟩ ∈ s.attach.toList.map g :=
  List.mem_map.mpr ⟨⟨a, ha⟩, Finset.mem_toList.mpr (Finset.mem_attach s ⟨a, ha⟩), rfl⟩

private lemma eventually_prod4_atTop {α β γ : Type*} [SemilatticeSup α] [OrderBot α]
    [SemilatticeSup β] [OrderBot β] [SemilatticeSup γ] [OrderBot γ]
    (ω : Ultrafilter (α × β × γ × ℕ)) (hω : (ω : Filter (α × β × γ × ℕ)) ≤ Filter.atTop)
    (a : α) (b : β) (c : γ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i : α × β × γ × ℕ in (ω : Filter (α × β × γ × ℕ)),
      a ≤ i.1 ∧ b ≤ i.2.1 ∧ c ≤ i.2.2.1 ∧ 1 / ((i.2.2.2 : ℝ) + 1) < η := by
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hη
  refine hω (Filter.eventually_atTop.mpr ⟨(a, b, c, m), fun i hi ↦ ⟨hi.1, hi.2.1, hi.2.2.1, ?_⟩⟩)
  have hm_le : (m : ℝ) + 1 ≤ (i.2.2.2 : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hi.2.2.2 1
  exact (one_div_le_one_div_of_le (by positivity) hm_le).trans_lt hm

private def addFormula {n : ℕ} (φ ψ : CStarFormula n) : CStarFormula n :=
  .connective (fun v : Fin 2 → ℝ ↦ v 0 + v 1) (by fun_prop) (fun j ↦ if j = 0 then φ else ψ)

private lemma addFormula_eval {E : Type*} [CStarAlgebra E] {n : ℕ} (φ ψ : CStarFormula n)
    (ρ : Fin n → E) : (addFormula φ ψ).eval E ρ = φ.eval E ρ + ψ.eval E ρ := rfl

private lemma addFormula_isQuantifierFree {n : ℕ} {φ ψ : CStarFormula n}
    (hφ : φ.IsQuantifierFree) (hψ : ψ.IsQuantifierFree) : (addFormula φ ψ).IsQuantifierFree :=
  .connective _ _ _ fun j ↦ by split_ifs <;> assumption

private def listSumFormula {n : ℕ} : List (CStarFormula n) → CStarFormula n
  | [] => .connective (fun _ : Fin 0 → ℝ ↦ 0) continuous_const Fin.elim0
  | φ :: φs => addFormula φ (listSumFormula φs)

private lemma listSumFormula_isQuantifierFree {n : ℕ} :
    ∀ {L : List (CStarFormula n)}, (∀ φ ∈ L, φ.IsQuantifierFree) →
      (listSumFormula L).IsQuantifierFree
  | [], _ => .connective _ _ _ fun i ↦ i.elim0
  | _ :: _, h => addFormula_isQuantifierFree (h _ List.mem_cons_self)
      (listSumFormula_isQuantifierFree fun _ hm ↦ h _ (List.mem_cons_of_mem _ hm))

private lemma listSumFormula_eval_nonneg {E : Type*} [CStarAlgebra E] {n : ℕ} (ρ : Fin n → E) :
    ∀ {L : List (CStarFormula n)}, (∀ φ ∈ L, 0 ≤ φ.eval E ρ) → 0 ≤ (listSumFormula L).eval E ρ
  | [], _ => le_rfl
  | _ :: _, h => add_nonneg (h _ List.mem_cons_self)
      (listSumFormula_eval_nonneg ρ fun _ hm ↦ h _ (List.mem_cons_of_mem _ hm))

private lemma listSumFormula_eval_eq_zero {E : Type*} [CStarAlgebra E] {n : ℕ} (ρ : Fin n → E) :
    ∀ {L : List (CStarFormula n)}, (∀ φ ∈ L, φ.eval E ρ = 0) → (listSumFormula L).eval E ρ = 0
  | [], _ => rfl
  | φ :: _, h => by
    rw [listSumFormula, addFormula_eval, h φ List.mem_cons_self,
      listSumFormula_eval_eq_zero ρ fun _ hm ↦ h _ (List.mem_cons_of_mem _ hm), add_zero]

private lemma lt_of_mem_of_listSumFormula_eval_lt {E : Type*} [CStarAlgebra E] {n : ℕ}
    {ρ : Fin n → E} {ε : ℝ} : ∀ {L : List (CStarFormula n)}, (∀ ψ ∈ L, 0 ≤ ψ.eval E ρ) →
      (listSumFormula L).eval E ρ < ε → ∀ {φ : CStarFormula n}, φ ∈ L → φ.eval E ρ < ε
  | [], _, _, _, hm => nomatch hm
  | ψ :: _, hnn, hlt, _, hm => by
    rw [listSumFormula, addFormula_eval] at hlt
    have htail_nn := listSumFormula_eval_nonneg ρ fun _ h' ↦ hnn _ (List.mem_cons_of_mem _ h')
    have hhead_nn := hnn ψ List.mem_cons_self
    rcases List.mem_cons.mp hm with rfl | hm'
    · linarith
    · exact lt_of_mem_of_listSumFormula_eval_lt (fun _ h' ↦ hnn _ (List.mem_cons_of_mem _ h'))
        (by linarith) hm'

private def termDistFormula {n : ℕ} (t₁ t₂ : CStarTerm n) : CStarFormula n :=
  .norm (.add t₁ (.neg t₂))

private lemma termDistFormula_eval {n : ℕ} (t₁ t₂ : CStarTerm n) (E : Type*) [CStarAlgebra E]
    (ρ : Fin n → E) : (termDistFormula t₁ t₂).eval E ρ = ‖t₁.eval E ρ - t₂.eval E ρ‖ := by
  simp [termDistFormula, CStarTerm.eval_add, CStarTerm.eval_neg, sub_eq_add_neg]

private noncomputable def absNormSubConstFormula {n : ℕ} (t : CStarTerm n) (r : ℝ) :
    CStarFormula n := .connective (fun v : Fin 1 → ℝ ↦ |v 0 - r|) (by fun_prop) (fun _ ↦ .norm t)

private lemma absNormSubConstFormula_eval {n : ℕ} (t : CStarTerm n) (r : ℝ) (E : Type*)
    [CStarAlgebra E] (ρ : Fin n → E) : (absNormSubConstFormula t r).eval E ρ = |‖t.eval E ρ‖ - r| :=
  rfl

section ClosureDefect

variable {D : Type*} [CStarAlgebra D] (F : Finset D) (Λ : Finset ℂ)

private noncomputable def algClosureFinset : Finset D := by
  classical
  exact {0, 1} ∪ F ∪ (F ×ˢ F).image (fun p ↦ p.1 + p.2) ∪
    (F ×ˢ F).image (fun p ↦ p.1 * p.2) ∪ (Λ ×ˢ F).image (fun p ↦ p.1 • p.2) ∪ F.image star

private lemma mem_algClosureFinset_rules :
    (0 : D) ∈ algClosureFinset F Λ ∧ (1 : D) ∈ algClosureFinset F Λ ∧
    (∀ a ∈ F, a ∈ algClosureFinset F Λ) ∧
    (∀ a ∈ F, ∀ b ∈ F, a + b ∈ algClosureFinset F Λ) ∧
    (∀ a ∈ F, ∀ b ∈ F, a * b ∈ algClosureFinset F Λ) ∧
    (∀ s ∈ Λ, ∀ a ∈ F, s • a ∈ algClosureFinset F Λ) ∧
    (∀ a ∈ F, star a ∈ algClosureFinset F Λ) := by
  classical
  refine ⟨by simp [algClosureFinset], by simp [algClosureFinset],
    fun a ha ↦ by simp [algClosureFinset, ha],
    fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_, fun s hs a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [algClosureFinset, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inl <| Or.inl <| Or.inl <| Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  · simp only [algClosureFinset, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inl <| Or.inl <| Or.inr ⟨(a, b), ⟨ha, hb⟩, rfl⟩
  · simp only [algClosureFinset, Finset.mem_union, Finset.mem_image, Finset.mem_product]
    exact Or.inl <| Or.inr ⟨(s, a), ⟨hs, ha⟩, rfl⟩
  · simp only [algClosureFinset, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨a, ha, rfl⟩

private noncomputable def canonTuple : Fin (algClosureFinset F Λ).card → D :=
  fun j ↦ (((max ‖((algClosureFinset F Λ).equivFin.symm j).val‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) •
    ((algClosureFinset F Λ).equivFin.symm j).val

private lemma norm_canonTuple_le (j : Fin (algClosureFinset F Λ).card) :
    ‖canonTuple F Λ j‖ ≤ 1 := norm_inv_max_norm_one_complex_smul _

private lemma canonTuple_apply_of_norm_le_one {d : D} (hd : d ∈ algClosureFinset F Λ)
    (hnorm : ‖d‖ ≤ 1) : canonTuple F Λ ((algClosureFinset F Λ).equivFin ⟨d, hd⟩) = d := by
  dsimp only [canonTuple]
  rw [(algClosureFinset F Λ).equivFin.symm_apply_apply, max_eq_right hnorm, inv_one,
    Complex.ofReal_one, one_smul]

private noncomputable def reconstructMap {E : Type*} [CStarAlgebra E]
    (x : Fin (algClosureFinset F Λ).card → E) (d : D) : E := by
  classical
  exact if hd : d ∈ algClosureFinset F Λ then
    ((max ‖d‖ 1 : ℝ) : ℂ) • x ((algClosureFinset F Λ).equivFin ⟨d, hd⟩)
  else 0

private lemma norm_reconstructMap_le {E : Type*} [CStarAlgebra E]
    {x : Fin (algClosureFinset F Λ).card → E} (hx : ∀ j, ‖x j‖ ≤ 1) (d : D) :
    ‖reconstructMap F Λ x d‖ ≤ max ‖d‖ 1 := by
  classical
  dsimp only [reconstructMap]; split_ifs with hd
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (le_max_right ‖d‖ 1))]
    exact mul_le_of_le_one_right (zero_le_one.trans (le_max_right ‖d‖ 1)) (hx _)
  · rw [norm_zero]; exact zero_le_one.trans (le_max_right ‖d‖ 1)

private lemma reconstructMap_of_norm_le_one {E : Type*} [CStarAlgebra E]
    (x : Fin (algClosureFinset F Λ).card → E) {d : D} (hd : d ∈ algClosureFinset F Λ)
    (hnorm : ‖d‖ ≤ 1) :
    reconstructMap F Λ x d = x ((algClosureFinset F Λ).equivFin ⟨d, hd⟩) := by
  classical simp [reconstructMap, hd, max_eq_right hnorm]

private noncomputable def scaledClosureTerm (d : D) (hd : d ∈ algClosureFinset F Λ) :
    CStarTerm (algClosureFinset F Λ).card :=
  .smul ((max ‖d‖ 1 : ℝ) : ℂ) (.var ((algClosureFinset F Λ).equivFin ⟨d, hd⟩))

private lemma scaledClosureTerm_eval {E : Type*} [CStarAlgebra E]
    (x : Fin (algClosureFinset F Λ).card → E) (d : D) (hd : d ∈ algClosureFinset F Λ) :
    (scaledClosureTerm F Λ d hd).eval E x = reconstructMap F Λ x d := by
  classical simp [scaledClosureTerm, reconstructMap, hd]

private lemma scaledClosureTerm_eval_canonTuple (d : D) (hd : d ∈ algClosureFinset F Λ) :
    (scaledClosureTerm F Λ d hd).eval D (canonTuple F Λ) = d := by
  rw [scaledClosureTerm, CStarTerm.eval_smul, CStarTerm.eval_var]
  dsimp only [canonTuple]
  rw [(algClosureFinset F Λ).equivFin.symm_apply_apply]; exact max_norm_one_smul_inv_smul d

private noncomputable def defectTerms : List (CStarFormula (algClosureFinset F Λ).card) :=
  let h := mem_algClosureFinset_rules F Λ
  [.norm (scaledClosureTerm F Λ 0 h.1),
   termDistFormula (scaledClosureTerm F Λ 1 h.2.1) .one] ++
  ((F ×ˢ F).attach.toList.map fun p ↦
    let hp := Finset.mem_product.mp p.property
    termDistFormula (scaledClosureTerm F Λ (p.val.1 + p.val.2) (h.2.2.2.1 _ hp.1 _ hp.2))
      (.add (scaledClosureTerm F Λ p.val.1 (h.2.2.1 _ hp.1))
        (scaledClosureTerm F Λ p.val.2 (h.2.2.1 _ hp.2)))) ++
  ((F ×ˢ F).attach.toList.map fun p ↦
    let hp := Finset.mem_product.mp p.property
    termDistFormula (scaledClosureTerm F Λ (p.val.1 * p.val.2) (h.2.2.2.2.1 _ hp.1 _ hp.2))
      (.mul (scaledClosureTerm F Λ p.val.1 (h.2.2.1 _ hp.1))
        (scaledClosureTerm F Λ p.val.2 (h.2.2.1 _ hp.2)))) ++
  ((Λ ×ˢ F).attach.toList.map fun p ↦
    let hp := Finset.mem_product.mp p.property
    termDistFormula (scaledClosureTerm F Λ (p.val.1 • p.val.2) (h.2.2.2.2.2.1 _ hp.1 _ hp.2))
      (.smul p.val.1 (scaledClosureTerm F Λ p.val.2 (h.2.2.1 _ hp.2)))) ++
  (F.attach.toList.map fun a ↦
    termDistFormula (scaledClosureTerm F Λ (star a.val) (h.2.2.2.2.2.2 _ a.property))
      (.star (scaledClosureTerm F Λ a.val (h.2.2.1 _ a.property)))) ++
  (F.attach.toList.map fun a ↦
    absNormSubConstFormula (scaledClosureTerm F Λ a.val (h.2.2.1 _ a.property)) ‖a.val‖)

private noncomputable def defectFormula : CStarFormula (algClosureFinset F Λ).card :=
  listSumFormula (defectTerms F Λ)

private lemma defectTerms_mem_props {E : Type*} [CStarAlgebra E]
    (x : Fin (algClosureFinset F Λ).card → E) {φ : CStarFormula (algClosureFinset F Λ).card}
    (hφ : φ ∈ defectTerms F Λ) :
    φ.IsQuantifierFree ∧ 0 ≤ φ.eval E x ∧ φ.eval D (canonTuple F Λ) = 0 := by
  simp only [defectTerms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map] at hφ
  rcases hφ with (((((rfl | rfl) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) |
    ⟨_, _, rfl⟩
  · exact ⟨.norm _, norm_nonneg _, by
      rw [CStarFormula.eval_norm, scaledClosureTerm_eval_canonTuple, norm_zero]⟩
  · exact ⟨.norm _, norm_nonneg _, by
      rw [termDistFormula_eval, scaledClosureTerm_eval_canonTuple, CStarTerm.eval_one, sub_self,
        norm_zero]⟩
  · exact ⟨.norm _, norm_nonneg _, by
      simp [termDistFormula_eval, CStarTerm.eval_add, scaledClosureTerm_eval_canonTuple]⟩
  · exact ⟨.norm _, norm_nonneg _, by
      simp [termDistFormula_eval, CStarTerm.eval_mul, scaledClosureTerm_eval_canonTuple]⟩
  · exact ⟨.norm _, norm_nonneg _, by
      simp [termDistFormula_eval, CStarTerm.eval_smul, scaledClosureTerm_eval_canonTuple]⟩
  · exact ⟨.norm _, norm_nonneg _, by
      simp [termDistFormula_eval, CStarTerm.eval_star, scaledClosureTerm_eval_canonTuple]⟩
  · exact ⟨.connective _ _ _ fun _ ↦ .norm _, abs_nonneg _, by
      rw [absNormSubConstFormula_eval, scaledClosureTerm_eval_canonTuple, sub_self, abs_zero]⟩

private lemma defectFormula_isQuantifierFree : (defectFormula F Λ).IsQuantifierFree :=
  listSumFormula_isQuantifierFree fun _ hm ↦ (defectTerms_mem_props F Λ (E := ℂ) (fun _ ↦ 0) hm).1

private lemma defectFormula_eval_nonneg {E : Type*} [CStarAlgebra E]
    (x : Fin (algClosureFinset F Λ).card → E) : 0 ≤ (defectFormula F Λ).eval E x :=
  listSumFormula_eval_nonneg x fun _ hm ↦ (defectTerms_mem_props F Λ x hm).2.1

private lemma defectFormula_eval_canonTuple : (defectFormula F Λ).eval D (canonTuple F Λ) = 0 :=
  listSumFormula_eval_eq_zero _ fun _ hm ↦ (defectTerms_mem_props F Λ (E := D) (fun _ ↦ 0) hm).2.2

end ClosureDefect

private structure IsApproxStarHom {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
    (F : Finset D) (Λ : Finset ℂ) (ε : ℝ) (f : D → E) : Prop where
  norm_bdd : ∀ d : D, ‖f d‖ ≤ max ‖d‖ 1
  map_zero_lt : ‖f 0‖ < ε
  map_one_lt : ‖f 1 - 1‖ < ε
  map_add_lt : ∀ a ∈ F, ∀ b ∈ F, ‖f (a + b) - (f a + f b)‖ < ε
  map_mul_lt : ∀ a ∈ F, ∀ b ∈ F, ‖f (a * b) - f a * f b‖ < ε
  map_smul_lt : ∀ s ∈ Λ, ∀ a ∈ F, ‖f (s • a) - s • f a‖ < ε
  map_star_lt : ∀ a ∈ F, ‖f (star a) - star (f a)‖ < ε
  norm_Preserve_lt : ∀ a ∈ F, |‖f a‖ - ‖a‖| < ε

private lemma IsApproxStarHom.mono {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
    {F F' : Finset D} {Λ : Finset ℂ} {ε : ℝ} {f : D → E}
    (h : IsApproxStarHom F' Λ ε f) (hF : F ⊆ F') : IsApproxStarHom F Λ ε f :=
  ⟨h.norm_bdd, h.map_zero_lt, h.map_one_lt, fun a ha b hb ↦ h.map_add_lt a (hF ha) b (hF hb),
    fun a ha b hb ↦ h.map_mul_lt a (hF ha) b (hF hb), fun s hs a ha ↦ h.map_smul_lt s hs a (hF ha),
    fun a ha ↦ h.map_star_lt a (hF ha), fun a ha ↦ h.norm_Preserve_lt a (hF ha)⟩

private lemma isApproxStarHom_of_defectFormula_lt {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
    (F : Finset D) (Λ : Finset ℂ) {x : Fin (algClosureFinset F Λ).card → E}
    (hx : ∀ j, ‖x j‖ ≤ 1) {ε : ℝ} (hε : (defectFormula F Λ).eval E x < ε) :
    IsApproxStarHom F Λ ε (reconstructMap F Λ x) := by
  have hlt : ∀ {φ}, φ ∈ defectTerms F Λ → φ.eval E x < ε := fun hm ↦
    lt_of_mem_of_listSumFormula_eval_lt (fun _ h' ↦ (defectTerms_mem_props F Λ x h').2.1) hε hm
  let h := mem_algClosureFinset_rules F Λ
  refine ⟨norm_reconstructMap_le F Λ hx, ?_, ?_, fun a ha b hb ↦ ?_, fun a ha b hb ↦ ?_,
    fun s hs a ha ↦ ?_, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · simpa only [CStarFormula.eval_norm, scaledClosureTerm_eval] using
      hlt (φ := .norm (scaledClosureTerm F Λ 0 h.1)) (by simp [defectTerms])
  · simpa only [termDistFormula_eval, scaledClosureTerm_eval, CStarTerm.eval_one] using
      hlt (φ := termDistFormula (scaledClosureTerm F Λ 1 h.2.1) .one) (by simp [defectTerms])
  · have h2 := hlt (by
      simp only [defectTerms, List.mem_append]; left; left; left; left; right
      exact mem_map_attach (F ×ˢ F) (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩) _)
    simpa only [termDistFormula_eval, CStarTerm.eval_add, scaledClosureTerm_eval] using h2
  · have h3 := hlt (by
      simp only [defectTerms, List.mem_append]; left; left; left; right
      exact mem_map_attach (F ×ˢ F) (a, b) (Finset.mem_product.mpr ⟨ha, hb⟩) _)
    simpa only [termDistFormula_eval, CStarTerm.eval_mul, scaledClosureTerm_eval] using h3
  · have h4 := hlt (by
      simp only [defectTerms, List.mem_append]; left; left; right
      exact mem_map_attach (Λ ×ˢ F) (s, a) (Finset.mem_product.mpr ⟨hs, ha⟩) _)
    simpa only [termDistFormula_eval, CStarTerm.eval_smul, scaledClosureTerm_eval] using h4
  · have h5 := hlt (by
      simp only [defectTerms, List.mem_append]; left; right; exact mem_map_attach F a ha _)
    simpa only [termDistFormula_eval, CStarTerm.eval_star, scaledClosureTerm_eval] using h5
  · have h6 := hlt (by
      simp only [defectTerms, List.mem_append]; right; exact mem_map_attach F a ha _)
    simpa only [absNormSubConstFormula_eval, scaledClosureTerm_eval] using h6

section ApproxUltraproduct

variable {D : Type*} [CStarAlgebra D] {I : Type*} (ω : Ultrafilter I) {E : I → Type*}
  [∀ i, CStarAlgebra (E i)] (F : I → Finset D) (Λ : I → Finset ℂ) (ε : I → ℝ) (f : ∀ i, D → E i)

private noncomputable def ultraproductStarAlgHomOfApprox
    (hf : ∀ i, IsApproxStarHom (F i) (Λ i) (ε i) (f i))
    (hω : ∀ (F₀ : Finset D) (Λ₀ : Finset ℂ) {η : ℝ}, 0 < η →
      ∀ᶠ i in (ω : Filter I), F₀ ⊆ F i ∧ Λ₀ ⊆ Λ i ∧ ε i < η) :
    D →⋆ₐ[ℂ] CStarUltraproduct ω E :=
  let rep (d : D) : CStarLpProduct E :=
    CStarLpProduct.ofFun (fun i ↦ f i d) ⟨max ‖d‖ 1, fun i ↦ (hf i).norm_bdd d⟩
  have hmk_eq : ∀ (x y : CStarLpProduct E) (F₀ : Finset D) (Λ₀ : Finset ℂ),
      (∀ i, F₀ ⊆ F i → Λ₀ ⊆ Λ i → ‖x i - y i‖ < ε i) →
      CStarUltraproduct.mk ω x = CStarUltraproduct.mk ω y := fun x y F₀ Λ₀ hxy ↦ by
    rw [CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto, Metric.tendsto_nhds]
    intro η hη; filter_upwards [hω F₀ Λ₀ hη] with i ⟨hF, hΛ, hε⟩
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using (hxy i hF hΛ).trans hε
  have h_one : CStarUltraproduct.mk ω (rep 1) = 1 := by
    rw [← CStarUltraproduct.mk_one ω]; exact hmk_eq _ _ ∅ ∅ fun i _ _ ↦ (hf i).map_one_lt
  have h_smul : ∀ (c : ℂ) (d : D),
      CStarUltraproduct.mk ω (rep (c • d)) = c • CStarUltraproduct.mk ω (rep d) := fun c d ↦ by
    classical
    rw [← CStarUltraproduct.mk_smul ω]
    exact hmk_eq _ _ {d} {c} fun i hF hΛ ↦
      (hf i).map_smul_lt c (hΛ (Finset.mem_singleton_self c)) d (hF (Finset.mem_singleton_self d))
  { toFun := fun d ↦ CStarUltraproduct.mk ω (rep d)
    map_one' := h_one
    map_mul' := fun a b ↦ by
      classical rw [← CStarUltraproduct.mk_mul ω]; exact hmk_eq _ _ {a, b} ∅ fun i hF _ ↦
        (hf i).map_mul_lt a (hF (by simp)) b (hF (by simp))
    map_zero' := by
      rw [← CStarUltraproduct.mk_zero ω]; exact hmk_eq _ _ ∅ ∅ fun i _ _ ↦ by
        simpa [rep] using (hf i).map_zero_lt
    map_add' := fun a b ↦ by
      classical rw [← CStarUltraproduct.mk_add ω]; exact hmk_eq _ _ {a, b} ∅ fun i hF _ ↦
        (hf i).map_add_lt a (hF (by simp)) b (hF (by simp))
    commutes' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one, h_smul c 1, h_one, Algebra.algebraMap_eq_smul_one]
    map_star' := fun a ↦ by
      classical rw [← CStarUltraproduct.mk_star ω]; exact hmk_eq _ _ {a} ∅ fun i hF _ ↦
        (hf i).map_star_lt a (hF (Finset.mem_singleton_self a)) }

private lemma injective_ultraproductStarAlgHomOfApprox
    (hf : ∀ i, IsApproxStarHom (F i) (Λ i) (ε i) (f i))
    (hω : ∀ (F₀ : Finset D) (Λ₀ : Finset ℂ) {η : ℝ}, 0 < η →
      ∀ᶠ i in (ω : Filter I), F₀ ⊆ F i ∧ Λ₀ ⊆ Λ i ∧ ε i < η) :
    Function.Injective (ultraproductStarAlgHomOfApprox ω F Λ ε f hf hω) := by
  classical
  rw [injective_iff_map_eq_zero]; intro d hd
  have hnorm : ‖ultraproductStarAlgHomOfApprox ω F Λ ε f hf hω d‖ = ‖d‖ := by
    change ‖CStarUltraproduct.mk ω
      (CStarLpProduct.ofFun (fun i ↦ f i d) ⟨max ‖d‖ 1, fun i ↦ (hf i).norm_bdd d⟩)‖ = ‖d‖
    rw [CStarUltraproduct.norm_mk, ultralimitNorm_eq_iff_tendsto, Metric.tendsto_nhds]
    intro η hη; filter_upwards [hω {d} ∅ hη] with i ⟨hF, _, hε⟩
    rw [CStarLpProduct.ofFun_apply, Real.dist_eq]
    exact ((hf i).norm_Preserve_lt d (hF (Finset.mem_singleton_self d))).trans hε
  exact norm_eq_zero.mp (by rw [← hnorm, hd, norm_zero])

end ApproxUltraproduct

end DefectMachinery

/-! ### 3. Ultrapower characterization of existential embeddings and WEP of existentially closed
$C^*$-algebras -/

section UltrapowerCharacterizationAndWEP

universe u

private lemma exists_approx_hom_of_isExistentialCStarEmbedding
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (hι : IsExistentialCStarEmbedding ι) (F : Finset B) (C₀ : Finset A) (Λ : Finset ℂ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ f : B → A, IsApproxStarHom F Λ ε f ∧ ∀ c ∈ C₀, ‖f (ι c) - c‖ < ε := by
  classical
  let F' : Finset B := F ∪ C₀.image ι
  have hCF' : ∀ c ∈ C₀, ι c ∈ algClosureFinset F' Λ := fun c hc ↦
    (mem_algClosureFinset_rules F' Λ).2.2.1 _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem ι hc))
  let N : ℕ := (algClosureFinset F' Λ).card
  let M_c : ℕ := C₀.card
  let eC : C₀ ≃ Fin M_c := C₀.equivFin
  let diagTerm (c : {x // x ∈ C₀}) : CStarFormula (M_c + N) :=
    termDistFormula
      ((scaledClosureTerm F' Λ (ι c.val) (hCF' c.val c.property)).rename CStarFormula.idxBound)
      (.smul ((max ‖c.val‖ 1 : ℝ) : ℂ) (.var (CStarFormula.idxFree (eC c))))
  let θ₁ : CStarFormula (M_c + N) := (defectFormula F' Λ).rename CStarFormula.idxBound
  let θ₂ : CStarFormula (M_c + N) := listSumFormula (C₀.attach.toList.map diagTerm)
  let θ : CStarFormula (M_c + N) := addFormula θ₁ θ₂
  have hθ_qf : θ.IsQuantifierFree := addFormula_isQuantifierFree
    ((defectFormula_isQuantifierFree F' Λ).rename _)
    (listSumFormula_isQuantifierFree fun _ hm ↦ by
      rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; exact .norm _)
  let ρ_A : Fin M_c → A := fun r ↦
    (((max ‖(eC.symm r).val‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • (eC.symm r).val
  have hρ_A : ∀ r, ‖ρ_A r‖ ≤ 1 := fun _ ↦ norm_inv_max_norm_one_complex_smul _
  have hιρ_A : ∀ r, ‖(ι ∘ ρ_A) r‖ ≤ 1 := fun r ↦
    (NonUnitalStarAlgHom.norm_apply_le ι (ρ_A r)).trans (hρ_A r)
  have hθ_B : θ.eval B (CStarFormula.prependFin (canonTuple F' Λ) (ι ∘ ρ_A)) = 0 := by
    rw [addFormula_eval]
    have h1 : θ₁.eval B (CStarFormula.prependFin (canonTuple F' Λ) (ι ∘ ρ_A)) = 0 := by
      rw [CStarFormula.eval_rename, CStarFormula.prependFin_comp_idxBound,
        defectFormula_eval_canonTuple]
    have h2 : θ₂.eval B (CStarFormula.prependFin (canonTuple F' Λ) (ι ∘ ρ_A)) = 0 :=
      listSumFormula_eval_eq_zero _ fun _ hm ↦ by
        rcases List.mem_map.mp hm with ⟨c, _, rfl⟩; dsimp only [diagTerm]
        rw [termDistFormula_eval, CStarTerm.eval_rename, CStarFormula.prependFin_comp_idxBound,
          scaledClosureTerm_eval_canonTuple, CStarTerm.eval_smul, CStarTerm.eval_var,
          show CStarFormula.prependFin (canonTuple F' Λ) (ι ∘ ρ_A) (CStarFormula.idxFree (eC c)) =
              ι (ρ_A (eC c)) from
            congr_fun (CStarFormula.prependFin_comp_idxFree (canonTuple F' Λ) (ι ∘ ρ_A)) (eC c)]
        dsimp only [ρ_A]
        rw [eC.symm_apply_apply, ← map_smul, max_norm_one_smul_inv_smul, sub_self, norm_zero]
    rw [h1, h2, add_zero]
  have hsInf_A : (CStarFormula.sInfMany N θ).eval A ρ_A < ε := by
    rw [hι.2 M_c (CStarFormula.sInfMany N θ)
      (CStarFormula.isExistential_sInfMany (.of_isQuantifierFree hθ_qf)) ρ_A hρ_A]
    exact ((CStarFormula.sInfMany_eval_le θ hιρ_A (norm_canonTuple_le F' Λ)).trans
      hθ_B.le).trans_lt hε
  obtain ⟨x_A, hx_A, hlt⟩ := CStarFormula.exists_lt_of_sInfMany_eval_lt θ hsInf_A
  rw [addFormula_eval] at hlt
  have hθ₁_nn : 0 ≤ θ₁.eval A (CStarFormula.prependFin x_A ρ_A) := by
    rw [CStarFormula.eval_rename, CStarFormula.prependFin_comp_idxBound]
    exact defectFormula_eval_nonneg F' Λ x_A
  have hdiag_nn : ∀ ψ ∈ C₀.attach.toList.map diagTerm,
      0 ≤ ψ.eval A (CStarFormula.prependFin x_A ρ_A) :=
    fun _ hm ↦ by
      rcases List.mem_map.mp hm with ⟨_, _, rfl⟩; rw [termDistFormula_eval]; exact norm_nonneg _
  have hθ₂_nn : 0 ≤ θ₂.eval A (CStarFormula.prependFin x_A ρ_A) :=
    listSumFormula_eval_nonneg _ hdiag_nn
  have hdef_lt : (defectFormula F' Λ).eval A x_A < ε := by
    rw [← CStarFormula.prependFin_comp_idxBound x_A ρ_A, ← CStarFormula.eval_rename]; linarith
  refine ⟨reconstructMap F' Λ x_A,
    (isApproxStarHom_of_defectFormula_lt F' Λ hx_A hdef_lt).mono Finset.subset_union_left,
    fun c hc ↦ ?_⟩
  have hle := lt_of_mem_of_listSumFormula_eval_lt (ε := ε) hdiag_nn (by linarith)
    (mem_map_attach C₀ c hc diagTerm)
  dsimp only [diagTerm] at hle
  rw [termDistFormula_eval, CStarTerm.eval_rename, CStarFormula.prependFin_comp_idxBound,
    scaledClosureTerm_eval, CStarTerm.eval_smul, CStarTerm.eval_var,
    show CStarFormula.prependFin x_A ρ_A (CStarFormula.idxFree (eC ⟨c, hc⟩)) = ρ_A (eC ⟨c, hc⟩) from
      congr_fun (CStarFormula.prependFin_comp_idxFree x_A ρ_A) (eC ⟨c, hc⟩)] at hle
  dsimp only [ρ_A] at hle; rwa [eC.symm_apply_apply, max_norm_one_smul_inv_smul] at hle

/-- **Forward Ultrapower Characterization of Existential Embeddings**: if `ι : A →⋆ₐ[ℂ] B` is an
existential embedding between unital $C^*$-algebras in `Type u`, then there exist an index type
`I : Type u`, an ultrafilter `ω` on `I`, and an injective unital $*$-homomorphism
`φ : B →⋆ₐ[ℂ] CStarUltrapower ω A` such that `φ.comp ι = CStarUltrapower.diagStarAlgHom ω A`. -/
theorem exists_starAlgHom_cstarUltrapower_of_isExistentialCStarEmbedding
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (hι : IsExistentialCStarEmbedding ι) :
    ∃ (I : Type u) (ω : Ultrafilter I) (φ : B →⋆ₐ[ℂ] CStarUltrapower ω A),
      Function.Injective φ ∧
        φ.comp ι = CStarUltrapower.diagStarAlgHom ω A := by
  classical
  let I : Type u := Finset B × Finset A × Finset ℂ × ℕ
  let ω : Ultrafilter I := Ultrafilter.of Filter.atTop
  choose f hf_approx hf_diag using fun i : I ↦
    exists_approx_hom_of_isExistentialCStarEmbedding hι i.1 i.2.1 i.2.2.1
      (one_div_pos.mpr (by positivity : (0 : ℝ) < (i.2.2.2 : ℝ) + 1))
  have hω_approx : ∀ (F₀ : Finset B) (Λ₀ : Finset ℂ) {η : ℝ}, 0 < η →
      ∀ᶠ i : I in (ω : Filter I), F₀ ⊆ i.1 ∧ Λ₀ ⊆ i.2.2.1 ∧ 1 / ((i.2.2.2 : ℝ) + 1) < η :=
    fun F₀ Λ₀ {_} hη ↦ (eventually_prod4_atTop ω (Ultrafilter.of_le _) F₀ ∅ Λ₀ hη).mono
      fun _ ⟨h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩
  let φ : B →⋆ₐ[ℂ] CStarUltrapower ω A :=
    ultraproductStarAlgHomOfApprox ω (fun i ↦ i.1) (fun i ↦ i.2.2.1)
      (fun i ↦ 1 / ((i.2.2.2 : ℝ) + 1)) f hf_approx hω_approx
  refine ⟨I, ω, φ, injective_ultraproductStarAlgHomOfApprox ω _ _ _ f hf_approx hω_approx, ?_⟩
  ext c
  change CStarUltraproduct.mk ω
    (CStarLpProduct.ofFun (fun i ↦ f i (ι c)) ⟨max ‖ι c‖ 1, fun i ↦ (hf_approx i).norm_bdd _⟩) =
    CStarUltraproduct.mk ω (CStarLpProduct.diagStarAlgHom I A c)
  rw [CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto, Metric.tendsto_nhds]; intro η hη
  filter_upwards [eventually_prod4_atTop ω (Ultrafilter.of_le _) ∅ {c} ∅ hη] with i ⟨_, hC, _, hε⟩
  simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using
    (hf_diag i c (hC (Finset.mem_singleton_self c))).trans hε

/-- **Converse Ultrapower Characterization of Existential Embeddings**: if `ι : A →⋆ₐ[ℂ] B`
factors the diagonal ultrapower embedding `CStarUltrapower.diagStarAlgHom ω A` through an injective
unital $*$-homomorphism `φ : B →⋆ₐ[ℂ] CStarUltrapower ω A`, then `ι` is an existential
embedding. -/
theorem isExistentialCStarEmbedding_of_exists_starAlgHom_cstarUltrapower
    {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    {I : Type*} (ω : Ultrafilter I) (φ : B →⋆ₐ[ℂ] CStarUltrapower ω A)
    (hφ : Function.Injective φ)
    (hcomp : φ.comp ι = CStarUltrapower.diagStarAlgHom ω A) :
    IsExistentialCStarEmbedding ι := by
  have hι_inj : Function.Injective ι := fun _ _ h ↦
    CStarUltrapower.injective_diagStarAlgHom ω A <| by
      rw [← hcomp, StarAlgHom.comp_apply, StarAlgHom.comp_apply, h]
  refine ⟨hι_inj, fun n ψ hψ ρ hρ ↦ ?_⟩
  have hιρ : ∀ k, ‖(ι ∘ ρ) k‖ ≤ 1 := fun k ↦
    (NonUnitalStarAlgHom.norm_apply_le ι (ρ k)).trans (hρ k)
  have h1 := ψ.eval_starAlgHom_le_of_isExistential ι hι_inj hψ hρ
  have h2 := ψ.eval_starAlgHom_le_of_isExistential φ hφ hψ hιρ
  have hcomp_ρ : φ ∘ (ι ∘ ρ) = CStarUltrapower.diagStarAlgHom ω A ∘ ρ := by
    ext k; exact DFunLike.congr_fun hcomp (ρ k)
  rw [hcomp_ρ, CStarUltrapower.eval_formula_diagStarAlgHom ω A ψ hρ] at h2
  exact le_antisymm h2 h1

/-- **Ultrapower Characterization of Existential Embeddings**: a unital $*$-homomorphism
`ι : A →⋆ₐ[ℂ] B` between unital $C^*$-algebras in `Type u` is an existential embedding if and only
if there exist `I : Type u`, an ultrafilter `ω` on `I`, and an injective unital $*$-homomorphism
`φ : B →⋆ₐ[ℂ] CStarUltrapower ω A` such that `φ.comp ι = CStarUltrapower.diagStarAlgHom ω A`. -/
theorem isExistentialCStarEmbedding_iff_exists_starAlgHom_cstarUltrapower
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] (ι : A →⋆ₐ[ℂ] B) :
    IsExistentialCStarEmbedding ι ↔
      ∃ (I : Type u) (ω : Ultrafilter I) (φ : B →⋆ₐ[ℂ] CStarUltrapower ω A),
        Function.Injective φ ∧
          φ.comp ι = CStarUltrapower.diagStarAlgHom ω A :=
  ⟨exists_starAlgHom_cstarUltrapower_of_isExistentialCStarEmbedding,
    fun ⟨_, ω, φ, hφ, hcomp⟩ ↦
      isExistentialCStarEmbedding_of_exists_starAlgHom_cstarUltrapower ω φ hφ hcomp⟩

section PrivateUltrapowerBidual

variable {I : Type*} (ω : Ultrafilter I)

private noncomputable def lpToBidualPriv (A : Type*) [CStarAlgebra A] :
    UCPBidualMap (CStarLpProduct (fun _ : I ↦ A)) A :=
  UCPBidualMap.ultralimit ω fun i : I ↦
    UCPBidualMap.ofStarAlgHom (CStarLpProduct.projStarAlgHom (A := fun _ : I ↦ A) i)

private lemma norm_lpToBidualPriv_le {A : Type*} [CStarAlgebra A]
    (x : CStarLpProduct (fun _ : I ↦ A)) : ‖lpToBidualPriv ω A x‖ ≤ ultralimitNorm ω x := by
  refine ContinuousLinearMap.opNorm_le_bound _ (ultralimitNorm_nonneg ω x) fun f ↦ ?_
  refine le_of_tendsto_of_tendsto (UCPBidualMap.ultralimit_apply_eval_tendsto ω _ x f).norm
    ((tendsto_norm_ultralimitNorm ω x).mul_const ‖f‖)
    (Eventually.of_forall fun i ↦ (f.le_opNorm (x i)).trans_eq (mul_comm ‖f‖ ‖x i‖))

private noncomputable def ultrapowerToBidualLinPriv (A : Type*) [CStarAlgebra A] :
    CStarUltrapower ω A →ₗ[ℂ] Bidual A :=
  ((vanishingIdeal ω (fun _ : I ↦ A)).restrictScalars ℂ).liftQ
    (lpToBidualPriv ω A).toContinuousLinearMap.toLinearMap fun x hx ↦
      LinearMap.mem_ker.mpr <| norm_le_zero_iff.mp <|
        (norm_lpToBidualPriv_le ω x).trans ((mem_vanishingIdeal_iff ω).mp hx).le

private lemma norm_ultrapowerToBidualLinPriv_le {A : Type*} [CStarAlgebra A]
    (q : CStarUltrapower ω A) : ‖ultrapowerToBidualLinPriv ω A q‖ ≤ ‖q‖ := by
  obtain ⟨x, rfl⟩ := CStarUltraproduct.mk_surjective ω q
  rw [CStarUltraproduct.norm_mk]; exact norm_lpToBidualPriv_le ω x

private noncomputable def ultrapowerToBidualPriv (A : Type*) [CStarAlgebra A] :
    UCPBidualMap (CStarUltrapower ω A) A where
  toContinuousLinearMap := (ultrapowerToBidualLinPriv ω A).mkContinuous 1 fun q ↦ by
    simpa using norm_ultrapowerToBidualLinPriv_le ω q
  map_one' := by
    change ultrapowerToBidualLinPriv ω A 1 = evalBidual A 1
    rw [← CStarUltraproduct.mk_one ω]; exact (lpToBidualPriv ω A).map_one
  norm_apply_le' := norm_ultrapowerToBidualLinPriv_le ω
  map_matrix_nonneg' k M hM := by
    rw [StarOrderedRing.nonneg_iff] at hM
    change IsMatrixPositive k (CStarMatrix.mapₗ (ultrapowerToBidualLinPriv ω A) M)
    induction hM using AddSubmonoid.closure_induction with
    | mem _ hx =>
      rcases hx with ⟨S, rfl⟩
      choose X hX using fun r s : Fin k ↦ CStarUltraproduct.mk_surjective ω (S r s)
      let Xmat : CStarMatrix (Fin k) (Fin k) (CStarLpProduct (fun _ : I ↦ A)) :=
        CStarMatrix.ofMatrix (Matrix.of X)
      let qHom := (CStarUltraproduct.quotientStarAlgHom ω (fun _ : I ↦ A)).toNonUnitalStarAlgHom
      let _ := CStarAlgebra.spectralOrder (CStarLpProduct (fun _ : I ↦ A))
      let _ := CStarAlgebra.spectralOrderedRing (CStarLpProduct (fun _ : I ↦ A))
      have hSX : S = CStarMatrix.mapₙₐ qHom Xmat := by ext r s; exact (hX r s).symm
      have hmap : CStarMatrix.mapₗ (ultrapowerToBidualLinPriv ω A) (star S * S) =
          (star Xmat * Xmat).map (lpToBidualPriv ω A) := by rw [hSX, ← map_star, ← map_mul]; rfl
      rw [hmap]
      exact (lpToBidualPriv ω A).map_matrix_nonneg k (star Xmat * Xmat) (star_mul_self_nonneg Xmat)
    | zero => rw [map_zero]; exact isMatrixPositive_zero k
    | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy

private lemma ultrapowerToBidualPriv_diag {A : Type*} [CStarAlgebra A] (a : A) :
    ultrapowerToBidualPriv ω A (CStarUltrapower.diagStarAlgHom ω A a) = evalBidual A a :=
  UCPBidualMap.ultralimit_apply_eq_of_eventually_eq ω _
    (CStarLpProduct.diagStarAlgHom I A a) (evalBidual A a) (Eventually.of_forall fun _ ↦ rfl)

end PrivateUltrapowerBidual

/-- Every existential embedding between unital $C^*$-algebras in `Type u` is relatively weakly
injective. -/
theorem IsExistentialCStarEmbedding.isRelativelyWeaklyInjective
    {A B : Type u} [CStarAlgebra A] [CStarAlgebra B] {ι : A →⋆ₐ[ℂ] B}
    (hι : IsExistentialCStarEmbedding ι) : IsRelativelyWeaklyInjective ι := by
  obtain ⟨_, ω, φ, -, hcomp⟩ := exists_starAlgHom_cstarUltrapower_of_isExistentialCStarEmbedding hι
  refine ⟨(ultrapowerToBidualPriv ω A).compUCPMap (UCPMap.ofStarAlgHom φ), fun a ↦ ?_⟩
  have hdiag : φ (ι a) = CStarUltrapower.diagStarAlgHom ω A a := DFunLike.congr_fun hcomp a
  rw [UCPBidualMap.compUCPMap_apply, UCPMap.ofStarAlgHom_apply, hdiag, ultrapowerToBidualPriv_diag]

/-- Every existentially closed unital $C^*$-algebra has Lance's weak expectation property (WEP). -/
theorem IsExistentiallyClosedCStarAlgebra.hasWEP
    {A : Type u} [CStarAlgebra A] (hA : IsExistentiallyClosedCStarAlgebra A) : HasWEP A :=
  fun _ _ ι hι ↦ (hA.2 _ ι hι).isRelativelyWeaklyInjective

/-- Every existentially closed unital $C^*$-algebra has Kirchberg's QWEP. -/
theorem IsExistentiallyClosedCStarAlgebra.hasQWEP
    {A : Type u} [CStarAlgebra A] (hA : IsExistentiallyClosedCStarAlgebra A) : HasQWEP A :=
  hA.hasWEP.hasQWEP

end UltrapowerCharacterizationAndWEP

/-! ### 4. Elementary chains and $C^*$-inductive limits -/

section ElementaryChains

universe u v

section ChainHelpers

variable {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)] (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1))

private def chainHom (m : ℕ) : ∀ n, m ≤ n → (A m →⋆ₐ[ℂ] A n)
  | 0, h => (Nat.le_zero.mp h) ▸ StarAlgHom.id ℂ (A 0)
  | n + 1, h =>
    if hlt : m ≤ n then (f n).comp (chainHom m n hlt)
    else (Nat.le_antisymm h (Nat.lt_of_not_ge hlt)) ▸ StarAlgHom.id ℂ (A (n + 1))

private lemma chainHom_self (m : ℕ) : chainHom f m m le_rfl = StarAlgHom.id ℂ (A m) := by
  cases m <;> simp [chainHom]

private lemma chainHom_succ {m n : ℕ} (h : m ≤ n) :
    chainHom f m (n + 1) (Nat.le_succ_of_le h) = (f n).comp (chainHom f m n h) := by
  simp [chainHom, h]

private lemma chainHom_comp_f {m n : ℕ} (h : m + 1 ≤ n) (a : A m) :
    chainHom f (m + 1) n h (f m a) = chainHom f m n (Nat.le_of_succ_le h) a := by
  induction h with
  | refl => rw [chainHom_self, chainHom_succ f le_rfl, StarAlgHom.comp_apply, chainHom_self]; rfl
  | @step k hk ih =>
    rw [chainHom_succ f hk, chainHom_succ f (Nat.le_of_succ_le hk), StarAlgHom.comp_apply,
      StarAlgHom.comp_apply, ih]

private lemma chainHom_injective (hf : ∀ n, Function.Injective (f n)) {m n : ℕ} (h : m ≤ n) :
    Function.Injective (chainHom f m n h) := by
  induction h with
  | refl => rw [chainHom_self]; exact Function.injective_id
  | @step k hk ih => rw [chainHom_succ f hk]; exact (hf k).comp ih

private lemma chainHom_isElementary (hf : ∀ n, IsElementaryCStarEmbedding (f n))
    {m n : ℕ} (h : m ≤ n) : IsElementaryCStarEmbedding (chainHom f m n h) := by
  induction h with
  | refl => rw [chainHom_self]; exact .id (A m)
  | @step k hk ih => rw [chainHom_succ f hk]; exact (hf k).comp ih

private lemma cocone_comp_chainHom {A_inf : Type v} [CStarAlgebra A_inf]
    (j : ∀ n, A n →⋆ₐ[ℂ] A_inf) (hj : ∀ n, (j (n + 1)).comp (f n) = j n)
    {m n : ℕ} (h : m ≤ n) : (j n).comp (chainHom f m n h) = j m := by
  induction h with
  | refl => rw [chainHom_self]; ext; rfl
  | @step k hk ih => rw [chainHom_succ f hk, ← StarAlgHom.comp_assoc, hj k, ih]

end ChainHelpers

private lemma norm_sub_inv_max_norm_one_complex_smul {D : Type*} [CStarAlgebra D] (d : D) :
    ‖d - (((max ‖d‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • d‖ = max ‖d‖ 1 - 1 := by
  rw [Complex.coe_smul]
  rcases le_or_gt ‖d‖ 1 with hd | hd
  · rw [max_eq_right hd, inv_one, one_smul, sub_self, norm_zero, sub_self]
  · have hpos : 0 < ‖d‖ := zero_lt_one.trans hd
    have hsub : d - (‖d‖⁻¹ : ℝ) • d = (1 - ‖d‖⁻¹ : ℝ) • d := by rw [sub_smul, one_smul]
    have hnn : 0 ≤ 1 - ‖d‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hd.le)
    rw [max_eq_left hd.le, hsub, norm_smul, Real.norm_of_nonneg hnn, sub_mul, one_mul,
      inv_mul_cancel₀ hpos.ne']

private lemma exists_stage_eval_approx {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (hf : ∀ n, Function.Injective (f n))
    {A_inf : Type v} [CStarAlgebra A_inf] (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n)) (hj : ∀ n, (j (n + 1)).comp (f n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n))) {k : ℕ} (ψ : CStarFormula (k + 1))
    (ih : ∀ (m : ℕ) (ρ : Fin (k + 1) → A m),
      (∀ i, ‖ρ i‖ ≤ 1) → ψ.eval (A m) ρ = ψ.eval A_inf (j m ∘ ρ))
    (m : ℕ) {ρ : Fin k → A m} (hρ : ∀ i, ‖ρ i‖ ≤ 1) {z : A_inf} (hz : ‖z‖ ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (r : ℕ) (hmr : m ≤ r) (w : A r), ‖w‖ ≤ 1 ∧
      |ψ.eval (A r) (Fin.cons w (chainHom f m r hmr ∘ ρ)) -
        ψ.eval A_inf (Fin.cons z (j m ∘ ρ))| < ε := by
  obtain ⟨δ, hδ, huc⟩ := ψ.exists_delta_eval_sub_lt.{v} hε
  obtain ⟨_, hdist, hy⟩ := Metric.dense_iff.mp hdense z (δ / 2) (half_pos hδ)
  rcases Set.mem_iUnion.mp hy with ⟨r₀, w₀, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm] at hdist
  let x₀ : A_inf := j r₀ w₀
  have hx₀_norm : ‖x₀‖ < 1 + δ / 2 := by linarith [norm_le_norm_sub_add x₀ z]
  have hw₀_eq : ‖w₀‖ = ‖x₀‖ := (NonUnitalStarAlgHom.norm_map (j r₀) (hj_inj r₀) w₀).symm
  let w₁ : A r₀ := (((max ‖w₀‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • w₀
  have hjw₁ : j r₀ w₁ = (((max ‖x₀‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • x₀ := by rw [map_smul, hw₀_eq]
  have hmax : max ‖x₀‖ 1 < 1 + δ / 2 := max_lt hx₀_norm (by linarith)
  have hresc : ‖x₀ - j r₀ w₁‖ < δ / 2 := by
    rw [hjw₁, norm_sub_inv_max_norm_one_complex_smul]; linarith
  let r : ℕ := max m r₀; have hmr : m ≤ r := le_max_left m r₀
  have hr₀ : r₀ ≤ r := le_max_right m r₀; let w : A r := chainHom f r₀ r hr₀ w₁
  have hw : ‖w‖ ≤ 1 := by
    rw [NonUnitalStarAlgHom.norm_map (chainHom f r₀ r hr₀) (chainHom_injective f hf hr₀)]
    exact norm_inv_max_norm_one_complex_smul w₀
  have hjw_close : ‖j r w - z‖ < δ := by
    rw [show j r w = j r₀ w₁ from DFunLike.congr_fun (cocone_comp_chainHom f j hj hr₀) w₁]
    have hsp : j r₀ w₁ - z = -(x₀ - j r₀ w₁) + (x₀ - z) := by abel
    rw [hsp]; exact (norm_add_le _ _).trans_lt (by rw [norm_neg]; linarith)
  have hρ_r : ∀ i, ‖(chainHom f m r hmr ∘ ρ) i‖ ≤ 1 := fun i ↦ by
    simpa [NonUnitalStarAlgHom.norm_map (chainHom f m r hmr)
      (chainHom_injective f hf hmr)] using hρ i
  have hjρ : ∀ i, ‖(j m ∘ ρ) i‖ ≤ 1 := fun i ↦ by
    simpa [NonUnitalStarAlgHom.norm_map (j m) (hj_inj m)] using hρ i
  have hcons : j r ∘ Fin.cons w (chainHom f m r hmr ∘ ρ) = Fin.cons (j r w) (j m ∘ ρ) := by
    ext i; refine Fin.cases rfl (fun t ↦ ?_) i
    exact DFunLike.congr_fun (cocone_comp_chainHom f j hj hmr) (ρ t)
  refine ⟨r, hmr, w, hw, ?_⟩
  rw [ih r _ (CStarFormula.norm_finCons_le hρ_r hw), hcons]
  have hjrw : ‖j r w‖ ≤ 1 := by rwa [NonUnitalStarAlgHom.norm_map (j r) (hj_inj r)]
  exact huc A_inf (CStarFormula.norm_finCons_le hjρ hjrw) (CStarFormula.norm_finCons_le hjρ hz)
    (Fin.cases (by simpa using hjw_close) fun _ ↦ by simpa using hδ)

/-- **Directed-Union Preservation of Elementary Chains**: given a chain
`f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)` of elementary embeddings and injective unital $*$-homomorphisms
`j : ∀ n, A n →⋆ₐ[ℂ] A_inf` satisfying `(j (n + 1)).comp (f n) = j n` with dense union of ranges,
every `j n` is an elementary embedding. -/
theorem isElementaryCStarEmbedding_of_dense_iUnion_chain
    {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (hf : ∀ n, IsElementaryCStarEmbedding (f n))
    {A_inf : Type v} [CStarAlgebra A_inf] (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hj : ∀ n, (j (n + 1)).comp (f n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n))) (n : ℕ) :
    IsElementaryCStarEmbedding (j n) := by
  have hf_inj : ∀ m, Function.Injective (f m) := fun m ↦ (hf m).injective
  have hmain : ∀ {k : ℕ} (φ : CStarFormula k) (m : ℕ) (ρ : Fin k → A m),
      (∀ i, ‖ρ i‖ ≤ 1) → φ.eval (A m) ρ = φ.eval A_inf (j m ∘ ρ) := by
    intro k φ; induction φ with
    | norm t =>
      intro m ρ _
      rw [CStarFormula.eval_norm, CStarFormula.eval_norm, ← t.map_eval (j m) ρ,
        NonUnitalStarAlgHom.norm_map (j m) (hj_inj m)]
    | connective _ _ _ ih =>
      intro m ρ hρ; simp only [CStarFormula.eval_connective]; congr 1; ext i; exact ih i m ρ hρ
    | sSup ψ ih =>
      intro m ρ hρ
      have hjρ : ∀ i, ‖(j m ∘ ρ) i‖ ≤ 1 := fun i ↦ by
        simpa [NonUnitalStarAlgHom.norm_map (j m) (hj_inj m)] using hρ i
      rw [CStarFormula.eval_sSup, CStarFormula.eval_sSup]; apply le_antisymm
      · refine csSup_le (CStarFormula.image_unitBall_nonempty (A m) _) ?_
        rintro _ ⟨a, ha, rfl⟩; dsimp only
        have hja : ‖j m a‖ ≤ 1 := by rwa [NonUnitalStarAlgHom.norm_map (j m) (hj_inj m)]
        have hcons : j m ∘ Fin.cons a ρ = Fin.cons (j m a) (j m ∘ ρ) := by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [ih m (Fin.cons a ρ) (CStarFormula.norm_finCons_le hρ ha), hcons]
        exact le_csSup (ψ.bddAbove_image_unitBall A_inf hjρ) ⟨j m a, hja, rfl⟩
      · refine csSup_le (CStarFormula.image_unitBall_nonempty A_inf _) ?_
        rintro _ ⟨z, hz, rfl⟩; dsimp only
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨r, hmr, w, hw, hclose⟩ :=
          exists_stage_eval_approx f hf_inj j hj_inj hj hdense ψ ih m hρ hz hε
        have hρ_r : ∀ i, ‖(chainHom f m r hmr ∘ ρ) i‖ ≤ 1 := fun i ↦ by
          simpa [NonUnitalStarAlgHom.norm_map (chainHom f m r hmr)
            (chainHom_injective f hf_inj hmr)] using hρ i
        have helem := chainHom_isElementary f hf hmr _ (.sSup ψ) ρ hρ
        have hle_sup : ψ.eval (A r) (Fin.cons w (chainHom f m r hmr ∘ ρ)) ≤
            (CStarFormula.sSup ψ).eval (A r) (chainHom f m r hmr ∘ ρ) :=
          le_csSup (ψ.bddAbove_image_unitBall (A r) hρ_r) ⟨w, hw, rfl⟩
        rw [← CStarFormula.eval_sSup]; linarith [(abs_sub_lt_iff.mp hclose).2]
    | sInf ψ ih =>
      intro m ρ hρ
      have hjρ : ∀ i, ‖(j m ∘ ρ) i‖ ≤ 1 := fun i ↦ by
        simpa [NonUnitalStarAlgHom.norm_map (j m) (hj_inj m)] using hρ i
      rw [CStarFormula.eval_sInf, CStarFormula.eval_sInf]; apply le_antisymm
      · refine le_csInf (CStarFormula.image_unitBall_nonempty A_inf _) ?_
        rintro _ ⟨z, hz, rfl⟩; dsimp only
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨r, hmr, w, hw, hclose⟩ :=
          exists_stage_eval_approx f hf_inj j hj_inj hj hdense ψ ih m hρ hz hε
        have hρ_r : ∀ i, ‖(chainHom f m r hmr ∘ ρ) i‖ ≤ 1 := fun i ↦ by
          simpa [NonUnitalStarAlgHom.norm_map (chainHom f m r hmr)
            (chainHom_injective f hf_inj hmr)] using hρ i
        have helem := chainHom_isElementary f hf hmr _ (.sInf ψ) ρ hρ
        have hinf_le : (CStarFormula.sInf ψ).eval (A r) (chainHom f m r hmr ∘ ρ) ≤
            ψ.eval (A r) (Fin.cons w (chainHom f m r hmr ∘ ρ)) :=
          csInf_le (ψ.bddBelow_image_unitBall (A r) hρ_r) ⟨w, hw, rfl⟩
        rw [← CStarFormula.eval_sInf]; linarith [(abs_sub_lt_iff.mp hclose).1]
      · refine le_csInf (CStarFormula.image_unitBall_nonempty (A m) _) ?_
        rintro _ ⟨a, ha, rfl⟩; dsimp only
        have hja : ‖j m a‖ ≤ 1 := by rwa [NonUnitalStarAlgHom.norm_map (j m) (hj_inj m)]
        have hcons : j m ∘ Fin.cons a ρ = Fin.cons (j m a) (j m ∘ ρ) := by
          ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        rw [ih m (Fin.cons a ρ) (CStarFormula.norm_finCons_le hρ ha), hcons]
        exact csInf_le (ψ.bddBelow_image_unitBall A_inf hjρ) ⟨j m a, hja, rfl⟩
  exact fun _ φ ρ hρ ↦ hmain φ n ρ hρ

/-- Under the hypotheses of `isElementaryCStarEmbedding_of_dense_iUnion_chain`, every stage `A n`
is elementarily equivalent to `A_inf`. -/
theorem elementarilyEquivalent_of_dense_iUnion_chain
    {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (hf : ∀ n, IsElementaryCStarEmbedding (f n))
    {A_inf : Type v} [CStarAlgebra A_inf] (j : ∀ n, A n →⋆ₐ[ℂ] A_inf)
    (hj_inj : ∀ n, Function.Injective (j n))
    (hj : ∀ n, (j (n + 1)).comp (f n) = j n)
    (hdense : Dense (⋃ n, Set.range (j n))) (n : ℕ) :
    ElementarilyEquivalent (A n) A_inf :=
  (isElementaryCStarEmbedding_of_dense_iUnion_chain f hf j hj_inj hj hdense
    n).elementarilyEquivalent

private lemma coe_iSup_of_monotone_subalgebra {B : Type*} [CStarAlgebra B]
    (C : ℕ → StarSubalgebra ℂ B) (hC : Monotone C) :
    ((⨆ k, C k : StarSubalgebra ℂ B) : Set B) = ⋃ k, (C k : Set B) := by
  let U : StarSubalgebra ℂ B :=
    { carrier := ⋃ k, (C k : Set B)
      mul_mem' := fun ha hb ↦ by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩; rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨max i j, mul_mem (hC (le_max_left i j) hi)
          (hC (le_max_right i j) hj)⟩
      add_mem' := fun ha hb ↦ by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩; rcases Set.mem_iUnion.mp hb with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨max i j, add_mem (hC (le_max_left i j) hi)
          (hC (le_max_right i j) hj)⟩
      algebraMap_mem' := fun c ↦ Set.mem_iUnion.mpr ⟨0, algebraMap_mem (C 0) c⟩
      star_mem' := fun ha ↦ by
        rcases Set.mem_iUnion.mp ha with ⟨i, hi⟩; exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩ }
  have heq : (⨆ k, C k) = U :=
    le_antisymm (iSup_le fun k _ hx ↦ Set.mem_iUnion.mpr ⟨k, hx⟩) fun _ hx ↦ by
      rcases Set.mem_iUnion.mp hx with ⟨k, hk⟩; exact le_iSup C k hk
  rw [heq]; rfl

private def starAlgHomCodRestrict {D E : Type*} [CStarAlgebra D] [CStarAlgebra E]
    (φ : D →⋆ₐ[ℂ] E) (S : StarSubalgebra ℂ E) (hle : φ.range ≤ S) : D →⋆ₐ[ℂ] S where
  toFun d := ⟨φ d, hle ⟨d, rfl⟩⟩
  map_one' := Subtype.ext (map_one φ)
  map_mul' x y := Subtype.ext (map_mul φ x y)
  map_zero' := Subtype.ext (map_zero φ)
  map_add' x y := Subtype.ext (map_add φ x y)
  commutes' c := Subtype.ext (φ.commutes c)
  map_star' x := Subtype.ext (map_star φ x)

/-- **Concrete $C^*$-Inductive Limit in `Type u`**: every chain `f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)` of
injective unital $*$-homomorphisms in `Type u` admits a unital $C^*$-algebra inductive limit
`A_inf : Type u` equipped with injective unital $*$-homomorphisms `j : ∀ n, A n →⋆ₐ[ℂ] A_inf`
satisfying `(j (n + 1)).comp (f n) = j n` and `Dense (⋃ n, Set.range (j n))`. -/
theorem exists_cstarInductiveLimit
    {A : ℕ → Type u} [∀ n, CStarAlgebra (A n)]
    (f : ∀ n, A n →⋆ₐ[ℂ] A (n + 1)) (hf : ∀ n, Function.Injective (f n)) :
    ∃ (A_inf : Type u) (_ : CStarAlgebra A_inf) (j : ∀ n, A n →⋆ₐ[ℂ] A_inf),
      (∀ n, Function.Injective (j n)) ∧
      (∀ n, (j (n + 1)).comp (f n) = j n) ∧
      Dense (⋃ n, Set.range (j n)) := by
  let Idx : Type u := ULift.{u} ℕ
  let Fam : Idx → Type u := fun k ↦ A k.down
  let F₀ : Filter Idx := Filter.comap ULift.down Filter.atTop
  have hF₀ : F₀.NeBot := Filter.comap_neBot fun {s} hs ↦ by
    obtain ⟨n, hn⟩ := Filter.nonempty_of_mem hs; exact ⟨ULift.up n, hn⟩
  let ω : Ultrafilter Idx := Ultrafilter.of F₀
  have htail : ∀ m : ℕ, {k : Idx | m ≤ k.down} ∈ (ω : Filter Idx) := fun m ↦
    Ultrafilter.of_le F₀ (Filter.mem_comap.mpr ⟨Set.Ici m, Filter.Ici_mem_atTop m, Set.Subset.rfl⟩)
  let seqLp (m : ℕ) (a : A m) : CStarLpProduct Fam :=
    CStarLpProduct.ofFun (fun k : Idx ↦ if h : m ≤ k.down then chainHom f m k.down h a else 0)
      ⟨‖a‖, fun k ↦ by
        split_ifs with h
        · exact (NonUnitalStarAlgHom.norm_map (chainHom f m k.down h)
            (chainHom_injective f hf h) a).le
        · simp⟩
  have hmk_eq : ∀ {x y : CStarLpProduct Fam} (m : ℕ),
      (∀ k : Idx, m ≤ k.down → x k = y k) →
      CStarUltraproduct.mk ω x = CStarUltraproduct.mk ω y := fun m hxy ↦ by
    rw [CStarUltraproduct.mk_eq_iff, ultralimitNorm_eq_iff_tendsto]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [htail m] with k hk; simp [hxy k hk]
  let jAux (m : ℕ) : A m →⋆ₐ[ℂ] CStarUltraproduct ω Fam :=
    { toFun := fun a ↦ CStarUltraproduct.mk ω (seqLp m a)
      map_one' := by
        rw [← CStarUltraproduct.mk_one ω]; exact hmk_eq m fun _ hk ↦ by simp [seqLp, hk]
      map_mul' := fun _ _ ↦ by
        rw [← CStarUltraproduct.mk_mul ω]; exact hmk_eq m fun _ hk ↦ by simp [seqLp, hk]
      map_zero' := by rw [← CStarUltraproduct.mk_zero ω]; exact hmk_eq m fun _ _ ↦ by simp [seqLp]
      map_add' := fun _ _ ↦ by
        rw [← CStarUltraproduct.mk_add ω]; exact hmk_eq m fun _ hk ↦ by simp [seqLp, hk]
      commutes' := fun c ↦ by
        rw [← CStarUltraproduct.mk_algebraMap ω]; refine hmk_eq m fun k hk ↦ ?_
        simp only [seqLp, CStarLpProduct.ofFun_apply, CStarLpProduct.algebraMap_apply, hk,
          ↓reduceDIte]; exact (chainHom f m k.down hk).commutes c
      map_star' := fun a ↦ by
        rw [← CStarUltraproduct.mk_star ω]; refine hmk_eq m fun k hk ↦ ?_
        simp only [seqLp, CStarLpProduct.ofFun_apply, CStarLpProduct.star_apply, hk, ↓reduceDIte]
        exact map_star (chainHom f m k.down hk) a }
  have hjAux_norm : ∀ (m : ℕ) (a : A m), ‖jAux m a‖ = ‖a‖ := fun m a ↦ by
    change ‖CStarUltraproduct.mk ω (seqLp m a)‖ = ‖a‖
    rw [CStarUltraproduct.norm_mk, ultralimitNorm_eq_iff_tendsto]
    refine tendsto_const_nhds.congr' ?_; filter_upwards [htail m] with k hk
    simp [seqLp, hk,
      NonUnitalStarAlgHom.norm_map (chainHom f m k.down hk) (chainHom_injective f hf hk)]
  have hjAux_comp : ∀ (m : ℕ) (a : A m), jAux (m + 1) (f m a) = jAux m a := fun m a ↦
    hmk_eq (m + 1) fun k hk ↦ by
      simp only [seqLp, CStarLpProduct.ofFun_apply, hk, Nat.le_of_succ_le hk, ↓reduceDIte]
      exact chainHom_comp_f f hk a
  let S_inf : StarSubalgebra ℂ (CStarUltraproduct ω Fam) :=
    (⨆ m : ℕ, (jAux m).range).topologicalClosure
  let instInf : CStarAlgebra S_inf :=
    StarSubalgebra.cstarAlgebra S_inf (h_closed := StarSubalgebra.isClosed_topologicalClosure _)
  let _ : CStarAlgebra S_inf := instInf
  let j : ∀ m, A m →⋆ₐ[ℂ] S_inf := fun m ↦ starAlgHomCodRestrict (jAux m) S_inf
    ((le_iSup (fun n ↦ (jAux n).range) m).trans (StarSubalgebra.le_topologicalClosure _))
  have hj_inj : ∀ m, Function.Injective (j m) := fun m ↦ by
    rw [injective_iff_map_eq_zero]; intro a ha
    have hv : (j m a : CStarUltraproduct ω Fam) = 0 := congr_arg Subtype.val ha
    have h0 : ‖jAux m a‖ = 0 := by simpa [j, starAlgHomCodRestrict] using congr_arg norm hv
    exact norm_eq_zero.mp (by rw [← hjAux_norm m a, h0])
  have hmono : Monotone fun m ↦ (jAux m).range :=
    monotone_nat_of_le_succ fun m _ ⟨a, ha⟩ ↦ ⟨f m a, (hjAux_comp m a).trans ha⟩
  have hS_coe : (S_inf : Set (CStarUltraproduct ω Fam)) =
      closure (⋃ m : ℕ, ((jAux m).range : Set _)) := by
    rw [StarSubalgebra.topologicalClosure_coe, coe_iSup_of_monotone_subalgebra _ hmono]
  refine ⟨S_inf, instInf, j, hj_inj, fun m ↦ by ext a; exact hjAux_comp m a,
    Metric.dense_iff.mpr fun x r hr ↦ ?_⟩
  have hx : (x : CStarUltraproduct ω Fam) ∈ closure (⋃ m : ℕ, ((jAux m).range : Set _)) := by
    rw [← hS_coe]; exact x.property
  obtain ⟨_, hy, hdist⟩ := Metric.mem_closure_iff.mp hx r hr
  rcases Set.mem_iUnion.mp hy with ⟨m, a, rfl⟩
  exact ⟨j m a, Metric.mem_ball.mpr (by rwa [Subtype.dist_eq, dist_comm]),
    Set.mem_iUnion.mpr ⟨m, a, rfl⟩⟩

/-- Sharpness witness: on the constant chain $\mathbb{C} \times \mathbb{C}$, the first coordinate
projection `projStarAlgHom 0 : CStarLpProduct (fun _ : Fin 2 ↦ ℂ) →⋆ₐ[ℂ] ℂ` commutes with the
identity elementary embeddings and has surjective (hence dense) range, yet is not an elementary
embedding because it is not injective. -/
theorem not_isElementaryCStarEmbedding_projStarAlgHom :
    ¬ IsElementaryCStarEmbedding
        (CStarLpProduct.projStarAlgHom (A := fun _ : Fin 2 ↦ ℂ) 0) := by
  intro h
  let x : CStarLpProduct (fun _ : Fin 2 ↦ ℂ) :=
    CStarLpProduct.ofFun (fun i ↦ if i = 0 then 0 else 1) ⟨1, fun i ↦ by split_ifs <;> simp⟩
  have hx0 : CStarLpProduct.projStarAlgHom (A := fun _ : Fin 2 ↦ ℂ) 0 x =
      CStarLpProduct.projStarAlgHom (A := fun _ : Fin 2 ↦ ℂ) 0 0 := by simp [x]
  have h1 := congr_arg (fun y : CStarLpProduct (fun _ : Fin 2 ↦ ℂ) ↦ y 1) (h.injective hx0)
  simp [x] at h1

end ElementaryChains

/-! ### 5. Continuous Chang–Łoś–Suszko preservation theorem -/

section ChangLosSuszko

universe u

private def closeSSup : ∀ {n : ℕ}, CStarFormula n → CStarSentence
  | 0, φ => φ
  | _ + 1, φ => closeSSup (.sSup φ)

private lemma isForallExists_closeSSup :
    ∀ {n : ℕ} (φ : CStarFormula n), φ.IsForallExists → (closeSSup φ).IsForallExists
  | 0, _, hφ => hφ
  | _ + 1, φ, hφ => isForallExists_closeSSup (.sSup φ) (.sSup hφ)

private lemma eval_le_closeSSup {E : Type*} [CStarAlgebra E] :
    ∀ {n : ℕ} (φ : CStarFormula n) {x : Fin n → E}, (∀ j, ‖x j‖ ≤ 1) →
      φ.eval E x ≤ (closeSSup φ).eval E
  | 0, _, x, _ => by have hx : x = Fin.elim0 := Subsingleton.elim _ _; subst hx; exact le_rfl
  | n + 1, φ, x, hx => by
    have hx' : ∀ j : Fin n, ‖(x ∘ Fin.succ) j‖ ≤ 1 := fun j ↦ hx j.succ
    have hcons : Fin.cons (x 0) (x ∘ Fin.succ) = x := by
      ext j; exact Fin.cases rfl (fun _ ↦ rfl) j
    have h1 : φ.eval E x ≤ (CStarFormula.sSup φ).eval E (x ∘ Fin.succ) := by
      rw [← hcons]; exact le_csSup (φ.bddAbove_image_unitBall E hx') ⟨x 0, hx 0, rfl⟩
    exact h1.trans (eval_le_closeSSup (.sSup φ) hx')

private lemma closeSSup_eval_le {E : Type*} [CStarAlgebra E] :
    ∀ {n : ℕ} (φ : CStarFormula n) {c : ℝ},
      (∀ x : Fin n → E, (∀ j, ‖x j‖ ≤ 1) → φ.eval E x ≤ c) → (closeSSup φ).eval E ≤ c
  | 0, _, _, h => h Fin.elim0 fun j ↦ j.elim0
  | _ + 1, φ, _, h =>
    closeSSup_eval_le (.sSup φ) fun x' hx' ↦ by
      refine csSup_le (CStarFormula.image_unitBall_nonempty E _) ?_
      rintro _ ⟨a, ha, rfl⟩; dsimp only
      exact h (Fin.cons a x') (CStarFormula.norm_finCons_le hx' ha)

private lemma exists_isExistential_listMin {n : ℕ} {φ₀ : CStarFormula n} (hφ₀ : φ₀.IsExistential) :
    ∀ (L : List (CStarFormula n)), (∀ ψ ∈ L, ψ.IsExistential) →
      ∃ χ : CStarFormula n, χ.IsExistential ∧
        ∀ (E : Type*) [CStarAlgebra E] (ρ : Fin n → E), (∀ j, ‖ρ j‖ ≤ 1) →
          (χ.eval E ρ ≤ φ₀.eval E ρ ∧ ∀ ψ ∈ L, χ.eval E ρ ≤ ψ.eval E ρ) ∧
          ∀ {b : ℝ}, b ≤ φ₀.eval E ρ → (∀ ψ ∈ L, b ≤ ψ.eval E ρ) → b ≤ χ.eval E ρ
  | [], _ => ⟨φ₀, hφ₀, fun _ _ _ _ ↦ ⟨⟨le_rfl, fun _ hm ↦ nomatch hm⟩, fun hb _ ↦ hb⟩⟩
  | ψ :: L, hL => by
    obtain ⟨χ', hχ', hprop'⟩ :=
      exists_isExistential_listMin hφ₀ L fun θ hm ↦ hL θ (List.mem_cons_of_mem _ hm)
    obtain ⟨χ, hχ, hmin⟩ := (hL ψ List.mem_cons_self).exists_min hχ'
    refine ⟨χ, hχ, fun E _ ρ hρ ↦ ?_⟩
    rw [hmin E ρ hρ]; obtain ⟨⟨hle₀, hleL⟩, hglb⟩ := hprop' E ρ hρ
    refine ⟨⟨(min_le_right _ _).trans hle₀, fun θ hm ↦ ?_⟩, fun hb₀ hbL ↦
      le_min (hbL ψ List.mem_cons_self) (hglb hb₀ fun θ hm ↦ hbL θ (List.mem_cons_of_mem _ hm))⟩
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hleL θ hm')

private structure CStarCarrier : Type (u + 1) where
  carrier : Type u
  inst : CStarAlgebra carrier

private instance (X : CStarCarrier.{u}) : CStarAlgebra X.carrier := X.inst

private structure ExReq (M : Type u) [CStarAlgebra M] where
  arity : ℕ
  form : CStarFormula arity
  hex : form.IsExistential
  tup : Fin arity → M
  htup : ∀ j, ‖tup j‖ ≤ 1

private lemma exists_cls_approx_witness
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop}
    {M : Type u} [CStarAlgebra M]
    (hM : ∀ σ : CStarSentence, σ.IsForallExists →
      (∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ.eval A) →
      (∀ (B : Type u) [CStarAlgebra B], P B → σ.eval B = 0) → σ.eval M = 0)
    (F : Finset M) (Λ : Finset ℂ) (Ψ : Finset (ExReq M)) (m : ℕ) :
    ∃ (B_i : CStarCarrier.{u}) (f : M → B_i.carrier),
      P B_i.carrier ∧ IsApproxStarHom F Λ (1 / ((m : ℝ) + 1)) f ∧
      (∀ d : M, ‖d‖ ≤ 1 → ‖f d‖ ≤ 1) ∧
      ∀ r ∈ Ψ, r.form.eval M r.tup - 1 / ((m : ℝ) + 1) < r.form.eval B_i.carrier (f ∘ r.tup) := by
  classical
  let ε : ℝ := 1 / ((m : ℝ) + 1)
  have hε : 0 < ε := by positivity
  let F_i : Finset M := F ∪ Ψ.biUnion fun r ↦ Finset.univ.image r.tup
  have hΨ_mem : ∀ r ∈ Ψ, ∀ j, r.tup j ∈ algClosureFinset F_i Λ := fun r hr j ↦
    (mem_algClosureFinset_rules F_i Λ).2.2.1 _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_image_of_mem r.tup (Finset.mem_univ j)⟩))
  let N : ℕ := (algClosureFinset F_i Λ).card
  let defFactor : CStarFormula N :=
    .connective (fun v : Fin 1 → ℝ ↦ max 0 (ε - v 0)) (by fun_prop)
      (fun _ ↦ defectFormula F_i Λ)
  have hdef_ex : defFactor.IsExistential :=
    .of_isQuantifierFree (.connective _ _ _ fun _ ↦ defectFormula_isQuantifierFree F_i Λ)
  choose γ hγ_ex hγ_eval using fun p : { r // r ∈ Ψ } ↦
    (p.val.hex.rename fun j ↦ (algClosureFinset F_i Λ).equivFin
      ⟨p.val.tup j, hΨ_mem p.val p.property j⟩).exists_max_zero_sub_const
          (p.val.form.eval M p.val.tup - ε / 2)
  obtain ⟨χ, hχ_ex, hχ_prop⟩ := exists_isExistential_listMin hdef_ex (Ψ.attach.toList.map γ)
    fun _ hm ↦ by rcases List.mem_map.mp hm with ⟨p, _, rfl⟩; exact hγ_ex p
  let σ_i : CStarSentence := closeSSup χ
  have hσ_ae : σ_i.IsForallExists := isForallExists_closeSSup χ (.of_isExistential hχ_ex)
  have hσ_nonneg : ∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ_i.eval A := fun A _ ↦ by
    have h0_le : 0 ≤ χ.eval A (fun _ ↦ 0) :=
      (hχ_prop A (fun _ ↦ 0) (fun _ ↦ by simp)).2 (le_max_left 0 _) fun _ hm ↦ by
        rcases List.mem_map.mp hm with ⟨p, _, rfl⟩
        rw [hγ_eval p A (fun _ ↦ 0) (fun _ ↦ by simp)]; exact le_max_left 0 _
    exact h0_le.trans (eval_le_closeSSup χ fun _ ↦ by simp)
  by_contra hnone; push Not at hnone
  have hσ_zero_P : ∀ (B' : Type u) [CStarAlgebra B'], P B' → σ_i.eval B' = 0 := by
    intro B' _ hPB'; apply le_antisymm _ (hσ_nonneg B')
    refine closeSSup_eval_le χ fun x hx ↦ ?_
    obtain ⟨⟨hle_def, hle_list⟩, _⟩ := hχ_prop B' x hx
    by_cases hdef : ε ≤ (defectFormula F_i Λ).eval B' x
    · refine hle_def.trans ?_
      change max 0 (ε - (defectFormula F_i Λ).eval B' x) ≤ 0; rw [max_eq_left (by linarith)]
    · push Not at hdef
      have happroxF :=
        (isApproxStarHom_of_defectFormula_lt F_i Λ hx hdef).mono Finset.subset_union_left
      have hunit : ∀ d : M, ‖d‖ ≤ 1 → ‖reconstructMap F_i Λ x d‖ ≤ 1 := fun d hd ↦
        (norm_reconstructMap_le F_i Λ hx d).trans (max_eq_right hd).le
      obtain ⟨r₀, hr₀, hle_r₀⟩ :=
        hnone ⟨B', ‹CStarAlgebra B'›⟩ (reconstructMap F_i Λ x) hPB' happroxF hunit
      have htup_eq : (reconstructMap F_i Λ x ∘ r₀.tup) =
          (x ∘ fun j ↦ (algClosureFinset F_i Λ).equivFin ⟨r₀.tup j, hΨ_mem r₀ hr₀ j⟩) :=
        funext fun j ↦ reconstructMap_of_norm_le_one F_i Λ x (hΨ_mem r₀ hr₀ j) (r₀.htup j)
      rw [htup_eq] at hle_r₀
      change r₀.form.eval B' _ ≤ r₀.form.eval M r₀.tup - ε at hle_r₀
      refine (hle_list (γ ⟨r₀, hr₀⟩) (mem_map_attach Ψ r₀ hr₀ γ)).trans ?_
      rw [hγ_eval ⟨r₀, hr₀⟩ B' x hx, CStarFormula.eval_rename]; dsimp only
      exact (max_eq_left (by linarith)).le
  have hσ_M_zero : σ_i.eval M = 0 := hM σ_i hσ_ae hσ_nonneg hσ_zero_P
  have hσ_M_pos : ε / 2 ≤ σ_i.eval M := by
    refine ((hχ_prop M (canonTuple F_i Λ) (norm_canonTuple_le F_i Λ)).2 ?_ ?_).trans
      (eval_le_closeSSup χ (norm_canonTuple_le F_i Λ))
    · change ε / 2 ≤ max 0 (ε - (defectFormula F_i Λ).eval M (canonTuple F_i Λ))
      rw [defectFormula_eval_canonTuple, sub_zero]; exact le_max_of_le_right (by linarith)
    · intro _ hm
      rcases List.mem_map.mp hm with ⟨p, _, rfl⟩
      rw [hγ_eval p M (canonTuple F_i Λ) (norm_canonTuple_le F_i Λ), CStarFormula.eval_rename]
      have htup : (canonTuple F_i Λ ∘ fun j ↦ (algClosureFinset F_i Λ).equivFin
          ⟨p.val.tup j, hΨ_mem p.val p.property j⟩) = p.val.tup :=
        funext fun j ↦ canonTuple_apply_of_norm_le_one F_i Λ (hΨ_mem p.val p.property j)
            (p.val.htup j)
      rw [htup]; exact le_max_of_le_right (by linarith)
  linarith

private lemma exists_existentialEmbedding_of_forallExistsTheory
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} (hAx : IsAxiomatizableClass P)
    {M : Type u} [CStarAlgebra M]
    (hM : ∀ σ : CStarSentence, σ.IsForallExists →
      (∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ.eval A) →
      (∀ (B : Type u) [CStarAlgebra B], P B → σ.eval B = 0) → σ.eval M = 0) :
    ∃ (B : CStarCarrier.{u}) (e : M →⋆ₐ[ℂ] B.carrier),
      P B.carrier ∧ IsExistentialCStarEmbedding e := by
  classical
  let I : Type u := Finset M × Finset ℂ × Finset (ExReq M) × ℕ
  let ω : Ultrafilter I := Ultrafilter.of Filter.atTop
  choose B_i f_i hPB_i hf_approx hf_unit hf_ex using fun i : I ↦
    exists_cls_approx_witness hM i.1 i.2.1 i.2.2.1 i.2.2.2
  let E : I → Type u := fun i ↦ (B_i i).carrier
  have hω_approx : ∀ (F₀ : Finset M) (Λ₀ : Finset ℂ) {η : ℝ}, 0 < η →
      ∀ᶠ i : I in (ω : Filter I), F₀ ⊆ i.1 ∧ Λ₀ ⊆ i.2.1 ∧ 1 / ((i.2.2.2 : ℝ) + 1) < η :=
    fun F₀ Λ₀ {_} hη ↦ (eventually_prod4_atTop ω (Ultrafilter.of_le _) F₀ Λ₀ ∅ hη).mono
      fun _ ⟨h1, h2, _, h4⟩ ↦ ⟨h1, h2, h4⟩
  let B : CStarCarrier.{u} := ⟨CStarUltraproduct ω E, inferInstance⟩
  let e : M →⋆ₐ[ℂ] B.carrier :=
    ultraproductStarAlgHomOfApprox ω (fun i ↦ i.1) (fun i ↦ i.2.1)
      (fun i ↦ 1 / ((i.2.2.2 : ℝ) + 1)) f_i hf_approx hω_approx
  have he_inj : Function.Injective e :=
    injective_ultraproductStarAlgHomOfApprox ω _ _ _ f_i hf_approx hω_approx
  have hPB : P B.carrier := hAx.isSemanticallyAxiomatizableClass.cstarUltraproduct ω E hPB_i
  refine ⟨B, e, hPB, he_inj, fun n ψ hψ ρ hρ ↦ ?_⟩
  apply le_antisymm _ (ψ.eval_starAlgHom_le_of_isExistential e he_inj hψ hρ)
  let req : ExReq M := ⟨n, ψ, hψ, ρ, hρ⟩
  let xLp : Fin n → CStarLpProduct E := fun j ↦
    CStarLpProduct.ofFun (fun i ↦ f_i i (ρ j)) ⟨max ‖ρ j‖ 1, fun i ↦ (hf_approx i).norm_bdd _⟩
  have hxLp : ∀ j i, ‖xLp j i‖ ≤ 1 := fun j i ↦ hf_unit i (ρ j) (hρ j)
  have he_comp : (e ∘ ρ) = fun j ↦ CStarUltraproduct.mk ω (xLp j) := rfl
  rw [he_comp]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have ht := ψ.tendsto_eval_cstarUltraproduct ω E xLp hxLp
  refine ge_of_tendsto (ht.add (tendsto_const_nhds (x := η))) ?_
  filter_upwards [eventually_prod4_atTop ω (Ultrafilter.of_le _) ∅ ∅ {req} hη] with
    i ⟨_, _, hΨ, hε⟩
  have hgt := hf_ex i req (hΨ (Finset.mem_singleton_self req))
  change ψ.eval M ρ ≤ ψ.eval (E i) (f_i i ∘ ρ) + η
  linarith

private noncomputable def forallExistsConseq (P : ∀ (A : Type u) [CStarAlgebra A], Prop) :
    Set CStarSentence :=
  { σ : CStarSentence | (σ.IsForallExists ∧ ∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ.eval A) ∧
      ∀ (B : Type u) [CStarAlgebra B], P B → σ.eval B = 0 }

private structure SandwichStep (P : ∀ (A : Type u) [CStarAlgebra A], Prop)
    (A₀ : CStarCarrier.{u}) : Type (u + 1) where
  B₀ : CStarCarrier.{u}
  A₁ : CStarCarrier.{u}
  e : A₀.carrier →⋆ₐ[ℂ] B₀.carrier
  g : B₀.carrier →⋆ₐ[ℂ] A₁.carrier
  hP : P B₀.carrier
  hg_inj : Function.Injective g
  helem : IsElementaryCStarEmbedding (g.comp e)
  hTh : forallExistsConseq P ⊆ cstarTheory A₁.carrier

private noncomputable def chooseSandwichStep
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} (hAx : IsAxiomatizableClass P)
    (A₀ : CStarCarrier.{u}) (hA₀ : forallExistsConseq P ⊆ cstarTheory A₀.carrier) :
    SandwichStep P A₀ :=
  Classical.choice <| by
    have hM : ∀ σ : CStarSentence, σ.IsForallExists →
        (∀ (A : Type u) [CStarAlgebra A], 0 ≤ σ.eval A) →
        (∀ (B : Type u) [CStarAlgebra B], P B → σ.eval B = 0) → σ.eval A₀.carrier = 0 :=
      fun σ h1 hnn h2 ↦ mem_cstarTheory_iff.mp (hA₀ ⟨⟨h1, hnn⟩, h2⟩)
    obtain ⟨B₀, e, hPB₀, he_ex⟩ := exists_existentialEmbedding_of_forallExistsTheory hAx hM
    obtain ⟨_, ω, g, hg_inj, hcomp⟩ :=
      exists_starAlgHom_cstarUltrapower_of_isExistentialCStarEmbedding he_ex
    exact ⟨⟨B₀, ⟨CStarUltrapower ω A₀.carrier, inferInstance⟩, e, g, hPB₀, hg_inj,
      hcomp ▸ CStarUltrapower.isElementaryCStarEmbedding_diagStarAlgHom ω A₀.carrier,
      (elementarilyEquivalent_iff_cstarTheory_eq.mp
        (CStarUltrapower.elementarilyEquivalent ω A₀.carrier).symm) ▸ hA₀⟩⟩

private noncomputable def clsStateSeq
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} (hAx : IsAxiomatizableClass P)
    (M₀ : CStarCarrier.{u}) (hM₀ : forallExistsConseq P ⊆ cstarTheory M₀.carrier) :
    ℕ → Σ A₀ : CStarCarrier.{u}, PLift (forallExistsConseq P ⊆ cstarTheory A₀.carrier)
  | 0 => ⟨M₀, ⟨hM₀⟩⟩
  | n + 1 =>
    let s := clsStateSeq hAx M₀ hM₀ n; let st := chooseSandwichStep hAx s.1 s.2.down
    ⟨st.A₁, ⟨st.hTh⟩⟩

/-- **Continuous Chang–Łoś–Suszko theorem**: every axiomatizable class of unital
$C^*$-algebras in `Type u` that is closed under directed unions of closed $*$-subalgebras is
$\forall\exists$-axiomatizable. -/
theorem isForallExistsAxiomatizableClass_of_isClosedUnderDirectedSubalgebras
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop}
    (hAx : IsAxiomatizableClass P) (hDir : IsClosedUnderDirectedSubalgebras P) :
    IsForallExistsAxiomatizableClass P := by
  refine ⟨forallExistsConseq P, fun _ hσ ↦ hσ.1,
    fun M _ ↦ ⟨fun hPM σ hσ ↦ mem_cstarTheory_iff.mpr (hσ.2 M hPM), fun hM ↦ ?_⟩⟩
  let state := clsStateSeq hAx ⟨M, inferInstance⟩ hM
  let A (n : ℕ) := (state n).1.carrier; let _ (n : ℕ) := (state n).1.inst
  let st (n : ℕ) := chooseSandwichStep hAx (state n).1 (state n).2.down
  let B (n : ℕ) := (st n).B₀.carrier; let _ (n : ℕ) := (st n).B₀.inst
  let e (n : ℕ) := (st n).e; let g (n : ℕ) := (st n).g
  let f (n : ℕ) := (g n).comp (e n)
  have hf_elem : ∀ n, IsElementaryCStarEmbedding (f n) := fun n ↦ (st n).helem
  obtain ⟨A_inf, instInf, j, hj_inj, hj_comp, hdense⟩ :=
    exists_cstarInductiveLimit f fun n ↦ (hf_elem n).injective
  let _ : CStarAlgebra A_inf := instInf
  have hj0_elem :=
    isElementaryCStarEmbedding_of_dense_iUnion_chain f hf_elem j hj_inj hj_comp hdense 0
  let k (n : ℕ) := (j (n + 1)).comp (g n)
  have hk_inj : ∀ n, Function.Injective (k n) := fun n ↦ (hj_inj (n + 1)).comp (st n).hg_inj
  let C (n : ℕ) := (k n).range
  have hC_mono : Monotone C := monotone_nat_of_le_succ fun n x ⟨b, hb⟩ ↦
    ⟨e (n + 1) (g n b), (DFunLike.congr_fun (hj_comp (n + 1)) (g n b)).trans hb⟩
  let ℱ : Set (StarSubalgebra ℂ A_inf) := Set.range C
  have hℱ_dir : DirectedOn (· ≤ ·) ℱ := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    exact ⟨C (max n₁ n₂), ⟨max n₁ n₂, rfl⟩,
      hC_mono (le_max_left n₁ n₂), hC_mono (le_max_right n₁ n₂)⟩
  have hℱ_dense : Dense (⋃ D ∈ ℱ, (D : Set A_inf)) := hdense.mono fun _ hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨n, a, rfl⟩
    exact Set.mem_iUnion₂.mpr ⟨C n, ⟨n, rfl⟩, e n a, DFunLike.congr_fun (hj_comp n) a⟩
  have hℱ_P : ∀ D ∈ ℱ, ∃ hD : IsClosed (D : Set A_inf),
      @P D (StarSubalgebra.cstarAlgebra D (h_closed := hD)) := by
    rintro _ ⟨n, rfl⟩
    have hclosed : IsClosed (C n : Set A_inf) := (AddMonoidHomClass.isometry_of_norm (k n)
      (NonUnitalStarAlgHom.norm_map (k n) (hk_inj n))).isUniformInducing.isComplete_range.isClosed
    let _ : CStarAlgebra (C n) := StarSubalgebra.cstarAlgebra (C n) (h_closed := hclosed)
    let Φ : B n ≃⋆ₐ[ℂ] C n := StarAlgEquiv.ofBijective (starAlgHomCodRestrict (k n) (C n) le_rfl)
      ⟨fun _ _ hxy ↦ hk_inj n (congr_arg Subtype.val hxy), fun ⟨_, b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩
    exact ⟨hclosed, hAx.isSemanticallyAxiomatizableClass.of_starAlgEquiv Φ (st n).hP⟩
  exact (hAx.of_elementarilyEquivalent hj0_elem.elementarilyEquivalent).mpr
    (hDir A_inf ℱ hℱ_dir hℱ_dense hℱ_P)

/-- A class `P` of unital $C^*$-algebras in `Type u` is $\forall\exists$-axiomatizable iff it is
axiomatizable and closed under directed unions of closed $*$-subalgebras. -/
theorem isForallExistsAxiomatizableClass_iff_isClosedUnderDirectedSubalgebras
    {P : ∀ (A : Type u) [CStarAlgebra A], Prop} :
    IsForallExistsAxiomatizableClass P ↔
      IsAxiomatizableClass P ∧ IsClosedUnderDirectedSubalgebras P :=
  ⟨fun h ↦ ⟨h.isAxiomatizableClass, h.isClosedUnderDirectedSubalgebras⟩,
    fun ⟨hAx, hDir⟩ ↦ isForallExistsAxiomatizableClass_of_isClosedUnderDirectedSubalgebras hAx hDir⟩

end ChangLosSuszko
end CStarAlgebra
end
