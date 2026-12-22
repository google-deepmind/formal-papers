module

public import PaperLib.Analysis.BooleanFunction.SpectralDecomposition
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.Perm

import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean Functions, Polynomial Degree, and Dictators on the Symmetric Group

Point-evaluation cosets, $\{0, 1\}$-valued coordinate indicators $x_{ij}(\pi)$, uniform
expectation and probability on `Equiv.Perm α`, polynomial degree, linear functions and dictators,
the Ellis–Friedgut–Pilpel theorem (*J. Amer. Math. Soc.* 24 (2011), 649–682; Filmus, *Discrete
Analysis* 2021:25), and the Kindler–Safra stability conjecture with its degree-zero base case.

## Main declarations
- `permCoset`, `disjoint_permCoset_iff`, `permCoord`, `symExpect`, `symProb`, `HasPermDegreeLE`.
- `IsPermLinear`, `isPermLinear_iff_hasPermDegreeLE_one`, `IsPermDictator`,
  `isPermDictator_iff_disjoint_coset_sum`, `ellis_friedgut_pilpel`.
- `KindlerSafraPermConjecture`, `KindlerSafraPermConjectureFull`,
  `kindlerSafraPermConjecture_zero`, `exists_degree_two_boolean_not_dictator`.

## References

* Yuval Filmus, *Boolean functions on $S_n$ which are nearly linear*, arXiv:2107.07833 (2021)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace BooleanFunction
open scoped BigOperators

/-- Scoped `Fintype` structure on `Equiv.Perm α` over `[Fintype α]` without `[DecidableEq α]`. -/
scoped instance (priority := 900) instFintypePerm {α : Type*} [Fintype α] :
    Fintype (Equiv.Perm α) := by classical exact fintypePerm

/-! ### Point-Evaluation Cosets and Coordinate Indicators -/
section CosetsAndCoords
variable {α : Type*}
private lemma extend_perm_step (σ : Equiv.Perm α) (S : Finset α) (a b : α)
    (ha : a ∉ S) (hb : ∀ x ∈ S, σ x ≠ b) :
    ∃ τ : Equiv.Perm α, (∀ x ∈ S, τ x = σ x) ∧ τ a = b := by
  classical exact ⟨σ.trans (Equiv.swap (σ a) b), fun x hx ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ ha (σ.injective h ▸ hx)) (hb x hx), by simp⟩

private lemma exists_perm_two (i₁ i₂ j₁ j₂ : α) (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    ∃ π : Equiv.Perm α, π i₁ = j₁ ∧ π i₂ = j₂ := by
  classical
  obtain ⟨τ, hk, h₂⟩ := extend_perm_step (Equiv.swap i₁ j₁) {i₁} i₂ j₂ (by simp [hi.symm])
    fun x hx ↦ by rw [Finset.mem_singleton.mp hx, Equiv.swap_apply_left]; exact hj
  exact ⟨τ, (hk i₁ (by simp)).trans (Equiv.swap_apply_left i₁ j₁), h₂⟩

private lemma exists_perm_three (a₁ a₂ i c₁ c₂ c₃ : α) (ha : a₁ ≠ a₂) (hi₁ : i ≠ a₁)
    (hi₂ : i ≠ a₂) (hc₁₂ : c₁ ≠ c₂) (hc₁₃ : c₁ ≠ c₃) (hc₂₃ : c₂ ≠ c₃) :
    ∃ π : Equiv.Perm α, π a₁ = c₁ ∧ π a₂ = c₂ ∧ π i = c₃ := by
  classical
  obtain ⟨σ₂, h₁, h₂⟩ := exists_perm_two a₁ a₂ c₁ c₂ ha hc₁₂
  obtain ⟨σ₃, hk, h₃⟩ := extend_perm_step σ₂ {a₁, a₂} i c₃ (by simp [hi₁, hi₂]) fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx <;>
      [skip; rw [Finset.mem_singleton.mp hx]] <;> simp [h₁, h₂, hc₁₃, hc₂₃]
  exact ⟨σ₃, (hk a₁ (by simp)).trans h₁, (hk a₂ (by simp)).trans h₂, h₃⟩

/-- The point-evaluation coset $\{\pi \in \mathrm{Perm}(\alpha) \mid \pi(i) = j\}$. -/
def permCoset (i j : α) : Set (Equiv.Perm α) := {π | π i = j}

lemma permCoset_def (i j : α) : permCoset i j = {π : Equiv.Perm α | π i = j} := by rfl

@[simp, grind =] lemma mem_permCoset_iff {i j : α} {π : Equiv.Perm α} :
    π ∈ permCoset i j ↔ π i = j := by rfl

theorem permCoset_nonempty (i j : α) : (permCoset i j).Nonempty := by
  classical exact ⟨Equiv.swap i j, Equiv.swap_apply_left i j⟩

/-- Distinct point-evaluation cosets are disjoint iff they share a row or share a column. -/
theorem disjoint_permCoset_iff {p q : α × α} (hpq : p ≠ q) :
    Disjoint (permCoset p.1 p.2) (permCoset q.1 q.2) ↔ p.1 = q.1 ∨ p.2 = q.2 := by
  refine ⟨fun hdisj ↦ by_contra fun hne ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨π, h₁, h₂⟩ := exists_perm_two p.1 q.1 p.2 q.2 (not_or.mp hne).1 (not_or.mp hne).2
    exact Set.disjoint_left.mp hdisj (mem_permCoset_iff.mpr h₁) (mem_permCoset_iff.mpr h₂)
  · rcases h with h₁ | h₂ <;> refine Set.disjoint_left.mpr fun π hπp hπq ↦ hpq ?_
    · exact Prod.ext h₁ ((mem_permCoset_iff.mp hπp).symm.trans (h₁ ▸ mem_permCoset_iff.mp hπq))
    · exact Prod.ext (π.injective ((mem_permCoset_iff.mp hπp).trans
        (h₂.trans (mem_permCoset_iff.mp hπq).symm))) h₂

theorem not_disjoint_permCoset_iff {p q : α × α} :
    (p ≠ q ∧ ¬ Disjoint (permCoset p.1 p.2) (permCoset q.1 q.2)) ↔ p.1 ≠ q.1 ∧ p.2 ≠ q.2 := by
  by_cases hpq : p = q <;> [subst hpq; skip] <;> simp [*, disjoint_permCoset_iff, not_or]

/-- The $\{0, 1\}$-valued coordinate indicator $x_{ij}(\pi) := \mathbf{1}_{\pi(i) = j}$. -/
def permCoord (i j : α) (π : Equiv.Perm α) : ℝ := by classical exact if π i = j then 1 else 0

lemma permCoord_def (i j : α) : permCoord i j =
    fun π : Equiv.Perm α ↦ by classical exact if π i = j then 1 else 0 := by rfl

@[grind =] lemma permCoord_apply (i j : α) (π : Equiv.Perm α) :
    permCoord i j π = by classical exact if π i = j then 1 else 0 := by rfl

lemma permCoord_of_eq {i j : α} {π : Equiv.Perm α} (h : π i = j) : permCoord i j π = 1 := by
  classical simp [permCoord_apply, h]

lemma permCoord_of_ne {i j : α} {π : Equiv.Perm α} (h : π i ≠ j) : permCoord i j π = 0 := by
  classical simp [permCoord_apply, h]

@[simp, grind =] lemma permCoord_apply_self (i : α) (π : Equiv.Perm α) :
    permCoord i (π i) π = 1 := permCoord_of_eq rfl

theorem isBooleanValued_permCoord (i j : α) : IsBooleanValued (permCoord i j) := fun π ↦ by
  rw [permCoord_apply]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

@[simp, grind =] theorem permCoord_sq (i j : α) (π : Equiv.Perm α) :
    permCoord i j π ^ 2 = permCoord i j π := (isBooleanValued_permCoord i j).sq_eq_self π

theorem permCoord_symm (i j : α) (π : Equiv.Perm α) : permCoord i j π.symm = permCoord j i π := by
  classical simp [permCoord_apply, π.symm_apply_eq, eq_comm]

@[simp] theorem sum_permCoord_right [Fintype α] (i : α) (π : Equiv.Perm α) :
    ∑ j : α, permCoord i j π = 1 := by classical simp [permCoord_apply]

@[simp] theorem sum_permCoord_left [Fintype α] (j : α) (π : Equiv.Perm α) :
    ∑ i : α, permCoord i j π = 1 := by
  simp_rw [← permCoord_symm j _ π]; exact sum_permCoord_right j π.symm

private lemma sum_mul_permCoord_right [Fintype α] (c : α → ℝ) (i : α) (π : Equiv.Perm α) :
    ∑ j : α, c j * permCoord i j π = c (π i) := by classical simp [permCoord_apply]
end CosetsAndCoords

/-! ### Uniform Expectation, Uniform Probability, and Coordinate Moments -/
section ExpectationAndMoments
variable {α : Type*} [Fintype α]
private lemma card_perm_pos_real : (0 : ℝ) < (Fintype.card (Equiv.Perm α) : ℝ) :=
  let _ : Nonempty (Equiv.Perm α) := ⟨1⟩; Nat.cast_pos.mpr Fintype.card_pos

/-- Uniform expectation $\mathbb{E}_{\pi}[f(\pi)]$ on the finite symmetric group. -/
def symExpect (f : Equiv.Perm α → ℝ) : ℝ :=
  (∑ π : Equiv.Perm α, f π) / (Fintype.card (Equiv.Perm α) : ℝ)

lemma symExpect_def : symExpect (α := α) =
    fun f ↦ (∑ π : Equiv.Perm α, f π) / (Fintype.card (Equiv.Perm α) : ℝ) := by rfl

lemma symExpect_apply (f : Equiv.Perm α → ℝ) :
    symExpect f = (∑ π : Equiv.Perm α, f π) / (Fintype.card (Equiv.Perm α) : ℝ) := by rfl

@[simp] lemma symExpect_const (c : ℝ) : symExpect (fun _ : Equiv.Perm α ↦ c) = c := by
  rw [symExpect_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ c card_perm_pos_real.ne']

@[simp] lemma symExpect_zero : symExpect (0 : Equiv.Perm α → ℝ) = 0 := symExpect_const 0

lemma symExpect_add (f g : Equiv.Perm α → ℝ) :
    symExpect (fun π ↦ f π + g π) = symExpect f + symExpect g := by
  simp only [symExpect_apply, Finset.sum_add_distrib, add_div]

lemma symExpect_sub (f g : Equiv.Perm α → ℝ) :
    symExpect (fun π ↦ f π - g π) = symExpect f - symExpect g := by
  simp only [symExpect_apply, Finset.sum_sub_distrib, sub_div]

lemma symExpect_smul (c : ℝ) (f : Equiv.Perm α → ℝ) :
    symExpect (fun π ↦ c * f π) = c * symExpect f := by
  simp only [symExpect_apply, ← Finset.mul_sum, mul_div_assoc]

@[simp] lemma symExpect_neg (f : Equiv.Perm α → ℝ) : symExpect (fun π ↦ -f π) = -symExpect f := by
  simp only [symExpect_apply, Finset.sum_neg_distrib, neg_div]

lemma symExpect_sum {ι : Type*} (s : Finset ι) (f : ι → Equiv.Perm α → ℝ) :
    symExpect (fun π ↦ ∑ i ∈ s, f i π) = ∑ i ∈ s, symExpect (f i) := by
  simp only [symExpect_apply, div_eq_mul_inv, ← Finset.sum_mul]; rw [Finset.sum_comm]

lemma symExpect_nonneg {f : Equiv.Perm α → ℝ} (hf : ∀ π, 0 ≤ f π) : 0 ≤ symExpect f :=
  div_nonneg (Finset.sum_nonneg fun π _ ↦ hf π) card_perm_pos_real.le

lemma symExpect_mono {f g : Equiv.Perm α → ℝ} (hfg : ∀ π, f π ≤ g π) :
    symExpect f ≤ symExpect g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun π _ ↦ hfg π) card_perm_pos_real.le

lemma abs_symExpect_le (f : Equiv.Perm α → ℝ) : |symExpect f| ≤ symExpect (fun π ↦ |f π|) := by
  rw [symExpect_apply, symExpect_apply, abs_div, abs_of_pos card_perm_pos_real]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) card_perm_pos_real.le

/-- Second-moment inequality $(\mathbb{E}[f])^2 \le \mathbb{E}[f^2]$ on `Equiv.Perm α`. -/
theorem sq_symExpect_le_symExpect_sq (f : Equiv.Perm α → ℝ) :
    symExpect f ^ 2 ≤ symExpect (fun π ↦ f π ^ 2) := by
  have h0 := symExpect_nonneg (α := α) fun π ↦ sq_nonneg (f π - symExpect f)
  rw [show (fun π ↦ (f π - symExpect f) ^ 2) = fun π ↦
    (f π ^ 2 - 2 * symExpect f * f π) + symExpect f ^ 2 by ext π; ring,
    symExpect_add, symExpect_sub, symExpect_const] at h0
  linarith [symExpect_smul (2 * symExpect f) f]

theorem symExpect_comp_equiv (e : Equiv.Perm α ≃ Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    symExpect (fun π ↦ f (e π)) = symExpect f := by
  rw [symExpect_apply, symExpect_apply, Fintype.sum_equiv e _ f fun _ ↦ rfl]

lemma symExpect_inv (f : Equiv.Perm α → ℝ) : symExpect (fun π ↦ f π⁻¹) = symExpect f :=
  symExpect_comp_equiv (Equiv.inv (Equiv.Perm α)) f

lemma symExpect_mul_left (σ : Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    symExpect (fun π ↦ f (σ * π)) = symExpect f := symExpect_comp_equiv (Equiv.mulLeft σ) f

lemma symExpect_mul_right (σ : Equiv.Perm α) (f : Equiv.Perm α → ℝ) :
    symExpect (fun π ↦ f (π * σ)) = symExpect f := symExpect_comp_equiv (Equiv.mulRight σ) f

/-- Uniform probability $\mathbb{P}_{\pi}[P(\pi)] := \mathbb{E}_{\pi}[\mathbf{1}_{P(\pi)}]$. -/
def symProb (P : Equiv.Perm α → Prop) : ℝ :=
  symExpect (fun π ↦ by classical exact if P π then 1 else 0)

lemma symProb_def (P : Equiv.Perm α → Prop) :
    symProb P = symExpect (fun π ↦ by classical exact if P π then 1 else 0) := by rfl

lemma symProb_eq_card_filter_div (P : Equiv.Perm α → Prop) [DecidablePred P] :
    symProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card (Equiv.Perm α) : ℝ) := by
  rw [symProb_def, symExpect_apply]; congr 1; rw [Finset.card_filter, Nat.cast_sum]
  exact (Finset.sum_congr rfl fun π _ ↦ by by_cases h : P π <;> simp [h]).symm

@[simp] lemma symProb_false : symProb (fun _ : Equiv.Perm α ↦ False) = 0 := by simp [symProb_def]

@[simp] lemma symProb_true : symProb (fun _ : Equiv.Perm α ↦ True) = 1 := by simp [symProb_def]

lemma symProb_nonneg (P : Equiv.Perm α → Prop) : 0 ≤ symProb P :=
  symExpect_nonneg fun _ ↦ by split_ifs <;> norm_num

lemma symProb_le_one (P : Equiv.Perm α → Prop) : symProb P ≤ 1 :=
  (symExpect_mono (g := fun _ ↦ 1) fun _ ↦ by split_ifs <;> norm_num).trans_eq (symExpect_const 1)

lemma symProb_mono {P Q : Equiv.Perm α → Prop} (h : ∀ π, P π → Q π) : symProb P ≤ symProb Q :=
  symExpect_mono fun π ↦ by by_cases hp : P π <;> [simp [hp, h π hp]; split_ifs <;> norm_num]

lemma symProb_or_le (P Q : Equiv.Perm α → Prop) :
    symProb (fun π ↦ P π ∨ Q π) ≤ symProb P + symProb Q := by
  rw [symProb_def, symProb_def, symProb_def, ← symExpect_add]
  exact symExpect_mono fun π ↦ by by_cases hp : P π <;> by_cases hq : Q π <;> simp [hp, hq]

lemma symProb_not (P : Equiv.Perm α → Prop) : symProb (fun π ↦ ¬ P π) = 1 - symProb P := by
  rw [symProb_def, symProb_def, ← symExpect_const (α := α) 1, ← symExpect_sub]
  congr 1; ext π; by_cases hp : P π <;> simp [hp]

theorem symProb_comp_equiv (e : Equiv.Perm α ≃ Equiv.Perm α) (P : Equiv.Perm α → Prop) :
    symProb (fun π ↦ P (e π)) = symProb P := by
  rw [symProb_def, symProb_def]
  exact symExpect_comp_equiv e (fun π ↦ by classical exact if P π then 1 else 0)

theorem IsBooleanValued.symExpect_eq_symProb_eq_one {f : Equiv.Perm α → ℝ}
    (hf : IsBooleanValued f) : symExpect f = symProb (fun π ↦ f π = 1) := by
  rw [symProb_def]; congr 1; ext π; rcases isBooleanValued_iff.mp hf π with h | h <;> simp [h]

theorem IsBooleanValued.symExpect_sub_sq_eq_symProb_ne {f g : Equiv.Perm α → ℝ}
    (hf : IsBooleanValued f) (hg : IsBooleanValued g) :
    symExpect (fun π ↦ (f π - g π) ^ 2) = symProb (fun π ↦ f π ≠ g π) := by
  rw [symProb_def]; congr 1; ext π; rcases isBooleanValued_iff.mp hf π with h | h <;>
    rcases isBooleanValued_iff.mp hg π with g | g <;> simp [h, g]

/-- Exact first moment $\mathbb{E}_{\pi}[x_{ij}(\pi)] = 1 / |\alpha|$ on a nonempty finite set. -/
theorem symExpect_permCoord (i j : α) :
    symExpect (permCoord i j) = 1 / (Fintype.card α : ℝ) := by
  classical
  have hsym : ∀ k : α, symExpect (permCoord i k) = symExpect (permCoord i j) := fun k ↦ by
    rw [← symExpect_mul_left (Equiv.swap j k) (permCoord i j)]; congr 1; ext π
    simp [permCoord_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_eq_iff]
  have hsum : ∑ k : α, symExpect (permCoord i k) = 1 := by
    rw [← symExpect_sum]; simp_rw [sum_permCoord_right]; exact symExpect_const 1
  simp_rw [hsym, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hcard : (Fintype.card α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨i⟩).ne'
  exact eq_div_of_mul_eq hcard (by linarith)

theorem symProb_apply_eq (i j : α) :
    symProb (fun π : Equiv.Perm α ↦ π i = j) = 1 / (Fintype.card α : ℝ) := symExpect_permCoord i j

theorem symExpect_permCoord_mul_eq_zero_of_same_row {i j₁ j₂ : α} (hj : j₁ ≠ j₂) :
    symExpect (fun π ↦ permCoord i j₁ π * permCoord i j₂ π) = 0 := by
  convert symExpect_zero (α := α) with π
  by_cases h : π i = j₁ <;> [simp [permCoord_of_eq h, permCoord_of_ne (h ▸ hj)];
    simp [permCoord_of_ne h]]

theorem symExpect_permCoord_mul_eq_zero_of_same_col {i₁ i₂ j : α} (hi : i₁ ≠ i₂) :
    symExpect (fun π ↦ permCoord i₁ j π * permCoord i₂ j π) = 0 := by
  convert symExpect_zero (α := α) with π
  by_cases h : π i₁ = j <;> [simp [permCoord_of_eq h, permCoord_of_ne fun h' ↦
    hi (π.injective (h.trans h'.symm))]; simp [permCoord_of_ne h]]

/-- Exact second moment $\mathbb{E}[x_{i_1 j_1} x_{i_2 j_2}] = 1 / (|\alpha|(|\alpha| - 1))$. -/
theorem symExpect_permCoord_mul_of_ne {i₁ i₂ j₁ j₂ : α} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    symExpect (fun π ↦ permCoord i₁ j₁ π * permCoord i₂ j₂ π) =
      1 / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  classical
  let m := symExpect (fun π ↦ permCoord i₁ j₁ π * permCoord i₂ j₂ π)
  have hval : ∀ k₁ k₂ : α, symExpect (fun π ↦ permCoord i₁ k₁ π * permCoord i₂ k₂ π) =
      m - if k₂ = k₁ then m else 0 := fun k₁ k₂ ↦ by
    by_cases hk : k₂ = k₁; · subst hk; simp [symExpect_permCoord_mul_eq_zero_of_same_col hi]
    obtain ⟨τ, hτ₁, hτ₂⟩ := exists_perm_two k₁ k₂ j₁ j₂ (Ne.symm hk) hj
    simp only [hk, ite_false, sub_zero, m,
      ← symExpect_mul_left τ (fun π ↦ permCoord i₁ j₁ π * permCoord i₂ j₂ π)]
    congr 1; ext π; simp [permCoord_apply, Equiv.Perm.mul_apply, ← hτ₁, ← hτ₂, τ.injective.eq_iff]
  have hsum : ∑ k₁, ∑ k₂, symExpect (fun π ↦ permCoord i₁ k₁ π * permCoord i₂ k₂ π) = 1 := by
    simp_rw [← symExpect_sum Finset.univ, ← Finset.mul_sum, sum_permCoord_right, mul_one,
      sum_permCoord_right]; exact symExpect_const 1
  simp only [hval, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  have hgt : (1 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.one_lt_card_iff.mpr ⟨_, _, hi⟩
  exact eq_div_of_mul_eq (by nlinarith) (by nlinarith)

theorem symProb_apply_eq_and_apply_eq {i₁ i₂ j₁ j₂ : α} (hi : i₁ ≠ i₂) (hj : j₁ ≠ j₂) :
    symProb (fun π : Equiv.Perm α ↦ π i₁ = j₁ ∧ π i₂ = j₂) =
      1 / ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1)) := by
  rw [symProb_def, ← symExpect_permCoord_mul_of_ne hi hj]; congr 1; ext π
  classical by_cases h₁ : π i₁ = j₁ <;> by_cases h₂ : π i₂ = j₂ <;> simp [permCoord_apply, h₁, h₂]
end ExpectationAndMoments

/-! ### Polynomial Degree, Linear Functions, and Dictators on `Equiv.Perm α` -/

section DegreeLinearDictator
variable {α : Type*}
/-- Predicate asserting $f$ has polynomial degree $\le d$ in $(x_{ij})_{i, j \in \alpha}$. -/
def HasPermDegreeLE (d : ℕ) (f : Equiv.Perm α → ℝ) : Prop :=
  ∃ p : MvPolynomial (α × α) ℝ, p.totalDegree ≤ d ∧
    ∀ π : Equiv.Perm α, f π = MvPolynomial.eval (fun ij : α × α ↦ permCoord ij.1 ij.2 π) p

lemma hasPermDegreeLE_def (d : ℕ) (f : Equiv.Perm α → ℝ) : HasPermDegreeLE d f =
    (∃ p : MvPolynomial (α × α) ℝ, p.totalDegree ≤ d ∧
      ∀ π : Equiv.Perm α, f π = MvPolynomial.eval (fun ij ↦ permCoord ij.1 ij.2 π) p) := by rfl

lemma hasPermDegreeLE_iff {d : ℕ} {f : Equiv.Perm α → ℝ} : HasPermDegreeLE d f ↔
    ∃ p : MvPolynomial (α × α) ℝ, p.totalDegree ≤ d ∧
      ∀ π : Equiv.Perm α, f π = MvPolynomial.eval (fun ij ↦ permCoord ij.1 ij.2 π) p := by rfl

lemma hasPermDegreeLE_const (d : ℕ) (c : ℝ) : HasPermDegreeLE d (fun _ : Equiv.Perm α ↦ c) :=
  ⟨MvPolynomial.C c, by simp, fun _ ↦ by simp⟩

lemma HasPermDegreeLE.add {d : ℕ} {f g : Equiv.Perm α → ℝ} (hf : HasPermDegreeLE d f)
    (hg : HasPermDegreeLE d g) : HasPermDegreeLE d (fun π ↦ f π + g π) :=
  let ⟨p, hp, hfp⟩ := hf; let ⟨q, hq, hgq⟩ := hg
  ⟨p + q, (MvPolynomial.totalDegree_add p q).trans (max_le hp hq), fun π ↦ by simp [hfp π, hgq π]⟩

lemma HasPermDegreeLE.smul {d : ℕ} (c : ℝ) {f : Equiv.Perm α → ℝ} (hf : HasPermDegreeLE d f) :
    HasPermDegreeLE d (fun π ↦ c * f π) :=
  let ⟨p, hp, hfp⟩ := hf; ⟨MvPolynomial.C c * p,
    (MvPolynomial.totalDegree_mul _ _).trans (by simp [hp]), fun π ↦ by simp [hfp π]⟩

lemma HasPermDegreeLE.neg {d : ℕ} {f : Equiv.Perm α → ℝ} (hf : HasPermDegreeLE d f) :
    HasPermDegreeLE d (fun π ↦ -f π) := by simpa using hf.smul (-1)

lemma HasPermDegreeLE.sub {d : ℕ} {f g : Equiv.Perm α → ℝ} (hf : HasPermDegreeLE d f)
    (hg : HasPermDegreeLE d g) : HasPermDegreeLE d (fun π ↦ f π - g π) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma HasPermDegreeLE.mul {d₁ d₂ : ℕ} {f g : Equiv.Perm α → ℝ} (hf : HasPermDegreeLE d₁ f)
    (hg : HasPermDegreeLE d₂ g) : HasPermDegreeLE (d₁ + d₂) (fun π ↦ f π * g π) :=
  let ⟨p, hp, hfp⟩ := hf; let ⟨q, hq, hgq⟩ := hg
  ⟨p * q, (MvPolynomial.totalDegree_mul p q).trans (Nat.add_le_add hp hq),
    fun π ↦ by simp [hfp π, hgq π]⟩

lemma HasPermDegreeLE.mono {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {f : Equiv.Perm α → ℝ}
    (hf : HasPermDegreeLE d₁ f) : HasPermDegreeLE d₂ f :=
  let ⟨p, hp, hfp⟩ := hf; ⟨p, hp.trans hd, hfp⟩

lemma hasPermDegreeLE_one_permCoord (i j : α) : HasPermDegreeLE 1 (permCoord i j) :=
  ⟨MvPolynomial.X (i, j), by simp, fun _ ↦ by simp⟩

/-- Functions of permutation polynomial degree $0$ are precisely the constants. -/
theorem hasPermDegreeLE_zero_iff {f : Equiv.Perm α → ℝ} :
    HasPermDegreeLE 0 f ↔ ∃ c : ℝ, ∀ π, f π = c := by
  refine ⟨fun ⟨p, hp, hfp⟩ ↦ ?_,
    fun ⟨c, hc⟩ ↦ ⟨MvPolynomial.C c, by simp, fun π ↦ by simp [hc π]⟩⟩
  have hp0 := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
  refine ⟨p.coeff 0, fun π ↦ (hfp π).trans ?_⟩; conv_lhs => rw [hp0]; exact MvPolynomial.eval_C _

/-- Predicate asserting $f(\pi) = \sum_{i, j \in \alpha} c_{ij}\,x_{ij}(\pi)$ on permutations. -/
def IsPermLinear [Fintype α] (f : Equiv.Perm α → ℝ) : Prop :=
  ∃ c : α → α → ℝ, ∀ π : Equiv.Perm α, f π = ∑ i : α, ∑ j : α, c i j * permCoord i j π

lemma isPermLinear_def [Fintype α] (f : Equiv.Perm α → ℝ) : IsPermLinear f =
    (∃ c : α → α → ℝ, ∀ π, f π = ∑ i : α, ∑ j : α, c i j * permCoord i j π) := by rfl

lemma isPermLinear_iff [Fintype α] {f : Equiv.Perm α → ℝ} : IsPermLinear f ↔
    ∃ c : α → α → ℝ, ∀ π, f π = ∑ i : α, ∑ j : α, c i j * permCoord i j π := by rfl

lemma isPermLinear_const [Fintype α] [Nonempty α] (c₀ : ℝ) :
    IsPermLinear (fun _ : Equiv.Perm α ↦ c₀) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty α›
  exact ⟨fun i _ ↦ if i = i₀ then c₀ else 0, fun _ ↦ by simp [← Finset.mul_sum]⟩

lemma IsPermLinear.add [Fintype α] {f g : Equiv.Perm α → ℝ} (hf : IsPermLinear f)
    (hg : IsPermLinear g) : IsPermLinear (fun π ↦ f π + g π) :=
  let ⟨c₁, hc₁⟩ := hf; let ⟨c₂, hc₂⟩ := hg; ⟨fun i j ↦ c₁ i j + c₂ i j,
    fun π ↦ by simp_rw [add_mul, Finset.sum_add_distrib, ← hc₁ π, ← hc₂ π]⟩

lemma IsPermLinear.smul [Fintype α] (a : ℝ) {f : Equiv.Perm α → ℝ} (hf : IsPermLinear f) :
    IsPermLinear (fun π ↦ a * f π) :=
  let ⟨c, hc⟩ := hf
  ⟨fun i j ↦ a * c i j, fun π ↦ by simp_rw [mul_assoc, ← Finset.mul_sum, ← hc π]⟩

lemma IsPermLinear.neg [Fintype α] {f : Equiv.Perm α → ℝ} (hf : IsPermLinear f) :
    IsPermLinear (fun π ↦ -f π) := by simpa using hf.smul (-1)

lemma IsPermLinear.sub [Fintype α] {f g : Equiv.Perm α → ℝ} (hf : IsPermLinear f)
    (hg : IsPermLinear g) : IsPermLinear (fun π ↦ f π - g π) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

lemma IsPermLinear.one_sub [Fintype α] [Nonempty α] {f : Equiv.Perm α → ℝ} (hf : IsPermLinear f) :
    IsPermLinear (fun π ↦ 1 - f π) := (isPermLinear_const 1).sub hf

lemma isPermLinear_permCoord [Fintype α] (i₀ j₀ : α) : IsPermLinear (permCoord i₀ j₀) := by
  classical
  refine ⟨fun i j ↦ if i = i₀ ∧ j = j₀ then 1 else 0, fun π ↦ ?_⟩
  rw [Finset.sum_eq_single i₀ (fun _ _ hi ↦ by simp [hi]) fun h ↦ absurd (by simp) h]; simp

lemma IsPermLinear.comp_symm [Fintype α] {f : Equiv.Perm α → ℝ} (hf : IsPermLinear f) :
    IsPermLinear (fun π ↦ f π.symm) :=
  let ⟨c, hc⟩ := hf; ⟨fun i j ↦ c j i, fun π ↦ (hc π.symm).trans <| Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [permCoord_symm]⟩

lemma IsPermLinear.comp_trans_left [Fintype α] (σ : Equiv.Perm α) {f : Equiv.Perm α → ℝ}
    (hf : IsPermLinear f) : IsPermLinear (fun π ↦ f (σ.trans π)) := by
  rcases hf with ⟨c, hc⟩; refine ⟨fun i j ↦ c (σ.symm i) j, fun π ↦ (hc (σ.trans π)).trans ?_⟩
  exact Fintype.sum_equiv σ _ _ fun _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Equiv.symm_apply_apply]; rfl

lemma IsPermLinear.comp_trans_right [Fintype α] (σ : Equiv.Perm α) {f : Equiv.Perm α → ℝ}
    (hf : IsPermLinear f) : IsPermLinear (fun π ↦ f (π.trans σ)) := by
  rcases hf with ⟨c, hc⟩; refine ⟨fun i j ↦ c i (σ j), fun π ↦ (hc (π.trans σ)).trans ?_⟩
  refine Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv σ.symm _ _ fun j ↦ ?_
  simp only [Equiv.apply_symm_apply]; congr 1; by_cases h : π i = σ.symm j
  · rw [permCoord_of_eq (by simp [h]), permCoord_of_eq h]
  · rw [permCoord_of_ne (π := π.trans σ) (mt σ.eq_symm_apply.mpr h), permCoord_of_ne h]

theorem isPermLinear_iff_affine [Fintype α] [Nonempty α] {f : Equiv.Perm α → ℝ} :
    IsPermLinear f ↔
      ∃ (c₀ : ℝ) (c : α → α → ℝ), ∀ π, f π = c₀ + ∑ i : α, ∑ j : α, c i j * permCoord i j π := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨0, c, fun π ↦ by simp [hc π]⟩, fun ⟨c₀, c, hc⟩ ↦ ?_⟩
  rcases (isPermLinear_const c₀).add ⟨c, fun _ ↦ rfl⟩ with ⟨c', hc'⟩
  exact ⟨c', fun π ↦ (hc π).trans (hc' π)⟩

private lemma isPermLinear_sum [Fintype α] [Nonempty α] {ι : Type*} (s : Finset ι)
    (g : ι → Equiv.Perm α → ℝ) (hg : ∀ i ∈ s, IsPermLinear (g i)) :
    IsPermLinear (fun π ↦ ∑ i ∈ s, g i π) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPermLinear_const (α := α) 0
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

theorem isPermLinear_iff_hasPermDegreeLE_one [Fintype α] [Nonempty α] {f : Equiv.Perm α → ℝ} :
    IsPermLinear f ↔ HasPermDegreeLE 1 f := by
  classical
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨∑ i : α, ∑ j : α, MvPolynomial.C (c i j) * MvPolynomial.X (i, j),
    MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ MvPolynomial.totalDegree_finsetSum_le
      fun j _ ↦ (MvPolynomial.totalDegree_mul _ _).trans (by simp),
    fun π ↦ by simp [hc π, map_sum]⟩, fun ⟨p, hp, hfp⟩ ↦ ?_⟩
  have hmono : ∀ m ∈ p.support, IsPermLinear (fun π ↦ MvPolynomial.eval
      (fun ij : α × α ↦ permCoord ij.1 ij.2 π) (MvPolynomial.monomial m (p.coeff m))) :=
    fun m hm ↦ by
      have hdeg : ∑ k ∈ m.support, m k ≤ 1 := (MvPolynomial.le_totalDegree hm).trans hp
      rcases eq_or_ne m 0 with rfl | hm0
      · simpa [MvPolynomial.eval_monomial] using isPermLinear_const (α := α) (p.coeff 0)
      · obtain ⟨ij, hij⟩ := Finsupp.support_nonempty_iff.mpr hm0
        have hij1 : 1 ≤ m ij := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hij)
        have hadd := Finset.add_sum_erase m.support m hij
        have hm_eq : m = Finsupp.single ij 1 := Finsupp.ext fun k ↦ by
          rcases eq_or_ne k ij with rfl | hk; · simp; omega
          rw [Finsupp.single_eq_of_ne hk]; by_contra hmk
          have := Finset.single_le_sum (f := m) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_erase.mpr ⟨hk, Finsupp.mem_support_iff.mpr hmk⟩); omega
        rw [hm_eq]; simpa [MvPolynomial.eval_monomial] using
          (isPermLinear_permCoord ij.1 ij.2).smul (p.coeff (Finsupp.single ij 1))
  rcases isPermLinear_sum p.support _ hmono with ⟨c, hc⟩
  refine ⟨c, fun π ↦ (hfp π).trans ?_⟩; conv_lhs => rw [p.as_sum]; rw [map_sum]; exact hc π

/-- Predicate asserting $f$ is $\{0, 1\}$-valued and depends on $\pi(i)$ or $\pi^{-1}(j)$. -/
def IsPermDictator (f : Equiv.Perm α → ℝ) : Prop :=
  IsBooleanValued f ∧ ((∃ i : α, ∀ π₁ π₂ : Equiv.Perm α, π₁ i = π₂ i → f π₁ = f π₂) ∨
    (∃ j : α, ∀ π₁ π₂ : Equiv.Perm α, π₁.symm j = π₂.symm j → f π₁ = f π₂))

lemma isPermDictator_def (f : Equiv.Perm α → ℝ) : IsPermDictator f = (IsBooleanValued f ∧
    ((∃ i : α, ∀ π₁ π₂ : Equiv.Perm α, π₁ i = π₂ i → f π₁ = f π₂) ∨
      (∃ j : α, ∀ π₁ π₂ : Equiv.Perm α, π₁.symm j = π₂.symm j → f π₁ = f π₂))) := by rfl

lemma isPermDictator_iff {f : Equiv.Perm α → ℝ} : IsPermDictator f ↔ IsBooleanValued f ∧
    ((∃ i : α, ∀ π₁ π₂ : Equiv.Perm α, π₁ i = π₂ i → f π₁ = f π₂) ∨
      (∃ j : α, ∀ π₁ π₂ : Equiv.Perm α, π₁.symm j = π₂.symm j → f π₁ = f π₂)) := by rfl

lemma IsPermDictator.isBooleanValued {f : Equiv.Perm α → ℝ} (hf : IsPermDictator f) :
    IsBooleanValued f := hf.1

lemma IsPermDictator.one_sub {f : Equiv.Perm α → ℝ} (hf : IsPermDictator f) :
    IsPermDictator (fun π ↦ 1 - f π) := by
  refine ⟨isBooleanValued_iff.mpr fun π ↦ ?_,
    hf.2.imp (fun ⟨i, hi⟩ ↦ ⟨i, fun π₁ π₂ h ↦ by dsimp only; rw [hi π₁ π₂ h]⟩)
      fun ⟨j, hj⟩ ↦ ⟨j, fun π₁ π₂ h ↦ by dsimp only; rw [hj π₁ π₂ h]⟩⟩
  rcases isBooleanValued_iff.mp hf.1 π with h | h <;>
    [exact Or.inr (by norm_num [h]); exact Or.inl (by norm_num [h])]

lemma isPermDictator_zero [Nonempty α] : IsPermDictator (0 : Equiv.Perm α → ℝ) :=
  let ⟨i⟩ := ‹Nonempty α›; ⟨isBooleanValued_zero, Or.inl ⟨i, fun _ _ _ ↦ rfl⟩⟩

lemma isPermDictator_one [Nonempty α] : IsPermDictator (1 : Equiv.Perm α → ℝ) :=
  let ⟨i⟩ := ‹Nonempty α›; ⟨isBooleanValued_one, Or.inl ⟨i, fun _ _ _ ↦ rfl⟩⟩

lemma isPermDictator_permCoord (i j : α) : IsPermDictator (permCoord i j) :=
  ⟨isBooleanValued_permCoord i j, Or.inl ⟨i, fun _ _ h ↦ by classical simp [permCoord_apply, h]⟩⟩

lemma IsPermDictator.comp_symm {f : Equiv.Perm α → ℝ} (hf : IsPermDictator f) :
    IsPermDictator (fun π ↦ f π.symm) :=
  ⟨isBooleanValued_iff.mpr fun π ↦ isBooleanValued_iff.mp hf.1 π.symm,
    hf.2.elim (fun ⟨i, hi⟩ ↦ Or.inr ⟨i, fun π₁ π₂ h ↦ hi π₁.symm π₂.symm h⟩)
      fun ⟨j, hj⟩ ↦ Or.inl ⟨j, fun π₁ π₂ h ↦ hj π₁.symm π₂.symm h⟩⟩

lemma IsPermDictator.comp_trans_left (σ : Equiv.Perm α) {f : Equiv.Perm α → ℝ}
    (hf : IsPermDictator f) : IsPermDictator (fun π ↦ f (σ.trans π)) :=
  ⟨isBooleanValued_iff.mpr fun π ↦ isBooleanValued_iff.mp hf.1 (σ.trans π),
    hf.2.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨σ i, fun π₁ π₂ h ↦ hi (σ.trans π₁) (σ.trans π₂) h⟩)
      fun ⟨j, hj⟩ ↦ Or.inr ⟨j, fun π₁ π₂ h ↦ hj (σ.trans π₁) (σ.trans π₂) (by simp [h])⟩⟩

lemma IsPermDictator.comp_trans_right (σ : Equiv.Perm α) {f : Equiv.Perm α → ℝ}
    (hf : IsPermDictator f) : IsPermDictator (fun π ↦ f (π.trans σ)) :=
  ⟨isBooleanValued_iff.mpr fun π ↦ isBooleanValued_iff.mp hf.1 (π.trans σ),
    hf.2.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, fun π₁ π₂ h ↦ hi (π₁.trans σ) (π₂.trans σ) (by simp [h])⟩)
      fun ⟨j, hj⟩ ↦ Or.inr ⟨σ.symm j, fun π₁ π₂ h ↦ hj (π₁.trans σ) (π₂.trans σ) h⟩⟩

theorem IsPermDictator.isPermLinear [Fintype α] {f : Equiv.Perm α → ℝ}
    (hf : IsPermDictator f) : IsPermLinear f := by
  classical
  have hrow : ∀ {g : Equiv.Perm α → ℝ},
      (∃ i₀ : α, ∀ π₁ π₂ : Equiv.Perm α, π₁ i₀ = π₂ i₀ → g π₁ = g π₂) → IsPermLinear g := by
    rintro g ⟨i₀, hi₀⟩
    refine ⟨fun i j ↦ if i = i₀ then g (Equiv.swap i₀ j) else 0, fun π ↦ ?_⟩
    rw [Finset.sum_eq_single i₀ (fun _ _ hi ↦ by simp [hi]) fun h ↦ absurd (by simp) h]
    simp_rw [ite_true]; rw [sum_mul_permCoord_right]
    exact hi₀ π _ (Equiv.swap_apply_left i₀ (π i₀)).symm
  exact hf.2.elim hrow fun ⟨j₀, hj₀⟩ ↦
    (hrow (g := fun π ↦ f π.symm) ⟨j₀, fun π₁ π₂ h ↦ hj₀ π₁.symm π₂.symm h⟩).comp_symm

private lemma row_or_col_of_pairwise [Nonempty α] (𝒞 : Finset (α × α))
    (hp : ∀ p ∈ 𝒞, ∀ q ∈ 𝒞, p ≠ q → p.1 = q.1 ∨ p.2 = q.2) :
    (∃ i₀ : α, ∀ p ∈ 𝒞, p.1 = i₀) ∨ (∃ j₀ : α, ∀ p ∈ 𝒞, p.2 = j₀) := by
  by_contra! h; obtain ⟨i₀⟩ := ‹Nonempty α›
  obtain ⟨p, hp𝒞, -⟩ := h.1 i₀; obtain ⟨q, hq𝒞, hqp₁⟩ := h.1 p.1; obtain ⟨r, hr𝒞, hrp₂⟩ := h.2 p.2
  have hpq₂ : p.2 = q.2 := (hp p hp𝒞 q hq𝒞 fun e ↦ hqp₁ (e ▸ rfl)).resolve_left hqp₁.symm
  have hpr₁ : p.1 = r.1 := (hp p hp𝒞 r hr𝒞 fun e ↦ hrp₂ (e ▸ rfl)).resolve_right hrp₂.symm
  exact (hp q hq𝒞 r hr𝒞 fun e ↦ hqp₁ (by rw [e, hpr₁])).elim
    (fun hqr₁ ↦ hqp₁ (hqr₁.trans hpr₁.symm)) fun hqr₂ ↦ hrp₂ (hqr₂.symm.trans hpq₂.symm)

theorem isPermDictator_iff_disjoint_coset_sum [Finite α] [Nonempty α] {f : Equiv.Perm α → ℝ} :
    IsPermDictator f ↔ ∃ 𝒞 : Finset (α × α),
      (𝒞 : Set (α × α)).Pairwise (fun p q ↦ Disjoint (permCoset p.1 p.2) (permCoset q.1 q.2)) ∧
        ∀ π : Equiv.Perm α, f π = ∑ p ∈ 𝒞, permCoord p.1 p.2 π := by
  cases nonempty_fintype α; classical
  have hrow : ∀ {g : Equiv.Perm α → ℝ} (hg : IsBooleanValued g) (i₀ : α),
      (∀ π₁ π₂ : Equiv.Perm α, π₁ i₀ = π₂ i₀ → g π₁ = g π₂) → ∃ 𝒞 : Finset (α × α),
        (𝒞 : Set (α × α)).Pairwise (fun p q ↦ Disjoint (permCoset p.1 p.2) (permCoset q.1 q.2)) ∧
          ∀ π : Equiv.Perm α, g π = ∑ p ∈ 𝒞, permCoord p.1 p.2 π := fun {g} hg i₀ hi₀ ↦ by
    let S : Finset α := Finset.univ.filter fun j ↦ g (Equiv.swap i₀ j) = 1
    refine ⟨S.image fun j ↦ (i₀, j), fun p hp q hq hpq ↦ ?_, fun π ↦ ?_⟩
    · rcases Finset.mem_image.mp hp with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq with ⟨_, _, rfl⟩
      exact (disjoint_permCoset_iff hpq).mpr (Or.inl rfl)
    · rw [Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).2]
      have heq := hi₀ π (Equiv.swap i₀ (π i₀)) (Equiv.swap_apply_left i₀ (π i₀)).symm
      by_cases hmem : π i₀ ∈ S
      · rw [heq.trans (Finset.mem_filter.mp hmem).2, Finset.sum_eq_single (π i₀)
          (fun j _ hj ↦ permCoord_of_ne hj.symm) fun h ↦ absurd hmem h]
        exact (permCoord_apply_self i₀ π).symm
      · exact (isBooleanValued_iff.mp hg π).elim
          (fun h0 ↦ h0.trans (Finset.sum_eq_zero fun j hj ↦
            permCoord_of_ne fun e ↦ hmem (e ▸ hj)).symm)
          fun h1 ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (π i₀), heq.symm.trans h1⟩) hmem
  refine ⟨fun hf ↦ ?_, fun ⟨𝒞, hpair, hf𝒞⟩ ↦ ⟨isBooleanValued_iff.mpr fun π ↦ ?_, ?_⟩⟩
  · rcases hf.2 with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩; · exact hrow hf.1 i₀ hi₀
    obtain ⟨𝒞, hp, hg𝒞⟩ := hrow (g := fun π ↦ f π.symm)
      (isBooleanValued_iff.mpr fun π ↦ isBooleanValued_iff.mp hf.1 π.symm) j₀
      fun π₁ π₂ h ↦ hj₀ π₁.symm π₂.symm h
    refine ⟨𝒞.image Prod.swap, fun p hp₁ q hq₁ hpq ↦ ?_, fun π ↦ ?_⟩
    · rcases Finset.mem_image.mp hp₁ with ⟨p', hp', rfl⟩
      rcases Finset.mem_image.mp hq₁ with ⟨q', hq', rfl⟩
      have hpq' : p' ≠ q' := fun e ↦ hpq (congrArg Prod.swap e)
      exact (disjoint_permCoset_iff hpq).mpr
        ((disjoint_permCoset_iff hpq').mp (hp hp' hq' hpq')).symm
    · rw [Finset.sum_image fun _ _ _ _ h ↦ Prod.swap_injective h]
      exact (hg𝒞 π.symm).trans (Finset.sum_congr rfl fun p _ ↦ permCoord_symm p.1 p.2 π)
  · rw [hf𝒞 π]; by_cases hex : ∃ p ∈ 𝒞, π p.1 = p.2
    · rcases hex with ⟨p₀, hp₀, hπ₀⟩
      refine Or.inr ((Finset.sum_eq_single p₀ (fun q hq hqp ↦ permCoord_of_ne fun hπq ↦ ?_)
        fun h ↦ absurd hp₀ h).trans (permCoord_of_eq hπ₀))
      exact Set.disjoint_left.mp (hpair hp₀ hq hqp.symm)
        (mem_permCoset_iff.mpr hπ₀) (mem_permCoset_iff.mpr hπq)
    · push Not at hex; exact Or.inl (Finset.sum_eq_zero fun p hp ↦ permCoord_of_ne (hex p hp))
  · rcases row_or_col_of_pairwise 𝒞 fun _ hp _ hq e ↦
      (disjoint_permCoset_iff e).mp (hpair hp hq e) with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
    · exact Or.inl ⟨i₀, fun π₁ π₂ h ↦ (hf𝒞 π₁).trans ((Finset.sum_congr rfl fun p hp ↦ by
        simp [permCoord_apply, hi₀ p hp, h]).trans (hf𝒞 π₂).symm)⟩
    · exact Or.inr ⟨j₀, fun π₁ π₂ h ↦ (hf𝒞 π₁).trans ((Finset.sum_congr rfl fun p hp ↦ by
        rw [← permCoord_symm p.2 p.1 π₁, ← permCoord_symm p.2 p.1 π₂]
        simp [permCoord_apply, hj₀ p hp, h]).trans (hf𝒞 π₂).symm)⟩
end DegreeLinearDictator

/-! ### The Ellis–Friedgut–Pilpel Theorem -/
section EllisFriedgutPilpel
variable {α : Type*}
private def permDiff (c : α → α → ℝ) (i₁ i₂ j₁ j₂ : α) : ℝ :=
  c i₁ j₁ + c i₂ j₂ - c i₁ j₂ - c i₂ j₁

private lemma permDiff_comm (c : α → α → ℝ) (i₁ i₂ j₁ j₂ : α) :
    permDiff c i₂ i₁ j₂ j₁ = permDiff c i₁ i₂ j₁ j₂ := by simp only [permDiff]; ring

private lemma swap_sub_eq_permDiff [Fintype α] [DecidableEq α] (c : α → α → ℝ)
    {f : Equiv.Perm α → ℝ} (hc : ∀ π : Equiv.Perm α, f π = ∑ i : α, c i (π i))
    (π : Equiv.Perm α) {i₁ i₂ : α} (hi : i₁ ≠ i₂) :
    f π - f ((Equiv.swap i₁ i₂).trans π) = permDiff c i₁ i₂ (π i₁) (π i₂) := by
  rw [hc π, hc ((Equiv.swap i₁ i₂).trans π), ← Finset.sum_sub_distrib, ← Finset.sum_subset
    (s₁ := {i₁, i₂}) (Finset.subset_univ _) fun i _ hmem ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmem
      simp [Equiv.swap_apply_of_ne_of_ne hmem.1 hmem.2], Finset.sum_pair hi]
  simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, permDiff]; ring

private lemma eq_swap_sub_permDiff [Fintype α] [DecidableEq α] (c : α → α → ℝ)
    {f : Equiv.Perm α → ℝ} (hc : ∀ π : Equiv.Perm α, f π = ∑ i : α, c i (π i))
    (π : Equiv.Perm α) {x y : α} (hxy : x ≠ y) :
    f π = f ((Equiv.swap x y).trans π) - permDiff c x y (π y) (π x) := by
  let π' := (Equiv.swap x y).trans π; have hsub := swap_sub_eq_permDiff c hc π' hxy
  have hinv : (Equiv.swap x y).trans π' = π := by ext z; simp [π']
  rw [show π' x = π y by simp [π'], show π' y = π x by simp [π'], hinv] at hsub; linarith

private lemma eq_of_swap_invariant_on [Finite α] [DecidableEq α] {p : α → Prop}
    {f : Equiv.Perm α → ℝ}
    (hswap : ∀ (π : Equiv.Perm α) {x y : α}, p x → p y → x ≠ y → f (π * Equiv.swap x y) = f π)
    {π₁ π₂ : Equiv.Perm α} (hfix : ∀ x : α, ¬ p x → π₁ x = π₂ x) : f π₁ = f π₂ := by
  classical
  have hsub : ∀ σ : Equiv.Perm (Subtype p), f (π₂ * Equiv.Perm.ofSubtype σ) = f π₂ := fun σ ↦
    Equiv.Perm.swap_induction_on' σ (by simp) fun τ x y hxy ih ↦ by
      rw [map_mul, Equiv.Perm.ofSubtype_swap_eq, ← mul_assoc]
      exact (hswap (π₂ * Equiv.Perm.ofSubtype τ) x.property y.property
          (Subtype.coe_ne_coe.mpr hxy)).trans ih
  let g : Equiv.Perm α := π₂⁻¹ * π₁
  have hg_fix : ∀ x : α, ¬ p x → g x = x := fun x hx ↦ by simp [g, hfix x hx]
  have hg_mem : ∀ x : α, p (g x) ↔ p x := fun x ↦
    not_iff_not.mp ⟨fun hgx ↦ by rwa [← g.injective (hg_fix (g x) hgx).symm] at hgx,
      fun hx ↦ by rwa [hg_fix x hx]⟩
  have hge := Equiv.Perm.ofSubtype_subtypePerm (f := g) hg_mem fun x hne ↦
    by_contra fun hx ↦ hne (hg_fix x hx)
  exact (show f π₁ = f (π₂ * g) by simp [g]).trans (hge ▸ hsub _)

private lemma symm_ne_of_apply_ne (π : Equiv.Perm α) {a b : α} (h : π a ≠ b) : π.symm b ≠ a :=
  fun e ↦ h (by simpa using (congrArg π e).symm)

private lemma coset_row_formulas [Fintype α] {f : Equiv.Perm α → ℝ}
    (hb : IsBooleanValued f) (c : α → α → ℝ) (hc : ∀ π, f π = ∑ i, c i (π i))
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≠ a₂) (hb_ne : b₁ ≠ b₂) (hd1 : permDiff c a₁ a₂ b₁ b₂ = 1) :
    (∀ π : Equiv.Perm α, π a₁ = b₁ → π a₂ = b₂ → f π = 1) ∧
    (∀ π : Equiv.Perm α, π a₁ = b₁ → π a₂ ≠ b₂ →
      f π = 1 - permDiff c a₂ (π.symm b₂) b₂ (π a₂)) ∧
    (∀ π : Equiv.Perm α, π a₁ = b₂ → π a₂ ≠ b₁ →
      f π = -permDiff c a₂ (π.symm b₁) b₁ (π a₂)) := by
  classical
  have h11 : ∀ π : Equiv.Perm α, π a₁ = b₁ → π a₂ = b₂ → f π = 1 := fun π h₁ h₂ ↦ by
    have hsub := swap_sub_eq_permDiff c hc π ha; rw [h₁, h₂, hd1] at hsub
    rcases isBooleanValued_iff.mp hb π with h | h <;>
      rcases isBooleanValued_iff.mp hb ((Equiv.swap a₁ a₂).trans π) with g | g <;> linarith
  have h21 : ∀ π : Equiv.Perm α, π a₁ = b₂ → π a₂ = b₁ → f π = 0 := fun π h₁ h₂ ↦ by
    have heq := eq_swap_sub_permDiff c hc π ha
    rw [h11 ((Equiv.swap a₁ a₂).trans π) (by simp [h₂]) (by simp [h₁]), h₂, h₁, hd1] at heq
    linarith
  refine ⟨h11, fun π h₁ h₂ ↦ ?_, fun π h₁ h₂ ↦ ?_⟩
  · have hi₁ := symm_ne_of_apply_ne π (h₁ ▸ hb_ne)
    have heq := eq_swap_sub_permDiff c hc π (symm_ne_of_apply_ne π h₂).symm
    have hf' := h11 ((Equiv.swap a₂ (π.symm b₂)).trans π)
      (by rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha hi₁.symm, h₁]) (by simp)
    rwa [hf', π.apply_symm_apply] at heq
  · have hi₁ := symm_ne_of_apply_ne π (h₁ ▸ hb_ne.symm)
    have heq := eq_swap_sub_permDiff c hc π (symm_ne_of_apply_ne π h₂).symm
    have hf' := h21 ((Equiv.swap a₂ (π.symm b₁)).trans π)
      (by rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne ha hi₁.symm, h₁]) (by simp)
    rwa [hf', π.apply_symm_apply, zero_sub] at heq

private lemma abpq_factor [Fintype α] {f : Equiv.Perm α → ℝ}
    (hb : IsBooleanValued f) (c : α → α → ℝ) (hc : ∀ π, f π = ∑ i, c i (π i))
    {a₁ a₂ b₁ b₂ i j : α} (ha : a₁ ≠ a₂) (hb_ne : b₁ ≠ b₂) (hd1 : permDiff c a₁ a₂ b₁ b₂ = 1)
    (hi₁ : i ≠ a₁) (hi₂ : i ≠ a₂) (hj₁ : j ≠ b₁) (hj₂ : j ≠ b₂) :
    (permDiff c a₁ i b₁ b₂ = 0 ∨ permDiff c a₁ i b₁ b₂ = 1) ∧
    (permDiff c a₁ a₂ b₁ j = 0 ∨ permDiff c a₁ a₂ b₁ j = 1) ∧
    permDiff c a₁ i b₁ j = permDiff c a₁ i b₁ b₂ * permDiff c a₁ a₂ b₁ j ∧
    permDiff c a₂ i b₂ j = (1 - permDiff c a₁ i b₁ b₂) * (1 - permDiff c a₁ a₂ b₁ j) := by
  have hb01 : ∀ {a₁' a₂' b₁' b₂' : α} (ha' : a₁' ≠ a₂') (hb' : b₁' ≠ b₂'),
      permDiff c a₁' a₂' b₁' b₂' = 1 → i ≠ a₁' → i ≠ a₂' → j ≠ b₁' → j ≠ b₂' →
      (permDiff c a₂' i b₂' j = 0 ∨ permDiff c a₂' i b₂' j = 1) ∧
      (-permDiff c a₂' i b₁' j = 0 ∨ -permDiff c a₂' i b₁' j = 1) :=
    fun ha' hb' hd' i₁ i₂ j₁ j₂ ↦ by
      obtain ⟨-, hB_f, hQ_f⟩ := coset_row_formulas hb c hc ha' hb' hd'
      obtain ⟨πB, hB₁, hB₂, hB₃⟩ := exists_perm_three _ _ i _ j _ ha' i₁ i₂ j₁.symm hb' j₂
      obtain ⟨πQ, hQ₁, hQ₂, hQ₃⟩ := exists_perm_three _ _ i _ j _ ha' i₁ i₂ j₂.symm hb'.symm j₁
      have eB := hB_f πB hB₁ (hB₂ ▸ j₂); rw [πB.symm_apply_eq.mpr hB₃.symm, hB₂] at eB
      have eQ := hQ_f πQ hQ₁ (hQ₂ ▸ j₁); rw [πQ.symm_apply_eq.mpr hQ₃.symm, hQ₂] at eQ
      exact ⟨(isBooleanValued_iff.mp hb πB).elim (fun h ↦ Or.inr (by linarith))
        fun h ↦ Or.inl (by linarith), (isBooleanValued_iff.mp hb πQ).elim
        (fun h ↦ Or.inl (by linarith)) fun h ↦ Or.inr (by linarith)⟩
  obtain ⟨hB, hQ⟩ := hb01 ha hb_ne hd1 hi₁ hi₂ hj₁ hj₂
  obtain ⟨hA, hP⟩ := hb01 ha.symm hb_ne.symm ((permDiff_comm c _ _ _ _).trans hd1) hi₂ hi₁ hj₂ hj₁
  have hsum1 : permDiff c a₁ i b₁ j + permDiff c a₂ i b₂ j +
      (-permDiff c a₁ i b₂ j) + (-permDiff c a₂ i b₁ j) = 1 :=
    (by simp only [permDiff]; ring : _ = permDiff c a₁ a₂ b₁ b₂).trans hd1
  rw [show permDiff c a₁ i b₁ b₂ = permDiff c a₁ i b₁ j + (-permDiff c a₁ i b₂ j) by
        simp only [permDiff]; ring,
      show permDiff c a₁ a₂ b₁ j = permDiff c a₁ i b₁ j + (-permDiff c a₂ i b₁ j) by
        simp only [permDiff]; ring]
  rcases hA with gA | gA <;> rcases hB with gB | gB <;> rcases hP with gP | gP <;>
    rcases hQ with gQ | gQ <;> first | linarith | (rw [gA, gB, gP, gQ]; norm_num)

private lemma dictator_of_u_eq_one [Fintype α] {f : Equiv.Perm α → ℝ}
    (hb : IsBooleanValued f) (c : α → α → ℝ) (hc : ∀ π, f π = ∑ i, c i (π i))
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≠ a₂) (hb_ne : b₁ ≠ b₂) (hd1 : permDiff c a₁ a₂ b₁ b₂ = 1)
    (hu : ∀ i : α, i ≠ a₁ → i ≠ a₂ → permDiff c a₁ i b₁ b₂ = 1) :
    ∃ i₀ : α, ∀ π₁ π₂ : Equiv.Perm α, π₁ i₀ = π₂ i₀ → f π₁ = f π₂ := by
  classical
  have hB0 : ∀ {i : α}, i ≠ a₁ → ∀ j : α, permDiff c a₂ i b₂ j = 0 := fun {i} hi₁ j ↦ by
    rcases eq_or_ne a₂ i with rfl | hi₂; · simp only [permDiff]; ring
    rcases eq_or_ne b₂ j with rfl | hj₂; · simp only [permDiff]; ring
    rcases eq_or_ne b₁ j with rfl | hj₁
    · exact (by simp only [permDiff]; ring : permDiff c a₂ i b₂ b₁ =
        permDiff c a₁ a₂ b₁ b₂ - permDiff c a₁ i b₁ b₂).trans
        (by rw [hd1, hu i hi₁ hi₂.symm]; norm_num)
    · rw [(abpq_factor hb c hc ha hb_ne hd1 hi₁ hi₂.symm hj₁.symm hj₂.symm).2.2.2,
        hu i hi₁ hi₂.symm]; ring
  refine ⟨a₁, fun π₁ π₂ h ↦ eq_of_swap_invariant_on (p := (· ≠ a₁))
    (fun π {x y} hx hy hxy ↦ ?_) fun z hz ↦ (not_not.mp hz) ▸ h⟩
  have hsub := swap_sub_eq_permDiff c hc π hxy
  have hd0 : permDiff c x y (π x) (π y) = 0 :=
    (by simp only [permDiff]; ring : permDiff c x y (π x) (π y) =
      permDiff c a₂ y b₂ (π y) - permDiff c a₂ y b₂ (π x) -
        permDiff c a₂ x b₂ (π y) + permDiff c a₂ x b₂ (π x)).trans (by simp [hB0 hx, hB0 hy])
  change f ((Equiv.swap x y).trans π) = f π; linarith

private lemma dictator_of_u_const [Fintype α] {f : Equiv.Perm α → ℝ}
    (hb : IsBooleanValued f) (c : α → α → ℝ) (hc : ∀ π, f π = ∑ i, c i (π i))
    {a₁ a₂ b₁ b₂ : α} (ha : a₁ ≠ a₂) (hb_ne : b₁ ≠ b₂) (hd1 : permDiff c a₁ a₂ b₁ b₂ = 1)
    (hu : (∀ i : α, i ≠ a₁ → i ≠ a₂ → permDiff c a₁ i b₁ b₂ = 1) ∨
      (∀ i : α, i ≠ a₁ → i ≠ a₂ → permDiff c a₁ i b₁ b₂ = 0)) :
    IsPermDictator f := by
  refine ⟨hb, Or.inl (hu.elim (dictator_of_u_eq_one hb c hc ha hb_ne hd1) fun hu0 ↦ ?_)⟩
  exact dictator_of_u_eq_one hb c hc ha.symm hb_ne.symm ((permDiff_comm c _ _ _ _).trans hd1)
    fun i hi₂ hi₁ ↦ (by simp only [permDiff]; ring :
      permDiff c a₂ i b₂ b₁ = permDiff c a₁ a₂ b₁ b₂ - permDiff c a₁ i b₁ b₂).trans
      (by rw [hd1, hu0 i hi₁ hi₂]; norm_num)

/-- **Ellis–Friedgut–Pilpel Theorem**: every $\{0, 1\}$-valued linear combination of coordinate
indicators on a nonempty finite symmetric group `Equiv.Perm α` is a permutation dictator. -/
theorem ellis_friedgut_pilpel [Fintype α] [Nonempty α] {f : Equiv.Perm α → ℝ}
    (hb : IsBooleanValued f) (hl : IsPermLinear f) : IsPermDictator f := by
  classical
  rcases hl with ⟨c, hc₀⟩
  have hc : ∀ π : Equiv.Perm α, f π = ∑ i : α, c i (π i) := fun π ↦ by
    rw [hc₀ π]; simp_rw [sum_mul_permCoord_right]
  by_cases hzero : ∀ i₁ i₂ j₁ j₂ : α, i₁ ≠ i₂ → j₁ ≠ j₂ → permDiff c i₁ i₂ j₁ j₂ = 0
  · obtain ⟨i₀⟩ := ‹Nonempty α›
    refine ⟨hb, Or.inl ⟨i₀, fun π₁ π₂ _ ↦ eq_of_swap_invariant_on (p := fun _ ↦ True)
      (fun π {x y} _ _ hxy ↦ ?_) fun _ h ↦ False.elim (h trivial)⟩⟩
    have hsub := swap_sub_eq_permDiff c hc π hxy
    rw [hzero x y (π x) (π y) hxy (π.injective.ne hxy)] at hsub
    change f ((Equiv.swap x y).trans π) = f π; linarith
  · push Not at hzero; rcases hzero with ⟨a₁', a₂', b₁, b₂, ha', hb_ne, hd_ne⟩
    obtain ⟨π₀, h₀₁, h₀₂⟩ := exists_perm_two a₁' a₂' b₁ b₂ ha' hb_ne
    have hd_pm1 : permDiff c a₁' a₂' b₁ b₂ = 1 ∨ permDiff c a₁' a₂' b₁ b₂ = -1 := by
      have hsub := swap_sub_eq_permDiff c hc π₀ ha'; rw [h₀₁, h₀₂] at hsub
      rcases isBooleanValued_iff.mp hb π₀ with h | h <;>
        rcases isBooleanValued_iff.mp hb ((Equiv.swap a₁' a₂').trans π₀) with g | g <;>
        first | exfalso; exact hd_ne (by linarith) | exact Or.inl (by linarith) |
          exact Or.inr (by linarith)
    obtain ⟨a₁, a₂, ha, hd1⟩ : ∃ a₁ a₂ : α, a₁ ≠ a₂ ∧ permDiff c a₁ a₂ b₁ b₂ = 1 :=
      hd_pm1.elim (fun h1 ↦ ⟨a₁', a₂', ha', h1⟩) fun hm1 ↦ ⟨a₂', a₁', ha'.symm,
        (by simp only [permDiff]; ring : permDiff c a₂' a₁' b₁ b₂ =
          -permDiff c a₁' a₂' b₁ b₂).trans (by linarith)⟩
    have h11 := (coset_row_formulas hb c hc ha hb_ne hd1).1
    let F {i j : α} := abpq_factor hb c hc (i := i) (j := j) ha hb_ne hd1
    have hex_j : ∀ {i₀ : α}, i₀ ≠ a₁ → i₀ ≠ a₂ → ∃ j₀ : α, j₀ ≠ b₁ ∧ j₀ ≠ b₂ := fun hi₀₁ hi₀₂ ↦ by
      obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {b₁, b₂}) (t := Finset.univ) (by
          rw [Finset.card_univ, Finset.card_pair hb_ne]
          exact Fintype.two_lt_card_iff.mpr ⟨a₁, a₂, _, ha, hi₀₁.symm, hi₀₂.symm⟩)
      exact ⟨j₀, by simpa [not_or] using hj₀⟩
    by_cases hu_all : ∀ i₁ i₂ : α, i₁ ≠ a₁ → i₁ ≠ a₂ → i₂ ≠ a₁ → i₂ ≠ a₂ →
        permDiff c a₁ i₁ b₁ b₂ = permDiff c a₁ i₂ b₁ b₂
    · refine dictator_of_u_const hb c hc ha hb_ne hd1 ?_
      by_cases hex : ∃ i₀ : α, i₀ ≠ a₁ ∧ i₀ ≠ a₂
      · rcases hex with ⟨i₀, hi₀₁, hi₀₂⟩; obtain ⟨j₀, hj₀₁, hj₀₂⟩ := hex_j hi₀₁ hi₀₂
        exact (F hi₀₁ hi₀₂ hj₀₁ hj₀₂).1.elim
          (fun hu0 ↦ Or.inr fun i hi₁ hi₂ ↦ (hu_all i i₀ hi₁ hi₂ hi₀₁ hi₀₂).trans hu0)
          fun hu1 ↦ Or.inl fun i hi₁ hi₂ ↦ (hu_all i i₀ hi₁ hi₂ hi₀₁ hi₀₂).trans hu1
      · push Not at hex; exact Or.inl fun i hi₁ hi₂ ↦ False.elim (hi₂ (hex i hi₁))
    · push Not at hu_all; rcases hu_all with ⟨i₁, i₂, hi₁a₁, hi₁a₂, hi₂a₁, hi₂a₂, hu_ne⟩
      have hi₁₂ : i₁ ≠ i₂ := fun e ↦ hu_ne (e ▸ rfl)
      have hv_all : ∀ j₁ j₂ : α, j₁ ≠ b₁ → j₁ ≠ b₂ → j₂ ≠ b₁ → j₂ ≠ b₂ →
          permDiff c a₁ a₂ b₁ j₁ = permDiff c a₁ a₂ b₁ j₂ := by
        intro j₁ j₂ hj₁b₁ hj₁b₂ hj₂b₁ hj₂b₂; rcases eq_or_ne j₁ j₂ with rfl | hj₁₂; · rfl
        obtain ⟨σ₃, s₁, s₂, s₃⟩ := exists_perm_three a₁ a₂ i₁ b₁ b₂ j₁
          ha hi₁a₁ hi₁a₂ hb_ne hj₁b₁.symm hj₁b₂.symm
        obtain ⟨π, hk, h₄⟩ := extend_perm_step σ₃ {a₁, a₂, i₁} i₂ j₂
          (by simp [hi₂a₁, hi₂a₂, hi₁₂.symm]) fun x hx ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> simp [s₁, s₂, s₃, hj₂b₁.symm, hj₂b₂.symm, hj₁₂]
        have h₁ := (hk a₁ (by simp)).trans s₁; have h₂ := (hk a₂ (by simp)).trans s₂
        have hfact2 : permDiff c i₁ i₂ j₁ j₂ = 0 := by
          have hsub := swap_sub_eq_permDiff c hc π hi₁₂
          have hf' := h11 ((Equiv.swap i₁ i₂).trans π)
            (by simp [Equiv.swap_apply_of_ne_of_ne hi₁a₁.symm hi₂a₁.symm, h₁])
            (by simp [Equiv.swap_apply_of_ne_of_ne hi₁a₂.symm hi₂a₂.symm, h₂])
          rw [(hk i₁ (by simp)).trans s₃, h₄, h11 π h₁ h₂, hf'] at hsub; linarith
        have hprod : (permDiff c a₁ i₁ b₁ b₂ - permDiff c a₁ i₂ b₁ b₂) *
            (permDiff c a₁ a₂ b₁ j₁ - permDiff c a₁ a₂ b₁ j₂) = 0 :=
          (by rw [(F hi₁a₁ hi₁a₂ hj₁b₁ hj₁b₂).2.2.1, (F hi₂a₁ hi₂a₂ hj₂b₁ hj₂b₂).2.2.1,
                (F hi₁a₁ hi₁a₂ hj₂b₁ hj₂b₂).2.2.1, (F hi₂a₁ hi₂a₂ hj₁b₁ hj₁b₂).2.2.1]; ring :
            _ = permDiff c a₁ i₁ b₁ j₁ + permDiff c a₁ i₂ b₁ j₂ -
                  permDiff c a₁ i₁ b₁ j₂ - permDiff c a₁ i₂ b₁ j₁).trans
            ((by simp only [permDiff]; ring : _ = permDiff c i₁ i₂ j₁ j₂).trans hfact2)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hu_ne))
      obtain ⟨j₀, hj₀₁, hj₀₂⟩ := hex_j hi₁a₁ hi₁a₂
      let c' : α → α → ℝ := fun x y ↦ c y x
      have hc' : ∀ π : Equiv.Perm α, f π.symm = ∑ j : α, c' j (π j) := fun π ↦ by
        rw [hc π.symm]; exact Fintype.sum_equiv π.symm _ _ fun _ ↦ by simp [c']
      have hd1' : permDiff c' b₁ b₂ a₁ a₂ = 1 :=
        (by simp only [permDiff, c']; ring : _ = permDiff c a₁ a₂ b₁ b₂).trans hd1
      have hv_eq : ∀ j : α, permDiff c' b₁ j a₁ a₂ = permDiff c a₁ a₂ b₁ j := fun _ ↦ by
        simp only [permDiff, c']; ring
      refine (dictator_of_u_const
        (isBooleanValued_iff.mpr fun π ↦ isBooleanValued_iff.mp hb π.symm) c' hc' hb_ne ha hd1'
        ?_).comp_symm
      rcases (F hi₁a₁ hi₁a₂ hj₀₁ hj₀₂).2.1 with hv0 | hv1
      · exact Or.inr fun j hj₁ hj₂ ↦ (hv_eq j).trans ((hv_all j j₀ hj₁ hj₂ hj₀₁ hj₀₂).trans hv0)
      · exact Or.inl fun j hj₁ hj₂ ↦ (hv_eq j).trans ((hv_all j j₀ hj₁ hj₂ hj₀₁ hj₀₂).trans hv1)

theorem isPermDictator_iff_isBooleanValued_and_isPermLinear [Fintype α] [Nonempty α]
    {f : Equiv.Perm α → ℝ} : IsPermDictator f ↔ IsBooleanValued f ∧ IsPermLinear f :=
  ⟨fun hf ↦ ⟨hf.isBooleanValued, hf.isPermLinear⟩, fun ⟨hb, hl⟩ ↦ ellis_friedgut_pilpel hb hl⟩

/-- `IsPermDictator f` iff `IsBooleanValued f ∧ HasPermDegreeLE 1 f` on nonempty finite `α`. -/
theorem isPermDictator_iff_isBooleanValued_and_hasPermDegreeLE_one [Finite α] [Nonempty α]
    {f : Equiv.Perm α → ℝ} : IsPermDictator f ↔ IsBooleanValued f ∧ HasPermDegreeLE 1 f := by
  cases nonempty_fintype α
  rw [isPermDictator_iff_isBooleanValued_and_isPermLinear, isPermLinear_iff_hasPermDegreeLE_one]
end EllisFriedgutPilpel

/-! ### The Kindler–Safra Conjecture on the Symmetric Group -/

section KindlerSafra
/-- **Kindler–Safra Low-Degree Stability Conjecture** at degree $d$ on `Equiv.Perm (Fin n)`:
balanced Boolean functions $\varepsilon$-close in $L^2$ to degree $\le d$ are $C\varepsilon$-close
in $L^2$ to a Boolean function of degree $\le d$. -/
def KindlerSafraPermConjecture (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ), IsBooleanValued f →
    (∃ g, HasPermDegreeLE d g ∧ symExpect (fun π ↦ (f π - g π) ^ 2) ≤ ε) →
    1 / 3 ≤ symExpect f → symExpect f ≤ 2 / 3 →
    ∃ h, IsBooleanValued h ∧ HasPermDegreeLE d h ∧ symExpect (fun π ↦ (f π - h π) ^ 2) ≤ C * ε

lemma kindlerSafraPermConjecture_def (d : ℕ) : KindlerSafraPermConjecture d =
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
      IsBooleanValued f → (∃ g, HasPermDegreeLE d g ∧ symExpect (fun π ↦ (f π - g π) ^ 2) ≤ ε) →
      1 / 3 ≤ symExpect f → symExpect f ≤ 2 / 3 → ∃ h, IsBooleanValued h ∧ HasPermDegreeLE d h ∧
        symExpect (fun π ↦ (f π - h π) ^ 2) ≤ C * ε) := by rfl

lemma kindlerSafraPermConjecture_iff {d : ℕ} : KindlerSafraPermConjecture d ↔
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (f : Equiv.Perm (Fin n) → ℝ) (ε : ℝ),
      IsBooleanValued f → (∃ g, HasPermDegreeLE d g ∧ symExpect (fun π ↦ (f π - g π) ^ 2) ≤ ε) →
      1 / 3 ≤ symExpect f → symExpect f ≤ 2 / 3 → ∃ h, IsBooleanValued h ∧ HasPermDegreeLE d h ∧
        symExpect (fun π ↦ (f π - h π) ^ 2) ≤ C * ε := by rfl

/-- Full Kindler–Safra conjecture asserting `KindlerSafraPermConjecture d` for all $d$. -/
def KindlerSafraPermConjectureFull : Prop := ∀ d : ℕ, KindlerSafraPermConjecture d

lemma kindlerSafraPermConjectureFull_def :
    KindlerSafraPermConjectureFull = ∀ d : ℕ, KindlerSafraPermConjecture d := by rfl

lemma kindlerSafraPermConjectureFull_iff :
    KindlerSafraPermConjectureFull ↔ ∀ d : ℕ, KindlerSafraPermConjecture d := by rfl

/-- Unconditional degree-zero Kindler–Safra stability on the symmetric group with $C = 3$. -/
theorem kindlerSafraPermConjecture_zero : KindlerSafraPermConjecture 0 := by
  refine ⟨3, by norm_num, fun n _ f ε hf ⟨g, hg0, hgε⟩ hlo hhi ↦ ?_⟩
  rcases hasPermDegreeLE_zero_iff.mp hg0 with ⟨c, hc⟩
  refine ⟨0, isBooleanValued_zero, hasPermDegreeLE_const 0 0, ?_⟩
  have hf0 : symExpect (fun π ↦ (f π - (0 : Equiv.Perm (Fin n) → ℝ) π) ^ 2) = symExpect f := by
    congr 1; ext π; simp [hf.sq_eq_self π]
  have hfg : symExpect (fun π ↦ (f π - g π) ^ 2) = (1 - 2 * c) * symExpect f + c ^ 2 := by
    rw [show (fun π ↦ (f π - g π) ^ 2) = fun π ↦ (1 - 2 * c) * f π + c ^ 2 by
      ext π; rw [hc π]; linear_combination hf.sq_eq_self π,
      symExpect_add, symExpect_smul, symExpect_const]
  rw [hf0]; nlinarith [hfg, sq_nonneg (c - symExpect f)]

/-- Explicit degree-two $\{0, 1\}$-valued non-dictator $x_{00}(\pi)\,x_{11}(\pi)$ on `Fin 4`. -/
theorem exists_degree_two_boolean_not_dictator :
    ∃ f : Equiv.Perm (Fin 4) → ℝ,
      IsBooleanValued f ∧ HasPermDegreeLE 2 f ∧ ¬ IsPermDictator f := by
  let f : Equiv.Perm (Fin 4) → ℝ := fun π ↦ permCoord 0 0 π * permCoord 1 1 π
  refine ⟨f, isBooleanValued_iff.mpr fun π ↦ ?_,
    (hasPermDegreeLE_one_permCoord 0 0).mul (hasPermDegreeLE_one_permCoord 1 1), fun hdict ↦ ?_⟩
  · rcases isBooleanValued_iff.mp (isBooleanValued_permCoord 0 0) π with h | h <;>
      rcases isBooleanValued_iff.mp (isBooleanValued_permCoord 1 1) π with g | g <;>
      simp [f, h, g]
  · have hf : f 1 = 1 ∧ f (Equiv.swap 0 2) = 0 ∧ f (Equiv.swap 1 3) = 0 := by
      simp [f, permCoord_apply]
    rcases hdict.2 with ⟨i, hi⟩ | ⟨j, hj⟩
    · fin_cases i <;> first | linarith [hi 1 (Equiv.swap 1 3) (by decide)] |
        linarith [hi 1 (Equiv.swap 0 2) (by decide)]
    · fin_cases j <;> first | linarith [hj 1 (Equiv.swap 1 3) (by decide)] |
        linarith [hj 1 (Equiv.swap 0 2) (by decide)]
end KindlerSafra

end BooleanFunction
