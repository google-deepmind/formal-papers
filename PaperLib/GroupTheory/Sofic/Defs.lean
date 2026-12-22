module

public import TauCeti.GroupTheory.Perm.DistErr.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Normalized Hamming Geometry, Cut Traces, and Intrinsic Sofic Approximations

This module develops the normalized Hamming metric and normalized fixed-point trace on finite
permutation groups `Equiv.Perm α`, bridges them to `Equiv.Perm.movedNorm` and `Equiv.Perm.distErr`
from `TauCeti`, constructs tensor, disjoint-sum, and amplification block homomorphisms on
`Fin`-indexed symmetric groups, formalizes invariant cutting subsets and cut traces on general
carriers, and defines intrinsic `(F, ε)`-sofic approximations (`Group.IsSoficApprox`) and the sofic
group typeclass (`Group.IsSofic`) together with its weak-inequality and universe-polymorphic
finite-set characterizations.

## Main declarations

- `Equiv.Perm.normHammingDist`, `Equiv.Perm.normHammingDist_eq_zero_iff`,
  `Equiv.Perm.normHammingDist_eq_movedNorm_div`, `Equiv.Perm.normHammingDist_eq_distErr`,
  `Equiv.Perm.normHammingDist_triangle`, `Equiv.Perm.normHammingDist_mul_le_add`,
  `Equiv.Perm.normHammingDist_permCongr`, `Equiv.Perm.normHammingDist_one_finRotate`:
  normalized Hamming distance on `Equiv.Perm α`, point-separation, bridges to `TauCeti` moved-point
  norms and cross-degree distances, bi-invariance, subadditivity, transport invariance, and cyclic
  witness.
- `Equiv.Perm.permTrace`, `Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist`,
  `Equiv.Perm.permTrace_eq_card_fixed_div`, `Equiv.Perm.card_fixed_eq_card_mul_permTrace`:
  normalized permutation trace and fixed-point ratio formulas.
- `Equiv.Perm.finTensor`, `Equiv.Perm.finTensorHom`, `Equiv.Perm.permTrace_finTensor`,
  `Equiv.Perm.finDisjointSum`, `Equiv.Perm.finDisjointSumHom`,
  `Equiv.Perm.mul_permTrace_finDisjointSum`, `Equiv.Perm.finAmplify`, `Equiv.Perm.finAmplifyHom`,
  `Equiv.Perm.normHammingDist_finAmplify`, `Equiv.Perm.permTrace_finAmplify`:
  tensor product, disjoint-union sum, and amplification homomorphisms on `Equiv.Perm (Fin n)` with
  trace and Hamming-distance laws.
- `Equiv.Perm.IsInvariantFinset`, `Equiv.Perm.IsInvariantFinset.sdiff`, `Equiv.Perm.cutEquiv`,
  `Equiv.Perm.cutTrace`, `Equiv.Perm.cutTrace_eq_permTrace_cutEquiv`,
  `Equiv.Perm.cutTrace_eq_permTrace_cutEquiv_self`, `Equiv.Perm.cutTrace_disjoint_union`,
  `Equiv.Perm.permTrace_eq_convexComb_cutTrace`:
  invariant finite cutting subsets, Boolean closure, restricted permutations, cut traces, and
  convex-combination decomposition.
- `Group.IsSoficApprox`, `Group.isSoficApprox_iff_normHammingDist`, `Group.IsSofic`,
  `Group.isSofic_iff_le`, `Group.isSofic_iff_normHammingDist_le`,
  `Group.isSofic_iff_forall_exists_fintype_perm`, `Group.isSofic_iff_forall_exists_fintype_perm_le`,
  `Group.isSofic_iff_forall_exists_fintype_card_lt`:
  intrinsic `(F, ε)`-sofic approximations, the `Prop`-valued class of sofic groups, non-vacuity and
  non-tautology witnesses on `Equiv.Perm (Fin 2)`, and equivalent characterizations.

## References

* Michael Chapman, Alexander Lubotzky, *Stability of Homomorphisms, Coverings and Cocycles II:
  Examples, Applications and Open problems*, arXiv:2311.06706 (2023) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

section NormHammingDist

/-- The normalized Hamming distance
$d_H(\sigma, \tau) = |\{x \in \alpha \mid \sigma(x) \ne \tau(x)\}| / |\alpha|$ between two
permutations of a finite type $\alpha$ (taking the value $0$ when $\alpha$ is empty). -/
noncomputable def normHammingDist {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) : ℝ := by
  classical exact (hammingDist ⇑σ ⇑τ : ℝ) / (Fintype.card α : ℝ)

/-- Definitional unfolding of `Equiv.Perm.normHammingDist`. -/
theorem normHammingDist_def {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ = by classical exact (hammingDist ⇑σ ⇑τ : ℝ) / (Fintype.card α : ℝ) := rfl

/-- Under `DecidableEq α`, `normHammingDist` equals `hammingDist ⇑σ ⇑τ` divided by `card α`. -/
theorem normHammingDist_eq_hammingDist_div {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ = (hammingDist ⇑σ ⇑τ : ℝ) / (Fintype.card α : ℝ) := by
  rw [normHammingDist_def]
  congr

/-- Under `DecidableEq α`, `normHammingDist` equals `movedNorm α (σ⁻¹ * τ)` divided by `card α`. -/
theorem normHammingDist_eq_movedNorm_div {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ = movedNorm α (σ⁻¹ * τ) / (Fintype.card α : ℝ) := by
  rw [normHammingDist_eq_hammingDist_div, hammingDist_eq_movedNorm]

/-- Under `DecidableEq α`, `normHammingDist` equals the fraction of points where `σ` and `τ`
disagree. -/
theorem normHammingDist_eq_filter_card_div {α : Type*} [Fintype α] [DecidableEq α]
    (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ =
      ((Finset.univ.filter fun x : α ↦ σ x ≠ τ x).card : ℝ) / (Fintype.card α : ℝ) := by
  rw [normHammingDist_eq_hammingDist_div, hammingDist]

/-- On `Fin n` with `n ≠ 0`, `Equiv.Perm.normHammingDist` coincides with `Equiv.Perm.distErr`. -/
theorem normHammingDist_eq_distErr {n : ℕ} [NeZero n] (σ τ : Equiv.Perm (Fin n)) :
    σ.normHammingDist τ = σ.distErr τ := by
  rw [normHammingDist_eq_hammingDist_div, distErr_eq_hammingDist_div, Fintype.card_fin]

/-- On an empty finite type, `Equiv.Perm.normHammingDist` vanishes. -/
theorem normHammingDist_of_isEmpty {α : Type*} [Fintype α] [IsEmpty α] (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ = 0 := by
  classical rw [normHammingDist_eq_hammingDist_div, Fintype.card_eq_zero, Nat.cast_zero, div_zero]

/-- Every permutation has normalized Hamming distance `0` from itself. -/
@[simp, grind =]
theorem normHammingDist_self {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    σ.normHammingDist σ = 0 := by
  classical rw [normHammingDist_eq_hammingDist_div, hammingDist_self, Nat.cast_zero, zero_div]

/-- Point-separation of `normHammingDist`: $d_H(\sigma, \tau) = 0$ iff $\sigma = \tau$. -/
@[simp, grind =]
theorem normHammingDist_eq_zero_iff {α : Type*} [Fintype α] {σ τ : Equiv.Perm α} :
    σ.normHammingDist τ = 0 ↔ σ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ normHammingDist_self σ⟩
  classical
  rcases isEmpty_or_nonempty α with hempty | hne
  · ext x; exact IsEmpty.elim hempty x
  · have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [normHammingDist_eq_hammingDist_div, div_eq_zero_iff] at h
    exact DFunLike.coe_injective
      (hammingDist_eq_zero.mp (Nat.cast_eq_zero.mp (h.resolve_right hcard)))

/-- Symmetry of `Equiv.Perm.normHammingDist`. -/
theorem normHammingDist_comm {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ = τ.normHammingDist σ := by
  classical rw [normHammingDist_eq_hammingDist_div, normHammingDist_eq_hammingDist_div,
    hammingDist_comm]

/-- Nonnegativity of `Equiv.Perm.normHammingDist`. -/
theorem normHammingDist_nonneg {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    0 ≤ σ.normHammingDist τ := by
  classical rw [normHammingDist_eq_hammingDist_div]; positivity

/-- Upper bound `d_H(σ, τ) ≤ 1` for `Equiv.Perm.normHammingDist`. -/
theorem normHammingDist_le_one {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ ≤ 1 := by
  classical
  rw [normHammingDist_eq_hammingDist_div]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr hammingDist_le_card_fintype) (Nat.cast_nonneg _)

/-- The normalized Hamming distance between any two permutations lies in `Set.Icc 0 1`. -/
theorem normHammingDist_mem_Icc {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    σ.normHammingDist τ ∈ Set.Icc 0 1 :=
  ⟨normHammingDist_nonneg σ τ, normHammingDist_le_one σ τ⟩

/-- Triangle inequality for `Equiv.Perm.normHammingDist`. -/
theorem normHammingDist_triangle {α : Type*} [Fintype α] (σ τ ρ : Equiv.Perm α) :
    σ.normHammingDist ρ ≤ σ.normHammingDist τ + τ.normHammingDist ρ := by
  classical
  rw [normHammingDist_eq_hammingDist_div, normHammingDist_eq_hammingDist_div,
    normHammingDist_eq_hammingDist_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle ⇑σ ⇑τ ⇑ρ)
    (Nat.cast_nonneg _)

/-- Left-multiplication invariance of `Equiv.Perm.normHammingDist`. -/
@[simp, grind =]
theorem normHammingDist_mul_left {α : Type*} [Fintype α] (γ σ τ : Equiv.Perm α) :
    (γ * σ).normHammingDist (γ * τ) = σ.normHammingDist τ := by
  classical
  rw [normHammingDist_eq_movedNorm_div, normHammingDist_eq_movedNorm_div, mul_inv_rev,
    mul_assoc, inv_mul_cancel_left]

/-- Right-multiplication invariance of `Equiv.Perm.normHammingDist`. -/
@[simp, grind =]
theorem normHammingDist_mul_right {α : Type*} [Fintype α] (σ τ γ : Equiv.Perm α) :
    (σ * γ).normHammingDist (τ * γ) = σ.normHammingDist τ := by
  classical
  rw [normHammingDist_eq_movedNorm_div, normHammingDist_eq_movedNorm_div]
  have h : (σ * γ)⁻¹ * (τ * γ) = γ⁻¹ * (σ⁻¹ * τ) * (γ⁻¹)⁻¹ := by group
  rw [h, movedNorm_conj]

/-- Inversion invariance of `Equiv.Perm.normHammingDist`. -/
@[simp, grind =]
theorem normHammingDist_inv {α : Type*} [Fintype α] (σ τ : Equiv.Perm α) :
    σ⁻¹.normHammingDist τ⁻¹ = σ.normHammingDist τ := by
  rw [← normHammingDist_mul_left σ, ← normHammingDist_mul_right _ _ τ, mul_inv_cancel,
    one_mul, mul_assoc, inv_mul_cancel, mul_one, normHammingDist_comm]

/-- Conjugation invariance of `Equiv.Perm.normHammingDist`. -/
theorem normHammingDist_conj {α : Type*} [Fintype α] (γ σ τ : Equiv.Perm α) :
    (γ * σ * γ⁻¹).normHammingDist (γ * τ * γ⁻¹) = σ.normHammingDist τ := by
  rw [normHammingDist_mul_right, normHammingDist_mul_left]

/-- Subadditivity of `Equiv.Perm.normHammingDist` under multiplication:
$d_H(\sigma_1 \sigma_2, \tau_1 \tau_2) \le d_H(\sigma_1, \tau_1) + d_H(\sigma_2, \tau_2)$. -/
theorem normHammingDist_mul_le_add {α : Type*} [Fintype α] (σ₁ σ₂ τ₁ τ₂ : Equiv.Perm α) :
    (σ₁ * σ₂).normHammingDist (τ₁ * τ₂) ≤ σ₁.normHammingDist τ₁ + σ₂.normHammingDist τ₂ := by
  calc (σ₁ * σ₂).normHammingDist (τ₁ * τ₂)
    _ ≤ (σ₁ * σ₂).normHammingDist (σ₁ * τ₂) + (σ₁ * τ₂).normHammingDist (τ₁ * τ₂) :=
      normHammingDist_triangle _ _ _
    _ = σ₁.normHammingDist τ₁ + σ₂.normHammingDist τ₂ := by
      rw [normHammingDist_mul_left, normHammingDist_mul_right, add_comm]

/-- Transporting permutations along `e : α ≃ β` preserves `Equiv.Perm.normHammingDist`. -/
@[simp, grind =]
theorem normHammingDist_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ τ : Equiv.Perm α) :
    (e.permCongr σ).normHammingDist (e.permCongr τ) = σ.normHammingDist τ := by
  classical
  rw [normHammingDist_eq_filter_card_div, normHammingDist_eq_filter_card_div, Fintype.card_congr e]
  congr 2
  refine Finset.card_bij (fun y _ ↦ e.symm y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
    (fun x hx ↦ ⟨e x, ?_, e.symm_apply_apply x⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact fun h ↦ hy (by simp [Equiv.permCongr_apply, h])
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun h ↦ hx (e.injective (by simpa [Equiv.permCongr_apply] using h))

/-- For `2 ≤ m`, the cyclic rotation `finRotate m` is at normalized Hamming distance `1` from the
identity permutation on `Fin m`. -/
theorem normHammingDist_one_finRotate {m : ℕ} (hm : 2 ≤ m) :
    (1 : Equiv.Perm (Fin m)).normHammingDist (finRotate m) = 1 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [normHammingDist_eq_movedNorm_div, inv_one, one_mul, movedNorm_apply,
    supportFinset_finRotate_of_le hm, Finset.card_univ, Fintype.card_fin, div_self hm0]

end NormHammingDist

section PermTrace

/-- The normalized permutation trace $\mathrm{Tr}(\sigma) = 1 - d_H(\sigma, 1)$ on a finite type
`α`. -/
noncomputable def permTrace {α : Type*} [Fintype α] (σ : Equiv.Perm α) : ℝ :=
  1 - σ.normHammingDist 1

/-- Definitional unfolding of `Equiv.Perm.permTrace`. -/
theorem permTrace_def {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    σ.permTrace = 1 - σ.normHammingDist 1 := rfl

/-- The normalized permutation trace of the identity permutation equals `1`. -/
@[simp, grind =]
theorem permTrace_one {α : Type*} [Fintype α] : (1 : Equiv.Perm α).permTrace = 1 := by
  simp [permTrace_def]

/-- Nonnegativity of `Equiv.Perm.permTrace`. -/
theorem permTrace_nonneg {α : Type*} [Fintype α] (σ : Equiv.Perm α) : 0 ≤ σ.permTrace :=
  sub_nonneg.mpr (normHammingDist_le_one σ 1)

/-- Upper bound `σ.permTrace ≤ 1` for `Equiv.Perm.permTrace`. -/
theorem permTrace_le_one {α : Type*} [Fintype α] (σ : Equiv.Perm α) : σ.permTrace ≤ 1 :=
  sub_le_self 1 (normHammingDist_nonneg σ 1)

/-- The normalized permutation trace of any permutation lies in `Set.Icc 0 1`. -/
theorem permTrace_mem_Icc {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    σ.permTrace ∈ Set.Icc 0 1 :=
  ⟨permTrace_nonneg σ, permTrace_le_one σ⟩

/-- Inversion invariance of `Equiv.Perm.permTrace`. -/
@[simp, grind =]
theorem permTrace_inv {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    σ⁻¹.permTrace = σ.permTrace := by
  rw [permTrace_def, permTrace_def, ← normHammingDist_inv, inv_inv, inv_one]

/-- Conjugation invariance of `Equiv.Perm.permTrace`. -/
@[simp, grind =]
theorem permTrace_conj {α : Type*} [Fintype α] (γ σ : Equiv.Perm α) :
    (γ * σ * γ⁻¹).permTrace = σ.permTrace := by
  rw [permTrace_def, permTrace_def, ← normHammingDist_conj γ σ 1, mul_one, mul_inv_cancel]

/-- Transporting a permutation along an equivalence `e : α ≃ β` preserves `Equiv.Perm.permTrace`. -/
@[simp, grind =]
theorem permTrace_permCongr {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    (e.permCongr σ).permTrace = σ.permTrace := by
  have h1 : e.permCongr (1 : Equiv.Perm α) = 1 := by ext; simp
  rw [permTrace_def, permTrace_def, ← h1, normHammingDist_permCongr]

/-- Identity relating normalized permutation trace and normalized Hamming distance:
$1 - \mathrm{Tr}(\sigma^{-1} \tau) = d_H(\sigma, \tau)$. -/
theorem one_sub_permTrace_inv_mul_eq_normHammingDist {α : Type*} [Fintype α]
    (σ τ : Equiv.Perm α) :
    1 - (σ⁻¹ * τ).permTrace = σ.normHammingDist τ := by
  rw [permTrace_def, sub_sub_cancel, ← normHammingDist_mul_left σ, mul_inv_cancel_left, mul_one,
    normHammingDist_comm]

/-- On a nonempty finite type `α` with `DecidableEq α`, `Equiv.Perm.permTrace` equals the fraction
of fixed points of `σ`. -/
theorem permTrace_eq_card_fixed_div {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (σ : Equiv.Perm α) :
    σ.permTrace =
      ((Finset.univ.filter fun x : α ↦ σ x = x).card : ℝ) / (Fintype.card α : ℝ) := by
  have hcard : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hpart : ((Finset.univ.filter fun x : α ↦ σ x = x).card : ℝ) +
      ((Finset.univ.filter fun x : α ↦ ¬ σ x = x).card : ℝ) = (Fintype.card α : ℝ) := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (fun x : α ↦ σ x = x)).trans
      Finset.card_univ
  have hne_eq : (Finset.univ.filter fun x : α ↦ σ x ≠ (1 : Equiv.Perm α) x) =
      Finset.univ.filter fun x : α ↦ ¬ σ x = x := Finset.filter_congr fun _ _ ↦ by simp
  rw [permTrace_def, normHammingDist_eq_filter_card_div, hne_eq]
  field_simp
  linarith

/-- For `0 < n`, the normalized trace of `σ : Equiv.Perm (Fin n)` equals the fixed-point count of
`σ` divided by `n`. -/
theorem permTrace_fin_eq_card_fixed_div {n : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin n)) :
    σ.permTrace = ((Finset.univ.filter fun i : Fin n ↦ σ i = i).card : ℝ) / (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [permTrace_eq_card_fixed_div, Fintype.card_fin]

/-- Unnormalized fixed-point count identity $|\mathrm{Fix}(\sigma)| = |\alpha|\,\mathrm{Tr}(\sigma)$
on any finite type `α` (including empty `α`). -/
theorem card_fixed_eq_card_mul_permTrace {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    ((Finset.univ.filter fun x : α ↦ σ x = x).card : ℝ) = (Fintype.card α : ℝ) * σ.permTrace := by
  rcases isEmpty_or_nonempty α with h | h
  · simp [Fintype.card_eq_zero]
  · rw [permTrace_eq_card_fixed_div, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end PermTrace

section BlockOperations

/-- The tensor product permutation $\sigma \otimes \tau \in \mathrm{Perm}(\mathrm{Fin}(m n))$
obtained by conjugating $\sigma \times \tau$ along `finProdFinEquiv`. -/
def finTensor {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m * n)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr σ τ).trans finProdFinEquiv)

/-- Definitional unfolding of `Equiv.Perm.finTensor`. -/
theorem finTensor_def {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    finTensor σ τ = finProdFinEquiv.symm.trans ((Equiv.prodCongr σ τ).trans finProdFinEquiv) := rfl

/-- Action of `Equiv.Perm.finTensor` on `finProdFinEquiv x`. -/
@[simp, grind =]
theorem finTensor_apply_finProdFinEquiv {m n : ℕ} (σ : Equiv.Perm (Fin m))
    (τ : Equiv.Perm (Fin n)) (x : Fin m × Fin n) :
    finTensor σ τ (finProdFinEquiv x) = finProdFinEquiv (σ x.1, τ x.2) := by
  simp only [finTensor_def, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- The tensor product of identity permutations is the identity permutation. -/
@[simp, grind =]
theorem finTensor_one {m n : ℕ} :
    finTensor (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x; obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective x; simp

/-- Multiplicativity of `Equiv.Perm.finTensor` in both factors. -/
@[simp, grind =]
theorem finTensor_mul {m n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m)) (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    finTensor (σ₁ * σ₂) (τ₁ * τ₂) = finTensor σ₁ τ₁ * finTensor σ₂ τ₂ := by
  ext x; obtain ⟨y, rfl⟩ := finProdFinEquiv.surjective x; simp [mul_apply]

/-- The tensor product $(\sigma, \tau) \mapsto \sigma \otimes \tau$ bundled as a group homomorphism
`Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m * n))`. -/
def finTensorHom (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m * n)) where
  toFun p := finTensor p.1 p.2
  map_one' := finTensor_one
  map_mul' p q := finTensor_mul p.1 q.1 p.2 q.2

/-- Definitional unfolding of `Equiv.Perm.finTensorHom`. -/
theorem finTensorHom_def (m n : ℕ) :
    finTensorHom m n =
      ⟨⟨fun p ↦ finTensor p.1 p.2, finTensor_one⟩, fun p q ↦ finTensor_mul p.1 q.1 p.2 q.2⟩ := rfl

/-- Evaluation of `Equiv.Perm.finTensorHom` equals `Equiv.Perm.finTensor`. -/
@[simp, grind =]
theorem finTensorHom_apply {m n : ℕ} (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :
    finTensorHom m n p = finTensor p.1 p.2 := rfl

/-- Inversion compatibility of `Equiv.Perm.finTensor`. -/
@[simp, grind =]
theorem finTensor_inv {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (finTensor σ τ)⁻¹ = finTensor σ⁻¹ τ⁻¹ :=
  ((finTensorHom m n).map_inv (σ, τ)).symm

/-- For `0 < m` and `0 < n`, `Equiv.Perm.permTrace` is multiplicative under `Equiv.Perm.finTensor`:
$\mathrm{Tr}(\sigma \otimes \tau) = \mathrm{Tr}(\sigma)\,\mathrm{Tr}(\tau)$. -/
theorem permTrace_finTensor {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (finTensor σ τ).permTrace = σ.permTrace * τ.permTrace := by
  rw [permTrace_fin_eq_card_fixed_div hm, permTrace_fin_eq_card_fixed_div hn,
    permTrace_fin_eq_card_fixed_div (Nat.mul_pos hm hn)]
  have hcard : (Finset.univ.filter fun k : Fin (m * n) ↦ finTensor σ τ k = k).card =
      (Finset.univ.filter fun i : Fin m ↦ σ i = i).card *
        (Finset.univ.filter fun j : Fin n ↦ τ j = j).card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun k _ ↦ finProdFinEquiv.symm k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ finProdFinEquiv.symm.injective h)
      (fun p hp ↦ ⟨finProdFinEquiv p, ?_, finProdFinEquiv.symm_apply_apply p⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hk ⊢
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
      simp only [finTensor_apply_finProdFinEquiv, Equiv.apply_eq_iff_eq, Prod.mk.injEq] at hk
      simpa using hk
    · rcases p with ⟨i, j⟩
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      simp [hp.1, hp.2]
  rw [hcard, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

/-- The disjoint-union sum $\sigma \oplus \tau \in \mathrm{Perm}(\mathrm{Fin}(m + n))$ obtained by
conjugating $\sigma \sqcup \tau$ along `finSumFinEquiv`. -/
def finDisjointSum {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (m + n)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv)

/-- Definitional unfolding of `Equiv.Perm.finDisjointSum`. -/
theorem finDisjointSum_def {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    finDisjointSum σ τ = finSumFinEquiv.symm.trans ((Equiv.sumCongr σ τ).trans finSumFinEquiv) :=
  rfl

/-- Action of `Equiv.Perm.finDisjointSum` on left summand elements `Fin.castAdd n i`. -/
@[simp, grind =]
theorem finDisjointSum_apply_castAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (i : Fin m) : finDisjointSum σ τ (Fin.castAdd n i) = Fin.castAdd n (σ i) := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_left]
  simp [finDisjointSum_def]

/-- Action of `Equiv.Perm.finDisjointSum` on right summand elements `Fin.natAdd m j`. -/
@[simp, grind =]
theorem finDisjointSum_apply_natAdd {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n))
    (j : Fin n) : finDisjointSum σ τ (Fin.natAdd m j) = Fin.natAdd m (τ j) := by
  rw [← finSumFinEquiv_apply_right, ← finSumFinEquiv_apply_right]
  simp [finDisjointSum_def]

/-- The disjoint-union sum of identity permutations is the identity permutation. -/
@[simp, grind =]
theorem finDisjointSum_one {m n : ℕ} :
    finDisjointSum (1 : Equiv.Perm (Fin m)) (1 : Equiv.Perm (Fin n)) = 1 := by
  ext x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x; cases y <;> simp [finDisjointSum_def]

/-- Multiplicativity of `Equiv.Perm.finDisjointSum` in both summands. -/
@[simp, grind =]
theorem finDisjointSum_mul {m n : ℕ} (σ₁ σ₂ : Equiv.Perm (Fin m)) (τ₁ τ₂ : Equiv.Perm (Fin n)) :
    finDisjointSum (σ₁ * σ₂) (τ₁ * τ₂) = finDisjointSum σ₁ τ₁ * finDisjointSum σ₂ τ₂ := by
  ext x; obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective x
  cases y <;> simp [finDisjointSum_def, mul_apply]

/-- The disjoint-union sum $(\sigma, \tau) \mapsto \sigma \oplus \tau$ bundled as a group
homomorphism `Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + n))`. -/
def finDisjointSumHom (m n : ℕ) :
    Equiv.Perm (Fin m) × Equiv.Perm (Fin n) →* Equiv.Perm (Fin (m + n)) where
  toFun p := finDisjointSum p.1 p.2
  map_one' := finDisjointSum_one
  map_mul' p q := finDisjointSum_mul p.1 q.1 p.2 q.2

/-- Definitional unfolding of `Equiv.Perm.finDisjointSumHom`. -/
theorem finDisjointSumHom_def (m n : ℕ) :
    finDisjointSumHom m n =
      ⟨⟨fun p ↦ finDisjointSum p.1 p.2, finDisjointSum_one⟩,
        fun p q ↦ finDisjointSum_mul p.1 q.1 p.2 q.2⟩ := rfl

/-- Evaluation of `Equiv.Perm.finDisjointSumHom` equals `Equiv.Perm.finDisjointSum`. -/
@[simp, grind =]
theorem finDisjointSumHom_apply {m n : ℕ} (p : Equiv.Perm (Fin m) × Equiv.Perm (Fin n)) :
    finDisjointSumHom m n p = finDisjointSum p.1 p.2 := rfl

/-- Inversion compatibility of `Equiv.Perm.finDisjointSum`. -/
@[simp, grind =]
theorem finDisjointSum_inv {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    (finDisjointSum σ τ)⁻¹ = finDisjointSum σ⁻¹ τ⁻¹ :=
  ((finDisjointSumHom m n).map_inv (σ, τ)).symm

/-- Unnormalized trace additivity for `Equiv.Perm.finDisjointSum`:
$(m + n)\,\mathrm{Tr}(\sigma \oplus \tau) = m\,\mathrm{Tr}(\sigma) + n\,\mathrm{Tr}(\tau)$. -/
theorem mul_permTrace_finDisjointSum {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    ((m + n : ℕ) : ℝ) * (finDisjointSum σ τ).permTrace =
      (m : ℝ) * σ.permTrace + (n : ℝ) * τ.permTrace := by
  rw [show ((m + n : ℕ) : ℝ) = Fintype.card (Fin (m + n)) by simp,
    show (m : ℝ) = Fintype.card (Fin m) by simp, show (n : ℝ) = Fintype.card (Fin n) by simp,
    ← card_fixed_eq_card_mul_permTrace, ← card_fixed_eq_card_mul_permTrace,
    ← card_fixed_eq_card_mul_permTrace]
  norm_cast
  have hbij : (Finset.univ.filter fun k : Fin (m + n) ↦ finDisjointSum σ τ k = k).card =
      (Finset.univ.filter fun y : Fin m ⊕ Fin n ↦ Equiv.sumCongr σ τ y = y).card := by
    refine Finset.card_bij (fun k _ ↦ finSumFinEquiv.symm k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h ↦ finSumFinEquiv.symm.injective h)
      (fun y hy ↦ ⟨finSumFinEquiv y, ?_, finSumFinEquiv.symm_apply_apply y⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective k
      cases y <;> simpa [finDisjointSum_def] using hk
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      cases y <;> simpa [finDisjointSum_def] using hy
  have hunion : (Finset.univ.filter fun y : Fin m ⊕ Fin n ↦ Equiv.sumCongr σ τ y = y) =
      (Finset.univ.filter fun i : Fin m ↦ σ i = i).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.filter fun j : Fin n ↦ τ j = j).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext y; cases y <;> simp
  rw [hbij, hunion, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  simp [Finset.disjoint_left]

/-- Tensor amplification $\sigma \otimes \mathrm{Id}_r \in \mathrm{Perm}(\mathrm{Fin}(n r))$ of
`σ : Equiv.Perm (Fin n)` along `finProdFinEquiv`. -/
def finAmplify {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n * r)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr σ (Equiv.refl (Fin r))).trans finProdFinEquiv)

/-- Definitional unfolding of `Equiv.Perm.finAmplify`. -/
theorem finAmplify_def {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) :
    finAmplify r σ =
      finProdFinEquiv.symm.trans
        ((Equiv.prodCongr σ (Equiv.refl (Fin r))).trans finProdFinEquiv) := rfl

/-- Action of `Equiv.Perm.finAmplify` on `finProdFinEquiv x`. -/
@[simp, grind =]
theorem finAmplify_apply_finProdFinEquiv {n r : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n × Fin r) :
    finAmplify r σ (finProdFinEquiv x) = finProdFinEquiv (σ x.1, x.2) := by
  simp only [finAmplify_def, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Tensor amplification sends the identity permutation to the identity permutation. -/
@[simp, grind =]
theorem finAmplify_one {n : ℕ} (r : ℕ) : finAmplify r (1 : Equiv.Perm (Fin n)) = 1 :=
  finTensor_one

/-- Tensor amplification preserves multiplication of permutations. -/
@[simp, grind =]
theorem finAmplify_mul {n : ℕ} (r : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    finAmplify r (σ * τ) = finAmplify r σ * finAmplify r τ := by
  change finTensor (σ * τ) (1 * 1) = finTensor σ 1 * finTensor τ 1
  exact finTensor_mul σ τ 1 1

/-- Tensor amplification $\sigma \mapsto \sigma \otimes \mathrm{Id}_r$ bundled as a group
homomorphism `Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n * r))`. -/
def finAmplifyHom (n r : ℕ) : Equiv.Perm (Fin n) →* Equiv.Perm (Fin (n * r)) where
  toFun := finAmplify r
  map_one' := finAmplify_one r
  map_mul' := finAmplify_mul r

/-- Definitional unfolding of `Equiv.Perm.finAmplifyHom`. -/
theorem finAmplifyHom_def (n r : ℕ) :
    finAmplifyHom n r = ⟨⟨finAmplify r, finAmplify_one r⟩, finAmplify_mul r⟩ := rfl

/-- Evaluation of `Equiv.Perm.finAmplifyHom` equals `Equiv.Perm.finAmplify`. -/
@[simp, grind =]
theorem finAmplifyHom_apply {n r : ℕ} (σ : Equiv.Perm (Fin n)) :
    finAmplifyHom n r σ = finAmplify r σ := rfl

/-- Tensor amplification commutes with inversion. -/
@[simp, grind =]
theorem finAmplify_inv {n : ℕ} (r : ℕ) (σ : Equiv.Perm (Fin n)) :
    finAmplify r σ⁻¹ = (finAmplify r σ)⁻¹ :=
  (finAmplifyHom n r).map_inv σ

/-- For `0 < r`, tensor amplification preserves `Equiv.Perm.normHammingDist`. -/
@[simp, grind =]
theorem normHammingDist_finAmplify {n r : ℕ} (hr : 0 < r) (σ τ : Equiv.Perm (Fin n)) :
    (finAmplify r σ).normHammingDist (finAmplify r τ) = σ.normHammingDist τ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (Fin (0 * r)) := by simp
    rw [normHammingDist_of_isEmpty, normHammingDist_of_isEmpty]
  · have heq : ∀ ρ : Equiv.Perm (Fin n), finAmplify r ρ = finTensor ρ (1 : Equiv.Perm (Fin r)) :=
      fun _ ↦ rfl
    rw [← one_sub_permTrace_inv_mul_eq_normHammingDist, ← finAmplify_inv, ← finAmplify_mul, heq,
      permTrace_finTensor hn hr, permTrace_one, mul_one,
      one_sub_permTrace_inv_mul_eq_normHammingDist]

/-- For `0 < r`, tensor amplification preserves `Equiv.Perm.permTrace`. -/
@[simp, grind =]
theorem permTrace_finAmplify {n r : ℕ} (hr : 0 < r) (σ : Equiv.Perm (Fin n)) :
    (finAmplify r σ).permTrace = σ.permTrace := by
  rw [permTrace_def, permTrace_def, ← finAmplify_one r, normHammingDist_finAmplify hr]

end BlockOperations

section InvariantFinsetAndCutTrace

/-- A finite subset `S : Finset α` is invariant under `σ : Equiv.Perm α` if `σ x ∈ S` for every
`x ∈ S`. -/
def IsInvariantFinset {α : Type*} (σ : Equiv.Perm α) (S : Finset α) : Prop :=
  ∀ x ∈ S, σ x ∈ S

/-- Definitional unfolding of `Equiv.Perm.IsInvariantFinset`. -/
theorem isInvariantFinset_def {α : Type*} (σ : Equiv.Perm α) (S : Finset α) :
    σ.IsInvariantFinset S = (∀ x ∈ S, σ x ∈ S) := rfl

/-- Logical characterization of `Equiv.Perm.IsInvariantFinset`. -/
@[simp, grind =]
theorem isInvariantFinset_iff {α : Type*} (σ : Equiv.Perm α) (S : Finset α) :
    σ.IsInvariantFinset S ↔ ∀ x ∈ S, σ x ∈ S := Iff.rfl

/-- Every finite subset is invariant under the identity permutation. -/
theorem isInvariantFinset_one {α : Type*} (S : Finset α) : (1 : Equiv.Perm α).IsInvariantFinset S :=
  fun _ hx ↦ hx

/-- The empty subset is invariant under every permutation. -/
theorem isInvariantFinset_empty {α : Type*} (σ : Equiv.Perm α) : σ.IsInvariantFinset ∅ :=
  fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)

/-- On a finite type `α`, `Finset.univ` is invariant under every permutation. -/
theorem isInvariantFinset_univ {α : Type*} [Fintype α] (σ : Equiv.Perm α) :
    σ.IsInvariantFinset Finset.univ :=
  fun _ _ ↦ Finset.mem_univ _

/-- Non-tautology witness: `{0}` in `Fin 2` is not invariant under `Equiv.swap 0 1`. -/
theorem not_isInvariantFinset_swap_singleton :
    ¬ (Equiv.swap (0 : Fin 2) 1).IsInvariantFinset {0} := by
  rw [isInvariantFinset_iff]; decide

/-- Forward invariance of a finite subset `S` under `σ` implies `S.image σ = S`. -/
theorem IsInvariantFinset.image_eq {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {S : Finset α}
    (hS : σ.IsInvariantFinset S) : S.image σ = S :=
  Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hS)
    (Finset.card_image_of_injective S σ.injective).ge

/-- Forward invariance of a finite subset `S` under `σ` implies invariance under `σ⁻¹`. -/
theorem IsInvariantFinset.inv {α : Type*} {σ : Equiv.Perm α} {S : Finset α}
    (hS : σ.IsInvariantFinset S) : σ⁻¹.IsInvariantFinset S := by
  classical
  intro x hx
  rw [← hS.image_eq, Finset.mem_image] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simpa using hy

/-- For a `σ`-invariant finite subset `S`, `σ x ∈ S` holds if and only if `x ∈ S`. -/
theorem IsInvariantFinset.mem_iff {α : Type*} {σ : Equiv.Perm α} {S : Finset α}
    (hS : σ.IsInvariantFinset S) (x : α) : σ x ∈ S ↔ x ∈ S :=
  ⟨fun hx ↦ by simpa using hS.inv (σ x) hx, fun hx ↦ hS x hx⟩

/-- Invariance of `S` is closed under multiplication of permutations. -/
theorem IsInvariantFinset.mul {α : Type*} {σ τ : Equiv.Perm α} {S : Finset α}
    (hσ : σ.IsInvariantFinset S) (hτ : τ.IsInvariantFinset S) : (σ * τ).IsInvariantFinset S :=
  fun x hx ↦ hσ (τ x) (hτ x hx)

/-- The union of two `σ`-invariant finite subsets is `σ`-invariant. -/
theorem IsInvariantFinset.union {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {S T : Finset α}
    (hS : σ.IsInvariantFinset S) (hT : σ.IsInvariantFinset T) : σ.IsInvariantFinset (S ∪ T) :=
  fun x hx ↦ (Finset.mem_union.mp hx).elim
    (fun hxS ↦ Finset.mem_union_left _ (hS x hxS))
    (fun hxT ↦ Finset.mem_union_right _ (hT x hxT))

/-- The intersection of two `σ`-invariant finite subsets is `σ`-invariant. -/
theorem IsInvariantFinset.inter {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {S T : Finset α}
    (hS : σ.IsInvariantFinset S) (hT : σ.IsInvariantFinset T) : σ.IsInvariantFinset (S ∩ T) :=
  fun x hx ↦ Finset.mem_inter.mpr ⟨hS x (Finset.mem_inter.mp hx).1, hT x (Finset.mem_inter.mp hx).2⟩

/-- The set difference of two `σ`-invariant finite subsets is `σ`-invariant. -/
theorem IsInvariantFinset.sdiff {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} {S T : Finset α}
    (hS : σ.IsInvariantFinset S) (hT : σ.IsInvariantFinset T) : σ.IsInvariantFinset (S \ T) := by
  intro x hx
  rcases Finset.mem_sdiff.mp hx with ⟨hxS, hxT⟩
  exact Finset.mem_sdiff.mpr ⟨hS x hxS, mt (hT.mem_iff x).mp hxT⟩

/-- On a finite type `α`, the complement of a `σ`-invariant finite subset is `σ`-invariant. -/
theorem IsInvariantFinset.compl {α : Type*} [Fintype α] [DecidableEq α] {σ : Equiv.Perm α}
    {S : Finset α} (hS : σ.IsInvariantFinset S) : σ.IsInvariantFinset Sᶜ :=
  Finset.compl_eq_univ_sdiff S ▸ (isInvariantFinset_univ σ).sdiff hS

/-- Restriction of `σ : Equiv.Perm α` to an invariant finite subset `S : Finset α` via
`Equiv.Perm.subtypePerm`. -/
def cutEquiv {α : Type*} (σ : Equiv.Perm α) (S : Finset α) (hS : σ.IsInvariantFinset S) :
    Equiv.Perm S :=
  σ.subtypePerm hS.mem_iff

/-- Definitional unfolding of `Equiv.Perm.cutEquiv`. -/
theorem cutEquiv_def {α : Type*} (σ : Equiv.Perm α) (S : Finset α) (hS : σ.IsInvariantFinset S) :
    σ.cutEquiv S hS = σ.subtypePerm hS.mem_iff := rfl

/-- Coercion formula for `Equiv.Perm.cutEquiv`. -/
@[simp, grind =]
theorem cutEquiv_apply_coe {α : Type*} (σ : Equiv.Perm α) (S : Finset α)
    (hS : σ.IsInvariantFinset S) (x : S) : ((σ.cutEquiv S hS x : S) : α) = σ x.val := rfl

/-- Coercion formula for the inverse equivalence of `Equiv.Perm.cutEquiv`. -/
@[simp, grind =]
theorem cutEquiv_symm_apply_coe {α : Type*} (σ : Equiv.Perm α) (S : Finset α)
    (hS : σ.IsInvariantFinset S) (x : S) : (((σ.cutEquiv S hS).symm x : S) : α) = σ⁻¹ x.val := rfl

/-- The normalized fixed-point cut trace $|\{x \in S \mid \sigma(x) = x\}| / |S|$ of a permutation
`σ : Equiv.Perm α` along a finite subset `S : Finset α` (taking the value `0` when `S = ∅`). -/
noncomputable def cutTrace {α : Type*} (S : Finset α) (σ : Equiv.Perm α) : ℝ := by
  classical exact ((S.filter fun x ↦ σ x = x).card : ℝ) / (S.card : ℝ)

/-- Definitional unfolding of `Equiv.Perm.cutTrace`. -/
theorem cutTrace_def {α : Type*} (S : Finset α) (σ : Equiv.Perm α) :
    cutTrace S σ = by classical exact ((S.filter fun x ↦ σ x = x).card : ℝ) / (S.card : ℝ) := rfl

/-- Under `DecidableEq α`, `cutTrace` equals `((S.filter fun x ↦ σ x = x).card : ℝ) / S.card`. -/
theorem cutTrace_eq_filter_card_div {α : Type*} [DecidableEq α] (S : Finset α)
    (σ : Equiv.Perm α) : cutTrace S σ = ((S.filter fun x ↦ σ x = x).card : ℝ) / (S.card : ℝ) := by
  rw [cutTrace_def]; congr

/-- Along the empty subset, `Equiv.Perm.cutTrace` vanishes. -/
@[simp, grind =]
theorem cutTrace_empty {α : Type*} (σ : Equiv.Perm α) : cutTrace (∅ : Finset α) σ = 0 := by
  classical simp [cutTrace_eq_filter_card_div]

/-- Nonnegativity of `Equiv.Perm.cutTrace`. -/
theorem cutTrace_nonneg {α : Type*} (S : Finset α) (σ : Equiv.Perm α) : 0 ≤ cutTrace S σ := by
  classical rw [cutTrace_eq_filter_card_div]; positivity

/-- Upper bound `cutTrace S σ ≤ 1` for every finite subset `S` and permutation `σ`. -/
theorem cutTrace_le_one {α : Type*} (S : Finset α) (σ : Equiv.Perm α) : cutTrace S σ ≤ 1 := by
  classical
  rw [cutTrace_eq_filter_card_div]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- On any nonempty finite subset `S`, the identity permutation has cut trace `1`. -/
theorem cutTrace_one_of_nonempty {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    cutTrace S (1 : Equiv.Perm α) = 1 := by
  classical
  have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  simp [cutTrace_eq_filter_card_div, div_self hSc]

/-- On a nonempty finite type `α`, `cutTrace` on `Finset.univ` equals `permTrace`. -/
theorem cutTrace_univ {α : Type*} [Fintype α] [Nonempty α] (σ : Equiv.Perm α) :
    cutTrace Finset.univ σ = σ.permTrace := by
  classical rw [cutTrace_eq_filter_card_div, permTrace_eq_card_fixed_div, Finset.card_univ]

/-- On `Fin n` with `n ≠ 0`, `cutTrace` on `Finset.univ` equals `permTrace`. -/
theorem cutTrace_fin_univ {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    cutTrace Finset.univ σ = σ.permTrace :=
  cutTrace_univ σ

/-- On a `σ`-invariant finite subset `S`, `Equiv.Perm.cutTrace` equals the normalized fixed-point
count of `Equiv.Perm.cutEquiv`. -/
theorem cutTrace_eq_card_fixed_cutEquiv {α : Type*} [DecidableEq α] {σ : Equiv.Perm α}
    {S : Finset α} (hS : σ.IsInvariantFinset S) :
    cutTrace S σ =
      ((Finset.univ.filter fun x : S ↦ σ.cutEquiv S hS x = x).card : ℝ) / (S.card : ℝ) := by
  rw [cutTrace_eq_filter_card_div]
  congr 2
  refine Finset.card_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.mp ha).1⟩)
    (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ congr_arg Subtype.val h) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact Subtype.ext ha.2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨x.val, Finset.mem_filter.mpr ⟨x.property, congr_arg Subtype.val hx⟩, Subtype.ext rfl⟩

/-- Transporting `Equiv.Perm.cutEquiv` along any equivalence `e : S ≃ β` into a finite type `β`
on a nonempty `σ`-invariant finite subset `S` identifies `cutTrace` with `permTrace`. -/
theorem cutTrace_eq_permTrace_cutEquiv {α β : Type*} [Fintype β] {σ : Equiv.Perm α} {S : Finset α}
    (hS : σ.IsInvariantFinset S) (hSne : S.Nonempty) (e : S ≃ β) :
    cutTrace S σ = (e.permCongr (σ.cutEquiv S hS)).permTrace := by
  classical
  have : Nonempty S := hSne.to_subtype
  rw [permTrace_permCongr, cutTrace_eq_card_fixed_cutEquiv hS, permTrace_eq_card_fixed_div,
    Fintype.card_coe]

/-- On a nonempty `σ`-invariant finite subset `S`, `Equiv.Perm.cutTrace` equals the normalized
permutation trace of `Equiv.Perm.cutEquiv`. -/
theorem cutTrace_eq_permTrace_cutEquiv_self {α : Type*} {σ : Equiv.Perm α} {S : Finset α}
    (hS : σ.IsInvariantFinset S) (hSne : S.Nonempty) :
    cutTrace S σ = (σ.cutEquiv S hS).permTrace := by
  simpa using cutTrace_eq_permTrace_cutEquiv hS hSne (Equiv.refl S)

/-- Disjoint convex-combination identity for `Equiv.Perm.cutTrace` over disjoint nonempty finite
subsets `S` and `T`. -/
theorem cutTrace_disjoint_union {α : Type*} [DecidableEq α] {S T : Finset α}
    (hST : _root_.Disjoint S T) (hS : S.Nonempty) (hT : T.Nonempty) (σ : Equiv.Perm α) :
    cutTrace (S ∪ T) σ = ((S.card : ℝ) / ((S ∪ T).card : ℝ)) * cutTrace S σ +
      ((T.card : ℝ) / ((S ∪ T).card : ℝ)) * cutTrace T σ := by
  have hSc : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hTc : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  simp only [cutTrace_eq_filter_card_div]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hST)]
  push_cast
  rw [div_mul_div_comm, mul_comm (S.card : ℝ), mul_div_mul_right _ _ hSc,
    div_mul_div_comm, mul_comm (T.card : ℝ), mul_div_mul_right _ _ hTc, add_div]

/-- Convex-combination decomposition of `Equiv.Perm.permTrace` along any nonempty finite subset
`S` with nonempty complement `Sᶜ` inside a finite type `α`. -/
theorem permTrace_eq_convexComb_cutTrace {α : Type*} [Fintype α] [DecidableEq α] {S : Finset α}
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) (σ : Equiv.Perm α) :
    σ.permTrace = ((S.card : ℝ) / (Fintype.card α : ℝ)) * cutTrace S σ +
      ((Sᶜ.card : ℝ) / (Fintype.card α : ℝ)) * cutTrace Sᶜ σ := by
  have : Nonempty α := ⟨hS.choose⟩
  have hdecomp := cutTrace_disjoint_union disjoint_compl_right hS hSc σ
  rw [Finset.union_compl, cutTrace_univ, Finset.card_univ] at hdecomp
  exact hdecomp

end InvariantFinsetAndCutTrace

end Equiv.Perm

namespace Group

section SoficApproxAndGroup

/-- A map `σ : G → Equiv.Perm (Fin n)` is an *(F, ε)-sofic approximation* of a group `G` if
`0 < n`, `σ 1 = 1`, `1 - ((σ g * σ h)⁻¹ * σ (g * h)).permTrace < ε` for all `g, h ∈ F`, and
`(σ g).permTrace < ε` for all `g ∈ F` with `g ≠ 1`. -/
def IsSoficApprox {G : Type*} [Group G] (F : Finset G) (ε : ℝ) {n : ℕ}
    (σ : G → Equiv.Perm (Fin n)) : Prop :=
  0 < n ∧ σ 1 = 1 ∧
    (∀ g ∈ F, ∀ h ∈ F, 1 - ((σ g * σ h)⁻¹ * σ (g * h)).permTrace < ε) ∧
    (∀ g ∈ F, g ≠ 1 → (σ g).permTrace < ε)

/-- Definitional unfolding of `Group.IsSoficApprox`. -/
theorem isSoficApprox_def {G : Type*} [Group G] (F : Finset G) (ε : ℝ) {n : ℕ}
    (σ : G → Equiv.Perm (Fin n)) :
    IsSoficApprox F ε σ =
      (0 < n ∧ σ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, 1 - ((σ g * σ h)⁻¹ * σ (g * h)).permTrace < ε) ∧
        (∀ g ∈ F, g ≠ 1 → (σ g).permTrace < ε)) := rfl

/-- Logical characterization of `Group.IsSoficApprox`. -/
@[simp, grind =]
theorem isSoficApprox_iff {G : Type*} [Group G] (F : Finset G) (ε : ℝ) {n : ℕ}
    (σ : G → Equiv.Perm (Fin n)) :
    IsSoficApprox F ε σ ↔
      0 < n ∧ σ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, 1 - ((σ g * σ h)⁻¹ * σ (g * h)).permTrace < ε) ∧
        (∀ g ∈ F, g ≠ 1 → (σ g).permTrace < ε) := Iff.rfl

/-- Characterization of `Group.IsSoficApprox` via `Equiv.Perm.normHammingDist` on `F × F`. -/
theorem isSoficApprox_iff_normHammingDist {G : Type*} [Group G] (F : Finset G) (ε : ℝ) {n : ℕ}
    (σ : G → Equiv.Perm (Fin n)) :
    IsSoficApprox F ε σ ↔
      0 < n ∧ σ 1 = 1 ∧
        (∀ g ∈ F, ∀ h ∈ F, (σ g * σ h).normHammingDist (σ (g * h)) < ε) ∧
        (∀ g ∈ F, g ≠ 1 → (σ g).permTrace < ε) := by
  simp only [isSoficApprox_iff, Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist]

/-- Under an `(F, ε)`-sofic approximation `σ`, `d_H(σ g * σ h, σ (g * h)) < ε` for `g, h ∈ F`. -/
theorem IsSoficApprox.normHammingDist_lt {G : Type*} [Group G] {F : Finset G} {ε : ℝ} {n : ℕ}
    {σ : G → Equiv.Perm (Fin n)} (hσ : IsSoficApprox F ε σ) {g h : G} (hg : g ∈ F) (hh : h ∈ F) :
    (σ g * σ h).normHammingDist (σ (g * h)) < ε :=
  ((isSoficApprox_iff_normHammingDist F ε σ).mp hσ).2.2.1 g hg h hh

/-- Non-vacuity witness on a nontrivial group: the identity map on `Equiv.Perm (Fin 2)` is a
`(Finset.univ, 1 / 2)`-sofic approximation. -/
theorem isSoficApprox_perm_two_id :
    IsSoficApprox (Finset.univ : Finset (Equiv.Perm (Fin 2))) (1 / 2)
      (id : Equiv.Perm (Fin 2) → Equiv.Perm (Fin 2)) := by
  refine ⟨by decide, rfl, fun g _ h _ ↦ ?_, fun g _ hg ↦ ?_⟩
  · simp only [id_eq, inv_mul_cancel, Equiv.Perm.permTrace_one, sub_self]; norm_num
  · rw [id_eq, Equiv.Perm.permTrace_fin_eq_card_fixed_div (by decide)]
    have hcard : (Finset.univ.filter fun i : Fin 2 ↦ g i = i).card = 0 := by revert g hg; decide
    rw [hcard, Nat.cast_zero, zero_div]; norm_num

/-- Non-tautology witness on a nontrivial group: the constant identity map on `Equiv.Perm (Fin 2)`
is not a `(Finset.univ, 1 / 2)`-sofic approximation. -/
theorem not_isSoficApprox_perm_two_const :
    ¬ IsSoficApprox (Finset.univ : Finset (Equiv.Perm (Fin 2))) (1 / 2)
      (fun _ ↦ (1 : Equiv.Perm (Fin 2))) := by
  intro h
  have hswap : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  have hlt := h.2.2.2 (Equiv.swap 0 1) (Finset.mem_univ _) hswap
  rw [Equiv.Perm.permTrace_one] at hlt
  linarith

/-- A group `G` is *sofic* if for every finite subset `F : Finset G` and every `ε > 0`, there
exist `n : ℕ` and an `(F, ε)`-sofic approximation `σ : G → Equiv.Perm (Fin n)`. -/
class IsSofic (G : Type*) [Group G] : Prop where
  /-- Existence of an `(F, ε)`-sofic approximation for every finite subset `F ⊆ G` and `ε > 0`. -/
  exists_isSoficApprox :
    ∀ (F : Finset G) {ε : ℝ}, 0 < ε → ∃ (n : ℕ) (σ : G → Equiv.Perm (Fin n)),
      IsSoficApprox F ε σ

/-- Logical characterization of `Group.IsSofic`. -/
@[grind =]
theorem isSofic_iff (G : Type*) [Group G] :
    IsSofic G ↔
      ∀ (F : Finset G) {ε : ℝ}, 0 < ε → ∃ (n : ℕ) (σ : G → Equiv.Perm (Fin n)),
        IsSoficApprox F ε σ :=
  ⟨fun h ↦ h.exists_isSoficApprox, fun h ↦ ⟨h⟩⟩

/-- Propositional unfolding of `Group.IsSofic`. -/
theorem isSofic_def (G : Type*) [Group G] :
    IsSofic G =
      (∀ (F : Finset G) {ε : ℝ}, 0 < ε → ∃ (n : ℕ) (σ : G → Equiv.Perm (Fin n)),
        IsSoficApprox F ε σ) :=
  propext (isSofic_iff G)

/-- Characterization of `Group.IsSofic` using weak error bounds `≤ ε`. -/
theorem isSofic_iff_le (G : Type*) [Group G] :
    IsSofic G ↔
      ∀ (F : Finset G) {ε : ℝ}, 0 < ε → ∃ (n : ℕ) (σ : G → Equiv.Perm (Fin n)),
        0 < n ∧ σ 1 = 1 ∧
          (∀ g ∈ F, ∀ h ∈ F, 1 - ((σ g * σ h)⁻¹ * σ (g * h)).permTrace ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → (σ g).permTrace ≤ ε) := by
  rw [isSofic_iff]
  refine ⟨fun hG F ε hε ↦ ?_, fun hG F ε hε ↦ ?_⟩
  · obtain ⟨n, σ, hn, h1, hmul, hfree⟩ := hG F hε
    exact ⟨n, σ, hn, h1, fun g hg h hh ↦ (hmul g hg h hh).le,
      fun g hg hne ↦ (hfree g hg hne).le⟩
  · obtain ⟨n, σ, hn, h1, hmul, hfree⟩ := hG F (half_pos hε)
    exact ⟨n, σ, hn, h1, fun g hg h hh ↦ (hmul g hg h hh).trans_lt (half_lt_self hε),
      fun g hg hne ↦ (hfree g hg hne).trans_lt (half_lt_self hε)⟩

/-- Characterization of `Group.IsSofic` using weak `Equiv.Perm.normHammingDist` and
`Equiv.Perm.permTrace` error bounds `≤ ε` on `Equiv.Perm (Fin n)`. -/
theorem isSofic_iff_normHammingDist_le (G : Type*) [Group G] :
    IsSofic G ↔
      ∀ (F : Finset G) {ε : ℝ}, 0 < ε → ∃ (n : ℕ) (σ : G → Equiv.Perm (Fin n)),
        0 < n ∧ σ 1 = 1 ∧
          (∀ g ∈ F, ∀ h ∈ F, (σ g * σ h).normHammingDist (σ (g * h)) ≤ ε) ∧
          (∀ g ∈ F, g ≠ 1 → (σ g).permTrace ≤ ε) := by
  simp only [isSofic_iff_le, Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist]

/-- Universe-polymorphic characterization of `Group.IsSofic` quantifying over arbitrary nonempty
finite types `Ω : Type v` using `Equiv.Perm.normHammingDist` and `Equiv.Perm.permTrace`. -/
theorem isSofic_iff_forall_exists_fintype_perm.{u, v} (G : Type u) [Group G] :
    IsSofic G ↔
      ∀ (F : Finset G) {ε : ℝ}, 0 < ε →
        ∃ Ω : Type v, Exists fun [Fintype Ω] ↦ Exists fun [Nonempty Ω] ↦ ∃ f : G → Equiv.Perm Ω,
          f 1 = 1 ∧
            (∀ g ∈ F, ∀ h ∈ F, (f g * f h).normHammingDist (f (g * h)) < ε) ∧
            (∀ g ∈ F, g ≠ 1 → (f g).permTrace < ε) := by
  rw [isSofic_iff]
  refine ⟨fun hG F ε hε ↦ ?_, fun hG F ε hε ↦ ?_⟩
  · obtain ⟨n, σ, hσ⟩ := hG F hε
    let e : Fin n ≃ ULift.{v} (Fin n) := Equiv.ulift.symm
    let f : G → Equiv.Perm (ULift.{v} (Fin n)) := fun g ↦ e.permCongr (σ g)
    have hf1 : f 1 = 1 := by ext x; simp [f, hσ.2.1]
    refine ⟨ULift.{v} (Fin n), inferInstance, ⟨e ⟨0, hσ.1⟩⟩, f, hf1, fun g hg h hh ↦ ?_,
      fun g hg hne1 ↦ ?_⟩
    · have hmul : f g * f h = e.permCongr (σ g * σ h) := by ext x; simp [f, Equiv.Perm.mul_apply]
      rw [hmul, Equiv.Perm.normHammingDist_permCongr]
      exact hσ.normHammingDist_lt hg hh
    · dsimp only [f]; rw [Equiv.Perm.permTrace_permCongr]; exact hσ.2.2.2 g hg hne1
  · obtain ⟨Ω, hfin, hne, f, hf1, hmul, hfree⟩ := hG F hε
    let e : Ω ≃ Fin (Fintype.card Ω) := Fintype.equivFin Ω
    let σ : G → Equiv.Perm (Fin (Fintype.card Ω)) := fun g ↦ e.permCongr (f g)
    have hσ1 : σ 1 = 1 := by ext i; simp [σ, hf1]
    refine ⟨Fintype.card Ω, σ, Fintype.card_pos, hσ1, fun g hg h hh ↦ ?_, fun g hg hne1 ↦ ?_⟩
    · have hmul' : σ g * σ h = e.permCongr (f g * f h) := by ext i; simp [σ, Equiv.Perm.mul_apply]
      rw [Equiv.Perm.one_sub_permTrace_inv_mul_eq_normHammingDist, hmul',
        Equiv.Perm.normHammingDist_permCongr]
      exact hmul g hg h hh
    · dsimp only [σ]; rw [Equiv.Perm.permTrace_permCongr]; exact hfree g hg hne1

/-- Universe-polymorphic characterization of `Group.IsSofic` quantifying over arbitrary nonempty
finite types `Ω : Type v` with weak `Equiv.Perm.normHammingDist` and `Equiv.Perm.permTrace` bounds
`≤ ε`. -/
theorem isSofic_iff_forall_exists_fintype_perm_le.{u, v} (G : Type u) [Group G] :
    IsSofic G ↔
      ∀ (F : Finset G) {ε : ℝ}, 0 < ε →
        ∃ Ω : Type v, Exists fun [Fintype Ω] ↦ Exists fun [Nonempty Ω] ↦ ∃ f : G → Equiv.Perm Ω,
          f 1 = 1 ∧
            (∀ g ∈ F, ∀ h ∈ F, (f g * f h).normHammingDist (f (g * h)) ≤ ε) ∧
            (∀ g ∈ F, g ≠ 1 → (f g).permTrace ≤ ε) := by
  rw [isSofic_iff_forall_exists_fintype_perm.{u, v}]
  refine ⟨fun hG F ε hε ↦ ?_, fun hG F ε hε ↦ ?_⟩
  · obtain ⟨Ω, instFin, hne, f, hf1, hmul, hfree⟩ := hG F hε
    exact ⟨Ω, instFin, hne, f, hf1, fun g hg h hh ↦ (hmul g hg h hh).le,
      fun g hg hne1 ↦ (hfree g hg hne1).le⟩
  · obtain ⟨Ω, instFin, hne, f, hf1, hmul, hfree⟩ := hG F (half_pos hε)
    exact ⟨Ω, instFin, hne, f, hf1,
      fun g hg h hh ↦ (hmul g hg h hh).trans_lt (half_lt_self hε),
      fun g hg hne1 ↦ (hfree g hg hne1).trans_lt (half_lt_self hε)⟩

/-- Universe-polymorphic Elek–Szabó characterization of `Group.IsSofic` quantifying over arbitrary
nonempty finite types `Ω : Type v` with explicit disagreement and fixed-point cardinality
ratios. -/
theorem isSofic_iff_forall_exists_fintype_card_lt.{u, v} (G : Type u) [Group G] :
    IsSofic G ↔
      ∀ (F : Finset G) {ε : ℝ}, 0 < ε →
        ∃ Ω : Type v, Exists fun [Fintype Ω] ↦ Exists fun [DecidableEq Ω] ↦
          Exists fun [Nonempty Ω] ↦ ∃ f : G → Equiv.Perm Ω,
            f 1 = 1 ∧
              (∀ g ∈ F, ∀ h ∈ F,
                ((Finset.univ.filter fun x : Ω ↦ (f g * f h) x ≠ f (g * h) x).card : ℝ) /
                  (Fintype.card Ω : ℝ) < ε) ∧
              (∀ g ∈ F, g ≠ 1 →
                ((Finset.univ.filter fun x : Ω ↦ f g x = x).card : ℝ) /
                  (Fintype.card Ω : ℝ) < ε) := by
  rw [isSofic_iff_forall_exists_fintype_perm.{u, v}]
  refine ⟨fun hG F ε hε ↦ ?_, fun hG F ε hε ↦ ?_⟩
  · obtain ⟨Ω, hfin, hne, f, hf1, hmul, hfree⟩ := hG F hε
    classical
    refine ⟨Ω, hfin, inferInstance, hne, f, hf1, fun g hg h hh ↦ ?_, fun g hg hne1 ↦ ?_⟩
    · rw [← Equiv.Perm.normHammingDist_eq_filter_card_div]; exact hmul g hg h hh
    · rw [← Equiv.Perm.permTrace_eq_card_fixed_div]; exact hfree g hg hne1
  · obtain ⟨Ω, hfin, hdec, hne, f, hf1, hmul, hfree⟩ := hG F hε
    refine ⟨Ω, hfin, hne, f, hf1, fun g hg h hh ↦ ?_, fun g hg hne1 ↦ ?_⟩
    · rw [Equiv.Perm.normHammingDist_eq_filter_card_div]; exact hmul g hg h hh
    · rw [Equiv.Perm.permTrace_eq_card_fixed_div]; exact hfree g hg hne1

end SoficApproxAndGroup

end Group
