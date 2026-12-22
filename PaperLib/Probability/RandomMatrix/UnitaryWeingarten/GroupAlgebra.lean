module

public import PaperLib.Combinatorics.Enumerative.Partition
public import PaperLib.RepresentationTheory.SymmetricGroup.Immanant
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Dimension

import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.RepresentationTheory.Symmetric.Specht.SignTranspose
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Symmetric-Group Convolution, Content Polynomials, and the Algebraic Weingarten Function

This module develops the symmetric-group algebra $\mathbb{C}[\mathfrak{S}_k]$ infrastructure
underlying unitary Weingarten calculus:

1. **Convolution and group-algebra isomorphism**: convolution `Weingarten.permConv`, the identity
   delta `Weingarten.permDelta`, and the canonical linear isomorphism `Weingarten.toMonoidAlgebra`
   onto `MonoidAlgebra ℂ (Equiv.Perm (Fin k))`, together with associativity, unit laws, central
   commutativity for class functions, inversion symmetry, and Specht character convolution
   orthogonality (`Weingarten.permConv_spechtChar`).
2. **Content polynomials and Frobenius hook cancellation**: the shifted content product
   `Weingarten.partitionContentProd`, its Schur–Weyl evaluation at natural numbers via
   `TauCeti.weylModuleOfShape`, exact vanishing characterization
   `Weingarten.partitionContentProd_ne_zero_iff`, sign-conjugate reflection
   `Weingarten.partitionContentProd_neg`, Durfee square size `YoungDiagram.durfee`, and the
   Frobenius hook cancellation identity `Weingarten.partitionContentProd_sub_one_div`.
3. **Gram function**: `Weingarten.gramFun` ($G_{k,z}(\sigma) = z^{\kappa(\sigma)}$), its character
   expansion `Weingarten.gramFun_eq_sum_spechtChar` for all $z \in \mathbb{C}$, central idempotent
   decomposition `Weingarten.toMonoidAlgebra_gramFun`, sign reflection `Weingarten.gramFun_neg`, and
   invertibility criterion `Weingarten.isUnit_toMonoidAlgebra_gramFun_iff`.
4. **Algebraic Weingarten function**: `Weingarten.weingartenFun`, its central idempotent
   decomposition `Weingarten.toMonoidAlgebra_weingartenFun`, exact convolution inverse laws at
   nonsingular parameters, unconditional Moore–Penrose pseudoinverse identities and uniqueness among
   class functions (`Weingarten.eq_weingartenFun_of_pseudoInverse`), conjugation/inversion/sign
   symmetries, and explicit degree $1$ and $2$ evaluations.

## Main declarations

- `Weingarten.permConv`, `Weingarten.permDelta`, `Weingarten.toMonoidAlgebra`,
  `Weingarten.toMonoidAlgebra_coeff`, `Weingarten.toMonoidAlgebra_permConv`,
  `Weingarten.toMonoidAlgebra_permDelta`, `Weingarten.toMonoidAlgebra_injective`,
  `Weingarten.permConv_assoc`, `Weingarten.permConv_permDelta`, `Weingarten.permDelta_permConv`,
  `Weingarten.permConv_comm_of_isClassFun`, `Weingarten.permConv_eq_sum_mul_of_inv_eq`,
  `Weingarten.permConv_spechtChar`.
- `Weingarten.partitionContentProd`, `Weingarten.partitionContentProd_natCast_eq`,
  `Weingarten.partitionContentProd_ne_zero_of_le`,
  `Weingarten.partitionContentProd_natCast_eq_zero_iff`,
  `Weingarten.partitionContentProd_ne_zero_iff`, `Weingarten.partitionContentProd_neg`,
  `Weingarten.partitionContentProd_sub_one_div`.
- `Weingarten.gramFun`, `Weingarten.gramFun_eq_sum_spechtChar`,
  `Weingarten.toMonoidAlgebra_gramFun`,
  `Weingarten.gramFun_neg`, `Weingarten.isUnit_toMonoidAlgebra_gramFun_iff`.
- `Weingarten.weingartenFun`, `Weingarten.toMonoidAlgebra_weingartenFun`,
  `Weingarten.permConv_gramFun_weingartenFun_eq_permDelta`,
  `Weingarten.permConv_weingartenFun_gramFun_eq_permDelta`,
  `Weingarten.permConv_gramFun_weingartenFun_gramFun`,
  `Weingarten.permConv_weingartenFun_gramFun_weingartenFun`,
  `Weingarten.eq_weingartenFun_of_pseudoInverse`, `Weingarten.weingartenFun_neg`,
  `Weingarten.weingartenFun_conj`, `Weingarten.weingartenFun_inv`, `Weingarten.weingartenFun_one`,
  `Weingarten.weingartenFun_two_one`, `Weingarten.weingartenFun_two_swap`.

## References

* Benoît Collins, Sho Matsumoto, *Weingarten Calculus with Virtual Isometries*, arXiv:2510.21186
  (2025) (source licensed under CC BY 4.0).
-/

public section

open TauCeti

namespace Weingarten

/-! ### 1. Convolution on `Equiv.Perm (Fin k) → ℂ` and `ℂ[S_k]` -/

section Convolution

/-- Convolution `(f * g)(π) = ∑ σ, f σ * g (σ⁻¹ * π)` on functions `Equiv.Perm (Fin k) → ℂ`. -/
def permConv {k : ℕ} (f g : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) : ℂ :=
  ∑ σ : Equiv.Perm (Fin k), f σ * g (σ⁻¹ * π)

/-- Definitional unfolding of `Weingarten.permConv`. -/
theorem permConv_def {k : ℕ} (f g : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) :
    permConv f g π = ∑ σ : Equiv.Perm (Fin k), f σ * g (σ⁻¹ * π) :=
  (rfl)

/-- Identity delta function `δ₁` on `Equiv.Perm (Fin k)`, equal to `1` at `1` and `0` elsewhere. -/
def permDelta {k : ℕ} (π : Equiv.Perm (Fin k)) : ℂ :=
  if π = 1 then 1 else 0

/-- Definitional unfolding of `Weingarten.permDelta`. -/
theorem permDelta_def {k : ℕ} (π : Equiv.Perm (Fin k)) :
    permDelta π = if π = 1 then 1 else 0 :=
  (rfl)

/-- `Weingarten.permDelta` evaluates to `1` at the identity permutation. -/
@[simp, grind =]
theorem permDelta_one {k : ℕ} : permDelta (1 : Equiv.Perm (Fin k)) = 1 := by
  simp [permDelta_def]

/-- `Weingarten.permDelta` vanishes away from the identity permutation. -/
theorem permDelta_of_ne_one {k : ℕ} {π : Equiv.Perm (Fin k)} (h : π ≠ 1) : permDelta π = 0 := by
  simp [permDelta_def, h]

/-- `Weingarten.permDelta` is invariant under inversion. -/
@[simp, grind =]
theorem permDelta_inv {k : ℕ} (π : Equiv.Perm (Fin k)) : permDelta π⁻¹ = permDelta π := by
  simp [permDelta_def]

/-- `Weingarten.permDelta` is invariant under conjugation. -/
@[simp, grind =]
theorem permDelta_conj {k : ℕ} (π τ : Equiv.Perm (Fin k)) :
    permDelta (τ * π * τ⁻¹) = permDelta π := by
  have h : τ * π * τ⁻¹ = 1 ↔ π = 1 :=
    ⟨fun heq ↦ by simpa [mul_assoc] using congrArg (fun g ↦ τ⁻¹ * g * τ) heq,
     fun heq ↦ by simp [heq]⟩
  simp [permDelta_def, h]

/-- Canonical embedding of functions `Equiv.Perm (Fin k) → ℂ` into the group algebra
`MonoidAlgebra ℂ (Equiv.Perm (Fin k))`. -/
noncomputable def toMonoidAlgebra {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ) :
    MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
  ∑ σ : Equiv.Perm (Fin k), MonoidAlgebra.single σ (f σ)

/-- Definitional unfolding of `Weingarten.toMonoidAlgebra`. -/
theorem toMonoidAlgebra_def {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ) :
    toMonoidAlgebra f = ∑ σ : Equiv.Perm (Fin k), MonoidAlgebra.single σ (f σ) :=
  (rfl)

/-- Reading the `π`-coefficient of `toMonoidAlgebra f` recovers `f π`. -/
@[simp, grind =]
theorem toMonoidAlgebra_coeff {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) :
    (toMonoidAlgebra f).coeff π = f π := by
  classical
  rw [toMonoidAlgebra_def, MonoidAlgebra.coeff_sum, sum_apply,
    Finset.sum_eq_single π]
  · simp
  · exact fun σ _ hσ ↦ by simp [hσ]
  · exact fun hπ ↦ False.elim (hπ (Finset.mem_univ π))

/-- `Weingarten.toMonoidAlgebra` maps `0` to `0`. -/
@[simp, grind =]
theorem toMonoidAlgebra_zero {k : ℕ} :
    toMonoidAlgebra (0 : Equiv.Perm (Fin k) → ℂ) = 0 := by
  ext π; simp

/-- `Weingarten.toMonoidAlgebra` preserves addition. -/
@[simp, grind =]
theorem toMonoidAlgebra_add {k : ℕ} (f g : Equiv.Perm (Fin k) → ℂ) :
    toMonoidAlgebra (f + g) = toMonoidAlgebra f + toMonoidAlgebra g := by
  ext π; simp

/-- `Weingarten.toMonoidAlgebra` preserves negation. -/
@[simp, grind =]
theorem toMonoidAlgebra_neg {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ) :
    toMonoidAlgebra (-f) = -toMonoidAlgebra f := by
  ext π; simp

/-- `Weingarten.toMonoidAlgebra` preserves subtraction. -/
@[simp, grind =]
theorem toMonoidAlgebra_sub {k : ℕ} (f g : Equiv.Perm (Fin k) → ℂ) :
    toMonoidAlgebra (f - g) = toMonoidAlgebra f - toMonoidAlgebra g := by
  ext π; simp

/-- `Weingarten.toMonoidAlgebra` preserves `ℂ`-scalar multiplication. -/
@[simp, grind =]
theorem toMonoidAlgebra_smul {k : ℕ} (c : ℂ) (f : Equiv.Perm (Fin k) → ℂ) :
    toMonoidAlgebra (c • f) = c • toMonoidAlgebra f := by
  ext π; simp

/-- `Weingarten.toMonoidAlgebra` sends convolution to group-algebra multiplication. -/
@[simp, grind =]
theorem toMonoidAlgebra_permConv {k : ℕ} (f g : Equiv.Perm (Fin k) → ℂ) :
    toMonoidAlgebra (permConv f g) = toMonoidAlgebra f * toMonoidAlgebra g := by
  ext π
  classical
  rw [toMonoidAlgebra_coeff, permConv_def, MonoidAlgebra.coeff_mul_apply_left,
    Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [toMonoidAlgebra_coeff, toMonoidAlgebra_coeff]

/-- `Weingarten.toMonoidAlgebra` sends the identity delta function `permDelta` to `1`. -/
@[simp, grind =]
theorem toMonoidAlgebra_permDelta {k : ℕ} :
    toMonoidAlgebra (permDelta (k := k)) = 1 := by
  ext π
  classical
  rw [toMonoidAlgebra_coeff, permDelta_def, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- `Weingarten.toMonoidAlgebra` is injective. -/
theorem toMonoidAlgebra_injective {k : ℕ} :
    Function.Injective (toMonoidAlgebra (k := k)) := by
  intro f g h
  ext π
  have hπ := congrArg (fun x ↦ x.coeff π) h
  simpa only [toMonoidAlgebra_coeff] using hπ

/-- Associativity of symmetric-group convolution. -/
theorem permConv_assoc {k : ℕ} (f g h : Equiv.Perm (Fin k) → ℂ) :
    permConv (permConv f g) h = permConv f (permConv g h) := by
  apply toMonoidAlgebra_injective
  simp only [toMonoidAlgebra_permConv, mul_assoc]

/-- Right identity law for symmetric-group convolution with `permDelta`. -/
@[simp, grind =]
theorem permConv_permDelta {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ) :
    permConv f permDelta = f := by
  apply toMonoidAlgebra_injective
  simp only [toMonoidAlgebra_permConv, toMonoidAlgebra_permDelta, mul_one]

/-- Left identity law for symmetric-group convolution with `permDelta`. -/
@[simp, grind =]
theorem permDelta_permConv {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ) :
    permConv permDelta f = f := by
  apply toMonoidAlgebra_injective
  simp only [toMonoidAlgebra_permConv, toMonoidAlgebra_permDelta, one_mul]

/-- Left zero law for `Weingarten.permConv`. -/
@[simp, grind =]
theorem permConv_zero_left {k : ℕ} (g : Equiv.Perm (Fin k) → ℂ) :
    permConv (0 : Equiv.Perm (Fin k) → ℂ) g = 0 := by
  funext π; simp [permConv_def]

/-- Right zero law for `Weingarten.permConv`. -/
@[simp, grind =]
theorem permConv_zero_right {k : ℕ} (f : Equiv.Perm (Fin k) → ℂ) :
    permConv f (0 : Equiv.Perm (Fin k) → ℂ) = 0 := by
  funext π; simp [permConv_def]

/-- Left additivity of `Weingarten.permConv`. -/
theorem permConv_add_left {k : ℕ} (f₁ f₂ g : Equiv.Perm (Fin k) → ℂ) :
    permConv (f₁ + f₂) g = permConv f₁ g + permConv f₂ g := by
  funext π; simp [permConv_def, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `Weingarten.permConv`. -/
theorem permConv_add_right {k : ℕ} (f g₁ g₂ : Equiv.Perm (Fin k) → ℂ) :
    permConv f (g₁ + g₂) = permConv f g₁ + permConv f g₂ := by
  funext π; simp [permConv_def, mul_add, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `Weingarten.permConv`. -/
@[simp, grind =]
theorem permConv_smul_left {k : ℕ} (c : ℂ) (f g : Equiv.Perm (Fin k) → ℂ) :
    permConv (c • f) g = c • permConv f g := by
  funext π; simp [permConv_def, Finset.mul_sum, mul_assoc]

/-- Right scalar homogeneity of `Weingarten.permConv`. -/
@[simp, grind =]
theorem permConv_smul_right {k : ℕ} (c : ℂ) (f g : Equiv.Perm (Fin k) → ℂ) :
    permConv f (c • g) = c • permConv f g := by
  funext π; simp [permConv_def, Finset.mul_sum, mul_left_comm]

/-- A class function commutes with every function under `Weingarten.permConv`. -/
theorem permConv_comm_of_isClassFun {k : ℕ} {f : Equiv.Perm (Fin k) → ℂ}
    (hf : ∀ σ τ, f (τ * σ * τ⁻¹) = f σ) (g : Equiv.Perm (Fin k) → ℂ) :
    permConv f g = permConv g f := by
  funext π
  rw [permConv_def, permConv_def]
  let e : Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin k) :=
    (Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulRight π)
  refine Eq.trans ?_ (Equiv.sum_comp e (fun u ↦ g u * f (u⁻¹ * π)))
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [e, Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulRight]
  have hconj : (σ⁻¹ * π)⁻¹ * π = π⁻¹ * σ * (π⁻¹)⁻¹ := by group
  rw [hconj, hf σ π⁻¹, mul_comm]

/-- For an inversion-invariant function `f`, `(permConv f g) π = ∑ σ, f σ * g (σ * π)`. -/
theorem permConv_eq_sum_mul_of_inv_eq {k : ℕ} {f : Equiv.Perm (Fin k) → ℂ}
    (hf : ∀ σ, f σ⁻¹ = f σ) (g : Equiv.Perm (Fin k) → ℂ) (π : Equiv.Perm (Fin k)) :
    permConv f g π = ∑ σ : Equiv.Perm (Fin k), f σ * g (σ * π) := by
  rw [permConv_def]
  refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k)))
    (fun σ ↦ f σ * g (σ⁻¹ * π))).symm.trans ?_
  exact Finset.sum_congr rfl fun σ _ ↦ by simp [hf σ]

/-- Helper identifying the `toMonoidAlgebra` image of a central Specht-character expansion
with a linear combination of `spechtCentralIdempotent ℂ μ`. -/
private lemma toMonoidAlgebra_spechtChar_sum {k : ℕ} (c : k.Partition → ℂ) :
    toMonoidAlgebra (fun σ : Equiv.Perm (Fin k) ↦
        (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
          (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) * c μ * (spechtChar μ σ : ℂ)) =
      ∑ μ : k.Partition, c μ • spechtCentralIdempotent ℂ μ := by
  rw [toMonoidAlgebra_def]
  have hterm : ∀ σ : Equiv.Perm (Fin k),
      MonoidAlgebra.single σ ((k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
          (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) * c μ * (spechtChar μ σ : ℂ)) =
        ∑ μ : k.Partition, MonoidAlgebra.single σ ((k.factorial : ℂ)⁻¹ *
          ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) * c μ * (spechtChar μ σ : ℂ))) :=
    fun σ ↦ by
      rw [Finset.mul_sum]
      exact map_sum (MonoidAlgebra.singleAddHom σ : ℂ →+
        MonoidAlgebra ℂ (Equiv.Perm (Fin k)))
        (fun μ : k.Partition ↦ (k.factorial : ℂ)⁻¹ *
          ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) * c μ * (spechtChar μ σ : ℂ)))
        Finset.univ
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [spechtCentralIdempotent_def, map_div₀, map_natCast, map_natCast, Finset.smul_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, MonoidAlgebra.smul_single,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one]
  congr 1
  ring

/-- `Weingarten.toMonoidAlgebra` sends a Specht character `χ^μ` to a scalar multiple of the central
Specht idempotent `spechtCentralIdempotent ℂ μ`. -/
private lemma toMonoidAlgebra_spechtChar {k : ℕ} (μ : k.Partition) :
    toMonoidAlgebra (fun σ ↦ (spechtChar μ σ : ℂ)) =
      ((k.factorial : ℂ) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ)) •
        spechtCentralIdempotent ℂ μ := by
  have hk : (k.factorial : ℂ) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (_root_.Nat.factorial_pos k).ne'
  have hf : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hone : (k.factorial : ℂ) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
      ((Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) / (k.factorial : ℂ)) = 1 := by
    field_simp [hk, hf]
  rw [spechtCentralIdempotent_def, map_div₀, map_natCast, map_natCast, smul_smul, hone,
    one_smul, toMonoidAlgebra_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Character orthogonality in convolution form: convolving complexified Specht characters `χ^μ`
and `χ^ν` yields `(|S_k| / f^μ) • χ^μ` when `μ = ν` and `0` otherwise. -/
theorem permConv_spechtChar {k : ℕ} (μ ν : k.Partition) :
    permConv (fun σ ↦ (spechtChar μ σ : ℂ)) (fun σ ↦ (spechtChar ν σ : ℂ)) =
      if μ = ν then
        ((k.factorial : ℂ) / (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ)) •
          (fun σ ↦ (spechtChar μ σ : ℂ))
      else 0 := by
  apply toMonoidAlgebra_injective
  rw [toMonoidAlgebra_permConv, toMonoidAlgebra_spechtChar, toMonoidAlgebra_spechtChar,
    smul_mul_smul_comm, spechtCentralIdempotent_mul_spechtCentralIdempotent]
  rcases eq_or_ne μ ν with rfl | hne
  · rw [ite_eq_left rfl, ite_eq_left rfl, toMonoidAlgebra_smul, toMonoidAlgebra_spechtChar,
      smul_smul]
  · rw [ite_eq_right hne, ite_eq_right hne, smul_zero, toMonoidAlgebra_zero]

end Convolution

/-! ### 2. Content Polynomial `(z ↑ μ)` and Frobenius Hook Cancellation -/

section ContentPolynomial

/-- The shifted content polynomial `(z ↑ μ) = ∏_{(i, j) ∈ μ} (z + j - i)` over `ℂ` associated to
a partition `μ` of `k`. -/
def partitionContentProd {k : ℕ} (z : ℂ) (μ : k.Partition) : ℂ :=
  ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (z + (c.2 : ℂ) - (c.1 : ℂ))

/-- Definitional unfolding of `Weingarten.partitionContentProd`. -/
theorem partitionContentProd_def {k : ℕ} (z : ℂ) (μ : k.Partition) :
    partitionContentProd z μ =
      ∏ c ∈ (YoungDiagram.ofPartition μ).cells, (z + (c.2 : ℂ) - (c.1 : ℂ)) :=
  (rfl)

/-- At `k = 0`, `partitionContentProd z μ` equals `1`. -/
@[simp, grind =]
theorem partitionContentProd_zero (z : ℂ) (μ : _root_.Nat.Partition 0) :
    partitionContentProd z μ = 1 := by
  have hempty : (YoungDiagram.ofPartition μ).cells = ∅ := by
    rw [← Finset.card_eq_zero]
    exact YoungDiagram.card_ofPartition μ
  rw [partitionContentProd_def, hempty, Finset.prod_empty]

/-- Content polynomial evaluation at the one-row partition `(k)`:
`partitionContentProd z (indiscrete k) = ∏ j ∈ Finset.range k, (z + j)`. -/
theorem partitionContentProd_indiscrete (k : ℕ) (z : ℂ) :
    partitionContentProd z (_root_.Nat.Partition.indiscrete k) =
      ∏ j ∈ Finset.range k, (z + (j : ℂ)) := by
  set D := YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete k)
  have hcol : D.colLen 0 ≤ 1 := YoungDiagram.colLen_ofPartition_indiscrete_le_one k
  have hrow : D.rowLen 0 = k := by
    rw [← YoungDiagram.card_eq_rowLen_of_colLen_le_one hcol, YoungDiagram.card_ofPartition]
  rw [partitionContentProd_def, YoungDiagram.cells_eq_of_colLen_le_one hcol, hrow,
    Finset.prod_product]
  simp

/-- Content polynomial evaluation at the one-column partition `(1^k)`:
`partitionContentProd z (ones k) = ∏ i ∈ Finset.range k, (z - i)`. -/
theorem partitionContentProd_ones (k : ℕ) (z : ℂ) :
    partitionContentProd z (TauCeti.Nat.Partition.ones k) =
      ∏ i ∈ Finset.range k, (z - (i : ℂ)) := by
  set D := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)
  have hrow : D.rowLen 0 ≤ 1 := YoungDiagram.rowLen_ofPartition_ones_le_one k 0
  have hcol : D.colLen 0 = k := by
    rw [← YoungDiagram.card_eq_colLen_of_rowLen_le_one hrow, YoungDiagram.card_ofPartition]
  rw [partitionContentProd_def, YoungDiagram.cells_eq_of_rowLen_le_one hrow, hcol,
    Finset.prod_product]
  simp

/-- Evaluation of `partitionContentProd` at a natural number `n : ℕ` via the Weyl module
dimension formula:
`(n ↑ μ) = k! * dim_ℂ(S^μ(ℂⁿ)) / f^μ`. -/
theorem partitionContentProd_natCast_eq {k : ℕ} (n : ℕ) (μ : k.Partition) :
    partitionContentProd (n : ℂ) μ =
      (k.factorial : ℂ) *
        (Module.finrank ℂ (weylModuleOfShape ℂ n (YoungDiagram.ofPartition μ)).toSubmodule : ℂ) /
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) := by
  set D := YoungDiagram.ofPartition μ
  have hweyl := congrArg (Rat.cast (K := ℂ)) (finrank_weylModuleOfShape_eq_prod_div ℂ n D)
  have hhook_nat : Module.finrank ℚ (spechtModule (R := ℚ) μ) *
      ∏ c ∈ D.cells, D.hookLength c = k.factorial := by
    rw [finrank_spechtModule μ, standardCount_mul_prod_hookLength D,
      YoungDiagram.card_ofPartition μ]
  have hhook := congrArg (Nat.cast (R := ℂ)) hhook_nat
  push_cast at hweyl hhook
  rw [Finset.prod_div_distrib] at hweyl
  have hspecht_ne : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
  have hfac_ne : (k.factorial : ℂ) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (_root_.Nat.factorial_pos k).ne'
  have hhook_ne : (∏ c ∈ D.cells, (D.hookLength c : ℂ)) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hhook
    exact hfac_ne hhook.symm
  rw [partitionContentProd_def, hweyl, eq_comm, div_eq_iff hspecht_ne]
  have hprod_eq : ((∏ c ∈ D.cells, ((n : ℂ) + (c.2 : ℂ) - (c.1 : ℂ))) /
      (∏ c ∈ D.cells, (D.hookLength c : ℂ))) * (k.factorial : ℂ) =
      (∏ c ∈ D.cells, ((n : ℂ) + (c.2 : ℂ) - (c.1 : ℂ))) *
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) := by
    field_simp [hhook_ne]
    rw [mul_assoc, mul_comm (∏ c ∈ D.cells, (D.hookLength c : ℂ)), hhook]
  rw [mul_comm (k.factorial : ℂ)]
  exact hprod_eq

/-- Exact vanishing characterization of `partitionContentProd` at a natural number `n : ℕ`:
`partitionContentProd (n : ℂ) μ = 0 ↔ n < (YoungDiagram.ofPartition μ).colLen 0`. -/
theorem partitionContentProd_natCast_eq_zero_iff {k : ℕ} (n : ℕ) (μ : k.Partition) :
    partitionContentProd (n : ℂ) μ = 0 ↔ n < (YoungDiagram.ofPartition μ).colLen 0 := by
  set D := YoungDiagram.ofPartition μ
  rw [partitionContentProd_def, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨⟨i, j⟩, hc, hzero⟩
    have hcell : (i, j) ∈ D := (YoungDiagram.mem_cells _).mp hc
    have hZ : (n : ℤ) + (j : ℤ) - (i : ℤ) = 0 := by
      exact_mod_cast hzero
    have hcol : i < D.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hcell
    omega
  · intro hn
    refine ⟨(n, 0), (YoungDiagram.mem_cells (n, 0)).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hn), ?_⟩
    simp

/-- Nonvanishing of `partitionContentProd (n : ℂ) μ` whenever `k ≤ n`. -/
theorem partitionContentProd_ne_zero_of_le {k n : ℕ} (hk : k ≤ n) (μ : k.Partition) :
    partitionContentProd (n : ℂ) μ ≠ 0 := by
  rw [ne_eq, partitionContentProd_natCast_eq_zero_iff, YoungDiagram.colLen_zero_ofPartition]
  exact not_lt_of_ge (μ.card_parts_le.trans hk)

/-- Every cell `(i, j)` in a Young diagram `D` satisfies `i + j + 1 ≤ D.card`. -/
private lemma fst_add_snd_add_one_le_card_of_mem {D : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ D) :
    c.1 + c.2 + 1 ≤ D.card := by
  let S₁ : Finset (ℕ × ℕ) := (Finset.range c.1).image fun a ↦ (a + 1, 0)
  let S₂ : Finset (ℕ × ℕ) := (Finset.range (c.2 + 1)).image fun b ↦ (0, b)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp₁
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp₂
    exact absurd (congrArg Prod.fst hb) (by omega)
  have hsub : S₁ ∪ S₂ ⊆ D.cells := by
    intro p hp
    rw [YoungDiagram.mem_cells]
    rcases Finset.mem_union.mp hp with hp₁ | hp₂
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp₁
      exact D.up_left_mem (Finset.mem_range.mp ha) (Nat.zero_le c.2) hc
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp₂
      exact D.up_left_mem (Nat.zero_le c.1) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hc
  have hcard₁ : S₁.card = c.1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by simpa using congrArg Prod.fst h,
      Finset.card_range]
  have hcard₂ : S₂.card = c.2 + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ congrArg Prod.snd h, Finset.card_range]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂] at hle
  exact hle

/-- Exact nonvanishing characterization across all partitions of `k`:
`(∀ μ : k.Partition, partitionContentProd z μ ≠ 0) ↔ ∀ j : ℤ, |j| < (k : ℤ) → z ≠ (j : ℂ)`. -/
theorem partitionContentProd_ne_zero_iff {k : ℕ} (z : ℂ) :
    (∀ μ : k.Partition, partitionContentProd z μ ≠ 0) ↔
      ∀ j : ℤ, |j| < (k : ℤ) → z ≠ (j : ℂ) := by
  constructor
  · intro hall j hj heq
    rw [abs_lt] at hj
    have hkpos : 0 < k := by omega
    by_cases hj0 : 0 ≤ j
    · have hlt : j.toNat < k := by omega
      have hzero : partitionContentProd z (TauCeti.Nat.Partition.ones k) = 0 := by
        rw [partitionContentProd_ones, Finset.prod_eq_zero_iff]
        refine ⟨j.toNat, Finset.mem_range.mpr hlt, ?_⟩
        have hcast : ((j.toNat : ℕ) : ℂ) = (j : ℂ) := by exact_mod_cast Int.toNat_of_nonneg hj0
        rw [heq, hcast, sub_self]
      exact hall (TauCeti.Nat.Partition.ones k) hzero
    · have hjneg : j < 0 := lt_of_not_ge hj0
      have hlt : (-j).toNat < k := by omega
      have hzero : partitionContentProd z (_root_.Nat.Partition.indiscrete k) = 0 := by
        rw [partitionContentProd_indiscrete, Finset.prod_eq_zero_iff]
        refine ⟨(-j).toNat, Finset.mem_range.mpr hlt, ?_⟩
        have hcast : (((-j).toNat : ℕ) : ℂ) = (-j : ℂ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -j)
        rw [heq, hcast]
        ring
      exact hall (_root_.Nat.Partition.indiscrete k) hzero
  · intro hne μ hzero
    rw [partitionContentProd_def, Finset.prod_eq_zero_iff] at hzero
    obtain ⟨c, hc, hfac⟩ := hzero
    have hmem : c ∈ YoungDiagram.ofPartition μ := (YoungDiagram.mem_cells _).mp hc
    have hbound := fst_add_snd_add_one_le_card_of_mem hmem
    rw [YoungDiagram.card_ofPartition μ] at hbound
    have habs : |(c.1 : ℤ) - (c.2 : ℤ)| < (k : ℤ) := by
      rw [abs_lt]
      constructor <;> omega
    have hz : z = (((c.1 : ℤ) - (c.2 : ℤ) : ℤ) : ℂ) := by
      push_cast
      exact sub_eq_zero.mp (by rw [← hfac]; ring)
    exact hne ((c.1 : ℤ) - (c.2 : ℤ)) habs hz

/-- Sign-reflection symmetry of `Weingarten.partitionContentProd` under diagram transposition:
`((-z) ↑ μ) = (-1)^k * (z ↑ shapePartition (ofPartition μ).transpose)`. -/
theorem partitionContentProd_neg {k : ℕ} (z : ℂ) (μ : k.Partition) :
    partitionContentProd (-z) μ =
      (-1 : ℂ) ^ k *
        partitionContentProd z (shapePartition (YoungDiagram.ofPartition μ).transpose) := by
  set D := YoungDiagram.ofPartition μ
  rw [partitionContentProd_def, partitionContentProd_def, ofPartition_shapePartition]
  have hswap : ∏ c ∈ D.transpose.cells, (z + (c.2 : ℂ) - (c.1 : ℂ)) =
      ∏ c ∈ D.cells, (z + (c.1 : ℂ) - (c.2 : ℂ)) := by
    refine Finset.prod_bij (fun c _ ↦ c.swap) (fun c hc ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun c hc ↦ ⟨c.swap, ?_, Prod.swap_swap c⟩)
      (fun c _ ↦ by simp)
    · exact (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_transpose.mp ((YoungDiagram.mem_cells _).mp hc))
    · exact (YoungDiagram.mem_cells _).mpr
        (YoungDiagram.mem_transpose.mpr ((YoungDiagram.mem_cells _).mp hc))
  have hcard : k = D.cells.card := (YoungDiagram.card_ofPartition μ).symm
  rw [hswap]
  conv_rhs => rw [hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  ring

/-- Sign-reflection symmetry of `Weingarten.partitionContentProd` using
`Nat.Partition.conjugate`. -/
theorem partitionContentProd_neg_conjugate {k : ℕ} (z : ℂ) (μ : k.Partition) :
    partitionContentProd (-z) μ = (-1 : ℂ) ^ k * partitionContentProd z μ.conjugate := by
  rw [partitionContentProd_neg, partitionContentProd_def, partitionContentProd_def,
    ofPartition_shapePartition, YoungDiagram.ofPartition_conjugate]

private lemma prod_range_succ_sub_one (w : ℂ) (m : ℕ) :
    ∏ t ∈ Finset.range (m + 1), (w - 1 + (t : ℂ)) =
      (w - 1) * ∏ t ∈ Finset.range m, (w + (t : ℂ)) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  ring

private lemma prod_range_succ_sub (w : ℂ) (l : ℕ) :
    ∏ t ∈ Finset.range (l + 1), (w - 1 - (t : ℂ)) =
      (w - 1) * ∏ t ∈ Finset.range l, (w - 2 - (t : ℂ)) := by
  rw [Finset.prod_range_succ']
  simp only [Nat.cast_zero, sub_zero, Nat.cast_add, Nat.cast_one]
  rw [mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  ring

/-- Durfee/Frobenius hook cancellation identity for content polynomials: when
`partitionContentProd z μ ≠ 0`,
`(z - 1 ↑ μ) / (z ↑ μ) = ∏_{i < d(μ)} (z - 1 - (μ'_i - i - 1)) / (z + (μ_i - i - 1))`. -/
theorem partitionContentProd_sub_one_div {k : ℕ} {z : ℂ} {μ : k.Partition}
    (hz : partitionContentProd z μ ≠ 0) :
    partitionContentProd (z - 1) μ / partitionContentProd z μ =
      ∏ i ∈ Finset.range (YoungDiagram.durfee (YoungDiagram.ofPartition μ)),
        (z - 1 - (((YoungDiagram.ofPartition μ).colLen i : ℂ) - ((i + 1 : ℕ) : ℂ))) /
          (z + (((YoungDiagram.ofPartition μ).rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ))) := by
  set D := YoungDiagram.ofPartition μ
  set d := D.durfee
  let arm : ℕ → Finset (ℕ × ℕ) := fun i ↦ (Finset.Ico i (D.rowLen i)).image fun j ↦ (i, j)
  let leg : ℕ → Finset (ℕ × ℕ) := fun i ↦ (Finset.Ico (i + 1) (D.colLen i)).image fun r ↦ (r, i)
  let hook : ℕ → Finset (ℕ × ℕ) := fun i ↦ arm i ∪ leg i
  have hdisj_al : ∀ i : ℕ, Disjoint (arm i) (leg i) := fun i ↦ by
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨r, hr, hrc⟩ := Finset.mem_image.mp hc₂
    have hfst := congrArg Prod.fst hrc
    have hr1 := (Finset.mem_Ico.mp hr).1
    omega
  have hdisj : (Finset.range d : Set ℕ).PairwiseDisjoint hook := by
    intro i₁ _ i₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    rcases Finset.mem_union.mp hc₁ with ha₁ | hl₁ <;>
      rcases Finset.mem_union.mp hc₂ with ha₂ | hl₂
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨j₂, hj₂, hc₂'⟩ := Finset.mem_image.mp ha₂
      exact hne (congrArg Prod.fst hc₂').symm
    · obtain ⟨j₁, hj₁, rfl⟩ := Finset.mem_image.mp ha₁
      obtain ⟨r₂, hr₂, hc₂'⟩ := Finset.mem_image.mp hl₂
      have h1 := (Finset.mem_Ico.mp hj₁).1
      have h2 := (Finset.mem_Ico.mp hr₂).1
      have hfst := congrArg Prod.fst hc₂'
      have hsnd := congrArg Prod.snd hc₂'
      omega
    · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨j₂, hj₂, hc₂'⟩ := Finset.mem_image.mp ha₂
      have h1 := (Finset.mem_Ico.mp hr₁).1
      have h2 := (Finset.mem_Ico.mp hj₂).1
      have hfst := congrArg Prod.fst hc₂'
      have hsnd := congrArg Prod.snd hc₂'
      omega
    · obtain ⟨r₁, hr₁, rfl⟩ := Finset.mem_image.mp hl₁
      obtain ⟨r₂, hr₂, hc₂'⟩ := Finset.mem_image.mp hl₂
      exact hne (congrArg Prod.snd hc₂').symm
  have hunion : (Finset.range d).biUnion hook = D.cells := by
    ext ⟨r, s⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, YoungDiagram.mem_cells]
    constructor
    · rintro ⟨i, hi, hc⟩
      rcases Finset.mem_union.mp hc with ha | hl
      · obtain ⟨j, hj, hcj⟩ := Finset.mem_image.mp ha
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcj
        exact YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_Ico.mp hj).2
      · obtain ⟨r', hr', hcr⟩ := Finset.mem_image.mp hl
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hcr
        exact YoungDiagram.mem_iff_lt_colLen.mpr (Finset.mem_Ico.mp hr').2
    · intro hrs
      by_cases hle : r ≤ s
      · refine ⟨r, YoungDiagram.lt_durfee_iff.mpr (D.up_left_mem le_rfl hle hrs),
          Finset.mem_union.mpr (Or.inl ?_)⟩
        exact Finset.mem_image.mpr
          ⟨s, Finset.mem_Ico.mpr ⟨hle, YoungDiagram.mem_iff_lt_rowLen.mp hrs⟩, rfl⟩
      · have hlt : s < r := not_le.mp hle
        refine ⟨s, YoungDiagram.lt_durfee_iff.mpr (D.up_left_mem hlt.le le_rfl hrs),
          Finset.mem_union.mpr (Or.inr ?_)⟩
        exact Finset.mem_image.mpr
          ⟨r, Finset.mem_Ico.mpr ⟨hlt, YoungDiagram.mem_iff_lt_colLen.mp hrs⟩, rfl⟩
  have hprod : ∀ f : ℕ × ℕ → ℂ, ∏ c ∈ D.cells, f c =
      ∏ i ∈ Finset.range d, (∏ c ∈ arm i, f c) * (∏ c ∈ leg i, f c) := fun f ↦ by
    rw [← hunion, Finset.prod_biUnion hdisj]
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_union (hdisj_al i)
  rw [partitionContentProd_def, partitionContentProd_def, hprod, hprod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hii : (i, i) ∈ D := YoungDiagram.lt_durfee_iff.mp (Finset.mem_range.mp hi)
  have hrow_lt : i < D.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hii
  have hcol_lt : i < D.colLen i := YoungDiagram.mem_iff_lt_colLen.mp hii
  have hden_ne : ∀ c ∈ hook i, z + (c.2 : ℂ) - (c.1 : ℂ) ≠ 0 := fun c hc ↦ by
    have hcD : c ∈ D.cells := hunion ▸ Finset.mem_biUnion.mpr ⟨i, hi, hc⟩
    intro hc0
    exact hz (by rw [partitionContentProd_def]; exact Finset.prod_eq_zero hcD hc0)
  have harm_den_ne : (∏ c ∈ arm i, (z + (c.2 : ℂ) - (c.1 : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc ↦ hden_ne c (Finset.mem_union.mpr (Or.inl hc))
  have hleg_den_ne : (∏ c ∈ leg i, (z + (c.2 : ℂ) - (c.1 : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c hc ↦ hden_ne c (Finset.mem_union.mpr (Or.inr hc))
  have harm_eval : ∀ w : ℂ, ∏ c ∈ arm i, (w + (c.2 : ℂ) - (c.1 : ℂ)) =
      ∏ t ∈ Finset.range (D.rowLen i - i), (w + (t : ℂ)) := fun w ↦ by
    rw [Finset.prod_image (fun a _ b _ h ↦ congrArg Prod.snd h)]
    refine Finset.prod_bij (fun j _ ↦ j - i)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
      (fun a ha b hb hab ↦ by
        have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega)
      (fun t ht ↦ ⟨i + t, Finset.mem_Ico.mpr
        ⟨Nat.le_add_right i t, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
      (fun j hj ↦ by
        have hij : i ≤ j := (Finset.mem_Ico.mp hj).1
        have hcast : ((j - i : ℕ) : ℂ) = (j : ℂ) - (i : ℂ) := Nat.cast_sub hij
        rw [hcast]; ring)
  have hleg_eval : ∀ w : ℂ, ∏ c ∈ leg i, (w + (c.2 : ℂ) - (c.1 : ℂ)) =
      ∏ t ∈ Finset.range (D.colLen i - (i + 1)), (w - 1 - (t : ℂ)) := fun w ↦ by
    rw [Finset.prod_image (fun a _ b _ h ↦ congrArg Prod.fst h)]
    refine Finset.prod_bij (fun r _ ↦ r - (i + 1))
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hr; omega))
      (fun a ha b hb hab ↦ by
        have := (Finset.mem_Ico.mp ha).1; have := (Finset.mem_Ico.mp hb).1; omega)
      (fun t ht ↦ ⟨i + 1 + t, Finset.mem_Ico.mpr
        ⟨Nat.le_add_right (i + 1) t, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
      (fun r hr ↦ by
        have hir : i + 1 ≤ r := (Finset.mem_Ico.mp hr).1
        have hcast : ((r - (i + 1) : ℕ) : ℂ) = (r : ℂ) - (i : ℂ) - 1 := by
          push_cast [Nat.cast_sub hir]
          ring
        rw [hcast]; ring)
  set m := D.rowLen i - (i + 1)
  have hm : D.rowLen i - i = m + 1 := by omega
  have hm_cast : (m : ℂ) = (D.rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ) :=
    Nat.cast_sub hrow_lt
  rw [harm_eval z, hm] at harm_den_ne
  rw [Finset.prod_range_succ] at harm_den_ne
  rw [harm_eval (z - 1), harm_eval z, hm, prod_range_succ_sub_one z m, Finset.prod_range_succ]
  have hP_arm_ne : (∏ t ∈ Finset.range m, (z + (t : ℂ))) ≠ 0 := left_ne_zero_of_mul harm_den_ne
  have hz_row_ne : z + (m : ℂ) ≠ 0 := right_ne_zero_of_mul harm_den_ne
  rw [hleg_eval z] at hleg_den_ne
  rw [hleg_eval (z - 1), hleg_eval z]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcol_lt) with hcol_eq | hcol_gt
  · have hsub0 : D.colLen i - (i + 1) = 0 := by omega
    have hcol_cast : (D.colLen i : ℂ) - ((i + 1 : ℕ) : ℂ) = 0 := by
      rw [← hcol_eq]; push_cast; ring
    rw [hsub0, hcol_cast, sub_zero]
    simp only [Finset.prod_range_zero, mul_one]
    rw [hm_cast]
    field_simp [hP_arm_ne, hz_row_ne]
  · set l := D.colLen i - (i + 2)
    have hl : D.colLen i - (i + 1) = l + 1 := by omega
    have hl_cast : (l : ℂ) = (D.colLen i : ℂ) - ((i + 1 : ℕ) : ℂ) - 1 :=
      (Nat.cast_sub (R := ℂ) hcol_gt).trans (by push_cast; ring)
    rw [hl, prod_range_succ_sub z l] at hleg_den_ne
    rw [hl, Finset.prod_range_succ, prod_range_succ_sub z l]
    have hz1_ne : z - 1 ≠ 0 := left_ne_zero_of_mul hleg_den_ne
    have hP_leg_ne : (∏ t ∈ Finset.range l, (z - 2 - (t : ℂ))) ≠ 0 :=
      right_ne_zero_of_mul hleg_den_ne
    have hnum_leg : z - 1 - ((D.colLen i : ℂ) - ((i + 1 : ℕ) : ℂ)) = z - 2 - (l : ℂ) := by
      rw [hl_cast]; ring
    rw [hnum_leg, hm_cast]
    have hz_row_ne' : z + ((D.rowLen i : ℂ) - ((i + 1 : ℕ) : ℂ)) ≠ 0 := hm_cast ▸ hz_row_ne
    have hsub2 : ∀ x : ℂ, z - 1 - 1 - x = z - 2 - x := fun x ↦ by ring
    simp_rw [hsub2]
    field_simp [hz1_ne, hP_arm_ne, hP_leg_ne, hz_row_ne']

end ContentPolynomial

/-! ### 3. Gram Function `G_{k, z}` and Character Expansion -/

section GramFunction

/-- The Gram function `G_{k, z}(σ) = z^{κ(σ)}` on `Equiv.Perm (Fin k)`, where `κ(σ) = orbitCount σ`
counts the disjoint cycles of `σ` including fixed points. -/
noncomputable def gramFun {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  z ^ orbitCount σ

/-- Definitional unfolding of `Weingarten.gramFun`. -/
theorem gramFun_def {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    gramFun z σ = z ^ orbitCount σ :=
  (rfl)

/-- At `k = 0`, `gramFun z σ = 1`. -/
@[simp, grind =]
theorem gramFun_zero_degree (z : ℂ) (σ : Equiv.Perm (Fin 0)) : gramFun z σ = 1 := by
  have hoc : orbitCount σ = 0 := by
    rw [Equiv.Perm.orbitCount_eq_card_parts_partition, Equiv.Perm.parts_partition_of_isEmpty,
      Multiset.card_zero]
  rw [gramFun_def, hoc, pow_zero]

/-- Value of `Weingarten.gramFun` at the identity permutation: `gramFun z 1 = z ^ k`. -/
@[simp, grind =]
theorem gramFun_one {k : ℕ} (z : ℂ) : gramFun z (1 : Equiv.Perm (Fin k)) = z ^ k := by
  rw [gramFun_def, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Conjugation invariance of `Weingarten.gramFun`. -/
@[simp, grind =]
theorem gramFun_conj {k : ℕ} (z : ℂ) (σ τ : Equiv.Perm (Fin k)) :
    gramFun z (τ * σ * τ⁻¹) = gramFun z σ := by
  rw [gramFun_def, gramFun_def, orbitCount_conj]

/-- Inversion invariance of `Weingarten.gramFun`. -/
@[simp, grind =]
theorem gramFun_inv {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    gramFun z σ⁻¹ = gramFun z σ := by
  rw [gramFun_def, gramFun_def, Equiv.Perm.orbitCount_inv]

/-- Evaluation of `gramFun` at a natural number `n : ℕ` via character expansion on `(ℂⁿ)^{⊗k}`. -/
private lemma gramFun_natCast_eq_sum_spechtChar {k : ℕ} (n : ℕ) (σ : Equiv.Perm (Fin k)) :
    gramFun (n : ℂ) σ =
      (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
          partitionContentProd (n : ℂ) μ * (spechtChar μ σ : ℂ) := by
  have heval_psum : ∀ π : Equiv.Perm (Fin k),
      MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ)) (MvPolynomial.psumPart (Fin n) ℂ π.partition) =
        gramFun (n : ℂ) π := fun π ↦ by
    rw [MvPolynomial.psumPart, map_multiset_prod, Multiset.map_map]
    have hmap : π.partition.parts.map (fun m ↦
        MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ)) (MvPolynomial.psum (Fin n) ℂ m)) =
        Multiset.replicate π.partition.parts.card (n : ℂ) := by
      refine Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ ?_⟩
      obtain ⟨m, -, rfl⟩ := Multiset.mem_map.mp hx
      simp [MvPolynomial.psum]
    change (π.partition.parts.map (fun m ↦
      MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ)) (MvPolynomial.psum (Fin n) ℂ m))).prod = _
    rw [hmap, Multiset.prod_replicate, gramFun_def, Equiv.Perm.orbitCount_eq_card_parts_partition]
  have hpairing : ∀ μ : k.Partition,
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) * partitionContentProd (n : ℂ) μ =
        ∑ π : Equiv.Perm (Fin k), gramFun (n : ℂ) π * (spechtChar μ π : ℂ) := fun μ ↦ by
    have hweyl := char_weylRepOfShape_ofPartition_diagonal_eq_sum_spechtChar
      (k := ℂ) (n := n) (d := k) μ 1
    simp only [map_one, Representation.char_one, Pi.one_apply, Units.val_one, map_sum] at hweyl
    have hsum_eval : (∑ π : Equiv.Perm (Fin k),
        MvPolynomial.eval (fun _ : Fin n ↦ (1 : ℂ))
          (spechtChar μ π • MvPolynomial.psumPart (Fin n) ℂ π.partition)) =
        ∑ π : Equiv.Perm (Fin k), gramFun (n : ℂ) π * (spechtChar μ π : ℂ) :=
      Finset.sum_congr rfl fun π _ ↦ by
        rw [zsmul_eq_mul, map_mul, map_intCast, heval_psum π, mul_comm]
    rw [hsum_eval] at hweyl
    have hfac : (k.factorial : ℂ) ≠ 0 :=
      _root_.Nat.cast_ne_zero.mpr (_root_.Nat.factorial_pos k).ne'
    have hdim := partitionContentProd_natCast_eq n μ
    have hf : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) ≠ 0 :=
      _root_.Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
    rw [hweyl] at hdim
    rw [eq_div_iff hf, mul_comm (partitionContentProd (n : ℂ) μ)] at hdim
    rw [hdim, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
  let gRat : ClassFunction ℚ (Equiv.Perm (Fin k)) :=
    ⟨fun τ ↦ (n : ℚ) ^ orbitCount τ,
      ClassFunction.mem_iff.mpr fun τ g ↦ by simp only [orbitCount_conj]⟩
  have hrat := congrArg (Rat.cast (K := ℂ)) (eq_sum_spechtChar gRat σ)
  have hgRat : ∀ τ : Equiv.Perm (Fin k),
      (gRat : Equiv.Perm (Fin k) → ℚ) τ = (n : ℚ) ^ orbitCount τ := fun _ ↦ rfl
  simp_rw [hgRat] at hrat
  push_cast at hrat
  simp only [← gramFun_def (n : ℂ)] at hrat
  calc gramFun (n : ℂ) σ
      = ∑ μ : k.Partition, ((k.factorial : ℂ)⁻¹ *
          ∑ π : Equiv.Perm (Fin k), gramFun (n : ℂ) π * (spechtChar μ π : ℂ)) *
          (spechtChar μ σ : ℂ) := hrat
    _ = (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
          (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
            partitionContentProd (n : ℂ) μ * (spechtChar μ σ : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [← hpairing μ, mul_assoc]

/-- Exact Specht character expansion of the Gram function `gramFun z σ` for EVERY `z : ℂ`:
`G_{k, z}(σ) = (k!)⁻¹ ∑_{μ ⊢ k} f^μ (z ↑ μ) χ^μ(σ)`. -/
theorem gramFun_eq_sum_spechtChar {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    gramFun z σ =
      (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
        (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
          partitionContentProd z μ * (spechtChar μ σ : ℂ) := by
  let P : Polynomial ℂ := Polynomial.X ^ orbitCount σ
  let Q : Polynomial ℂ :=
    Polynomial.C (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
      Polynomial.C (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
        (∏ c ∈ (YoungDiagram.ofPartition μ).cells,
          (Polynomial.X + Polynomial.C ((c.2 : ℂ) - (c.1 : ℂ)))) *
        Polynomial.C (spechtChar μ σ : ℂ)
  have hP : ∀ w : ℂ, Polynomial.eval w P = gramFun w σ := fun w ↦ by
    simp [P, gramFun_def]
  have hQ : ∀ w : ℂ, Polynomial.eval w Q = (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
        partitionContentProd w μ * (spechtChar μ σ : ℂ) := fun w ↦ by
    dsimp only [Q]
    rw [← Polynomial.coe_evalRingHom]
    simp only [partitionContentProd_def, map_mul, map_sum, map_prod, map_add,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, add_sub_assoc]
  have hinf : Set.Infinite {w : ℂ | Polynomial.eval w P = Polynomial.eval w Q} := by
    refine (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
    rintro _ ⟨n, rfl⟩
    rw [Set.mem_ofPred_eq, hP, hQ]
    exact gramFun_natCast_eq_sum_spechtChar n σ
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q hinf
  simpa only [hP, hQ] using congrArg (Polynomial.eval z) hPQ

/-- Expansion of `toMonoidAlgebra (gramFun z)` in the orthogonal central Specht idempotents:
`toMonoidAlgebra (gramFun z) = ∑ μ, (z ↑ μ) • spechtCentralIdempotent ℂ μ`. -/
theorem toMonoidAlgebra_gramFun {k : ℕ} (z : ℂ) :
    toMonoidAlgebra (gramFun (k := k) z) =
      ∑ μ : k.Partition, partitionContentProd z μ • spechtCentralIdempotent ℂ μ := by
  have hfun : (gramFun (k := k) z) = fun σ ↦ (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
        partitionContentProd z μ * (spechtChar μ σ : ℂ) :=
    funext (gramFun_eq_sum_spechtChar z)
  rw [hfun, toMonoidAlgebra_spechtChar_sum]

/-- Sign-reflection symmetry of `Weingarten.gramFun`:
`G_{k, -z}(σ) = (-1)^k * sgn(σ) * G_{k, z}(σ)`. -/
theorem gramFun_neg {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    gramFun (-z) σ = (-1 : ℂ) ^ k * (Equiv.Perm.sign σ : ℂ) * gramFun z σ := by
  have hsign : (Equiv.Perm.sign σ : ℂ) = (-1 : ℂ) ^ (k - orbitCount σ) := by
    have h := congrArg (fun u : ℤˣ ↦ ((u : ℤ) : ℂ))
      (Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount σ)
    simpa [Fintype.card_fin] using h
  have hle : orbitCount σ ≤ k := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_fin] using σ.orbitCount_le_card
  have hexp : k + (k - orbitCount σ) = 2 * (k - orbitCount σ) + orbitCount σ := by omega
  rw [gramFun_def, gramFun_def, neg_eq_neg_one_mul, mul_pow, hsign, mul_assoc,
    ← mul_assoc ((-1 : ℂ) ^ k), ← pow_add, hexp, pow_add, pow_mul]
  simp

/-- Product formula for two central idempotent combinations in `ℂ[S_k]`. -/
private lemma sum_smul_spechtCentralIdempotent_mul {k : ℕ} (a b : k.Partition → ℂ) :
    (∑ μ : k.Partition, a μ • spechtCentralIdempotent ℂ μ) *
        (∑ ν : k.Partition, b ν • spechtCentralIdempotent ℂ ν) =
      ∑ μ : k.Partition, (a μ * b μ) • spechtCentralIdempotent ℂ μ := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.mul_sum]
  simp_rw [smul_mul_smul_comm, spechtCentralIdempotent_mul_spechtCentralIdempotent]
  have hite : ∀ ν : k.Partition,
      (a μ * b ν) • (if μ = ν then spechtCentralIdempotent ℂ μ else 0) =
        if μ = ν then (a μ * b μ) • spechtCentralIdempotent ℂ μ else 0 := fun ν ↦ by
    split_ifs with hμν
    · subst hμν; rfl
    · rw [smul_zero]
  simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Necessary and sufficient condition for `toMonoidAlgebra (gramFun z)` to be a unit in
`ℂ[S_k]`: `z` must avoid all integers `j` with `|j| < k`. -/
theorem isUnit_toMonoidAlgebra_gramFun_iff {k : ℕ} (z : ℂ) :
    IsUnit (toMonoidAlgebra (gramFun (k := k) z)) ↔
      ∀ j : ℤ, |j| < (k : ℤ) → z ≠ (j : ℂ) := by
  rw [← partitionContentProd_ne_zero_iff (k := k) z]
  constructor
  · rintro ⟨u, hu⟩ μ hzero
    have hmul : spechtCentralIdempotent ℂ μ * toMonoidAlgebra (gramFun (k := k) z) = 0 := by
      rw [toMonoidAlgebra_gramFun, Finset.mul_sum]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [mul_smul_comm, spechtCentralIdempotent_mul_spechtCentralIdempotent]
      split_ifs with hμν
      · subst hμν; rw [hzero, zero_smul]
      · rw [smul_zero]
    have hbot : spechtCentralIdempotent ℂ μ = 0 := by
      calc spechtCentralIdempotent ℂ μ
          = spechtCentralIdempotent ℂ μ * 1 := (mul_one _).symm
        _ = spechtCentralIdempotent ℂ μ * (toMonoidAlgebra (gramFun (k := k) z) * (u⁻¹ : _)) := by
            rw [← hu, Units.mul_inv]
        _ = (spechtCentralIdempotent ℂ μ * toMonoidAlgebra (gramFun (k := k) z)) * (u⁻¹ : _) := by
            rw [mul_assoc]
        _ = 0 := by rw [hmul, zero_mul]
    exact spechtCentralIdempotent_ne_zero ℂ μ hbot
  · intro hall
    let w : MonoidAlgebra ℂ (Equiv.Perm (Fin k)) :=
      ∑ μ : k.Partition, (partitionContentProd z μ)⁻¹ • spechtCentralIdempotent ℂ μ
    have hmul_left : toMonoidAlgebra (gramFun (k := k) z) * w = 1 := by
      rw [toMonoidAlgebra_gramFun, sum_smul_spechtCentralIdempotent_mul]
      refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans (sum_spechtCentralIdempotent ℂ k)
      rw [mul_inv_cancel₀ (hall μ), one_smul]
    have hmul_right : w * toMonoidAlgebra (gramFun (k := k) z) = 1 := by
      rw [toMonoidAlgebra_gramFun, sum_smul_spechtCentralIdempotent_mul]
      refine (Finset.sum_congr rfl fun μ _ ↦ ?_).trans (sum_spechtCentralIdempotent ℂ k)
      rw [inv_mul_cancel₀ (hall μ), one_smul]
    exact isUnit_iff_exists.mpr ⟨w, hmul_left, hmul_right⟩

end GramFunction

/-! ### 4. Algebraic Weingarten Function `Wg_{k, z}` and Moore–Penrose Pseudoinverse -/

section WeingartenFunction

/-- The algebraic Weingarten function `Wg_{k, z}` on `Equiv.Perm (Fin k)` over `ℂ`, defined by
spectral inversion of the shifted content polynomial `(z ↑ μ)` on nonvanishing Specht blocks and
`0` on vanishing blocks. -/
noncomputable def weingartenFun {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) : ℂ :=
  (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
    (if partitionContentProd z μ = 0 then 0
      else (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) / partitionContentProd z μ) *
      (spechtChar μ σ : ℂ)

/-- Definitional unfolding of `Weingarten.weingartenFun`. -/
theorem weingartenFun_def {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    weingartenFun z σ = (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
      (if partitionContentProd z μ = 0 then 0
        else (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) / partitionContentProd z μ) *
        (spechtChar μ σ : ℂ) :=
  (rfl)

/-- Expansion of `toMonoidAlgebra (weingartenFun z)` in the central Specht idempotents. -/
theorem toMonoidAlgebra_weingartenFun {k : ℕ} (z : ℂ) :
    toMonoidAlgebra (weingartenFun (k := k) z) =
      ∑ μ : k.Partition,
        (if partitionContentProd z μ = 0 then 0 else (partitionContentProd z μ)⁻¹) •
          spechtCentralIdempotent ℂ μ := by
  have hfun : weingartenFun (k := k) z = fun σ ↦ (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) *
        (if partitionContentProd z μ = 0 then 0 else (partitionContentProd z μ)⁻¹) *
        (spechtChar μ σ : ℂ) := by
    funext σ
    rw [weingartenFun_def]
    congr 1
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    split_ifs with hz
    · simp
    · rw [div_eq_mul_inv]
  rw [hfun, toMonoidAlgebra_spechtChar_sum]

/-- At nonsingular parameters (`∀ j : ℤ, |j| < k → z ≠ j`), `gramFun z` and `weingartenFun z`
are right convolution inverses: `permConv (gramFun z) (weingartenFun z) = permDelta`. -/
theorem permConv_gramFun_weingartenFun_eq_permDelta {k : ℕ} {z : ℂ}
    (hz : ∀ j : ℤ, |j| < (k : ℤ) → z ≠ (j : ℂ)) :
    permConv (gramFun (k := k) z) (weingartenFun z) = permDelta := by
  have hall := (partitionContentProd_ne_zero_iff (k := k) z).mpr hz
  apply toMonoidAlgebra_injective
  rw [toMonoidAlgebra_permConv, toMonoidAlgebra_gramFun, toMonoidAlgebra_weingartenFun,
    sum_smul_spechtCentralIdempotent_mul, toMonoidAlgebra_permDelta]
  have hterm : ∀ μ : k.Partition,
      (partitionContentProd z μ *
          (if partitionContentProd z μ = 0 then 0 else (partitionContentProd z μ)⁻¹)) •
          spechtCentralIdempotent ℂ μ =
        spechtCentralIdempotent ℂ μ := fun μ ↦ by
    rw [ite_eq_right (hall μ), mul_inv_cancel₀ (hall μ), one_smul]
  simp_rw [hterm]
  exact sum_spechtCentralIdempotent ℂ k

/-- At nonsingular parameters (`∀ j : ℤ, |j| < k → z ≠ j`), `weingartenFun z` and `gramFun z`
are left convolution inverses: `permConv (weingartenFun z) (gramFun z) = permDelta`. -/
theorem permConv_weingartenFun_gramFun_eq_permDelta {k : ℕ} {z : ℂ}
    (hz : ∀ j : ℤ, |j| < (k : ℤ) → z ≠ (j : ℂ)) :
    permConv (weingartenFun (k := k) z) (gramFun z) = permDelta := by
  rw [← permConv_comm_of_isClassFun (gramFun_conj z) (weingartenFun z)]
  exact permConv_gramFun_weingartenFun_eq_permDelta hz

/-- Natural-number specialization of `permConv_gramFun_weingartenFun_eq_permDelta` for `k ≤ n`. -/
theorem permConv_gramFun_weingartenFun_natCast_eq_permDelta {k n : ℕ} (hk : k ≤ n) :
    permConv (gramFun (k := k) (n : ℂ)) (weingartenFun (n : ℂ)) = permDelta := by
  refine permConv_gramFun_weingartenFun_eq_permDelta fun j hj heq ↦ ?_
  rw [abs_lt] at hj
  have hne : (n : ℤ) ≠ j := by omega
  exact hne (Int.cast_injective (α := ℂ) heq)

/-- Natural-number specialization of `permConv_weingartenFun_gramFun_eq_permDelta` for `k ≤ n`. -/
theorem permConv_weingartenFun_gramFun_natCast_eq_permDelta {k n : ℕ} (hk : k ≤ n) :
    permConv (weingartenFun (k := k) (n : ℂ)) (gramFun (n : ℂ)) = permDelta := by
  refine permConv_weingartenFun_gramFun_eq_permDelta fun j hj heq ↦ ?_
  rw [abs_lt] at hj
  have hne : (n : ℤ) ≠ j := by omega
  exact hne (Int.cast_injective (α := ℂ) heq)

/-- Unconditional Moore–Penrose first pseudoinverse equation `G * W * G = G`. -/
theorem permConv_gramFun_weingartenFun_gramFun {k : ℕ} (z : ℂ) :
    permConv (permConv (gramFun (k := k) z) (weingartenFun z)) (gramFun z) = gramFun z := by
  apply toMonoidAlgebra_injective
  simp only [toMonoidAlgebra_permConv, toMonoidAlgebra_gramFun, toMonoidAlgebra_weingartenFun,
    sum_smul_spechtCentralIdempotent_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases h0 : partitionContentProd z μ = 0
  · simp [h0]
  · simp [h0]

/-- Unconditional Moore–Penrose second pseudoinverse equation `W * G * W = W`. -/
theorem permConv_weingartenFun_gramFun_weingartenFun {k : ℕ} (z : ℂ) :
    permConv (permConv (weingartenFun (k := k) z) (gramFun z)) (weingartenFun z) =
      weingartenFun z := by
  apply toMonoidAlgebra_injective
  simp only [toMonoidAlgebra_permConv, toMonoidAlgebra_gramFun, toMonoidAlgebra_weingartenFun,
    sum_smul_spechtCentralIdempotent_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases h0 : partitionContentProd z μ = 0
  · simp [h0]
  · simp [h0]

/-- Expansion of any complex-valued class function on `Equiv.Perm (Fin k)` in the Specht
characters. -/
private lemma isClassFun_eq_sum_spechtChar {k : ℕ} {w : Equiv.Perm (Fin k) → ℂ}
    (hw : ∀ σ τ, w (τ * σ * τ⁻¹) = w σ) (σ : Equiv.Perm (Fin k)) :
    w σ = ∑ μ : k.Partition,
      ((k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), w π * (spechtChar μ π : ℂ)) *
        (spechtChar μ σ : ℂ) := by
  have hfac : (k.factorial : ℂ) ≠ 0 :=
    _root_.Nat.cast_ne_zero.mpr (_root_.Nat.factorial_pos k).ne'
  simp_rw [Finset.mul_sum (s := Finset.univ), Finset.sum_mul (s := Finset.univ)]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  have hcol : ∀ π : Equiv.Perm (Fin k),
      ∑ μ : k.Partition, (spechtChar μ π : ℂ) * (spechtChar μ σ : ℂ) =
        if IsConj π σ then (zPart σ.partition : ℂ) else 0 := fun π ↦ by
    have h := congrArg (Int.cast : ℤ → ℂ) (sum_spechtChar_mul_spechtChar π σ)
    push_cast at h
    rw [h]
    split_ifs with hπ
    · rw [Equiv.Perm.partition_eq_of_isConj.mp hπ]
    · rfl
  simp_rw [hcol, mul_ite, mul_zero]
  have hw_conj : ∀ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin k) ↦ IsConj π σ),
      w π * (zPart σ.partition : ℂ) = w σ * (zPart σ.partition : ℂ) := fun π hπ ↦ by
    obtain ⟨τ, hτ⟩ := isConj_iff.mp (Finset.mem_filter.mp hπ).2
    have hweq : w π = w σ := by rw [← hτ]; exact (hw π τ).symm
    rw [hweq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_congr rfl hw_conj,
    Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ IsConj π σ).card : ℂ) *
      (zPart σ.partition : ℂ) = (k.factorial : ℂ) := by
    have h := card_isConj_mul_zPart σ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
    simp only [Fintype.card_fin, Set.mem_ofPred_eq] at h
    have hfilt : (Finset.univ.filter fun π : Equiv.Perm (Fin k) ↦ IsConj π σ) =
        (Finset.univ.filter fun τ : Equiv.Perm (Fin k) ↦ IsConj σ τ) :=
      Finset.filter_congr fun π _ ↦ isConj_comm
    rw [hfilt]
    exact_mod_cast h
  field_simp [hfac]
  linear_combination -(w σ) * hcard

/-- Conjugation invariance of `Weingarten.weingartenFun`: it is a class function on `S_k`. -/
@[simp, grind =]
theorem weingartenFun_conj {k : ℕ} (z : ℂ) (σ τ : Equiv.Perm (Fin k)) :
    weingartenFun z (τ * σ * τ⁻¹) = weingartenFun z σ := by
  simp [weingartenFun_def]

/-- Inversion invariance of `Weingarten.weingartenFun`: `Wg_{k, z}(σ⁻¹) = Wg_{k, z}(σ)`. -/
@[simp, grind =]
theorem weingartenFun_inv {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    weingartenFun z σ⁻¹ = weingartenFun z σ := by
  simp [weingartenFun_def]

/-- Uniqueness of the algebraic Weingarten function as the reflexive generalized inverse of
`gramFun z` among class functions on `Equiv.Perm (Fin k)`: if `w` is conjugation-invariant and
satisfies `G * w * G = G` and `w * G * w = w`, then `w = weingartenFun z`. -/
theorem eq_weingartenFun_of_pseudoInverse {k : ℕ} (z : ℂ) {w : Equiv.Perm (Fin k) → ℂ}
    (hw : ∀ σ τ, w (τ * σ * τ⁻¹) = w σ)
    (hG : permConv (permConv (gramFun z) w) (gramFun z) = gramFun z)
    (hwG : permConv (permConv w (gramFun z)) w = w) :
    w = weingartenFun z := by
  let b : k.Partition → ℂ := fun μ ↦
    (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ)⁻¹ *
      ∑ π : Equiv.Perm (Fin k), w π * (spechtChar μ π : ℂ)
  have hw_fun : w = fun σ ↦ (k.factorial : ℂ)⁻¹ * ∑ μ : k.Partition,
      (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) * b μ * (spechtChar μ σ : ℂ) := by
    funext σ
    rw [isClassFun_eq_sum_spechtChar hw σ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hf : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) ≠ 0 :=
      _root_.Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
    dsimp only [b]
    field_simp [hf]
  have htw : toMonoidAlgebra w = ∑ μ : k.Partition, b μ • spechtCentralIdempotent ℂ μ := by
    conv_lhs => rw [hw_fun]
    exact toMonoidAlgebra_spechtChar_sum b
  have hG' := congrArg toMonoidAlgebra hG
  have hwG' := congrArg toMonoidAlgebra hwG
  simp only [toMonoidAlgebra_permConv, toMonoidAlgebra_gramFun, htw,
    sum_smul_spechtCentralIdempotent_mul] at hG' hwG'
  have hcoeff_eq : ∀ μ : k.Partition,
      b μ = if partitionContentProd z μ = 0 then 0 else (partitionContentProd z μ)⁻¹ := fun μ ↦ by
    have hmul_G := congrArg (fun x ↦ (spechtCentralIdempotent ℂ μ * x).coeff 1) hG'
    have hmul_w := congrArg (fun x ↦ (spechtCentralIdempotent ℂ μ * x).coeff 1) hwG'
    have hread : ∀ f : k.Partition → ℂ,
        (spechtCentralIdempotent ℂ μ *
            ∑ ν : k.Partition, f ν • spechtCentralIdempotent ℂ ν).coeff 1 =
          f μ * (spechtCentralIdempotent ℂ μ).coeff 1 := fun f ↦ by
      rw [Finset.mul_sum]
      simp_rw [mul_smul_comm, spechtCentralIdempotent_mul_spechtCentralIdempotent]
      have hite : ∀ ν : k.Partition,
          f ν • (if μ = ν then spechtCentralIdempotent ℂ μ else 0) =
            if μ = ν then f μ • spechtCentralIdempotent ℂ μ else 0 := fun ν ↦ by
        split_ifs with hμν
        · subst hμν; rfl
        · rw [smul_zero]
      simp_rw [hite, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        MonoidAlgebra.coeff_smul_apply, smul_eq_mul]
    rw [hread, hread] at hmul_G
    rw [hread, hread] at hmul_w
    have hc1_ne : (spechtCentralIdempotent ℂ μ).coeff 1 ≠ 0 := by
      rw [spechtCentralIdempotent_coeff_one]
      have hf : (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℚ) ≠ 0 :=
        _root_.Nat.cast_ne_zero.mpr (finrank_spechtModule_pos μ).ne'
      have hfac : (k.factorial : ℚ) ≠ 0 :=
        _root_.Nat.cast_ne_zero.mpr (_root_.Nat.factorial_pos k).ne'
      have hq : (Module.finrank ℚ (spechtModule (R := ℚ) μ) ^ 2 : ℚ) / (k.factorial : ℚ) ≠ 0 := by
        positivity
      simpa using hq
    have h1 := mul_right_cancel₀ hc1_ne hmul_G
    have h2 := mul_right_cancel₀ hc1_ne hmul_w
    by_cases hc0 : partitionContentProd z μ = 0
    · rw [ite_eq_left hc0]
      simpa [hc0] using h2.symm
    · rw [ite_eq_right hc0]
      conv_rhs at h1 => rw [← one_mul (partitionContentProd z μ)]
      exact eq_inv_of_mul_eq_one_right (mul_right_cancel₀ hc0 h1)
  apply toMonoidAlgebra_injective
  rw [htw, toMonoidAlgebra_weingartenFun]
  exact Finset.sum_congr rfl fun μ _ ↦ by rw [hcoeff_eq μ]

/-- Sign-reflection symmetry of `Weingarten.weingartenFun`:
`Wg_{k, -z}(σ) = (-1)^k * sgn(σ) * Wg_{k, z}(σ)`. -/
theorem weingartenFun_neg {k : ℕ} (z : ℂ) (σ : Equiv.Perm (Fin k)) :
    weingartenFun (-z) σ = (-1 : ℂ) ^ k * (Equiv.Perm.sign σ : ℂ) * weingartenFun z σ := by
  rw [weingartenFun_def, weingartenFun_def]
  have hsign1 : (-1 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hdim_conj : ∀ μ : k.Partition,
      Module.finrank ℚ (spechtModule (R := ℚ) μ.conjugate) =
        Module.finrank ℚ (spechtModule (R := ℚ) μ) := fun μ ↦ by
    have h1 := spechtChar_conjugate μ (1 : Equiv.Perm (Fin k))
    simp only [spechtChar_one, Equiv.Perm.sign_one, Units.val_one, one_mul] at h1
    exact_mod_cast h1
  let e : Equiv.Perm k.Partition :=
    Function.Involutive.toPerm _root_.Nat.Partition.conjugate
      (fun p ↦ _root_.Nat.Partition.conjugate_conjugate p)
  have hsum : ∑ μ : k.Partition,
        (if partitionContentProd (-z) μ = 0 then 0
          else (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) /
            partitionContentProd (-z) μ) *
          (spechtChar μ σ : ℂ) =
      ∑ μ : k.Partition, (-1 : ℂ) ^ k * (Equiv.Perm.sign σ : ℂ) *
        ((if partitionContentProd z μ = 0 then 0
          else (Module.finrank ℚ (spechtModule (R := ℚ) μ) : ℂ) / partitionContentProd z μ) *
          (spechtChar μ σ : ℂ)) := by
    refine Fintype.sum_equiv e _ _ fun μ ↦ ?_
    change _ = (-1 : ℂ) ^ k * (Equiv.Perm.sign σ : ℂ) *
      ((if partitionContentProd z μ.conjugate = 0 then 0
        else (Module.finrank ℚ (spechtModule (R := ℚ) μ.conjugate) : ℂ) /
          partitionContentProd z μ.conjugate) *
        (spechtChar μ.conjugate σ : ℂ))
    rw [partitionContentProd_neg_conjugate, hdim_conj, spechtChar_conjugate]
    push_cast
    by_cases hz : partitionContentProd z μ.conjugate = 0
    · rw [hz]
      have h0 : (-1 : ℂ) ^ k * 0 = 0 := mul_zero _
      rw [h0, ite_eq_left rfl]
      ring
    · have hne : (-1 : ℂ) ^ k * partitionContentProd z μ.conjugate ≠ 0 := mul_ne_zero hsign1 hz
      rw [ite_eq_right hne, ite_eq_right hz]
      have hsq : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      have hsign_sq : (Equiv.Perm.sign σ : ℂ) ^ 2 = 1 := by
        rw [sq, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
      field_simp [hsign1, hz]
      rw [hsq, hsign_sq, one_mul, mul_one]
  rw [hsum, ← Finset.mul_sum]
  ring

/-- Degree-zero evaluation of `Weingarten.weingartenFun`: `Wg_{0, z}(σ) = 1`. -/
@[simp, grind =]
theorem weingartenFun_zero (z : ℂ) (σ : Equiv.Perm (Fin 0)) : weingartenFun z σ = 1 := by
  rw [weingartenFun_def, Fintype.sum_unique]
  have huniq : (default : _root_.Nat.Partition 0) = _root_.Nat.Partition.indiscrete 0 :=
    Subsingleton.elim _ _
  rw [huniq, partitionContentProd_zero, finrank_spechtModule_indiscrete, spechtChar_indiscrete]
  simp

/-- Degree-one evaluation of `Weingarten.weingartenFun`: `Wg_{1, z}(σ) = z⁻¹` (equal to `0` at
`z = 0`). -/
@[simp, grind =]
theorem weingartenFun_one (z : ℂ) (σ : Equiv.Perm (Fin 1)) : weingartenFun z σ = z⁻¹ := by
  rw [weingartenFun_def, Fintype.sum_unique]
  have huniq : (default : _root_.Nat.Partition 1) = _root_.Nat.Partition.indiscrete 1 :=
    Subsingleton.elim _ _
  rw [huniq, partitionContentProd_indiscrete, Finset.prod_range_one,
    finrank_spechtModule_indiscrete, spechtChar_indiscrete]
  by_cases hz : z = 0 <;> simp [hz]

/-- Exhaustive two-case classification of partitions of `2`. -/
private lemma eq_two_cases (μ : _root_.Nat.Partition 2) :
    μ = _root_.Nat.Partition.indiscrete 2 ∨ μ = TauCeti.Nat.Partition.ones 2 := by
  by_cases h2 : 2 ∈ μ.parts
  · left
    apply _root_.Nat.Partition.ext
    rw [_root_.Nat.Partition.indiscrete_parts (by decide)]
    have hsum : (μ.parts.erase 2).sum = 0 := by
      have hs := congrArg Multiset.sum (Multiset.cons_erase h2)
      rw [Multiset.sum_cons, μ.parts_sum] at hs
      omega
    have herase : μ.parts.erase 2 = 0 := Multiset.eq_zero_of_forall_notMem fun x hx ↦ by
      have hp := μ.parts_pos (Multiset.erase_subset 2 _ hx)
      have hle := Multiset.le_sum_of_mem hx
      omega
    simpa [herase] using (Multiset.cons_erase h2).symm
  · right
    apply _root_.Nat.Partition.ext
    rw [TauCeti.Nat.Partition.ones_parts]
    have hrep : μ.parts = Multiset.replicate μ.parts.card 1 :=
      Multiset.eq_replicate_card.mpr fun a ha ↦ by
        have hp := μ.parts_pos ha
        have hle := μ.le_of_mem_parts ha
        have ha2 : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
        omega
    have hcard : μ.parts.card = 2 := by
      have hs := congrArg Multiset.sum hrep
      rw [μ.parts_sum, Multiset.sum_replicate, smul_eq_mul, mul_one] at hs
      exact hs.symm
    rwa [hcard] at hrep

/-- Sum over `Nat.Partition 2` splits into `(2)` and `(1, 1)`. -/
private lemma sum_partition_two {M : Type*} [AddCommMonoid M]
    (f : _root_.Nat.Partition 2 → M) :
    ∑ μ : _root_.Nat.Partition 2, f μ =
      f (_root_.Nat.Partition.indiscrete 2) + f (TauCeti.Nat.Partition.ones 2) := by
  have hne : _root_.Nat.Partition.indiscrete 2 ≠ TauCeti.Nat.Partition.ones 2 := by
    intro h
    have hc := congrArg (fun p : _root_.Nat.Partition 2 ↦ p.parts.card) h
    rw [_root_.Nat.Partition.indiscrete_parts (by decide), TauCeti.Nat.Partition.ones_parts] at hc
    simp at hc
  let s : Finset (_root_.Nat.Partition 2) :=
    {_root_.Nat.Partition.indiscrete 2, TauCeti.Nat.Partition.ones 2}
  have huniv : s = Finset.univ := Finset.eq_univ_iff_forall.mpr fun μ ↦ by
    rcases eq_two_cases μ with rfl | rfl <;> simp [s]
  rw [← huniv, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]

/-- General degree-two formula for `weingartenFun z σ` at nonsingular `z ∉ {0, 1, -1}`. -/
private lemma weingartenFun_two_of_ne {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn1 : z ≠ -1)
    (σ : Equiv.Perm (Fin 2)) :
    weingartenFun z σ =
      ((z + 1)⁻¹ + (Equiv.Perm.sign σ : ℂ) * (z - 1)⁻¹) / (2 * z) := by
  rw [weingartenFun_def, sum_partition_two]
  have h2 : partitionContentProd z (_root_.Nat.Partition.indiscrete 2) = z * (z + 1) := by
    rw [partitionContentProd_indiscrete, Finset.prod_range_succ, Finset.prod_range_one]
    simp
  have h11 : partitionContentProd z (TauCeti.Nat.Partition.ones 2) = z * (z - 1) := by
    rw [partitionContentProd_ones, Finset.prod_range_succ, Finset.prod_range_one]
    simp
  have hzp1 : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_of_add_eq_zero_left h)
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hp1 : z * (z + 1) ≠ 0 := mul_ne_zero hz0 hzp1
  have hp2 : z * (z - 1) ≠ 0 := mul_ne_zero hz0 hzm1
  rw [h2, h11, ite_eq_right hp1, ite_eq_right hp2, finrank_spechtModule_indiscrete,
    finrank_spechtModule_ones, spechtChar_indiscrete, spechtChar_ones, _root_.Nat.factorial_two]
  push_cast
  field_simp [hz0, hzp1, hzm1]

/-- Degree-two evaluation of `Weingarten.weingartenFun` at the identity permutation for nonsingular
`z ∉ {0, 1, -1}`: `Wg_{2, z}(1) = 1 / (z^2 - 1)`. -/
theorem weingartenFun_two_one {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    weingartenFun z (1 : Equiv.Perm (Fin 2)) = 1 / (z ^ 2 - 1) := by
  rw [weingartenFun_two_of_ne hz0 hz1 hzn1, Equiv.Perm.sign_one]
  push_cast
  have hzp1 : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_of_add_eq_zero_left h)
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hsq : z ^ 2 - 1 ≠ 0 := by
    intro h
    have hf : (z - 1) * (z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hf with h' | h'
    · exact hzm1 h'
    · exact hzp1 h'
  field_simp [hz0, hzp1, hzm1, hsq]
  ring

/-- Degree-two evaluation of `Weingarten.weingartenFun` at the transposition `(0 1)` for nonsingular
`z ∉ {0, 1, -1}`: `Wg_{2, z}((0 1)) = -1 / (z * (z^2 - 1))`. -/
theorem weingartenFun_two_swap {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    weingartenFun z (Equiv.swap (0 : Fin 2) 1) = -1 / (z * (z ^ 2 - 1)) := by
  rw [weingartenFun_two_of_ne hz0 hz1 hzn1, Equiv.Perm.sign_swap (by decide)]
  push_cast
  have hzp1 : z + 1 ≠ 0 := fun h ↦ hzn1 (eq_neg_of_add_eq_zero_left h)
  have hzm1 : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hsq : z ^ 2 - 1 ≠ 0 := by
    intro h
    have hf : (z - 1) * (z + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hf with h' | h'
    · exact hzm1 h'
    · exact hzp1 h'
  field_simp [hz0, hzp1, hzm1, hsq]
  ring

/-- General degree-two formula for `weingartenFun 1 σ` at the singular parameter `z = 1`. -/
private lemma weingartenFun_two_at_one (σ : Equiv.Perm (Fin 2)) :
    weingartenFun (1 : ℂ) σ = 1 / 4 := by
  rw [weingartenFun_def, sum_partition_two]
  have h2 : partitionContentProd (1 : ℂ) (_root_.Nat.Partition.indiscrete 2) = 2 := by
    rw [partitionContentProd_indiscrete, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  have h11 : partitionContentProd (1 : ℂ) (TauCeti.Nat.Partition.ones 2) = 0 := by
    rw [partitionContentProd_ones, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num
  rw [h2, h11, ite_eq_right (by norm_num), ite_eq_left rfl, finrank_spechtModule_indiscrete,
    spechtChar_indiscrete]
  norm_num

/-- Singular degree-two pseudoinverse evaluation at `z = 1`: `Wg_{2, 1}(1) = 1 / 4`. -/
theorem weingartenFun_two_one_at_one :
    weingartenFun (1 : ℂ) (1 : Equiv.Perm (Fin 2)) = 1 / 4 :=
  weingartenFun_two_at_one 1

/-- Singular degree-two pseudoinverse evaluation at `z = 1`: `Wg_{2, 1}((0 1)) = 1 / 4`. -/
theorem weingartenFun_two_swap_at_one :
    weingartenFun (1 : ℂ) (Equiv.swap (0 : Fin 2) 1) = 1 / 4 :=
  weingartenFun_two_at_one (Equiv.swap 0 1)

end WeingartenFunction

end Weingarten
