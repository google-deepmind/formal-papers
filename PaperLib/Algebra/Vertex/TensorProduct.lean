module

public import PaperLib.Algebra.Vertex.Dong
public import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Tensor Product of Formal Vertex Algebras

Constructs the canonical tensor product formal vertex algebra `VertexAlgebra.tensorProduct A₁ A₂`
on `V₁ ⊗[R] V₂` for any two formal vertex algebras `A₁ : FormalVertexAxioms R V₁` and
`A₂ : FormalVertexAxioms R V₂` over an arbitrary commutative ring `R`:

1. **Tensor-product state--field correspondence**: Defines the `n`-th mode on pure tensors by
   `(a₁ ⊗ a₂)_{(n)} (b₁ ⊗ b₂) = ∑_{p ∈ ℤ} ((a₁)_{(p)} b₁) ⊗ ((a₂)_{(n - 1 - p)} b₂)` via
   `finsum`, proves pointwise lower truncation at cutoff `N₁ + N₂`, and lifts bilinearly to
   `V₁ ⊗[R] V₂`.
2. **Formal vertex algebra axioms**: Verifies vacuum, creation, state--derivative, translation
   covariance with `T = T₁ ⊗ id + id ⊗ T₂`, and mutual locality of order `N₁ + N₂` via
   `FormalDistribution.mulSub`.
3. **Vacuum-tensor evaluation and separation witnesses**: Evaluates modes of `a₁ ⊗ |0⟩₂` and
   `|0⟩₁ ⊗ a₂`, and verifies nontriviality on tensor products of nontrivial algebras.

## Main declarations

- `VertexAlgebra.tensorProduct`,
  `VertexAlgebra.tensorProduct_vacuum`,
  `VertexAlgebra.tensorProduct_translation_tmul`,
  `VertexAlgebra.ncoeff_tensorProduct_field_tmul`,
  `VertexAlgebra.ncoeff_tensorProduct_field_tmul_eq_sum`,
  `VertexAlgebra.ncoeff_tensorProduct_field_tmul_vacuum_right`,
  `VertexAlgebra.ncoeff_tensorProduct_field_tmul_vacuum_left`,
  `VertexAlgebra.isLocalOfOrder_tensorProduct_field_tmul`,
  `VertexAlgebra.tensorProduct_vacuum_ne_zero`.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset TauCeti VertexOperator
open scoped TensorProduct VertexOperator

namespace VertexAlgebra

section TensorProductVertex

variable {R V₁ V₂ : Type*} [CommRing R] [AddCommGroup V₁] [Module R V₁]
  [AddCommGroup V₂] [Module R V₂]

private lemma finsum_tmul_eq_sum (f : ℤ → V₁) (g : ℤ → V₂) (M₁ M₂ : ℤ)
    (hf : ∀ p : ℤ, M₂ ≤ p → M₁ ≤ p → f p = 0) (hg : ∀ p : ℤ, p < M₂ → g p = 0) :
    (∑ᶠ p : ℤ, f p ⊗ₜ[R] g p) = ∑ p ∈ Finset.Ico M₂ M₁, f p ⊗ₜ[R] g p := by
  refine finsum_eq_sum_of_support_subset _ (s := Finset.Ico M₂ M₁) fun p hp ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Ico]; by_contra! h
  apply hp; dsimp only
  by_cases hp₂ : p < M₂
  · rw [hg p hp₂, TensorProduct.tmul_zero]
  · have hp₂' : M₂ ≤ p := not_lt.mp hp₂
    rw [hf p hp₂' (h hp₂'), TensorProduct.zero_tmul]

private lemma finsum_tmul_tmul_eq_sum (f : ℤ → ℤ → V₁) (g : ℤ → ℤ → V₂) (M₁ N₁ M₂ N₂ : ℤ)
    (h_out : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f p q = 0 ∨ g p q = 0) :
    (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, f p q ⊗ₜ[R] g p q) =
      ∑ p ∈ Finset.Ico M₂ M₁, ∑ q ∈ Finset.Ico N₂ N₁, f p q ⊗ₜ[R] g p q := by
  have hzero : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f p q ⊗ₜ[R] g p q = 0 :=
    fun p q hout ↦ (h_out p q hout).elim (fun hf ↦ by rw [hf, TensorProduct.zero_tmul])
      (fun hg ↦ by rw [hg, TensorProduct.tmul_zero])
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Ico M₂ M₁) (fun p hp ↦ by
        rw [Finset.mem_coe, Finset.mem_Ico]; by_contra! h; apply hp; dsimp only
        refine finsum_eq_zero_of_forall_eq_zero fun q ↦ hzero p q ?_
        by_cases hp₂ : M₂ ≤ p
        · have := h hp₂; omega
        · omega)]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [Finset.mem_Ico] at hp
  refine finsum_eq_sum_of_support_subset _ (s := Finset.Ico N₂ N₁) fun q hq ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Ico]; by_contra! h; apply hq; dsimp only
  refine hzero p q ?_
  by_cases hq₂ : N₂ ≤ q
  · have := h hq₂; omega
  · omega

private lemma finsum_tmul_tmul_comm (f : ℤ → ℤ → V₁) (g : ℤ → ℤ → V₂) (M₁ N₁ M₂ N₂ : ℤ)
    (h_out : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f p q = 0 ∨ g p q = 0) :
    (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, f p q ⊗ₜ[R] g p q) =
      ∑ᶠ q : ℤ, ∑ᶠ p : ℤ, f p q ⊗ₜ[R] g p q := by
  have hzero : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f p q ⊗ₜ[R] g p q = 0 :=
    fun p q hout ↦ (h_out p q hout).elim (fun hf ↦ by rw [hf, TensorProduct.zero_tmul])
      (fun hg ↦ by rw [hg, TensorProduct.tmul_zero])
  rw [finsum_tmul_tmul_eq_sum f g M₁ N₁ M₂ N₂ h_out, Finset.sum_comm,
    finsum_eq_sum_of_support_subset _ (s := Finset.Ico N₂ N₁) (fun q hq ↦ by
      rw [Finset.mem_coe, Finset.mem_Ico]; by_contra! h; apply hq; dsimp only
      refine finsum_eq_zero_of_forall_eq_zero fun p ↦ hzero p q ?_
      by_cases hq₂ : N₂ ≤ q
      · have := h hq₂; omega
      · omega)]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [Finset.mem_Ico] at hq
  symm; refine finsum_eq_sum_of_support_subset _ (s := Finset.Ico M₂ M₁) fun p hp ↦ ?_
  rw [Finset.mem_coe, Finset.mem_Ico]; by_contra! h; apply hp; dsimp only
  refine hzero p q ?_
  by_cases hp₂ : M₂ ≤ p
  · have := h hp₂; omega
  · omega

private lemma finsum_tmul_tmul_sub_left (f₁ f₂ : ℤ → ℤ → V₁) (g : ℤ → ℤ → V₂) (M₁ N₁ M₂ N₂ : ℤ)
    (h_out₁ : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f₁ p q = 0 ∨ g p q = 0)
    (h_out₂ : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f₂ p q = 0 ∨ g p q = 0) :
    (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, f₁ p q ⊗ₜ[R] g p q) -
      (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, f₂ p q ⊗ₜ[R] g p q) =
      ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, (f₁ p q - f₂ p q) ⊗ₜ[R] g p q := by
  rw [finsum_tmul_tmul_eq_sum f₁ g M₁ N₁ M₂ N₂ h_out₁,
    finsum_tmul_tmul_eq_sum f₂ g M₁ N₁ M₂ N₂ h_out₂,
    finsum_tmul_tmul_eq_sum (fun p q ↦ f₁ p q - f₂ p q) g M₁ N₁ M₂ N₂
      (fun p q hout ↦ (h_out₁ p q hout).elim
        (fun h1 ↦ (h_out₂ p q hout).elim
          (fun h2 ↦ Or.inl (by rw [h1, h2, sub_zero])) Or.inr) Or.inr),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ (TensorProduct.sub_tmul (f₁ p q) (f₂ p q) (g p q)).symm

private lemma finsum_tmul_tmul_sub_right (f : ℤ → ℤ → V₁) (g₁ g₂ : ℤ → ℤ → V₂) (M₁ N₁ M₂ N₂ : ℤ)
    (h_out₁ : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f p q = 0 ∨ g₁ p q = 0)
    (h_out₂ : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) → f p q = 0 ∨ g₂ p q = 0) :
    (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, f p q ⊗ₜ[R] g₁ p q) -
      (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, f p q ⊗ₜ[R] g₂ p q) =
      ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, f p q ⊗ₜ[R] (g₁ p q - g₂ p q) := by
  rw [finsum_tmul_tmul_eq_sum f g₁ M₁ N₁ M₂ N₂ h_out₁,
    finsum_tmul_tmul_eq_sum f g₂ M₁ N₁ M₂ N₂ h_out₂,
    finsum_tmul_tmul_eq_sum f (fun p q ↦ g₁ p q - g₂ p q) M₁ N₁ M₂ N₂
      (fun p q hout ↦ (h_out₁ p q hout).elim Or.inl
        (fun h1 ↦ (h_out₂ p q hout).elim Or.inl
          (fun h2 ↦ Or.inr (by rw [h1, h2, sub_zero])))),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun q _ ↦ (TensorProduct.tmul_sub (f p q) (g₁ p q) (g₂ p q)).symm

private def tensorModePure (A₁ : FormalVertexAxioms R V₁) (A₂ : FormalVertexAxioms R V₂)
    (a₁ : V₁) (a₂ : V₂) (n : ℤ) : V₁ →ₗ[R] V₂ →ₗ[R] V₁ ⊗[R] V₂ where
  toFun b₁ :=
    { toFun := fun b₂ ↦
        ∑ᶠ p : ℤ, (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)
      map_add' := fun b₂ b₂' ↦ by
        obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
        obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
        obtain ⟨N₂', hN₂'⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂'
        let M₂ : ℤ := n - (max N₂ N₂' : ℤ)
        rw [finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega))
              (fun p hp ↦ by rw [map_add, hN₂ _ (by omega), hN₂' _ (by omega), add_zero]),
          finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega))
            (fun p hp ↦ hN₂ _ (by omega)),
          finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega))
            (fun p hp ↦ hN₂' _ (by omega)), ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, TensorProduct.tmul_add]
      map_smul' := fun r b₂ ↦ by
        obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
        obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
        let M₂ : ℤ := n - (N₂ : ℤ)
        simp only [RingHom.id_apply]
        rw [finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega))
              (fun p hp ↦ by rw [map_smul, hN₂ _ (by omega), smul_zero]),
          finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega))
            (fun p hp ↦ hN₂ _ (by omega)), Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul] }
  map_add' b₁ b₁' := LinearMap.ext fun b₂ ↦ by
    obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
    obtain ⟨N₁', hN₁'⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁'
    obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
    let M₁ : ℤ := max N₁ N₁'
    let M₂ : ℤ := n - (N₂ : ℤ)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [finsum_tmul_eq_sum _ _ M₁ M₂
          (fun p _ hp ↦ by rw [map_add, hN₁ p (by omega), hN₁' p (by omega), add_zero])
          (fun p hp ↦ hN₂ _ (by omega)),
      finsum_tmul_eq_sum _ _ M₁ M₂ (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
      finsum_tmul_eq_sum _ _ M₁ M₂ (fun p _ hp ↦ hN₁' p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_add, TensorProduct.add_tmul]
  map_smul' r b₁ := LinearMap.ext fun b₂ ↦ by
    obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
    obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
    let M₂ : ℤ := n - (N₂ : ℤ)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    rw [finsum_tmul_eq_sum _ _ N₁ M₂
          (fun p _ hp ↦ by rw [map_smul, hN₁ p (by omega), smul_zero])
          (fun p hp ↦ hN₂ _ (by omega)),
      finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul, TensorProduct.smul_tmul']

private lemma tensorModePure_apply (A₁ : FormalVertexAxioms R V₁) (A₂ : FormalVertexAxioms R V₂)
    (a₁ : V₁) (a₂ : V₂) (n : ℤ) (b₁ : V₁) (b₂ : V₂) :
    tensorModePure A₁ A₂ a₁ a₂ n b₁ b₂ =
      ∑ᶠ p : ℤ, (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) := rfl

private def tensorFieldPure (A₁ : FormalVertexAxioms R V₁) (A₂ : FormalVertexAxioms R V₂)
    (a₁ : V₁) (a₂ : V₂) : VertexOperator R (V₁ ⊗[R] V₂) :=
  of_coeff (fun k ↦ TensorProduct.lift (tensorModePure A₁ A₂ a₁ a₂ (-k - 1))) fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
      obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
      refine ⟨-((N₁ : ℤ) + N₂) - 1, fun k hk ↦ ?_⟩
      by_contra! hlt
      apply hk; dsimp only
      simp only [TensorProduct.lift.tmul, tensorModePure_apply]
      refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
      by_cases hp : (N₁ : ℤ) ≤ p
      · rw [hN₁ p hp, TensorProduct.zero_tmul]
      · rw [hN₂ (-k - 1 - 1 - p) (by omega), TensorProduct.tmul_zero]
    | add x y hx hy =>
      obtain ⟨Nx, hNx⟩ := hx; obtain ⟨Ny, hNy⟩ := hy
      refine ⟨min Nx Ny, fun k hk ↦ ?_⟩
      by_contra! hlt
      apply hk; dsimp only; rw [map_add]
      have hx0 : TensorProduct.lift (tensorModePure A₁ A₂ a₁ a₂ (-k - 1)) x = 0 := by
        by_contra hne; exact not_lt.mpr (hNx hne) (lt_of_lt_of_le hlt (min_le_left _ _))
      have hy0 : TensorProduct.lift (tensorModePure A₁ A₂ a₁ a₂ (-k - 1)) y = 0 := by
        by_contra hne; exact not_lt.mpr (hNy hne) (lt_of_lt_of_le hlt (min_le_right _ _))
      rw [hx0, hy0, add_zero]

private lemma ncoeff_tensorFieldPure (A₁ : FormalVertexAxioms R V₁) (A₂ : FormalVertexAxioms R V₂)
    (a₁ : V₁) (a₂ : V₂) (n : ℤ) :
    (tensorFieldPure A₁ A₂ a₁ a₂)[[n]] = TensorProduct.lift (tensorModePure A₁ A₂ a₁ a₂ n) := by
  refine LinearMap.ext fun x ↦ ?_
  change (TensorProduct.lift (tensorModePure A₁ A₂ a₁ a₂ (-(-n - 1) - 1))) x = _
  rw [show -(-n - 1) - 1 = n by omega]

private lemma ncoeff_tensorFieldPure_tmul (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₁ : V₁) (a₂ : V₂) (n : ℤ) (b₁ : V₁) (b₂ : V₂) :
    ((tensorFieldPure A₁ A₂ a₁ a₂)[[n]]) (b₁ ⊗ₜ[R] b₂) =
      ∑ᶠ p : ℤ, (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) := by
  rw [ncoeff_tensorFieldPure, TensorProduct.lift.tmul, tensorModePure_apply]

private lemma tensorFieldPure_add_right (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₁ : V₁) (a₂ a₂' : V₂) :
    tensorFieldPure A₁ A₂ a₁ (a₂ + a₂') =
      tensorFieldPure A₁ A₂ a₁ a₂ + tensorFieldPure A₁ A₂ a₁ a₂' := by
  refine ext_ncoeff fun n ↦ TensorProduct.ext' fun b₁ b₂ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
  obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
  obtain ⟨N₂', hN₂'⟩ := (A₂.field a₂').exists_forall_ncoeff_apply_eq_zero b₂
  let M₂ : ℤ := n - (max N₂ N₂' : ℤ)
  rw [map_add, Pi.add_apply, LinearMap.add_apply, ncoeff_tensorFieldPure_tmul,
    ncoeff_tensorFieldPure_tmul, ncoeff_tensorFieldPure_tmul,
    finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega))
      (fun p hp ↦ by
        rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, hN₂ _ (by omega),
          hN₂' _ (by omega), add_zero]),
    finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
    finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂' _ (by omega)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, TensorProduct.tmul_add]

private lemma tensorFieldPure_smul_right (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₁ : V₁) (r : R) (a₂ : V₂) :
    tensorFieldPure A₁ A₂ a₁ (r • a₂) = r • tensorFieldPure A₁ A₂ a₁ a₂ := by
  refine ext_ncoeff fun n ↦ TensorProduct.ext' fun b₁ b₂ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
  obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
  let M₂ : ℤ := n - (N₂ : ℤ)
  rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, ncoeff_tensorFieldPure_tmul,
    ncoeff_tensorFieldPure_tmul,
    finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega))
      (fun p hp ↦ by
        rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, hN₂ _ (by omega),
          smul_zero]),
    finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, TensorProduct.tmul_smul]

private lemma tensorFieldPure_add_left (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₁ a₁' : V₁) (a₂ : V₂) :
    tensorFieldPure A₁ A₂ (a₁ + a₁') a₂ =
      tensorFieldPure A₁ A₂ a₁ a₂ + tensorFieldPure A₁ A₂ a₁' a₂ := by
  refine ext_ncoeff fun n ↦ TensorProduct.ext' fun b₁ b₂ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
  obtain ⟨N₁', hN₁'⟩ := (A₁.field a₁').exists_forall_ncoeff_apply_eq_zero b₁
  obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
  let M₁ : ℤ := max N₁ N₁'
  let M₂ : ℤ := n - (N₂ : ℤ)
  rw [map_add, Pi.add_apply, LinearMap.add_apply, ncoeff_tensorFieldPure_tmul,
    ncoeff_tensorFieldPure_tmul, ncoeff_tensorFieldPure_tmul,
    finsum_tmul_eq_sum _ _ M₁ M₂
      (fun p _ hp ↦ by
        rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, hN₁ p (by omega),
          hN₁' p (by omega), add_zero])
      (fun p hp ↦ hN₂ _ (by omega)),
    finsum_tmul_eq_sum _ _ M₁ M₂ (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
    finsum_tmul_eq_sum _ _ M₁ M₂ (fun p _ hp ↦ hN₁' p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, TensorProduct.add_tmul]

private lemma tensorFieldPure_smul_left (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (r : R) (a₁ : V₁) (a₂ : V₂) :
    tensorFieldPure A₁ A₂ (r • a₁) a₂ = r • tensorFieldPure A₁ A₂ a₁ a₂ := by
  refine ext_ncoeff fun n ↦ TensorProduct.ext' fun b₁ b₂ ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
  obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
  let M₂ : ℤ := n - (N₂ : ℤ)
  rw [map_smul, Pi.smul_apply, LinearMap.smul_apply, ncoeff_tensorFieldPure_tmul,
    ncoeff_tensorFieldPure_tmul,
    finsum_tmul_eq_sum _ _ N₁ M₂
      (fun p _ hp ↦ by
        rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, hN₁ p (by omega),
          smul_zero])
      (fun p hp ↦ hN₂ _ (by omega)),
    finsum_tmul_eq_sum _ _ N₁ M₂ (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂ _ (by omega)),
    Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, TensorProduct.smul_tmul']

private def tensorFieldBilin (A₁ : FormalVertexAxioms R V₁) (A₂ : FormalVertexAxioms R V₂) :
    V₁ →ₗ[R] V₂ →ₗ[R] VertexOperator R (V₁ ⊗[R] V₂) where
  toFun a₁ :=
    { toFun := tensorFieldPure A₁ A₂ a₁
      map_add' := tensorFieldPure_add_right A₁ A₂ a₁
      map_smul' := tensorFieldPure_smul_right A₁ A₂ a₁ }
  map_add' a₁ a₁' := LinearMap.ext fun a₂ ↦ tensorFieldPure_add_left A₁ A₂ a₁ a₁' a₂
  map_smul' r a₁ := LinearMap.ext fun a₂ ↦ tensorFieldPure_smul_left A₁ A₂ r a₁ a₂

private lemma finsum_shift_add_one {M : Type*} [AddCommGroup M] (f : ℤ → M) :
    (∑ᶠ p : ℤ, f (p + 1)) = ∑ᶠ q : ℤ, f q :=
  finsum_comp_equiv (Equiv.addRight (1 : ℤ))

private lemma mulSub_pow_vanish_right {M : Type*} [AddCommGroup M] {D : FormalDistribution M}
    {S : ℤ} (hD : ∀ s t : ℤ, S ≤ t → D s t = 0) (k : ℕ) (s t : ℤ) (ht : S ≤ t) :
    ((FormalDistribution.mulSub ^ k) D) s t = 0 := by
  rw [FormalDistribution.mulSub_pow_apply]
  exact Finset.sum_eq_zero fun ij _ ↦ by
    rw [hD (s + ij.1) (t + ij.2) (by omega), smul_zero, smul_zero]

private lemma mulSub_pow_vanish_left {M : Type*} [AddCommGroup M] {D : FormalDistribution M}
    {S : ℤ} (hD : ∀ s t : ℤ, S ≤ s → D s t = 0) (k : ℕ) (s t : ℤ) (hs : S ≤ s) :
    ((FormalDistribution.mulSub ^ k) D) s t = 0 := by
  rw [FormalDistribution.mulSub_pow_apply]
  exact Finset.sum_eq_zero fun ij _ ↦ by
    rw [hD (s + ij.1) (t + ij.2) (by omega), smul_zero, smul_zero]

private lemma mulSub_pow_lift_right_of_rect (F : ℤ → ℤ → V₁) (D₂ : FormalDistribution V₂)
    (k : ℕ) (u v M₁ N₁ M₂ N₂ : ℤ)
    (h_lhs : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k, ∀ p q : ℤ,
      ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) →
        F p q = 0 ∨ D₂ (u + ij.1 - 1 - p) (v + ij.2 - 1 - q) = 0)
    (h_rhs : ∀ p q : ℤ, ¬ (M₂ ≤ p ∧ p < M₁ ∧ N₂ ≤ q ∧ q < N₁) →
      F p q = 0 ∨ ((FormalDistribution.mulSub ^ k) D₂) (u - 1 - p) (v - 1 - q) = 0) :
    ((FormalDistribution.mulSub ^ k)
      (fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, F p q ⊗ₜ[R] D₂ (u - 1 - p) (v - 1 - q))) u v =
      ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, F p q ⊗ₜ[R] ((FormalDistribution.mulSub ^ k) D₂)
        (u - 1 - p) (v - 1 - q) := by
  rw [FormalDistribution.mulSub_pow_apply, finsum_tmul_tmul_eq_sum _ _ M₁ N₁ M₂ N₂ h_rhs]
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      k.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, F p q ⊗ₜ[R] D₂ (u + ij.1 - 1 - p) (v + ij.2 - 1 - q)) =
      ∑ p ∈ Finset.Ico M₂ M₁, ∑ q ∈ Finset.Ico N₂ N₁,
        F p q ⊗ₜ[R] (k.choose ij.1 • (-1 : ℤ) ^ ij.2 •
          D₂ (u + ij.1 - 1 - p) (v + ij.2 - 1 - q)) := fun ij hij ↦ by
    rw [finsum_tmul_tmul_eq_sum _ _ M₁ N₁ M₂ N₂ (h_lhs ij hij),
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Nat.cast_smul_eq_nsmul R, ← Int.cast_smul_eq_zsmul R, smul_smul,
      ← TensorProduct.tmul_smul, ← smul_smul, Nat.cast_smul_eq_nsmul R, Int.cast_smul_eq_zsmul R]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← TensorProduct.tmul_sum, FormalDistribution.mulSub_pow_apply]
  exact congrArg (F p q ⊗ₜ[R] ·) (Finset.sum_congr rfl fun ij _ ↦ by
    rw [show u - 1 - p + ij.1 = u + ij.1 - 1 - p by omega,
      show v - 1 - q + ij.2 = v + ij.2 - 1 - q by omega])

private lemma mulSub_pow_lift_right (F : ℤ → ℤ → V₁) (D₂ : FormalDistribution V₂)
    (hF_q : ∃ B : ℤ, ∀ p q : ℤ, B ≤ q → F p q = 0)
    (hF_p : ∀ B : ℤ, ∃ A : ℤ, ∀ p q : ℤ, B ≤ q → A ≤ p → F p q = 0)
    (hD_t : ∃ S : ℤ, ∀ s t : ℤ, S ≤ t → D₂ s t = 0)
    (hD_s : ∀ S : ℤ, ∃ T : ℤ, ∀ s t : ℤ, S ≤ t → T ≤ s → D₂ s t = 0) (k : ℕ) :
    ((FormalDistribution.mulSub ^ k)
      (fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, F p q ⊗ₜ[R] D₂ (u - 1 - p) (v - 1 - q))) =
      fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, F p q ⊗ₜ[R] ((FormalDistribution.mulSub ^ k) D₂)
        (u - 1 - p) (v - 1 - q) := by
  ext u v
  obtain ⟨B, hB⟩ := hF_q; obtain ⟨S, hS⟩ := hD_t
  obtain ⟨T, hT⟩ := hD_s (v - B); obtain ⟨A', hA'⟩ := hF_p (v - S - k)
  refine mulSub_pow_lift_right_of_rect F D₂ k u v A' B (u - T) (v - S - k)
    (fun ij _ p q hout ↦ ?_) (fun p q hout ↦ ?_)
  · by_cases hqB : B ≤ q
    · exact Or.inl (hB p q hqB)
    · by_cases hqS : q < v - S - k
      · exact Or.inr (hS _ _ (by omega))
      · by_cases hpA : A' ≤ p
        · exact Or.inl (hA' p q (by omega) hpA)
        · exact Or.inr (hT _ _ (by omega) (by omega))
  · by_cases hqB : B ≤ q
    · exact Or.inl (hB p q hqB)
    · by_cases hqS : q < v - S - k
      · exact Or.inr (mulSub_pow_vanish_right hS k _ _ (by omega))
      · by_cases hpA : A' ≤ p
        · exact Or.inl (hA' p q (by omega) hpA)
        · right; rw [FormalDistribution.mulSub_pow_apply]
          exact Finset.sum_eq_zero fun ij _ ↦ by
            rw [hT _ _ (by omega) (by omega), smul_zero, smul_zero]

private lemma mulSub_pow_lift_right_alt (F : ℤ → ℤ → V₁) (D₂ : FormalDistribution V₂)
    (hF_p : ∃ A : ℤ, ∀ p q : ℤ, A ≤ p → F p q = 0)
    (hF_q : ∀ A : ℤ, ∃ B : ℤ, ∀ p q : ℤ, A ≤ p → B ≤ q → F p q = 0)
    (hD_s : ∃ T : ℤ, ∀ s t : ℤ, T ≤ s → D₂ s t = 0)
    (hD_t : ∀ T : ℤ, ∃ S : ℤ, ∀ s t : ℤ, T ≤ s → S ≤ t → D₂ s t = 0) (k : ℕ) :
    ((FormalDistribution.mulSub ^ k)
      (fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, F p q ⊗ₜ[R] D₂ (u - 1 - p) (v - 1 - q))) =
      fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, F p q ⊗ₜ[R] ((FormalDistribution.mulSub ^ k) D₂)
        (u - 1 - p) (v - 1 - q) := by
  ext u v
  obtain ⟨A, hA⟩ := hF_p; obtain ⟨T, hT⟩ := hD_s
  obtain ⟨S, hS⟩ := hD_t (u - A); obtain ⟨B', hB'⟩ := hF_q (u - T - k)
  refine mulSub_pow_lift_right_of_rect F D₂ k u v A B' (u - T - k) (v - S)
    (fun ij _ p q hout ↦ ?_) (fun p q hout ↦ ?_)
  · by_cases hpA : A ≤ p
    · exact Or.inl (hA p q hpA)
    · by_cases hpT : p < u - T - k
      · exact Or.inr (hT _ _ (by omega))
      · by_cases hqB : B' ≤ q
        · exact Or.inl (hB' p q (by omega) hqB)
        · exact Or.inr (hS _ _ (by omega) (by omega))
  · by_cases hpA : A ≤ p
    · exact Or.inl (hA p q hpA)
    · by_cases hpT : p < u - T - k
      · exact Or.inr (mulSub_pow_vanish_left hT k _ _ (by omega))
      · by_cases hqB : B' ≤ q
        · exact Or.inl (hB' p q (by omega) hqB)
        · right; rw [FormalDistribution.mulSub_pow_apply]
          exact Finset.sum_eq_zero fun ij _ ↦ by
            rw [hS _ _ (by omega) (by omega), smul_zero, smul_zero]

private lemma mulSub_pow_lift_left (D₁ : FormalDistribution V₁) (G : ℤ → ℤ → V₂)
    (A₂ B₂ : ℤ) (hG : ∀ s t : ℤ, A₂ ≤ s ∨ B₂ ≤ t → G s t = 0)
    (hD : ∀ u v : ℤ, ∃ A₁ B₁ : ℤ,
      ∀ p q : ℤ, u - A₂ ≤ p → v - B₂ ≤ q → A₁ ≤ p ∨ B₁ ≤ q → D₁ p q = 0) (k : ℕ) :
    ((FormalDistribution.mulSub ^ k)
      (fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, D₁ p q ⊗ₜ[R] G (u - 1 - p) (v - 1 - q))) =
      fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ,
        ((FormalDistribution.mulSub ^ k) D₁) p q ⊗ₜ[R] G (u - 1 - p) (v - 1 - q) := by
  ext u v
  obtain ⟨A₁, B₁, hDuv⟩ := hD u v
  have hshift : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, D₁ p q ⊗ₜ[R] G (u + ij.1 - 1 - p) (v + ij.2 - 1 - q)) =
        ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, D₁ (p + ij.1) (q + ij.2) ⊗ₜ[R] G (u - 1 - p) (v - 1 - q) := by
    intro ij _
    rw [← finsum_comp_equiv (Equiv.addRight (ij.1 : ℤ))]
    refine finsum_congr fun p ↦ ?_
    rw [← finsum_comp_equiv (Equiv.addRight (ij.2 : ℤ))]
    refine finsum_congr fun q ↦ ?_
    change D₁ (p + ij.1) (q + ij.2) ⊗ₜ[R]
        G (u + ij.1 - 1 - (p + ij.1)) (v + ij.2 - 1 - (q + ij.2)) = _
    rw [show u + ij.1 - 1 - (p + ij.1) = u - 1 - p by omega,
      show v + ij.2 - 1 - (q + ij.2) = v - 1 - q by omega]
  have hout_ij : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k, ∀ p q : ℤ,
      ¬ (u - A₂ ≤ p ∧ p < A₁ ∧ v - B₂ ≤ q ∧ q < B₁) →
        D₁ (p + ij.1) (q + ij.2) = 0 ∨ G (u - 1 - p) (v - 1 - q) = 0 := by
    intro ij _ p q hout
    by_cases hp₂ : u - A₂ ≤ p
    · by_cases hq₂ : v - B₂ ≤ q
      · exact Or.inl (hDuv (p + ij.1) (q + ij.2) (by omega) (by omega) (by omega))
      · exact Or.inr (hG _ _ (Or.inr (by omega)))
    · exact Or.inr (hG _ _ (Or.inl (by omega)))
  have hout_rhs : ∀ p q : ℤ, ¬ (u - A₂ ≤ p ∧ p < A₁ ∧ v - B₂ ≤ q ∧ q < B₁) →
      ((FormalDistribution.mulSub ^ k) D₁) p q = 0 ∨ G (u - 1 - p) (v - 1 - q) = 0 := by
    intro p q hout
    by_cases hp₂ : u - A₂ ≤ p
    · by_cases hq₂ : v - B₂ ≤ q
      · left; rw [FormalDistribution.mulSub_pow_apply]
        exact Finset.sum_eq_zero fun ij _ ↦ by
          rw [hDuv (p + ij.1) (q + ij.2) (by omega) (by omega) (by omega), smul_zero, smul_zero]
      · exact Or.inr (hG _ _ (Or.inr (by omega)))
    · exact Or.inr (hG _ _ (Or.inl (by omega)))
  rw [FormalDistribution.mulSub_pow_apply,
    finsum_tmul_tmul_eq_sum _ _ A₁ B₁ (u - A₂) (v - B₂) hout_rhs]
  have hterm : ∀ ij ∈ Finset.HasAntidiagonal.antidiagonal k,
      k.choose ij.1 • (-1 : ℤ) ^ ij.2 •
        (∑ᶠ p : ℤ, ∑ᶠ q : ℤ, D₁ p q ⊗ₜ[R] G (u + ij.1 - 1 - p) (v + ij.2 - 1 - q)) =
      ∑ p ∈ Finset.Ico (u - A₂) A₁, ∑ q ∈ Finset.Ico (v - B₂) B₁,
        (k.choose ij.1 • (-1 : ℤ) ^ ij.2 • D₁ (p + ij.1) (q + ij.2)) ⊗ₜ[R]
          G (u - 1 - p) (v - 1 - q) := fun ij hij ↦ by
    rw [hshift ij hij, finsum_tmul_tmul_eq_sum _ _ A₁ B₁ (u - A₂) (v - B₂) (hout_ij ij hij),
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [← Nat.cast_smul_eq_nsmul R, ← Int.cast_smul_eq_zsmul R, TensorProduct.smul_tmul',
      smul_smul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← TensorProduct.sum_tmul, FormalDistribution.mulSub_pow_apply]

private lemma tensorFieldPure_isLocalOfOrder (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) {a₁ b₁ : V₁} {a₂ b₂ : V₂} {N₁ N₂ : ℕ}
    (h₁ : (A₁.field a₁).IsLocalOfOrder (A₁.field b₁) N₁)
    (h₂ : (A₂.field a₂).IsLocalOfOrder (A₂.field b₂) N₂) :
    (tensorFieldPure A₁ A₂ a₁ a₂).IsLocalOfOrder (tensorFieldPure A₁ A₂ b₁ b₂) (N₁ + N₂) := by
  rw [isLocalOfOrder_iff_mulSub_pow_eq_zero]
  refine funext fun m ↦ funext fun n ↦ TensorProduct.ext' fun c₁ c₂ ↦ ?_
  change ((FormalDistribution.mulSub ^ (N₁ + N₂))
    ((tensorFieldPure A₁ A₂ a₁ a₂).commutatorDistribution (tensorFieldPure A₁ A₂ b₁ b₂)) m n)
    (c₁ ⊗ₜ[R] c₂) = 0
  obtain ⟨P₁, hP₁⟩ := (A₁.field b₁).exists_forall_ncoeff_apply_eq_zero c₁
  obtain ⟨Q₁, hQ₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero c₁
  obtain ⟨P₂, hP₂⟩ := (A₂.field b₂).exists_forall_ncoeff_apply_eq_zero c₂
  obtain ⟨Q₂, hQ₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero c₂
  let X₁ : FormalDistribution V₁ := fun p q ↦ ((A₁.field a₁)[[p]]) (((A₁.field b₁)[[q]]) c₁)
  let Y₁ : FormalDistribution V₁ := fun p q ↦ ((A₁.field b₁)[[q]]) (((A₁.field a₁)[[p]]) c₁)
  let X₂ : FormalDistribution V₂ := fun s t ↦ ((A₂.field a₂)[[s]]) (((A₂.field b₂)[[t]]) c₂)
  let Y₂ : FormalDistribution V₂ := fun s t ↦ ((A₂.field b₂)[[t]]) (((A₂.field a₂)[[s]]) c₂)
  have hX₁_q : ∀ p q : ℤ, (P₁ : ℤ) ≤ q → X₁ p q = 0 := fun p q hq ↦ by
    dsimp only [X₁]; rw [hP₁ q hq, map_zero]
  have hX₁_p : ∀ B : ℤ, ∃ A : ℤ, ∀ p q : ℤ, B ≤ q → A ≤ p → X₁ p q = 0 := fun B ↦ by
    by_cases hBP : (P₁ : ℤ) ≤ B
    · exact ⟨0, fun p q hq _ ↦ hX₁_q p q (le_trans hBP hq)⟩
    · push Not at hBP
      let s : Finset ℤ := Finset.Ico B P₁
      choose Ka hKa using fun q : ℤ ↦
        (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero (((A₁.field b₁)[[q]]) c₁)
      refine ⟨((s.sup Ka : ℕ) : ℤ), fun p q hq hp ↦ ?_⟩
      by_cases hqP : (P₁ : ℤ) ≤ q
      · exact hX₁_q p q hqP
      · have hmem : q ∈ s := Finset.mem_Ico.mpr ⟨hq, not_le.mp hqP⟩
        exact hKa q p (le_trans (Nat.cast_le.mpr (Finset.le_sup hmem)) hp)
  have hY₁_p : ∀ p q : ℤ, (Q₁ : ℤ) ≤ p → Y₁ p q = 0 := fun p q hp ↦ by
    dsimp only [Y₁]; rw [hQ₁ p hp, map_zero]
  have hY₁_q : ∀ A : ℤ, ∃ B : ℤ, ∀ p q : ℤ, A ≤ p → B ≤ q → Y₁ p q = 0 := fun A ↦ by
    by_cases hAQ : (Q₁ : ℤ) ≤ A
    · exact ⟨0, fun p q hp _ ↦ hY₁_p p q (le_trans hAQ hp)⟩
    · push Not at hAQ
      let s : Finset ℤ := Finset.Ico A Q₁
      choose Kb hKb using fun p : ℤ ↦
        (A₁.field b₁).exists_forall_ncoeff_apply_eq_zero (((A₁.field a₁)[[p]]) c₁)
      refine ⟨((s.sup Kb : ℕ) : ℤ), fun p q hp hq ↦ ?_⟩
      by_cases hpQ : (Q₁ : ℤ) ≤ p
      · exact hY₁_p p q hpQ
      · have hmem : p ∈ s := Finset.mem_Ico.mpr ⟨hp, not_le.mp hpQ⟩
        exact hKb p q (le_trans (Nat.cast_le.mpr (Finset.le_sup hmem)) hq)
  have hX₂_t : ∀ s t : ℤ, (P₂ : ℤ) ≤ t → X₂ s t = 0 := fun s t ht ↦ by
    dsimp only [X₂]; rw [hP₂ t ht, map_zero]
  have hX₂_s : ∀ S : ℤ, ∃ T : ℤ, ∀ s t : ℤ, S ≤ t → T ≤ s → X₂ s t = 0 := fun S ↦ by
    by_cases hSP : (P₂ : ℤ) ≤ S
    · exact ⟨0, fun s t ht _ ↦ hX₂_t s t (le_trans hSP ht)⟩
    · push Not at hSP
      let s : Finset ℤ := Finset.Ico S P₂
      choose Ka hKa using fun t : ℤ ↦
        (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero (((A₂.field b₂)[[t]]) c₂)
      refine ⟨((s.sup Ka : ℕ) : ℤ), fun s' t ht hs ↦ ?_⟩
      by_cases htP : (P₂ : ℤ) ≤ t
      · exact hX₂_t s' t htP
      · have hmem : t ∈ s := Finset.mem_Ico.mpr ⟨ht, not_le.mp htP⟩
        exact hKa t s' (le_trans (Nat.cast_le.mpr (Finset.le_sup hmem)) hs)
  have hY₂_s : ∀ s t : ℤ, (Q₂ : ℤ) ≤ s → Y₂ s t = 0 := fun s t hs ↦ by
    dsimp only [Y₂]; rw [hQ₂ s hs, map_zero]
  have hY₂_t : ∀ T : ℤ, ∃ S : ℤ, ∀ s t : ℤ, T ≤ s → S ≤ t → Y₂ s t = 0 := fun T ↦ by
    by_cases hTQ : (Q₂ : ℤ) ≤ T
    · exact ⟨0, fun s t hs _ ↦ hY₂_s s t (le_trans hTQ hs)⟩
    · push Not at hTQ
      let s : Finset ℤ := Finset.Ico T Q₂
      choose Kb hKb using fun s' : ℤ ↦
        (A₂.field b₂).exists_forall_ncoeff_apply_eq_zero (((A₂.field a₂)[[s']]) c₂)
      refine ⟨((s.sup Kb : ℕ) : ℤ), fun s' t hs ht ↦ ?_⟩
      by_cases hsQ : (Q₂ : ℤ) ≤ s'
      · exact hY₂_s s' t hsQ
      · have hmem : s' ∈ s := Finset.mem_Ico.mpr ⟨hs, not_le.mp hsQ⟩
        exact hKb s' t (le_trans (Nat.cast_le.mpr (Finset.le_sup hmem)) ht)
  let U₁ : FormalDistribution (V₁ ⊗[R] V₂) :=
    fun u v ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, X₁ p q ⊗ₜ[R] X₂ (u - 1 - p) (v - 1 - q)
  let U₂ : FormalDistribution (V₁ ⊗[R] V₂) :=
    fun u v ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, Y₁ p q ⊗ₜ[R] Y₂ (u - 1 - p) (v - 1 - q)
  have hcomm_split : (fun u v : ℤ ↦
      ((tensorFieldPure A₁ A₂ a₁ a₂).commutatorDistribution
        (tensorFieldPure A₁ A₂ b₁ b₂) u v) (c₁ ⊗ₜ[R] c₂)) = U₁ - U₂ := by
    ext u v
    simp only [VertexOperator.commutatorDistribution_apply, LinearMap.sub_apply,
      mul_apply_eq_comp, Pi.sub_apply, U₁, U₂]
    congr 1
    · rw [ncoeff_tensorFieldPure_tmul,
        finsum_tmul_eq_sum _ _ P₁ (v - P₂) (fun q _ hq ↦ hP₁ q (by omega))
          (fun q hq ↦ hP₂ _ (by omega)), map_sum]
      obtain ⟨A, hA⟩ := hX₁_p (v - P₂)
      obtain ⟨T, hT⟩ := hX₂_s (v - P₁)
      have hbox := finsum_tmul_tmul_eq_sum (R := R) X₁
        (fun p q ↦ X₂ (u - 1 - p) (v - 1 - q)) A P₁ (u - T) (v - P₂)
        (fun p q hout ↦ by
          by_cases hqP : (P₁ : ℤ) ≤ q
          · exact Or.inl (hX₁_q p q hqP)
          · by_cases hq₂ : q < v - P₂
            · exact Or.inr (hX₂_t _ _ (by omega))
            · by_cases hpA : A ≤ p
              · exact Or.inl (hA p q (by omega) hpA)
              · exact Or.inr (hT _ _ (by omega) (by omega)))
      rw [hbox, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.mem_Ico] at hq
      rw [ncoeff_tensorFieldPure_tmul]
      exact finsum_tmul_eq_sum _ _ A (u - T)
        (fun p _ hp ↦ hA p q hq.1 hp)
        (fun p hp ↦ hT (u - 1 - p) (v - 1 - q) (by omega) (by omega))
    · rw [ncoeff_tensorFieldPure_tmul,
        finsum_tmul_eq_sum _ _ Q₁ (u - Q₂) (fun p _ hp ↦ hQ₁ p (by omega))
          (fun p hp ↦ hQ₂ _ (by omega)), map_sum]
      obtain ⟨B, hB⟩ := hY₁_q (u - Q₂)
      obtain ⟨S, hS⟩ := hY₂_t (u - Q₁)
      have hbox := finsum_tmul_tmul_eq_sum (R := R) Y₁
        (fun p q ↦ Y₂ (u - 1 - p) (v - 1 - q)) Q₁ B (u - Q₂) (v - S)
        (fun p q hout ↦ by
          by_cases hpQ : (Q₁ : ℤ) ≤ p
          · exact Or.inl (hY₁_p p q hpQ)
          · by_cases hp₂ : p < u - Q₂
            · exact Or.inr (hY₂_s _ _ (by omega))
            · by_cases hqB : B ≤ q
              · exact Or.inl (hB p q (by omega) hqB)
              · exact Or.inr (hS _ _ (by omega) (by omega)))
      rw [hbox]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_Ico] at hp
      rw [ncoeff_tensorFieldPure_tmul]
      exact finsum_tmul_eq_sum _ _ B (v - S)
        (fun q _ hq ↦ hB p q hp.1 hq)
        (fun q hq ↦ hS (u - 1 - p) (v - 1 - q) (by omega) (by omega))
  let G₂ : FormalDistribution V₂ := (FormalDistribution.mulSub ^ N₂) X₂
  have hloc₂ : (FormalDistribution.mulSub ^ N₂) (X₂ - Y₂) = 0 := by
    have h := (isLocalOfOrder_iff_mulSub_pow_eq_zero _ _ N₂).mp h₂
    ext s t
    have hst := LinearMap.congr_fun (congrFun (congrFun h s) t) c₂
    change ((FormalDistribution.mulSub ^ N₂) (X₂ - Y₂)) s t = 0
    simpa only [FormalDistribution.mulSub_pow_apply, VertexOperator.commutatorDistribution_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      Pi.zero_apply, LinearMap.zero_apply, Pi.sub_apply, smul_sub, X₂, Y₂] using hst
  have hG₂_eq : G₂ = (FormalDistribution.mulSub ^ N₂) Y₂ :=
    sub_eq_zero.mp (by rw [← map_sub]; exact hloc₂)
  have hG₂_bound : ∀ s t : ℤ, (Q₂ : ℤ) ≤ s ∨ (P₂ : ℤ) ≤ t → G₂ s t = 0 := by
    intro s t hst; rcases hst with hs | ht
    · rw [hG₂_eq]; exact mulSub_pow_vanish_left hY₂_s N₂ s t hs
    · exact mulSub_pow_vanish_right hX₂_t N₂ s t ht
  have hXY_box : ∀ u v : ℤ, ∃ A₁ B₁ : ℤ,
      ∀ p q : ℤ, u - Q₂ ≤ p → v - P₂ ≤ q → A₁ ≤ p ∨ B₁ ≤ q →
        (X₁ p q = 0 ∧ Y₁ p q = 0) := fun u v ↦ by
    obtain ⟨A, hA⟩ := hX₁_p (v - P₂)
    obtain ⟨B, hB⟩ := hY₁_q (u - Q₂)
    refine ⟨max A Q₁, max P₁ B, fun p q hp₂ hq₂ hpq ↦ ?_⟩
    rcases hpq with hp | hq
    · exact ⟨hA p q hq₂ (le_trans (le_max_left _ _) hp),
        hY₁_p p q (le_trans (le_max_right _ _) hp)⟩
    · exact ⟨hX₁_q p q (le_trans (le_max_left _ _) hq),
        hB p q hp₂ (le_trans (le_max_right _ _) hq)⟩
  have hN₂_step : ((FormalDistribution.mulSub ^ N₂)
      (fun u v : ℤ ↦ ((tensorFieldPure A₁ A₂ a₁ a₂).commutatorDistribution
        (tensorFieldPure A₁ A₂ b₁ b₂) u v) (c₁ ⊗ₜ[R] c₂))) =
      fun u v : ℤ ↦ ∑ᶠ p : ℤ, ∑ᶠ q : ℤ, (X₁ - Y₁) p q ⊗ₜ[R] G₂ (u - 1 - p) (v - 1 - q) := by
    rw [hcomm_split, map_sub,
      mulSub_pow_lift_right X₁ X₂ ⟨P₁, hX₁_q⟩ hX₁_p ⟨P₂, hX₂_t⟩ hX₂_s N₂,
      mulSub_pow_lift_right_alt Y₁ Y₂ ⟨Q₁, hY₁_p⟩ hY₁_q ⟨Q₂, hY₂_s⟩ hY₂_t N₂]
    ext u v; simp only [Pi.sub_apply, ← hG₂_eq]
    obtain ⟨A₁, B₁, hbox⟩ := hXY_box u v
    exact finsum_tmul_tmul_sub_left X₁ Y₁ (fun p q ↦ G₂ (u - 1 - p) (v - 1 - q))
      A₁ B₁ (u - Q₂) (v - P₂)
      (fun p q hout ↦ by
        by_cases hp₂ : u - Q₂ ≤ p
        · by_cases hq₂ : v - P₂ ≤ q
          · exact Or.inl (hbox p q hp₂ hq₂ (by omega)).1
          · exact Or.inr (hG₂_bound _ _ (Or.inr (by omega)))
        · exact Or.inr (hG₂_bound _ _ (Or.inl (by omega))))
      (fun p q hout ↦ by
        by_cases hp₂ : u - Q₂ ≤ p
        · by_cases hq₂ : v - P₂ ≤ q
          · exact Or.inl (hbox p q hp₂ hq₂ (by omega)).2
          · exact Or.inr (hG₂_bound _ _ (Or.inr (by omega)))
        · exact Or.inr (hG₂_bound _ _ (Or.inl (by omega))))
  have hloc₁ : (FormalDistribution.mulSub ^ N₁) (X₁ - Y₁) = 0 := by
    have h := (isLocalOfOrder_iff_mulSub_pow_eq_zero _ _ N₁).mp h₁
    ext p q
    have hpq := LinearMap.congr_fun (congrFun (congrFun h p) q) c₁
    change ((FormalDistribution.mulSub ^ N₁) (X₁ - Y₁)) p q = 0
    simpa only [FormalDistribution.mulSub_pow_apply, VertexOperator.commutatorDistribution_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply, mul_apply_eq_comp,
      Pi.zero_apply, LinearMap.zero_apply, Pi.sub_apply, smul_sub, X₁, Y₁] using hpq
  have hcomp :
      (((FormalDistribution.mulSub ^ (N₁ + N₂))
        ((tensorFieldPure A₁ A₂ a₁ a₂).commutatorDistribution
          (tensorFieldPure A₁ A₂ b₁ b₂))) m n) (c₁ ⊗ₜ[R] c₂) =
      ((FormalDistribution.mulSub ^ N₁)
        ((FormalDistribution.mulSub ^ N₂)
          (fun u v : ℤ ↦ ((tensorFieldPure A₁ A₂ a₁ a₂).commutatorDistribution
            (tensorFieldPure A₁ A₂ b₁ b₂) u v) (c₁ ⊗ₜ[R] c₂)))) m n := by
    rw [pow_add, AddMonoid.End.coe_mul, Function.comp_apply,
      FormalDistribution.mulSub_pow_apply, FormalDistribution.mulSub_pow_apply]
    simp only [FormalDistribution.mulSub_pow_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hcomp, hN₂_step,
    mulSub_pow_lift_left (X₁ - Y₁) G₂ Q₂ P₂ hG₂_bound
      (fun u v ↦ let ⟨A₁, B₁, hbox⟩ := hXY_box u v
        ⟨A₁, B₁, fun p q hp₂ hq₂ hpq ↦ by
          change X₁ p q - Y₁ p q = 0
          rw [(hbox p q hp₂ hq₂ hpq).1, (hbox p q hp₂ hq₂ hpq).2, sub_self]⟩) N₁]
  simp [hloc₁]

/-- **Tensor product of formal vertex algebras**: for `A₁ : FormalVertexAxioms R V₁` and
`A₂ : FormalVertexAxioms R V₂`, equips `V₁ ⊗[R] V₂` with vacuum `|0⟩₁ ⊗ |0⟩₂`, translation
`T₁ ⊗ id + id ⊗ T₂`, and tensor-product state--field correspondence. -/
def tensorProduct (A₁ : FormalVertexAxioms R V₁) (A₂ : FormalVertexAxioms R V₂) :
    FormalVertexAxioms R (V₁ ⊗[R] V₂) where
  field := TensorProduct.lift (tensorFieldBilin A₁ A₂)
  vacuum := A₁.vacuum ⊗ₜ[R] A₂.vacuum
  translation := LinearMap.rTensor V₂ A₁.translation + LinearMap.lTensor V₁ A₂.translation
  translation_vacuum := by
    simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, A₁.translation_vacuum,
      A₂.translation_vacuum]
  ncoeff_field_vacuum n := TensorProduct.ext' fun b₁ b₂ ↦ by
    change ((tensorFieldPure A₁ A₂ A₁.vacuum A₂.vacuum)[[n]]) (b₁ ⊗ₜ[R] b₂) = _
    rw [ncoeff_tensorFieldPure_tmul]
    rw [finsum_eq_single _ (-1) (fun p hp ↦ by
      rw [A₁.ncoeff_field_vacuum_of_ne hp, LinearMap.zero_apply, TensorProduct.zero_tmul])]
    simp only [A₁.ncoeff_neg_one_field_vacuum, one_apply_eq_self,
      show n - 1 - (-1) = n by omega, A₂.ncoeff_field_vacuum]
    split_ifs <;> simp
  ncoeff_field_apply_vacuum_of_nonneg x n hn := by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      change ((tensorFieldPure A₁ A₂ a₁ a₂)[[n]]) (A₁.vacuum ⊗ₜ[R] A₂.vacuum) = 0
      rw [ncoeff_tensorFieldPure_tmul]
      refine finsum_eq_zero_of_forall_eq_zero fun p ↦ ?_
      rcases le_or_gt 0 p with hp | hp
      · rw [A₁.ncoeff_field_apply_vacuum_of_nonneg a₁ p hp, TensorProduct.zero_tmul]
      · rw [A₂.ncoeff_field_apply_vacuum_of_nonneg a₂ (n - 1 - p) (by omega),
          TensorProduct.tmul_zero]
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, hx, hy, add_zero]
  ncoeff_neg_one_field_apply_vacuum x := by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      change ((tensorFieldPure A₁ A₂ a₁ a₂)[[-1]]) (A₁.vacuum ⊗ₜ[R] A₂.vacuum) = a₁ ⊗ₜ[R] a₂
      rw [ncoeff_tensorFieldPure_tmul]
      rw [finsum_eq_single _ (-1) (fun p hp ↦ by
        rcases lt_or_gt_of_ne hp with hlt | hgt
        · rw [A₂.ncoeff_field_apply_vacuum_of_nonneg a₂ (-1 - 1 - p) (by omega),
            TensorProduct.tmul_zero]
        · rw [A₁.ncoeff_field_apply_vacuum_of_nonneg a₁ p (by omega), TensorProduct.zero_tmul])]
      simp [A₁.ncoeff_neg_one_field_apply_vacuum, A₂.ncoeff_neg_one_field_apply_vacuum]
    | add x y hx hy => rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, hx, hy]
  field_translation x := by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
        TensorProduct.lift.tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      refine VertexOperator.ext_ncoeff fun n ↦ TensorProduct.ext' fun b₁ b₂ ↦ ?_
      change ((tensorFieldPure A₁ A₂ (A₁.translation a₁) a₂ +
          tensorFieldPure A₁ A₂ a₁ (A₂.translation a₂))[[n]]) (b₁ ⊗ₜ[R] b₂) =
        (derivative (tensorFieldPure A₁ A₂ a₁ a₂)[[n]]) (b₁ ⊗ₜ[R] b₂)
      rw [map_add, Pi.add_apply, LinearMap.add_apply, ncoeff_derivative, LinearMap.smul_apply,
        ncoeff_tensorFieldPure_tmul, ncoeff_tensorFieldPure_tmul, ncoeff_tensorFieldPure_tmul]
      obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
      obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
      let M₁ : ℤ := (N₁ : ℤ) + 2
      let M₂ : ℤ := n - (N₂ : ℤ) - 2
      have h1 : (∑ᶠ p : ℤ, (((A₁.field (A₁.translation a₁))[[p]]) b₁) ⊗ₜ[R]
            (((A₂.field a₂)[[n - 1 - p]]) b₂)) =
          ∑ᶠ q : ℤ, ((-(q + 1)) • (((A₁.field a₁)[[q]]) b₁)) ⊗ₜ[R]
            (((A₂.field a₂)[[n - 1 - 1 - q]]) b₂) := by
        rw [← finsum_shift_add_one (fun p ↦ (((A₁.field (A₁.translation a₁))[[p]]) b₁) ⊗ₜ[R]
          (((A₂.field a₂)[[n - 1 - p]]) b₂))]
        refine finsum_congr fun q ↦ ?_
        rw [A₁.ncoeff_field_translation, LinearMap.smul_apply, add_sub_cancel_right,
          show n - 1 - (q + 1) = n - 1 - 1 - q by omega]
      rw [h1,
        finsum_tmul_eq_sum _ _ M₁ M₂
          (fun q _ hq ↦ by rw [hN₁ q (by omega), smul_zero])
          (fun q hq ↦ hN₂ _ (by omega)),
        finsum_tmul_eq_sum _ _ M₁ M₂ (fun q _ hq ↦ hN₁ q (by omega))
          (fun q hq ↦ by
            rw [A₂.ncoeff_field_translation, LinearMap.smul_apply, hN₂ _ (by omega), smul_zero]),
        finsum_tmul_eq_sum _ _ M₁ M₂ (fun q _ hq ↦ hN₁ q (by omega))
          (fun q hq ↦ hN₂ _ (by omega)),
        ← Finset.sum_add_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [A₂.ncoeff_field_translation, LinearMap.smul_apply,
        show n - 1 - q - 1 = n - 1 - 1 - q by omega]
      simp only [← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      rw [← add_smul]; congr 1; push_cast; ring
    | add x y hx hy => simp only [map_add, hx, hy]
  lie_translation_ncoeff x n := by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      rw [TensorProduct.lift.tmul]
      refine TensorProduct.ext' fun b₁ b₂ ↦ ?_
      rw [ncoeff_derivative, LinearMap.smul_apply]
      change (⁅LinearMap.rTensor V₂ A₁.translation + LinearMap.lTensor V₁ A₂.translation,
          (tensorFieldPure A₁ A₂ a₁ a₂)[[n]]⁆) (b₁ ⊗ₜ[R] b₂) =
        (-n) • ((tensorFieldPure A₁ A₂ a₁ a₂)[[n - 1]]) (b₁ ⊗ₜ[R] b₂)
      rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
      simp only [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add,
        ncoeff_tensorFieldPure_tmul]
      obtain ⟨N₁, hN₁⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero b₁
      obtain ⟨N₂, hN₂⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero b₂
      obtain ⟨N₁', hN₁'⟩ := (A₁.field a₁).exists_forall_ncoeff_apply_eq_zero (A₁.translation b₁)
      obtain ⟨N₂', hN₂'⟩ := (A₂.field a₂).exists_forall_ncoeff_apply_eq_zero (A₂.translation b₂)
      let M₁ : ℤ := max N₁ N₁' + 2
      let M₂ : ℤ := n - (max N₂ N₂' : ℤ) - 2
      have hsum0 : (∑ᶠ p : ℤ, (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) =
          ∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) :=
        finsum_tmul_eq_sum _ _ M₁ M₂
          (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂ _ (by omega))
      have hB1 : (∑ᶠ p : ℤ, (((A₁.field a₁)[[p]]) (A₁.translation b₁)) ⊗ₜ[R]
            (((A₂.field a₂)[[n - 1 - p]]) b₂)) =
          ∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) (A₁.translation b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) :=
        finsum_tmul_eq_sum _ _ M₁ M₂
          (fun p _ hp ↦ hN₁' p (by omega)) (fun p hp ↦ hN₂ _ (by omega))
      have hB2 : (∑ᶠ p : ℤ, (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R]
            (((A₂.field a₂)[[n - 1 - p]]) (A₂.translation b₂))) =
          ∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) (A₂.translation b₂)) :=
        finsum_tmul_eq_sum _ _ M₁ M₂
          (fun p _ hp ↦ hN₁ p (by omega)) (fun p hp ↦ hN₂' _ (by omega))
      have h_diff1 :
          (∑ p ∈ Finset.Ico M₂ M₁,
            (A₁.translation (((A₁.field a₁)[[p]]) b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) -
          (∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) (A₁.translation b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) =
          ∑ q ∈ Finset.Ico M₂ M₁,
            ((-(q + 1)) • (((A₁.field a₁)[[q]]) b₁)) ⊗ₜ[R]
              (((A₂.field a₂)[[n - 1 - 1 - q]]) b₂) := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∑ p ∈ Finset.Ico M₂ M₁,
            ((A₁.translation (((A₁.field a₁)[[p]]) b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) -
              (((A₁.field a₁)[[p]]) (A₁.translation b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) =
            ∑ p ∈ Finset.Ico M₂ M₁,
              ((-p) • (((A₁.field a₁)[[p - 1]]) b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [← TensorProduct.sub_tmul]
          have hcov := LinearMap.congr_fun (A₁.lie_translation_ncoeff a₁ p) b₁
          rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
            ncoeff_derivative, LinearMap.smul_apply] at hcov
          rw [hcov]
        rw [hterm]
        have hshift :
            ∑ p ∈ Finset.Ico M₂ M₁,
              ((-p) • (((A₁.field a₁)[[p - 1]]) b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) =
            ∑ q ∈ Finset.Ico (M₂ - 1) (M₁ - 1),
              ((-(q + 1)) • (((A₁.field a₁)[[q]]) b₁)) ⊗ₜ[R]
                (((A₂.field a₂)[[n - 1 - 1 - q]]) b₂) := by
          refine Finset.sum_bij' (fun p _ ↦ p - 1) (fun q _ ↦ q + 1)
            (fun p hp ↦ by rw [Finset.mem_Ico] at hp ⊢; omega)
            (fun q hq ↦ by rw [Finset.mem_Ico] at hq ⊢; omega)
            (fun p _ ↦ by omega) (fun q _ ↦ by omega)
            (fun p _ ↦ by rw [sub_add_cancel, show n - 1 - 1 - (p - 1) = n - 1 - p by omega])
        rw [hshift]
        let s := Finset.Ico (M₂ - 1) M₁
        have hs1 : Finset.Ico (M₂ - 1) (M₁ - 1) ⊆ s := Finset.Ico_subset_Ico_right (by omega)
        have hs2 : Finset.Ico M₂ M₁ ⊆ s := Finset.Ico_subset_Ico_left (by omega)
        rw [Finset.sum_subset hs1 (fun q hqs hqnot ↦ by
              rw [Finset.mem_Ico] at hqs hqnot
              rw [hN₁ q (by omega), smul_zero, TensorProduct.zero_tmul]),
          Finset.sum_subset hs2 (fun q hqs hqnot ↦ by
              rw [Finset.mem_Ico] at hqs hqnot
              rw [hN₂ _ (by omega), TensorProduct.tmul_zero])]
      have h_diff2 :
          (∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (A₂.translation (((A₂.field a₂)[[n - 1 - p]]) b₂))) -
          (∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) (A₂.translation b₂))) =
          ∑ q ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[q]]) b₁) ⊗ₜ[R]
              ((-(n - 1 - q)) • (((A₂.field a₂)[[n - 1 - 1 - q]]) b₂)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← TensorProduct.tmul_sub]
        have hcov := LinearMap.congr_fun (A₂.lie_translation_ncoeff a₂ (n - 1 - q)) b₂
        rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
          ncoeff_derivative, LinearMap.smul_apply] at hcov
        rw [hcov, show n - 1 - q - 1 = n - 1 - 1 - q by omega]
      rw [hsum0, map_sum, map_sum,
        show ∑ p ∈ Finset.Ico M₂ M₁,
            (LinearMap.rTensor V₂ A₁.translation)
              ((((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) =
          ∑ p ∈ Finset.Ico M₂ M₁,
            (A₁.translation (((A₁.field a₁)[[p]]) b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) from
          Finset.sum_congr rfl fun p _ ↦ by simp only [LinearMap.rTensor_tmul],
        show ∑ p ∈ Finset.Ico M₂ M₁,
            (LinearMap.lTensor V₁ A₂.translation)
              ((((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) =
          ∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (A₂.translation (((A₂.field a₂)[[n - 1 - p]]) b₂)) from
          Finset.sum_congr rfl fun p _ ↦ by simp only [LinearMap.lTensor_tmul],
        hB1, hB2,
        show (∑ p ∈ Finset.Ico M₂ M₁,
            (A₁.translation (((A₁.field a₁)[[p]]) b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) +
          (∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (A₂.translation (((A₂.field a₂)[[n - 1 - p]]) b₂))) -
          ((∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) (A₁.translation b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) +
          (∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R]
              (((A₂.field a₂)[[n - 1 - p]]) (A₂.translation b₂)))) =
          ((∑ p ∈ Finset.Ico M₂ M₁,
            (A₁.translation (((A₁.field a₁)[[p]]) b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂)) -
          (∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) (A₁.translation b₁)) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂))) +
          ((∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (A₂.translation (((A₂.field a₂)[[n - 1 - p]]) b₂))) -
          (∑ p ∈ Finset.Ico M₂ M₁,
            (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R]
              (((A₂.field a₂)[[n - 1 - p]]) (A₂.translation b₂)))) by abel,
        h_diff1, h_diff2, ← Finset.sum_add_distrib,
        finsum_tmul_eq_sum _ _ M₁ M₂ (fun q _ hq ↦ hN₁ q (by omega))
          (fun q hq ↦ hN₂ _ (by omega)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [← Int.cast_smul_eq_zsmul R, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
      rw [← add_smul]; congr 1; push_cast; ring
    | add x y hx hy =>
      refine LinearMap.ext fun v ↦ ?_
      have hxv := LinearMap.congr_fun hx v
      have hyv := LinearMap.congr_fun hy v
      simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, map_add, Pi.add_apply,
        LinearMap.add_apply] at hxv hyv ⊢
      have heq : ∀ a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ e₁ e₂ : V₁ ⊗[R] V₂,
          a₁ + a₂ - (b₁ + b₂) = e₁ → c₁ + c₂ - (d₁ + d₂) = e₂ →
          a₁ + a₂ + (c₁ + c₂) - (b₁ + d₁ + (b₂ + d₂)) = e₁ + e₂ :=
        fun _ _ _ _ _ _ _ _ _ _ h1 h2 ↦ by rw [← h1, ← h2]; abel
      exact heq _ _ _ _ _ _ _ _ _ _ hxv hyv
  exists_isLocalOfOrder x y := by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₁ b₂ =>
        obtain ⟨N₁, h₁⟩ := A₁.exists_isLocalOfOrder a₁ b₁
        obtain ⟨N₂, h₂⟩ := A₂.exists_isLocalOfOrder a₂ b₂
        exact ⟨N₁ + N₂, tensorFieldPure_isLocalOfOrder A₁ A₂ h₁ h₂⟩
      | add y₁ y₂ hy₁ hy₂ =>
        obtain ⟨N₁, h₁⟩ := hy₁; obtain ⟨N₂, h₂⟩ := hy₂
        refine ⟨max N₁ N₂, ?_⟩
        rw [map_add]
        exact (h₁.mono (le_max_left _ _)).add_right (h₂.mono (le_max_right _ _))
    | add x₁ x₂ hx₁ hx₂ =>
      obtain ⟨N₁, h₁⟩ := hx₁; obtain ⟨N₂, h₂⟩ := hx₂
      refine ⟨max N₁ N₂, ?_⟩
      rw [map_add]
      exact (h₁.mono (le_max_left _ _)).add_left (h₂.mono (le_max_right _ _))

@[simp, grind =] theorem tensorProduct_vacuum (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) :
    (tensorProduct A₁ A₂).vacuum = A₁.vacuum ⊗ₜ[R] A₂.vacuum := by rfl

@[simp, grind =] theorem tensorProduct_translation_tmul (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (v₁ : V₁) (v₂ : V₂) :
    (tensorProduct A₁ A₂).translation (v₁ ⊗ₜ[R] v₂) =
      (A₁.translation v₁) ⊗ₜ[R] v₂ + v₁ ⊗ₜ[R] (A₂.translation v₂) := by
  change (LinearMap.rTensor V₂ A₁.translation + LinearMap.lTensor V₁ A₂.translation)
    (v₁ ⊗ₜ[R] v₂) = _
  simp [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]

/-- Mode evaluation of `VertexAlgebra.tensorProduct A₁ A₂` on pure tensors. -/
theorem ncoeff_tensorProduct_field_tmul (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₁ : V₁) (a₂ : V₂) (n : ℤ) (b₁ : V₁) (b₂ : V₂) :
    (((tensorProduct A₁ A₂).field (a₁ ⊗ₜ[R] a₂))[[n]]) (b₁ ⊗ₜ[R] b₂) =
      ∑ᶠ p : ℤ, (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) :=
  ncoeff_tensorFieldPure_tmul A₁ A₂ a₁ a₂ n b₁ b₂

/-- Finite-interval truncation of `ncoeff_tensorProduct_field_tmul` given upper cutoffs `M₁` and
`N₂` on the two tensor factors. -/
theorem ncoeff_tensorProduct_field_tmul_eq_sum (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₁ : V₁) (a₂ : V₂) (n : ℤ) (b₁ : V₁) (b₂ : V₂)
    {M₁ N₂ : ℤ} (h₁ : ∀ p : ℤ, M₁ ≤ p → ((A₁.field a₁)[[p]]) b₁ = 0)
    (h₂ : ∀ q : ℤ, N₂ ≤ q → ((A₂.field a₂)[[q]]) b₂ = 0) :
    (((tensorProduct A₁ A₂).field (a₁ ⊗ₜ[R] a₂))[[n]]) (b₁ ⊗ₜ[R] b₂) =
      ∑ p ∈ Finset.Ico (n - N₂) M₁,
        (((A₁.field a₁)[[p]]) b₁) ⊗ₜ[R] (((A₂.field a₂)[[n - 1 - p]]) b₂) := by
  rw [ncoeff_tensorProduct_field_tmul]
  exact finsum_tmul_eq_sum _ _ M₁ (n - N₂) (fun p _ hp ↦ h₁ p hp)
    (fun p hp ↦ h₂ (n - 1 - p) (by omega))

/-- Mode evaluation on `a₁ ⊗ |0⟩₂`: acts purely in the first tensor factor. -/
@[simp] theorem ncoeff_tensorProduct_field_tmul_vacuum_right (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₁ : V₁) (n : ℤ) (b₁ : V₁) (b₂ : V₂) :
    (((tensorProduct A₁ A₂).field (a₁ ⊗ₜ[R] A₂.vacuum))[[n]]) (b₁ ⊗ₜ[R] b₂) =
      (((A₁.field a₁)[[n]]) b₁) ⊗ₜ[R] b₂ := by
  rw [ncoeff_tensorProduct_field_tmul, finsum_eq_single _ n (fun p hp ↦ by
    rw [A₂.ncoeff_field_vacuum_of_ne (by omega), LinearMap.zero_apply, TensorProduct.tmul_zero])]
  simp [A₂.ncoeff_neg_one_field_vacuum]

/-- Mode evaluation on `|0⟩₁ ⊗ a₂`: acts purely in the second tensor factor. -/
@[simp] theorem ncoeff_tensorProduct_field_tmul_vacuum_left (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) (a₂ : V₂) (n : ℤ) (b₁ : V₁) (b₂ : V₂) :
    (((tensorProduct A₁ A₂).field (A₁.vacuum ⊗ₜ[R] a₂))[[n]]) (b₁ ⊗ₜ[R] b₂) =
      b₁ ⊗ₜ[R] (((A₂.field a₂)[[n]]) b₂) := by
  rw [ncoeff_tensorProduct_field_tmul, finsum_eq_single _ (-1) (fun p hp ↦ by
    rw [A₁.ncoeff_field_vacuum_of_ne hp, LinearMap.zero_apply, TensorProduct.zero_tmul])]
  simp [A₁.ncoeff_neg_one_field_vacuum, show n - 1 - (-1) = n by omega]

/-- Mutual locality order `N₁ + N₂` on pure tensors in `VertexAlgebra.tensorProduct A₁ A₂`. -/
theorem isLocalOfOrder_tensorProduct_field_tmul (A₁ : FormalVertexAxioms R V₁)
    (A₂ : FormalVertexAxioms R V₂) {a₁ b₁ : V₁} {a₂ b₂ : V₂} {N₁ N₂ : ℕ}
    (h₁ : (A₁.field a₁).IsLocalOfOrder (A₁.field b₁) N₁)
    (h₂ : (A₂.field a₂).IsLocalOfOrder (A₂.field b₂) N₂) :
    ((tensorProduct A₁ A₂).field (a₁ ⊗ₜ[R] a₂)).IsLocalOfOrder
      ((tensorProduct A₁ A₂).field (b₁ ⊗ₜ[R] b₂)) (N₁ + N₂) :=
  tensorFieldPure_isLocalOfOrder A₁ A₂ h₁ h₂

/-- Non-vacuity witness: the tensor product of `(ℚ, 0)` with itself has nonzero vacuum
`1 ⊗ₜ 1 ≠ 0` and nontrivial underlying space. -/
theorem tensorProduct_vacuum_ne_zero :
    let A := (0 : Derivation ℚ ℚ ℚ).formalVertexAxioms
    (tensorProduct A A).vacuum ≠ 0 ∧ Nontrivial (ℚ ⊗[ℚ] ℚ) := by
  intro A
  have h1 : (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) ≠ 0 := by
    intro h0
    have hev := congrArg (TensorProduct.lift (LinearMap.mul ℚ ℚ)) h0
    simp at hev
  change A.vacuum ⊗ₜ[ℚ] A.vacuum ≠ 0 ∧ Nontrivial (ℚ ⊗[ℚ] ℚ)
  rw [Derivation.formalVertexAxioms_vacuum]
  exact ⟨h1, ⟨⟨_, 0, h1⟩⟩⟩

end TensorProductVertex

end VertexAlgebra

namespace TauCeti.FormalVertexAxioms

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (tensorProduct tensorProduct_vacuum tensorProduct_translation_tmul
  ncoeff_tensorProduct_field_tmul ncoeff_tensorProduct_field_tmul_eq_sum
  ncoeff_tensorProduct_field_tmul_vacuum_right ncoeff_tensorProduct_field_tmul_vacuum_left
  isLocalOfOrder_tensorProduct_field_tmul tensorProduct_vacuum_ne_zero)

end TauCeti.FormalVertexAxioms
