module

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import PaperLib.AlgebraicGeometry.Variety.BorelOrbit
import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
import PaperLib.LinearAlgebra.PiTensorProduct.Submultiplicativity
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tensor Restriction, Subrank, Generic Subrank, and Zariski Irreducibility

Strassen's tensor restriction preorder, diagonal unit tensors, slot flattening, tensor subrank,
coordinate subrank loci, generic subrank, and the Derksen--Makam--Zuiddam (DMZ) support-space
parameterization and Zariski irreducibility for indexed tensor products `⨂[R] i, M i`.

## Main declarations

- Restriction: `PiTensorProduct.RestrictsTo`, `restrictsTo_def`, `restrictsTo_iff`,
  `RestrictsTo.refl`, `RestrictsTo.trans`, `RestrictsTo.map_left`, `diagTensor`, `diagTensor_def`,
  `diagTensor_zero`, `piFunEquiv_diagTensor_apply`, `diagTensor_ne_zero`, `HasSubrankAtLeast`,
  `hasSubrankAtLeast_def`, `hasSubrankAtLeast_iff`, `hasSubrankAtLeast_zero`,
  `HasSubrankAtLeast.mono_nat`, `HasSubrankAtLeast.of_restrictsTo`,
  `not_hasSubrankAtLeast_zero_of_pos`.
- Flattening & subrank: `flattening`, `flattening_def`, `flattening_tprod`, `flattening_map`,
  `flattening_diagTensor`, `HasSubrankAtLeast.le_finrank`, `subrank`, `subrank_def`,
  `bddAbove_hasSubrankAtLeast`, `le_subrank_iff`, `subrank_le_finrank`, `subrank_zero`,
  `subrank_eq_zero_iff`, `subrank_mono_of_restrictsTo`, `subrank_map_linearEquiv`,
  `subrank_diagTensor`.
- Generic subrank: `coordSubrank`, `coordSubrank_def`, `coordSubrank_zero`,
  `coordSubrank_eq_zero_iff`, `coordSubrank_le_dim`, `coordSubrankLocus`, `coordSubrankLocus_def`,
  `mem_coordSubrankLocus_iff`, `coordSubrankLocus_zero`, `coordSubrankLocus_antitone`,
  `coordSubrankLocus_eq_empty_of_lt`, `genericSubrank`, `genericSubrank_def`,
  `bddAbove_dense_coordSubrankLocus`, `genericSubrank_le_dim`, `le_genericSubrank_iff`,
  `dense_affineZariski_preimage_of_surjective`, `genericSubrank_mono_of_le`.
- DMZ & witnesses: `subrankSupportSpace`, `subrankSupportSpace_def`, `mem_subrankSupportSpace_iff`,
  `glPiAction`, `glPiAction_def`, `glPiAction_apply`, `glPiAction_one`, `glPiAction_mul`,
  `coordSubrank_glPiAction`, `mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace`,
  `isIrreducible_affineZariski_coordSubrankLocus`, `dense_affineZariski_coordSubrankLocus_iff`,
  `subrank_diagTensor_finThree_two_rat`, `subrank_zero_finThree_finTwo_rat`,
  `coordSubrankLocus_finThree_two_three_empty_rat`,
  `exists_nontrivial_restrictsTo_and_not_restrictsTo_rat`,
  `exists_nontrivial_subrankSupportSpace_and_not_rat`.

## References

* Paweł Pielasa, Matouš Šafránek, Anatoli Shatsila, *Exact values of generic subrank*,
  arXiv:2408.07550 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace PiTensorProduct

/-! ### Tensor restriction, diagonal unit tensors, and `HasSubrankAtLeast` -/

section Restriction

variable (R : Type*) [CommSemiring R] {ι : Type*}
variable {M N P M₁ M₂ M₃ : ι → Type*}
variable [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
variable [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
variable [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
variable [∀ i, AddCommMonoid (M₁ i)] [∀ i, Module R (M₁ i)]
variable [∀ i, AddCommMonoid (M₂ i)] [∀ i, Module R (M₂ i)]
variable [∀ i, AddCommMonoid (M₃ i)] [∀ i, Module R (M₃ i)]

/-- Tensor restriction preorder: `T'` restricts from `T` via factorwise `R`-linear maps. -/
def RestrictsTo (T' : ⨂[R] i, M i) (T : ⨂[R] i, N i) : Prop :=
  ∃ φ : ∀ i, N i →ₗ[R] M i, PiTensorProduct.map φ T = T'

/-- Unfolding identity for `PiTensorProduct.RestrictsTo`. -/
theorem restrictsTo_def (T' : ⨂[R] i, M i) (T : ⨂[R] i, N i) :
    RestrictsTo R T' T = ∃ φ : ∀ i, N i →ₗ[R] M i, PiTensorProduct.map φ T = T' := rfl

variable {R}

@[simp, grind =] theorem restrictsTo_iff {T' : ⨂[R] i, M i} {T : ⨂[R] i, N i} :
    RestrictsTo R T' T ↔ ∃ φ : ∀ i, N i →ₗ[R] M i, PiTensorProduct.map φ T = T' := Iff.rfl

/-- Reflexivity of `PiTensorProduct.RestrictsTo`. -/
theorem RestrictsTo.refl (T : ⨂[R] i, M i) : RestrictsTo R T T := ⟨fun _ ↦ LinearMap.id, by simp⟩

/-- Transitivity of `PiTensorProduct.RestrictsTo`. -/
theorem RestrictsTo.trans {T₁ : ⨂[R] i, M₁ i} {T₂ : ⨂[R] i, M₂ i} {T₃ : ⨂[R] i, M₃ i}
    (h₁₂ : RestrictsTo R T₁ T₂) (h₂₃ : RestrictsTo R T₂ T₃) : RestrictsTo R T₁ T₃ := by
  rcases h₁₂ with ⟨φ, rfl⟩; rcases h₂₃ with ⟨ψ, rfl⟩
  exact ⟨fun i ↦ (φ i).comp (ψ i), by rw [← LinearMap.comp_apply, ← map_comp]⟩

/-- Applying factorwise `R`-linear maps `ψ` on the left preserves `PiTensorProduct.RestrictsTo`. -/
theorem RestrictsTo.map_left {T' : ⨂[R] i, M i} {T : ⨂[R] i, N i}
    (h : RestrictsTo R T' T) (ψ : ∀ i, M i →ₗ[R] P i) :
    RestrictsTo R (PiTensorProduct.map ψ T') T := RestrictsTo.trans ⟨ψ, rfl⟩ h

variable (R ι)

/-- The `s`-dimensional diagonal unit tensor `∑ j : Fin s, ⨂ₜ[R] _ : ι, Pi.single j 1`. -/
def diagTensor (s : ℕ) : ⨂[R] _ : ι, (Fin s → R) :=
  ∑ j : Fin s, ⨂ₜ[R] _ : ι, Pi.single j (1 : R)

/-- Unfolding identity for `PiTensorProduct.diagTensor`. -/
theorem diagTensor_def (s : ℕ) :
    diagTensor R ι s = ∑ j : Fin s, ⨂ₜ[R] _ : ι, Pi.single j (1 : R) := rfl

@[simp, grind =] theorem diagTensor_zero : diagTensor R ι 0 = 0 := by simp [diagTensor]

@[simp, grind =] theorem piFunEquiv_diagTensor_apply [Fintype ι] [Nonempty ι] (s : ℕ)
    (x : ι → Fin s) : piFunEquiv (R := R) (fun _ : ι ↦ Fin s) (diagTensor R ι s) x =
      if ∃ a : Fin s, x = fun _ ↦ a then 1 else 0 := by
  classical
  simp only [diagTensor, map_sum, Finset.sum_apply, piFunEquiv_tprod_apply]
  split_ifs with hdiag
  · obtain ⟨a, rfl⟩ := hdiag; rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Pi.single_eq_of_ne hja.symm 1)
    · intro ha; exact (ha (Finset.mem_univ a)).elim
  · refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun hx ↦ hdiag ⟨j, hx⟩ : x ≠ fun _ ↦ j)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Pi.single_eq_of_ne hi 1)

/-- Over `[Nontrivial R] [Finite ι] [Nonempty ι]`, `diagTensor R ι s ≠ 0` whenever `0 < s`. -/
theorem diagTensor_ne_zero [Nontrivial R] [Finite ι] [Nonempty ι] {s : ℕ} (hs : 0 < s) :
    diagTensor R ι s ≠ 0 := by
  cases nonempty_fintype ι; intro h0
  have hval := congrFun (congrArg (piFunEquiv (R := R) (fun _ : ι ↦ Fin s)) h0)
    (fun _ : ι ↦ (⟨0, hs⟩ : Fin s))
  have hex : ∃ a : Fin s, (fun _ : ι ↦ (⟨0, hs⟩ : Fin s)) = fun _ ↦ a := ⟨⟨0, hs⟩, rfl⟩
  simp only [piFunEquiv_diagTensor_apply, hex, ↓reduceIte, map_zero, Pi.zero_apply] at hval
  exact one_ne_zero hval

variable {ι}

/-- `HasSubrankAtLeast R T s` asserts that `diagTensor R ι s` restricts from `T`. -/
def HasSubrankAtLeast (T : ⨂[R] i, M i) (s : ℕ) : Prop := RestrictsTo R (diagTensor R ι s) T

/-- Unfolding identity for `PiTensorProduct.HasSubrankAtLeast`. -/
theorem hasSubrankAtLeast_def (T : ⨂[R] i, M i) (s : ℕ) :
    HasSubrankAtLeast R T s = RestrictsTo R (diagTensor R ι s) T := rfl

variable {R}

@[grind =] theorem hasSubrankAtLeast_iff {T : ⨂[R] i, M i} {s : ℕ} : HasSubrankAtLeast R T s ↔
    ∃ φ : ∀ i, M i →ₗ[R] (Fin s → R), PiTensorProduct.map φ T = diagTensor R ι s := Iff.rfl

@[simp] theorem hasSubrankAtLeast_zero [Nonempty ι] (T : ⨂[R] i, M i) :
    HasSubrankAtLeast R T 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›; refine ⟨fun _ ↦ 0, ?_⟩; rw [diagTensor_zero]
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r x => rw [map_smul, map_tprod, (tprod R).map_coord_zero i₀ rfl, smul_zero]
  | add a b ha hb => rw [map_add, ha, hb, add_zero]

/-- Downward monotonicity of `PiTensorProduct.HasSubrankAtLeast` in `s` over `[Nonempty ι]`. -/
theorem HasSubrankAtLeast.mono_nat [Nonempty ι] {T : ⨂[R] i, M i} {r s : ℕ} (hrs : r ≤ s)
    (hT : HasSubrankAtLeast R T s) : HasSubrankAtLeast R T r := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let proj : (Fin s → R) →ₗ[R] (Fin r → R) :=
    ⟨⟨fun v j ↦ v (Fin.castLE hrs j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hdiag : PiTensorProduct.map (fun _ : ι ↦ proj) (diagTensor R ι s) = diagTensor R ι r := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hrs; rw [diagTensor, map_sum, Fin.sum_univ_add]
    have h1 : (∑ j : Fin r, PiTensorProduct.map (fun _ : ι ↦ proj)
        (⨂ₜ[R] _ : ι, Pi.single (Fin.castAdd k j) 1)) =
        ∑ j : Fin r, ⨂ₜ[R] _ : ι, Pi.single j (1 : R) := Finset.sum_congr rfl fun j _ ↦ by
      rw [map_tprod]; congr 1; ext _ b; simp [proj, Pi.single_apply, Fin.ext_iff]
    have h2 : (∑ j : Fin k, PiTensorProduct.map (fun _ : ι ↦ proj)
        (⨂ₜ[R] _ : ι, Pi.single (Fin.natAdd r j) 1)) = 0 := Finset.sum_eq_zero fun j _ ↦ by
      rw [map_tprod, show proj (Pi.single (Fin.natAdd r j) (1 : R)) = 0 by
        ext b; simp [proj, Fin.ext_iff, show (b : ℕ) ≠ r + j.val by omega],
        (tprod R).map_coord_zero i₀ rfl]
    rw [h1, h2, add_zero]; rfl
  rw [hasSubrankAtLeast_def, ← hdiag]; exact hT.map_left (fun _ ↦ proj)

/-- `HasSubrankAtLeast` is preserved upward along tensor restriction `RestrictsTo`. -/
theorem HasSubrankAtLeast.of_restrictsTo {T' : ⨂[R] i, M i} {T : ⨂[R] i, N i} {s : ℕ}
    (hres : RestrictsTo R T' T) (hT' : HasSubrankAtLeast R T' s) : HasSubrankAtLeast R T s :=
  hT'.trans hres

/-- Over `[Nontrivial R] [Finite ι] [Nonempty ι]`, `0` has no positive subrank. -/
theorem not_hasSubrankAtLeast_zero_of_pos [Nontrivial R] [Finite ι] [Nonempty ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {s : ℕ} (hs : 0 < s) :
    ¬ HasSubrankAtLeast R (0 : ⨂[R] i, M i) s := by
  rintro ⟨φ, hφ⟩; rw [map_zero] at hφ; exact diagTensor_ne_zero R ι hs hφ.symm

end Restriction

/-! ### Slot flattening and upper bounds -/

section Flattening

variable (R : Type*) [CommSemiring R] {ι : Type*} [DecidableEq ι]
variable (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- The `i₀`-th slot flattening of `T : ⨂[R] i, M i`, mapping
`Module.Dual R (⨂[R] i : ({i₀}ᶜ : Set ι), M i)` into `M i₀`. -/
noncomputable def flattening (i₀ : ι) :
    (⨂[R] i, M i) →ₗ[R] Module.Dual R (⨂[R] i : ({i₀}ᶜ : Set ι), M i) →ₗ[R] M i₀ :=
  (TensorProduct.lift
    ⟨⟨fun m ↦ ⟨⟨fun b ↦ ⟨⟨fun ψ ↦ ψ b • m, fun _ _ ↦ (by simp [add_smul])⟩,
      fun _ _ ↦ (by simp [mul_smul])⟩, fun _ _ ↦ (by ext _; simp [add_smul])⟩,
      fun _ _ ↦ (by ext _; simp [smul_smul])⟩, fun _ _ ↦ (by ext _ _; simp [smul_add])⟩,
      fun _ _ ↦ (by ext _ _; simp [smul_smul, mul_comm])⟩).comp
    (singleSlotInsertEquiv R M i₀).symm.toLinearMap

/-- Unfolding identity for `PiTensorProduct.flattening`. -/
theorem flattening_def (i₀ : ι) : flattening R M i₀ = (TensorProduct.lift
    ⟨⟨fun m ↦ ⟨⟨fun b ↦ ⟨⟨fun ψ ↦ ψ b • m, fun _ _ ↦ (by simp [add_smul])⟩,
      fun _ _ ↦ (by simp [mul_smul])⟩, fun _ _ ↦ (by ext _; simp [add_smul])⟩,
      fun _ _ ↦ (by ext _; simp [smul_smul])⟩, fun _ _ ↦ (by ext _ _; simp [smul_add])⟩,
      fun _ _ ↦ (by ext _ _; simp [smul_smul, mul_comm])⟩).comp
    (singleSlotInsertEquiv R M i₀).symm.toLinearMap := rfl

variable {R M}

@[simp, grind =] theorem flattening_tprod (i₀ : ι) (x : ∀ i, M i)
    (ψ : Module.Dual R (⨂[R] i : ({i₀}ᶜ : Set ι), M i)) :
    flattening R M i₀ (⨂ₜ[R] i, x i) ψ = ψ (⨂ₜ[R] i : ({i₀}ᶜ : Set ι), x i) • x i₀ := by
  simp [flattening]

/-- Naturality of `PiTensorProduct.flattening` under factorwise `R`-linear maps. -/
theorem flattening_map {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (φ : ∀ i, M i →ₗ[R] N i) (i₀ : ι) (T : ⨂[R] i, M i)
    (ψ : Module.Dual R (⨂[R] i : ({i₀}ᶜ : Set ι), N i)) :
    flattening R N i₀ (PiTensorProduct.map φ T) ψ =
      φ i₀ (flattening R M i₀ T (ψ.comp (PiTensorProduct.map fun i : ({i₀}ᶜ : Set ι) ↦ φ i))) := by
  induction T using PiTensorProduct.induction_on with
  | smul_tprod r x => simp [map_smul]
  | add a b ha hb => simp [ha, hb]

/-- Evaluation of `flattening` on `diagTensor R ι s` recovers `Pi.single k 1` when
`2 ≤ Fintype.card ι`. -/
theorem flattening_diagTensor [Fintype ι] (hι : 2 ≤ Fintype.card ι) (i₀ : ι) (s : ℕ) (k : Fin s) :
    flattening R (fun _ ↦ Fin s → R) i₀ (diagTensor R ι s)
      (dualDistrib (⨂ₜ[R] _ : ({i₀}ᶜ : Set ι), LinearMap.proj k)) = Pi.single k (1 : R) := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i₁, hi₁⟩ := exists_ne i₀; have : Nonempty ({i₀}ᶜ : Set ι) := ⟨⟨i₁, hi₁⟩⟩
  simp only [diagTensor, map_sum, LinearMap.sum_apply, flattening_tprod, dualDistrib_apply,
    LinearMap.proj_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have h0 : (Pi.single j (1 : R) : Fin s → R) k = 0 := Pi.single_eq_of_ne hjk.symm 1
    rw [Finset.prod_const, Finset.card_univ, h0, zero_pow Fintype.card_ne_zero, zero_smul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

end Flattening

section Bounds

private lemma linearIndependent_flattening_of_hasSubrankAtLeast {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) (i₀ : ι) {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] {T : ⨂[K] i, M i} {s : ℕ}
    (φ : ∀ i, M i →ₗ[K] (Fin s → K)) (hφ : PiTensorProduct.map φ T = diagTensor K ι s) :
    LinearIndependent K (fun k : Fin s ↦ flattening K M i₀ T
      ((dualDistrib (⨂ₜ[K] _ : ({i₀}ᶜ : Set ι), LinearMap.proj k)).comp
        (PiTensorProduct.map fun i : ({i₀}ᶜ : Set ι) ↦ φ i))) := by
  have hcomp : φ i₀ ∘ (fun k : Fin s ↦ flattening K M i₀ T
      ((dualDistrib (⨂ₜ[K] _ : ({i₀}ᶜ : Set ι), LinearMap.proj k)).comp
        (PiTensorProduct.map fun i : ({i₀}ᶜ : Set ι) ↦ φ i))) = ⇑(Pi.basisFun K (Fin s)) :=
    funext fun k ↦ by
      rw [Function.comp_apply, ← flattening_map φ i₀ T _, hφ, flattening_diagTensor hι i₀ s k,
        Pi.basisFun_apply]
  have hb := (Pi.basisFun K (Fin s)).linearIndependent; rw [← hcomp] at hb; exact hb.of_comp

private lemma hasSubrankAtLeast_le_of_hasTensorRankAtMost {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    {T : ⨂[K] i, M i} {s r : ℕ} (hT : HasSubrankAtLeast K T s) (hr : HasTensorRankAtMost K M r T) :
    s ≤ r := by
  classical
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  rcases hT with ⟨φ, hφ⟩; rcases hr with ⟨f, rfl⟩
  let W : Submodule K (M i₀) := Submodule.span K (Set.range fun a : Fin r ↦ f a i₀)
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  let ψ : Fin s → Module.Dual K (⨂[K] i : ({i₀}ᶜ : Set ι), M i) := fun k ↦
    (dualDistrib (⨂ₜ[K] _ : ({i₀}ᶜ : Set ι), LinearMap.proj k)).comp
      (PiTensorProduct.map fun i : ({i₀}ᶜ : Set ι) ↦ φ i)
  have hv_mem (k : Fin s) : flattening K M i₀ (∑ a : Fin r, ⨂ₜ[K] i, f a i) (ψ k) ∈ W := by
    simp only [map_sum, LinearMap.sum_apply, flattening_tprod]
    exact Submodule.sum_mem W fun a _ ↦ W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩)
  have hlin := linearIndependent_flattening_of_hasSubrankAtLeast hι i₀ φ hφ
  rw [show (fun k ↦ flattening K M i₀ _ (ψ k)) = W.subtype ∘ (fun k ↦ ⟨_, hv_mem k⟩) from rfl]
    at hlin
  exact (by simpa [Fintype.card_fin] using hlin.of_comp.fintype_card_le_finrank :
    s ≤ Module.finrank K W).trans ((finrank_range_le_card (fun a : Fin r ↦ f a i₀)).trans (by simp))

/-- Over a field `K` and finite `ι` with `2 ≤ Fintype.card ι`, if `HasSubrankAtLeast K T s`
and `FiniteDimensional K (M i₀)`, then `s ≤ Module.finrank K (M i₀)`. -/
theorem HasSubrankAtLeast.le_finrank {K ι : Type*} [Field K] [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
    (i₀ : ι) [FiniteDimensional K (M i₀)] (hι : 2 ≤ Fintype.card ι)
    {T : ⨂[K] i, M i} {s : ℕ} (hT : HasSubrankAtLeast K T s) :
    s ≤ Module.finrank K (M i₀) := by
  classical
  rcases hT with ⟨φ, hφ⟩
  simpa [Fintype.card_fin] using
    (linearIndependent_flattening_of_hasSubrankAtLeast hι i₀ φ hφ).fintype_card_le_finrank

end Bounds

/-! ### Tensor subrank -/

section Subrank

variable (R : Type*) [CommSemiring R] {ι : Type*}

/-- The tensor subrank of `T : ⨂[R] i, M i`, defined as `sSup {s : ℕ | HasSubrankAtLeast R T s}`. -/
noncomputable def subrank {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (T : ⨂[R] i, M i) : ℕ := sSup {s : ℕ | HasSubrankAtLeast R T s}

/-- Unfolding identity for `PiTensorProduct.subrank`. -/
theorem subrank_def {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (T : ⨂[R] i, M i) : subrank R T = sSup {s : ℕ | HasSubrankAtLeast R T s} := rfl

variable {R} {K : Type*} [Field K] {M N : ι → Type*}
variable [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)]
variable [∀ i, AddCommGroup (N i)] [∀ i, Module K (N i)]

/-- Over a field `K` and `2 ≤ Fintype.card ι`, `{s | HasSubrankAtLeast K T s}` is `BddAbove`. -/
theorem bddAbove_hasSubrankAtLeast [Fintype ι] (hι : 2 ≤ Fintype.card ι) (T : ⨂[K] i, M i) :
    BddAbove {s : ℕ | HasSubrankAtLeast K T s} := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r, hr⟩ := exists_hasTensorRankAtMost (R := K) T
  exact ⟨r, fun _ hs ↦ hasSubrankAtLeast_le_of_hasTensorRankAtMost hι hs hr⟩

/-- Over a field `K` and `2 ≤ Fintype.card ι`, `s ≤ subrank K T ↔ HasSubrankAtLeast K T s`. -/
theorem le_subrank_iff [Fintype ι] (hι : 2 ≤ Fintype.card ι) {T : ⨂[K] i, M i} {s : ℕ} :
    s ≤ subrank K T ↔ HasSubrankAtLeast K T s := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact ⟨fun h ↦ (Nat.sSup_mem ⟨0, hasSubrankAtLeast_zero T⟩
      (bddAbove_hasSubrankAtLeast hι T)).mono_nat h,
    fun h ↦ le_csSup (bddAbove_hasSubrankAtLeast hι T) h⟩

/-- Over a field `K` and `2 ≤ Fintype.card ι`, `subrank K T ≤ Module.finrank K (M i₀)`. -/
theorem subrank_le_finrank [Fintype ι] (i₀ : ι) [FiniteDimensional K (M i₀)]
    (hι : 2 ≤ Fintype.card ι) (T : ⨂[K] i, M i) : subrank K T ≤ Module.finrank K (M i₀) :=
  ((le_subrank_iff hι).mp le_rfl).le_finrank i₀ hι

@[simp] theorem subrank_zero [Fintype ι] (hι : 2 ≤ Fintype.card ι) :
    subrank K (0 : ⨂[K] i, M i) = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega); by_contra h0
  exact not_hasSubrankAtLeast_zero_of_pos Nat.one_pos
    ((le_subrank_iff hι).mp (Nat.one_le_iff_ne_zero.mpr h0))

/-- Over a field `K` and `2 ≤ Fintype.card ι`, `subrank K T = 0 ↔ T = 0`. -/
@[simp] theorem subrank_eq_zero_iff [Fintype ι] (hι : 2 ≤ Fintype.card ι) {T : ⨂[K] i, M i} :
    subrank K T = 0 ↔ T = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega); obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨fun h0 ↦ ?_, fun hT ↦ hT ▸ subrank_zero hι⟩; by_contra hT0
  obtain ⟨U, hFG, T', hT'⟩ := exists_fg_submodule_mapIncl_eq T
  have hT'0 : T' ≠ 0 := fun hz ↦ hT0 (by rw [← hT', hz, map_zero])
  have hfin : ∀ i, FiniteDimensional K (U i) := fun i ↦ Module.Finite.iff_fg.mpr (hFG i)
  classical
  let b : ∀ i, Module.Basis (Fin (Module.finrank K (U i))) K (U i) :=
    fun i ↦ Module.finBasis K (U i)
  let B := Basis.piTensorProduct b
  obtain ⟨p, hp⟩ : ∃ p, B.repr T' p ≠ 0 := by
    by_contra hall; push Not at hall
    exact hT'0 (B.repr.injective (Finsupp.ext fun p ↦ by simpa using hall p))
  let α' : ∀ i, Module.Dual K (U i) := fun i ↦ (b i).coord (p i)
  have hpair' : dualDistrib (⨂ₜ[K] i, α' i) T' = B.repr T' p := by
    conv_lhs => rw [← B.sum_repr T', map_sum]
    simp only [map_smul, smul_eq_mul, B, Basis.piTensorProduct_apply, dualDistrib_apply]
    rw [Finset.sum_eq_single p]
    · simp [α']
    · intro q _ hqp; obtain ⟨i, hi⟩ := Function.ne_iff.mp hqp
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [α', hi]), mul_zero]
    · intro hp_not; exact (hp_not (Finset.mem_univ p)).elim
  choose π hπ using fun i ↦ (U i).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hπ_app (i : ι) (v : U i) : π i (v : M i) = v := LinearMap.congr_fun (hπ i) v
  let α₀ : ∀ i, Module.Dual K (M i) := fun i ↦ (α' i).comp (π i)
  have hc_eq (S : ⨂[K] i, U i) :
      dualDistrib (⨂ₜ[K] i, α₀ i) (mapIncl U S) = dualDistrib (⨂ₜ[K] i, α' i) S := by
    rw [mapIncl]; induction S using PiTensorProduct.induction_on with
    | smul_tprod r x => simp [dualDistrib_apply, smul_eq_mul, α₀, hπ_app]
    | add x y hx hy => simp [hx, hy]
  let c : K := dualDistrib (⨂ₜ[K] i, α₀ i) T
  have hc_ne : c ≠ 0 :=
    (by dsimp [c]; rw [← hT', hc_eq T'] : c = dualDistrib _ T') ▸ hpair'.symm ▸ hp
  let φ : ∀ i, M i →ₗ[K] (Fin 1 → K) := fun i ↦
    ⟨⟨fun v _ ↦ (if i = i₀ then c⁻¹ else 1) * α₀ i v, fun _ _ ↦ by ext _; simp [mul_add]⟩,
      fun _ _ ↦ by ext _; simp [smul_eq_mul, mul_left_comm]⟩
  have hmap : PiTensorProduct.map φ T = diagTensor K ι 1 := by
    apply (piFunEquiv (R := K) (fun _ : ι ↦ Fin 1)).injective; ext x
    have hx : x = fun _ ↦ 0 := funext fun _ ↦ Subsingleton.elim _ _
    have hex : ∃ a : Fin 1, (fun _ : ι ↦ (0 : Fin 1)) = fun _ ↦ a := ⟨0, rfl⟩
    rw [hx, piFunEquiv_diagTensor_apply]; simp only [hex, ↓reduceIte]
    have hev (S : ⨂[K] i, M i) : piFunEquiv (R := K) (fun _ : ι ↦ Fin 1)
        (PiTensorProduct.map φ S) (fun _ ↦ 0) = c⁻¹ * dualDistrib (⨂ₜ[K] i, α₀ i) S := by
      induction S using PiTensorProduct.induction_on with
      | smul_tprod r m =>
        simp only [map_smul, map_tprod, Pi.smul_apply, piFunEquiv_tprod_apply, dualDistrib_apply,
          smul_eq_mul, φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      | add a b ha hb => simp [map_add, ha, hb, mul_add]
    rw [hev T, inv_mul_cancel₀ hc_ne]
  have h1 : 1 ≤ subrank K T := (le_subrank_iff hι).mpr ⟨φ, hmap⟩; omega

/-- Monotonicity of `PiTensorProduct.subrank` under `PiTensorProduct.RestrictsTo`. -/
theorem subrank_mono_of_restrictsTo [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {T' : ⨂[K] i, M i} {T : ⨂[K] i, N i} (h : RestrictsTo K T' T) : subrank K T' ≤ subrank K T := by
  rw [le_subrank_iff hι]; exact ((le_subrank_iff hι).mp le_rfl).of_restrictsTo h

/-- Invariance of `PiTensorProduct.subrank` under factorwise `K`-linear equivalences. -/
theorem subrank_map_linearEquiv [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (e : ∀ i, M i ≃ₗ[K] N i) (T : ⨂[K] i, M i) :
    subrank K (PiTensorProduct.map (fun i ↦ (e i).toLinearMap) T) = subrank K T := by
  refine le_antisymm (subrank_mono_of_restrictsTo hι ⟨fun i ↦ (e i).toLinearMap, rfl⟩)
    (subrank_mono_of_restrictsTo hι ⟨fun i ↦ (e i).symm.toLinearMap, ?_⟩)
  rw [← LinearMap.comp_apply, ← map_comp,
    show (fun i ↦ (e i).symm.toLinearMap.comp (e i).toLinearMap) = fun _ ↦ LinearMap.id from
      funext fun i ↦ LinearMap.ext fun x ↦ (e i).symm_apply_apply x]; simp

/-- Over a field `K` and `2 ≤ Fintype.card ι`, `subrank K (diagTensor K ι s) = s`. -/
@[simp] theorem subrank_diagTensor [Fintype ι] (hι : 2 ≤ Fintype.card ι) (s : ℕ) :
    subrank K (diagTensor K ι s) = s := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  refine le_antisymm ?_ ((le_subrank_iff hι).mpr (RestrictsTo.refl _))
  simpa using subrank_le_finrank i₀ hι (diagTensor K ι s)

end Subrank

/-! ### Coordinate tensor subrank, subrank loci, and generic subrank -/

section GenericSubrank

variable (K : Type*) [Field K] {ι : Type*}

/-- Subrank of a coordinate tensor `T : (∀ i, Fin (n i)) → K`. -/
noncomputable def coordSubrank [Finite ι] {n : ι → ℕ} (T : (∀ i, Fin (n i)) → K) : ℕ :=
  subrank K ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T)

/-- Unfolding identity for `PiTensorProduct.coordSubrank`. -/
theorem coordSubrank_def [Finite ι] {n : ι → ℕ} (T : (∀ i, Fin (n i)) → K) :
    coordSubrank K T = subrank K ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T) := rfl

@[simp] theorem coordSubrank_zero [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    coordSubrank K (0 : (∀ i, Fin (n i)) → K) = 0 := by simp [coordSubrank, hι]

@[simp] theorem coordSubrank_eq_zero_iff [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ}
    {T : (∀ i, Fin (n i)) → K} : coordSubrank K T = 0 ↔ T = 0 := by simp [coordSubrank, hι]

/-- Coordinate subrank is bounded above by every mode dimension `n i₀` when `2 ≤ Fintype.card ι`. -/
theorem coordSubrank_le_dim [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} (i₀ : ι)
    (T : (∀ i, Fin (n i)) → K) : coordSubrank K T ≤ n i₀ := by
  simpa [coordSubrank] using
    subrank_le_finrank i₀ hι ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T)

/-- The locus `C_r` of coordinate tensors having subrank at least `r`. -/
def coordSubrankLocus [Finite ι] (n : ι → ℕ) (r : ℕ) : Set ((∀ i, Fin (n i)) → K) :=
  {T | r ≤ coordSubrank K T}

/-- Unfolding identity for `PiTensorProduct.coordSubrankLocus`. -/
theorem coordSubrankLocus_def [Finite ι] (n : ι → ℕ) (r : ℕ) :
    coordSubrankLocus K n r = {T | r ≤ coordSubrank K T} := rfl

variable {K}

@[simp, grind =] theorem mem_coordSubrankLocus_iff [Finite ι] {n : ι → ℕ} {r : ℕ}
    {T : (∀ i, Fin (n i)) → K} : T ∈ coordSubrankLocus K n r ↔ r ≤ coordSubrank K T := Iff.rfl

@[simp] theorem coordSubrankLocus_zero [Finite ι] (n : ι → ℕ) :
    coordSubrankLocus K n 0 = Set.univ := by ext T; simp

/-- `coordSubrankLocus` is antitone in `r`. -/
theorem coordSubrankLocus_antitone [Finite ι] (n : ι → ℕ) {r s : ℕ} (hrs : r ≤ s) :
    coordSubrankLocus K n s ⊆ coordSubrankLocus K n r := fun _ hT ↦ hrs.trans hT

/-- If `n i₀ < r` for some slot `i₀` and `2 ≤ Fintype.card ι`,
then `coordSubrankLocus K n r = ∅`. -/
theorem coordSubrankLocus_eq_empty_of_lt [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {n : ι → ℕ} {r : ℕ} (i₀ : ι) (hlt : n i₀ < r) : coordSubrankLocus K n r = ∅ := by
  ext T; simp only [mem_coordSubrankLocus_iff, Set.mem_empty_iff_false, iff_false]
  intro hle; have hdim := coordSubrank_le_dim K hι i₀ T; omega

variable (K)

/-- Generic subrank of `(∀ i, Fin (n i)) → K`: supremum of `r` with Zariski-dense locus `C_r`. -/
noncomputable def genericSubrank [Finite ι] (n : ι → ℕ) : ℕ := sSup {r : ℕ | @Dense
  ((∀ i, Fin (n i)) → K) (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i)))
  (coordSubrankLocus K n r)}

/-- Unfolding identity for `PiTensorProduct.genericSubrank`. -/
theorem genericSubrank_def [Finite ι] (n : ι → ℕ) : genericSubrank K n = sSup {r : ℕ | @Dense
    ((∀ i, Fin (n i)) → K) (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i)))
    (coordSubrankLocus K n r)} := rfl

variable {K}

private lemma le_dim_of_dense_coordSubrankLocus [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (n : ι → ℕ) (i₀ : ι) {r : ℕ} (hr : @Dense ((∀ i, Fin (n i)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))) (coordSubrankLocus K n r)) :
    r ≤ n i₀ := by
  by_contra hlt; rw [coordSubrankLocus_eq_empty_of_lt hι i₀ (Nat.lt_of_not_le hlt)] at hr
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
  exact (Set.univ_nonempty (α := (∀ i, Fin (n i)) → K)).ne_empty (by simpa using hr.closure_eq.symm)

private lemma dense_coordSubrankLocus_zero [Finite ι] (n : ι → ℕ) : @Dense ((∀ i, Fin (n i)) → K)
    (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))) (coordSubrankLocus K n 0) := by
  rw [coordSubrankLocus_zero]
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
  exact dense_univ

/-- When `2 ≤ Fintype.card ι`, Zariski-dense subrank thresholds are bounded above by `n i₀`. -/
theorem bddAbove_dense_coordSubrankLocus [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    (n : ι → ℕ) (i₀ : ι) : BddAbove {r : ℕ | @Dense ((∀ i, Fin (n i)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))) (coordSubrankLocus K n r)} :=
  ⟨n i₀, fun _ hr ↦ le_dim_of_dense_coordSubrankLocus hι n i₀ hr⟩

/-- When `2 ≤ Fintype.card ι`, `genericSubrank K n ≤ n i₀` for every slot `i₀`. -/
theorem genericSubrank_le_dim [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) (i₀ : ι) :
    genericSubrank K n ≤ n i₀ :=
  csSup_le ⟨0, dense_coordSubrankLocus_zero n⟩
    fun _ hr ↦ le_dim_of_dense_coordSubrankLocus hι n i₀ hr

/-- When `2 ≤ Fintype.card ι`, `r ≤ genericSubrank K n` iff `coordSubrankLocus K n r` is
Zariski-dense. -/
theorem le_genericSubrank_iff [Fintype ι] (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) {r : ℕ} :
    r ≤ genericSubrank K n ↔ @Dense ((∀ i, Fin (n i)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))) (coordSubrankLocus K n r) := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  have hbdd := bddAbove_dense_coordSubrankLocus (K := K) hι n i₀
  refine ⟨fun hr ↦ ?_, fun hr ↦ le_csSup hbdd hr⟩
  have hmax : @Dense ((∀ i, Fin (n i)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i)))
      (coordSubrankLocus K n (genericSubrank K n)) :=
    Nat.sSup_mem ⟨0, dense_coordSubrankLocus_zero n⟩ hbdd
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
  exact hmax.mono (coordSubrankLocus_antitone n hr)

/-- Over an infinite field `K`, the preimage of a Zariski-dense set under a surjective `K`-linear
map `(σ → K) →ₗ[K] (τ → K)` (with `[Finite τ]`) is Zariski-dense. -/
theorem dense_affineZariski_preimage_of_surjective [Infinite K] {σ τ : Type*} [Finite τ]
    (L : (σ → K) →ₗ[K] (τ → K)) (hL : Function.Surjective L) {S : Set (τ → K)}
    (hS : @Dense (τ → K) (AlgebraicGeometry.affineZariskiTopology K τ) S) :
    @Dense (σ → K) (AlgebraicGeometry.affineZariskiTopology K σ) (L ⁻¹' S) := by
  classical
  cases nonempty_fintype τ
  rw [AlgebraicGeometry.dense_affineZariski_iff_vanishingIdeal_eq_bot] at hS ⊢
  rw [eq_bot_iff]; intro p hp; choose g hg using fun t : τ ↦ hL (Pi.single t (1 : K))
  let R : (τ → K) →ₗ[K] (σ → K) := (Pi.basisFun K τ).constr K g
  have hR : L ∘ₗ R = LinearMap.id := (Pi.basisFun K τ).ext fun t ↦ by simpa [R] using hg t
  have hLR (y : τ → K) : L (R y) = y := LinearMap.congr_fun hR y
  have hker_van (k : σ → K) (hk : L k = 0) (y : τ → K) : MvPolynomial.aeval (R y + k) p = 0 := by
    let P : σ → MvPolynomial τ K := fun s ↦
      (∑ t : τ, MvPolynomial.C (R (Pi.single t 1) s) * MvPolynomial.X t) + MvPolynomial.C (k s)
    have hP_eval (z : τ → K) (s : σ) : MvPolynomial.aeval z (P s) = (R z + k) s := by
      simp only [P, map_add, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Algebra.algebraMap_self, RingHom.id_apply, Pi.add_apply]; congr 1
      conv_rhs => rw [show z = ∑ t : τ, z t • Pi.single t (1 : K) by
        ext u; simp [Finset.sum_apply, Pi.single_apply]]
      simp only [map_sum, map_smul, Finset.sum_apply]
      exact Finset.sum_congr rfl fun t _ ↦ mul_comm _ _
    have hbind_van : MvPolynomial.aeval P p ∈ MvPolynomial.vanishingIdeal K S := fun z hz ↦ by
      rw [MvPolynomial.comp_aeval_apply, show (fun s ↦ MvPolynomial.aeval z (P s)) = R z + k from
        funext (hP_eval z)]
      refine hp (R z + k) ?_; rwa [Set.mem_preimage, map_add, hLR z, hk, add_zero]
    rw [hS, Ideal.mem_bot] at hbind_van
    have hev := congrArg (MvPolynomial.aeval y) hbind_van
    rwa [map_zero, MvPolynomial.comp_aeval_apply,
      show (fun s ↦ MvPolynomial.aeval y (P s)) = R y + k from funext (hP_eval y)] at hev
  rw [← MvPolynomial.vanishingIdeal_univ (K := K) (σ := σ)]
  intro x _; rw [show x = R (L x) + (x - R (L x)) by abel]
  exact hker_van (x - R (L x)) (by rw [map_sub, hLR, sub_self]) (L x)

/-- Monotonicity of `PiTensorProduct.genericSubrank` under mode-dimension enlargements over an
infinite field `K` when `2 ≤ Fintype.card ι`. -/
theorem genericSubrank_mono_of_le [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    {m n : ι → ℕ} (hmn : ∀ i, m i ≤ n i) : genericSubrank K m ≤ genericSubrank K n := by
  classical
  have : Fintype (∀ i, Fin (n i)) := Pi.instFintype; rw [le_genericSubrank_iff hι]
  let f : (∀ i, Fin (m i)) → (∀ i, Fin (n i)) := fun x i ↦ Fin.castLE (hmn i) (x i)
  have hf_inj : Function.Injective f :=
    fun _ _ hxy ↦ funext fun i ↦ Fin.castLE_injective (hmn i) (congrFun hxy i)
  let L : ((∀ i, Fin (n i)) → K) →ₗ[K] ((∀ i, Fin (m i)) → K) :=
    ⟨⟨fun T x ↦ T (f x), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hL_surj : Function.Surjective L := fun T' ↦
    ⟨fun y ↦ if h : ∃ x, f x = y then T' (Classical.choose h) else 0, by
      ext x; have hex : ∃ x', f x' = f x := ⟨x, rfl⟩
      change (if h : ∃ x', f x' = f x then T' (Classical.choose h) else 0) = T' x
      simp [hex, hf_inj (Classical.choose_spec hex)]⟩
  let π : ∀ i, (Fin (n i) → K) →ₗ[K] (Fin (m i) → K) :=
    fun i ↦ ⟨⟨fun v j ↦ v (Fin.castLE (hmn i) j), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hL_map (T : (∀ i, Fin (n i)) → K) :
      (piFunEquiv (R := K) (fun i ↦ Fin (m i))).symm (L T) =
        PiTensorProduct.map π ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T) := by
    suffices h : (piFunEquiv (R := K) (fun i ↦ Fin (m i))).symm.toLinearMap.comp L =
        (PiTensorProduct.map π).comp (piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm.toLinearMap
        from LinearMap.congr_fun h T
    refine (Pi.basisFun K (∀ i, Fin (n i))).ext fun y ↦ ?_
    apply (piFunEquiv (R := K) (fun i ↦ Fin (m i))).injective; ext x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
      Pi.basisFun_apply, L, LinearMap.coe_mk, AddHom.coe_mk, piFunEquiv_symm_single, map_tprod,
      piFunEquiv_tprod_apply, π, Pi.single_apply]
    by_cases hxy : f x = y
    · subst hxy; simp [f]
    · simp only [hxy, ↓reduceIte]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f, hi])).symm
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) :=
    AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))
  exact (dense_affineZariski_preimage_of_surjective L hL_surj
    ((le_genericSubrank_iff hι m).mp le_rfl)).mono fun T hT ↦ by
      rw [Set.mem_preimage, mem_coordSubrankLocus_iff] at hT; rw [mem_coordSubrankLocus_iff]
      exact hT.trans (subrank_mono_of_restrictsTo hι ⟨π, (hL_map T).symm⟩)

end GenericSubrank

/-! ### DMZ support space `X_r` and Zariski irreducibility -/

section DMZIrreducibility

variable (K : Type*) [Field K] {ι : Type*}

/-- The DMZ support space `X_r`: coordinate tensors whose top-left `r × ... × r` subtensor
vanishes off the main diagonal and is nonzero on every diagonal entry `(a, ..., a)`. -/
def subrankSupportSpace (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    Set ((∀ i, Fin (n i)) → K) :=
  {T | (∀ x : ι → Fin r, ¬(∀ i j, x i = x j) → T (fun i ↦ Fin.castLE (hr i) (x i)) = 0) ∧
    ∀ a : Fin r, T (fun i ↦ Fin.castLE (hr i) a) ≠ 0}

/-- Unfolding identity for `PiTensorProduct.subrankSupportSpace`. -/
theorem subrankSupportSpace_def (n : ι → ℕ) (r : ℕ) (hr : ∀ i, r ≤ n i) :
    subrankSupportSpace K n r hr =
      {T | (∀ x : ι → Fin r, ¬(∀ i j, x i = x j) → T (fun i ↦ Fin.castLE (hr i) (x i)) = 0) ∧
        ∀ a : Fin r, T (fun i ↦ Fin.castLE (hr i) a) ≠ 0} := rfl

variable {K}

@[simp, grind =] theorem mem_subrankSupportSpace_iff {n : ι → ℕ} {r : ℕ} {hr : ∀ i, r ≤ n i}
    {T : (∀ i, Fin (n i)) → K} : T ∈ subrankSupportSpace K n r hr ↔
      (∀ x : ι → Fin r, ¬(∀ i j, x i = x j) → T (fun i ↦ Fin.castLE (hr i) (x i)) = 0) ∧
        ∀ a : Fin r, T (fun i ↦ Fin.castLE (hr i) a) ≠ 0 := Iff.rfl

variable (K)

/-- Product general linear group action `∏ i, GL (Fin (n i)) K` on `(∀ i, Fin (n i)) → K`. -/
noncomputable def glPiAction [Finite ι] {n : ι → ℕ} (A : ∀ i, GL (Fin (n i)) K) :
    ((∀ i, Fin (n i)) → K) ≃ₗ[K] ((∀ i, Fin (n i)) → K) :=
  (piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm.trans
    ((PiTensorProduct.congr fun i ↦ (Matrix.GeneralLinearGroup.toLin (A i)).toLinearEquiv).trans
      (piFunEquiv (R := K) (fun i ↦ Fin (n i))))

/-- Unfolding identity for `PiTensorProduct.glPiAction`. -/
theorem glPiAction_def [Finite ι] {n : ι → ℕ} (A : ∀ i, GL (Fin (n i)) K) :
    glPiAction K A = (piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm.trans
      ((PiTensorProduct.congr fun i ↦ (Matrix.GeneralLinearGroup.toLin (A i)).toLinearEquiv).trans
        (piFunEquiv (R := K) (fun i ↦ Fin (n i)))) := rfl

variable {K}

@[simp, grind =] theorem glPiAction_apply [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
    (A : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) (x : ∀ i, Fin (n i)) :
    glPiAction K A T x = ∑ y : ∀ i, Fin (n i),
      (∏ i, (A i : Matrix (Fin (n i)) (Fin (n i)) K) (x i) (y i)) * T y := by
  conv_lhs => rw [show T = ∑ y : ∀ i, Fin (n i), T y • Pi.single y (1 : K) by
    ext z; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (T _)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_; congr 1
  simp only [glPiAction, LinearEquiv.trans_apply, piFunEquiv_symm_single, congr_tprod,
    piFunEquiv_tprod_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  change Matrix.toLin' (A i : Matrix (Fin (n i)) (Fin (n i)) K) (Pi.single (y i) (1 : K)) (x i) = _
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

@[simp] theorem glPiAction_one [Finite ι] {n : ι → ℕ} :
    glPiAction K (1 : ∀ i, GL (Fin (n i)) K) = LinearEquiv.refl K ((∀ i, Fin (n i)) → K) := by
  ext T x
  simp only [glPiAction, LinearEquiv.trans_apply, LinearEquiv.refl_apply, Pi.one_apply, map_one]
  have hid : ∀ S : ⨂[K] i, (Fin (n i) → K), PiTensorProduct.congr (fun i ↦
      (1 : LinearMap.GeneralLinearGroup K (Fin (n i) → K)).toLinearEquiv) S = S := fun S ↦ by
    induction S using PiTensorProduct.induction_on with
    | smul_tprod r m => simp
    | add a b ha hb => simp [map_add, ha, hb]
  rw [hid, LinearEquiv.apply_symm_apply]

@[simp] theorem glPiAction_mul [Finite ι] {n : ι → ℕ} (A B : ∀ i, GL (Fin (n i)) K)
    (T : (∀ i, Fin (n i)) → K) : glPiAction K A (glPiAction K B T) = glPiAction K (A * B) T := by
  simp only [glPiAction, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; congr 1
  induction ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T)
      using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    simp only [map_smul, congr_tprod]; congr 1; refine congrArg (tprod K) (funext fun i ↦ ?_)
    change (Matrix.GeneralLinearGroup.toLin (A i) *
      Matrix.GeneralLinearGroup.toLin (B i)).toLinearEquiv (m i) = _
    rw [← map_mul]; rfl
  | add a b ha hb => simp [map_add, ha, hb]

/-- `glPiAction` preserves coordinate subrank when `2 ≤ Fintype.card ι`. -/
theorem coordSubrank_glPiAction [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ}
    (A : ∀ i, GL (Fin (n i)) K) (T : (∀ i, Fin (n i)) → K) :
    coordSubrank K (glPiAction K A T) = coordSubrank K T := by
  simp only [coordSubrank, glPiAction, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact subrank_map_linearEquiv hι _ _

private lemma extend_surj_to_linearEquiv {n r : ℕ} (hr : r ≤ n)
    (φ : (Fin n → K) →ₗ[K] (Fin r → K)) (hsurj : Function.Surjective φ) :
    ∃ B : (Fin n → K) ≃ₗ[K] (Fin n → K),
      ∀ (v : Fin n → K) (a : Fin r), B v (Fin.castLE hr a) = φ v a := by
  let W := LinearMap.ker φ
  have hdim_W : Module.finrank K W = n - r := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    change r + Module.finrank K W = n at hrn; omega
  let eW : W ≃ₗ[K] (Fin (n - r) → K) :=
    LinearEquiv.ofFinrankEq W (Fin (n - r) → K) (by rw [Module.finrank_fin_fun, hdim_W])
  obtain ⟨p, hp⟩ := W.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W)
  let B_lin : (Fin n → K) →ₗ[K] (Fin n → K) :=
    ⟨⟨fun v j ↦ if hj : j.val < r then φ v ⟨j.val, hj⟩ else eW (p v) ⟨j.val - r, by omega⟩,
      fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp⟩,
      fun _ _ ↦ by ext j; dsimp; split_ifs <;> simp⟩
  have hB_inj : Function.Injective B_lin := (injective_iff_map_eq_zero B_lin).mpr fun v hv ↦ by
    have hv_ker : v ∈ W := by
      rw [LinearMap.mem_ker]; ext a; simpa [B_lin, a.isLt] using congrFun hv (Fin.castLE hr a)
    have hpv : p v = ⟨v, hv_ker⟩ := LinearMap.congr_fun hp ⟨v, hv_ker⟩
    have heW0 : eW ⟨v, hv_ker⟩ = 0 := by
      ext k; have hnot : ¬ (r + k.val < r) := by omega
      simpa [B_lin, hpv, hnot] using congrFun hv ⟨r + k.val, by omega⟩
    exact congrArg Subtype.val (eW.map_eq_zero_iff.mp heW0)
  refine ⟨LinearEquiv.ofInjectiveEndo B_lin hB_inj, fun v a ↦ ?_⟩
  change (if hj : (Fin.castLE hr a).val < r then φ v ⟨_, hj⟩ else _) = φ v a
  simp only [Fin.val_castLE, a.isLt, ↓reduceDIte]

/-- **DMZ orbit characterization**: for `2 ≤ Fintype.card ι` and `hr : ∀ i, r ≤ n i`,
`T ∈ coordSubrankLocus K n r` iff `T` lies in the `glPiAction`-orbit of `subrankSupportSpace`. -/
theorem mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i)
    (T : (∀ i, Fin (n i)) → K) :
    T ∈ coordSubrankLocus K n r ↔ ∃ (A : ∀ i, GL (Fin (n i)) K),
      ∃ T' ∈ subrankSupportSpace K n r hr, glPiAction K A T' = T := by
  classical
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have : Fintype (∀ i, Fin (n i)) := Pi.instFintype; obtain ⟨i₀⟩ := ‹Nonempty ι›
  constructor
  · intro hT
    rw [mem_coordSubrankLocus_iff, coordSubrank, le_subrank_iff hι, hasSubrankAtLeast_iff] at hT
    obtain ⟨φ, hφ⟩ := hT
    have hsurj (i : ι) : Function.Surjective (φ i) := by
      rw [← LinearMap.range_eq_top, eq_top_iff]; intro v _
      rw [show v = ∑ k : Fin r, v k • Pi.single k (1 : K) by
        ext j; simp [Finset.sum_apply, Pi.single_apply]]
      refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ⟨flattening K _ i
        ((piFunEquiv (R := K) (fun j ↦ Fin (n j))).symm T)
        ((dualDistrib (⨂ₜ[K] _ : ({i}ᶜ : Set ι), LinearMap.proj k)).comp
          (PiTensorProduct.map fun j : ({i}ᶜ : Set ι) ↦ φ j)), ?_⟩
      rw [← flattening_map φ i _ _, hφ]; exact flattening_diagTensor hι i r k
    choose B hB using fun i ↦ extend_surj_to_linearEquiv (hr i) (φ i) (hsurj i)
    let A : ∀ i, GL (Fin (n i)) K := fun i ↦
      (Matrix.GeneralLinearGroup.toLin).symm (LinearMap.GeneralLinearGroup.ofLinearEquiv (B i)⁻¹)
    let T' : (∀ i, Fin (n i)) → K := glPiAction K A⁻¹ T
    have hA_inv (i : ι) : (Matrix.GeneralLinearGroup.toLin (A⁻¹ i)).toLinearEquiv = B i := by
      simp only [Pi.inv_apply, map_inv, A, MulEquiv.apply_symm_apply]; ext v j; rfl
    let ιemb : ∀ i, (Fin (n i) → K) →ₗ[K] (Fin r → K) :=
      fun i ↦ ⟨⟨fun v a ↦ v (Fin.castLE (hr i) a), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    have hιemb_eval (S : ⨂[K] i, (Fin (n i) → K)) (x : ι → Fin r) :
        piFunEquiv (R := K) (fun _ : ι ↦ Fin r) (PiTensorProduct.map ιemb S) x =
          piFunEquiv (R := K) (fun i ↦ Fin (n i)) S (fun i ↦ Fin.castLE (hr i) (x i)) := by
      induction S using PiTensorProduct.induction_on with
      | smul_tprod c m => simp [ιemb]
      | add a b ha hb => simp [map_add, ha, hb]
    have hT'_eval (x : ι → Fin r) : T' (fun i ↦ Fin.castLE (hr i) (x i)) =
        piFunEquiv (R := K) (fun _ : ι ↦ Fin r) (diagTensor K ι r) x := by
      have hT'_eq : (piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T' = PiTensorProduct.map
          (fun i ↦ (B i).toLinearMap) ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T) := by
        simp only [T', glPiAction, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rw [show (fun i ↦ (Matrix.GeneralLinearGroup.toLin (A⁻¹ i)).toLinearEquiv) = B from
          funext hA_inv]; rfl
      rw [← LinearEquiv.apply_symm_apply (piFunEquiv (R := K) (fun i ↦ Fin (n i))) T',
        ← hιemb_eval, hT'_eq, ← LinearMap.comp_apply, ← map_comp,
        show (fun i ↦ (ιemb i).comp (B i).toLinearMap) = φ from
          funext fun i ↦ LinearMap.ext fun v ↦ funext fun a ↦ hB i v a, hφ]
    refine ⟨A, T', ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩, ?_⟩
    · have hnot : ¬ ∃ a : Fin r, x = fun _ ↦ a := by rintro ⟨a, rfl⟩; exact hx fun _ _ ↦ rfl
      rw [hT'_eval x, piFunEquiv_diagTensor_apply]; simp [hnot]
    · have hex : ∃ b : Fin r, (fun _ : ι ↦ a) = fun _ ↦ b := ⟨a, rfl⟩
      rw [hT'_eval (fun _ ↦ a), piFunEquiv_diagTensor_apply]; simp [hex, one_ne_zero]
    · dsimp [T']; rw [glPiAction_mul, mul_inv_cancel, glPiAction_one, LinearEquiv.refl_apply]
  · rintro ⟨A, T', hT', rfl⟩
    rw [mem_coordSubrankLocus_iff, coordSubrank_glPiAction hι A T', coordSubrank,
      le_subrank_iff hι, hasSubrankAtLeast_iff]
    let w : ι → Fin r → K := fun i a ↦ if i = i₀ then (T' fun j ↦ Fin.castLE (hr j) a)⁻¹ else 1
    let φ : ∀ i, (Fin (n i) → K) →ₗ[K] (Fin r → K) := fun i ↦
      ⟨⟨fun v a ↦ w i a * v (Fin.castLE (hr i) a), fun _ _ ↦ by ext a; simp [mul_add]⟩,
        fun c v ↦ by ext a; simp [smul_eq_mul]; ring⟩
    refine ⟨φ, (piFunEquiv (R := K) (fun _ : ι ↦ Fin r)).injective ?_⟩; ext x
    have hmap_eval : piFunEquiv (R := K) (fun _ : ι ↦ Fin r) (PiTensorProduct.map φ
        ((piFunEquiv (R := K) (fun i ↦ Fin (n i))).symm T')) x =
        (∏ i, w i (x i)) * T' (fun i ↦ Fin.castLE (hr i) (x i)) := by
      conv_lhs => rw [show T' = ∑ y : ∀ i, Fin (n i), T' y • Pi.single y (1 : K) by
        ext z; simp [Finset.sum_apply, Pi.single_apply], map_sum, map_sum, map_sum]
      simp only [map_smul, Finset.sum_apply, Pi.smul_apply, piFunEquiv_symm_single, map_tprod,
        piFunEquiv_tprod_apply, smul_eq_mul, φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single (fun i ↦ Fin.castLE (hr i) (x i))]
      · simp [mul_comm (T' _)]
      · intro y _ hy; obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
        rw [Finset.prod_eq_zero (Finset.mem_univ i)
          (by rw [Pi.single_eq_of_ne (Ne.symm hi) 1, mul_zero]), mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hmap_eval, piFunEquiv_diagTensor_apply]; split_ifs with hdiag
    · obtain ⟨a, rfl⟩ := hdiag
      rw [show (∏ i, w i a) = (T' fun j ↦ Fin.castLE (hr j) a)⁻¹ by simp [w, Finset.prod_ite_eq']]
      exact inv_mul_cancel₀ (hT'.2 a)
    · simp [hT'.1 x fun hall ↦ hdiag ⟨x i₀, funext fun i ↦ hall i i₀⟩]

/-- **Zariski irreducibility of `coordSubrankLocus`**: over an infinite field `K`, for
`2 ≤ Fintype.card ι` and `hr : ∀ i, r ≤ n i`, `coordSubrankLocus K n r` is Zariski-irreducible. -/
theorem isIrreducible_affineZariski_coordSubrankLocus [Infinite K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} {r : ℕ} (hr : ∀ i, r ≤ n i) :
    @IsIrreducible ((∀ i, Fin (n i)) → K)
      (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i))) (coordSubrankLocus K n r) := by
  classical
  let _ : DecidableEq ι := Classical.decEq ι
  let OffDiag : Set (∀ i, Fin (n i)) :=
    {p | ∃ x : ι → Fin r, ¬(∀ i j, x i = x j) ∧ p = fun i ↦ Fin.castLE (hr i) (x i)}
  let τ := (Σ i : ι, Fin (n i) × Fin (n i)) ⊕ {p : ∀ i, Fin (n i) // p ∉ OffDiag}
  have hdiag_notMem (a : Fin r) : (fun i ↦ Fin.castLE (hr i) a) ∉ OffDiag := by
    rintro ⟨x, hx, heq⟩; apply hx; intro i j
    exact (Fin.castLE_injective (hr i) (congrFun heq i)).symm.trans
      (Fin.castLE_injective (hr j) (congrFun heq j))
  let detPoly (i : ι) : MvPolynomial τ K :=
    (Matrix.of fun a b : Fin (n i) ↦ MvPolynomial.X (Sum.inl ⟨i, a, b⟩)).det
  let H : MvPolynomial τ K := (∏ i : ι, detPoly i) *
    (∏ a : Fin r, MvPolynomial.X (Sum.inr ⟨fun i ↦ Fin.castLE (hr i) a, hdiag_notMem a⟩))
  let U : Set (τ → K) := {u | MvPolynomial.aeval u H ≠ 0}
  have hU_open : @IsOpen (τ → K) (AlgebraicGeometry.affineZariskiTopology K τ) U := by
    rw [AlgebraicGeometry.isOpen_affineZariski_iff]
    exact ⟨Ideal.span {H}, by ext u; simp [U, MvPolynomial.zeroLocus_span]⟩
  let mat (u : τ → K) (i : ι) : Matrix (Fin (n i)) (Fin (n i)) K :=
    Matrix.of fun a b ↦ u (Sum.inl ⟨i, a, b⟩)
  have hdet_eval (u : τ → K) (i : ι) : MvPolynomial.aeval u (detPoly i) = (mat u i).det := by
    dsimp only [detPoly]; change (MvPolynomial.aeval u).toRingHom _ = _
    rw [RingHom.map_det]; exact congrArg Matrix.det (Matrix.ext fun a b ↦ by simp [mat])
  have hU_ne : U.Nonempty := by
    let u₀ : τ → K := Sum.elim (fun ⟨_, a, b⟩ ↦ if a = b then (1 : K) else 0) (fun _ ↦ (1 : K))
    have hmat1 (i : ι) : mat u₀ i = 1 := by ext a b; simp [mat, u₀, Matrix.one_apply]
    refine ⟨u₀, ?_⟩
    simp only [U, Set.mem_ofPred_eq, H, map_mul, map_prod, hdet_eval, hmat1, Matrix.det_one,
      Finset.prod_const_one, one_mul, MvPolynomial.aeval_X]; simp [u₀]
  let P : (∀ i, Fin (n i)) → MvPolynomial τ K := fun x ↦
    ∑ y : ∀ i, Fin (n i), (∏ i : ι, MvPolynomial.X (Sum.inl ⟨i, x i, y i⟩)) *
      if hy : y ∈ OffDiag then 0 else MvPolynomial.X (Sum.inr ⟨y, hy⟩)
  have himg_eq : (fun u x ↦ MvPolynomial.aeval u (P x)) '' U = coordSubrankLocus K n r := by
    ext T; rw [mem_coordSubrankLocus_iff_exists_glPiAction_mem_subrankSupportSpace hι hr]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hH : (∏ i : ι, (mat u i).det) *
          (∏ a : Fin r, u (Sum.inr ⟨fun i ↦ Fin.castLE (hr i) a, hdiag_notMem a⟩)) ≠ 0 := by
        simpa [U, H, map_mul, map_prod, hdet_eval] using hu
      refine ⟨fun i ↦ Matrix.GeneralLinearGroup.mkOfDetNeZero (mat u i)
        (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hH).1 i (Finset.mem_univ i)),
        fun y ↦ if hy : y ∈ OffDiag then 0 else u (Sum.inr ⟨y, hy⟩),
        ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩, ?_⟩
      · dsimp; split_ifs with h
        · rfl
        · exact absurd ⟨x, hx, rfl⟩ h
      · simpa [hdiag_notMem a] using
          Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hH).2 a (Finset.mem_univ a)
      · ext x; simp only [glPiAction_apply, P, map_sum, map_mul, map_prod, MvPolynomial.aeval_X]
        refine Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs with hy <;> simp [mat]
    · rintro ⟨A, T', hT', rfl⟩
      let u : τ → K := Sum.elim
        (fun ⟨i, a, b⟩ ↦ (A i : Matrix (Fin (n i)) (Fin (n i)) K) a b) (fun p ↦ T' p.val)
      have hu : u ∈ U := by
        have hmatA (i : ι) : mat u i = (A i : Matrix (Fin (n i)) (Fin (n i)) K) := by
          ext a b; rfl
        simp only [U, Set.mem_ofPred_eq, H, map_mul, map_prod, hdet_eval, hmatA,
          MvPolynomial.aeval_X]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ (A i).det_ne_zero)
          (Finset.prod_ne_zero_iff.mpr fun a _ ↦ hT'.2 a)
      refine ⟨u, hu, ?_⟩; ext x; simp only [P, map_sum, map_mul, map_prod, glPiAction_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with hy
      · obtain ⟨z, hz, rfl⟩ := hy; simp [hT'.1 z hz]
      · simp [u]
  rw [← himg_eq]
  exact AlgebraicGeometry.isIrreducible_affineZariski_image_poly P
    (AlgebraicGeometry.isIrreducible_affineZariski_open_nonempty hU_open hU_ne)

/-- `coordSubrankLocus K n r` is Zariski-dense iff its Zariski closure is `Set.univ`. -/
theorem dense_affineZariski_coordSubrankLocus_iff [Finite ι] {n : ι → ℕ} {r : ℕ} :
    @Dense ((∀ i, Fin (n i)) → K) (AlgebraicGeometry.affineZariskiTopology K (∀ i, Fin (n i)))
        (coordSubrankLocus K n r) ↔
      MvPolynomial.zariskiClosure K (coordSubrankLocus K n r) = Set.univ :=
  AlgebraicGeometry.dense_affineZariski_iff_zariskiClosure_eq_univ

end DMZIrreducibility

/-! ### Nontrivial positive and negative witnesses on `ℚ` -/

section Witnesses

/-- Positive witness on `ℚ`: the `2 × 2 × 2` diagonal unit tensor has subrank `2`. -/
theorem subrank_diagTensor_finThree_two_rat : Nontrivial (⨂[ℚ] _ : Fin 3, (Fin 2 → ℚ)) ∧
    diagTensor ℚ (Fin 3) 2 ≠ 0 ∧ subrank ℚ (diagTensor ℚ (Fin 3) 2) = 2 := by
  have hne : diagTensor ℚ (Fin 3) 2 ≠ 0 := diagTensor_ne_zero ℚ (Fin 3) (by decide : 0 < 2)
  exact ⟨⟨⟨_, 0, hne⟩⟩, hne, subrank_diagTensor (by decide : 2 ≤ Fintype.card (Fin 3)) 2⟩

/-- Zero-tensor witness on `ℚ`: `0 : ⨂[ℚ] _ : Fin 3, (Fin 2 → ℚ)` has subrank `0`. -/
theorem subrank_zero_finThree_finTwo_rat : subrank ℚ (0 : ⨂[ℚ] _ : Fin 3, (Fin 2 → ℚ)) = 0 :=
  subrank_zero (by decide : 2 ≤ Fintype.card (Fin 3))

/-- Empty-locus witness on `ℚ`: `coordSubrankLocus ℚ (fun _ : Fin 3 ↦ 2) 3 = ∅`. -/
theorem coordSubrankLocus_finThree_two_three_empty_rat :
    coordSubrankLocus ℚ (fun _ : Fin 3 ↦ 2) 3 = ∅ :=
  coordSubrankLocus_eq_empty_of_lt (by decide : 2 ≤ Fintype.card (Fin 3)) 0 (by decide : 2 < 3)

/-- Positive and negative `[Nontrivial]` witnesses for `PiTensorProduct.RestrictsTo` on `ℚ`. -/
theorem exists_nontrivial_restrictsTo_and_not_restrictsTo_rat :
    Nontrivial (⨂[ℚ] _ : Fin 3, (Fin 2 → ℚ)) ∧
      RestrictsTo ℚ (diagTensor ℚ (Fin 3) 1) (diagTensor ℚ (Fin 3) 2) ∧
        ¬ RestrictsTo ℚ (diagTensor ℚ (Fin 3) 2) (diagTensor ℚ (Fin 3) 1) := by
  have hne : diagTensor ℚ (Fin 3) 2 ≠ 0 := diagTensor_ne_zero ℚ (Fin 3) (by decide : 0 < 2)
  refine ⟨⟨⟨_, 0, hne⟩⟩,
    HasSubrankAtLeast.mono_nat (by decide : 1 ≤ 2) (RestrictsTo.refl _), fun h ↦ ?_⟩
  have hle := HasSubrankAtLeast.le_finrank 0 (by decide : 2 ≤ Fintype.card (Fin 3)) h
  rw [Module.finrank_fin_fun] at hle; omega

/-- Positive and negative `[Nontrivial]` witnesses for `PiTensorProduct.subrankSupportSpace` on
`ℚ` in shape `2 × 2 × 2` at `r = 2`. -/
theorem exists_nontrivial_subrankSupportSpace_and_not_rat :
    Nontrivial ((Fin 3 → Fin 2) → ℚ) ∧
      (piFunEquiv (R := ℚ) (fun _ : Fin 3 ↦ Fin 2) (diagTensor ℚ (Fin 3) 2) ∈
          subrankSupportSpace ℚ (fun _ : Fin 3 ↦ 2) 2 (fun _ ↦ le_rfl)) ∧
        ((0 : (Fin 3 → Fin 2) → ℚ) ∉
          subrankSupportSpace ℚ (fun _ : Fin 3 ↦ 2) 2 (fun _ ↦ le_rfl)) := by
  refine ⟨inferInstance, ⟨fun x hx ↦ ?_, fun a ↦ ?_⟩, fun h ↦ h.2 0 rfl⟩
  · have hnot : ¬ ∃ a : Fin 2, x = fun _ ↦ a := by
      rintro ⟨a, ha⟩; exact hx fun i j ↦ (congrFun ha i).trans (congrFun ha j).symm
    simp [hnot]
  · have hex : ∃ b : Fin 2, (fun _ : Fin 3 ↦ a) = fun _ ↦ b := ⟨a, rfl⟩; simp [hex]

end Witnesses

end PiTensorProduct
