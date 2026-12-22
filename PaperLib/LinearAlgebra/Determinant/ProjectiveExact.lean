module

public import PaperLib.LinearAlgebra.End.Projective
public import PaperLib.LinearAlgebra.Endomorphism.InvariantFlag
public import PaperLib.LinearAlgebra.Trace.Intertwining
public import PaperLib.LinearAlgebra.Trace.UpperTriangular

import PaperLib.LinearAlgebra.Projective.DualBasis
import TauCeti.LinearAlgebra.Trace.Prod
import TauCeti.RingTheory.Idempotents.Projective

/-!
# Exact Multiplicativity and Filtrations of Projective Determinants

Over a commutative ring $R$ whose projective modules need not be free, Mathlib's basis-totalized
determinant `LinearMap.det` defaults to $1$ on non-free modules and fails short-exact
multiplicativity even on split product decompositions such as $R = \mathbb{Q} \times \mathbb{Q}$.
Goldman's projective determinant `LinearMap.projectiveDet` and reversed characteristic polynomial
`LinearMap.projectiveCharpolyRev` remove this obstruction completely: they are invariant under
off-diagonal triangular couplings on $P_1 \times P_2$ and factor multiplicatively across arbitrary
intertwining short exact sequences and exhaustive finite filtrations of projective modules.

## Main declarations

* `LinearMap.prodBlockEnd`, `LinearMap.prodBlockEnd_def`, `LinearMap.prodBlockEnd_apply`,
  `LinearMap.prodBlockEnd_comp`: $2 \times 2$ block endomorphism $(x_0, x_1) \mapsto
  (A x_0 + B x_1, C x_0 + D x_1)$ on $P_0 \times P_1$.
* `LinearMap.projectiveDet_blockUpperTriEnd`, `LinearMap.projectiveDet_prodBlockEnd_zero_left`,
  `LinearMap.projectiveDet_prodBlockEnd_zero_right`,
  `LinearMap.projectiveCharpolyRev_blockUpperTriEnd`,
  `LinearMap.projectiveCharpolyRev_prodBlockEnd_zero_left`,
  `LinearMap.projectiveCharpolyRev_prodBlockEnd_zero_right`: block-triangular invariance.
* `LinearMap.projectiveDet_eq_mul_of_exact`, `LinearMap.projectiveCharpolyRev_eq_mul_of_exact`,
  `LinearMap.projectiveDet_restrict_mul_quotient`,
  `LinearMap.projectiveCharpolyRev_restrict_mul_quotient`: short-exact and invariant-submodule
  multiplicativity without assuming ambient finiteness or projectivity a priori.
* `Module.End.finite_of_filtrationStep`, `Module.End.projective_of_filtrationStep`,
  `Module.End.projectiveDet_eq_prod_filtrationStepEnd`,
  `Module.End.IsFiltrationUnipotent.projectiveDet_eq_one`,
  `Module.End.IsFiltrationUnipotent.det_eq_one`: exhaustive finite filtration factorization and
  unipotent determinant rigidity over arbitrary commutative rings.
* `LinearMap.ratProdScaleTwoThree`, `LinearMap.det_ratProdScaleTwoThree_ne_mul_restrict`,
  `Module.End.det_intProdFlagShear_eq_one`, `Module.End.exists_filtration_unipotent_witnesses`:
  non-free product separation on $\mathbb{Q} \times \mathbb{Q}$ and universal `[Nontrivial]`
  filtration-unipotent versus non-unipotent witnesses.
-/

@[expose] public section

open Polynomial Module

namespace LinearMap

/-! ### 1. Full $2 \times 2$ block endomorphisms and block-triangular projective invariance -/

section ProdBlockSemiring

variable {R P₀ P₁ : Type*} [Semiring R]
  [AddCommMonoid P₀] [Module R P₀] [AddCommMonoid P₁] [Module R P₁]

/-- The $2 \times 2$ block endomorphism $M(A, B, C, D) \in \mathrm{End}_R(P_0 \times P_1)$ sending
$(x_0, x_1)$ to $(A x_0 + B x_1, C x_0 + D x_1)$. -/
def prodBlockEnd (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) :
    Module.End R (P₀ × P₁) :=
  (A.comp (fst R P₀ P₁) + B.comp (snd R P₀ P₁)).prod
    (C.comp (fst R P₀ P₁) + D.comp (snd R P₀ P₁))

/-- Explicit product-projection formula for `LinearMap.prodBlockEnd`. -/
theorem prodBlockEnd_def (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) :
    prodBlockEnd A B C D =
      (A.comp (fst R P₀ P₁) + B.comp (snd R P₀ P₁)).prod
        (C.comp (fst R P₀ P₁) + D.comp (snd R P₀ P₁)) := rfl

/-- Componentwise evaluation of `LinearMap.prodBlockEnd` at `x : P₀ × P₁`. -/
@[simp, grind =]
theorem prodBlockEnd_apply (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (C : P₀ →ₗ[R] P₁)
    (D : Module.End R P₁) (x : P₀ × P₁) :
    prodBlockEnd A B C D x = (A x.1 + B x.2, C x.1 + D x.2) := rfl

/-- Composition of `prodBlockEnd` follows $2 \times 2$ block matrix multiplication. -/
theorem prodBlockEnd_comp (A₁ A₂ : Module.End R P₀) (B₁ B₂ : P₁ →ₗ[R] P₀)
    (C₁ C₂ : P₀ →ₗ[R] P₁) (D₁ D₂ : Module.End R P₁) :
    prodBlockEnd A₁ B₁ C₁ D₁ ∘ₗ prodBlockEnd A₂ B₂ C₂ D₂ =
      prodBlockEnd (A₁ ∘ₗ A₂ + B₁ ∘ₗ C₂) (A₁ ∘ₗ B₂ + B₁ ∘ₗ D₂)
        (C₁ ∘ₗ A₂ + D₁ ∘ₗ C₂) (C₁ ∘ₗ B₂ + D₁ ∘ₗ D₂) := by
  refine LinearMap.ext fun ⟨x₀, x₁⟩ ↦ ?_
  ext <;> simp [map_add, add_assoc, add_left_comm, add_comm]

/-- When $C = 0$, `prodBlockEnd A B 0 D` agrees with `LinearMap.blockUpperTriEnd A D B`. -/
theorem prodBlockEnd_zero_left (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀) (D : Module.End R P₁) :
    prodBlockEnd A B 0 D = blockUpperTriEnd A D B := LinearMap.ext fun _ ↦ by simp

/-- When $B = 0$ and $C = 0$, `prodBlockEnd A 0 0 D` reduces to `LinearMap.prodMap A D`. -/
@[simp]
theorem prodBlockEnd_zero_zero (A : Module.End R P₀) (D : Module.End R P₁) :
    prodBlockEnd A 0 0 D = A.prodMap D := LinearMap.ext fun _ ↦ by simp

/-- Conjugating `prodBlockEnd A B C D` by `LinearEquiv.prodComm` swaps $(A, B, C, D)$ to
$(D, C, B, A)$. -/
theorem prodComm_comp_prodBlockEnd_comp_prodComm (A : Module.End R P₀) (B : P₁ →ₗ[R] P₀)
    (C : P₀ →ₗ[R] P₁) (D : Module.End R P₁) :
    (LinearEquiv.prodComm R P₀ P₁).toLinearMap ∘ₗ prodBlockEnd A B C D ∘ₗ
        (LinearEquiv.prodComm R P₀ P₁).symm.toLinearMap =
      prodBlockEnd D C B A :=
  LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (add_comm _ _) (add_comm _ _)

end ProdBlockSemiring

section BlockTriangularProjective

variable {R P₁ P₂ : Type*} [CommRing R]
  [AddCommGroup P₁] [Module R P₁] [Module.Finite R P₁] [Module.Projective R P₁]
  [AddCommGroup P₂] [Module R P₂] [Module.Finite R P₂] [Module.Projective R P₂]

/-- On finitely generated projective $R$-modules $P_1, P_2$, `projectiveDet` of
`blockUpperTriEnd f₁ f₂ u` equals `projectiveDet f₁ * projectiveDet f₂`, independent of $u$. -/
@[simp]
theorem projectiveDet_blockUpperTriEnd (f₁ : Module.End R P₁) (f₂ : Module.End R P₂)
    (u : P₂ →ₗ[R] P₁) :
    projectiveDet (blockUpperTriEnd f₁ f₂ u) = projectiveDet f₁ * projectiveDet f₂ := by
  have hsplit : blockUpperTriEnd f₁ f₂ u =
      blockUpperTriEnd (.id : Module.End R P₁) f₂ 0 ∘ₗ
        (blockUpperTriEnd (.id : Module.End R P₁) (.id : Module.End R P₂) u ∘ₗ
          blockUpperTriEnd f₁ (.id : Module.End R P₂) 0) := LinearMap.ext fun ⟨_, _⟩ ↦ by simp
  have hshear : projectiveDet
      (blockUpperTriEnd (.id : Module.End R P₁) (.id : Module.End R P₂) u) = 1 := by
    have h₁ : blockUpperTriEnd (.id : Module.End R P₁) (.id : Module.End R P₂) u =
        1 + (inl R P₁ P₂ ∘ₗ u) ∘ₗ snd R P₁ P₂ := LinearMap.ext fun ⟨_, _⟩ ↦ by simp
    have h₂ : (1 : Module.End R P₂) + snd R P₁ P₂ ∘ₗ (inl R P₁ P₂ ∘ₗ u) = 1 :=
      LinearMap.ext fun _ ↦ by simp
    rw [h₁, projectiveDet_one_add_comp_comm, h₂, map_one]
  rw [hsplit, projectiveDet_comp, projectiveDet_comp, hshear, one_mul,
    blockUpperTriEnd_zero_right, blockUpperTriEnd_zero_right, projectiveDet_prodMap,
    projectiveDet_prodMap, projectiveDet_id, projectiveDet_id, one_mul, mul_one, mul_comm]

/-- Block upper-triangular projective determinant invariance ($C = 0$). -/
@[simp]
theorem projectiveDet_prodBlockEnd_zero_left (f₁ : Module.End R P₁) (u : P₂ →ₗ[R] P₁)
    (f₂ : Module.End R P₂) :
    projectiveDet (prodBlockEnd f₁ u 0 f₂) = projectiveDet f₁ * projectiveDet f₂ := by
  rw [prodBlockEnd_zero_left, projectiveDet_blockUpperTriEnd]

/-- Block lower-triangular projective determinant invariance ($B = 0$). -/
@[simp]
theorem projectiveDet_prodBlockEnd_zero_right (f₁ : Module.End R P₁) (v : P₁ →ₗ[R] P₂)
    (f₂ : Module.End R P₂) :
    projectiveDet (prodBlockEnd f₁ 0 v f₂) = projectiveDet f₁ * projectiveDet f₂ := by
  rw [← projectiveDet_conj (prodBlockEnd f₁ 0 v f₂) (LinearEquiv.prodComm R P₁ P₂),
    prodComm_comp_prodBlockEnd_comp_prodComm, projectiveDet_prodBlockEnd_zero_left, mul_comm]

/-- On finitely generated projective $R$-modules $P_1, P_2$, `projectiveCharpolyRev` of
`blockUpperTriEnd f₁ f₂ u` factors as `projectiveCharpolyRev f₁ * projectiveCharpolyRev f₂`. -/
@[simp]
theorem projectiveCharpolyRev_blockUpperTriEnd (f₁ : Module.End R P₁) (f₂ : Module.End R P₂)
    (u : P₂ →ₗ[R] P₁) :
    projectiveCharpolyRev (blockUpperTriEnd f₁ f₂ u) =
      projectiveCharpolyRev f₁ * projectiveCharpolyRev f₂ := by
  obtain ⟨m₁, π₁, σ₁, -, -, h₁⟩ := Module.Finite.exists_comp_eq_id_of_projective R P₁
  obtain ⟨m₂, π₂, σ₂, -, -, h₂⟩ := Module.Finite.exists_comp_eq_id_of_projective R P₂
  let b₁ := Pi.basisFun R (Fin m₁); let b₂ := Pi.basisFun R (Fin m₂)
  have hprod : (π₁.prodMap π₂) ∘ₗ (σ₁.prodMap σ₂) = id :=
    LinearMap.ext fun ⟨_, _⟩ ↦ by simp [← comp_apply π₁ σ₁, ← comp_apply π₂ σ₂, h₁, h₂]
  have hcomp : (σ₁.prodMap σ₂) ∘ₗ blockUpperTriEnd f₁ f₂ u ∘ₗ (π₁.prodMap π₂) =
      blockUpperTriEnd (σ₁ ∘ₗ f₁ ∘ₗ π₁) (σ₂ ∘ₗ f₂ ∘ₗ π₂) (σ₁ ∘ₗ u ∘ₗ π₂) :=
    LinearMap.ext fun ⟨_, _⟩ ↦ by simp
  have hmat : toMatrix (b₁.prod b₂) (b₁.prod b₂)
      (blockUpperTriEnd (σ₁ ∘ₗ f₁ ∘ₗ π₁) (σ₂ ∘ₗ f₂ ∘ₗ π₂) (σ₁ ∘ₗ u ∘ₗ π₂)) =
      Matrix.fromBlocks (toMatrix b₁ b₁ (σ₁ ∘ₗ f₁ ∘ₗ π₁))
        (toMatrix b₂ b₁ (σ₁ ∘ₗ u ∘ₗ π₂)) 0 (toMatrix b₂ b₂ (σ₂ ∘ₗ f₂ ∘ₗ π₂)) := by
    ext (i | i) (j | j) <;> simp [toMatrix_apply, Basis.prod_apply]
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (b₁.prod b₂) (π₁.prodMap π₂)
        (σ₁.prodMap σ₂) hprod, projectiveCharpolyRev_eq_charpolyRev_toMatrix b₁ π₁ σ₁ h₁,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix b₂ π₂ σ₂ h₂, hcomp, hmat,
    Matrix.charpolyRev_fromBlocks_zero₂₁]

/-- Block upper-triangular reversed characteristic polynomial invariance ($C = 0$). -/
@[simp]
theorem projectiveCharpolyRev_prodBlockEnd_zero_left (f₁ : Module.End R P₁) (u : P₂ →ₗ[R] P₁)
    (f₂ : Module.End R P₂) :
    projectiveCharpolyRev (prodBlockEnd f₁ u 0 f₂) =
      projectiveCharpolyRev f₁ * projectiveCharpolyRev f₂ := by
  rw [prodBlockEnd_zero_left, projectiveCharpolyRev_blockUpperTriEnd]

/-- Block lower-triangular reversed characteristic polynomial invariance ($B = 0$). -/
@[simp]
theorem projectiveCharpolyRev_prodBlockEnd_zero_right (f₁ : Module.End R P₁) (v : P₁ →ₗ[R] P₂)
    (f₂ : Module.End R P₂) :
    projectiveCharpolyRev (prodBlockEnd f₁ 0 v f₂) =
      projectiveCharpolyRev f₁ * projectiveCharpolyRev f₂ := by
  have hmap := projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id R) (θ' := RingHom.id R)
    (LinearEquiv.prodComm R P₁ P₂) (f := prodBlockEnd f₁ 0 v f₂) (g := prodBlockEnd f₂ v 0 f₁)
    (fun ⟨_, _⟩ ↦ Prod.ext (add_comm _ _) (add_comm _ _))
  rw [show projectiveCharpolyRev (prodBlockEnd f₁ 0 v f₂) =
    projectiveCharpolyRev (prodBlockEnd f₂ v 0 f₁) by simpa using hmap.symm,
    projectiveCharpolyRev_prodBlockEnd_zero_left, mul_comm]

end BlockTriangularProjective

/-! ### 2. Short-exact multiplicativity and invariant-submodule factorizations -/

section ExactMultiplicativity

variable {R : Type*} [CommRing R]

private lemma exists_conj_blockUpperTriEnd_of_exact {M N Q : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup Q] [Module R Q] [Module.Projective R Q] {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    {f : Module.End R M} {fN : Module.End R N} {fQ : Module.End R Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π) :
    ∃ (E : M ≃ₗ[R] N × Q) (u : Q →ₗ[R] N),
      (E : M →ₗ[R] N × Q) ∘ₗ f ∘ₗ (E.symm : N × Q →ₗ[R] M) = blockUpperTriEnd fN fQ u := by
  obtain ⟨s, hs⟩ := π.exists_rightInverse_of_surjective (range_eq_top.mpr hπ)
  obtain ⟨E, hiE, hπE⟩ := hex.splitSurjectiveEquiv hi ⟨s, hs⟩
  have hi_apply (n : N) : E.symm (n, 0) = i n := by simpa using congr($hiE n).symm
  have hsnd (m : M) : (E m).2 = π m := by simpa using congr($hπE m).symm
  let F : Module.End R (N × Q) := (E : M →ₗ[R] N × Q) ∘ₗ f ∘ₗ (E.symm : N × Q →ₗ[R] M)
  have hinl : F ∘ₗ inl R N Q = inl R N Q ∘ₗ fN := LinearMap.ext fun n ↦ E.symm.injective <| by
    simp only [comp_apply, inl_apply, F, LinearEquiv.coe_toLinearMap, E.symm_apply_apply, hi_apply]
    exact congr($hN n)
  have hsnd' : snd R N Q ∘ₗ F = fQ ∘ₗ snd R N Q := LinearMap.ext fun x ↦ by
    have h₃ : π (f (E.symm x)) = fQ (π (E.symm x)) := congr($hQ (E.symm x))
    simp only [comp_apply, snd_apply, F, LinearEquiv.coe_toLinearMap, hsnd, h₃]
    rw [← hsnd (E.symm x), E.apply_symm_apply]
  exact ⟨E, fst R N Q ∘ₗ F ∘ₗ inr R N Q,
    (eq_prodMap_add_inl_comp_snd F hinl hsnd').trans
      (blockUpperTriEnd_eq_prodMap_add_inl_comp_snd _ _ _).symm⟩

/-- **Projective determinant multiplicativity along a short exact sequence.** -/
theorem projectiveDet_eq_mul_of_exact {M N Q : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [Module.Finite R N] [Module.Projective R N] [Module.Finite R Q] [Module.Projective R Q]
    {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    {f : Module.End R M} {fN : Module.End R N} {fQ : Module.End R Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π)
    (hM_fin : Module.Finite R M := .of_exact hex hπ)
    (hM_proj : Module.Projective R M := .of_exact hi hπ hex) :
    projectiveDet f = projectiveDet fN * projectiveDet fQ := by
  obtain ⟨E, u, hEu⟩ := exists_conj_blockUpperTriEnd_of_exact hi hπ hex hN hQ
  rw [← projectiveDet_conj f E, hEu, projectiveDet_blockUpperTriEnd]

/-- **Projective reversed characteristic polynomial multiplicativity along a short exact
sequence.** -/
theorem projectiveCharpolyRev_eq_mul_of_exact {M N Q : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [Module.Finite R N] [Module.Projective R N] [Module.Finite R Q] [Module.Projective R Q]
    {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hex : Function.Exact i π)
    {f : Module.End R M} {fN : Module.End R N} {fQ : Module.End R Q}
    (hN : f ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ f = fQ ∘ₗ π)
    (hM_fin : Module.Finite R M := .of_exact hex hπ)
    (hM_proj : Module.Projective R M := .of_exact hi hπ hex) :
    projectiveCharpolyRev f = projectiveCharpolyRev fN * projectiveCharpolyRev fQ := by
  obtain ⟨E, u, hEu⟩ := exists_conj_blockUpperTriEnd_of_exact hi hπ hex hN hQ
  have hmap := projectiveCharpolyRev_eq_map_of_comp_eq (θ := RingHom.id R) (θ' := RingHom.id R) E
    (f := f) (g := blockUpperTriEnd fN fQ u)
    (fun m ↦ by simpa using (DFunLike.congr_fun hEu (E m)).symm)
  rw [show projectiveCharpolyRev f = projectiveCharpolyRev (blockUpperTriEnd fN fQ u) by
    simpa using hmap.symm, projectiveCharpolyRev_blockUpperTriEnd]

/-- **Projective invariant-submodule determinant factorization** without assuming $M$ finite or
projective a priori. -/
theorem projectiveDet_restrict_mul_quotient {M : Type*} [AddCommGroup M] [Module R M]
    (U : Submodule R M) (f : Module.End R M) (hU : ∀ x ∈ U, f x ∈ U)
    [Module.Finite R U] [Module.Projective R U] [Module.Finite R (M ⧸ U)]
    [Module.Projective R (M ⧸ U)] (hM_fin : Module.Finite R M := .of_submodule_quotient U)
    (hM_proj : Module.Projective R M := .of_submodule_quotient U) :
    projectiveDet f = projectiveDet (f.restrict hU) * projectiveDet (U.mapQ U f hU) :=
  projectiveDet_eq_mul_of_exact U.injective_subtype U.mkQ_surjective (exact_subtype_mkQ U)
    (f := f) (fN := f.restrict hU) (fQ := U.mapQ U f hU) (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun _ ↦ rfl) hM_fin hM_proj

/-- **Projective invariant-submodule reversed characteristic polynomial factorization** without
assuming $M$ finite or projective a priori. -/
theorem projectiveCharpolyRev_restrict_mul_quotient {M : Type*} [AddCommGroup M] [Module R M]
    (U : Submodule R M) (f : Module.End R M) (hU : ∀ x ∈ U, f x ∈ U)
    [Module.Finite R U] [Module.Projective R U] [Module.Finite R (M ⧸ U)]
    [Module.Projective R (M ⧸ U)] (hM_fin : Module.Finite R M := .of_submodule_quotient U)
    (hM_proj : Module.Projective R M := .of_submodule_quotient U) :
    projectiveCharpolyRev f =
      projectiveCharpolyRev (f.restrict hU) * projectiveCharpolyRev (U.mapQ U f hU) :=
  projectiveCharpolyRev_eq_mul_of_exact U.injective_subtype U.mkQ_surjective (exact_subtype_mkQ U)
    (f := f) (fN := f.restrict hU) (fQ := U.mapQ U f hU) (LinearMap.ext fun _ ↦ rfl)
    (LinearMap.ext fun _ ↦ rfl) hM_fin hM_proj

end ExactMultiplicativity

end LinearMap

/-! ### 3. Exhaustive finite filtrations and unipotent determinant rigidity -/

namespace Module.End

section FiltrationPermanence

variable {R : Type*} [Ring R]

private lemma subsingleton_of_isExhaustiveFiltration_zero {M : Type*} [AddCommGroup M] [Module R M]
    {F : Fin 1 → Submodule R M} (hF : IsExhaustiveFiltration F) : Subsingleton M := by
  have htop : (⊤ : Submodule R M) = ⊥ := by rw [← hF.top, show Fin.last 0 = 0 from rfl, hF.bot]
  exact Subsingleton.intro fun x y ↦ by
    rw [(Submodule.mem_bot R).mp (htop ▸ Submodule.mem_top : x ∈ ⊥),
      (Submodule.mem_bot R).mp (htop ▸ Submodule.mem_top : y ∈ ⊥)]

private lemma isExhaustiveFiltration_comap_init {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F) :
    IsExhaustiveFiltration
      (fun j : Fin (n + 1) ↦ (F j.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype) :=
  ⟨fun _ _ hj ↦ Submodule.comap_mono (hF.monotone (Fin.castSucc_le_castSucc_iff.mpr hj)),
    by ext; simp [hF.bot], by ext; simp⟩

private lemma preservesFiltration_restrict_init {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {F : Fin (n + 2) → Submodule R M} {f : End R M} (hf : f.PreservesFiltration F) :
    PreservesFiltration (f.restrict (hf (Fin.castSucc (Fin.last n))))
      (fun j : Fin (n + 1) ↦ (F j.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype) :=
  fun j _ hy ↦ hf j.castSucc _ hy

private lemma mem_succ_castSucc_of_mem_castSucc_succ {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] (F : Fin (n + 2) → Submodule R M) (i : Fin n) {x : M}
    (hx : x ∈ F i.castSucc.succ) : x ∈ F i.succ.castSucc := by rwa [← Fin.succ_castSucc]

private lemma mem_castSucc_succ_of_mem_succ_castSucc {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] (F : Fin (n + 2) → Submodule R M) (i : Fin n) {x : M}
    (hx : x ∈ F i.succ.castSucc) : x ∈ F i.castSucc.succ := by rwa [Fin.succ_castSucc]

private noncomputable def restrictInitSubmoduleEquiv {n : ℕ} {M : Type*}
    [AddCommGroup M] [Module R M] {F : Fin (n + 2) → Submodule R M}
    (hF : IsExhaustiveFiltration F) (i : Fin n) :
    ((F i.succ.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype) ≃ₗ[R] F i.castSucc.succ :=
  have hle : F i.castSucc.succ ≤ F (Fin.castSucc (Fin.last n)) :=
    hF.monotone (Fin.succ_castSucc i ▸ Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
  { toFun := fun z ↦ ⟨z.val.val, mem_castSucc_succ_of_mem_succ_castSucc F i z.property⟩
    invFun := fun y ↦ ⟨⟨y.val, hle y.property⟩, mem_succ_castSucc_of_mem_castSucc_succ F i
        y.property⟩
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def restrictInitStepEquiv {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F) (i : Fin n) :
    let W := F (Fin.castSucc (Fin.last n))
    let G : Fin (n + 1) → Submodule R W := fun j ↦ (F j.castSucc).comap W.subtype
    (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) ≃ₗ[R]
      (F i.castSucc.succ ⧸ (F i.castSucc.castSucc).comap (F i.castSucc.succ).subtype) :=
  let W := F (Fin.castSucc (Fin.last n))
  let G : Fin (n + 1) → Submodule R W := fun j ↦ (F j.castSucc).comap W.subtype
  have hle : F i.castSucc.succ ≤ W :=
    hF.monotone (Fin.succ_castSucc i ▸ Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
  Submodule.Quotient.equiv ((G i.castSucc).comap (G i.succ).subtype)
    ((F i.castSucc.castSucc).comap (F i.castSucc.succ).subtype)
    (restrictInitSubmoduleEquiv hF i) <| by
      ext y
      exact ⟨fun ⟨_, hz, h⟩ ↦ h ▸ hz,
        fun hy ↦ ⟨⟨⟨y.val, hle y.property⟩, mem_succ_castSucc_of_mem_castSucc_succ F i
            y.property⟩, hy, rfl⟩⟩

private lemma conj_restrictInitStepEquiv {n : ℕ} {M : Type*} [AddCommGroup M] [Module R M]
    {F : Fin (n + 2) → Submodule R M} (hF : IsExhaustiveFiltration F)
    {f : End R M} (hf : f.PreservesFiltration F) (i : Fin n) :
    (restrictInitStepEquiv hF i : _ →ₗ[R] _) ∘ₗ
        filtrationStepEnd (f.restrict (hf (Fin.castSucc (Fin.last n))))
          (fun j : Fin (n + 1) ↦ (F j.castSucc).comap (F (Fin.castSucc (Fin.last n))).subtype)
          (preservesFiltration_restrict_init hf) i ∘ₗ
        ((restrictInitStepEquiv hF i).symm : _ →ₗ[R] _) =
      f.filtrationStepEnd F hf i.castSucc := by
  refine Submodule.quot_hom_ext _ _ _ fun y ↦ ?_
  have hle : F i.castSucc.succ ≤ F (Fin.castSucc (Fin.last n)) :=
    hF.monotone (Fin.succ_castSucc i ▸ Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last i.succ))
  have hsymm : (restrictInitStepEquiv hF i).symm (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk ⟨⟨y.val, hle y.property⟩, mem_succ_castSucc_of_mem_castSucc_succ F i
          y.property⟩ :=
    (restrictInitStepEquiv hF i).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change (restrictInitStepEquiv hF i)
    (filtrationStepEnd (f.restrict (hf (Fin.castSucc (Fin.last n)))) _
      (preservesFiltration_restrict_init hf) i
      ((restrictInitStepEquiv hF i).symm (Submodule.Quotient.mk y))) =
    f.filtrationStepEnd F hf i.castSucc (Submodule.Quotient.mk y)
  rw [hsymm, filtrationStepEnd_mk]; rfl

/-- Over any ring $R$, if $F$ is an exhaustive monotone $n$-step filtration of $M$ whose step
subquotients $F_{i+1} / F_i$ are finitely generated, then $M$ is finitely generated. -/
theorem finite_of_filtrationStep {n : ℕ} :
    ∀ {M : Type*} [AddCommGroup M] [Module R M] {F : Fin (n + 1) → Submodule R M},
      IsExhaustiveFiltration F →
      [∀ i : Fin n, Module.Finite R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)] →
      Module.Finite R M := by
  induction n with
  | zero =>
    intro M _ _ F hF _
    have : Subsingleton M := subsingleton_of_isExhaustiveFiltration_zero hF
    infer_instance
  | succ n ih =>
    intro M _ _ F hF hstep
    let W := F (Fin.castSucc (Fin.last n))
    let G : Fin (n + 1) → Submodule R W := fun j ↦ (F j.castSucc).comap W.subtype
    have : ∀ i : Fin n, Module.Finite R (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) :=
      fun i ↦ have := hstep i.castSucc; Module.Finite.equiv (restrictInitStepEquiv hF i).symm
    have : Module.Finite R W := ih (isExhaustiveFiltration_comap_init hF)
    have := hstep (Fin.last n)
    have : Module.Finite R (M ⧸ W) :=
      Module.Finite.equiv (subquotientTopEquiv W ((Fin.succ_last n).symm ▸ hF.top))
    exact .of_submodule_quotient W

/-- Over any ring $R$, if $F$ is an exhaustive monotone $n$-step filtration of $M$ whose step
subquotients $F_{i+1} / F_i$ are projective, then $M$ is projective over $R$. -/
theorem projective_of_filtrationStep {n : ℕ} :
    ∀ {M : Type*} [AddCommGroup M] [Module R M] {F : Fin (n + 1) → Submodule R M},
      IsExhaustiveFiltration F →
      [∀ i : Fin n, Module.Projective R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)] →
      Module.Projective R M := by
  induction n with
  | zero =>
    intro M _ _ F hF _
    have : Subsingleton M := subsingleton_of_isExhaustiveFiltration_zero hF
    exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton Unit M)
  | succ n ih =>
    intro M _ _ F hF hstep
    let W := F (Fin.castSucc (Fin.last n))
    let G : Fin (n + 1) → Submodule R W := fun j ↦ (F j.castSucc).comap W.subtype
    have : ∀ i : Fin n, Module.Projective R (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) :=
      fun i ↦ have := hstep i.castSucc; Module.Projective.of_equiv (restrictInitStepEquiv hF i).symm
    have : Module.Projective R W := ih (isExhaustiveFiltration_comap_init hF)
    have := hstep (Fin.last n)
    have : Module.Projective R (M ⧸ W) :=
      Module.Projective.of_equiv (subquotientTopEquiv W ((Fin.succ_last n).symm ▸ hF.top))
    exact .of_submodule_quotient W

/-- Over any ring $R$, every step endomorphism of an $F$-unipotent endomorphism equals $1$. -/
theorem IsFiltrationUnipotent.filtrationStepEnd_eq_one {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hf : f.IsFiltrationUnipotent F) (hpres : f.PreservesFiltration F) (i : Fin n) :
    f.filtrationStepEnd F hpres i = 1 :=
  Submodule.quot_hom_ext _ _ _ fun y ↦ by
    rw [filtrationStepEnd_mk, _root_.one_apply_eq_self, Submodule.Quotient.eq]
    exact hf i y.val y.property

end FiltrationPermanence

section FiltrationProjectiveDet

variable {R : Type*} [CommRing R]

private lemma projectiveDet_eq_prod_filtrationStepEnd_aux {n : ℕ} :
    ∀ {M : Type*} [AddCommGroup M] [Module R M]
      {F : Fin (n + 1) → Submodule R M} {f : End R M},
      IsExhaustiveFiltration F → ∀ (hf : f.PreservesFiltration F)
      [∀ i : Fin n, Module.Finite R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)]
      [∀ i : Fin n, Module.Projective R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)]
      [Module.Finite R M] [Module.Projective R M],
      LinearMap.projectiveDet f =
        ∏ i : Fin n, LinearMap.projectiveDet (f.filtrationStepEnd F hf i) := by
  induction n with
  | zero =>
    intro M _ _ F f hF _ _ _ _ _
    have : Subsingleton M := subsingleton_of_isExhaustiveFiltration_zero hF
    rw [Fintype.prod_empty, Subsingleton.elim f 1, map_one]
  | succ n ih =>
    intro M _ _ F f hF hf hstep_fin hstep_proj _ _
    let W := F (Fin.castSucc (Fin.last n))
    let G : Fin (n + 1) → Submodule R W := fun j ↦ (F j.castSucc).comap W.subtype
    have : ∀ i : Fin n, Module.Finite R (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) :=
      fun i ↦ have := hstep_fin i.castSucc; Module.Finite.equiv (restrictInitStepEquiv hF i).symm
    have : ∀ i : Fin n, Module.Projective R (G i.succ ⧸ (G i.castSucc).comap (G i.succ).subtype) :=
      fun i ↦
        have := hstep_proj i.castSucc; Module.Projective.of_equiv (restrictInitStepEquiv hF i).symm
    have : Module.Finite R W := finite_of_filtrationStep (isExhaustiveFiltration_comap_init hF)
    have : Module.Projective R W :=
      projective_of_filtrationStep (isExhaustiveFiltration_comap_init hF)
    have := hstep_fin (Fin.last n); have := hstep_proj (Fin.last n)
    let eTop := subquotientTopEquiv W ((Fin.succ_last n).symm ▸ hF.top)
    have : Module.Finite R (M ⧸ W) := Module.Finite.equiv eTop
    have : Module.Projective R (M ⧸ W) := Module.Projective.of_equiv eTop
    have hstep := LinearMap.projectiveDet_restrict_mul_quotient W f
      (hf (Fin.castSucc (Fin.last n))) inferInstance inferInstance
    have hih := ih (isExhaustiveFiltration_comap_init hF) (preservesFiltration_restrict_init hf)
    have hlast : LinearMap.projectiveDet (W.mapQ W f (hf (Fin.castSucc (Fin.last n)))) =
        LinearMap.projectiveDet (f.filtrationStepEnd F hf (Fin.last n)) := by
      have hconj : (eTop : _ →ₗ[R] _) ∘ₗ f.filtrationStepEnd F hf (Fin.last n) ∘ₗ
          (eTop.symm : _ →ₗ[R] _) = W.mapQ W f (hf (Fin.castSucc (Fin.last n))) := by
        have h1 := conjRingEquiv_subquotientTopEquiv_subquotientEnd f W
          ((Fin.succ_last n).symm ▸ hF.top) (hf (Fin.castSucc (Fin.last n))) (hf (Fin.last n).succ)
        exact Submodule.quot_hom_ext W _ _ fun x ↦ DFunLike.congr_fun h1 (Submodule.Quotient.mk x)
      rw [← hconj, LinearMap.projectiveDet_conj]
    rw [hstep, hih, hlast, Fin.prod_univ_castSucc]
    congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    have := hstep_fin i.castSucc; have := hstep_proj i.castSucc
    rw [← conj_restrictInitStepEquiv hF hf i, LinearMap.projectiveDet_conj]

/-- **Exhaustive finite filtration factorization of the projective determinant.** -/
theorem projectiveDet_eq_prod_filtrationStepEnd {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.PreservesFiltration F)
    [∀ i : Fin n, Module.Finite R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)]
    [∀ i : Fin n, Module.Projective R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)]
    (hM_fin : Module.Finite R M := finite_of_filtrationStep hF)
    (hM_proj : Module.Projective R M := projective_of_filtrationStep hF) :
    LinearMap.projectiveDet f =
      ∏ i : Fin n, LinearMap.projectiveDet (f.filtrationStepEnd F hf i) :=
  @projectiveDet_eq_prod_filtrationStepEnd_aux R _ n M _ _ F f hF hf _ _ hM_fin hM_proj

/-- **Filtration-unipotent projective determinant rigidity** over arbitrary commutative rings. -/
theorem IsFiltrationUnipotent.projectiveDet_eq_one {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F)
    [∀ i : Fin n, Module.Finite R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)]
    [∀ i : Fin n, Module.Projective R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)]
    (hM_fin : Module.Finite R M := finite_of_filtrationStep hF)
    (hM_proj : Module.Projective R M := projective_of_filtrationStep hF) :
    LinearMap.projectiveDet f = 1 := by
  have hpres := hf.preservesFiltration hF
  rw [projectiveDet_eq_prod_filtrationStepEnd hF hpres hM_fin hM_proj]
  exact Finset.prod_eq_one fun i _ ↦ by rw [hf.filtrationStepEnd_eq_one hpres i, map_one]

/-- On a finite free $R$-module over any commutative ring $R$, any filtration-unipotent endomorphism
along an exhaustive monotone filtration with finitely generated projective step subquotients has
$\det(f) = 1$. -/
theorem IsFiltrationUnipotent.det_eq_one {n : ℕ}
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Free R M]
    {F : Fin (n + 1) → Submodule R M} {f : End R M}
    (hF : IsExhaustiveFiltration F) (hf : f.IsFiltrationUnipotent F)
    [∀ i : Fin n, Module.Finite R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)]
    [∀ i : Fin n, Module.Projective R (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype)] :
    LinearMap.det f = 1 := by
  rw [← LinearMap.projectiveDet_eq_det]
  exact hf.projectiveDet_eq_one hF inferInstance inferInstance

end FiltrationProjectiveDet

end Module.End

/-! ### 4. Non-free product separation -/

namespace LinearMap

section NonFreeProductSeparation

/-- The principal ideal $\mathrm{Ideal.span}\{(0, 1)\} = \{0\} \times \mathbb{Q}$ in
$\mathbb{Q} \times \mathbb{Q}$ is projective. -/
instance instModuleProjectiveSpanZeroOneRatProd :
    Module.Projective (ℚ × ℚ) (Ideal.span {((0 : ℚ), (1 : ℚ))}) :=
  IsIdempotentElem.projective_span_singleton (e := ((0 : ℚ), (1 : ℚ))) (by simp [IsIdempotentElem])

/-- $\mathrm{Ideal.span}\{(0, 1)\}$ is not free over $\mathbb{Q} \times \mathbb{Q}$. -/
theorem not_free_span_zero_one_ratProd :
    ¬ Module.Free (ℚ × ℚ) (Ideal.span {((0 : ℚ), (1 : ℚ))}) :=
  IsIdempotentElem.not_free_span_singleton (e := ((0 : ℚ), (1 : ℚ)))
    (by simp [IsIdempotentElem]) (by simp) (by simp)

/-- Diagonal $(\mathbb{Q} \times \mathbb{Q})$-linear endomorphism $(x, y) \mapsto (2x, 3y)$ on
$\mathbb{Q} \times \mathbb{Q}$. -/
def ratProdScaleTwoThree : Module.End (ℚ × ℚ) (ℚ × ℚ) :=
  ((2 : ℚ), (3 : ℚ)) • (id : Module.End (ℚ × ℚ) (ℚ × ℚ))

/-- Unfolding formula for `LinearMap.ratProdScaleTwoThree`. -/
theorem ratProdScaleTwoThree_def :
    ratProdScaleTwoThree = ((2 : ℚ), (3 : ℚ)) • (id : Module.End (ℚ × ℚ) (ℚ × ℚ)) := rfl

/-- Componentwise evaluation of `LinearMap.ratProdScaleTwoThree` on `(x, y) : ℚ × ℚ`. -/
@[simp, grind =]
theorem ratProdScaleTwoThree_apply (p : ℚ × ℚ) :
    ratProdScaleTwoThree p = (2 * p.1, 3 * p.2) := rfl

/-- `ratProdScaleTwoThree` preserves $N = \mathrm{Ideal.span}\{(1, 0)\}$. -/
theorem mapsTo_span_one_zero_ratProdScaleTwoThree :
    ∀ x ∈ Ideal.span {((1 : ℚ), (0 : ℚ))},
      ratProdScaleTwoThree x ∈ Ideal.span {((1 : ℚ), (0 : ℚ))} :=
  fun _ hx ↦ Ideal.mul_mem_left _ ((2 : ℚ), (3 : ℚ)) hx

/-- `ratProdScaleTwoThree` preserves $Q = \mathrm{Ideal.span}\{(0, 1)\}$. -/
theorem mapsTo_span_zero_one_ratProdScaleTwoThree :
    ∀ x ∈ Ideal.span {((0 : ℚ), (1 : ℚ))},
      ratProdScaleTwoThree x ∈ Ideal.span {((0 : ℚ), (1 : ℚ))} :=
  fun _ hx ↦ Ideal.mul_mem_left _ ((2 : ℚ), (3 : ℚ)) hx

/-- On $N = \mathrm{Ideal.span}\{(1, 0)\}$, `ratProdScaleTwoThree` has projective determinant
$(2, 1)$. -/
theorem projectiveDet_restrict_span_one_zero_ratProdScaleTwoThree :
    projectiveDet (ratProdScaleTwoThree.restrict mapsTo_span_one_zero_ratProdScaleTwoThree) =
      ((2 : ℚ), (1 : ℚ)) := by
  let π := toSpanSingleton (ℚ × ℚ) (Ideal.span {((1 : ℚ), (0 : ℚ))})
    (TauCeti.spanSingletonGenerator ((1 : ℚ), (0 : ℚ)))
  let σ := (Ideal.span {((1 : ℚ), (0 : ℚ))}).subtype
  have hcomp : π ∘ₗ σ = id :=
    LinearMap.ext (TauCeti.smul_spanSingletonGenerator (e := ((1 : ℚ), (0 : ℚ)))
      (by simp [IsIdempotentElem]))
  have hsplit : σ ∘ₗ ratProdScaleTwoThree.restrict mapsTo_span_one_zero_ratProdScaleTwoThree ∘ₗ π +
      (1 - σ ∘ₗ π) = ((2 : ℚ), (1 : ℚ)) • (id : Module.End (ℚ × ℚ) (ℚ × ℚ)) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_; ext <;> simp [π, σ, mul_comm]
  rw [projectiveDet_eq_det_of_comp_eq_id π σ hcomp, hsplit,
    det_smul, det_id, Module.finrank_self, pow_one, mul_one]

/-- On $Q = \mathrm{Ideal.span}\{(0, 1)\}$, `ratProdScaleTwoThree` has projective determinant
$(1, 3)$. -/
theorem projectiveDet_restrict_span_zero_one_ratProdScaleTwoThree :
    projectiveDet (ratProdScaleTwoThree.restrict mapsTo_span_zero_one_ratProdScaleTwoThree) =
      ((1 : ℚ), (3 : ℚ)) := by
  let π := toSpanSingleton (ℚ × ℚ) (Ideal.span {((0 : ℚ), (1 : ℚ))})
    (TauCeti.spanSingletonGenerator ((0 : ℚ), (1 : ℚ)))
  let σ := (Ideal.span {((0 : ℚ), (1 : ℚ))}).subtype
  have hcomp : π ∘ₗ σ = id :=
    LinearMap.ext (TauCeti.smul_spanSingletonGenerator (e := ((0 : ℚ), (1 : ℚ)))
      (by simp [IsIdempotentElem]))
  have hsplit : σ ∘ₗ ratProdScaleTwoThree.restrict mapsTo_span_zero_one_ratProdScaleTwoThree ∘ₗ π +
      (1 - σ ∘ₗ π) = ((1 : ℚ), (3 : ℚ)) • (id : Module.End (ℚ × ℚ) (ℚ × ℚ)) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_; ext <;> simp [π, σ, mul_comm]
  rw [projectiveDet_eq_det_of_comp_eq_id π σ hcomp, hsplit,
    det_smul, det_id, Module.finrank_self, pow_one, mul_one]

/-- On $M = \mathbb{Q} \times \mathbb{Q}$, `LinearMap.det ratProdScaleTwoThree` equals $(2, 3)$. -/
theorem det_ratProdScaleTwoThree :
    LinearMap.det ratProdScaleTwoThree = ((2 : ℚ), (3 : ℚ)) := by
  rw [ratProdScaleTwoThree_def, det_smul, det_id, Module.finrank_self, pow_one, mul_one]

/-- On $M = \mathbb{Q} \times \mathbb{Q}$, `projectiveDet ratProdScaleTwoThree` equals $(2, 3)$ and
multiplies the projective determinants on $N$ and $Q$. -/
theorem projectiveDet_ratProdScaleTwoThree :
    projectiveDet ratProdScaleTwoThree = ((2 : ℚ), (3 : ℚ)) ∧
      projectiveDet ratProdScaleTwoThree =
        projectiveDet (ratProdScaleTwoThree.restrict mapsTo_span_one_zero_ratProdScaleTwoThree) *
          projectiveDet
            (ratProdScaleTwoThree.restrict mapsTo_span_zero_one_ratProdScaleTwoThree) := by
  have hd : projectiveDet ratProdScaleTwoThree = ((2 : ℚ), (3 : ℚ)) := by
    rw [projectiveDet_eq_det, det_ratProdScaleTwoThree]
  refine ⟨hd, ?_⟩
  rw [hd, projectiveDet_restrict_span_one_zero_ratProdScaleTwoThree,
    projectiveDet_restrict_span_zero_one_ratProdScaleTwoThree]
  ext <;> norm_num

private lemma det_eq_one_of_not_free {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (h : ¬ Module.Free R M) (f : Module.End R M) : LinearMap.det f = 1 := by
  by_contra hne; exact h (Module.Free.of_det_ne_one hne)

/-- Free-totalized `LinearMap.det` defaults to $(1, 1)$ on the non-free summand $N$. -/
theorem det_restrict_span_one_zero_ratProdScaleTwoThree :
    LinearMap.det (ratProdScaleTwoThree.restrict mapsTo_span_one_zero_ratProdScaleTwoThree) = 1 :=
  det_eq_one_of_not_free not_free_span_one_zero_ratProd _

/-- Free-totalized `LinearMap.det` defaults to $(1, 1)$ on the non-free summand $Q$. -/
theorem det_restrict_span_zero_one_ratProdScaleTwoThree :
    LinearMap.det (ratProdScaleTwoThree.restrict mapsTo_span_zero_one_ratProdScaleTwoThree) = 1 :=
  det_eq_one_of_not_free not_free_span_zero_one_ratProd _

/-- Separation witness: `LinearMap.det` fails short-exact multiplicativity on
$R = \mathbb{Q} \times \mathbb{Q}$, whereas `LinearMap.projectiveDet` succeeds. -/
theorem det_ratProdScaleTwoThree_ne_mul_restrict :
    LinearMap.det ratProdScaleTwoThree ≠
      LinearMap.det (ratProdScaleTwoThree.restrict mapsTo_span_one_zero_ratProdScaleTwoThree) *
        LinearMap.det
          (ratProdScaleTwoThree.restrict mapsTo_span_zero_one_ratProdScaleTwoThree) := by
  rw [det_ratProdScaleTwoThree, det_restrict_span_one_zero_ratProdScaleTwoThree,
    det_restrict_span_zero_one_ratProdScaleTwoThree, mul_one]
  intro h; exact absurd (congrArg Prod.fst h) (by norm_num)

end NonFreeProductSeparation

end LinearMap

namespace Module.End

section FiltrationWitnesses

private noncomputable def intProdStepZeroEquiv :
    (intProdStdFiltration 1 ⧸
      (intProdStdFiltration 0).comap (intProdStdFiltration 1).subtype) ≃ₗ[ℤ] ℤ :=
  (Submodule.quotEquivOfEqBot _ (by
    rw [intProdStdFiltration_zero, Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_comap, Submodule.mem_bot, Submodule.coe_subtype] at hx
    exact Subtype.ext hx)).trans
    (LinearEquiv.ofInjective (LinearMap.inl ℤ ℤ ℤ) LinearMap.inl_injective).symm

private noncomputable def intProdStepOneEquiv :
    (intProdStdFiltration 2 ⧸
      (intProdStdFiltration 1).comap (intProdStdFiltration 2).subtype) ≃ₗ[ℤ] ℤ :=
  ((subquotientTopEquiv (intProdStdFiltration 1) rfl).trans
    (Submodule.quotEquivOfEq _ _ (by
      ext ⟨x, y⟩
      simp [intProdStdFiltration_one, Prod.ext_iff, eq_comm]))).trans
    (LinearMap.quotKerEquivOfSurjective (LinearMap.snd ℤ ℤ ℤ) LinearMap.snd_surjective)

/-- Determinant rigidity witness on `ℤ × ℤ`: the `intProdStdFiltration`-unipotent shear
`intProdFlagShear` satisfies `LinearMap.det intProdFlagShear = 1` despite `intProdFlagShear ≠ 1`.
-/
theorem det_intProdFlagShear_eq_one :
    LinearMap.det intProdFlagShear = 1 ∧ intProdFlagShear ≠ 1 := by
  have : ∀ i : Fin 2, Module.Finite ℤ
      (intProdStdFiltration i.succ ⧸
        (intProdStdFiltration i.castSucc).comap (intProdStdFiltration i.succ).subtype) := by
    intro i
    fin_cases i
    · exact Module.Finite.equiv intProdStepZeroEquiv.symm
    · exact Module.Finite.equiv intProdStepOneEquiv.symm
  have : ∀ i : Fin 2, Module.Projective ℤ
      (intProdStdFiltration i.succ ⧸
        (intProdStdFiltration i.castSucc).comap (intProdStdFiltration i.succ).subtype) := by
    intro i
    fin_cases i
    · exact Module.Projective.of_equiv intProdStepZeroEquiv.symm
    · exact Module.Projective.of_equiv intProdStepOneEquiv.symm
  refine ⟨isFiltrationUnipotent_intProdFlagShear.det_eq_one
    isExhaustiveFiltration_intProdStdFiltration, fun h ↦ ?_⟩
  exact intProdFlagShear_sub_one_ne_zero (sub_eq_zero.mpr h)

/-- Universal `[Nontrivial]` positive and negative filtration witnesses on `R₀ × R₀`: over any
nontrivial commutative ring `R₀`, the standard `2`-step filtration `⊥ ≤ R₀ × {0} ≤ ⊤` admits both a
non-identity unipotent shear `(x, y) ↦ (x + y, y)` (with `projectiveDet = 1` and `det = 1`) and a
filtration-preserving diagonal projection `(x, y) ↦ (x, 0)` that fails unipotence and has
`projectiveDet = 0 ≠ 1`. -/
theorem exists_filtration_unipotent_witnesses {R₀ : Type*} [CommRing R₀] [Nontrivial R₀] :
    ∃ F : Fin 3 → Submodule R₀ (R₀ × R₀),
      IsExhaustiveFiltration F ∧
      (∃ u : End R₀ (R₀ × R₀),
        u.IsFiltrationUnipotent F ∧ u ≠ 1 ∧
          LinearMap.projectiveDet u = 1 ∧ LinearMap.det u = 1) ∧
      (∃ g : End R₀ (R₀ × R₀),
        g.PreservesFiltration F ∧ ¬ g.IsFiltrationUnipotent F ∧
          LinearMap.projectiveDet g = 0 ∧ LinearMap.det g ≠ 1) := by
  let F : Fin 3 → Submodule R₀ (R₀ × R₀)
    | 0 => ⊥
    | 1 => LinearMap.range (LinearMap.inl R₀ R₀ R₀)
    | 2 => ⊤
  have hF : IsExhaustiveFiltration F := by
    refine ⟨fun i j hij ↦ ?_, rfl, rfl⟩
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact bot_le | exact le_top | exact absurd hij (by decide)
  let u : End R₀ (R₀ × R₀) :=
    LinearMap.prod (LinearMap.fst R₀ R₀ R₀ + LinearMap.snd R₀ R₀ R₀) (LinearMap.snd R₀ R₀ R₀)
  have hu : u.IsFiltrationUnipotent F := by
    intro i p hp
    fin_cases i
    · change u p - p ∈ F 0
      rcases LinearMap.mem_range.mp hp with ⟨x, rfl⟩
      simp [u, F]
    · change u p - p ∈ F 1
      refine ⟨p.2, ?_⟩
      ext <;> simp [u]
  have hu_ne : u ≠ 1 := by
    intro h
    have h01 := congrArg Prod.fst (LinearMap.congr_fun h (0, 1))
    simp [u] at h01
  let e0 : (F 1 ⧸ (F 0).comap (F 1).subtype) ≃ₗ[R₀] R₀ :=
    (Submodule.quotEquivOfEqBot _ (by
      rw [show F 0 = ⊥ from rfl, Submodule.eq_bot_iff]
      intro x hx
      rw [Submodule.mem_comap, Submodule.mem_bot, Submodule.coe_subtype] at hx
      exact Subtype.ext hx)).trans
      (LinearEquiv.ofInjective (LinearMap.inl R₀ R₀ R₀) LinearMap.inl_injective).symm
  let e1 : (F 2 ⧸ (F 1).comap (F 2).subtype) ≃ₗ[R₀] R₀ :=
    ((subquotientTopEquiv (F 1) rfl).trans
      (Submodule.quotEquivOfEq _ _ (by ext ⟨x, y⟩; simp [F, Prod.ext_iff, eq_comm]))).trans
      (LinearMap.quotKerEquivOfSurjective (LinearMap.snd R₀ R₀ R₀) LinearMap.snd_surjective)
  have : ∀ i : Fin 2, Module.Finite R₀ (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) := by
    intro i
    fin_cases i
    · exact Module.Finite.equiv e0.symm
    · exact Module.Finite.equiv e1.symm
  have : ∀ i : Fin 2,
      Module.Projective R₀ (F i.succ ⧸ (F i.castSucc).comap (F i.succ).subtype) := by
    intro i
    fin_cases i
    · exact Module.Projective.of_equiv e0.symm
    · exact Module.Projective.of_equiv e1.symm
  have hu_pdet : LinearMap.projectiveDet u = 1 :=
    hu.projectiveDet_eq_one hF inferInstance inferInstance
  have hu_det : LinearMap.det u = 1 := hu.det_eq_one hF
  let g : End R₀ (R₀ × R₀) := LinearMap.prod (LinearMap.fst R₀ R₀ R₀) 0
  have hg_pres : g.PreservesFiltration F := by
    intro i p hp
    fin_cases i
    · simp only [F, Submodule.mem_bot] at hp ⊢
      rw [hp, map_zero]
    · rcases LinearMap.mem_range.mp hp with ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · exact Submodule.mem_top
  have hg_not : ¬ g.IsFiltrationUnipotent F := by
    intro h
    have h01 := h 1 (0, 1) Submodule.mem_top
    rcases LinearMap.mem_range.mp h01 with ⟨x, hx⟩
    have hsnd := congrArg Prod.snd hx
    simp [g] at hsnd
  have hg_eq : g = LinearMap.prodBlockEnd (1 : Module.End R₀ R₀) 0 0 (0 : Module.End R₀ R₀) := by
    refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
    simp [g]
  have hg_pdet : LinearMap.projectiveDet g = 0 := by
    rw [hg_eq, LinearMap.projectiveDet_prodBlockEnd_zero_left,
      show LinearMap.projectiveDet (0 : Module.End R₀ R₀) = 0 from by
        rw [LinearMap.projectiveDet_eq_det, LinearMap.det_zero, Module.finrank_self, pow_one],
      mul_zero]
  have hg_det : LinearMap.det g ≠ 1 := by
    rw [← LinearMap.projectiveDet_eq_det, hg_pdet]
    exact zero_ne_one
  exact ⟨F, hF, ⟨u, hu, hu_ne, hu_pdet, hu_det⟩, ⟨g, hg_pres, hg_not, hg_pdet, hg_det⟩⟩

end FiltrationWitnesses

end Module.End
