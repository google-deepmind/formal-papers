module

public import PaperLib.LinearAlgebra.LinearMap.CommutingSquare
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.LinearAlgebra.Trace.Projective

import PaperLib.LinearAlgebra.Eigenspace.Transport
import TauCeti.LinearAlgebra.End.FiniteOrder
import TauCeti.LinearAlgebra.Trace.Prod

/-!
# Block Upper-Triangular Endomorphisms, Traces, and Fixed-Subspace Splitting

Given left `R`-semimodules `V₁` and `V₂`, diagonal endomorphisms `A₁ : Module.End R V₁` and
`A₂ : Module.End R V₂`, and an off-diagonal linear map `C : V₂ →ₗ[R] V₁`, the *block
upper-triangular endomorphism*
`LinearMap.blockUpperTriEnd A₁ A₂ C : Module.End R (V₁ × V₂)` acts by
`(v₁, v₂) ↦ (A₁ v₁ + C v₂, A₂ v₂)`.

While operator traces (`LinearMap.projectiveTrace` over commutative semirings and `LinearMap.trace`
over commutative rings) are unconditionally independent of the off-diagonal coupling `C`, the
fixed subspace (`1`-eigenspace) satisfies the coupled equation `v₁ - A₁ v₁ = C v₂` with
`v₂ ∈ A₂.eigenspace 1`. This module develops:
1. Semiring-level composition laws and canonical `inl` / `snd` intertwiners for
   `LinearMap.blockUpperTriEnd`.
2. Projective and free trace additivity (`projectiveTrace_blockUpperTriEnd` and
   `trace_blockUpperTriEnd`).
3. Coupled `1`-eigenspace characterization, uncoupled (`C = 0`) product splitting, and explicit
   graph isomorphisms when `id - A₁` is an `R`-linear automorphism (or when
   `A₁.eigenspace 1 = ⊥` on finite-dimensional `V₁` over a field `K`, yielding cardinal and
   finite rank equalities).
4. Block diagonalization of semisimple `blockUpperTriEnd A₁ A₂ C` over arbitrary commutative
   rings (`exists_conj_prodMap_of_isSemisimple_blockUpperTriEnd`), eigenspace splitting at every
   scalar `μ : R`, and the coprime finite-order fixed-dimension formula over fields.
5. Sharpness of both hypotheses via the unipotent shear `LinearMap.unipotentShearEnd` over `ℚ`
   (characteristic `0`, infinite order) and `ZMod 2` (order `2` in characteristic `2`).

## Main declarations

* `LinearMap.blockUpperTriEnd`: block upper-triangular endomorphism
  `(v₁, v₂) ↦ (A₁ v₁ + C v₂, A₂ v₂)` on `V₁ × V₂`.
* `LinearMap.projectiveTrace_blockUpperTriEnd`, `LinearMap.trace_blockUpperTriEnd`: projective and
  free trace additivity independent of `C`.
* `LinearMap.mem_eigenspace_one_blockUpperTriEnd_iff`,
  `LinearMap.eigenspaceOneBlockUpperTriZeroEquiv`,
  `LinearMap.finrank_eigenspace_one_blockUpperTriEnd_zero`: coupled fixed-point system and `C = 0`
  splitting.
* `LinearMap.eigenspaceOneBlockUpperTriEquivOfAut`,
  `LinearMap.eigenspaceOneBlockUpperTriEquivOfBot`,
  `LinearMap.rank_eigenspace_one_blockUpperTriEnd_of_eigenspace_bot`,
  `LinearMap.finrank_eigenspace_one_blockUpperTriEnd_of_eigenspace_bot`: graph isomorphism and
  cardinal/finite dimension formulas when `id - A₁` is invertible (`A₁.eigenspace 1 = ⊥`).
* `LinearMap.exists_conj_prodMap_of_isSemisimple_blockUpperTriEnd`,
  `LinearMap.nonempty_eigenspaceBlockUpperTriEquivProd_of_isSemisimple`,
  `LinearMap.finrank_eigenspace_one_blockUpperTriEnd_of_pow_eq_one_of_ne_zero`,
  `LinearMap.finrank_eigenspace_one_blockUpperTriEnd_of_pow_eq_one`: semisimple conjugation to
  `A₁.prodMap A₂` and finite-order fixed-subspace dimension formula.
* `LinearMap.unipotentShearEnd`, `LinearMap.finrank_eigenspace_one_unipotentShearEnd`,
  `LinearMap.unipotentShearEnd_sq_zmod_two`, `LinearMap.not_unipotentShearEnd_pow_eq_one_rat`:
  unipotent shear sharpness witnesses over arbitrary fields, `ZMod 2`, and `ℚ`.
-/

@[expose] public section

namespace LinearMap

/-! ### Semiring-level definition, composition calculus, and canonical intertwiners -/

section Semiring

variable {R V₁ V₂ : Type*} [Semiring R]
  [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]

/-- The *block upper-triangular endomorphism* on `V₁ × V₂` with diagonal blocks
`A₁ : Module.End R V₁` and `A₂ : Module.End R V₂` and off-diagonal block
`C : V₂ →ₗ[R] V₁`, sending `(v₁, v₂)` to `(A₁ v₁ + C v₂, A₂ v₂)`. -/
def blockUpperTriEnd (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) :
    Module.End R (V₁ × V₂) :=
  (A₁.comp (fst R V₁ V₂) + C.comp (snd R V₁ V₂)).prod (A₂.comp (snd R V₁ V₂))

/-- Explicit product-projection formula for `LinearMap.blockUpperTriEnd`. -/
theorem blockUpperTriEnd_def (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) :
    blockUpperTriEnd A₁ A₂ C =
      (A₁.comp (fst R V₁ V₂) + C.comp (snd R V₁ V₂)).prod (A₂.comp (snd R V₁ V₂)) :=
  rfl

/-- Pointwise evaluation of `LinearMap.blockUpperTriEnd A₁ A₂ C` at `x : V₁ × V₂`. -/
@[simp, grind =]
theorem blockUpperTriEnd_apply (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) (x : V₁ × V₂) :
    blockUpperTriEnd A₁ A₂ C x = (A₁ x.1 + C x.2, A₂ x.2) :=
  rfl

/-- Decomposition of `LinearMap.blockUpperTriEnd A₁ A₂ C` into its block-diagonal part
`A₁.prodMap A₂` plus its rank-factored off-diagonal part `inl ∘ₗ C ∘ₗ snd`. -/
theorem blockUpperTriEnd_eq_prodMap_add_inl_comp_snd (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (C : V₂ →ₗ[R] V₁) :
    blockUpperTriEnd A₁ A₂ C =
      A₁.prodMap A₂ + inl R V₁ V₂ ∘ₗ C ∘ₗ snd R V₁ V₂ := by
  ext x <;> simp

/-- When the off-diagonal block vanishes (`C = 0`), `LinearMap.blockUpperTriEnd A₁ A₂ 0` reduces
to `LinearMap.prodMap A₁ A₂`. -/
@[simp]
theorem blockUpperTriEnd_zero_right (A₁ : Module.End R V₁) (A₂ : Module.End R V₂) :
    blockUpperTriEnd A₁ A₂ 0 = prodMap A₁ A₂ := by
  ext x <;> simp

/-- With all three blocks zero, `LinearMap.blockUpperTriEnd 0 0 0` is the zero endomorphism. -/
theorem blockUpperTriEnd_zero :
    blockUpperTriEnd (0 : Module.End R V₁) (0 : Module.End R V₂) 0 = 0 := by
  simp

/-- With identity diagonal blocks and zero off-diagonal block,
`LinearMap.blockUpperTriEnd .id .id 0` is `LinearMap.id`. -/
theorem blockUpperTriEnd_id :
    blockUpperTriEnd (.id : Module.End R V₁) (.id : Module.End R V₂) 0 = .id := by
  simp

/-- Pointwise addition of block upper-triangular endomorphisms adds all three blocks. -/
theorem blockUpperTriEnd_add (A₁ B₁ : Module.End R V₁) (A₂ B₂ : Module.End R V₂)
    (C D : V₂ →ₗ[R] V₁) :
    blockUpperTriEnd A₁ A₂ C + blockUpperTriEnd B₁ B₂ D =
      blockUpperTriEnd (A₁ + B₁) (A₂ + B₂) (C + D) := by
  ext x <;> simp

/-- Composition law for `LinearMap.blockUpperTriEnd` (`LinearMap.comp`). -/
theorem blockUpperTriEnd_comp (A₁ B₁ : Module.End R V₁) (A₂ B₂ : Module.End R V₂)
    (C D : V₂ →ₗ[R] V₁) :
    blockUpperTriEnd A₁ A₂ C ∘ₗ blockUpperTriEnd B₁ B₂ D =
      blockUpperTriEnd (A₁ ∘ₗ B₁) (A₂ ∘ₗ B₂) (A₁ ∘ₗ D + C ∘ₗ B₂) := by
  ext x <;> simp

/-- Endomorphism-ring multiplication law for `LinearMap.blockUpperTriEnd`. -/
theorem blockUpperTriEnd_mul (A₁ B₁ : Module.End R V₁) (A₂ B₂ : Module.End R V₂)
    (C D : V₂ →ₗ[R] V₁) :
    blockUpperTriEnd A₁ A₂ C * blockUpperTriEnd B₁ B₂ D =
      blockUpperTriEnd (A₁ * B₁) (A₂ * B₂) (A₁ ∘ₗ D + C ∘ₗ B₂) :=
  blockUpperTriEnd_comp A₁ B₁ A₂ B₂ C D

/-- The first inclusion `inl : V₁ →ₗ[R] V₁ × V₂` intertwines `A₁` with
`LinearMap.blockUpperTriEnd A₁ A₂ C`. -/
theorem isIntertwining_inl_blockUpperTriEnd (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) :
    IsIntertwining A₁ (blockUpperTriEnd A₁ A₂ C) (inl R V₁ V₂) := by
  ext v₁ <;> simp

/-- The second projection `snd : V₁ × V₂ →ₗ[R] V₂` intertwines
`LinearMap.blockUpperTriEnd A₁ A₂ C` with `A₂`. -/
theorem isIntertwining_snd_blockUpperTriEnd (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) :
    IsIntertwining (blockUpperTriEnd A₁ A₂ C) A₂ (snd R V₁ V₂) := by
  ext x <;> rfl

end Semiring

/-! ### Projective and free trace additivity -/

section ProjectiveTrace

variable {R V₁ V₂ : Type*} [CommSemiring R]
  [AddCommMonoid V₁] [Module R V₁] [Module.Finite R V₁] [Module.Projective R V₁]
  [AddCommMonoid V₂] [Module R V₂] [Module.Finite R V₂] [Module.Projective R V₂]

/-- Over any commutative semiring `R` and finitely generated projective `R`-semimodules
`V₁, V₂`, the projective trace of `LinearMap.blockUpperTriEnd A₁ A₂ C` equals
`projectiveTrace R V₁ A₁ + projectiveTrace R V₂ A₂`, independent of `C`. -/
theorem projectiveTrace_blockUpperTriEnd (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) :
    projectiveTrace R (V₁ × V₂) (blockUpperTriEnd A₁ A₂ C) =
      projectiveTrace R V₁ A₁ + projectiveTrace R V₂ A₂ := by
  rw [blockUpperTriEnd_eq_prodMap_add_inl_comp_snd, map_add, projectiveTrace_prodMap,
    projectiveTrace_cyclic]
  simp [comp_assoc]

end ProjectiveTrace

section FreeTrace

variable {R V₁ V₂ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [Module.Free R V₁] [Module.Finite R V₁]
  [AddCommGroup V₂] [Module R V₂] [Module.Free R V₂] [Module.Finite R V₂]

/-- Over a commutative ring `R` and finitely generated free `R`-modules `V₁, V₂`, the trace of
`LinearMap.blockUpperTriEnd A₁ A₂ C` equals `trace R V₁ A₁ + trace R V₂ A₂`, independent
of `C`. -/
theorem trace_blockUpperTriEnd (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) :
    trace R (V₁ × V₂) (blockUpperTriEnd A₁ A₂ C) =
      trace R V₁ A₁ + trace R V₂ A₂ := by
  rw [blockUpperTriEnd_eq_prodMap_add_inl_comp_snd]
  exact trace_prodMap_add_inl_comp_snd A₁ A₂ C

end FreeTrace

/-! ### Coupled fixed-point equation, `C = 0` splitting, and graph isomorphism -/

section EigenspaceCommRing

variable {R V₁ V₂ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- Coupled fixed-point characterization: `x ∈ (blockUpperTriEnd A₁ A₂ C).eigenspace 1` if and
only if `x.1 - A₁ x.1 = C x.2` and `x.2 ∈ A₂.eigenspace 1`. -/
theorem mem_eigenspace_one_blockUpperTriEnd_iff (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (C : V₂ →ₗ[R] V₁) (x : V₁ × V₂) :
    x ∈ (blockUpperTriEnd A₁ A₂ C).eigenspace 1 ↔
      x.1 - A₁ x.1 = C x.2 ∧ x.2 ∈ A₂.eigenspace 1 := by
  rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff, one_smul, one_smul,
    Prod.ext_iff, blockUpperTriEnd_apply]
  dsimp only
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₂⟩⟩
  · calc
      x.1 - A₁ x.1 = (A₁ x.1 + C x.2) - A₁ x.1 := by rw [h₁]
      _ = C x.2 := add_sub_cancel_left _ _
  · calc
      A₁ x.1 + C x.2 = A₁ x.1 + (x.1 - A₁ x.1) := by rw [h₁]
      _ = x.1 := add_sub_cancel _ _

private lemma mem_eigenspace_one_blockUpperTriEnd_zero_iff (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (x : V₁ × V₂) :
    x ∈ (blockUpperTriEnd A₁ A₂ 0).eigenspace 1 ↔
      x.1 ∈ A₁.eigenspace 1 ∧ x.2 ∈ A₂.eigenspace 1 := by
  rw [blockUpperTriEnd_zero_right, Module.End.eigenspace_prodMap, Submodule.mem_prod]

/-- When `C = 0`, the `1`-eigenspace of `LinearMap.blockUpperTriEnd A₁ A₂ 0` splits canonically
as `A₁.eigenspace 1 × A₂.eigenspace 1`. -/
def eigenspaceOneBlockUpperTriZeroEquiv (A₁ : Module.End R V₁) (A₂ : Module.End R V₂) :
    (blockUpperTriEnd A₁ A₂ 0).eigenspace 1 ≃ₗ[R]
      A₁.eigenspace 1 × A₂.eigenspace 1 where
  toFun x :=
    (⟨x.val.1, by exact ((mem_eigenspace_one_blockUpperTriEnd_zero_iff A₁ A₂ x.val).mp
        x.property).1⟩,
     ⟨x.val.2, by exact ((mem_eigenspace_one_blockUpperTriEnd_zero_iff A₁ A₂ x.val).mp
         x.property).2⟩)
  invFun y := ⟨(y.1.val, y.2.val), by
    exact (mem_eigenspace_one_blockUpperTriEnd_zero_iff A₁ A₂ (y.1.val, y.2.val)).mpr
      ⟨y.1.property, y.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercing the first coordinate of `LinearMap.eigenspaceOneBlockUpperTriZeroEquiv A₁ A₂ x` to
`V₁` extracts `x.1.1`. -/
@[simp, grind =]
theorem coe_fst_eigenspaceOneBlockUpperTriZeroEquiv_apply (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (x : (blockUpperTriEnd A₁ A₂ 0).eigenspace 1) :
    ((eigenspaceOneBlockUpperTriZeroEquiv A₁ A₂ x).1 : V₁) = x.val.1 :=
  rfl

/-- Coercing the second coordinate of `LinearMap.eigenspaceOneBlockUpperTriZeroEquiv A₁ A₂ x` to
`V₂` extracts `x.1.2`. -/
@[simp, grind =]
theorem coe_snd_eigenspaceOneBlockUpperTriZeroEquiv_apply (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (x : (blockUpperTriEnd A₁ A₂ 0).eigenspace 1) :
    ((eigenspaceOneBlockUpperTriZeroEquiv A₁ A₂ x).2 : V₂) = x.val.2 :=
  rfl

/-- Explicit coerced inverse evaluation formula for
`LinearMap.eigenspaceOneBlockUpperTriZeroEquiv`. -/
@[simp, grind =]
theorem coe_eigenspaceOneBlockUpperTriZeroEquiv_symm_apply (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (y : A₁.eigenspace 1 × A₂.eigenspace 1) :
    ((eigenspaceOneBlockUpperTriZeroEquiv A₁ A₂).symm y : V₁ × V₂) = (y.1.val, y.2.val) :=
  rfl

private lemma graph_mem_eigenspace_one_of_aut (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) (e : V₁ ≃ₗ[R] V₁) (he : e.toLinearMap = .id - A₁)
    (v₂ : A₂.eigenspace 1) :
    (e.symm (C v₂.val), v₂.val) ∈ (blockUpperTriEnd A₁ A₂ C).eigenspace 1 := by
  rw [mem_eigenspace_one_blockUpperTriEnd_iff]
  have happ : e (e.symm (C v₂.val)) = e.symm (C v₂.val) - A₁ (e.symm (C v₂.val)) :=
    DFunLike.congr_fun he (e.symm (C v₂.val))
  exact ⟨happ.symm.trans (e.apply_symm_apply (C v₂.val)), v₂.property⟩

/-- Graph isomorphism on `1`-eigenspaces when `id - A₁` is realized by an `R`-linear
automorphism `e : V₁ ≃ₗ[R] V₁` (`e.toLinearMap = LinearMap.id - A₁`):
`v₂ ↦ (e.symm (C v₂), v₂)` identifies `A₂.eigenspace 1` with
`(blockUpperTriEnd A₁ A₂ C).eigenspace 1` with inverse `(v₁, v₂) ↦ v₂`. -/
def eigenspaceOneBlockUpperTriEquivOfAut (A₁ : Module.End R V₁) (A₂ : Module.End R V₂)
    (C : V₂ →ₗ[R] V₁) (e : V₁ ≃ₗ[R] V₁) (he : e.toLinearMap = .id - A₁) :
    A₂.eigenspace 1 ≃ₗ[R] (blockUpperTriEnd A₁ A₂ C).eigenspace 1 where
  toFun v₂ := ⟨(e.symm (C v₂.val), v₂.val), by
    exact graph_mem_eigenspace_one_of_aut A₁ A₂ C e he v₂⟩
  invFun x := ⟨x.val.2, by
    exact ((mem_eigenspace_one_blockUpperTriEnd_iff A₁ A₂ C x.val).mp x.property).2⟩
  left_inv v₂ := by ext; rfl
  right_inv x := by
    have hx : x.val.1 - A₁ x.val.1 = C x.val.2 :=
      ((mem_eigenspace_one_blockUpperTriEnd_iff A₁ A₂ C x.val).mp x.property).1
    have hex : e x.val.1 = x.val.1 - A₁ x.val.1 := DFunLike.congr_fun he x.val.1
    apply Subtype.ext
    refine Prod.ext ?_ rfl
    dsimp only
    rw [← hx, ← hex, e.symm_apply_apply]
  map_add' _ _ := by ext <;> simp
  map_smul' _ _ := by ext <;> simp

/-- Explicit coerced graph formula for `LinearMap.eigenspaceOneBlockUpperTriEquivOfAut`. -/
@[simp, grind =]
theorem coe_eigenspaceOneBlockUpperTriEquivOfAut_apply (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (C : V₂ →ₗ[R] V₁) (e : V₁ ≃ₗ[R] V₁)
    (he : e.toLinearMap = .id - A₁) (v₂ : A₂.eigenspace 1) :
    (eigenspaceOneBlockUpperTriEquivOfAut A₁ A₂ C e he v₂ : V₁ × V₂) =
      (e.symm (C v₂.val), v₂.val) :=
  rfl

/-- Coercing the inverse of `LinearMap.eigenspaceOneBlockUpperTriEquivOfAut` at `x` to `V₂`
projects onto `x.1.2`. -/
@[simp, grind =]
theorem coe_eigenspaceOneBlockUpperTriEquivOfAut_symm_apply (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (C : V₂ →ₗ[R] V₁) (e : V₁ ≃ₗ[R] V₁)
    (he : e.toLinearMap = .id - A₁) (x : (blockUpperTriEnd A₁ A₂ C).eigenspace 1) :
    ((eigenspaceOneBlockUpperTriEquivOfAut A₁ A₂ C e he).symm x : V₂) = x.val.2 :=
  rfl

end EigenspaceCommRing

/-! ### Graph isomorphism and cardinal/finite rank formulas over fields -/

section EigenspaceBotField

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-- On a finite-dimensional vector space `V₁` over a field `K`, `id - A₁` is bijective whenever
`A₁.eigenspace 1 = ⊥`. -/
theorem bijective_id_sub_of_eigenspace_one_eq_bot [FiniteDimensional K V₁]
    {A₁ : Module.End K V₁} (hA₁ : A₁.eigenspace 1 = ⊥) :
    Function.Bijective ((.id : Module.End K V₁) - A₁) := by
  have hinj : Function.Injective ((.id : Module.End K V₁) - A₁) := by
    rw [← ker_eq_bot, eq_bot_iff]
    intro v₁ hv₁
    have hfix : v₁ ∈ A₁.eigenspace 1 := by
      rw [Module.End.mem_eigenspace_iff, one_smul]
      exact (sub_eq_zero.mp (mem_ker.mp hv₁)).symm
    rwa [hA₁, Submodule.mem_bot] at hfix
  exact ⟨hinj, surjective_of_injective hinj⟩

/-- Over a field `K` with `V₁` finite-dimensional and `V₂` arbitrary, if
`A₁.eigenspace 1 = ⊥` then `id - A₁` is an automorphism of `V₁`, inducing a canonical
`K`-linear isomorphism `A₂.eigenspace 1 ≃ₗ[K] (blockUpperTriEnd A₁ A₂ C).eigenspace 1`. -/
noncomputable def eigenspaceOneBlockUpperTriEquivOfBot [FiniteDimensional K V₁]
    (A₁ : Module.End K V₁) (A₂ : Module.End K V₂) (C : V₂ →ₗ[K] V₁)
    (hA₁ : A₁.eigenspace 1 = ⊥) :
    A₂.eigenspace 1 ≃ₗ[K] (blockUpperTriEnd A₁ A₂ C).eigenspace 1 :=
  eigenspaceOneBlockUpperTriEquivOfAut A₁ A₂ C
    (LinearEquiv.ofBijective ((.id : Module.End K V₁) - A₁)
      (bijective_id_sub_of_eigenspace_one_eq_bot hA₁))
    rfl

/-- Explicit definition of `LinearMap.eigenspaceOneBlockUpperTriEquivOfBot` via
`LinearMap.eigenspaceOneBlockUpperTriEquivOfAut`. -/
theorem eigenspaceOneBlockUpperTriEquivOfBot_def [FiniteDimensional K V₁]
    (A₁ : Module.End K V₁) (A₂ : Module.End K V₂) (C : V₂ →ₗ[K] V₁)
    (hA₁ : A₁.eigenspace 1 = ⊥) :
    eigenspaceOneBlockUpperTriEquivOfBot A₁ A₂ C hA₁ =
      eigenspaceOneBlockUpperTriEquivOfAut A₁ A₂ C
        (LinearEquiv.ofBijective ((.id : Module.End K V₁) - A₁)
          (bijective_id_sub_of_eigenspace_one_eq_bot hA₁))
        rfl :=
  rfl

/-- The second coordinate of `LinearMap.eigenspaceOneBlockUpperTriEquivOfBot A₁ A₂ C hA₁ v₂`
is `v₂.1`. -/
@[simp, grind =]
theorem snd_coe_eigenspaceOneBlockUpperTriEquivOfBot_apply [FiniteDimensional K V₁]
    (A₁ : Module.End K V₁) (A₂ : Module.End K V₂) (C : V₂ →ₗ[K] V₁)
    (hA₁ : A₁.eigenspace 1 = ⊥) (v₂ : A₂.eigenspace 1) :
    (eigenspaceOneBlockUpperTriEquivOfBot A₁ A₂ C hA₁ v₂ : V₁ × V₂).2 = v₂.val :=
  rfl

/-- Coercing the inverse of `LinearMap.eigenspaceOneBlockUpperTriEquivOfBot` at `x` to `V₂`
projects onto `x.1.2`. -/
@[simp, grind =]
theorem coe_eigenspaceOneBlockUpperTriEquivOfBot_symm_apply [FiniteDimensional K V₁]
    (A₁ : Module.End K V₁) (A₂ : Module.End K V₂) (C : V₂ →ₗ[K] V₁)
    (hA₁ : A₁.eigenspace 1 = ⊥) (x : (blockUpperTriEnd A₁ A₂ C).eigenspace 1) :
    ((eigenspaceOneBlockUpperTriEquivOfBot A₁ A₂ C hA₁).symm x : V₂) = x.val.2 :=
  rfl

end EigenspaceBotField

section EigenspaceBotRank

universe v

/-- Over a field `K` with `V₁` finite-dimensional and `V₂` an arbitrary `K`-vector space (not
necessarily finite-dimensional), `A₁.eigenspace 1 = ⊥` implies equality of cardinal ranks
`Module.rank K ((blockUpperTriEnd A₁ A₂ C).eigenspace 1) = Module.rank K (A₂.eigenspace 1)`.
-/
theorem rank_eigenspace_one_blockUpperTriEnd_of_eigenspace_bot {K : Type*} {V₁ V₂ : Type v}
    [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] (A₁ : Module.End K V₁) (A₂ : Module.End K V₂)
    (C : V₂ →ₗ[K] V₁) (hA₁ : A₁.eigenspace 1 = ⊥) :
    Module.rank K ((blockUpperTriEnd A₁ A₂ C).eigenspace 1) =
      Module.rank K (A₂.eigenspace 1) :=
  (eigenspaceOneBlockUpperTriEquivOfBot A₁ A₂ C hA₁).symm.rank_eq

end EigenspaceBotRank

section EigenspaceFinrankField

variable {K V₁ V₂ : Type*} [Field K]
  [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂]

/-- When `C = 0` over a field `K` with `V₁, V₂` finite-dimensional, the `1`-eigenspace dimension
of `LinearMap.blockUpperTriEnd A₁ A₂ 0` is the sum of the diagonal `1`-eigenspace dimensions. -/
theorem finrank_eigenspace_one_blockUpperTriEnd_zero [FiniteDimensional K V₂]
    (A₁ : Module.End K V₁) (A₂ : Module.End K V₂) :
    Module.finrank K ((blockUpperTriEnd A₁ A₂ 0).eigenspace 1) =
      Module.finrank K (A₁.eigenspace 1) + Module.finrank K (A₂.eigenspace 1) := by
  rw [(eigenspaceOneBlockUpperTriZeroEquiv A₁ A₂).finrank_eq, Module.finrank_prod]

/-- Over a field `K` with `V₁` finite-dimensional and `V₂` arbitrary, if
`A₁.eigenspace 1 = ⊥` then
`finrank K ((blockUpperTriEnd A₁ A₂ C).eigenspace 1) = finrank K (A₂.eigenspace 1)` for every
`A₂` and `C` (with both sides equal to `0` when `A₂.eigenspace 1` is infinite-dimensional). -/
theorem finrank_eigenspace_one_blockUpperTriEnd_of_eigenspace_bot (A₁ : Module.End K V₁)
    (A₂ : Module.End K V₂) (C : V₂ →ₗ[K] V₁) (hA₁ : A₁.eigenspace 1 = ⊥) :
    Module.finrank K ((blockUpperTriEnd A₁ A₂ C).eigenspace 1) =
      Module.finrank K (A₂.eigenspace 1) :=
  (eigenspaceOneBlockUpperTriEquivOfBot A₁ A₂ C hA₁).symm.finrank_eq

end EigenspaceFinrankField

/-! ### Semisimple block diagonalization and coprime finite-order dimension formula -/

section SemisimpleCommRing

variable {R V₁ V₂ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

private lemma ker_snd_mem_invtSubmodule_blockUpperTriEnd (A₁ : Module.End R V₁)
    (A₂ : Module.End R V₂) (C : V₂ →ₗ[R] V₁) :
    ker (snd R V₁ V₂) ∈ (blockUpperTriEnd A₁ A₂ C).invtSubmodule := by
  rw [Module.End.mem_invtSubmodule]
  intro x hx
  have hx2 : x.2 = 0 := hx
  simp [hx2]

private lemma bijective_snd_comp_subtype_of_isCompl_ker_snd {q : Submodule R (V₁ × V₂)}
    (hpq : IsCompl (ker (snd R V₁ V₂)) q) :
    Function.Bijective ((snd R V₁ V₂).comp q.subtype) := by
  refine ⟨?_, fun v₂ ↦ ?_⟩
  · rw [← ker_eq_bot, eq_bot_iff]
    intro x hx
    have hxker : (x : V₁ × V₂) ∈ ker (snd R V₁ V₂) := mem_ker.mpr (mem_ker.mp hx)
    have hxbot : (x : V₁ × V₂) ∈ (⊥ : Submodule R (V₁ × V₂)) :=
      hpq.inf_eq_bot ▸ ⟨hxker, x.property⟩
    exact Subtype.ext ((Submodule.mem_bot R).mp hxbot)
  · have htop : (0, v₂) ∈ ker (snd R V₁ V₂) ⊔ q := hpq.sup_eq_top.symm ▸ trivial
    obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp htop
    refine ⟨⟨w, hw⟩, ?_⟩
    have hsnd := congrArg Prod.snd huw
    have hu0 : u.2 = 0 := mem_ker.mp hu
    simpa [hu0] using hsnd

/-- Over any commutative ring `R` and `R`-modules `V₁, V₂`, if `blockUpperTriEnd A₁ A₂ C` is
a semisimple endomorphism, then it is conjugate via an `R`-linear automorphism of `V₁ × V₂`
to the block-diagonal product `A₁.prodMap A₂`. -/
theorem exists_conj_prodMap_of_isSemisimple_blockUpperTriEnd {A₁ : Module.End R V₁}
    {A₂ : Module.End R V₂} {C : V₂ →ₗ[R] V₁}
    (hss : (blockUpperTriEnd A₁ A₂ C).IsSemisimple) :
    ∃ e : (V₁ × V₂) ≃ₗ[R] (V₁ × V₂),
      e.conj (A₁.prodMap A₂) = blockUpperTriEnd A₁ A₂ C := by
  let p : Submodule R (V₁ × V₂) := ker (snd R V₁ V₂)
  have hp : p ∈ (blockUpperTriEnd A₁ A₂ C).invtSubmodule :=
    ker_snd_mem_invtSubmodule_blockUpperTriEnd A₁ A₂ C
  obtain ⟨q, hq, hpq⟩ := Module.End.isSemisimple_iff.mp hss p hp
  have hq_inv : ∀ x ∈ q, blockUpperTriEnd A₁ A₂ C x ∈ q :=
    (Module.End.mem_invtSubmodule _).mp hq
  let eP : V₁ ≃ₗ[R] p :=
    { toFun := fun v₁ ↦ ⟨(v₁, 0), rfl⟩
      invFun := fun x ↦ x.val.1
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.property.symm)
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let eQ : q ≃ₗ[R] V₂ :=
    LinearEquiv.ofBijective ((snd R V₁ V₂).comp q.subtype)
      (bijective_snd_comp_subtype_of_isCompl_ker_snd hpq)
  let e : (V₁ × V₂) ≃ₗ[R] (V₁ × V₂) :=
    (eP.prodCongr eQ.symm).trans (Submodule.prodEquivOfIsCompl p q hpq)
  have he_apply : ∀ v₁ : V₁, ∀ v₂ : V₂,
      e (v₁, v₂) = (v₁, 0) + (eQ.symm v₂ : V₁ × V₂) :=
    fun _ _ ↦ rfl
  have heQ_intertwine : ∀ v₂ : V₂,
      blockUpperTriEnd A₁ A₂ C (eQ.symm v₂ : V₁ × V₂) =
        (eQ.symm (A₂ v₂) : V₁ × V₂) := by
    intro v₂
    let y : q :=
      ⟨blockUpperTriEnd A₁ A₂ C (eQ.symm v₂ : V₁ × V₂), hq_inv _ (eQ.symm v₂).property⟩
    have hy : eQ y = A₂ v₂ := by
      change (blockUpperTriEnd A₁ A₂ C (eQ.symm v₂ : V₁ × V₂)).2 = A₂ v₂
      rw [blockUpperTriEnd_apply]
      exact congrArg A₂ (eQ.apply_symm_apply v₂)
    exact congrArg Subtype.val ((eQ.symm_apply_apply y).symm.trans (congrArg eQ.symm hy))
  have hcomm : ∀ x : V₁ × V₂,
      e ((A₁.prodMap A₂) x) = blockUpperTriEnd A₁ A₂ C (e x) := by
    rintro ⟨v₁, v₂⟩
    rw [prodMap_apply, he_apply, he_apply, map_add, heQ_intertwine]
    have hinl : blockUpperTriEnd A₁ A₂ C (v₁, 0) = (A₁ v₁, 0) := by simp
    rw [hinl]
  refine ⟨e, LinearMap.ext fun z ↦ ?_⟩
  rw [LinearEquiv.conj_apply_apply, hcomm (e.symm z), e.apply_symm_apply]

/-- Over any commutative ring `R`, if `blockUpperTriEnd A₁ A₂ C` is semisimple then its
`μ`-eigenspace is `R`-linearly isomorphic to `A₁.eigenspace μ × A₂.eigenspace μ` at every
scalar `μ : R`. -/
theorem nonempty_eigenspaceBlockUpperTriEquivProd_of_isSemisimple {A₁ : Module.End R V₁}
    {A₂ : Module.End R V₂} {C : V₂ →ₗ[R] V₁}
    (hss : (blockUpperTriEnd A₁ A₂ C).IsSemisimple) (μ : R) :
    Nonempty ((blockUpperTriEnd A₁ A₂ C).eigenspace μ ≃ₗ[R]
      (A₁.eigenspace μ × A₂.eigenspace μ)) := by
  obtain ⟨e, he⟩ := exists_conj_prodMap_of_isSemisimple_blockUpperTriEnd hss
  rw [← he]
  exact ⟨(Module.End.genEigenspaceConjEquiv e (A₁.prodMap A₂) μ 1).symm.trans
    (Module.End.genEigenspaceProdEquiv A₁ A₂ μ 1)⟩

end SemisimpleCommRing

section SemisimpleField

variable {K V₁ V₂ : Type*} [Field K]
  [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]

/-- Over a field `K` with `V₁, V₂` finite-dimensional, any semisimple
`LinearMap.blockUpperTriEnd A₁ A₂ C` satisfies
`finrank K ((blockUpperTriEnd A₁ A₂ C).eigenspace μ) =
  finrank K (A₁.eigenspace μ) + finrank K (A₂.eigenspace μ)` for every `μ : K`. -/
theorem finrank_eigenspace_blockUpperTriEnd_of_isSemisimple {A₁ : Module.End K V₁}
    {A₂ : Module.End K V₂} {C : V₂ →ₗ[K] V₁}
    (hss : (blockUpperTriEnd A₁ A₂ C).IsSemisimple) (μ : K) :
    Module.finrank K ((blockUpperTriEnd A₁ A₂ C).eigenspace μ) =
      Module.finrank K (A₁.eigenspace μ) + Module.finrank K (A₂.eigenspace μ) := by
  obtain ⟨φ⟩ := nonempty_eigenspaceBlockUpperTriEquivProd_of_isSemisimple hss μ
  rw [φ.finrank_eq, Module.finrank_prod]

/-- Over a field `K` with `V₁, V₂` finite-dimensional, if `blockUpperTriEnd A₁ A₂ C ^ n = 1`
for an exponent `n : ℕ` invertible in `K` (`(n : K) ≠ 0`), then its `1`-eigenspace dimension
equals `finrank K (A₁.eigenspace 1) + finrank K (A₂.eigenspace 1)` regardless of `C`. -/
theorem finrank_eigenspace_one_blockUpperTriEnd_of_pow_eq_one_of_ne_zero (A₁ : Module.End K V₁)
    (A₂ : Module.End K V₂) (C : V₂ →ₗ[K] V₁) {n : ℕ} (hn : (n : K) ≠ 0)
    (hpow : blockUpperTriEnd A₁ A₂ C ^ n = 1) :
    Module.finrank K ((blockUpperTriEnd A₁ A₂ C).eigenspace 1) =
      Module.finrank K (A₁.eigenspace 1) + Module.finrank K (A₂.eigenspace 1) :=
  finrank_eigenspace_blockUpperTriEnd_of_isSemisimple
    (Module.End.isSemisimple_of_pow_eq_one hn hpow) 1

/-- Over a field `K` of characteristic zero with `V₁, V₂` finite-dimensional, if
`blockUpperTriEnd A₁ A₂ C ^ n = 1` for some `0 < n`, then its `1`-eigenspace dimension equals
`finrank K (A₁.eigenspace 1) + finrank K (A₂.eigenspace 1)` regardless of `C`. -/
theorem finrank_eigenspace_one_blockUpperTriEnd_of_pow_eq_one [CharZero K]
    (A₁ : Module.End K V₁) (A₂ : Module.End K V₂) (C : V₂ →ₗ[K] V₁) {n : ℕ}
    (hn : 0 < n) (hpow : blockUpperTriEnd A₁ A₂ C ^ n = 1) :
    Module.finrank K ((blockUpperTriEnd A₁ A₂ C).eigenspace 1) =
      Module.finrank K (A₁.eigenspace 1) + Module.finrank K (A₂.eigenspace 1) :=
  finrank_eigenspace_one_blockUpperTriEnd_of_pow_eq_one_of_ne_zero A₁ A₂ C
    (Nat.cast_ne_zero.mpr hn.ne') hpow

end SemisimpleField

/-! ### Unipotent shear sharpness witnesses -/

section UnipotentShear

/-- The standard unipotent shear `(x, y) ↦ (x + y, y)` on `R × R`, realized as
`LinearMap.blockUpperTriEnd .id .id .id`. -/
def unipotentShearEnd (R : Type*) [Semiring R] : Module.End R (R × R) :=
  blockUpperTriEnd .id .id .id

/-- Unfolding formula for `LinearMap.unipotentShearEnd`. -/
theorem unipotentShearEnd_def (R : Type*) [Semiring R] :
    unipotentShearEnd R = blockUpperTriEnd .id .id .id :=
  rfl

/-- Pointwise evaluation of `LinearMap.unipotentShearEnd R` sends `x : R × R` to
`(x.1 + x.2, x.2)`. -/
@[simp, grind =]
theorem unipotentShearEnd_apply {R : Type*} [Semiring R] (x : R × R) :
    unipotentShearEnd R x = (x.1 + x.2, x.2) :=
  rfl

/-- Iterating `LinearMap.unipotentShearEnd R` `n` times sends `(x, y)` to `(x + n • y, y)`. -/
@[simp]
theorem unipotentShearEnd_pow_apply {R : Type*} [Semiring R] (n : ℕ) (x : R × R) :
    (unipotentShearEnd R ^ n) x = (x.1 + n • x.2, x.2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, unipotentShearEnd_apply, add_assoc, ← succ_nsmul]

/-- Over any commutative ring `R`, the `1`-eigenspace of `LinearMap.unipotentShearEnd R` is the
horizontal axis `ker (snd R R R) = R × {0}`. -/
theorem eigenspace_one_unipotentShearEnd (R : Type*) [CommRing R] :
    (unipotentShearEnd R).eigenspace 1 = ker (snd R R R) := by
  ext ⟨x, y⟩
  rw [unipotentShearEnd_def, mem_eigenspace_one_blockUpperTriEnd_iff]
  simp [eq_comm]

/-- Over any field `K`, the `1`-eigenspace of `LinearMap.unipotentShearEnd K` has dimension `1`. -/
theorem finrank_eigenspace_one_unipotentShearEnd (K : Type*) [Field K] :
    Module.finrank K ((unipotentShearEnd K).eigenspace 1) = 1 := by
  have heq : (unipotentShearEnd K).eigenspace 1 = range (inl K K K) := by
    rw [eigenspace_one_unipotentShearEnd, range_inl]
  rw [heq, finrank_range_of_inj (inl_injective (R := K) (M := K) (M₂ := K)), Module.finrank_self]

/-- Sharpness over any field `K`: the `1`-eigenspace dimension `1` of `unipotentShearEnd K` strictly
differs from the sum `1 + 1 = 2` of the `1`-eigenspace dimensions of its diagonal blocks `id`. -/
theorem finrank_eigenspace_one_unipotentShearEnd_ne_add (K : Type*) [Field K] :
    Module.finrank K ((unipotentShearEnd K).eigenspace 1) ≠
      Module.finrank K (Module.End.eigenspace (.id : Module.End K K) 1) +
        Module.finrank K (Module.End.eigenspace (.id : Module.End K K) 1) := by
  have hid : Module.End.eigenspace (.id : Module.End K K) 1 = ⊤ := by
    ext x
    simp
  rw [finrank_eigenspace_one_unipotentShearEnd, hid, finrank_top, Module.finrank_self]
  decide

/-- Positive-characteristic sharpness witness: over `ZMod 2`, `unipotentShearEnd (ZMod 2)` has
finite order `2` (`unipotentShearEnd (ZMod 2) ^ 2 = 1`), showing that `(n : K) ≠ 0` cannot be
omitted in `finrank_eigenspace_one_blockUpperTriEnd_of_pow_eq_one_of_ne_zero`. -/
theorem unipotentShearEnd_sq_zmod_two :
    unipotentShearEnd (ZMod 2) ^ 2 = 1 := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  rw [unipotentShearEnd_pow_apply, two_nsmul, CharTwo.add_self_eq_zero, add_zero]
  rfl

/-- Characteristic-zero sharpness witness: over `ℚ`, no positive power of `unipotentShearEnd ℚ`
equals `1`, showing that the finite-order hypothesis `blockUpperTriEnd A₁ A₂ C ^ n = 1` cannot
be omitted in `finrank_eigenspace_one_blockUpperTriEnd_of_pow_eq_one`. -/
theorem not_unipotentShearEnd_pow_eq_one_rat :
    ∀ n > 0, unipotentShearEnd ℚ ^ n ≠ 1 := by
  intro n hn hpow
  have h01 := congrArg Prod.fst (DFunLike.congr_fun hpow ((0 : ℚ), (1 : ℚ)))
  simp only [unipotentShearEnd_pow_apply, zero_add, nsmul_eq_mul, mul_one,
    one_apply_eq_self, Nat.cast_eq_zero] at h01
  exact hn.ne' h01

end UnipotentShear

end LinearMap
