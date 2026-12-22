module

public import PaperLib.RingTheory.OreLocalization.GoldieRing
public import PaperLib.RingTheory.SimpleRing.Corner

import Mathlib.Data.Set.Finite.Lattice

/-!
# Nonsingularity of Simple Rings, the Johnson–Lam Criterion, and the Hart–Koh Theorem

This module (`PaperLib.RingTheory.LocalRing.Semilocal.UniformSimple`) establishes the structural
Goldie-theoretic criteria linking simple unital rings, nonsingular modules, uniform submodules,
and finite Goldie dimension:

1. **Nonsingularity of simple unital rings**:
   - Every simple unital ring $R$ has trivial left and right singular ideals
     (`PaperLib.IsSimpleRing.isLeftNonsingular`, `PaperLib.IsSimpleRing.isRightNonsingular`),
     since $Z({}_R R)$ is a two-sided ideal (`Module.instIsTwoSidedSingularSubmoduleSelf`) that
     cannot contain $1 \in R$.
2. **Johnson–Lam Goldie criterion**:
   - Any left (resp. right) nonsingular ring whose regular module has finite Goldie dimension
     satisfies the ascending chain condition on left (resp. right) annihilator ideals and is
     therefore a left (resp. right) Goldie ring
     (`PaperLib.Ring.IsLeftNonsingular.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim`,
     `PaperLib.Ring.IsLeftNonsingular.isLeftGoldieRing_of_hasFiniteGoldieDim`,
     `PaperLib.Ring.IsRightNonsingular.hasRightAnnihilatorACC_of_hasFiniteGoldieDim`,
     `PaperLib.Ring.IsRightNonsingular.isRightGoldieRing_of_hasFiniteGoldieDim`).
3. **Uniform submodules, quantitative finite-sum bounds in nonsingular modules, and the Hart–Koh
   theorem**:
   - Ambient lattice characterization of uniform submodules
     (`PaperLib.Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot`), invariance of
     `Module.uniformDim` and `Module.HasFiniteGoldieDim` along essential monomorphisms
     (`PaperLib.IsEssential.uniformDim_eq_of_injective`,
     `PaperLib.IsEssential.hasFiniteGoldieDim_iff_of_injective`), quantitative `+ 1` uniform
     dimension bound and stability of `Module.HasFiniteGoldieDim` under products with a uniform
     module (`PaperLib.Module.IsUniform.uniformDim_prod_le_add_one`,
     `PaperLib.Module.HasFiniteGoldieDim.prod_of_isUniform`), and quantitative subadditivity and
     finite Goldie dimension of any finite supremum of uniform submodules inside a nonsingular
     module (`PaperLib.Module.IsNonsingular.uniformDim_sup_le_add_one_of_isUniform`,
     `PaperLib.Module.IsNonsingular.hasFiniteGoldieDim_sup_of_isUniform`,
     `PaperLib.Module.IsNonsingular.uniformDim_biSup_le_card_of_isUniform`,
     `PaperLib.Module.IsNonsingular.hasFiniteGoldieDim_biSup_of_isUniform`).
   - **Hart–Koh Theorem**: a simple unital ring containing a uniform left (resp. right) ideal is
     left (resp. right) Goldie (`PaperLib.IsSimpleRing.isLeftGoldieRing_of_exists_isUniform`,
     `PaperLib.IsSimpleRing.isRightGoldieRing_of_exists_isUniform`,
     `PaperLib.IsSimpleRing.isRightGoldieRing_of_exists_uniform_rightIdeal`).
4. **Concrete `[Nontrivial]` witnesses**:
   - Existence of uniform left and right ideals on $M_2(\mathbb{Q})$
     (`PaperLib.exists_isUniform_leftIdeal_matrix_two_rat`,
     `PaperLib.exists_isUniform_rightIdeal_matrix_two_rat`) and failure of finite left and right
     Goldie dimension, the left and right Goldie properties, and existence of uniform left and
     right ideals in the simple non-Artinian colimit `DyadicMatrixDirectLimit`
     (`PaperLib.not_hasFiniteGoldieDim_dyadicMatrixDirectLimit`,
     `PaperLib.not_isLeftGoldieRing_dyadicMatrixDirectLimit`,
     `PaperLib.not_exists_isUniform_leftIdeal_dyadicMatrixDirectLimit`,
     `PaperLib.not_hasFiniteGoldieDim_mulOpposite_dyadicMatrixDirectLimit`,
     `PaperLib.not_isRightGoldieRing_dyadicMatrixDirectLimit`,
     `PaperLib.not_exists_isUniform_rightIdeal_dyadicMatrixDirectLimit`).

## Main declarations

* `PaperLib.IsSimpleRing.isLeftNonsingular`, `PaperLib.IsSimpleRing.isRightNonsingular`
* `PaperLib.Ring.IsLeftNonsingular.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim`,
  `PaperLib.Ring.IsLeftNonsingular.isLeftGoldieRing_of_hasFiniteGoldieDim`,
  `PaperLib.Ring.IsRightNonsingular.hasRightAnnihilatorACC_of_hasFiniteGoldieDim`,
  `PaperLib.Ring.IsRightNonsingular.isRightGoldieRing_of_hasFiniteGoldieDim`
* `PaperLib.IsEssential.uniformDim_eq_of_injective`,
  `PaperLib.IsEssential.hasFiniteGoldieDim_iff_of_injective`,
  `PaperLib.Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot`,
  `PaperLib.Module.IsUniform.uniformDim_prod_le_add_one`,
  `PaperLib.Module.HasFiniteGoldieDim.prod_of_isUniform`,
  `PaperLib.Module.IsNonsingular.uniformDim_sup_le_add_one_of_isUniform`,
  `PaperLib.Module.IsNonsingular.hasFiniteGoldieDim_sup_of_isUniform`,
  `PaperLib.Module.IsNonsingular.uniformDim_biSup_le_card_of_isUniform`,
  `PaperLib.Module.IsNonsingular.hasFiniteGoldieDim_biSup_of_isUniform`
* `PaperLib.IsSimpleRing.isLeftGoldieRing_of_exists_isUniform`,
  `PaperLib.IsSimpleRing.isRightGoldieRing_of_exists_isUniform`,
  `PaperLib.IsSimpleRing.isRightGoldieRing_of_exists_uniform_rightIdeal`
* `PaperLib.exists_isUniform_leftIdeal_matrix_two_rat`,
  `PaperLib.exists_isUniform_rightIdeal_matrix_two_rat`,
  `PaperLib.not_hasFiniteGoldieDim_dyadicMatrixDirectLimit`,
  `PaperLib.not_isLeftGoldieRing_dyadicMatrixDirectLimit`,
  `PaperLib.not_exists_isUniform_leftIdeal_dyadicMatrixDirectLimit`,
  `PaperLib.not_hasFiniteGoldieDim_mulOpposite_dyadicMatrixDirectLimit`,
  `PaperLib.not_isRightGoldieRing_dyadicMatrixDirectLimit`,
  `PaperLib.not_exists_isUniform_rightIdeal_dyadicMatrixDirectLimit`

## References

* Simion Breaz, Yiqiang Zhou, *When is every non central-unit a sum of two nilpotents?*,
  arXiv:2101.05449 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### 1. Nonsingularity of simple unital rings -/

section SimpleRingNonsingular

variable {R : Type*} [Ring R] [IsSimpleRing R]

/-- Every simple unital ring $R$ is left nonsingular (`Ring.IsLeftNonsingular R`). -/
theorem IsSimpleRing.isLeftNonsingular : Ring.IsLeftNonsingular R := by
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff]
  let Z : Ideal R := Module.singularSubmodule R R
  rcases IsSimpleRing.simple.eq_bot_or_eq_top Z.toTwoSided with hbot | htop
  · have heq := congrArg TwoSidedIdeal.asIdeal hbot
    rwa [Ideal.asIdeal_toTwoSided, TwoSidedIdeal.bot_asIdeal] at heq
  · exfalso
    have h1 : (1 : R) ∈ Z := by
      rw [← Ideal.mem_toTwoSided, htop]
      exact TwoSidedIdeal.mem_top R
    have hess : TauCeti.IsEssential (Ideal.torsionOf R R (1 : R)) :=
      Module.mem_singularSubmodule_iff.mp h1
    have htor_bot : Ideal.torsionOf R R (1 : R) = ⊥ := by
      ext r
      simp [Ideal.mem_torsionOf_iff]
    rw [htor_bot] at hess
    exact TauCeti.not_isEssential_bot hess

/-- Every simple unital ring $R$ is right nonsingular (`Ring.IsRightNonsingular R`). -/
theorem IsSimpleRing.isRightNonsingular : Ring.IsRightNonsingular R :=
  Ring.isRightNonsingular_iff_isLeftNonsingular_mulOpposite.mpr IsSimpleRing.isLeftNonsingular

end SimpleRingNonsingular

/-! ### 2. The Johnson–Lam criterion for Goldie rings -/

section JohnsonLamCriterion

variable {R : Type*} [Ring R]

private lemma eq_of_le_of_isLeftAnnihilatorIdeal (hns : Ring.IsLeftNonsingular R)
    {A₁ A₂ : Submodule R R} (hle : A₁ ≤ A₂) (hA₁ : IsLeftAnnihilatorIdeal R A₁)
    (hess : ∀ B : Submodule R R, B ≤ A₂ → B ≠ ⊥ → A₁ ⊓ B ≠ ⊥) : A₁ = A₂ := by
  rcases isLeftAnnihilatorIdeal_iff.mp hA₁ with ⟨S, hS⟩
  refine le_antisymm hle fun x hxA₂ ↦ ?_
  rw [hS, Ring.mem_leftAnnihilator]
  intro s hs
  refine (Module.isNonsingular_iff_forall_ne_zero.mp ((Ring.isLeftNonsingular_iff R).mp hns))
    (x * s) (TauCeti.isEssential_iff.mpr fun L hL_inf ↦ ?_)
  by_contra hL_ne
  let B : Submodule R R := Submodule.map (LinearMap.mulRight R x) L
  have hB_le : B ≤ A₂ := by
    rintro _ ⟨r, -, rfl⟩
    exact A₂.smul_mem r hxA₂
  by_cases hB_bot : B = ⊥
  · refine hL_ne (le_bot_iff.mp ?_)
    rw [← hL_inf]
    refine le_inf (fun r hrL ↦ ?_) le_rfl
    have hrx0 : r * x = 0 := (Submodule.mem_bot R).mp
      (hB_bot ▸ Submodule.mem_map_of_mem (f := LinearMap.mulRight R x) hrL)
    rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← mul_assoc, hrx0, zero_mul]
  · obtain ⟨y, ⟨hyA₁, r, hrL, rfl⟩, hy0⟩ :=
      (Submodule.ne_bot_iff (A₁ ⊓ B)).mp (hess B hB_le hB_bot)
    have hr0 : r ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
    have hr_tor : r ∈ Ideal.torsionOf R R (x * s) := by
      rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← mul_assoc]
      exact Ring.mem_leftAnnihilator.mp (hS ▸ hyA₁) s hs
    exact hr0 ((Submodule.mem_bot R).mp (hL_inf ▸ ⟨hr_tor, hrL⟩))

/-- **Johnson–Lam Criterion (annihilator ACC, left form)**: every left nonsingular ring whose left
regular module ${}_R R$ has finite Goldie dimension satisfies the ascending chain condition on left
annihilator ideals (`HasLeftAnnihilatorACC R`). -/
theorem Ring.IsLeftNonsingular.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim
    (hns : Ring.IsLeftNonsingular R) (hdim : Module.HasFiniteGoldieDim R R) :
    HasLeftAnnihilatorACC R := by
  rw [hasLeftAnnihilatorACC_iff, WellFoundedGT, RelEmbedding.wellFounded_iff_isEmpty]
  refine ⟨fun a ↦ ?_⟩
  have hlt : ∀ n : ℕ, (a n).val < (a (n + 1)).val := fun n ↦
    Subtype.coe_lt_coe.mpr (a.map_rel_iff.mpr (Nat.lt_succ_self n))
  have hmono : Monotone (fun n : ℕ ↦ (a n).val) :=
    monotone_nat_of_le_succ fun n ↦ (hlt n).le
  have hex : ∀ n : ℕ, ∃ B : Submodule R R, B ≤ (a (n + 1)).val ∧ B ≠ ⊥ ∧ (a n).val ⊓ B = ⊥ := by
    intro n
    by_contra! hall
    exact (hlt n).ne (eq_of_le_of_isLeftAnnihilatorIdeal hns (hlt n).le (a n).property hall)
  choose B hB_le hB_ne hB_inf using hex
  refine (Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hdim)
    ⟨B, hB_ne, fun n ↦ le_bot_iff.mp ?_⟩
  calc
    B n ⊓ (⨆ k < n, B k) ≤ B n ⊓ (a n).val :=
      inf_le_inf_left (B n) (iSup₂_le fun k hk ↦ (hB_le k).trans (hmono (Nat.succ_le_of_lt hk)))
    _ = (a n).val ⊓ B n := inf_comm _ _
    _ = ⊥ := hB_inf n

/-- **Johnson–Lam Criterion (left form)**: a left nonsingular ring $R$ whose left regular module
${}_R R$ has finite Goldie dimension is a left Goldie ring (`IsLeftGoldieRing R`). -/
theorem Ring.IsLeftNonsingular.isLeftGoldieRing_of_hasFiniteGoldieDim
    (hns : Ring.IsLeftNonsingular R) (hdim : Module.HasFiniteGoldieDim R R) :
    IsLeftGoldieRing R :=
  (isLeftGoldieRing_iff R).mpr
    ⟨hdim, Ring.IsLeftNonsingular.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim hns hdim⟩

/-- **Johnson–Lam Criterion (annihilator ACC, right form)**: every right nonsingular ring whose
right regular module $R_R$ has finite Goldie dimension satisfies the ascending chain condition on
right annihilator ideals (`HasRightAnnihilatorACC R`). -/
theorem Ring.IsRightNonsingular.hasRightAnnihilatorACC_of_hasFiniteGoldieDim
    (hns : Ring.IsRightNonsingular R) (hdim : Module.HasFiniteGoldieDim Rᵐᵒᵖ R) :
    HasRightAnnihilatorACC R := by
  rw [hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite]
  have hns_op : Ring.IsLeftNonsingular Rᵐᵒᵖ :=
    Ring.isRightNonsingular_iff_isLeftNonsingular_mulOpposite.mp hns
  have hdim_op : Module.HasFiniteGoldieDim Rᵐᵒᵖ Rᵐᵒᵖ :=
    (MulOpposite.opLinearEquiv Rᵐᵒᵖ).hasFiniteGoldieDim_iff.mpr hdim
  exact Ring.IsLeftNonsingular.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim hns_op hdim_op

/-- **Johnson–Lam Criterion (right form)**: a right nonsingular ring $R$ whose right regular module
$R_R$ has finite Goldie dimension is a right Goldie ring (`IsRightGoldieRing R`). -/
theorem Ring.IsRightNonsingular.isRightGoldieRing_of_hasFiniteGoldieDim
    (hns : Ring.IsRightNonsingular R) (hdim : Module.HasFiniteGoldieDim Rᵐᵒᵖ R) :
    IsRightGoldieRing R :=
  (isRightGoldieRing_iff R).mpr
    ⟨hdim, Ring.IsRightNonsingular.hasRightAnnihilatorACC_of_hasFiniteGoldieDim hns hdim⟩

end JohnsonLamCriterion

/-! ### 3. Uniform submodules, finite sums in nonsingular modules, and the Hart–Koh theorem -/

section UniformSubmoduleSemiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

private lemma linearEquiv_isUniform_iff (e : M ≃ₗ[R] N) :
    Module.IsUniform R M ↔ Module.IsUniform R N := by
  rw [← Module.uniformDim_eq_one_iff, ← Module.uniformDim_eq_one_iff, e.uniformDim_eq]

private lemma iSupIndep_comap_of_injective {ι : Type*} {f : N →ₗ[R] M} (hf : Function.Injective f)
    {g : ι → Submodule R M} (hg : iSupIndep g) : iSupIndep (fun i ↦ (g i).comap f) := by
  rw [iSupIndep_def]
  intro i
  rw [disjoint_iff, eq_bot_iff]
  intro x ⟨hx_i, hx_sup⟩
  have hfx_sup : f x ∈ ⨆ (j : ι) (_ : j ≠ i), g j :=
    (iSup₂_le fun j hj ↦ Submodule.comap_mono
      (le_iSup₂ (f := fun k (_ : k ≠ i) ↦ g k) j hj)) hx_sup
  have hfx0 : f x = 0 :=
    (Submodule.mem_bot R).mp ((disjoint_iff.mp (hg i)) ▸ ⟨hx_i, hfx_sup⟩)
  exact (Submodule.mem_bot R).mpr (hf (by rw [hfx0, map_zero]))

private lemma comap_ne_bot_of_isEssential_range {f : N →ₗ[R] M}
    (hrange : TauCeti.IsEssential (LinearMap.range f)) {U : Submodule R M} (hU : U ≠ ⊥) :
    U.comap f ≠ ⊥ := by
  intro hbot
  refine hU (TauCeti.isEssential_iff.mp hrange U (eq_bot_iff.mpr ?_))
  rintro _ ⟨⟨x, rfl⟩, hfx⟩
  have hx0 : x = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.mem_comap.mpr hfx)
  simp [hx0]

/-- Along an essential $R$-linear monomorphism $f : N \to_R M$, the Goldie uniform dimensions of
$N$ and $M$ are equal (`Module.uniformDim R N = Module.uniformDim R M`). -/
theorem IsEssential.uniformDim_eq_of_injective {f : N →ₗ[R] M}
    (hf : Function.Injective f) (hrange : TauCeti.IsEssential (LinearMap.range f)) :
    Module.uniformDim R N = Module.uniformDim R M := by
  refine le_antisymm (Module.uniformDim_le_of_injective hf)
    ((Module.uniformDim_le_iff _).mpr fun n ⟨U, hU_ne, hU_ind⟩ ↦
      Module.le_uniformDim_of_hasIndependentSubmodulesOfCard ?_)
  exact ⟨fun i ↦ (U i).comap f, fun i ↦ comap_ne_bot_of_isEssential_range hrange (hU_ne i),
    iSupIndep_comap_of_injective hf hU_ind⟩

/-- Along an essential $R$-linear monomorphism $f : N \to_R M$, $N$ has finite Goldie dimension if
and only if $M$ has finite Goldie dimension. -/
theorem IsEssential.hasFiniteGoldieDim_iff_of_injective {f : N →ₗ[R] M}
    (hf : Function.Injective f) (hrange : TauCeti.IsEssential (LinearMap.range f)) :
    Module.HasFiniteGoldieDim R N ↔ Module.HasFiniteGoldieDim R M := by
  refine ⟨fun hN ↦ ?_, fun hM ↦ hM.of_injective hf⟩
  rw [Module.hasFiniteGoldieDim_iff] at hN ⊢
  rintro ⟨g, hg_ne, hg_ind⟩
  exact hN ⟨fun n ↦ (g n).comap f, fun n ↦ comap_ne_bot_of_isEssential_range hrange (hg_ne n),
    iSupIndep_comap_of_injective hf hg_ind⟩

/-- A submodule $U \le M$ is uniform as an $R$-module (`Module.IsUniform R U`) if and only if
$U \ne \bot$ and any two nonzero submodules $J_1, J_2 \le U$ of $M$ satisfy
$J_1 \sqcap J_2 \ne \bot$. -/
theorem Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot {U : Submodule R M} :
    Module.IsUniform R U ↔
      U ≠ ⊥ ∧ ∀ J₁ J₂ : Submodule R M, J₁ ≤ U → J₂ ≤ U → J₁ ≠ ⊥ → J₂ ≠ ⊥ → J₁ ⊓ J₂ ≠ ⊥ := by
  rw [Module.isUniform_iff_inf_ne_bot]
  constructor
  · rintro ⟨hnt, hunif⟩
    refine ⟨?_, fun J₁ J₂ hJ₁ hJ₂ h₁ h₂ ↦ ?_⟩
    · obtain ⟨u, hu0⟩ := exists_ne (0 : U)
      exact (Submodule.ne_bot_iff U).mpr ⟨u.val, u.property, Subtype.coe_ne_coe.mpr hu0⟩
    · have hI₁ : J₁.comap U.subtype ≠ ⊥ := by
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff J₁).mp h₁
        exact (Submodule.ne_bot_iff _).mpr ⟨⟨x, hJ₁ hx⟩, hx, Subtype.coe_ne_coe.mp hx0⟩
      have hI₂ : J₂.comap U.subtype ≠ ⊥ := by
        obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff J₂).mp h₂
        exact (Submodule.ne_bot_iff _).mpr ⟨⟨x, hJ₂ hx⟩, hx, Subtype.coe_ne_coe.mp hx0⟩
      obtain ⟨u, ⟨hu₁, hu₂⟩, hu0⟩ := (Submodule.ne_bot_iff _).mp (hunif hI₁ hI₂)
      exact (Submodule.ne_bot_iff _).mpr ⟨u.val, ⟨hu₁, hu₂⟩, Subtype.coe_ne_coe.mpr hu0⟩
  · rintro ⟨hU, hunif⟩
    obtain ⟨x, hxU, hx0⟩ := (Submodule.ne_bot_iff U).mp hU
    refine ⟨⟨⟨⟨x, hxU⟩, 0, Subtype.coe_ne_coe.mp hx0⟩⟩, fun I₁ I₂ h₁ h₂ ↦ ?_⟩
    have hJ₁_le : I₁.map U.subtype ≤ U := LinearMap.map_le_range.trans_eq U.range_subtype
    have hJ₂_le : I₂.map U.subtype ≤ U := LinearMap.map_le_range.trans_eq U.range_subtype
    have hJ₁ : I₁.map U.subtype ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff I₁).mp h₁
      exact (Submodule.ne_bot_iff _).mpr
        ⟨u.val, Submodule.mem_map_of_mem hu, Subtype.coe_ne_coe.mpr hu0⟩
    have hJ₂ : I₂.map U.subtype ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff I₂).mp h₂
      exact (Submodule.ne_bot_iff _).mpr
        ⟨u.val, Submodule.mem_map_of_mem hu, Subtype.coe_ne_coe.mpr hu0⟩
    obtain ⟨y, ⟨⟨u₁, hu₁, rfl⟩, ⟨u₂, hu₂, h12⟩⟩, hy0⟩ :=
      (Submodule.ne_bot_iff _).mp (hunif _ _ hJ₁_le hJ₂_le hJ₁ hJ₂)
    have hu12 : u₁ = u₂ := U.injective_subtype h12.symm
    subst hu12
    exact (Submodule.ne_bot_iff _).mpr ⟨u₁, ⟨hu₁, hu₂⟩, Subtype.coe_ne_coe.mp hy0⟩

end UniformSubmoduleSemiring

section ProdUniform

variable {R P Q : Type*} [Ring R] [AddCommGroup P] [Module R P]
  [AddCommGroup Q] [Module R Q]

/-- If $Q$ is a uniform left $R$-module over a ring $R$, then the Goldie uniform dimension of the
direct product $P \times Q$ satisfies $\mathrm{udim}_R(P \times Q) \le \mathrm{udim}_R(P) + 1$. -/
theorem Module.IsUniform.uniformDim_prod_le_add_one (hQ : Module.IsUniform R Q) :
    Module.uniformDim R (P × Q) ≤ Module.uniformDim R P + 1 := by
  rw [Module.uniformDim_le_iff]
  rintro (_ | d) hn
  · exact zero_le
  · rcases hn with ⟨A, hA_ne, hA_ind⟩
    let inl := LinearMap.inl R P Q
    let snd := LinearMap.snd R P Q
    have hinl : Function.Injective inl := LinearMap.inl_injective
    by_cases hall : ∀ i : Fin (d + 1), (A i).comap inl ≠ ⊥
    · have hP : Module.HasIndependentSubmodulesOfCard R P (d + 1) :=
        ⟨fun i ↦ (A i).comap inl, hall, iSupIndep_comap_of_injective hinl hA_ind⟩
      exact (Module.le_uniformDim_of_hasIndependentSubmodulesOfCard hP).trans le_self_add
    · push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      let C : Fin d → Submodule R P := fun j ↦ (A i₀ ⊔ A (i₀.succAbove j)).comap inl
      have hC_ne : ∀ j : Fin d, C j ≠ ⊥ := fun j ↦ by
        by_cases hj : (A (i₀.succAbove j)).comap inl ≠ ⊥
        · exact ne_bot_of_gt (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr hj)
            (Submodule.comap_mono le_sup_right))
        · push Not at hj
          have hsnd_ne : ∀ i : Fin (d + 1), (A i).comap inl = ⊥ → (A i).map snd ≠ ⊥ :=
            fun i hbot hmap0 ↦ by
              obtain ⟨⟨p, q⟩, hpqA, hpq0⟩ := (Submodule.ne_bot_iff (A i)).mp (hA_ne i)
              have hq0 : q = 0 := (Submodule.mem_bot R).mp
                (hmap0 ▸ Submodule.mem_map_of_mem (f := snd) hpqA)
              subst hq0
              have hp0 : p = 0 := (Submodule.mem_bot R).mp
                (hbot ▸ Submodule.mem_comap.mpr hpqA)
              exact hpq0 (Prod.ext hp0 rfl)
          have hinf_q : (A i₀).map snd ⊓ (A (i₀.succAbove j)).map snd ≠ ⊥ :=
            (Module.isUniform_iff_inf_ne_bot.mp hQ).2 (hsnd_ne i₀ hi₀)
              (hsnd_ne (i₀.succAbove j) hj)
          obtain ⟨_, ⟨⟨⟨p₁, q₁⟩, h₁, rfl⟩, ⟨⟨p₂, q₂⟩, h₂, hq2⟩⟩, hq0⟩ :=
            (Submodule.ne_bot_iff _).mp hinf_q
          have h₂' : (p₂, q₁) ∈ A (i₀.succAbove j) := (congrArg (Prod.mk p₂) hq2) ▸ h₂
          refine (Submodule.ne_bot_iff (C j)).mpr ⟨p₁ - p₂, ?_, fun hsub ↦ ?_⟩
          · rw [Submodule.mem_comap]
            have heq : inl (p₁ - p₂) = (p₁, q₁) - (p₂, q₁) := by ext <;> simp [inl]
            rw [heq]
            exact (A i₀ ⊔ A (i₀.succAbove j)).sub_mem
              (Submodule.mem_sup_left h₁) (Submodule.mem_sup_right h₂')
          · have hp12 : p₁ = p₂ := sub_eq_zero.mp hsub
            subst hp12
            have hdisj : Disjoint (A i₀) (A (i₀.succAbove j)) :=
              hA_ind.pairwiseDisjoint (Fin.succAbove_ne i₀ j).symm
            have hpq_mem : (p₁, q₁) ∈ A i₀ ⊓ A (i₀.succAbove j) := ⟨h₁, h₂'⟩
            rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hpq_mem
            exact hq0 (congrArg Prod.snd hpq_mem)
      have hC_ind : iSupIndep C := by
        rw [iSupIndep_def]
        intro j
        rw [disjoint_iff, eq_bot_iff]
        intro x ⟨hxC, hxSup⟩
        obtain ⟨u, hu₀, v, hv, huv⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hxC)
        have hne_j : ∀ k : Fin d, k ≠ j → i₀.succAbove k ≠ i₀.succAbove j :=
          fun k hkj h ↦ hkj (Fin.succAbove_right_injective h)
        have hle_sup : (⨆ (k : Fin d) (_ : k ≠ j), C k) ≤
            (⨆ (m : Fin (d + 1)) (_ : m ≠ i₀.succAbove j), A m).comap inl :=
          iSup₂_le fun k hkj ↦ Submodule.comap_mono <| sup_le
            (le_iSup₂_of_le i₀ (Fin.succAbove_ne i₀ j).symm le_rfl)
            (le_iSup₂_of_le (i₀.succAbove k) (hne_j k hkj) le_rfl)
        have hx_lt : inl x ∈ ⨆ (m : Fin (d + 1)) (_ : m ≠ i₀.succAbove j), A m :=
          Submodule.mem_comap.mp (hle_sup hxSup)
        have hi₀_le : A i₀ ≤ ⨆ (m : Fin (d + 1)) (_ : m ≠ i₀.succAbove j), A m :=
          le_iSup₂_of_le i₀ (Fin.succAbove_ne i₀ j).symm le_rfl
        have hu_lt : u ∈ ⨆ (m : Fin (d + 1)) (_ : m ≠ i₀.succAbove j), A m := hi₀_le hu₀
        have hv_lt : v ∈ ⨆ (m : Fin (d + 1)) (_ : m ≠ i₀.succAbove j), A m :=
          (eq_sub_of_add_eq' huv) ▸
            (⨆ (m : Fin (d + 1)) (_ : m ≠ i₀.succAbove j), A m).sub_mem hx_lt hu_lt
        have hv0 : v = 0 := (Submodule.mem_bot R).mp
          ((disjoint_iff.mp (hA_ind (i₀.succAbove j))) ▸ ⟨hv, hv_lt⟩)
        rw [hv0, add_zero] at huv
        exact hi₀ ▸ (Submodule.mem_comap.mpr (huv ▸ hu₀))
      have hd : (d : ℕ∞) ≤ Module.uniformDim R P :=
        Module.le_uniformDim_of_hasIndependentSubmodulesOfCard ⟨C, hC_ne, hC_ind⟩
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add hd le_rfl

/-- If $P$ has finite Goldie dimension and $Q$ is uniform over a ring $R$, then the direct product
$P \times Q$ has finite Goldie dimension (`Module.HasFiniteGoldieDim R (P × Q)`). -/
theorem Module.HasFiniteGoldieDim.prod_of_isUniform
    (hP : Module.HasFiniteGoldieDim R P) (hQ : Module.IsUniform R Q) :
    Module.HasFiniteGoldieDim R (P × Q) := by
  rw [Module.hasFiniteGoldieDim_iff] at hP ⊢
  rintro ⟨A, hA_ne, hA_ind⟩
  let inl := LinearMap.inl R P Q
  let snd := LinearMap.snd R P Q
  have hinl : Function.Injective inl := LinearMap.inl_injective
  let S : Set ℕ := {n : ℕ | (A n).comap inl ≠ ⊥}
  by_cases hS : S.Infinite
  · let g : ℕ ↪ S := hS.natEmbedding
    refine hP ⟨fun k ↦ (A (g k).val).comap inl, fun k ↦ (g k).property, ?_⟩
    exact iSupIndep_comap_of_injective hinl
      (hA_ind.comp (Subtype.val_injective.comp g.injective))
  · have hfin : S.Finite := Set.not_infinite.mp hS
    let N : ℕ := hfin.toFinset.sup id + 1
    have hbot : ∀ n ≥ N, (A n).comap inl = ⊥ := fun n hn ↦ by
      by_contra hmem
      have hle : n ≤ hfin.toFinset.sup id := Finset.le_sup (f := id) (hfin.mem_toFinset.mpr hmem)
      omega
    have hsnd_ne : ∀ n ≥ N, (A n).map snd ≠ ⊥ := fun n hn hmap0 ↦ by
      obtain ⟨⟨p, q⟩, hpqA, hpq0⟩ := (Submodule.ne_bot_iff (A n)).mp (hA_ne n)
      have hq0 : q = 0 := (Submodule.mem_bot R).mp
        (hmap0 ▸ Submodule.mem_map_of_mem (f := snd) hpqA)
      subst hq0
      have hp0 : p = 0 := (Submodule.mem_bot R).mp
        (hbot n hn ▸ Submodule.mem_comap.mpr hpqA)
      exact hpq0 (Prod.ext hp0 rfl)
    have hQ_inf := (Module.isUniform_iff_inf_ne_bot.mp hQ).2
    let C : ℕ → Submodule R P := fun k ↦ (A N ⊔ A (N + k + 1)).comap inl
    refine hP ⟨C, fun k ↦ ?_, iSupIndep_nat_iff.mpr fun k ↦ ?_⟩
    · have hinf_q : (A N).map snd ⊓ (A (N + k + 1)).map snd ≠ ⊥ :=
        hQ_inf (hsnd_ne N le_rfl) (hsnd_ne (N + k + 1) (by omega))
      obtain ⟨_, ⟨⟨⟨p₁, q₁⟩, h₁, rfl⟩, ⟨⟨p₂, q₂⟩, h₂, hq2⟩⟩, hq0⟩ :=
        (Submodule.ne_bot_iff _).mp hinf_q
      have h₂' : (p₂, q₁) ∈ A (N + k + 1) := (congrArg (Prod.mk p₂) hq2) ▸ h₂
      refine (Submodule.ne_bot_iff (C k)).mpr ⟨p₁ - p₂, ?_, fun hsub ↦ ?_⟩
      · rw [Submodule.mem_comap]
        have heq : inl (p₁ - p₂) = (p₁, q₁) - (p₂, q₁) := by ext <;> simp [inl]
        rw [heq]
        exact (A N ⊔ A (N + k + 1)).sub_mem
          (Submodule.mem_sup_left h₁) (Submodule.mem_sup_right h₂')
      · have hp12 : p₁ = p₂ := sub_eq_zero.mp hsub
        subst hp12
        have hdisj : Disjoint (A N) (A (N + k + 1)) := hA_ind.pairwiseDisjoint (by omega)
        have hpq_mem : (p₁, q₁) ∈ A N ⊓ A (N + k + 1) := ⟨h₁, h₂'⟩
        rw [disjoint_iff.mp hdisj, Submodule.mem_bot] at hpq_mem
        exact hq0 (congrArg Prod.snd hpq_mem)
    · rw [eq_bot_iff]
      intro x ⟨hxC, hxSup⟩
      obtain ⟨u, huN, v, hv, huv⟩ := Submodule.mem_sup.mp (Submodule.mem_comap.mp hxC)
      have hN_lt : N < N + k + 1 := by omega
      have hle_sup : (⨆ j < k, C j) ≤ (⨆ m < N + k + 1, A m).comap inl :=
        iSup₂_le fun j (hj : j < k) ↦ Submodule.comap_mono <| sup_le
          (le_iSup₂_of_le N hN_lt le_rfl)
          (le_iSup₂_of_le (N + j + 1) (by omega) le_rfl)
      have hx_lt : inl x ∈ ⨆ m < N + k + 1, A m := Submodule.mem_comap.mp (hle_sup hxSup)
      have hAN_le : A N ≤ ⨆ m < N + k + 1, A m := le_iSup₂_of_le N hN_lt le_rfl
      have hu_lt : u ∈ ⨆ m < N + k + 1, A m := hAN_le huN
      have hv_eq : v = inl x - u := eq_sub_of_add_eq' huv
      have hv_lt : v ∈ ⨆ m < N + k + 1, A m :=
        hv_eq ▸ (⨆ m < N + k + 1, A m).sub_mem hx_lt hu_lt
      have hv0 : v = 0 := (Submodule.mem_bot R).mp
        ((iSupIndep_nat_iff.mp hA_ind (N + k + 1)) ▸ ⟨hv, hv_lt⟩)
      rw [hv0, add_zero] at huv
      have hx_in_N : x ∈ (A N).comap inl := Submodule.mem_comap.mpr (huv ▸ huN)
      exact hbot N le_rfl ▸ hx_in_N

end ProdUniform

section FiniteSumUniform

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

private noncomputable def supProdEquivOfInfEqBot {W U : Submodule R M} (hinf : W ⊓ U = ⊥) :
    (W × U) ≃ₗ[R] ↥(W ⊔ U) := by
  let f : W × U →ₗ[R] ↥(W ⊔ U) :=
    { toFun := fun p ↦ ⟨p.1.val + p.2.val, Submodule.add_mem_sup p.1.property p.2.property⟩
      map_add' := fun p q ↦ Subtype.ext (by simp [add_add_add_comm])
      map_smul' := fun r p ↦ Subtype.ext (by simp [smul_add]) }
  refine LinearEquiv.ofBijective f ⟨fun ⟨w₁, u₁⟩ ⟨w₂, u₂⟩ h ↦ ?_, fun z ↦ ?_⟩
  · have heq : w₁.val + u₁.val = w₂.val + u₂.val := congrArg Subtype.val h
    have hsub : w₁.val - w₂.val = u₂.val - u₁.val := by
      calc
        w₁.val - w₂.val = (w₁.val + u₁.val) - w₂.val - u₁.val := by abel
        _ = (w₂.val + u₂.val) - w₂.val - u₁.val := by rw [heq]
        _ = u₂.val - u₁.val := by abel
    have hmem : w₁.val - w₂.val ∈ W ⊓ U :=
        ⟨W.sub_mem w₁.property w₂.property, hsub ▸ U.sub_mem u₂.property u₁.property⟩
    have hw0 : w₁.val - w₂.val = 0 := (Submodule.mem_bot R).mp (hinf ▸ hmem)
    have hu0 : u₂.val - u₁.val = 0 := hsub ▸ hw0
    exact Prod.ext (Subtype.ext (sub_eq_zero.mp hw0)) (Subtype.ext (sub_eq_zero.mp hu0).symm)
  · obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp z.property
    exact ⟨(⟨w, hw⟩, ⟨u, hu⟩), Subtype.ext hwu⟩

private lemma isEssential_range_inclusion_sup_of_inf_ne_bot (hns : Module.IsNonsingular R M)
    {W U : Submodule R M} (hU : Module.IsUniform R U) (hinf : W ⊓ U ≠ ⊥) :
    TauCeti.IsEssential (LinearMap.range (Submodule.inclusion (le_sup_left : W ≤ W ⊔ U))) := by
  rw [TauCeti.isEssential_iff_forall_exists_smul]
  intro z hz0
  obtain ⟨w, hw, u, hu, hwu⟩ := Submodule.mem_sup.mp z.property
  have hI_ne : W.comap U.subtype ≠ ⊥ := by
    obtain ⟨y, ⟨hyW, hyU⟩, hy0⟩ := (Submodule.ne_bot_iff (W ⊓ U)).mp hinf
    exact (Submodule.ne_bot_iff _).mpr ⟨⟨y, hyU⟩, hyW, Subtype.coe_ne_coe.mp hy0⟩
  have hI_ess : TauCeti.IsEssential (W.comap U.subtype) :=
    (Module.isUniform_iff.mp hU).2 hI_ne
  let L : Submodule R R :=
    (W.comap U.subtype).comap (LinearMap.toSpanSingleton R U ⟨u, hu⟩)
  have hL_ess : TauCeti.IsEssential L :=
    hI_ess.comap (LinearMap.toSpanSingleton R U ⟨u, hu⟩)
  have hex_r : ∃ r ∈ L, r • z.val ≠ 0 := by
    by_contra! hall
    have hle_tor : L ≤ Ideal.torsionOf R M z.val := fun r hr ↦ by
      rw [Ideal.mem_torsionOf_iff]
      exact hall r hr
    have hz_zero : z.val = 0 :=
      (Module.isNonsingular_iff_forall_ne_zero.mp hns) z.val (hL_ess.mono hle_tor)
    exact hz0 (Subtype.ext hz_zero)
  obtain ⟨r, hrL, hrz0⟩ := hex_r
  have hrzW : r • z.val ∈ W := by
    rw [← hwu, smul_add]
    exact W.add_mem (W.smul_mem r hw) hrL
  exact ⟨r, ⟨⟨r • z.val, hrzW⟩, rfl⟩, fun h0 ↦ hrz0 (congrArg Subtype.val h0)⟩

/-- In a nonsingular left $R$-module $M$, for any submodule $W \le M$ and any uniform submodule
$U \le M$, the Goldie uniform dimension of $W \sqcup U$ satisfies
$\mathrm{udim}_R(W \sqcup U) \le \mathrm{udim}_R(W) + 1$. -/
theorem Module.IsNonsingular.uniformDim_sup_le_add_one_of_isUniform
    (hns : Module.IsNonsingular R M) {W U : Submodule R M} (hU : Module.IsUniform R U) :
    Module.uniformDim R ↥(W ⊔ U) ≤ Module.uniformDim R W + 1 := by
  by_cases hinf : W ⊓ U = ⊥
  · rw [← (supProdEquivOfInfEqBot hinf).uniformDim_eq]
    exact Module.IsUniform.uniformDim_prod_le_add_one hU
  · have hrange_ess := isEssential_range_inclusion_sup_of_inf_ne_bot hns hU hinf
    rw [← IsEssential.uniformDim_eq_of_injective (Submodule.inclusion_injective le_sup_left)
      hrange_ess]
    exact le_self_add

/-- In a nonsingular left $R$-module $M$, if $W \le M$ has finite Goldie dimension and $U \le M$ is
uniform, then $W \sqcup U$ has finite Goldie dimension. -/
theorem Module.IsNonsingular.hasFiniteGoldieDim_sup_of_isUniform
    (hns : Module.IsNonsingular R M) {W U : Submodule R M}
    (hW : Module.HasFiniteGoldieDim R W) (hU : Module.IsUniform R U) :
    Module.HasFiniteGoldieDim R ↥(W ⊔ U) := by
  by_cases hinf : W ⊓ U = ⊥
  · exact (supProdEquivOfInfEqBot hinf).hasFiniteGoldieDim_iff.mpr
      (Module.HasFiniteGoldieDim.prod_of_isUniform hW hU)
  · have hrange_ess := isEssential_range_inclusion_sup_of_inf_ne_bot hns hU hinf
    exact (IsEssential.hasFiniteGoldieDim_iff_of_injective
      (Submodule.inclusion_injective le_sup_left) hrange_ess).mp hW

/-- In a nonsingular left $R$-module $M$, the Goldie uniform dimension of any finite supremum
$\bigsqcup_{i \in s} V_i$ of uniform submodules is bounded above by the cardinality $|s|$:
$\mathrm{udim}_R\bigl(\bigsqcup_{i \in s} V_i\bigr) \le |s|$. -/
theorem Module.IsNonsingular.uniformDim_biSup_le_card_of_isUniform {ι : Type*}
    (hns : Module.IsNonsingular R M) {V : ι → Submodule R M} {s : Finset ι}
    (hV : ∀ i ∈ s, Module.IsUniform R (V i)) :
    Module.uniformDim R ↥(⨆ i ∈ s, V i) ≤ s.card := by
  induction s using Finset.cons_induction with
  | empty =>
    have hsub : Subsingleton ↥(⨆ i ∈ (∅ : Finset ι), V i) := by
      refine ⟨fun x y ↦ Subtype.ext ?_⟩
      have hx := x.property
      have hy := y.property
      simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx hy
      rw [hx, hy]
    simp
  | cons a s ha ih =>
    have heq : (⨆ i ∈ s, V i) ⊔ V a = ⨆ i ∈ s.cons a ha, V i :=
      le_antisymm
        (sup_le (biSup_mono fun i hi ↦ Finset.mem_cons_of_mem hi)
          (le_iSup₂_of_le a (Finset.mem_cons_self a s) le_rfl))
        (iSup₂_le fun i hi ↦ by
          rcases Finset.mem_cons.mp hi with rfl | his
          · exact le_sup_right
          · exact (le_iSup₂ (f := fun j (_ : j ∈ s) ↦ V j) i his).trans le_sup_left)
    rw [← (LinearEquiv.ofEq _ _ heq).uniformDim_eq, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    exact (Module.IsNonsingular.uniformDim_sup_le_add_one_of_isUniform hns
      (hV a (Finset.mem_cons_self a s))).trans
      (add_le_add (ih fun i hi ↦ hV i (Finset.mem_cons_of_mem hi)) le_rfl)

/-- In a nonsingular left $R$-module $M$, any finite supremum $\bigsqcup_{i \in s} V_i$ of uniform
submodules has finite Goldie dimension. -/
theorem Module.IsNonsingular.hasFiniteGoldieDim_biSup_of_isUniform {ι : Type*}
    (hns : Module.IsNonsingular R M) {V : ι → Submodule R M} {s : Finset ι}
    (hV : ∀ i ∈ s, Module.IsUniform R (V i)) :
    Module.HasFiniteGoldieDim R ↥(⨆ i ∈ s, V i) :=
  Module.hasFiniteGoldieDim_of_uniformDim_lt_top
    (lt_of_le_of_lt (Module.IsNonsingular.uniformDim_biSup_le_card_of_isUniform hns hV)
      (ENat.natCast_lt_top s.card))

end FiniteSumUniform

section HartKohTheorem

variable {R : Type*} [Ring R] [IsSimpleRing R]

/-- **Hart–Koh Theorem (left form)**: every simple unital ring $R$ containing a uniform left ideal
$U \le {}_R R$ (`Module.IsUniform R U`) is a left Goldie ring (`IsLeftGoldieRing R`). -/
theorem IsSimpleRing.isLeftGoldieRing_of_exists_isUniform
    (h : ∃ U : Submodule R R, Module.IsUniform R U) : IsLeftGoldieRing R := by
  classical
  rcases h with ⟨U, hU⟩
  have hns : Ring.IsLeftNonsingular R := IsSimpleRing.isLeftNonsingular
  have hns_mod : Module.IsNonsingular R R := (Ring.isLeftNonsingular_iff R).mp hns
  refine Ring.IsLeftNonsingular.isLeftGoldieRing_of_hasFiniteGoldieDim hns ?_
  have hU_ne : U ≠ ⊥ := (Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot.mp hU).1
  obtain ⟨u₀, hu₀U, hu₀0⟩ := (Submodule.ne_bot_iff U).mp hU_ne
  let V : R → Submodule R R := fun b ↦ U.map (LinearMap.mulRight R b)
  let H : AddSubgroup R :=
    { carrier := {x : R | ∃ s : Finset R, x ∈ ⨆ b ∈ s, V b}
      zero_mem' := ⟨∅, (⨆ b ∈ (∅ : Finset R), V b).zero_mem⟩
      add_mem' := fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ ↦ by
        have h₁ : (⨆ b ∈ s₁, V b) ≤ ⨆ b ∈ s₁ ∪ s₂, V b := biSup_mono Finset.subset_union_left
        have h₂ : (⨆ b ∈ s₂, V b) ≤ ⨆ b ∈ s₁ ∪ s₂, V b := biSup_mono Finset.subset_union_right
        exact ⟨s₁ ∪ s₂, (⨆ b ∈ s₁ ∪ s₂, V b).add_mem (h₁ hs₁) (h₂ hs₂)⟩
      neg_mem' := fun ⟨s, hs⟩ ↦ ⟨s, (⨆ b ∈ s, V b).neg_mem hs⟩ }
  have hfull : TwoSidedIdeal.span {u₀} = ⊤ :=
    IsIdempotentElem.twoSidedIdeal_span_singleton_eq_top hu₀0
  have h1_mem_H : (1 : R) ∈ H := by
    refine (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff (H := H)).mpr ?_
      (hfull ▸ TwoSidedIdeal.mem_top R)
    intro a x hx b
    rw [Set.mem_singleton_iff.mp hx]
    refine ⟨{b}, ?_⟩
    rw [Finset.iSup_singleton]
    exact ⟨a * u₀, U.smul_mem a hu₀U, rfl⟩
  obtain ⟨s, h1_sup⟩ := h1_mem_H
  let s' : Finset R := s.filter fun b ↦ V b ≠ ⊥
  have htop : (⨆ b ∈ s', V b) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hsup_eq : (⨆ b ∈ s', V b) = ⨆ b ∈ s, V b := by
      refine le_antisymm (biSup_mono (Finset.filter_subset _ s)) (iSup₂_le fun b hb ↦ ?_)
      by_cases hb0 : V b = ⊥
      · rw [hb0]
        exact bot_le
      · exact le_iSup₂_of_le b (Finset.mem_filter.mpr ⟨hb, hb0⟩) le_rfl
    rw [hsup_eq]
    simpa using (⨆ b ∈ s, V b).smul_mem r h1_sup
  have hV_unif : ∀ b ∈ s', Module.IsUniform R (V b) := by
    intro b hb
    have hVb_ne : V b ≠ ⊥ := (Finset.mem_filter.mp hb).2
    let φ : U →ₗ[R] R := (LinearMap.mulRight R b).comp U.subtype
    have hrange_φ : LinearMap.range φ = V b := by
      ext y
      simp [φ, V]
    have hφ_inj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hker_ne
      have hker_ess : TauCeti.IsEssential (LinearMap.ker φ) :=
        (Module.isUniform_iff.mp hU).2 hker_ne
      refine hVb_ne (eq_bot_iff.mpr ?_)
      rintro _ ⟨u, huU, rfl⟩
      have hcomap_ess : TauCeti.IsEssential
          ((LinearMap.ker φ).comap (LinearMap.toSpanSingleton R U ⟨u, huU⟩)) :=
        hker_ess.comap (LinearMap.toSpanSingleton R U ⟨u, huU⟩)
      have hcomap_eq :
          (LinearMap.ker φ).comap (LinearMap.toSpanSingleton R U ⟨u, huU⟩) =
            Ideal.torsionOf R R (u * b) := by
        ext r
        simp [φ, Ideal.mem_torsionOf_iff, smul_eq_mul, mul_assoc]
      rw [hcomap_eq] at hcomap_ess
      have hub0 : u * b = 0 :=
        (Module.isNonsingular_iff_forall_ne_zero.mp hns_mod) (u * b) hcomap_ess
      exact (Submodule.mem_bot R).mpr hub0
    let e : U ≃ₗ[R] V b := (LinearEquiv.ofInjective φ hφ_inj).trans
      (LinearEquiv.ofEq _ _ hrange_φ)
    exact (linearEquiv_isUniform_iff e).mp hU
  have hdim_sup : Module.HasFiniteGoldieDim R ↥(⨆ b ∈ s', V b) :=
    Module.IsNonsingular.hasFiniteGoldieDim_biSup_of_isUniform hns_mod hV_unif
  exact ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).hasFiniteGoldieDim_iff.mpr hdim_sup

/-- **Hart–Koh Theorem (right form)**: every simple unital ring $R$ containing a uniform right
ideal $U \le R_R$ (`Module.IsUniform Rᵐᵒᵖ U`) is a right Goldie ring (`IsRightGoldieRing R`). -/
theorem IsSimpleRing.isRightGoldieRing_of_exists_isUniform
    (h : ∃ U : Submodule Rᵐᵒᵖ R, Module.IsUniform Rᵐᵒᵖ U) : IsRightGoldieRing R := by
  rcases h with ⟨U, hU⟩
  rw [isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite]
  let e : R ≃ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := MulOpposite.opLinearEquiv Rᵐᵒᵖ
  let U' : Submodule Rᵐᵒᵖ Rᵐᵒᵖ := U.map e.toLinearMap
  have heqv : Nonempty (U ≃ₗ[Rᵐᵒᵖ] U') := ⟨e.submoduleMap U⟩
  rcases heqv with ⟨φ⟩
  exact IsSimpleRing.isLeftGoldieRing_of_exists_isUniform
    ⟨U', (linearEquiv_isUniform_iff φ).mp hU⟩

/-- **Hart–Koh Theorem (explicit right-ideal lattice form)**: every simple unital ring $R$
containing a nonzero right ideal $I \le R_R$ in which any two nonzero right subideals intersect
nontrivially is a right Goldie ring (`IsRightGoldieRing R`). -/
theorem IsSimpleRing.isRightGoldieRing_of_exists_uniform_rightIdeal
    (h : ∃ I : Submodule Rᵐᵒᵖ R,
      I ≠ ⊥ ∧ ∀ J₁ J₂ : Submodule Rᵐᵒᵖ R, J₁ ≤ I → J₂ ≤ I → J₁ ≠ ⊥ → J₂ ≠ ⊥ → J₁ ⊓ J₂ ≠ ⊥) :
    IsRightGoldieRing R := by
  rcases h with ⟨I, hI⟩
  exact IsSimpleRing.isRightGoldieRing_of_exists_isUniform
    ⟨I, Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot.mpr hI⟩

end HartKohTheorem

/-! ### 4. Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- The $2 \times 2$ rational matrix ring $M_2(\mathbb{Q})$ admits a uniform left ideal, witnessed
by the column-$0$ left ideal $\{A \in M_2(\mathbb{Q}) \mid \forall i,\, A_{i,1} = 0\}$. -/
theorem exists_isUniform_leftIdeal_matrix_two_rat :
    ∃ U : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
      Module.IsUniform (Matrix (Fin 2) (Fin 2) ℚ) U := by
  let U : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ) :=
    { carrier := {A | ∀ i : Fin 2, A i 1 = 0}
      add_mem' := fun hA hB i ↦ by simp [hA i, hB i]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun C {A} hA i ↦ by
        rw [smul_eq_mul, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, mul_zero] }
  have hU_ne : U ≠ ⊥ := by
    refine (Submodule.ne_bot_iff U).mpr
      ⟨Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ), fun i ↦ by simp, fun h0 ↦ ?_⟩
    have h1 := congrFun (congrFun h0 0) 0
    simp at h1
  have hsimple : ∀ J : Submodule (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ),
      J ≤ U → J ≠ ⊥ → J = U := by
    intro J hJU hJ_ne
    refine le_antisymm hJU fun B hB ↦ ?_
    obtain ⟨A, hAJ, hA0⟩ := (Submodule.ne_bot_iff J).mp hJ_ne
    have hex_row : ∃ i₀ : Fin 2, A i₀ 0 ≠ 0 := by
      by_contra! hall0
      refine hA0 (Matrix.ext fun i j ↦ ?_)
      fin_cases j
      · exact hall0 i
      · exact hJU hAJ i
    obtain ⟨i₀, hi₀⟩ := hex_row
    let C : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun i k ↦ if k = i₀ then B i 0 * (A i₀ 0)⁻¹ else 0
    have hCA : C * A = B := by
      ext i j
      fin_cases j
      · change (C * A) i 0 = B i 0
        rw [Matrix.mul_apply, Fintype.sum_eq_single i₀]
        · simp [C, mul_assoc, inv_mul_cancel₀ hi₀]
        · intro k hk
          simp [C, hk]
      · change (C * A) i 1 = B i 1
        rw [Matrix.mul_apply, hB i]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hJU hAJ k, mul_zero]
    rw [← hCA, ← smul_eq_mul]
    exact J.smul_mem C hAJ
  refine ⟨U, Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot.mpr ⟨hU_ne, ?_⟩⟩
  intro J₁ J₂ hJ₁ hJ₂ h₁ h₂
  rw [hsimple J₁ hJ₁ h₁, hsimple J₂ hJ₂ h₂, inf_idem]
  exact hU_ne

/-- The $2 \times 2$ rational matrix ring $M_2(\mathbb{Q})$ admits a uniform right ideal, witnessed
by the row-$0$ right ideal $\{A \in M_2(\mathbb{Q}) \mid \forall j,\, A_{1,j} = 0\}$. -/
theorem exists_isUniform_rightIdeal_matrix_two_rat :
    ∃ U : Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ),
      Module.IsUniform (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ U := by
  let U : Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ) :=
    { carrier := {A | ∀ j : Fin 2, A 1 j = 0}
      add_mem' := fun hA hB j ↦ by simp [hA j, hB j]
      zero_mem' := fun _ ↦ rfl
      smul_mem' := fun c {A} hA j ↦ by
        rw [MulOpposite.smul_eq_mul_unop, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hA k, zero_mul] }
  have hU_ne : U ≠ ⊥ := by
    refine (Submodule.ne_bot_iff U).mpr
      ⟨Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℚ), fun j ↦ by simp, fun h0 ↦ ?_⟩
    have h1 := congrFun (congrFun h0 0) 0
    simp at h1
  have hsimple : ∀ J : Submodule (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ (Matrix (Fin 2) (Fin 2) ℚ),
      J ≤ U → J ≠ ⊥ → J = U := by
    intro J hJU hJ_ne
    refine le_antisymm hJU fun B hB ↦ ?_
    obtain ⟨A, hAJ, hA0⟩ := (Submodule.ne_bot_iff J).mp hJ_ne
    have hex_col : ∃ j₀ : Fin 2, A 0 j₀ ≠ 0 := by
      by_contra! hall0
      refine hA0 (Matrix.ext fun i j ↦ ?_)
      fin_cases i
      · exact hall0 j
      · exact hJU hAJ j
    obtain ⟨j₀, hj₀⟩ := hex_col
    let C : Matrix (Fin 2) (Fin 2) ℚ :=
      Matrix.of fun k j ↦ if k = j₀ then (A 0 j₀)⁻¹ * B 0 j else 0
    have hAC : A * C = B := by
      ext i j
      fin_cases i
      · change (A * C) 0 j = B 0 j
        rw [Matrix.mul_apply, Fintype.sum_eq_single j₀]
        · simp [C, ← mul_assoc, mul_inv_cancel₀ hj₀]
        · intro k hk
          simp [C, hk]
      · change (A * C) 1 j = B 1 j
        rw [Matrix.mul_apply, hB j]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [hJU hAJ k, zero_mul]
    have hsmul : MulOpposite.op C • A = B :=
      (MulOpposite.smul_eq_mul_unop (MulOpposite.op C) A).trans hAC
    rw [← hsmul]
    exact J.smul_mem (MulOpposite.op C) hAJ
  refine ⟨U, Submodule.isUniform_iff_ne_bot_and_forall_le_inf_ne_bot.mpr ⟨hU_ne, ?_⟩⟩
  intro J₁ J₂ hJ₁ hJ₂ h₁ h₂
  rw [hsimple J₁ hJ₁ h₁, hsimple J₂ hJ₂ h₂, inf_idem]
  exact hU_ne

private def dyadicOrthIdx (n : ℕ) : Fin (n + 1) → Bool :=
  fun k ↦ decide (k.val = n)

private noncomputable def dyadicOrthIdem (n : ℕ) : DyadicMatrixDirectLimit :=
  DirectLimit.Ring.of (fun m : ℕ ↦ Matrix (Fin m → Bool) (Fin m → Bool) ℚ) dyadicMatrixHom (n + 1)
    (Matrix.single (dyadicOrthIdx n) (dyadicOrthIdx n) 1)

private lemma dyadicOrthIdem_ne_zero (n : ℕ) : dyadicOrthIdem n ≠ 0 := by
  intro h0
  have hinj := DirectLimit.Ring.of_injective dyadicMatrixHom (n + 1)
  have hmat :
      (Matrix.single (dyadicOrthIdx n) (dyadicOrthIdx n) (1 : ℚ)) = 0 :=
    hinj (h0.trans (map_zero _).symm)
  have h1 := congrFun (congrFun hmat (dyadicOrthIdx n)) (dyadicOrthIdx n)
  simp at h1

private lemma dyadicOrthIdem_mul_self (n : ℕ) :
    dyadicOrthIdem n * dyadicOrthIdem n = dyadicOrthIdem n := by
  dsimp only [dyadicOrthIdem]
  rw [← map_mul, Matrix.single_mul_single_same, one_mul]

private lemma dyadicOrthIdem_mul_of_lt {m n : ℕ} (hmn : m < n) :
    dyadicOrthIdem m * dyadicOrthIdem n = 0 := by
  dsimp only [dyadicOrthIdem]
  have hle : m + 1 ≤ n + 1 := Nat.succ_le_succ hmn.le
  rw [← DirectLimit.Ring.of_f (f := dyadicMatrixHom) hle, ← map_mul]
  convert map_zero
    (DirectLimit.Ring.of (fun k : ℕ ↦ Matrix (Fin k → Bool) (Fin k → Bool) ℚ)
      dyadicMatrixHom (n + 1))
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w = dyadicOrthIdx n
  · subst hw
    have hcol : dyadicMatrixHom (m + 1) (n + 1) hle
        (Matrix.single (dyadicOrthIdx m) (dyadicOrthIdx m) 1) i (dyadicOrthIdx n) = 0 := by
      rw [dyadicMatrixHom_apply]
      split_ifs with htail
      · rw [Matrix.single_apply_of_col_ne]
        intro hcol_eq
        have hm := congrFun hcol_eq ⟨m, Nat.lt_succ_self m⟩
        simp [dyadicOrthIdx, hmn.ne] at hm
      · rfl
    rw [hcol, zero_mul]
  · rw [Matrix.single_apply_of_row_ne (Ne.symm hw), mul_zero]

private lemma dyadicOrthIdem_mul_of_gt {k n : ℕ} (hkn : k < n) :
    dyadicOrthIdem n * dyadicOrthIdem k = 0 := by
  dsimp only [dyadicOrthIdem]
  have hle : k + 1 ≤ n + 1 := Nat.succ_le_succ hkn.le
  rw [← DirectLimit.Ring.of_f (f := dyadicMatrixHom) hle, ← map_mul]
  convert map_zero
    (DirectLimit.Ring.of (fun r : ℕ ↦ Matrix (Fin r → Bool) (Fin r → Bool) ℚ)
      dyadicMatrixHom (n + 1))
  ext i j
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun w _ ↦ ?_
  by_cases hw : w = dyadicOrthIdx n
  · subst hw
    have hrow : dyadicMatrixHom (k + 1) (n + 1) hle
        (Matrix.single (dyadicOrthIdx k) (dyadicOrthIdx k) 1) (dyadicOrthIdx n) j = 0 := by
      rw [dyadicMatrixHom_apply]
      split_ifs with htail
      · rw [Matrix.single_apply_of_row_ne]
        intro hrow_eq
        have hk := congrFun hrow_eq ⟨k, Nat.lt_succ_self k⟩
        simp [dyadicOrthIdx, hkn.ne] at hk
      · rfl
    rw [hrow, mul_zero]
  · rw [Matrix.single_apply_of_col_ne _ _ (Ne.symm hw), zero_mul]

/-- The simple unital matrix direct limit `DyadicMatrixDirectLimit` does *not* have finite left
Goldie dimension. -/
theorem not_hasFiniteGoldieDim_dyadicMatrixDirectLimit :
    ¬ Module.HasFiniteGoldieDim DyadicMatrixDirectLimit DyadicMatrixDirectLimit := by
  rw [Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
  push Not
  refine ⟨fun n ↦ Submodule.span DyadicMatrixDirectLimit {dyadicOrthIdem n}, fun n hbot ↦ ?_,
    fun n ↦ eq_bot_iff.mpr ?_⟩
  · exact dyadicOrthIdem_ne_zero n
      ((Submodule.mem_bot DyadicMatrixDirectLimit).mp
        (hbot ▸ Submodule.mem_span_singleton_self _))
  · intro z ⟨hz_n, hz_lt⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz_n
    have hidem : (r • dyadicOrthIdem n) * dyadicOrthIdem n = r • dyadicOrthIdem n := by
      rw [smul_eq_mul, mul_assoc, dyadicOrthIdem_mul_self]
    have hle_ker :
        (⨆ k < n, Submodule.span DyadicMatrixDirectLimit {dyadicOrthIdem k}) ≤
          LinearMap.ker (LinearMap.mulRight DyadicMatrixDirectLimit (dyadicOrthIdem n)) := by
      refine iSup₂_le fun k hk ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
      exact dyadicOrthIdem_mul_of_lt hk
    have hzero : (r • dyadicOrthIdem n) * dyadicOrthIdem n = 0 := hle_ker hz_lt
    rw [hidem] at hzero
    exact (Submodule.mem_bot DyadicMatrixDirectLimit).mpr hzero

/-- The simple unital ring `DyadicMatrixDirectLimit` is *not* left Goldie. -/
theorem not_isLeftGoldieRing_dyadicMatrixDirectLimit :
    ¬ IsLeftGoldieRing DyadicMatrixDirectLimit :=
  fun h ↦ not_hasFiniteGoldieDim_dyadicMatrixDirectLimit h.hasFiniteGoldieDim

/-- The simple unital ring `DyadicMatrixDirectLimit` contains *no* uniform left ideal, witnessing
that the uniform-ideal hypothesis in the Hart–Koh theorem is non-redundant on simple unital
rings. -/
theorem not_exists_isUniform_leftIdeal_dyadicMatrixDirectLimit :
    ¬ ∃ U : Submodule DyadicMatrixDirectLimit DyadicMatrixDirectLimit,
      Module.IsUniform DyadicMatrixDirectLimit U :=
  fun h ↦ not_isLeftGoldieRing_dyadicMatrixDirectLimit
    (IsSimpleRing.isLeftGoldieRing_of_exists_isUniform h)

/-- The simple unital matrix direct limit `DyadicMatrixDirectLimit` does *not* have finite right
Goldie dimension. -/
theorem not_hasFiniteGoldieDim_mulOpposite_dyadicMatrixDirectLimit :
    ¬ Module.HasFiniteGoldieDim DyadicMatrixDirectLimitᵐᵒᵖ DyadicMatrixDirectLimit := by
  rw [Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
  push Not
  refine ⟨fun n ↦ Submodule.span DyadicMatrixDirectLimitᵐᵒᵖ {dyadicOrthIdem n}, fun n hbot ↦ ?_,
    fun n ↦ eq_bot_iff.mpr ?_⟩
  · exact dyadicOrthIdem_ne_zero n
      ((Submodule.mem_bot DyadicMatrixDirectLimitᵐᵒᵖ).mp
        (hbot ▸ Submodule.mem_span_singleton_self _))
  · intro z ⟨hz_n, hz_lt⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz_n
    have hidem : dyadicOrthIdem n * (r • dyadicOrthIdem n) = r • dyadicOrthIdem n := by
      rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, dyadicOrthIdem_mul_self]
    let mulLeftN : DyadicMatrixDirectLimit →ₗ[DyadicMatrixDirectLimitᵐᵒᵖ]
        DyadicMatrixDirectLimit :=
      { toFun := fun x ↦ dyadicOrthIdem n * x
        map_add' := mul_add (dyadicOrthIdem n)
        map_smul' := fun c x ↦ by
          simp [MulOpposite.smul_eq_mul_unop, mul_assoc] }
    have hle_ker :
        (⨆ k < n, Submodule.span DyadicMatrixDirectLimitᵐᵒᵖ {dyadicOrthIdem k}) ≤
          LinearMap.ker mulLeftN := by
      refine iSup₂_le fun k hk ↦ (Submodule.span_singleton_le_iff_mem _ _).mpr ?_
      exact dyadicOrthIdem_mul_of_gt hk
    have hzero : dyadicOrthIdem n * (r • dyadicOrthIdem n) = 0 := hle_ker hz_lt
    rw [hidem] at hzero
    exact (Submodule.mem_bot DyadicMatrixDirectLimitᵐᵒᵖ).mpr hzero

/-- The simple unital ring `DyadicMatrixDirectLimit` is *not* right Goldie. -/
theorem not_isRightGoldieRing_dyadicMatrixDirectLimit :
    ¬ IsRightGoldieRing DyadicMatrixDirectLimit :=
  fun h ↦ not_hasFiniteGoldieDim_mulOpposite_dyadicMatrixDirectLimit h.hasFiniteGoldieDim

/-- The simple unital ring `DyadicMatrixDirectLimit` contains *no* uniform right ideal, witnessing
that the uniform-right-ideal hypothesis in the Hart–Koh theorem is non-redundant on simple unital
rings. -/
theorem not_exists_isUniform_rightIdeal_dyadicMatrixDirectLimit :
    ¬ ∃ U : Submodule DyadicMatrixDirectLimitᵐᵒᵖ DyadicMatrixDirectLimit,
      Module.IsUniform DyadicMatrixDirectLimitᵐᵒᵖ U :=
  fun h ↦ not_isRightGoldieRing_dyadicMatrixDirectLimit
    (IsSimpleRing.isRightGoldieRing_of_exists_isUniform h)

end Witnesses

end PaperLib
