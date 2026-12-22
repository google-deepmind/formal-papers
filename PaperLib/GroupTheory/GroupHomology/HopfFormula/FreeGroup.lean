module

public import PaperLib.GroupTheory.FreeGroup.FoxCalculus
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Augmentation

import PaperLib.GroupTheory.GroupHomology.DimensionShift
import TauCeti.RepresentationTheory.Rep.TensorShortExact

/-!
# Fox Free Resolution and Homology of Free Groups

Fox free-module isomorphism `F_k[F(α)](α) ≅ I_{F(α)}` of the free-group augmentation ideal over any
commutative ring `k` and arbitrary generator type `α`, short exactness of the tensored augmentation
sequence, vanishing of free-group and subgroup homology in degrees `≥ 2`, and the `k`-linear
identification `H₁(F(α), A) ≃ₗ[k] (α →₀ A.V)` for trivial coefficients `A`.

## Main declarations

* `Rep.foxFreeToAugmentationIdeal`, `Rep.wordTotalFoxDeriv`, `Rep.totalFoxDeriv`,
  `Rep.totalFoxDeriv_single_one_mul`, `Rep.augmentationIdealToFoxFree`,
  `Rep.augmentationι_foxFreeToAugmentationIdeal_totalFoxDeriv`, `Rep.foxAugmentationIdealIso`.
* `Rep.shortExact_augmentationSES_tensorRight`, `Rep.shortExact_res_augmentationSES_tensorRight`.
* `groupHomology.isZero_freeGroup_add_two`, `groupHomology.subsingleton_freeGroup_add_two`,
  `groupHomology.isZero_res_freeGroup_add_two`.
* `groupHomology.finsuppToH1FreeGroup`, `groupHomology.finsuppToH1FreeGroup_bijective`,
  `groupHomology.H1FreeGroupLinearEquiv`, `groupHomology.nontrivial_H1_freeGroup`.
-/

public noncomputable section
open CategoryTheory Limits MonoidalCategory Finsupp
universe u
namespace Rep
section FoxAugmentationIso
variable (k α : Type u) [CommRing k]
/-- `k[FreeGroup α]`-equivariant map `F_k[F(α)](α) ⟶ I_{F(α)}` sending `i : α` to `[x_i] - [1]`. -/
def foxFreeToAugmentationIdeal :
    Rep.free.{u, u, u} k (FreeGroup α) α ⟶ Rep.augmentationIdeal k (FreeGroup α) :=
  Rep.freeLift.{u, u, u} k (FreeGroup α) (Rep.augmentationIdeal k (FreeGroup α)) fun i ↦
    TauCeti.AugmentationIdeal.singleSub k (FreeGroup α) 1 (FreeGroup.of i)

/-- Defining expression for `Rep.foxFreeToAugmentationIdeal`. -/
theorem foxFreeToAugmentationIdeal_def : foxFreeToAugmentationIdeal k α =
    Rep.freeLift.{u, u, u} k (FreeGroup α) (Rep.augmentationIdeal k (FreeGroup α)) fun i ↦
      TauCeti.AugmentationIdeal.singleSub k (FreeGroup α) 1 (FreeGroup.of i) := (rfl)

@[simp, grind =] theorem foxFreeToAugmentationIdeal_hom_single_one (i : α) :
    (foxFreeToAugmentationIdeal k α).hom (Finsupp.single i (MonoidAlgebra.single 1 1)) =
      TauCeti.AugmentationIdeal.singleSub k (FreeGroup α) 1 (FreeGroup.of i) := by
  simp [foxFreeToAugmentationIdeal]

@[simp, grind =] theorem augmentationι_foxFreeToAugmentationIdeal_single_single
    (i : α) (g : FreeGroup α) (r : k) : (Rep.augmentationι k (FreeGroup α)).hom
        ((foxFreeToAugmentationIdeal k α).hom (Finsupp.single i (MonoidAlgebra.single g r))) =
      MonoidAlgebra.single g r *
        (MonoidAlgebra.single (FreeGroup.of i) 1 - MonoidAlgebra.single 1 1) := by
  have h1 : (foxFreeToAugmentationIdeal k α).hom (Finsupp.single i (MonoidAlgebra.single g r)) =
      r • (Rep.augmentationIdeal k (FreeGroup α)).ρ g
        (TauCeti.AugmentationIdeal.singleSub k (FreeGroup α) 1 (FreeGroup.of i)) :=
    Representation.freeLift_single_single (Rep.augmentationIdeal k (FreeGroup α)).ρ i g r _
  rw [h1, map_smul, Rep.hom_comm_apply, TauCeti.AugmentationIdeal.ι_singleSub, map_sub]
  simp [mul_sub, smul_sub]

/-- Total scalar-extended Fox derivative of `w : FreeGroup α` with no hypotheses on `α`. -/
def wordTotalFoxDeriv (w : FreeGroup α) : α →₀ MonoidAlgebra k (FreeGroup α) :=
  Finsupp.onFinset (Classical.choose (FreeGroup.exists_finset_foxGroupDeriv_eq_zero w))
    (fun i ↦ MonoidAlgebra.mapRingHom (FreeGroup α) (Int.castRingHom k)
      (FreeGroup.foxGroupDeriv i w)) fun i hi ↦ Classical.byContradiction fun h ↦ hi <| by
      rw [Classical.choose_spec (FreeGroup.exists_finset_foxGroupDeriv_eq_zero w) i h, map_zero]

/-- Defining expression for `Rep.wordTotalFoxDeriv`. -/
theorem wordTotalFoxDeriv_def (w : FreeGroup α) : wordTotalFoxDeriv k α w =
    Finsupp.onFinset (Classical.choose (FreeGroup.exists_finset_foxGroupDeriv_eq_zero w))
      (fun i ↦ MonoidAlgebra.mapRingHom (FreeGroup α) (Int.castRingHom k)
        (FreeGroup.foxGroupDeriv i w)) fun i hi ↦ Classical.byContradiction fun h ↦ hi <| by
        rw [Classical.choose_spec (FreeGroup.exists_finset_foxGroupDeriv_eq_zero w) i h,
          map_zero] := (rfl)

@[simp, grind =] theorem wordTotalFoxDeriv_apply (w : FreeGroup α) (i : α) :
    wordTotalFoxDeriv k α w i = MonoidAlgebra.mapRingHom (FreeGroup α) (Int.castRingHom k)
      (FreeGroup.foxGroupDeriv i w) := (rfl)

@[simp, grind =] theorem wordTotalFoxDeriv_one : wordTotalFoxDeriv k α 1 = 0 := by ext i; simp

/-- Total scalar-extended `k`-linear Fox derivative `k[FreeGroup α] →ₗ[k] (α →₀ k[FreeGroup α])`. -/
def totalFoxDeriv : MonoidAlgebra k (FreeGroup α) →ₗ[k] (α →₀ MonoidAlgebra k (FreeGroup α)) :=
  (Finsupp.lsum k fun w ↦ LinearMap.smulRight LinearMap.id (wordTotalFoxDeriv k α w)) ∘ₗ
    (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

/-- Defining expression for `Rep.totalFoxDeriv`. -/
theorem totalFoxDeriv_def : totalFoxDeriv k α =
    (Finsupp.lsum k fun w ↦ LinearMap.smulRight LinearMap.id (wordTotalFoxDeriv k α w)) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv k).toLinearMap := (rfl)

@[simp, grind =] theorem totalFoxDeriv_single (w : FreeGroup α) (r : k) :
    totalFoxDeriv k α (MonoidAlgebra.single w r) = r • wordTotalFoxDeriv k α w := by
  simp [totalFoxDeriv]

@[simp, grind =] theorem totalFoxDeriv_one : totalFoxDeriv k α 1 = 0 := by
  rw [MonoidAlgebra.one_def, totalFoxDeriv_single, wordTotalFoxDeriv_one, smul_zero]

/-- **1-cocycle rule for `Rep.totalFoxDeriv`**: `D([g] * u) = g • D(u) + ε(u) • D([g])`. -/
theorem totalFoxDeriv_single_one_mul (g : FreeGroup α) (u : MonoidAlgebra k (FreeGroup α)) :
    totalFoxDeriv k α (MonoidAlgebra.single g 1 * u) =
      Representation.free k (FreeGroup α) α g (totalFoxDeriv k α u) +
        MonoidAlgebra.augmentation k (FreeGroup α) u •
          totalFoxDeriv k α (MonoidAlgebra.single g 1) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [mul_add, map_add, map_add, map_add, map_add, hx, hy, add_smul]; abel
  | single w r =>
    rw [MonoidAlgebra.single_mul_single, one_mul, totalFoxDeriv_single, totalFoxDeriv_single,
      totalFoxDeriv_single, MonoidAlgebra.augmentation_single, one_smul, map_smul]
    refine Finsupp.ext fun i ↦ ?_
    simp only [add_apply, smul_apply, wordTotalFoxDeriv_apply,
      FreeGroup.foxGroupDeriv_mul, map_add, map_mul, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapRingHom_single, map_one]
    have hlin : ∀ f : α →₀ MonoidAlgebra k (FreeGroup α),
        Representation.free k (FreeGroup α) α g f i = MonoidAlgebra.single g (1 : k) * f i :=
      fun f ↦ Finsupp.induction_linear f (by simp)
        (fun f₁ f₂ hf₁ hf₂ ↦ by simp [hf₁, hf₂, mul_add]) fun j v ↦ by
          rw [Representation.finsupp_single]
          have hv : Representation.leftRegular k (FreeGroup α) g v =
              MonoidAlgebra.single g (1 : k) * v := by
            rw [← Representation.asAlgebraHom_ofMulAction_smul_eq_mul,
              Representation.asAlgebraHom_single_one]
          classical simp [hv, Finsupp.single_apply, mul_ite]
    rw [hlin (wordTotalFoxDeriv k α w), wordTotalFoxDeriv_apply, smul_add, add_comm]

private lemma augmentation_augmentationι_eq_zero (x : (Rep.augmentationIdeal k (FreeGroup α)).V) :
    MonoidAlgebra.augmentation k (FreeGroup α)
      ((Rep.augmentationι k (FreeGroup α)).hom x) = 0 := by
  rw [← Rep.augmentation_hom_apply]
  exact congrArg (fun f : Rep.augmentationIdeal k (FreeGroup α) ⟶ Rep.trivial k (FreeGroup α) k ↦
    f.hom x) (Rep.augmentationι_comp_augmentation k (FreeGroup α))

/-- `k[FreeGroup α]`-equivariant Fox map `I_{F(α)} ⟶ F_k[F(α)](α)` restricting `totalFoxDeriv`. -/
def augmentationIdealToFoxFree :
    Rep.augmentationIdeal k (FreeGroup α) ⟶ Rep.free.{u, u, u} k (FreeGroup α) α :=
  Rep.ofHom ⟨totalFoxDeriv k α ∘ₗ (Rep.augmentationι k (FreeGroup α)).hom.toLinearMap,
    fun g ↦ LinearMap.ext fun (x : (Rep.augmentationIdeal k (FreeGroup α)).V) ↦ by
      change totalFoxDeriv k α ((Rep.augmentationι k (FreeGroup α)).hom
          ((Rep.augmentationIdeal k (FreeGroup α)).ρ g x)) =
        Representation.free k (FreeGroup α) α g
          (totalFoxDeriv k α ((Rep.augmentationι k (FreeGroup α)).hom x))
      have hact : (Rep.leftRegular k (FreeGroup α)).ρ g
          ((Rep.augmentationι k (FreeGroup α)).hom x) =
          MonoidAlgebra.single g 1 * (Rep.augmentationι k (FreeGroup α)).hom x := by
        change Representation.leftRegular k (FreeGroup α) g _ = _
        rw [← Representation.asAlgebraHom_ofMulAction_smul_eq_mul,
          Representation.asAlgebraHom_single_one]
      rw [Rep.hom_comm_apply, hact, totalFoxDeriv_single_one_mul,
        augmentation_augmentationι_eq_zero, zero_smul, add_zero]⟩

/-- Defining expression for `Rep.augmentationIdealToFoxFree`. -/
theorem augmentationIdealToFoxFree_def : (augmentationIdealToFoxFree k α).hom.toLinearMap =
    totalFoxDeriv k α ∘ₗ (Rep.augmentationι k (FreeGroup α)).hom.toLinearMap := (rfl)

@[simp, grind =] theorem augmentationIdealToFoxFree_hom_apply
    (x : (Rep.augmentationIdeal k (FreeGroup α)).V) : (augmentationIdealToFoxFree k α).hom x =
      totalFoxDeriv k α ((Rep.augmentationι k (FreeGroup α)).hom x) := (rfl)

private lemma finset_sum_finsupp_apply {β M : Type*} [AddCommMonoid M] (S : Finset β)
    (f : β → β →₀ M) (j : β) : (∑ b ∈ S, f b) j = ∑ b ∈ S, f b j := by
  classical
  refine Finset.induction_on S (by simp) fun a s ha ih ↦ by
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Fox's fundamental identity over `k`: projecting `u` to `u - ε(u) · [1]` via `totalFoxDeriv`. -/
theorem augmentationι_foxFreeToAugmentationIdeal_totalFoxDeriv
    (u : MonoidAlgebra k (FreeGroup α)) : (Rep.augmentationι k (FreeGroup α)).hom
        ((foxFreeToAugmentationIdeal k α).hom (totalFoxDeriv k α u)) =
      u - MonoidAlgebra.single 1 (MonoidAlgebra.augmentation k (FreeGroup α) u) := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add y z hy hz => rw [map_add, map_add, map_add, hy, hz, map_add, MonoidAlgebra.single_add]; abel
  | single w r =>
    rw [totalFoxDeriv_single, map_smul, map_smul, MonoidAlgebra.augmentation_single]
    let S := Classical.choose (FreeGroup.exists_finset_foxGroupDeriv_eq_zero w)
    have hS := Classical.choose_spec (FreeGroup.exists_finset_foxGroupDeriv_eq_zero w)
    have hsum : wordTotalFoxDeriv k α w =
        ∑ j ∈ S, Finsupp.single j (MonoidAlgebra.mapRingHom (FreeGroup α) (Int.castRingHom k)
          (FreeGroup.foxGroupDeriv j w)) := by
      classical
      refine Finsupp.ext fun j ↦ ?_; rw [wordTotalFoxDeriv_apply, finset_sum_finsupp_apply]
      by_cases hj : j ∈ S
      · rw [Finset.sum_eq_single j (fun b _ hbj ↦ Finsupp.single_eq_of_ne hbj.symm)
          (fun h ↦ (h hj).elim), Finsupp.single_eq_same]
      · rw [Finset.sum_eq_zero fun b hb ↦
            Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hb hj).symm, hS j hj, map_zero]
    have hterm : ∀ j : α, (Rep.augmentationι k (FreeGroup α)).hom
        ((foxFreeToAugmentationIdeal k α).hom (Finsupp.single j
          (MonoidAlgebra.mapRingHom (FreeGroup α) (Int.castRingHom k)
            (FreeGroup.foxGroupDeriv j w)))) =
        MonoidAlgebra.mapRingHom (FreeGroup α) (Int.castRingHom k)
          (FreeGroup.foxGroupDeriv j w *
            (MonoidAlgebra.of ℤ (FreeGroup α) (FreeGroup.of j) - 1)) := fun j ↦ by
      simp only [map_mul, map_sub, map_one, MonoidAlgebra.one_def, MonoidAlgebra.of_apply,
        MonoidAlgebra.mapRingHom_single]
      exact MonoidAlgebra.induction_linear
        (MonoidAlgebra.mapRingHom (FreeGroup α) (Int.castRingHom k) (FreeGroup.foxGroupDeriv j w))
        (by simp)
        (fun v₁ v₂ hv₁ hv₂ ↦ by rw [Finsupp.single_add, map_add, map_add, hv₁, hv₂, add_mul])
        (fun g c ↦ augmentationι_foxFreeToAugmentationIdeal_single_single k α j g c)
    rw [hsum, map_sum, map_sum]
    simp_rw [hterm, ← map_sum, FreeGroup.sum_foxGroupDeriv_mul_sub_one_of_subset w S hS,
      map_sub, map_one, MonoidAlgebra.of_apply, MonoidAlgebra.mapRingHom_single, map_one,
      MonoidAlgebra.one_def, smul_sub, MonoidAlgebra.smul_single', mul_one]

/-- `Rep.foxFreeToAugmentationIdeal` followed by `Rep.augmentationIdealToFoxFree` is `𝟙`. -/
@[reassoc (attr := simp)] theorem foxFreeToAugmentationIdeal_comp_augmentationIdealToFoxFree :
    foxFreeToAugmentationIdeal k α ≫ augmentationIdealToFoxFree k α = 𝟙 _ :=
  Rep.free_ext _ _ _ _ _ fun i ↦ by
    change totalFoxDeriv k α ((Rep.augmentationι k (FreeGroup α)).hom
        ((foxFreeToAugmentationIdeal k α).hom (Finsupp.single i (MonoidAlgebra.single 1 1)))) =
      Finsupp.single i (MonoidAlgebra.single 1 1)
    rw [augmentationι_foxFreeToAugmentationIdeal_single_single, ← MonoidAlgebra.one_def, one_mul,
      MonoidAlgebra.one_def, map_sub, totalFoxDeriv_single, totalFoxDeriv_single, one_smul,
      one_smul]
    classical
    refine Finsupp.ext fun j ↦ ?_
    rw [sub_apply, wordTotalFoxDeriv_apply, wordTotalFoxDeriv_apply,
      FreeGroup.foxGroupDeriv_one, map_zero, sub_zero, FreeGroup.foxGroupDeriv_of,
      Finsupp.single_apply]
    by_cases hij : i = j
    · subst hij; simp [MonoidAlgebra.one_def]
    · simp [hij, Ne.symm hij]

/-- `Rep.augmentationIdealToFoxFree` followed by `Rep.foxFreeToAugmentationIdeal` is `𝟙`. -/
@[reassoc (attr := simp)] theorem augmentationIdealToFoxFree_comp_foxFreeToAugmentationIdeal :
    augmentationIdealToFoxFree k α ≫ foxFreeToAugmentationIdeal k α = 𝟙 _ := by
  ext x; apply TauCeti.AugmentationIdeal.augmentationι_injective k (FreeGroup α)
  change (Rep.augmentationι k (FreeGroup α)).hom ((foxFreeToAugmentationIdeal k α).hom
      (totalFoxDeriv k α ((Rep.augmentationι k (FreeGroup α)).hom x))) =
    (Rep.augmentationι k (FreeGroup α)).hom x
  rw [augmentationι_foxFreeToAugmentationIdeal_totalFoxDeriv,
    augmentation_augmentationι_eq_zero, MonoidAlgebra.single_zero, sub_zero]

/-- **Fox Free-Module Isomorphism**: `F_k[F(α)](α) ≅ I_{F(α)}` over any `CommRing k` and `α`. -/
def foxAugmentationIdealIso :
    Rep.free.{u, u, u} k (FreeGroup α) α ≅ Rep.augmentationIdeal k (FreeGroup α) :=
  ⟨foxFreeToAugmentationIdeal k α, augmentationIdealToFoxFree k α,
    foxFreeToAugmentationIdeal_comp_augmentationIdealToFoxFree k α,
    augmentationIdealToFoxFree_comp_foxFreeToAugmentationIdeal k α⟩

/-- Defining expression for `Rep.foxAugmentationIdealIso`. -/
theorem foxAugmentationIdealIso_def : foxAugmentationIdealIso k α =
    ⟨foxFreeToAugmentationIdeal k α, augmentationIdealToFoxFree k α,
      foxFreeToAugmentationIdeal_comp_augmentationIdealToFoxFree k α,
      augmentationIdealToFoxFree_comp_foxFreeToAugmentationIdeal k α⟩ := (rfl)

@[simp, grind =] theorem foxAugmentationIdealIso_hom :
    (foxAugmentationIdealIso k α).hom = foxFreeToAugmentationIdeal k α := (rfl)

@[simp, grind =] theorem foxAugmentationIdealIso_inv :
    (foxAugmentationIdealIso k α).inv = augmentationIdealToFoxFree k α := (rfl)
end FoxAugmentationIso
section AugmentationTensor
variable {k G : Type u} [CommRing k] [Group G]
/-- Tensoring `Rep.augmentationSES k G` on the right with any `A : Rep k G` is short exact. -/
theorem shortExact_augmentationSES_tensorRight (A : Rep.{u} k G) :
    ((Rep.augmentationSES k G).map (tensorRight A)).ShortExact := by
  rw [Rep.augmentationSES_def]
  exact Rep.shortExact_map_tensorRight_of_rightInverse
    (Rep.augmentationSES_def k G ▸ (Rep.augmentationSES_shortExact k G).exact) A
    (s := MonoidAlgebra.lsingle (1 : G)) fun r ↦
      (Rep.augmentation_hom_apply k G (MonoidAlgebra.single 1 r)).trans
        (MonoidAlgebra.augmentation_single k 1 r)

/-- Restricting `(Rep.augmentationSES k G).map (tensorRight A)` to `S ≤ G` is short exact. -/
theorem shortExact_res_augmentationSES_tensorRight (S : Subgroup G) (A : Rep.{u} k G) :
    (((Rep.augmentationSES k G).map (tensorRight A)).map (Rep.resFunctor S.subtype)).ShortExact :=
  (Rep.shortExact_res S.subtype).mpr (shortExact_augmentationSES_tensorRight A)
end AugmentationTensor
end Rep
namespace groupHomology
section FreeGroupHomology
variable {k α : Type u} [CommRing k]
/-- **Free-group homology vanishes in degrees `≥ 2`** for arbitrary `A : Rep k (FreeGroup α)`. -/
theorem isZero_freeGroup_add_two (A : Rep.{u} k (FreeGroup α)) (n : ℕ) :
    IsZero (groupHomology A (n + 2)) := by
  let T := (Rep.augmentationSES k (FreeGroup α)).map (tensorRight A)
  have hX₁ : IsZero (groupHomology T.X₁ (n + 1)) :=
    (isZero_free_tensor_succ α A n).of_iso ((functor k (FreeGroup α) (n + 1)).mapIso
      (whiskerRightIso (Rep.foxAugmentationIdealIso k α).symm A))
  exact ((mapShortComplex₃_exact (Rep.shortExact_augmentationSES_tensorRight A)
    (i := n + 2) (j := n + 1) rfl).isZero_of_both_zeros
    ((isZero_leftRegular_tensor_succ A (n + 1)).eq_of_src _ _) (hX₁.eq_of_tgt _ _)).of_iso
    ((functor k (FreeGroup α) (n + 2)).mapIso (λ_ A).symm)

/-- Subsingleton form of `groupHomology.isZero_freeGroup_add_two`. -/
theorem subsingleton_freeGroup_add_two (A : Rep.{u} k (FreeGroup α)) (n : ℕ) :
    Subsingleton (groupHomology A (n + 2)) :=
  (ModuleCat.isZero_iff_subsingleton (M := groupHomology A (n + 2))).1
    (isZero_freeGroup_add_two A n)

/-- **Restricted homology on subgroups `S ≤ FreeGroup α` vanishes in degrees `≥ 2`**. -/
theorem isZero_res_freeGroup_add_two (S : Subgroup (FreeGroup α))
    (A : Rep.{u} k (FreeGroup α)) (n : ℕ) :
    IsZero (groupHomology (Rep.res S.subtype A) (n + 2)) := by
  let T := ((Rep.augmentationSES k (FreeGroup α)).map (tensorRight A)).map
    (Rep.resFunctor S.subtype)
  have hX₁ : IsZero (groupHomology T.X₁ (n + 1)) :=
    (isZero_res_free_tensor_succ S α A n).of_iso ((functor k S (n + 1)).mapIso
      ((Rep.resFunctor S.subtype).mapIso
        (whiskerRightIso (Rep.foxAugmentationIdealIso k α).symm A)))
  exact ((mapShortComplex₃_exact (Rep.shortExact_res_augmentationSES_tensorRight S A)
    (i := n + 2) (j := n + 1) rfl).isZero_of_both_zeros
    ((isZero_res_leftRegular_tensor_succ S A (n + 1)).eq_of_src _ _) (hX₁.eq_of_tgt _ _)).of_iso
    ((functor k S (n + 2)).mapIso ((Rep.resFunctor S.subtype).mapIso (λ_ A).symm))

variable (k) in
private def freeWordToFinsupp {M : Type u} [AddCommGroup M] [Module k M]
    (w : FreeGroup α) : M →ₗ[k] (α →₀ M) where
  toFun a := Multiplicative.toAdd
    (FreeGroup.lift (fun i ↦ Multiplicative.ofAdd (Finsupp.single i a)) w)
  map_add' a b := FreeGroup.induction_on w (by simp) (fun _ ↦ by simp [Finsupp.single_add])
    (fun _ ih ↦ by simp only [map_inv, toAdd_inv, ih]; abel)
    (fun _ _ ihu ihv ↦ by simp only [map_mul, toAdd_mul, ihu, ihv]; abel)
  map_smul' r a := by
    dsimp; exact FreeGroup.induction_on w (by simp) (fun _ ↦ by simp)
      (fun _ ih ↦ by rw [map_inv, toAdd_inv, ih, map_inv, toAdd_inv, smul_neg])
      (fun _ _ ihu ihv ↦ by simp [ihu, ihv, smul_add])

@[simp] private lemma freeWordToFinsupp_one {M : Type u} [AddCommGroup M] [Module k M] (a : M) :
    freeWordToFinsupp k (1 : FreeGroup α) a = 0 := by simp [freeWordToFinsupp]

@[simp] private lemma freeWordToFinsupp_of {M : Type u} [AddCommGroup M] [Module k M]
    (i : α) (a : M) : freeWordToFinsupp k (FreeGroup.of i) a = Finsupp.single i a := by
  simp [freeWordToFinsupp]

@[simp] private lemma freeWordToFinsupp_mul {M : Type u} [AddCommGroup M] [Module k M]
    (u v : FreeGroup α) (a : M) :
    freeWordToFinsupp k (u * v) a = freeWordToFinsupp k u a + freeWordToFinsupp k v a := by
  simp [freeWordToFinsupp]

@[simp] private lemma freeWordToFinsupp_inv {M : Type u} [AddCommGroup M] [Module k M]
    (u : FreeGroup α) (a : M) :
    freeWordToFinsupp k u⁻¹ a = -freeWordToFinsupp k u a := by simp [freeWordToFinsupp]
section H1FreeGroup
variable (A : Rep.{u} k (FreeGroup α)) [A.IsTrivial]
/-- Canonical `k`-linear map `(α →₀ A.V) →ₗ[k] H₁(F(α), A)` for trivial `A`. -/
def finsuppToH1FreeGroup : (α →₀ A.V) →ₗ[k] groupHomology A 1 :=
  Finsupp.lsum k fun i ↦
    (H1π A).hom ∘ₗ (cycles₁IsoOfIsTrivial A).inv.hom ∘ₗ Finsupp.lsingle (FreeGroup.of i)

/-- Defining expression for `groupHomology.finsuppToH1FreeGroup`. -/
theorem finsuppToH1FreeGroup_def : finsuppToH1FreeGroup A =
    Finsupp.lsum k fun i ↦
      (H1π A).hom ∘ₗ (cycles₁IsoOfIsTrivial A).inv.hom ∘ₗ Finsupp.lsingle (FreeGroup.of i) := (rfl)

@[simp, grind =] theorem finsuppToH1FreeGroup_single (i : α) (a : A.V) :
    finsuppToH1FreeGroup A (Finsupp.single i a) =
      (H1π A).hom ((cycles₁IsoOfIsTrivial A).inv.hom (Finsupp.single (FreeGroup.of i) a)) := by
  simp [finsuppToH1FreeGroup]

private lemma finsuppToH1FreeGroup_lsum_eq (c : FreeGroup α →₀ A.V) :
    finsuppToH1FreeGroup A (Finsupp.lsum k (freeWordToFinsupp k (M := A.V)) c) =
      (H1π A).hom ((cycles₁IsoOfIsTrivial A).inv.hom c) := by
  refine Finsupp.induction_linear c (by simp)
    (fun f g hf hg ↦ by simp only [map_add, hf, hg]) fun w a ↦ ?_
  simp only [Finsupp.lsum_single]
  induction w using FreeGroup.induction_on with
  | one =>
    simp only [freeWordToFinsupp_one, map_zero]
    exact ((H1π_eq_zero_iff _).2 (single_one_mem_boundaries₁ a)).symm
  | of i => simp
  | inv_of i ih =>
    rw [freeWordToFinsupp_inv, map_neg, ih]; symm
    rw [eq_neg_iff_add_eq_zero, ← map_add, H1π_eq_zero_iff, Submodule.coe_add,
      cycles₁IsoOfIsTrivial_inv_apply, cycles₁IsoOfIsTrivial_inv_apply]
    simpa [Representation.isTrivial_apply] using
      single_inv_ρ_self_add_single_mem_boundaries₁ (A := A) (FreeGroup.of i) a
  | mul u v ihu ihv =>
    rw [freeWordToFinsupp_mul, map_add, ihu, ihv, ← map_add, ← map_add]; symm
    refine (H1π_eq_iff _ _).2 ⟨-Finsupp.single (u, v) a, ?_⟩
    rw [map_neg, d₂₁_single (A := A), Representation.isTrivial_apply,
      cycles₁IsoOfIsTrivial_inv_apply, cycles₁IsoOfIsTrivial_inv_apply]; abel

/-- `groupHomology.finsuppToH1FreeGroup A` is bijective for every trivial representation `A`. -/
theorem finsuppToH1FreeGroup_bijective : Function.Bijective (finsuppToH1FreeGroup A) := by
  refine ⟨(LinearMap.ker_eq_bot).1 <| eq_bot_iff.2 fun f hf ↦ ?_, fun z ↦ ?_⟩
  · rw [LinearMap.mem_ker] at hf
    let liftGen : (α →₀ A.V) →ₗ[k] (FreeGroup α →₀ A.V) :=
      Finsupp.lsum k fun i ↦ (Finsupp.lsingle (FreeGroup.of i) : A.V →ₗ[k] (FreeGroup α →₀ A.V))
    have hret : ∀ g : α →₀ A.V,
        Finsupp.lsum k (freeWordToFinsupp k (M := A.V)) (liftGen g) = g := fun g ↦
      Finsupp.induction_linear g (by simp [liftGen])
        (fun x y hx hy ↦ by rw [map_add, map_add, hx, hy]) fun i a ↦ by simp [liftGen]
    let x := (cycles₁IsoOfIsTrivial A).inv.hom (liftGen f)
    have hx : (H1π A).hom x = finsuppToH1FreeGroup A f := by
      simpa [x, hret f] using (finsuppToH1FreeGroup_lsum_eq A (liftGen f)).symm
    rcases (H1π_eq_zero_iff x).1 (hx.trans hf) with ⟨d, hd⟩
    have hlin : Finsupp.lsum k (freeWordToFinsupp k (M := A.V)) ∘ₗ (d₂₁ A).hom = 0 :=
      Finsupp.lhom_ext fun ⟨u, v⟩ a ↦ by
        change (Finsupp.lsum k (freeWordToFinsupp k (M := A.V)))
          (d₂₁ A (Finsupp.single (u, v) a)) = 0
        rw [d₂₁_single (A := A), Representation.isTrivial_apply, map_add, map_sub]
        simp only [Finsupp.lsum_single, freeWordToFinsupp_mul]; abel
    have hxf : Finsupp.lsum k (freeWordToFinsupp k (M := A.V)) x.val = f := hret f
    rw [← hxf, ← hd]; exact LinearMap.congr_fun hlin d
  · refine H1_induction_on z fun x ↦ ⟨Finsupp.lsum k (freeWordToFinsupp k (M := A.V)) x.val, ?_⟩
    rw [finsuppToH1FreeGroup_lsum_eq, show (cycles₁IsoOfIsTrivial A).inv.hom x.val = x by ext; rfl]

/-- **First Homology of Free Groups**: `H₁(F(α), A) ≃ₗ[k] (α →₀ A.V)` for trivial `A`. -/
def H1FreeGroupLinearEquiv : groupHomology A 1 ≃ₗ[k] (α →₀ A.V) :=
  (LinearEquiv.ofBijective (finsuppToH1FreeGroup A) (finsuppToH1FreeGroup_bijective A)).symm

/-- Defining expression for `groupHomology.H1FreeGroupLinearEquiv`. -/
theorem H1FreeGroupLinearEquiv_def : H1FreeGroupLinearEquiv A =
    (LinearEquiv.ofBijective (finsuppToH1FreeGroup A) (finsuppToH1FreeGroup_bijective A)).symm :=
  (rfl)

@[simp, grind =] theorem H1FreeGroupLinearEquiv_symm_single (i : α) (a : A.V) :
    (H1FreeGroupLinearEquiv A).symm (Finsupp.single i a) =
      (H1π A).hom ((cycles₁IsoOfIsTrivial A).inv.hom (Finsupp.single (FreeGroup.of i) a)) := by
  simp [H1FreeGroupLinearEquiv]

@[simp, grind =] theorem H1FreeGroupLinearEquiv_H1π_of (i : α) (a : A.V) : H1FreeGroupLinearEquiv A
        ((H1π A).hom ((cycles₁IsoOfIsTrivial A).inv.hom (Finsupp.single (FreeGroup.of i) a))) =
      Finsupp.single i a := by
  rw [← H1FreeGroupLinearEquiv_symm_single, LinearEquiv.apply_symm_apply]

/-- `H1FreeGroupLinearEquiv` sends the `H₁` class of generator `FreeGroup.of i` with coefficient
`a` to `Finsupp.single i a`. -/
@[grind =] theorem H1FreeGroupLinearEquiv_mkH1OfIsTrivial_of (i : α) (a : A.V) :
    H1FreeGroupLinearEquiv A
        (mkH1OfIsTrivial A (Additive.ofMul (Group.Abelianization.of (FreeGroup.of i))) a) =
      Finsupp.single i a := by
  rw [mkH1OfIsTrivial_apply]; exact H1FreeGroupLinearEquiv_H1π_of A i a

/-- When `α` is nonempty and `A.V` is nontrivial, `H₁(FreeGroup α, A)` is nontrivial. -/
theorem nontrivial_H1_freeGroup [Nonempty α] [Nontrivial A.V] : Nontrivial (groupHomology A 1) := by
  obtain ⟨i⟩ := ‹Nonempty α›; obtain ⟨a, ha⟩ := exists_ne (0 : A.V)
  have : Nontrivial (α →₀ A.V) := ⟨Finsupp.single i a, 0, Finsupp.single_ne_zero.2 ha⟩
  exact (H1FreeGroupLinearEquiv A).toEquiv.nontrivial
end H1FreeGroup
end FreeGroupHomology
end groupHomology
