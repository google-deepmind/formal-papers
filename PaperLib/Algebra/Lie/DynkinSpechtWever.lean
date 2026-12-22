module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RepresentationTheory.Basic

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.NoncommRing

/-!
# Dynkin–Specht–Wever Lie Idempotent and Graded Symmetrizers

This module develops the Dynkin–Specht–Wever (DSW) element `β_k ∈ R[S_k]`, its quasi-idempotence
`β_k² = k • β_k`, its idempotent splitting on `S_k`-modules when `k` is a unit in `R`, and graded
symmetric-group symmetrizers and cyclic-shift linear dependence:

1. **Idempotent splitting**: `LinearMap.equivRangeProdKerOfIdempotent` splits `M` along any
   idempotent `f : M →ₗ[R] M` as `M ≃ₗ[R] LinearMap.range f × LinearMap.ker f`.
2. **DSW element & theorem**: `finCycle k`, `permEmbedRight k`, and `dswElem R k`, mapping via
   `wordEmbed R k` to `[x₀, [x₁, …, x_{k - 1}]]` in `FreeAlgebra R (Fin k)`. Using `dynkinBracket`
   and `degreeDeriv`, we prove `dswElem R k * dswElem R k = (k : R) • dswElem R k` (`k ≥ 1`) and
   construct `dswIdempotent`, `dswIdempotentZMod`, and `dswSplitting`.
3. **Graded symmetrizers & cyclic shifts**: `gradedPermSign`, `totalSymmetrizer`,
   `lastFixingSymmetrizer`, `cyclicShiftPerm`, coset decomposition, and cyclic-shift spanning and
   unique linear-dependence characterization on `S_l`-graded-invariant vectors.

## Main declarations

* `LinearMap.equivRangeProdKerOfIdempotent`, `LieAlgebra.DynkinSpechtWever.finCycle`,
  `permEmbedRight`, `dswElem`, `wordEmbed`, `iteratedBracket`, `wordEmbed_dswElem`, `dynkinBracket`,
  `degreeDeriv`, `dynkinBracket_eq_degreeDeriv_of_mem_lieSpan`, `dswElem_mul_dswElem`,
  `dswIdempotent`, `dswIdempotentZMod`, `dswSplitting`, `gradedPermSign`, `totalSymmetrizer`,
  `lastFixingSymmetrizer`, `cyclicShiftPerm`,
  `totalSymmetrizer_eq_sum_cyclicShiftPerm_mul_lastFixing`,
  `factorial_smul_sum_cyclicShiftPerm_eq_totalSymmetrizer_apply`,
  `sum_smul_cyclicShiftPerm_eq_zero_iff`.
-/

public section

namespace LinearMap

section IdempotentSplitting

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Explicit direct-sum splitting `M ≃ₗ[R] range f × ker f` induced by an idempotent linear
endomorphism `f : M →ₗ[R] M` (`f.comp f = f`), sending `x ↦ (f x, x - f x)`. -/
def equivRangeProdKerOfIdempotent (f : M →ₗ[R] M) (hf : f.comp f = f) :
    M ≃ₗ[R] LinearMap.range f × LinearMap.ker f where
  toFun x := (⟨f x, LinearMap.mem_range_self f x⟩, ⟨x - f x, by
    rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hf, sub_self]⟩)
  invFun p := p.1.val + p.2.val
  map_add' x y := by ext <;> simp [sub_add_sub_comm]
  map_smul' r x := by ext <;> simp [smul_sub]
  left_inv x := by simp
  right_inv := fun ⟨⟨_, x, rfl⟩, ⟨y, hy⟩⟩ ↦ by
    have hfx : f (f x) = f x := by rw [← LinearMap.comp_apply, hf]
    ext <;> simp [hfx, LinearMap.mem_ker.mp hy]

@[simp, grind =] theorem equivRangeProdKerOfIdempotent_apply_fst (f : M →ₗ[R] M)
    (hf : f.comp f = f) (x : M) : ((equivRangeProdKerOfIdempotent f hf x).1 : M) = f x := by rfl

@[simp, grind =] theorem equivRangeProdKerOfIdempotent_apply_snd (f : M →ₗ[R] M)
    (hf : f.comp f = f) (x : M) : ((equivRangeProdKerOfIdempotent f hf x).2 : M) = x - f x := by rfl

@[simp, grind =] theorem equivRangeProdKerOfIdempotent_symm_apply (f : M →ₗ[R] M)
    (hf : f.comp f = f) (p : LinearMap.range f × LinearMap.ker f) :
    (equivRangeProdKerOfIdempotent f hf).symm p = p.1.val + p.2.val := by rfl

end IdempotentSplitting

end LinearMap

namespace LieAlgebra.DynkinSpechtWever

section PermElements

/-- The standard `k`-cycle `0 ↦ 1 ↦ ⋯ ↦ k - 1 ↦ 0` on `Fin k`, defined as `finRotate k`. -/
def finCycle (k : ℕ) : Equiv.Perm (Fin k) := finRotate k

theorem finCycle_def (k : ℕ) : finCycle k = finRotate k := by rfl

@[simp, grind =] theorem finCycle_zero : finCycle 0 = 1 := by rfl

@[simp, grind =] theorem finCycle_one : finCycle 1 = 1 := Subsingleton.elim _ _

@[simp, grind =] theorem finCycle_apply (k : ℕ) (i : Fin (k + 1)) : finCycle (k + 1) i = i + 1 :=
  finRotate_apply i

@[grind =] theorem finCycle_last (k : ℕ) : finCycle (k + 1) (Fin.last k) = 0 := finRotate_last

@[simp, grind =] theorem finCycle_symm_apply (k : ℕ) (i : Fin (k + 1)) :
    (finCycle (k + 1)).symm i = i - 1 := finRotate_symm_apply i

@[grind =] theorem finCycle_symm_zero (k : ℕ) : (finCycle (k + 1)).symm 0 = Fin.last k :=
  (finCycle (k + 1)).injective (by simp)

/-- Block embedding `S_k ↪ S_{k + 1}` fixing `0` and acting on `{1, …, k}` via `Fin.succ`. -/
def permEmbedRight (k : ℕ) : Equiv.Perm (Fin k) →* Equiv.Perm (Fin (k + 1)) where
  toFun σ := { toFun := Fin.cases 0 (fun i ↦ (σ i).succ),
               invFun := Fin.cases 0 (fun i ↦ (σ.symm i).succ),
               left_inv := Fin.cases rfl (fun i ↦ by simp),
               right_inv := Fin.cases rfl (fun i ↦ by simp) }
  map_one' := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
  map_mul' _ _ := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i

@[simp, grind =] theorem permEmbedRight_apply_zero (k : ℕ) (σ : Equiv.Perm (Fin k)) :
    permEmbedRight k σ 0 = 0 := by rfl

@[simp, grind =] theorem permEmbedRight_apply_succ (k : ℕ) (σ : Equiv.Perm (Fin k)) (i : Fin k) :
    permEmbedRight k σ i.succ = (σ i).succ := by rfl

/-- `permEmbedRight k` is an injective group homomorphism. -/
theorem permEmbedRight_injective (k : ℕ) : Function.Injective (permEmbedRight k) := fun _ _ h ↦
  Equiv.ext fun i ↦ Fin.succ_injective k (congrArg (fun π : Equiv.Perm (Fin (k + 1)) ↦ π i.succ) h)

/-- The recursive **Dynkin–Specht–Wever element** `β_k ∈ R[S_k]`: `β_0 = 1`, `β_1 = 1`, and
`β_{k + 2} = embed(β_{k + 1}) * (1 - finCycle (k + 2))`. -/
noncomputable def dswElem (R : Type*) [CommRing R] : (k : ℕ) → MonoidAlgebra R (Equiv.Perm (Fin k))
  | 0 | 1 => 1
  | k + 2 => MonoidAlgebra.mapDomainRingHom R (permEmbedRight (k + 1)) (dswElem R (k + 1)) *
      (1 - MonoidAlgebra.single (finCycle (k + 2)) 1)

@[simp, grind =] theorem dswElem_zero (R : Type*) [CommRing R] : dswElem R 0 = 1 := by rfl

@[simp, grind =] theorem dswElem_one (R : Type*) [CommRing R] : dswElem R 1 = 1 := by rfl

/-- Recursive defining equation for `dswElem R (k + 2)`. -/
theorem dswElem_succ_succ (R : Type*) [CommRing R] (k : ℕ) :
    dswElem R (k + 2) =
      MonoidAlgebra.mapDomainRingHom R (permEmbedRight (k + 1)) (dswElem R (k + 1)) *
        (1 - MonoidAlgebra.single (finCycle (k + 2)) 1) := by rfl

/-- Recursive formula for `dswElem R (k + 1)` whenever `1 ≤ k`. -/
theorem dswElem_succ_of_pos (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    dswElem R (k + 1) = MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) (dswElem R k) *
      (1 - MonoidAlgebra.single (finCycle (k + 1)) 1) := by
  match k, hk with | _ + 1, _ => rfl

/-- Explicit formula for `dswElem R 2 = 1 - (0 1)`. -/
theorem dswElem_two (R : Type*) [CommRing R] :
    dswElem R 2 = 1 - MonoidAlgebra.single (finCycle 2) 1 := by
  rw [dswElem_succ_succ, dswElem_one, map_one, one_mul]

/-- Explicit formula for `dswElem R 3 = (1 - (1 2)) * (1 - (0 1 2))`. -/
theorem dswElem_three (R : Type*) [CommRing R] :
    dswElem R 3 = (1 - MonoidAlgebra.single (permEmbedRight 2 (finCycle 2)) 1) *
        (1 - MonoidAlgebra.single (finCycle 3) 1) := by
  rw [dswElem_succ_succ, dswElem_two, map_sub, map_one, MonoidAlgebra.mapDomainRingHom_apply,
    MonoidAlgebra.mapDomain_single]

private lemma coeff_mapDomain_permEmbedRight {R : Type*} [CommRing R] (k : ℕ)
    (a : MonoidAlgebra R (Equiv.Perm (Fin k))) (σ : Equiv.Perm (Fin k)) :
    (MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) a).coeff (permEmbedRight k σ) =
      a.coeff σ := by
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
  exact Finsupp.mapDomain_apply_of_injective (permEmbedRight_injective k) a.coeff σ

private lemma coeff_mapDomain_permEmbedRight_of_ne_zero {R : Type*} [CommRing R] (k : ℕ)
    (a : MonoidAlgebra R (Equiv.Perm (Fin k))) {π : Equiv.Perm (Fin (k + 1))} (hπ : π 0 ≠ 0) :
    (MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) a).coeff π = 0 := by
  rw [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain, MonoidAlgebra.coeff_ofCoeff]
  apply Finsupp.mapDomain_of_notMem_range; rintro ⟨σ, rfl⟩; exact hπ rfl

private lemma coeff_mul_single_one {R G : Type*} [CommRing R] [Group G]
    (a : MonoidAlgebra R G) (g h : G) :
    (a * MonoidAlgebra.single g 1).coeff h = a.coeff (h * g⁻¹) := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of x =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases hx : h * g⁻¹ = x
    · subst hx; simp
    · simp [hx, show h ≠ x * g from fun heq ↦ hx (by simp [heq])]
  | add x y hx hy => simp [add_mul, hx, hy]
  | smul r x hx =>
    rw [smul_mul_assoc, MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_smul_apply, hx]

/-- The coefficient of the identity permutation in `dswElem R k` is always `1`. -/
@[simp, grind =] theorem dswElem_coeff_one (R : Type*) [CommRing R] (k : ℕ) :
    (dswElem R k).coeff 1 = 1 := by
  match k with
  | 0 => simp [dswElem_zero]
  | 1 => simp [dswElem_one]
  | k + 2 =>
    rw [dswElem_succ_succ, mul_sub, mul_one, show ∀ x y :
        MonoidAlgebra R (Equiv.Perm (Fin (k + 2))), (x - y).coeff 1 = x.coeff 1 - y.coeff 1
        from fun _ _ ↦ by simp, coeff_mul_single_one, one_mul,
      coeff_mapDomain_permEmbedRight_of_ne_zero _ _ (π := (finCycle (k + 2))⁻¹) (by
        change (finCycle (k + 2)).symm 0 ≠ 0; rw [finCycle_symm_zero]; exact Fin.last_pos.ne'),
      sub_zero, show (1 : Equiv.Perm (Fin (k + 2))) = permEmbedRight (k + 1) 1 from
        (map_one _).symm, coeff_mapDomain_permEmbedRight]
    exact dswElem_coeff_one R (k + 1)

/-- Over any nontrivial commutative ring `R`, `dswElem R k ≠ 0` for all `k`. -/
theorem dswElem_ne_zero (R : Type*) [CommRing R] [Nontrivial R] (k : ℕ) :
    dswElem R k ≠ 0 := fun h ↦ one_ne_zero <| by
  simpa only [dswElem_coeff_one, MonoidAlgebra.coeff_zero, zero_apply] using
    congrArg (fun a : MonoidAlgebra R (Equiv.Perm (Fin k)) ↦ a.coeff 1) h

end PermElements

section FreeAlgebraDSW
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Faithful `R`-linear embedding `R[S_k] ↪ FreeAlgebra R (Fin k)` sending `σ` to
`x_{σ(0)} x_{σ(1)} ⋯ x_{σ(k - 1)}`. -/
noncomputable def wordEmbed (R : Type*) [CommRing R] (k : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin k)) →ₗ[R] FreeAlgebra R (Fin k) :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := Fin k)).symm.toLinearMap.comp
    (MonoidAlgebra.mapDomainLinearMap R R fun σ ↦ FreeMonoid.ofList (List.ofFn σ))

@[simp, grind =] theorem wordEmbed_single (R : Type*) [CommRing R] (k : ℕ)
    (σ : Equiv.Perm (Fin k)) (r : R) :
    wordEmbed R k (MonoidAlgebra.single σ r) =
      r • (List.ofFn (fun i : Fin k ↦ FreeAlgebra.ι R (σ i))).prod := by
  rw [wordEmbed, LinearMap.comp_apply, MonoidAlgebra.mapDomainLinearMap_single, show
    MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn σ)) r =
      r • MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn σ)) (1 : R) by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one], map_smul]; congr 1
  change MonoidAlgebra.lift R (FreeAlgebra R (Fin k)) (FreeMonoid (Fin k))
    (FreeMonoid.lift (FreeAlgebra.ι R)) (MonoidAlgebra.single (FreeMonoid.ofList (List.ofFn σ)) 1)
    = _
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList, List.map_ofFn]; rfl

/-- The linear embedding `wordEmbed R k : R[S_k] →ₗ[R] FreeAlgebra R (Fin k)` is injective. -/
theorem wordEmbed_injective (R : Type*) [CommRing R] (k : ℕ) :
    Function.Injective (wordEmbed R k) := by
  refine (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := Fin k)).symm.injective.comp ?_
  intro a b hab; apply MonoidAlgebra.ext; ext σ
  have hinj : Function.Injective
      (fun τ : Equiv.Perm (Fin k) ↦ FreeMonoid.ofList (List.ofFn τ)) := fun _ _ hτ ↦
    DFunLike.coe_injective (List.ofFn_injective (congrArg FreeMonoid.toList hτ))
  simpa only [MonoidAlgebra.coeff_mapDomainLinearMap, Finsupp.mapDomain_apply_of_injective hinj]
    using congrArg (fun x : MonoidAlgebra R (FreeMonoid (Fin k)) ↦
      x.coeff (FreeMonoid.ofList (List.ofFn σ))) hab

/-- Right-nested iterated commutator `[x₀, [x₁, …, x_{k - 1}]]` in `FreeAlgebra R (Fin k)`. -/
noncomputable def iteratedBracket (R : Type*) [CommRing R] : (k : ℕ) → FreeAlgebra R (Fin k)
  | 0 => 1
  | 1 => FreeAlgebra.ι R 0
  | k + 2 =>
      let t := FreeAlgebra.lift R (fun i : Fin (k + 1) ↦ FreeAlgebra.ι R i.succ)
        (iteratedBracket R (k + 1))
      FreeAlgebra.ι R 0 * t - t * FreeAlgebra.ι R 0

@[simp, grind =] theorem iteratedBracket_zero (R : Type*) [CommRing R] :
    iteratedBracket R 0 = 1 := by rfl

@[simp, grind =] theorem iteratedBracket_one (R : Type*) [CommRing R] :
    iteratedBracket R 1 = FreeAlgebra.ι R 0 := by rfl

/-- Recursive commutator formula for `iteratedBracket R (k + 2)`. -/
theorem iteratedBracket_succ_succ (R : Type*) [CommRing R] (k : ℕ) :
    iteratedBracket R (k + 2) =
      FreeAlgebra.ι R 0 * FreeAlgebra.lift R (fun i : Fin (k + 1) ↦ FreeAlgebra.ι R i.succ)
          (iteratedBracket R (k + 1)) -
        FreeAlgebra.lift R (fun i : Fin (k + 1) ↦ FreeAlgebra.ι R i.succ)
          (iteratedBracket R (k + 1)) * FreeAlgebra.ι R 0 := by rfl

private lemma castSucc_add_one_eq_succ {k : ℕ} (i : Fin k) : i.castSucc + 1 = i.succ := by
  ext; rw [Fin.val_add_one_of_lt (Fin.castSucc_lt_last i), Fin.val_castSucc, Fin.val_succ]

private lemma list_ofFn_finCycle_prod {R : Type*} [CommRing R] (k : ℕ)
    (f : Fin (k + 1) → FreeAlgebra R (Fin (k + 1))) :
    (List.ofFn (fun i : Fin (k + 1) ↦ f (finCycle (k + 1) i))).prod =
      (List.ofFn (fun i : Fin k ↦ f i.succ)).prod * f 0 := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton, finCycle_last]
  exact congrArg (· * f 0) (congrArg List.prod (congrArg List.ofFn
    (funext fun i : Fin k ↦ by rw [finCycle_apply, castSucc_add_one_eq_succ])))

private lemma wordEmbed_mapDomain_permEmbedRight {R : Type*} [CommRing R] (k : ℕ)
    (a : MonoidAlgebra R (Equiv.Perm (Fin k))) :
    wordEmbed R (k + 1) (MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) a) =
      FreeAlgebra.ι R 0 *
        FreeAlgebra.lift R (fun i : Fin k ↦ FreeAlgebra.ι R i.succ) (wordEmbed R k a) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, wordEmbed_single, wordEmbed_single, one_smul, one_smul,
      List.ofFn_succ, permEmbedRight_apply_zero, List.prod_cons, map_list_prod, List.map_ofFn]
    exact congrArg (FreeAlgebra.ι R 0 * ·)
      (congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp)))
  | add x y hx hy => simp only [map_add, mul_add, hx, hy]
  | smul r x hx =>
    rw [show MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) (r • x) =
        r • MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) x by
        simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_smul],
      map_smul, hx, map_smul, AlgHom.map_smul_of_tower, mul_smul_comm]

private lemma wordEmbed_mapDomain_permEmbedRight_mul_finCycle {R : Type*} [CommRing R] (k : ℕ)
    (a : MonoidAlgebra R (Equiv.Perm (Fin k))) :
    wordEmbed R (k + 1) (MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) a *
        MonoidAlgebra.single (finCycle (k + 1)) 1) =
      FreeAlgebra.lift R (fun i : Fin k ↦ FreeAlgebra.ι R i.succ) (wordEmbed R k a) *
        FreeAlgebra.ι R 0 := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainRingHom_apply,
      MonoidAlgebra.mapDomain_single, MonoidAlgebra.single_mul_single, one_mul, wordEmbed_single,
      wordEmbed_single, one_smul, one_smul]
    simpa only [Equiv.Perm.mul_apply, permEmbedRight_apply_zero, permEmbedRight_apply_succ,
      map_list_prod, List.map_ofFn, Function.comp_def, FreeAlgebra.lift_ι_apply] using
      list_ofFn_finCycle_prod k (fun j : Fin (k + 1) ↦ FreeAlgebra.ι R (permEmbedRight k σ j))
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | smul r x hx =>
    rw [show MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) (r • x) =
        r • MonoidAlgebra.mapDomainRingHom R (permEmbedRight k) x by
        simp [MonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.mapDomain_smul],
      smul_mul_assoc, map_smul, hx, map_smul, AlgHom.map_smul_of_tower, smul_mul_assoc]

/-- Under `wordEmbed R k`, `dswElem R k` maps to `[x₀, [x₁, …, x_{k - 1}]]`. -/
theorem wordEmbed_dswElem (R : Type*) [CommRing R] (k : ℕ) :
    wordEmbed R k (dswElem R k) = iteratedBracket R k := by
  match k with
  | 0 => change wordEmbed R 0 (MonoidAlgebra.single 1 1) = 1; simp [wordEmbed_single]
  | 1 => change wordEmbed R 1 (MonoidAlgebra.single 1 1) = FreeAlgebra.ι R 0; simp
  | k + 2 =>
    rw [dswElem_succ_succ, mul_sub, mul_one, map_sub, wordEmbed_mapDomain_permEmbedRight,
      wordEmbed_mapDomain_permEmbedRight_mul_finCycle, wordEmbed_dswElem R (k + 1),
      iteratedBracket_succ_succ]

/-- Explicit degree-`2` check: `dswElem R 2` maps to `[x₀, x₁] = x₀ x₁ - x₁ x₀`. -/
theorem wordEmbed_dswElem_two (R : Type*) [CommRing R] :
    wordEmbed R 2 (dswElem R 2) =
      FreeAlgebra.ι R 0 * FreeAlgebra.ι R 1 - FreeAlgebra.ι R 1 * FreeAlgebra.ι R 0 := by
  rw [wordEmbed_dswElem, iteratedBracket_succ_succ, iteratedBracket_one, FreeAlgebra.lift_ι_apply]
  rfl

/-- Explicit degree-`3` check: `dswElem R 3` maps to `[x₀, [x₁, x₂]]`. -/
theorem wordEmbed_dswElem_three (R : Type*) [CommRing R] :
    wordEmbed R 3 (dswElem R 3) =
      FreeAlgebra.ι R 0 * (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 -
          FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) -
        (FreeAlgebra.ι R 1 * FreeAlgebra.ι R 2 - FreeAlgebra.ι R 2 * FreeAlgebra.ι R 1) *
          FreeAlgebra.ι R 0 := by
  rw [wordEmbed_dswElem, iteratedBracket_succ_succ, iteratedBracket_succ_succ, iteratedBracket_one]
  simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply]; rfl

private noncomputable def listBracket (R : Type*) [CommRing R] {X : Type*} :
    List X → FreeAlgebra R X
  | [] => 0
  | [x] => FreeAlgebra.ι R x
  | x :: y :: l =>
      FreeAlgebra.ι R x * listBracket R (y :: l) - listBracket R (y :: l) * FreeAlgebra.ι R x

/-- The right-nested **Dynkin bracketing operator** `θ : FreeAlgebra R X →ₗ[R] FreeAlgebra R X`,
sending `1 ↦ 0` and each nonempty word `x₀ x₁ ⋯ x_{m - 1}` to `[x₀, [x₁, …, x_{m - 1}]]`. -/
noncomputable def dynkinBracket (R : Type*) [CommRing R] (X : Type*) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (Finsupp.linearCombination R fun w : FreeMonoid X ↦ listBracket R (FreeMonoid.toList w)).comp
    ((MonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toLinearMap)

/-- The **degree (Euler) derivation** `D : FreeAlgebra R X →ₗ[R] FreeAlgebra R X`, multiplying each
word of length `n` by `(n : R)`. -/
noncomputable def degreeDeriv (R : Type*) [CommRing R] (X : Type*) :
    FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  (Finsupp.linearCombination R fun w : FreeMonoid X ↦ ((FreeMonoid.toList w).length : R) •
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm
        (MonoidAlgebra.single w 1)).comp
    ((MonoidAlgebra.coeffLinearEquiv R).toLinearMap.comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toLinearMap)

section FreeAlgebraProof
variable {R : Type*} [CommRing R] {X : Type*}
private noncomputable def freeWord (w : FreeMonoid X) : FreeAlgebra R X :=
  (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm (MonoidAlgebra.single w 1)

private lemma freeWord_one : freeWord (R := R) (1 : FreeMonoid X) = 1 :=
  map_one (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).symm

private lemma freeWord_of (x : X) : freeWord (R := R) (FreeMonoid.of x) = FreeAlgebra.ι R x := by
  change MonoidAlgebra.lift R (FreeAlgebra R X) (FreeMonoid X)
    (FreeMonoid.lift (FreeAlgebra.ι R)) (MonoidAlgebra.single (FreeMonoid.of x) 1) = _; simp

private lemma freeWord_mul (u v : FreeMonoid X) :
    freeWord (R := R) (u * v) = freeWord u * freeWord v := by
  simp only [freeWord, ← map_mul, MonoidAlgebra.single_mul_single, one_mul]

private lemma freeWord_ofList (l : List X) :
    freeWord (R := R) (FreeMonoid.ofList l) = (l.map (FreeAlgebra.ι R)).prod := by
  change MonoidAlgebra.lift R (FreeAlgebra R X) (FreeMonoid X)
    (FreeMonoid.lift (FreeAlgebra.ι R)) (MonoidAlgebra.single (FreeMonoid.ofList l) 1) = _
  rw [MonoidAlgebra.lift_single, one_smul, FreeMonoid.lift_ofList]

private lemma dynkinBracket_freeWord (w : FreeMonoid X) :
    dynkinBracket R X (freeWord w) = listBracket R (FreeMonoid.toList w) := by
  simp [dynkinBracket, freeWord]

private lemma degreeDeriv_freeWord (w : FreeMonoid X) :
    degreeDeriv R X (freeWord w) = ((FreeMonoid.toList w).length : R) • freeWord w := by
  simp [degreeDeriv, freeWord]

private lemma freeAlgebra_induction_word {P : FreeAlgebra R X → Prop}
    (h1 : ∀ w : FreeMonoid X, P (freeWord w)) (hadd : ∀ a b, P a → P b → P (a + b))
    (hsmul : ∀ (r : R) (a), P a → P (r • a)) (a : FreeAlgebra R X) : P a := by
  set e := FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)
  rw [← e.symm_apply_apply a]
  induction e a using MonoidAlgebra.induction_on with
  | of w => exact h1 w
  | add x y hx hy => rw [map_add]; exact hadd _ _ hx hy
  | smul r x hx => rw [map_smul]; exact hsmul r _ hx

private noncomputable def adRep : FreeAlgebra R X →ₐ[R] Module.End R (FreeAlgebra R X) :=
  FreeAlgebra.lift R fun x : X ↦
    { toFun := fun b ↦ FreeAlgebra.ι R x * b - b * FreeAlgebra.ι R x
      map_add' := fun _ _ ↦ by noncomm_ring
      map_smul' := fun _ _ ↦ by rw [smul_sub, mul_smul_comm, smul_mul_assoc, RingHom.id_apply] }

private noncomputable def aug : FreeAlgebra R X →ₐ[R] R := FreeAlgebra.lift R fun _ : X ↦ (0 : R)

private lemma aug_freeWord_of_ne_one {w : FreeMonoid X} (hw : w ≠ 1) :
    aug (R := R) (X := X) (freeWord w) = 0 := by
  rcases h : FreeMonoid.toList w with _ | ⟨x, xs⟩
  · exact absurd (by rw [← FreeMonoid.ofList_toList w, h]; rfl) hw
  · rw [← FreeMonoid.ofList_toList w, h, freeWord_ofList, List.map_cons, List.prod_cons,
      map_mul, aug, FreeAlgebra.lift_ι_apply, zero_mul]

private lemma listBracket_concat (u : List X) (x : X) :
    listBracket R (u ++ [x]) = adRep (freeWord (FreeMonoid.ofList u)) (FreeAlgebra.ι R x) := by
  induction u with
  | nil =>
    change listBracket R [x] = adRep (freeWord (1 : FreeMonoid X)) (FreeAlgebra.ι R x)
    rw [freeWord_one, map_one]; rfl
  | cons a u ih =>
    rcases List.exists_cons_of_ne_nil
        (List.append_ne_nil_of_right_ne_nil u (List.cons_ne_nil x [])) with ⟨y, l, hyl⟩
    rw [List.cons_append, hyl]
    change FreeAlgebra.ι R a * listBracket R (y :: l) - listBracket R (y :: l) * FreeAlgebra.ι R a
      = _
    rw [← hyl, ih, show FreeMonoid.ofList (a :: u) = FreeMonoid.of a * FreeMonoid.ofList u from rfl,
      freeWord_mul, freeWord_of, map_mul]
    change _ = adRep (FreeAlgebra.ι R a)
      (adRep (freeWord (FreeMonoid.ofList u)) (FreeAlgebra.ι R x)); simp [adRep]
end FreeAlgebraProof

@[simp, grind =] theorem dynkinBracket_one (R : Type*) [CommRing R] (X : Type*) :
    dynkinBracket R X 1 = 0 := by rw [← freeWord_one (R := R) (X := X), dynkinBracket_freeWord]; rfl

@[simp, grind =] theorem dynkinBracket_ι (R : Type*) [CommRing R] {X : Type*} (x : X) :
    dynkinBracket R X (FreeAlgebra.ι R x) = FreeAlgebra.ι R x := by
  rw [← freeWord_of x, dynkinBracket_freeWord, FreeMonoid.toList_of, freeWord_of]; rfl

@[simp, grind =] theorem degreeDeriv_one (R : Type*) [CommRing R] (X : Type*) :
    degreeDeriv R X 1 = 0 := by
  rw [← freeWord_one (R := R) (X := X), degreeDeriv_freeWord]; simp [FreeMonoid.toList_one]

@[simp, grind =] theorem degreeDeriv_ι (R : Type*) [CommRing R] {X : Type*} (x : X) :
    degreeDeriv R X (FreeAlgebra.ι R x) = FreeAlgebra.ι R x := by
  rw [← freeWord_of x, degreeDeriv_freeWord]; simp [FreeMonoid.toList_of]

/-- `degreeDeriv` is an `R`-algebra derivation on `FreeAlgebra R X`. -/
theorem degreeDeriv_mul (R : Type*) [CommRing R] {X : Type*} (a b : FreeAlgebra R X) :
    degreeDeriv R X (a * b) = degreeDeriv R X a * b + a * degreeDeriv R X b := by
  induction a using freeAlgebra_induction_word with
  | hadd a₁ a₂ ha₁ ha₂ => simp only [add_mul, map_add, ha₁, ha₂]; abel
  | hsmul r a₁ ha₁ => simp only [smul_mul_assoc, map_smul, ha₁, smul_add]
  | h1 u =>
    induction b using freeAlgebra_induction_word with
    | hadd b₁ b₂ hb₁ hb₂ => simp only [mul_add, map_add, hb₁, hb₂]; abel
    | hsmul s b₁ hb₁ => simp only [mul_smul_comm, map_smul, hb₁, smul_add]
    | h1 v =>
      rw [← freeWord_mul, degreeDeriv_freeWord, degreeDeriv_freeWord, degreeDeriv_freeWord,
        FreeMonoid.toList_mul, List.length_append, Nat.cast_add, add_smul, freeWord_mul,
        smul_mul_assoc, mul_smul_comm]

private lemma dynkinBracket_mul {R : Type*} [CommRing R] {X : Type*} (a b : FreeAlgebra R X) :
    dynkinBracket R X (a * b) = adRep a (dynkinBracket R X b) + aug b • dynkinBracket R X a := by
  induction a using freeAlgebra_induction_word with
  | hadd a₁ a₂ ha₁ ha₂ =>
    simp only [add_mul, map_add, LinearMap.add_apply, smul_add, ha₁, ha₂]; abel
  | hsmul r a₁ ha₁ =>
    simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, ha₁, smul_add, smul_comm (aug b)]
  | h1 u =>
    induction b using freeAlgebra_induction_word with
    | hadd b₁ b₂ hb₁ hb₂ => simp only [mul_add, map_add, add_smul, hb₁, hb₂]; abel
    | hsmul s b₁ hb₁ =>
      rw [mul_smul_comm, map_smul, hb₁, smul_add, map_smul, map_smul, AlgHom.map_smul_of_tower,
        smul_eq_mul, mul_smul]
    | h1 v =>
      by_cases hv : v = 1
      · subst hv
        rw [freeWord_one, mul_one, dynkinBracket_one, map_zero, map_one, one_smul, zero_add]
      · rw [← freeWord_mul, aug_freeWord_of_ne_one hv, zero_smul, add_zero,
          dynkinBracket_freeWord, dynkinBracket_freeWord, FreeMonoid.toList_mul]
        rcases List.eq_nil_or_concat (FreeMonoid.toList v) with hnil | ⟨v', x, hv'⟩
        · exact absurd (by rw [← FreeMonoid.ofList_toList v, hnil]; rfl) hv
        · rw [hv', List.concat_eq_append, ← List.append_assoc, listBracket_concat,
            listBracket_concat, FreeMonoid.ofList_append, freeWord_mul, map_mul,
            mul_apply_eq_comp, FreeMonoid.ofList_toList]

/-- **Dynkin–Specht–Wever theorem in `FreeAlgebra R X`**: on the Lie subalgebra generated by
`Set.range (FreeAlgebra.ι R)`, `dynkinBracket` coincides with `degreeDeriv`. -/
theorem dynkinBracket_eq_degreeDeriv_of_mem_lieSpan (R : Type*) [CommRing R] {X : Type*}
    {u : FreeAlgebra R X}
    (hu : u ∈ LieSubalgebra.lieSpan R (FreeAlgebra R X) (Set.range (FreeAlgebra.ι R))) :
    dynkinBracket R X u = degreeDeriv R X u := by
  suffices hP : aug u = 0 ∧ (∀ z, adRep u z = u * z - z * u) ∧
      dynkinBracket R X u = degreeDeriv R X u from hP.2.2
  induction hu using LieSubalgebra.lieSpan_induction with
  | mem _ hy =>
    rcases hy with ⟨x, rfl⟩
    exact ⟨by simp [aug], fun z ↦ by simp [adRep], by rw [dynkinBracket_ι, degreeDeriv_ι]⟩
  | zero => exact ⟨by simp, fun z ↦ by simp, by simp⟩
  | add a b _ _ ha hb =>
    rcases ha with ⟨hεa, hada, hθa⟩; rcases hb with ⟨hεb, hadb, hθb⟩
    exact ⟨by simp [hεa, hεb], fun z ↦ by
      rw [map_add, LinearMap.add_apply, hada, hadb]; noncomm_ring, by simp [hθa, hθb]⟩
  | smul r a _ ha =>
    rcases ha with ⟨hεa, hada, hθa⟩
    exact ⟨by simp [hεa], fun z ↦ by
      rw [map_smul, LinearMap.smul_apply, hada, smul_sub, smul_mul_assoc, mul_smul_comm],
      by simp [hθa]⟩
  | lie a b _ _ ha hb =>
    rcases ha with ⟨hεa, hada, hθa⟩; rcases hb with ⟨hεb, hadb, hθb⟩
    rw [LieRing.of_associative_ring_bracket]
    refine ⟨by simp [hεa, hεb], fun z ↦ ?_, ?_⟩
    · rw [map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        hada, hadb, hadb, hada]; noncomm_ring
    · rw [map_sub, dynkinBracket_mul, dynkinBracket_mul, hεa, hεb, zero_smul, zero_smul, add_zero,
        add_zero, hada, hadb, hθa, hθb, map_sub, degreeDeriv_mul, degreeDeriv_mul]; noncomm_ring

private lemma map_succ_mem_lieSpan (R : Type*) [CommRing R] {m : ℕ} {u : FreeAlgebra R (Fin m)}
    (hu : u ∈ LieSubalgebra.lieSpan R (FreeAlgebra R (Fin m)) (Set.range (FreeAlgebra.ι R))) :
    FreeAlgebra.lift R (fun i : Fin m ↦ FreeAlgebra.ι R i.succ) u ∈
      LieSubalgebra.lieSpan R (FreeAlgebra R (Fin (m + 1))) (Set.range (FreeAlgebra.ι R)) := by
  let f : FreeAlgebra R (Fin m) →ₐ[R] FreeAlgebra R (Fin (m + 1)) :=
    FreeAlgebra.lift R fun i ↦ FreeAlgebra.ι R i.succ
  change f u ∈ _
  induction hu using LieSubalgebra.lieSpan_induction with
  | mem _ hy =>
    rcases hy with ⟨i, rfl⟩
    rw [show f (FreeAlgebra.ι R i) = FreeAlgebra.ι R i.succ from FreeAlgebra.lift_ι_apply _ _]
    exact LieSubalgebra.subset_lieSpan ⟨i.succ, rfl⟩
  | zero => rw [map_zero]; exact LieSubalgebra.zero_mem _
  | add a b _ _ ha hb => rw [map_add]; exact LieSubalgebra.add_mem _ ha hb
  | smul r a _ ha => rw [map_smul]; exact LieSubalgebra.smul_mem _ r ha
  | lie a b _ _ ha hb =>
    rw [show f ⁅a, b⁆ = ⁅f a, f b⁆ by
      simp only [LieRing.of_associative_ring_bracket, map_sub, map_mul]]
    exact LieSubalgebra.lie_mem _ ha hb

private lemma iteratedBracket_mem_lieSpan (R : Type*) [CommRing R] :
    ∀ {k : ℕ}, 1 ≤ k → iteratedBracket R k ∈
      LieSubalgebra.lieSpan R (FreeAlgebra R (Fin k)) (Set.range (FreeAlgebra.ι R))
  | 0, hk => absurd hk (by decide)
  | 1, _ => by rw [iteratedBracket_one]; exact LieSubalgebra.subset_lieSpan ⟨0, rfl⟩
  | k + 2, _ => by
    rw [iteratedBracket_succ_succ, ← LieRing.of_associative_ring_bracket]
    exact LieSubalgebra.lie_mem _ (LieSubalgebra.subset_lieSpan ⟨0, rfl⟩)
      (map_succ_mem_lieSpan R (iteratedBracket_mem_lieSpan R (Nat.succ_le_succ (Nat.zero_le k))))

private lemma degreeDeriv_wordEmbed (R : Type*) [CommRing R] (k : ℕ)
    (a : MonoidAlgebra R (Equiv.Perm (Fin k))) :
    degreeDeriv R (Fin k) (wordEmbed R k a) = (k : R) • wordEmbed R k a := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, wordEmbed_single, one_smul, show
      (List.ofFn (fun i : Fin k ↦ FreeAlgebra.ι R (σ i))).prod =
        freeWord (FreeMonoid.ofList (List.ofFn σ)) by rw [freeWord_ofList, List.map_ofFn]; rfl,
      degreeDeriv_freeWord, FreeMonoid.toList_ofList, List.length_ofFn]
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx, smul_comm r (k : R)]

private lemma lift_iteratedBracket_eq_listBracket (R : Type*) [CommRing R] {X : Type*} :
    ∀ {m : ℕ}, 1 ≤ m → ∀ (f : Fin m → X),
      FreeAlgebra.lift R (fun i : Fin m ↦ FreeAlgebra.ι R (f i)) (iteratedBracket R m) =
        listBracket R (List.ofFn f)
  | 0, hm, _ => absurd hm (by decide)
  | 1, _, f => by
    rw [iteratedBracket_one, FreeAlgebra.lift_ι_apply, List.ofFn_succ, List.ofFn_zero]; rfl
  | m + 2, _, f => by
    rw [iteratedBracket_succ_succ, map_sub, map_mul, map_mul, FreeAlgebra.lift_ι_apply,
      ← AlgHom.comp_apply, show
        (FreeAlgebra.lift R fun i : Fin (m + 2) ↦ FreeAlgebra.ι R (f i)).comp
          (FreeAlgebra.lift R fun i : Fin (m + 1) ↦ FreeAlgebra.ι R i.succ) =
        FreeAlgebra.lift R fun i : Fin (m + 1) ↦ FreeAlgebra.ι R (f i.succ) by ext i; simp,
      lift_iteratedBracket_eq_listBracket R (Nat.succ_le_succ (Nat.zero_le m)) (fun i ↦ f i.succ),
      List.ofFn_succ (f := f), List.ofFn_succ (f := fun i : Fin (m + 1) ↦ f i.succ)]; rfl

private lemma lift_perm_wordEmbed {R : Type*} [CommRing R] (k : ℕ)
    (τ : Equiv.Perm (Fin k)) (a : MonoidAlgebra R (Equiv.Perm (Fin k))) :
    FreeAlgebra.lift R (fun i : Fin k ↦ FreeAlgebra.ι R (τ i)) (wordEmbed R k a) =
      wordEmbed R k (MonoidAlgebra.single τ 1 * a) := by
  induction a using MonoidAlgebra.induction_on with
  | of σ =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul, wordEmbed_single,
      wordEmbed_single, one_smul, one_smul, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ by simp [Equiv.Perm.mul_apply]))
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | smul r x hx => simp only [mul_smul_comm, map_smul, hx]

/-- Right multiplication by `dswElem R k` corresponds under `wordEmbed R k` to `dynkinBracket`. -/
theorem wordEmbed_mul_dswElem (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k)
    (a : MonoidAlgebra R (Equiv.Perm (Fin k))) :
    wordEmbed R k (a * dswElem R k) = dynkinBracket R (Fin k) (wordEmbed R k a) := by
  induction a using MonoidAlgebra.induction_on with
  | of τ =>
    rw [MonoidAlgebra.of_apply, ← lift_perm_wordEmbed, wordEmbed_dswElem,
      lift_iteratedBracket_eq_listBracket R hk τ, wordEmbed_single, one_smul, show
      (List.ofFn (fun i : Fin k ↦ FreeAlgebra.ι R (τ i))).prod =
        freeWord (FreeMonoid.ofList (List.ofFn τ)) by rw [freeWord_ofList, List.map_ofFn]; rfl,
      dynkinBracket_freeWord, FreeMonoid.toList_ofList]
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | smul r x hx => simp only [smul_mul_assoc, map_smul, hx]

/-- **Dynkin–Specht–Wever Theorem in `R[S_k]`**: for every commutative ring `R` and `k ≥ 1`,
`dswElem R k * dswElem R k = (k : R) • dswElem R k`. -/
theorem dswElem_mul_dswElem (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) :
    dswElem R k * dswElem R k = (k : R) • dswElem R k := by
  apply wordEmbed_injective R k
  rw [wordEmbed_mul_dswElem R hk, wordEmbed_dswElem,
    dynkinBracket_eq_degreeDeriv_of_mem_lieSpan R (iteratedBracket_mem_lieSpan R hk),
    ← wordEmbed_dswElem, degreeDeriv_wordEmbed, map_smul]

/-- Normalized **Dynkin–Specht–Wever idempotent** `k⁻¹ • dswElem R k` (`IsUnit (k : R)`). -/
noncomputable def dswIdempotent (R : Type*) [CommRing R] (k : ℕ) (hk : IsUnit (k : R)) :
    MonoidAlgebra R (Equiv.Perm (Fin k)) := (↑hk.unit⁻¹ : R) • dswElem R k

theorem dswIdempotent_def (R : Type*) [CommRing R] (k : ℕ) (hk : IsUnit (k : R)) :
    dswIdempotent R k hk = (↑hk.unit⁻¹ : R) • dswElem R k := by rfl

/-- `dswIdempotent R k hk` is idempotent in `R[S_k]`. -/
theorem dswIdempotent_mul_self (R : Type*) [CommRing R] (k : ℕ) (hk : IsUnit (k : R)) :
    dswIdempotent R k hk * dswIdempotent R k hk = dswIdempotent R k hk := by
  rcases k with _ | k
  · have _ : Subsingleton R := subsingleton_of_zero_eq_one (by simpa using hk.val_inv_mul)
    exact Subsingleton.elim _ _
  · rw [dswIdempotent_def, smul_mul_smul_comm, dswElem_mul_dswElem R (Nat.succ_pos k),
      smul_smul, mul_assoc, hk.val_inv_mul, mul_one]

/-- `IsIdempotentElem` form of `dswIdempotent_mul_self`. -/
theorem isIdempotentElem_dswIdempotent (R : Type*) [CommRing R] (k : ℕ) (hk : IsUnit (k : R)) :
    IsIdempotentElem (dswIdempotent R k hk) := dswIdempotent_mul_self R k hk

private lemma isUnit_natCast_zmod_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℕ} (hk : ¬ p ∣ k) :
    IsUnit (k : ZMod p) :=
  IsUnit.mk0 (k : ZMod p) fun h ↦ hk ((ZMod.natCast_eq_zero_iff k p).mp h)

/-- Normalized **Dynkin–Specht–Wever idempotent over `ZMod p`** for prime `p` with `¬ p ∣ k`. -/
noncomputable def dswIdempotentZMod (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : ¬ p ∣ k) :
    MonoidAlgebra (ZMod p) (Equiv.Perm (Fin k)) :=
  dswIdempotent (ZMod p) k (isUnit_natCast_zmod_of_not_dvd hk)

theorem dswIdempotentZMod_def (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : ¬ p ∣ k) :
    dswIdempotentZMod p k hk = (k : ZMod p)⁻¹ • dswElem (ZMod p) k := by
  rw [dswIdempotentZMod, dswIdempotent_def]; simp

/-- Over `ZMod p` for prime `p` with `¬ p ∣ k`, `dswIdempotentZMod p k hk` is idempotent. -/
theorem dswIdempotentZMod_mul_self (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : ¬ p ∣ k) :
    dswIdempotentZMod p k hk * dswIdempotentZMod p k hk = dswIdempotentZMod p k hk :=
  dswIdempotent_mul_self (ZMod p) k (isUnit_natCast_zmod_of_not_dvd hk)

section SplittingAPI
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}

/-- Direct-sum splitting `M ≃ₗ[R] range (e • ·) × ker (e • ·)` of any `S_k`-representation induced
by `e = dswIdempotent R k hk`. -/
noncomputable def dswSplitting (hk : IsUnit (k : R)) (ρ : Representation R (Equiv.Perm (Fin k)) M) :
    M ≃ₗ[R] LinearMap.range (ρ.asAlgebraHom (dswIdempotent R k hk)) ×
      LinearMap.ker (ρ.asAlgebraHom (dswIdempotent R k hk)) :=
  LinearMap.equivRangeProdKerOfIdempotent (ρ.asAlgebraHom (dswIdempotent R k hk)) <| by
    change ρ.asAlgebraHom (dswIdempotent R k hk) * ρ.asAlgebraHom (dswIdempotent R k hk) = _
    rw [← map_mul, dswIdempotent_mul_self]

@[simp, grind =] theorem dswSplitting_apply_fst (hk : IsUnit (k : R))
    (ρ : Representation R (Equiv.Perm (Fin k)) M) (x : M) :
    ((dswSplitting hk ρ x).1 : M) = ρ.asAlgebraHom (dswIdempotent R k hk) x := by rfl

@[simp, grind =] theorem dswSplitting_apply_snd (hk : IsUnit (k : R))
    (ρ : Representation R (Equiv.Perm (Fin k)) M) (x : M) :
    ((dswSplitting hk ρ x).2 : M) = x - ρ.asAlgebraHom (dswIdempotent R k hk) x := by rfl

@[simp, grind =] theorem dswSplitting_symm_apply (hk : IsUnit (k : R))
    (ρ : Representation R (Equiv.Perm (Fin k)) M)
    (p : LinearMap.range (ρ.asAlgebraHom (dswIdempotent R k hk)) ×
      LinearMap.ker (ρ.asAlgebraHom (dswIdempotent R k hk))) :
    (dswSplitting hk ρ).symm p = p.1.val + p.2.val := by rfl
end SplittingAPI
end FreeAlgebraDSW

section GradedSymmetrizers

/-- The graded symmetric-group character `Equiv.Perm α →* ℤˣ`: `1` when `d` is even, and
`Equiv.Perm.sign` when `d` is odd. -/
def gradedPermSign (d : ℕ) {α : Type*} [Fintype α] [DecidableEq α] : Equiv.Perm α →* ℤˣ :=
  if Even d then 1 else Equiv.Perm.sign

theorem gradedPermSign_def (d : ℕ) {α : Type*} [Fintype α] [DecidableEq α] :
    gradedPermSign d (α := α) = if Even d then 1 else Equiv.Perm.sign := by rfl

@[simp, grind =] theorem gradedPermSign_of_even {d : ℕ} (hd : Even d) {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Equiv.Perm α) : gradedPermSign d σ = 1 := by simp [gradedPermSign, hd]

@[simp, grind =] theorem gradedPermSign_of_odd {d : ℕ} (hd : Odd d) {α : Type*} [Fintype α]
    [DecidableEq α] (σ : Equiv.Perm α) : gradedPermSign d σ = Equiv.Perm.sign σ := by
  simp [gradedPermSign, Nat.not_even_iff_odd.mpr hd]

@[simp, grind =] theorem gradedPermSign_inv (d : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) : gradedPermSign d σ⁻¹ = gradedPermSign d σ :=
  (map_inv _ σ).trans (Int.units_inv_eq_self _)

@[simp, grind =] theorem gradedPermSign_cast_mul_self (R : Type*) [CommRing R] (d : ℕ) {α : Type*}
    [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    ((gradedPermSign d σ : ℤ) : R) * ((gradedPermSign d σ : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, show (gradedPermSign d σ : ℤ) * (gradedPermSign d σ : ℤ) = 1 by
    rcases Int.units_eq_one_or (gradedPermSign d σ) with h1 | h1 <;> simp [h1], Int.cast_one]

/-- The **total graded symmetrizer** `ŝ_k = ∑_{σ ∈ S_k} gsgn_d(σ) • σ` in `R[S_k]`. -/
noncomputable def totalSymmetrizer (R : Type*) [CommRing R] (d k : ℕ) :
    MonoidAlgebra R (Equiv.Perm (Fin k)) :=
  ∑ σ : Equiv.Perm (Fin k), ((gradedPermSign d σ : ℤ) : R) • MonoidAlgebra.single σ 1

theorem totalSymmetrizer_def (R : Type*) [CommRing R] (d k : ℕ) :
    totalSymmetrizer R d k =
      ∑ σ : Equiv.Perm (Fin k), ((gradedPermSign d σ : ℤ) : R) • MonoidAlgebra.single σ 1 := by rfl

@[simp, grind =] theorem totalSymmetrizer_coeff (R : Type*) [CommRing R] (d k : ℕ)
    (σ : Equiv.Perm (Fin k)) :
    (totalSymmetrizer R d k).coeff σ = ((gradedPermSign d σ : ℤ) : R) := by
  classical simp [totalSymmetrizer_def, MonoidAlgebra.coeff_sum, Finsupp.single_apply]

/-- The **last-fixing graded symmetrizer** `s̄_k ∈ R[S_k]`, summing `gsgn_d(σ) • σ` over all
permutations fixing `Fin.last (k - 1)` (and `1` for `k = 0`). -/
noncomputable def lastFixingSymmetrizer (R : Type*) [CommRing R] (d : ℕ) :
    (k : ℕ) → MonoidAlgebra R (Equiv.Perm (Fin k))
  | 0 => 1
  | l + 1 =>
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (l + 1)) ↦ σ (Fin.last l) = Fin.last l),
        ((gradedPermSign d σ : ℤ) : R) • MonoidAlgebra.single σ 1

@[simp, grind =] theorem lastFixingSymmetrizer_zero (R : Type*) [CommRing R] (d : ℕ) :
    lastFixingSymmetrizer R d 0 = 1 := by rfl

theorem lastFixingSymmetrizer_succ_def (R : Type*) [CommRing R] (d l : ℕ) :
    lastFixingSymmetrizer R d (l + 1) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (l + 1)) ↦ σ (Fin.last l) = Fin.last l),
        ((gradedPermSign d σ : ℤ) : R) • MonoidAlgebra.single σ 1 := by rfl

@[simp, grind =] theorem lastFixingSymmetrizer_succ_coeff (R : Type*) [CommRing R] (d l : ℕ)
    (σ : Equiv.Perm (Fin (l + 1))) :
    (lastFixingSymmetrizer R d (l + 1)).coeff σ =
      if σ (Fin.last l) = Fin.last l then ((gradedPermSign d σ : ℤ) : R) else 0 := by
  classical
  have hsum (s : Finset (Equiv.Perm (Fin (l + 1))))
      (g : Equiv.Perm (Fin (l + 1)) → MonoidAlgebra R (Equiv.Perm (Fin (l + 1)))) :
      (∑ x ∈ s, g x).coeff σ = ∑ x ∈ s, (g x).coeff σ := by
    induction s using Finset.cons_induction <;> simp [*]
  rw [lastFixingSymmetrizer_succ_def, hsum]
  split_ifs with hfix
  · rw [Finset.sum_eq_single σ (fun τ _ hτσ ↦ ?_)
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hfix⟩) h)]; · simp
    rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hτσ, smul_zero]
  · refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hne : τ ≠ σ := fun h ↦ hfix (h ▸ (Finset.mem_filter.mp hτ).2)
    rw [MonoidAlgebra.coeff_smul_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, smul_zero]

/-- The **cyclic-shift coset representative** `σ_j ∈ S_{l + 1}` for `j : Fin (l + 1)`:
`σ_j (Fin.last l) = j` and `σ_j i.castSucc = j.succAbove i`, so `(σ_j)⁻¹` moves `j` to `Fin.last l`
and shifts `j + 1, …, l` down by `1`. -/
def cyclicShiftPerm (l : ℕ) (j : Fin (l + 1)) : Equiv.Perm (Fin (l + 1)) where
  toFun := Fin.lastCases j j.succAbove
  invFun i := if _ : i < j then i else if _ : i = j then Fin.last l else ⟨i.val - 1, by omega⟩
  left_inv := Fin.lastCases (by simp) fun i ↦ by
    dsimp only; rw [Fin.lastCases_castSucc]
    rcases lt_or_ge i.castSucc j with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt j i hlt]; simp [hlt]
    · rw [Fin.succAbove_of_le_castSucc j i hge]
      have hgt : j < i.succ := Fin.le_castSucc_iff.mp hge
      simp only [not_lt.mpr hgt.le, ↓reduceDIte, hgt.ne']; ext; simp
  right_inv i := by
    dsimp only; split_ifs with hlt heq
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (hlt.trans_le j.le_last).ne
      rw [Fin.lastCases_castSucc, Fin.succAbove_of_castSucc_lt j k hlt]
    · subst heq; exact Fin.lastCases_last
    · let k : Fin l := ⟨i.val - 1, by omega⟩
      rw [show (⟨i.val - 1, by omega⟩ : Fin (l + 1)) = k.castSucc from rfl, Fin.lastCases_castSucc,
        Fin.succAbove_of_le_castSucc j k (by simp [Fin.le_iff_val_le_val, k]; omega)]
      ext; simp [k]; omega

@[simp, grind =] theorem cyclicShiftPerm_last (l : ℕ) (j : Fin (l + 1)) :
    cyclicShiftPerm l j (Fin.last l) = j := by
  change Fin.lastCases j j.succAbove (Fin.last l) = j; exact Fin.lastCases_last

@[simp, grind =] theorem cyclicShiftPerm_castSucc (l : ℕ) (j : Fin (l + 1)) (i : Fin l) :
    cyclicShiftPerm l j i.castSucc = j.succAbove i := by
  change Fin.lastCases j j.succAbove i.castSucc = j.succAbove i; exact Fin.lastCases_castSucc i

@[simp, grind =] theorem cyclicShiftPerm_symm_self (l : ℕ) (j : Fin (l + 1)) :
    (cyclicShiftPerm l j).symm j = Fin.last l := by
  simpa only [cyclicShiftPerm_last] using (cyclicShiftPerm l j).symm_apply_apply (Fin.last l)

@[simp, grind =] theorem cyclicShiftPerm_symm_of_lt {l : ℕ} {j i : Fin (l + 1)} (hi : i < j) :
    (cyclicShiftPerm l j).symm i = i := by simp [cyclicShiftPerm, hi]

@[simp, grind =] theorem cyclicShiftPerm_symm_val_of_gt {l : ℕ} {j i : Fin (l + 1)} (hi : j < i) :
    ((cyclicShiftPerm l j).symm i).val = i.val - 1 := by
  simp [cyclicShiftPerm, not_lt.mpr hi.le, hi.ne']

@[simp, grind =] theorem cyclicShiftPerm_last_eq_one (l : ℕ) :
    cyclicShiftPerm l (Fin.last l) = 1 := by
  ext i; refine Fin.lastCases ?_ (fun k ↦ ?_) i <;> simp [Fin.succAbove_last]

/-- At `j = 0`, `cyclicShiftPerm l 0` coincides with `finCycle (l + 1)`. -/
theorem cyclicShiftPerm_zero_eq_finCycle (l : ℕ) : cyclicShiftPerm l 0 = finCycle (l + 1) := by
  apply Equiv.ext; refine Fin.lastCases (by simp) fun k ↦ ?_
  rw [cyclicShiftPerm_castSucc, Fin.succAbove_zero, finCycle_apply, castSucc_add_one_eq_succ]

/-- Explicit sign of `cyclicShiftPerm l j`: `(-1) ^ (l - j.val)`. -/
theorem sign_cyclicShiftPerm (l : ℕ) (j : Fin (l + 1)) :
    Equiv.Perm.sign (cyclicShiftPerm l j) = (-1) ^ (l - j.val) := by
  have hconj :
      cyclicShiftPerm l j = Fin.revPerm * (Fin.cycleRange (Fin.rev j))⁻¹ * Fin.revPerm := by
    apply Equiv.ext; intro i; apply Fin.revPerm.injective
    change Fin.rev (cyclicShiftPerm l j i) =
      Fin.rev (Fin.rev ((Fin.cycleRange (Fin.rev j)).symm (Fin.rev i)))
    rw [Fin.rev_rev]; apply (Fin.cycleRange (Fin.rev j)).injective; rw [Equiv.apply_symm_apply]
    refine Fin.lastCases (by rw [cyclicShiftPerm_last, Fin.cycleRange_self, Fin.rev_last])
      (fun k ↦ ?_) i
    rw [cyclicShiftPerm_castSucc]
    rcases lt_or_ge k.castSucc j with hlt | hge
    · rw [Fin.succAbove_of_castSucc_lt j k hlt, Fin.cycleRange_of_gt (Fin.rev_lt_rev.mpr hlt)]
    · rw [Fin.succAbove_of_le_castSucc j k hge]
      have hr : Fin.rev k.succ < Fin.rev j := Fin.rev_lt_rev.mpr (Fin.le_castSucc_iff.mp hge)
      rw [Fin.cycleRange_of_lt hr]; ext
      rw [Fin.val_add_one_of_lt (hr.trans_le (Fin.rev j).le_last)]; simp [Fin.val_rev]; omega
  rw [hconj, map_mul, map_mul, map_inv, Fin.sign_cycleRange, Int.units_inv_eq_self,
    mul_comm _ ((-1 : ℤˣ) ^ _), mul_assoc, show Equiv.Perm.sign (Fin.revPerm (n := l + 1)) *
      Equiv.Perm.sign (Fin.revPerm (n := l + 1)) = 1 by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := l + 1))) with h | h <;>
        simp [h],
    mul_one, Fin.val_rev, Nat.succ_sub_succ_eq_sub l j.val]

private def permLeftCosetEquiv (l : ℕ) :
    Fin (l + 1) × {τ : Equiv.Perm (Fin (l + 1)) // τ (Fin.last l) = Fin.last l} ≃
      Equiv.Perm (Fin (l + 1)) where
  toFun p := cyclicShiftPerm l p.1 * p.2.val
  invFun π :=
    (π (Fin.last l), ⟨(cyclicShiftPerm l (π (Fin.last l)))⁻¹ * π, by simp [Equiv.Perm.mul_apply]⟩)
  left_inv := fun ⟨j, ⟨τ, hτ⟩⟩ ↦ by
    have hj : (cyclicShiftPerm l j * τ) (Fin.last l) = j := by simp [Equiv.Perm.mul_apply, hτ]
    exact Prod.ext hj (Subtype.ext (Equiv.ext fun x ↦ by simp [hj]))
  right_inv π := by simp

/-- **Coset decomposition of the total graded symmetrizer**:
`ŝ_{l + 1} = ∑ j, gsgn_d(σ_j) • (σ_j * s̄_{l + 1})`. -/
theorem totalSymmetrizer_eq_sum_cyclicShiftPerm_mul_lastFixing (R : Type*) [CommRing R]
    (d l : ℕ) :
    totalSymmetrizer R d (l + 1) = ∑ j : Fin (l + 1),
      ((gradedPermSign d (cyclicShiftPerm l j) : ℤ) : R) •
        (MonoidAlgebra.single (cyclicShiftPerm l j) 1 * lastFixingSymmetrizer R d (l + 1)) := by
  classical
  rw [totalSymmetrizer_def, ← Equiv.sum_comp (permLeftCosetEquiv l)
      (fun σ ↦ ((gradedPermSign d σ : ℤ) : R) • MonoidAlgebra.single σ 1), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [lastFixingSymmetrizer_succ_def, Finset.mul_sum, Finset.smul_sum]; symm
  refine Finset.sum_bij (fun τ hτ ↦ ⟨τ, (Finset.mem_filter.mp hτ).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun ⟨τ, hτ⟩ _ ↦ ⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ τ, hτ⟩, rfl⟩) fun τ _ ↦ ?_
  simp only [permLeftCosetEquiv, Equiv.coe_fn_mk, map_mul, Units.val_mul, Int.cast_mul,
    mul_smul_comm, smul_smul, MonoidAlgebra.single_mul_single, one_mul]

private lemma card_lastFixing_eq_factorial (l : ℕ) :
    (Finset.univ.filter
      (fun σ : Equiv.Perm (Fin (l + 1)) ↦ σ (Fin.last l) = Fin.last l)).card = l.factorial := by
  have heq := Fintype.card_congr (permLeftCosetEquiv l)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_perm, Fintype.card_fin,
    Nat.factorial_succ, Fintype.card_subtype] at heq
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos l) heq

section CyclicShiftAction
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {l d : ℕ}

/-- On a vector `v` graded-invariant under the last-fixing subgroup `S_l ⊆ S_{l + 1}`,
`lastFixingSymmetrizer R d (l + 1)` acts by multiplication by `l!`. -/
theorem lastFixingSymmetrizer_apply_of_gradedInvariant
    (ρ : Representation R (Equiv.Perm (Fin (l + 1))) M) {v : M}
    (hv : ∀ τ, τ (Fin.last l) = Fin.last l → ρ τ v = ((gradedPermSign d τ : ℤ) : R) • v) :
    ρ.asAlgebraHom (lastFixingSymmetrizer R d (l + 1)) v = (l.factorial : R) • v := by
  rw [lastFixingSymmetrizer_succ_def, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun τ hτ ↦
    show ρ.asAlgebraHom (((gradedPermSign d τ : ℤ) : R) • MonoidAlgebra.single τ 1) v = v by
      rw [map_smul, LinearMap.smul_apply, Representation.asAlgebraHom_single_one,
        hv τ (Finset.mem_filter.mp hτ).2, smul_smul, gradedPermSign_cast_mul_self, one_smul],
    Finset.sum_const, card_lastFixing_eq_factorial, Nat.cast_smul_eq_nsmul]

/-- **Fundamental cyclic-shift identity**: if `v` is graded-invariant under the last-fixing
subgroup `S_l ⊆ S_{l + 1}`, then `l! • ∑ j, gsgn_d(σ_j) • (σ_j • v) = ŝ_{l + 1} • v`. -/
theorem factorial_smul_sum_cyclicShiftPerm_eq_totalSymmetrizer_apply
    (ρ : Representation R (Equiv.Perm (Fin (l + 1))) M) {v : M}
    (hv : ∀ τ, τ (Fin.last l) = Fin.last l → ρ τ v = ((gradedPermSign d τ : ℤ) : R) • v) :
    (l.factorial : R) • ∑ j : Fin (l + 1),
      ((gradedPermSign d (cyclicShiftPerm l j) : ℤ) : R) • ρ (cyclicShiftPerm l j) v =
        ρ.asAlgebraHom (totalSymmetrizer R d (l + 1)) v := by
  rw [totalSymmetrizer_eq_sum_cyclicShiftPerm_mul_lastFixing, map_sum, LinearMap.sum_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, map_mul, LinearMap.smul_apply, mul_apply_eq_comp,
    Representation.asAlgebraHom_single_one, lastFixingSymmetrizer_apply_of_gradedInvariant ρ hv,
    map_smul, smul_comm]

/-- When `l!` is a unit in `R`, the signed cyclic-shift sum of an `S_l`-graded-invariant `v` is `0`
iff `totalSymmetrizer R d (l + 1)` annihilates `v`. -/
theorem sum_cyclicShiftPerm_eq_zero_iff_totalSymmetrizer_apply_eq_zero
    (ρ : Representation R (Equiv.Perm (Fin (l + 1))) M) {v : M}
    (hv : ∀ τ, τ (Fin.last l) = Fin.last l → ρ τ v = ((gradedPermSign d τ : ℤ) : R) • v)
    (hl : IsUnit (l.factorial : R)) :
    (∑ j : Fin (l + 1),
      ((gradedPermSign d (cyclicShiftPerm l j) : ℤ) : R) • ρ (cyclicShiftPerm l j) v = 0) ↔
        ρ.asAlgebraHom (totalSymmetrizer R d (l + 1)) v = 0 := by
  rw [← factorial_smul_sum_cyclicShiftPerm_eq_totalSymmetrizer_apply ρ hv]
  exact ⟨fun h ↦ by rw [h, smul_zero], fun h ↦ by
    simpa only [smul_smul, hl.val_inv_mul, one_smul, smul_zero] using
      congrArg (fun x : M ↦ (↑hl.unit⁻¹ : R) • x) h⟩

/-- When `totalSymmetrizer R d (l + 1)` kills an `S_l`-graded-invariant `v` and `l!` is a unit in
`R`, omitting any single index `i` leaves the `R`-span of the cyclic shifts unchanged. -/
theorem span_cyclicShiftPerm_eq_span_succAbove (ρ : Representation R (Equiv.Perm (Fin (l + 1))) M)
    {v : M} (hv : ∀ τ, τ (Fin.last l) = Fin.last l → ρ τ v = ((gradedPermSign d τ : ℤ) : R) • v)
    (hl : IsUnit (l.factorial : R))
    (htot : ρ.asAlgebraHom (totalSymmetrizer R d (l + 1)) v = 0) (i : Fin (l + 1)) :
    Submodule.span R (Set.range fun j : Fin (l + 1) ↦ ρ (cyclicShiftPerm l j) v) =
      Submodule.span R (Set.range fun j : Fin l ↦ ρ (cyclicShiftPerm l (i.succAbove j)) v) := by
  have hsum := (sum_cyclicShiftPerm_eq_zero_iff_totalSymmetrizer_apply_eq_zero ρ hv hl).mpr htot
  refine le_antisymm (Submodule.span_le.mpr ?_)
    (Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨i.succAbove k, rfl⟩))
  rintro _ ⟨j, rfl⟩; dsimp only
  by_cases hij : j = i
  · subst hij; rw [Fin.sum_univ_succAbove _ j] at hsum
    rw [show ρ (cyclicShiftPerm l j) v = -(((gradedPermSign d (cyclicShiftPerm l j) : ℤ) : R) •
        ∑ k : Fin l, ((gradedPermSign d (cyclicShiftPerm l (j.succAbove k)) : ℤ) : R) •
          ρ (cyclicShiftPerm l (j.succAbove k)) v) by
      simpa only [smul_smul, gradedPermSign_cast_mul_self, one_smul, smul_neg] using
        congrArg (fun x : M ↦ ((gradedPermSign d (cyclicShiftPerm l j) : ℤ) : R) • x)
          (eq_neg_of_add_eq_zero_left hsum)]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)))
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij; exact Submodule.subset_span ⟨k, rfl⟩

/-- **Unique cyclic-shift linear dependence characterization**: if `IsUnit (l.factorial : R)`, `v`
is `S_l`-graded-invariant, `totalSymmetrizer R d (l + 1)` kills `v`, and the `l` shifts omitting `i`
are linearly independent, then `∑ j, c j • (σ_j • v) = 0` iff `c` is a multiple of `gsgn_d(σ_j)`. -/
theorem sum_smul_cyclicShiftPerm_eq_zero_iff (ρ : Representation R (Equiv.Perm (Fin (l + 1))) M)
    {v : M} (hv : ∀ τ, τ (Fin.last l) = Fin.last l → ρ τ v = ((gradedPermSign d τ : ℤ) : R) • v)
    (hl : IsUnit (l.factorial : R)) (htot : ρ.asAlgebraHom (totalSymmetrizer R d (l + 1)) v = 0)
    {i : Fin (l + 1)}
    (hli : LinearIndependent R fun j : Fin l ↦ ρ (cyclicShiftPerm l (i.succAbove j)) v)
    (c : Fin (l + 1) → R) :
    (∑ j : Fin (l + 1), c j • ρ (cyclicShiftPerm l j) v = 0) ↔
      ∃ a : R, ∀ j : Fin (l + 1),
        c j = a * ((gradedPermSign d (cyclicShiftPerm l j) : ℤ) : R) := by
  have hsum := (sum_cyclicShiftPerm_eq_zero_iff_totalSymmetrizer_apply_eq_zero ρ hv hl).mpr htot
  refine ⟨fun hc ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · let a : R := c i * ((gradedPermSign d (cyclicShiftPerm l i) : ℤ) : R)
    have ha_i : c i - a * ((gradedPermSign d (cyclicShiftPerm l i) : ℤ) : R) = 0 := by
      simp [a, mul_assoc]
    have hdiff : ∑ k : Fin l,
        (c (i.succAbove k) - a * ((gradedPermSign d (cyclicShiftPerm l (i.succAbove k)) : ℤ) : R))
          • ρ (cyclicShiftPerm l (i.succAbove k)) v = 0 := by
      have h0 : (∑ k : Fin (l + 1), c k • ρ (cyclicShiftPerm l k) v) - a • ∑ k : Fin (l + 1),
          ((gradedPermSign d (cyclicShiftPerm l k) : ℤ) : R) • ρ (cyclicShiftPerm l k) v = 0 := by
        rw [hc, hsum, smul_zero, sub_self]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib, Fin.sum_univ_succAbove _ i] at h0
      simpa only [smul_smul, ← sub_smul, ha_i, zero_smul, zero_add] using h0
    refine ⟨a, fun j ↦ ?_⟩
    by_cases hij : j = i
    · subst hij; exact sub_eq_zero.mp ha_i
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hdiff k)
  · rw [Finset.sum_congr rfl fun j _ ↦ show c j • ρ (cyclicShiftPerm l j) v =
        a • (((gradedPermSign d (cyclicShiftPerm l j) : ℤ) : R) • ρ (cyclicShiftPerm l j) v) by
      rw [ha j, mul_smul], ← Finset.smul_sum, hsum, smul_zero]
end CyclicShiftAction

/-- Over a field `k` with `l! ≠ 0`, if `totalSymmetrizer k d (l + 1)` kills an
`S_l`-graded-invariant `v`, the span of its `l + 1` cyclic shifts has dimension `≤ l`. -/
theorem finrank_span_cyclicShiftPerm_le {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {l d : ℕ} (ρ : Representation k (Equiv.Perm (Fin (l + 1))) M) {v : M}
    (hv : ∀ τ, τ (Fin.last l) = Fin.last l → ρ τ v = ((gradedPermSign d τ : ℤ) : k) • v)
    (hl : (l.factorial : k) ≠ 0) (htot : ρ.asAlgebraHom (totalSymmetrizer k d (l + 1)) v = 0) :
    Module.finrank k
      (Submodule.span k (Set.range fun j : Fin (l + 1) ↦ ρ (cyclicShiftPerm l j) v)) ≤ l := by
  classical
  rw [span_cyclicShiftPerm_eq_span_succAbove ρ hv (IsUnit.mk0 _ hl) htot 0]
  refine (finrank_span_le_card
    (Set.range fun j : Fin l ↦ ρ (cyclicShiftPerm l ((0 : Fin (l + 1)).succAbove j)) v)).trans ?_
  rw [Set.toFinset_range]; exact Finset.card_image_le.trans_eq (Fintype.card_fin l)

/-- Over a field `k` with `l! ≠ 0`, if `totalSymmetrizer k d (l + 1)` kills `v` and some `l` of the
cyclic shifts are linearly independent, the span of all `l + 1` shifts has dimension `l`. -/
theorem finrank_span_cyclicShiftPerm_eq {k M : Type*} [Field k] [AddCommGroup M] [Module k M]
    {l d : ℕ} (ρ : Representation k (Equiv.Perm (Fin (l + 1))) M) {v : M}
    (hv : ∀ τ, τ (Fin.last l) = Fin.last l → ρ τ v = ((gradedPermSign d τ : ℤ) : k) • v)
    (hl : (l.factorial : k) ≠ 0) (htot : ρ.asAlgebraHom (totalSymmetrizer k d (l + 1)) v = 0)
    {i : Fin (l + 1)}
    (hli : LinearIndependent k fun j : Fin l ↦ ρ (cyclicShiftPerm l (i.succAbove j)) v) :
    Module.finrank k
      (Submodule.span k (Set.range fun j : Fin (l + 1) ↦ ρ (cyclicShiftPerm l j) v)) = l := by
  rw [span_cyclicShiftPerm_eq_span_succAbove ρ hv (IsUnit.mk0 _ hl) htot i,
    finrank_span_eq_card hli, Fintype.card_fin]
end GradedSymmetrizers

section Witnesses
/-- Concrete `[Nontrivial]` witness: `dswElem ℚ 2 ≠ 0`. -/
theorem dswElem_rat_two_ne_zero : dswElem ℚ 2 ≠ 0 := dswElem_ne_zero ℚ 2

/-- Concrete `[Nontrivial]` witness: `dswElem ℚ 3 ≠ 0`. -/
theorem dswElem_rat_three_ne_zero : dswElem ℚ 3 ≠ 0 := dswElem_ne_zero ℚ 3

/-- Concrete `[Nontrivial]` witness in positive characteristic coprime to `3`:
`dswElem (ZMod 5) 3 ≠ 0`. -/
theorem dswElem_zmod5_three_ne_zero : dswElem (ZMod 5) 3 ≠ 0 :=
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩; dswElem_ne_zero (ZMod 5) 3

/-- Sharpness witness in characteristic `3 ∣ 3`: `dswElem (ZMod 3) 3` is nonzero yet squares to `0`,
showing that `IsUnit (k : R)` in `dswIdempotent` cannot be dropped. -/
theorem dswElem_zmod3_three_sq_eq_zero :
    dswElem (ZMod 3) 3 ≠ 0 ∧ dswElem (ZMod 3) 3 * dswElem (ZMod 3) 3 = 0 := by
  have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨dswElem_ne_zero (ZMod 3) 3, by
    rw [dswElem_mul_dswElem (ZMod 3) (by decide), ZMod.natCast_self, zero_smul]⟩

/-- Concrete `[Nontrivial]` witness for even and odd graded total symmetrizers over `ℚ`. -/
theorem totalSymmetrizer_rat_three_witness :
    totalSymmetrizer ℚ 0 3 ≠ 0 ∧ totalSymmetrizer ℚ 1 3 ≠ 0 := by
  constructor <;> intro h <;>
  · simpa using congrArg (fun a : MonoidAlgebra ℚ (Equiv.Perm (Fin 3)) ↦ a.coeff 1) h
end Witnesses
end LieAlgebra.DynkinSpechtWever
