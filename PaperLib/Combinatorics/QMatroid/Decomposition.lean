module

public import PaperLib.Combinatorics.QMatroid.Irreducible
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Pi

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Finite Direct Sums and Unique Irreducible Decomposition of Q-Matroids

This module constructs finite multi-summand direct sums `QMatroid.piDirectSum` of $q$-matroids
over a division ring or field `F`, proves their rank, restriction, fullness, cyclic-flat,
congruence, and append/splitting properties, establishes the existence of finite irreducible
direct-sum decompositions via strong induction on ambient dimension, and proves uniqueness of
irreducible decompositions up to permutation and linear equivalence, together with concrete
non-vacuity witnesses over `ZMod 2`.

## Main declarations

- **Coordinate linear equivalences**: `QMatroid.piSnocLinearEquiv`,
  `QMatroid.piSnocLinearEquiv_apply`, `QMatroid.piSnocLinearEquiv_symm_apply`,
  `QMatroid.piFinOneLinearEquiv`, `QMatroid.piFinOneLinearEquiv_apply`,
  `QMatroid.piFinOneLinearEquiv_symm_apply`, `QMatroid.piAddLinearEquiv`,
  `QMatroid.piAddLinearEquiv_apply`, `QMatroid.piAddLinearEquiv_symm_apply`.
- **Finite multi-summand direct sum**: `QMatroid.piDirectSum`, `QMatroid.piDirectSum_zero`,
  `QMatroid.piDirectSum_succ`, `QMatroid.piDirectSumSuccEquiv`,
  `QMatroid.piDirectSumSuccEquiv_toLinearEquiv`, `QMatroid.piDirectSumFinOneEquiv`,
  `QMatroid.piDirectSumFinOneEquiv_toLinearEquiv`, `QMatroid.piDirectSum_finOne_isEquiv`,
  `QMatroid.piDirectSum_rk_pi`, `QMatroid.piDirectSum_rank`, `QMatroid.piDirectSum_rk_map_single`,
  `QMatroid.piDirectSumRestrictSingleEquiv`, `QMatroid.piDirectSum_restrict_single_isEquiv`,
  `QMatroid.piDirectSum_isFull_iff`, `QMatroid.piDirectSum_trivial_eq`,
  `QMatroid.piDirectSum_trivial_isEquiv`, `QMatroid.piDirectSum_free_eq`,
  `QMatroid.piDirectSum_free_isEquiv`.
- **Cyclic flats, congruence, and splitting**: `QMatroid.piDirectSum_isCyclicFlat_pi`,
  `QMatroid.piDirectSum_isCyclicFlat_pi_iff`, `QMatroid.piDirectSum_isCyclicFlat_iff`,
  `QMatroid.piDirectSumCongrEquiv`, `QMatroid.piDirectSum_congr_isEquiv`,
  `QMatroid.piDirectSumAppendEquiv`, `QMatroid.piDirectSum_append_isEquiv`,
  `QMatroid.piDirectSum_append_fun_isEquiv`.
- **Internal direct sums and existence of irreducible decomposition**:
  `QMatroid.piInternalLinearEquiv`, `QMatroid.piInternalLinearEquiv_apply`,
  `QMatroid.map_piInternalLinearEquiv_pi`,
  `QMatroid.IsEquiv.exists_isInternal_restrict_piDirectSum`,
  `QMatroid.exists_isIrreducible_piDirectSum`, `QMatroid.exists_isIrreducible_decomp`.
- **Uniqueness of irreducible decomposition**: `QMatroid.eq_trivial_or_free_of_finrank_eq_one`,
  `QMatroid.not_isFull_of_finrank_eq_one`, `QMatroid.unique_isIrreducible_internal_of_isFull`,
  `QMatroid.unique_isIrreducible_piDirectSum`, `QMatroid.unique_isIrreducible_piDirectSum_card`,
  `QMatroid.unique_isIrreducible_piDirectSum_perm`.
- **Concrete witnesses over `ZMod 2`**:
  `QMatroid.trivial_fin_two_zmod_two_isIrreducible_piDirectSum`,
  `QMatroid.trivial_fin_two_zmod_two_unique_decomp`,
  `QMatroid.uniform_zmod_two_swap_unique_decomp_perm`.

## References

* Heide Gluesing-Luerssen, Benjamin Jany, *Decompositions of q-Matroids Using Cyclic Flats*,
  arXiv:2302.02260 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Submodule

namespace QMatroid

/-! ### Private Helpers -/

section PrivateHelpers

variable {F : Type*} [DivisionRing F]

private lemma map_symm_map_eq_self {A B : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (e : A ≃ₗ[F] B) (V : Submodule F A) :
    (V.map e.toLinearMap).map e.symm.toLinearMap = V := by
  rw [← Submodule.map_comp]; ext x; simp

private lemma map_map_symm_eq_self {A B : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (e : A ≃ₗ[F] B) (W : Submodule F B) :
    (W.map e.symm.toLinearMap).map e.toLinearMap = W := by
  rw [← Submodule.map_comp]; ext x; simp

private lemma pi_univ_le_pi_univ_iff {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] {U V : ∀ i, Submodule F (E i)} :
    Submodule.pi Set.univ U ≤ Submodule.pi Set.univ V ↔ ∀ i, U i ≤ V i := by
  classical
  refine ⟨fun h i x hx ↦ ?_, fun h ↦ Submodule.pi_mono fun i _ ↦ h i⟩
  have hsingle : Pi.single i x ∈ Submodule.pi Set.univ U := fun j _ ↦ by
    rcases eq_or_ne j i with rfl | hne
    · simpa using hx
    · simp [Pi.single_eq_of_ne hne]
  simpa using h hsingle i (Set.mem_univ i)

private lemma pi_univ_injective {ι : Type*} {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] {U V : ∀ i, Submodule F (E i)}
    (h : Submodule.pi Set.univ U = Submodule.pi Set.univ V) : U = V :=
  funext fun i ↦ le_antisymm ((pi_univ_le_pi_univ_iff (F := F)).mp h.le i)
    ((pi_univ_le_pi_univ_iff (F := F)).mp h.ge i)

private lemma nontrivial_iff_finrank_pos_aux {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] : Nontrivial E ↔ 0 < Module.finrank F E := by
  refine ⟨fun ⟨⟨x, y, hxy⟩⟩ ↦ Nat.pos_of_ne_zero fun h0 ↦ ?_, fun hpos ↦ ?_⟩
  · have htop : (⊤ : Submodule F E) = ⊥ := Submodule.finrank_eq_zero.mp (by rwa [finrank_top])
    exact hxy (((Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top : x ∈ ⊥)).trans
      ((Submodule.mem_bot F).mp (htop ▸ Submodule.mem_top : y ∈ ⊥)).symm)
  · have hne : (⊤ : Submodule F E) ≠ ⊥ := fun htop ↦ by
      have := congrArg (fun S : Submodule F E ↦ Module.finrank F S) htop
      rw [finrank_top, finrank_bot] at this; omega
    obtain ⟨x, _, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne; exact ⟨⟨x, 0, hx0⟩⟩

private lemma nontrivial_iff_ne_bot_aux {E : Type*} [AddCommGroup E] [Module F E]
    (U : Submodule F E) : Nontrivial U ↔ U ≠ ⊥ := by
  refine ⟨fun hU hbot ↦ ?_, fun hne ↦ ?_⟩
  · subst hbot; obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := hU
    exact hxy (Subtype.ext (((Submodule.mem_bot F).mp hx).trans ((Submodule.mem_bot F).mp hy).symm))
  · obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨⟨⟨x, hxU⟩, 0, fun h ↦ hx0 (congrArg Subtype.val h)⟩⟩

private noncomputable def restrictTopEquiv {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) : (M.restrict (⊤ : Submodule F E)).Equiv M where
  toLinearEquiv := Submodule.topEquiv
  map_rk' _ := rfl

private noncomputable def restrictMapSubtypeEquiv {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (M : QMatroid F E) (A : Submodule F E) (U : Submodule F A) :
    ((M.restrict A).restrict U).Equiv (M.restrict (U.map A.subtype)) where
  toLinearEquiv := Submodule.equivMapOfInjective A.subtype A.injective_subtype U
  map_rk' V := by
    rw [restrict_rk_apply, restrict_rk_apply, restrict_rk_apply]
    congr 1; ext y; simp only [Submodule.mem_map, Submodule.coe_subtype]
    refine ⟨fun ⟨_, ⟨u, huV, rfl⟩, hy⟩ ↦ ⟨u.val, ⟨u, huV, rfl⟩, hy⟩, ?_⟩
    rintro ⟨_, ⟨u, huV, rfl⟩, rfl⟩; exact ⟨⟨u.val, ⟨u, u.property, rfl⟩⟩, ⟨u, huV, rfl⟩, rfl⟩

private noncomputable def equivRestrictAux {A B : Type*} [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] [AddCommGroup B] [Module F B] [FiniteDimensional F B]
    {M₁ : QMatroid F A} {M₂ : QMatroid F B} (e : M₁.Equiv M₂) (X : Submodule F A) :
    (M₁.restrict X).Equiv (M₂.restrict (X.map e.toLinearEquiv.toLinearMap)) where
  toLinearEquiv := Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
    e.toLinearEquiv.injective X
  map_rk' V := by
    have hmap : (V.map (Submodule.equivMapOfInjective e.toLinearEquiv.toLinearMap
        e.toLinearEquiv.injective X).toLinearMap).map
        (X.map e.toLinearEquiv.toLinearMap).subtype =
        (V.map X.subtype).map e.toLinearEquiv.toLinearMap := by
      ext y; simp only [Submodule.mem_map, Submodule.coe_subtype]
      refine ⟨fun ⟨_, ⟨u, huV, rfl⟩, hy⟩ ↦ ⟨u.val, ⟨u, huV, rfl⟩, hy⟩, ?_⟩
      rintro ⟨_, ⟨u, huV, rfl⟩, rfl⟩
      exact ⟨⟨e.toLinearEquiv u.val, ⟨u.val, u.property, rfl⟩⟩, ⟨u, huV, rfl⟩, rfl⟩
    rw [restrict_rk_apply, restrict_rk_apply, hmap, e.map_rk]

private lemma eq_of_finrank_zero_aux {E : Type*} [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] (h0 : Module.finrank F E = 0) (M₁ M₂ : QMatroid F E) : M₁ = M₂ :=
  ext_rk fun V ↦ by
    have hle : Module.finrank F V = 0 :=
      Nat.eq_zero_of_le_zero ((Submodule.finrank_le V).trans_eq h0)
    have h1 := M₁.rk_le_finrank V; have h2 := M₂.rk_le_finrank V; omega

private lemma sup_iSup_ite_ne {α : Type*} [CompleteLattice α] {t : ℕ} (W : Fin t → α)
    (i₁ : Fin t) : W i₁ ⊔ (⨆ i : Fin t, if i ≠ i₁ then W i else ⊥) = ⨆ i : Fin t, W i := by
  refine le_antisymm (sup_le (le_iSup W i₁) (iSup_le fun i ↦ by
    split_ifs <;> [exact le_iSup W i; exact bot_le])) (iSup_le fun i ↦ ?_)
  by_cases hi : i = i₁
  · subst hi; exact le_sup_left
  · exact le_sup_of_le_right <| (by simp [hi] : W i = if i ≠ i₁ then W i else ⊥) ▸
      le_iSup (fun k ↦ if k ≠ i₁ then W k else ⊥) i

end PrivateHelpers

/-! ### 1. Coordinate Linear Equivalences and Finite Direct Sum `piDirectSum` -/

section CoordLinearEquivs

universe u

/-- Canonical linear equivalence `((∀ i : Fin t, E i.castSucc) × E (Fin.last t)) ≃ₗ[F]
(∀ i : Fin (t + 1), E i)` via `Fin.snoc` and `Fin.init`. -/
def piSnocLinearEquiv (F : Type*) [DivisionRing F] {t : ℕ} (E : Fin (t + 1) → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] :
    ((∀ i : Fin t, E i.castSucc) × E (Fin.last t)) ≃ₗ[F] (∀ i : Fin (t + 1), E i) where
  toFun p := Fin.snoc p.1 p.2
  invFun f := (Fin.init f, f (Fin.last t))
  map_add' p q := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  map_smul' c p := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  left_inv p := Prod.ext (funext fun j ↦ by simp [Fin.init]) (by simp)
  right_inv f := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [Fin.init]) i

/-- Forward evaluation of `QMatroid.piSnocLinearEquiv`. -/
@[simp, grind =] theorem piSnocLinearEquiv_apply (F : Type*) [DivisionRing F] {t : ℕ}
    (E : Fin (t + 1) → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (p : (∀ i : Fin t, E i.castSucc) × E (Fin.last t)) :
    piSnocLinearEquiv F E p = Fin.snoc p.1 p.2 := rfl

/-- Inverse evaluation of `QMatroid.piSnocLinearEquiv`. -/
@[simp, grind =] theorem piSnocLinearEquiv_symm_apply (F : Type*) [DivisionRing F] {t : ℕ}
    (E : Fin (t + 1) → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (f : ∀ i : Fin (t + 1), E i) :
    (piSnocLinearEquiv F E).symm f = (Fin.init f, f (Fin.last t)) := rfl

private lemma map_piSnocLinearEquiv_prod {F : Type*} [DivisionRing F] {t : ℕ}
    {E : Fin (t + 1) → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (U : ∀ i : Fin (t + 1), Submodule F (E i)) :
    ((Submodule.pi Set.univ fun i : Fin t ↦ U i.castSucc).prod (U (Fin.last t))).map
      (piSnocLinearEquiv F E).toLinearMap = Submodule.pi Set.univ U := by
  ext f; simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, LinearEquiv.coe_toLinearMap, piSnocLinearEquiv_apply]
  refine ⟨?_, fun hf ↦ ⟨(Fin.init f, f (Fin.last t)), ⟨fun j ↦ hf j.castSucc, hf (Fin.last t)⟩,
    (piSnocLinearEquiv F E).apply_symm_apply f⟩⟩
  rintro ⟨⟨g, x⟩, ⟨hg, hx⟩, rfl⟩ i
  exact Fin.lastCases (by simpa using hx) (fun j ↦ by simpa using hg j) i

/-- Canonical linear equivalence `(∀ i : Fin 1, E i) ≃ₗ[F] E 0`. -/
def piFinOneLinearEquiv (F : Type*) [DivisionRing F] (E : Fin 1 → Type u)
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] :
    (∀ i : Fin 1, E i) ≃ₗ[F] E 0 where
  toFun f := f 0
  invFun x i := (Fin.eq_zero i).symm ▸ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := funext fun i ↦ by cases Fin.eq_zero i; rfl
  right_inv _ := rfl

/-- Forward evaluation of `QMatroid.piFinOneLinearEquiv`. -/
@[simp, grind =] theorem piFinOneLinearEquiv_apply (F : Type*) [DivisionRing F]
    (E : Fin 1 → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (f : ∀ i : Fin 1, E i) : piFinOneLinearEquiv F E f = f 0 := rfl

/-- Inverse evaluation of `QMatroid.piFinOneLinearEquiv`. -/
@[simp, grind =] theorem piFinOneLinearEquiv_symm_apply (F : Type*) [DivisionRing F]
    (E : Fin 1 → Type u) [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    (x : E 0) (i : Fin 1) : (piFinOneLinearEquiv F E).symm x i = (Fin.eq_zero i).symm ▸ x := rfl

/-- Canonical linear equivalence splitting `∀ k : Fin (t₁ + t₂), E k` into the product of
the first `t₁` and last `t₂` coordinates via `Fin.addCases`. -/
def piAddLinearEquiv (F : Type*) [DivisionRing F] {t₁ t₂ : ℕ} (E : Fin (t₁ + t₂) → Type u)
    [∀ k, AddCommGroup (E k)] [∀ k, Module F (E k)] :
    ((∀ i : Fin t₁, E (Fin.castAdd t₂ i)) × (∀ j : Fin t₂, E (Fin.natAdd t₁ j))) ≃ₗ[F]
      (∀ k : Fin (t₁ + t₂), E k) where
  toFun p := Fin.addCases p.1 p.2
  invFun h := (fun i ↦ h (Fin.castAdd t₂ i), fun j ↦ h (Fin.natAdd t₁ j))
  map_add' _ _ := funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  map_smul' _ _ := funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k
  left_inv _ := Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp)
  right_inv _ := funext fun k ↦ Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp) k

/-- Forward evaluation of `QMatroid.piAddLinearEquiv`. -/
@[simp, grind =] theorem piAddLinearEquiv_apply (F : Type*) [DivisionRing F] {t₁ t₂ : ℕ}
    (E : Fin (t₁ + t₂) → Type u) [∀ k, AddCommGroup (E k)] [∀ k, Module F (E k)]
    (p : (∀ i : Fin t₁, E (Fin.castAdd t₂ i)) × (∀ j : Fin t₂, E (Fin.natAdd t₁ j))) :
    piAddLinearEquiv F E p = Fin.addCases p.1 p.2 := rfl

/-- Inverse evaluation of `QMatroid.piAddLinearEquiv`. -/
@[simp, grind =] theorem piAddLinearEquiv_symm_apply (F : Type*) [DivisionRing F] {t₁ t₂ : ℕ}
    (E : Fin (t₁ + t₂) → Type u) [∀ k, AddCommGroup (E k)] [∀ k, Module F (E k)]
    (h : ∀ k : Fin (t₁ + t₂), E k) :
    (piAddLinearEquiv F E).symm h =
      (fun i ↦ h (Fin.castAdd t₂ i), fun j ↦ h (Fin.natAdd t₁ j)) := rfl

private lemma map_piAddLinearEquiv_prod {F : Type*} [DivisionRing F] {t₁ t₂ : ℕ}
    {E : Fin (t₁ + t₂) → Type u} [∀ k, AddCommGroup (E k)] [∀ k, Module F (E k)]
    (U : ∀ k : Fin (t₁ + t₂), Submodule F (E k)) :
    ((Submodule.pi Set.univ fun i : Fin t₁ ↦ U (Fin.castAdd t₂ i)).prod
      (Submodule.pi Set.univ fun j : Fin t₂ ↦ U (Fin.natAdd t₁ j))).map
      (piAddLinearEquiv F E).toLinearMap = Submodule.pi Set.univ U := by
  ext h; simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, LinearEquiv.coe_toLinearMap, piAddLinearEquiv_apply]
  refine ⟨?_, fun hh ↦ ⟨(fun i ↦ h (Fin.castAdd t₂ i), fun j ↦ h (Fin.natAdd t₁ j)),
    ⟨fun i ↦ hh (Fin.castAdd t₂ i), fun j ↦ hh (Fin.natAdd t₁ j)⟩,
    (piAddLinearEquiv F E).apply_symm_apply h⟩⟩
  rintro ⟨⟨f, g⟩, ⟨hf, hg⟩, rfl⟩ k
  exact Fin.addCases (fun i ↦ by simpa using hf i) (fun j ↦ by simpa using hg j) k

end CoordLinearEquivs

section PiDirectSumDivRing

universe u

variable {F : Type*} [DivisionRing F]

/-- Finite multi-summand direct sum of a `Fin t`-indexed family of $q$-matroids over a division
ring `F`, defined recursively on `t`: empty direct sum is `trivial`, and `(t + 1)`-fold direct sum
combines the prefix `t`-fold direct sum with the last summand along `piSnocLinearEquiv`. -/
noncomputable def piDirectSum :
    ∀ {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
      [∀ i, FiniteDimensional F (E i)],
      (∀ i, QMatroid F (E i)) → QMatroid F (∀ i, E i)
  | 0, E, _, _, _, _ => trivial F (∀ i : Fin 0, E i)
  | _ + 1, E, _, _, _, M =>
    ((piDirectSum (fun i ↦ M i.castSucc)).directSum (M (Fin.last _))).mapEquiv
      (piSnocLinearEquiv F E)

/-- The `0`-fold `piDirectSum` is the trivial $q$-matroid on the `0`-dimensional space. -/
@[simp] theorem piDirectSum_zero {E : Fin 0 → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)] (M : ∀ i : Fin 0, QMatroid F (E i)) :
    piDirectSum M = trivial F (∀ i : Fin 0, E i) := rfl

/-- Recursive unfolding of `piDirectSum` on `Fin (t + 1)`. -/
theorem piDirectSum_succ {t : ℕ} {E : Fin (t + 1) → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i : Fin (t + 1), QMatroid F (E i)) :
    piDirectSum M =
      ((piDirectSum (fun i : Fin t ↦ M i.castSucc)).directSum (M (Fin.last t))).mapEquiv
        (piSnocLinearEquiv F E) := rfl

/-- Bundled equivalence between the binary direct sum of the first `t` summands and the last
summand and `piDirectSum M` on `Fin (t + 1)`. -/
noncomputable def piDirectSumSuccEquiv {t : ℕ} {E : Fin (t + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i : Fin (t + 1), QMatroid F (E i)) :
    ((piDirectSum (fun i : Fin t ↦ M i.castSucc)).directSum (M (Fin.last t))).Equiv
      (piDirectSum M) :=
  mapEquivEquiv _ (piSnocLinearEquiv F E)

/-- The underlying linear equivalence of `piDirectSumSuccEquiv` is `piSnocLinearEquiv`. -/
@[simp] theorem piDirectSumSuccEquiv_toLinearEquiv {t : ℕ} {E : Fin (t + 1) → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i : Fin (t + 1), QMatroid F (E i)) :
    (piDirectSumSuccEquiv M).toLinearEquiv = piSnocLinearEquiv F E := rfl

/-- Split-subspace rank additivity for `piDirectSum`: the rank of `Submodule.pi Set.univ V`
equals `∑ i, (M i).rk (V i)`. -/
@[simp] theorem piDirectSum_rk_pi :
    ∀ {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
      [∀ i, FiniteDimensional F (E i)] (M : ∀ i, QMatroid F (E i))
      (V : ∀ i, Submodule F (E i)),
      (piDirectSum M).rk (Submodule.pi Set.univ V) = ∑ i : Fin t, (M i).rk (V i)
  | 0, _, _, _, _, _, _ => by simp [piDirectSum_zero]
  | t + 1, _, _, _, _, M, V => by
    rw [piDirectSum_succ, ← map_piSnocLinearEquiv_prod V, mapEquiv_rk_map, directSum_rk_prod,
      piDirectSum_rk_pi (fun i : Fin t ↦ M i.castSucc) (fun i : Fin t ↦ V i.castSucc),
      Fin.sum_univ_castSucc]

/-- The ambient rank of `piDirectSum M` equals `∑ i, (M i).rank`. -/
@[simp] theorem piDirectSum_rank {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)] (M : ∀ i, QMatroid F (E i)) :
    (piDirectSum M).rank = ∑ i : Fin t, (M i).rank := by
  have h := piDirectSum_rk_pi M (fun _ ↦ (⊤ : Submodule F _)); rwa [Submodule.pi_top] at h

/-- Bundled equivalence between a `1`-fold `piDirectSum` and its unique summand `M 0`. -/
noncomputable def piDirectSumFinOneEquiv {E : Fin 1 → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)] (M : ∀ i : Fin 1, QMatroid F (E i)) :
    (piDirectSum M).Equiv (M 0) where
  toLinearEquiv := piFinOneLinearEquiv F E
  map_rk' V := by
    let W : Submodule F (E 0) := V.map (piFinOneLinearEquiv F E).toLinearMap
    have hV : V = Submodule.pi Set.univ (fun i : Fin 1 ↦ (Fin.eq_zero i).symm ▸ W) := by
      ext f; simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun hf i ↦ by cases Fin.eq_zero i; exact ⟨f, hf, rfl⟩, fun hf ↦ ?_⟩
      rcases hf 0 with ⟨g, hg, hgf⟩
      exact ((piFinOneLinearEquiv F E).injective hgf) ▸ hg
    conv_rhs => rw [hV]
    rw [piDirectSum_rk_pi]; simp [W]

/-- The underlying linear equivalence of `piDirectSumFinOneEquiv` is `piFinOneLinearEquiv`. -/
@[simp] theorem piDirectSumFinOneEquiv_toLinearEquiv {E : Fin 1 → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i : Fin 1, QMatroid F (E i)) :
    (piDirectSumFinOneEquiv M).toLinearEquiv = piFinOneLinearEquiv F E := rfl

/-- A `1`-fold `piDirectSum` is linearly equivalent to its unique summand `M 0`. -/
theorem piDirectSum_finOne_isEquiv {E : Fin 1 → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)] (M : ∀ i : Fin 1, QMatroid F (E i)) :
    (piDirectSum M).IsEquiv (M 0) := ⟨piDirectSumFinOneEquiv M⟩

/-- Rank of a coordinate-embedded subspace `V.map (LinearMap.single F E i)` in `piDirectSum M`. -/
@[simp] theorem piDirectSum_rk_map_single {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)] (M : ∀ i, QMatroid F (E i))
    (i : Fin t) (V : Submodule F (E i)) :
    (piDirectSum M).rk (V.map (LinearMap.single F E i)) = (M i).rk V := by
  let U : ∀ j : Fin t, Submodule F (E j) := fun j ↦ if h : j = i then h ▸ V else ⊥
  have hmap : V.map (LinearMap.single F E i) = Submodule.pi Set.univ U := by
    ext f; simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left,
      LinearMap.single_apply]
    refine ⟨?_, fun hf ↦ ⟨f i, by simpa [U] using hf i, funext fun j ↦ ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩ j
      by_cases h : j = i
      · subst h; simpa [U] using hx
      · simp [U, h]
    · by_cases h : j = i
      · subst h; simp
      · have hj := hf j; simp only [U, h, ↓reduceDIte, Submodule.mem_bot] at hj
        simp [Pi.single_eq_of_ne h, hj]
  rw [hmap, piDirectSum_rk_pi, Finset.sum_eq_single i]
  · simp [U]
  · intro j _ hne; simp [U, hne]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Bundled equivalence between the restriction of `piDirectSum M` to the `i`-th coordinate subspace
and `M i`. -/
noncomputable def piDirectSumRestrictSingleEquiv {t : ℕ} {E : Fin t → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i, QMatroid F (E i)) (i : Fin t) :
    ((piDirectSum M).restrict (LinearMap.range (LinearMap.single F E i))).Equiv (M i) :=
  let e := LinearEquiv.ofInjective (LinearMap.single F E i) (Pi.single_injective i)
  { toLinearEquiv := e.symm
    map_rk' := fun V ↦ by
      have hV : V.map (LinearMap.range (LinearMap.single F E i)).subtype =
          (V.map e.symm.toLinearMap).map (LinearMap.single F E i) := by
        rw [← Submodule.map_comp]; congr 1
        apply LinearMap.ext; rintro ⟨_, x, rfl⟩
        have hinv : e.symm ⟨LinearMap.single F E i x, x, rfl⟩ = x :=
          (LinearEquiv.symm_apply_eq e).mpr rfl
        change LinearMap.single F E i x = LinearMap.single F E i (e.symm ⟨_, x, rfl⟩)
        rw [hinv]
      rw [restrict_rk_apply, hV, piDirectSum_rk_map_single] }

/-- Restricting `piDirectSum M` to the `i`-th coordinate subspace yields a $q$-matroid linearly
equivalent to `M i`. -/
theorem piDirectSum_restrict_single_isEquiv {t : ℕ} {E : Fin t → Type u}
    [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)]
    (M : ∀ i, QMatroid F (E i)) (i : Fin t) :
    ((piDirectSum M).restrict (LinearMap.range (LinearMap.single F E i))).IsEquiv (M i) :=
  ⟨piDirectSumRestrictSingleEquiv M i⟩

/-- `piDirectSum M` is full iff every summand `M i` is full. -/
theorem piDirectSum_isFull_iff :
    ∀ {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
      [∀ i, FiniteDimensional F (E i)] (M : ∀ i, QMatroid F (E i)),
      (piDirectSum M).IsFull ↔ ∀ i, (M i).IsFull
  | 0, E, _, _, _, _ => by
    have hfull : (trivial F (∀ i : Fin 0, E i)).IsFull :=
      ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ hfull⟩
  | t + 1, _, _, _, _, M => by
    rw [(piDirectSumSuccEquiv M).map_isFull_iff, directSum_isFull_iff,
      piDirectSum_isFull_iff (fun i : Fin t ↦ M i.castSucc)]
    exact ⟨fun ⟨h1, h2⟩ i ↦ Fin.lastCases h2 h1 i,
      fun h ↦ ⟨fun i ↦ h i.castSucc, h (Fin.last t)⟩⟩

/-- The `piDirectSum` of trivial $q$-matroids is the trivial $q$-matroid on the product space. -/
@[simp] theorem piDirectSum_trivial_eq :
    ∀ {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
      [∀ i, FiniteDimensional F (E i)],
      piDirectSum (fun i : Fin t ↦ trivial F (E i)) = trivial F (∀ i, E i)
  | 0, _, _, _, _ => rfl
  | t + 1, _, _, _, _ => by
    rw [piDirectSum_succ, piDirectSum_trivial_eq (t := t), trivial_directSum_trivial]
    exact ext_rk fun _ ↦ by simp

/-- The `piDirectSum` of `a` copies of `trivial F F` is linearly equivalent to
`trivial F (Fin a → F)`. -/
theorem piDirectSum_trivial_isEquiv (a : ℕ) :
    (piDirectSum (fun _ : Fin a ↦ trivial F F)).IsEquiv (trivial F (Fin a → F)) := by
  rw [piDirectSum_trivial_eq]; exact isEquiv_refl _

/-- The `piDirectSum` of free $q$-matroids is the free $q$-matroid on the product space. -/
@[simp] theorem piDirectSum_free_eq :
    ∀ {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
      [∀ i, FiniteDimensional F (E i)],
      piDirectSum (fun i : Fin t ↦ free F (E i)) = free F (∀ i, E i)
  | 0, E, _, _, _ => eq_of_finrank_zero_aux (Module.finrank_zero_of_subsingleton) _ _
  | t + 1, E, _, _, _ => by
    rw [piDirectSum_succ, piDirectSum_free_eq (t := t), free_directSum_free]
    exact ext_rk fun V ↦ by
      rw [mapEquiv_rk_apply, free_rk_apply, free_rk_apply,
        (Submodule.equivMapOfInjective (piSnocLinearEquiv F E).symm.toLinearMap
          (piSnocLinearEquiv F E).symm.injective V).finrank_eq]

/-- The `piDirectSum` of `b` copies of `free F F` is linearly equivalent to
`free F (Fin b → F)`. -/
theorem piDirectSum_free_isEquiv (b : ℕ) :
    (piDirectSum (fun _ : Fin b ↦ free F F)).IsEquiv (free F (Fin b → F)) := by
  rw [piDirectSum_free_eq]; exact isEquiv_refl _

end PiDirectSumDivRing

/-! ### 2. Cyclic Flats, Congruence, and Splitting/Appending of `piDirectSum` -/

section PiDirectSumField

universe u u₁ u₂

variable {F : Type*} [Field F]

/-- Cyclic flats of `piDirectSum M`: `Z` is a cyclic flat of `piDirectSum M` iff
`Z = Submodule.pi Set.univ U` where each `U i` is a cyclic flat of `M i`. -/
theorem piDirectSum_isCyclicFlat_iff :
    ∀ {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
      [∀ i, FiniteDimensional F (E i)] (M : ∀ i, QMatroid F (E i))
      (Z : Submodule F (∀ i, E i)),
      (piDirectSum M).IsCyclicFlat Z ↔
        ∃ U : ∀ i, Submodule F (E i),
          (∀ i, (M i).IsCyclicFlat (U i)) ∧ Z = Submodule.pi Set.univ U
  | 0, E, _, _, _, _, Z => by
    rw [piDirectSum_zero, trivial_isCyclicFlat_iff]
    exact ⟨fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩,
      fun _ ↦ Subsingleton.elim _ _⟩
  | t + 1, E, _, _, _, M, Z => by
    let e := piDirectSumSuccEquiv M
    conv_lhs => rw [← map_map_symm_eq_self e.toLinearEquiv Z]
    rw [e.map_isCyclicFlat_iff, directSum_isCyclicFlat_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨W₁, W₂, hW₁, hW₂, hEq⟩
      obtain ⟨U₀, hU₀, rfl⟩ :=
        (piDirectSum_isCyclicFlat_iff (fun i : Fin t ↦ M i.castSucc) W₁).mp hW₁
      let U : ∀ i : Fin (t + 1), Submodule F (E i) := Fin.snoc U₀ W₂
      have hZ_eq : Z = Submodule.pi Set.univ U := by
        have hm := congrArg (Submodule.map (piSnocLinearEquiv F E).toLinearMap) hEq
        rw [piDirectSumSuccEquiv_toLinearEquiv, map_map_symm_eq_self] at hm
        rw [hm, ← map_piSnocLinearEquiv_prod U]; congr 1; simp [U]
      exact ⟨U, fun i ↦ Fin.lastCases (by simpa [U] using hW₂) (fun j ↦ by simpa [U] using hU₀ j) i,
        hZ_eq⟩
    · rintro ⟨U, hU, hZ⟩
      refine ⟨Submodule.pi Set.univ (fun i : Fin t ↦ U i.castSucc), U (Fin.last t),
        (piDirectSum_isCyclicFlat_iff (fun i : Fin t ↦ M i.castSucc) _).mpr
          ⟨fun i ↦ U i.castSucc, fun i ↦ hU i.castSucc, rfl⟩,
        hU (Fin.last t), Submodule.map_injective_of_injective (piSnocLinearEquiv F E).injective ?_⟩
      rw [piDirectSumSuccEquiv_toLinearEquiv, map_map_symm_eq_self, map_piSnocLinearEquiv_prod, hZ]

/-- A coordinate product `Submodule.pi Set.univ U` of cyclic flats is a cyclic flat of
`piDirectSum M`. -/
theorem piDirectSum_isCyclicFlat_pi {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)] (M : ∀ i, QMatroid F (E i))
    {U : ∀ i, Submodule F (E i)} (hU : ∀ i, (M i).IsCyclicFlat (U i)) :
    (piDirectSum M).IsCyclicFlat (Submodule.pi Set.univ U) :=
  (piDirectSum_isCyclicFlat_iff M _).mpr ⟨U, hU, rfl⟩

/-- `Submodule.pi Set.univ U` is a cyclic flat of `piDirectSum M` iff every `U i` is a cyclic
flat of `M i`. -/
theorem piDirectSum_isCyclicFlat_pi_iff {t : ℕ} {E : Fin t → Type u} [∀ i, AddCommGroup (E i)]
    [∀ i, Module F (E i)] [∀ i, FiniteDimensional F (E i)] (M : ∀ i, QMatroid F (E i))
    (U : ∀ i, Submodule F (E i)) :
    (piDirectSum M).IsCyclicFlat (Submodule.pi Set.univ U) ↔ ∀ i, (M i).IsCyclicFlat (U i) :=
  ⟨fun h ↦ by obtain ⟨U', hU', hEq⟩ := (piDirectSum_isCyclicFlat_iff M _).mp h
              rw [pi_univ_injective hEq]; exact hU',
   piDirectSum_isCyclicFlat_pi M⟩

/-- Bundled congruence equivalence for `piDirectSum` across an index bijection `e : Fin t ≃ Fin s`
and summand-wise equivalences `f : ∀ i, (M₁ i).Equiv (M₂ (e i))` in independent universes. -/
noncomputable def piDirectSumCongrEquiv {t s : ℕ} {E₁ : Fin t → Type u₁} {E₂ : Fin s → Type u₂}
    [∀ i, AddCommGroup (E₁ i)] [∀ i, Module F (E₁ i)] [∀ i, FiniteDimensional F (E₁ i)]
    [∀ j, AddCommGroup (E₂ j)] [∀ j, Module F (E₂ j)] [∀ j, FiniteDimensional F (E₂ j)]
    {M₁ : ∀ i, QMatroid F (E₁ i)} {M₂ : ∀ j, QMatroid F (E₂ j)}
    (e : Fin t ≃ Fin s) (f : ∀ i, (M₁ i).Equiv (M₂ (e i))) :
    (piDirectSum M₁).Equiv (piDirectSum M₂) :=
  let φ : (∀ i : Fin t, E₁ i) ≃ₗ[F] (∀ j : Fin s, E₂ j) :=
    (LinearEquiv.piCongrRight fun i ↦ (f i).toLinearEquiv).trans (LinearEquiv.piCongrLeft F E₂ e)
  have hφ_symm : ∀ (y : ∀ j, E₂ j) (i : Fin t),
      φ.symm y i = (f i).toLinearEquiv.symm (y (e i)) := fun _ _ ↦ rfl
  have hφ_apply : ∀ (x : ∀ i, E₁ i) (i : Fin t),
      φ x (e i) = (f i).toLinearEquiv (x i) := fun x i ↦ by
    have h := hφ_symm (φ x) i; rw [φ.symm_apply_apply] at h
    exact ((f i).toLinearEquiv.symm_apply_eq).mp h.symm
  have hmap_pi_comap : ∀ (U₂ : ∀ j, Submodule F (E₂ j)),
      (Submodule.pi Set.univ U₂).map φ.symm.toLinearMap =
        Submodule.pi Set.univ (fun i ↦ (U₂ (e i)).map (f i).toLinearEquiv.symm.toLinearMap) := by
    intro U₂; ext x
    simp only [Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left,
      LinearEquiv.coe_toLinearMap]
    refine ⟨fun ⟨y, hy, hx⟩ i ↦ hx ▸ ⟨y (e i), hy (e i), rfl⟩,
      fun hx ↦ ⟨φ x, fun j ↦ ?_, φ.symm_apply_apply x⟩⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨a, ha, hfa⟩ := hx i
    have h1 : (f i).toLinearEquiv (x i) = a := by rw [← hfa, LinearEquiv.apply_symm_apply]
    rwa [hφ_apply x i, h1]
  have hcomap_eq : (piDirectSum M₂).comap φ = piDirectSum M₁ := by
    refine ext_of_isCyclicFlat (fun Z ↦ ?_) (fun Z hZ ↦ ?_)
    · rw [← (comapEquiv (piDirectSum M₂) φ).map_isCyclicFlat_iff Z,
        piDirectSum_isCyclicFlat_iff, piDirectSum_isCyclicFlat_iff]
      change (∃ U₂, (∀ j, (M₂ j).IsCyclicFlat (U₂ j)) ∧
          Z.map φ.toLinearMap = Submodule.pi Set.univ U₂) ↔ _
      refine ⟨?_, ?_⟩
      · rintro ⟨U₂, hU₂, hZeq⟩
        have hZ' : Z = Submodule.pi Set.univ
            (fun i ↦ (U₂ (e i)).map (f i).toLinearEquiv.symm.toLinearMap) := by
          have hm := congrArg (Submodule.map φ.symm.toLinearMap) hZeq
          rwa [map_symm_map_eq_self, hmap_pi_comap] at hm
        exact ⟨fun i ↦ (U₂ (e i)).map (f i).toLinearEquiv.symm.toLinearMap,
          fun i ↦ ((f i).symm.map_isCyclicFlat_iff (U₂ (e i))).mpr (hU₂ (e i)), hZ'⟩
      · rintro ⟨U₁, hU₁, rfl⟩
        let U₂ : ∀ j : Fin s, Submodule F (E₂ j) :=
          fun j ↦ ((Submodule.pi Set.univ U₁).map φ.toLinearMap).map (LinearMap.proj j)
        have hU₂_eval : ∀ i : Fin t, U₂ (e i) = (U₁ i).map (f i).toLinearEquiv.toLinearMap := by
          intro i; ext b
          simp only [U₂, Submodule.mem_map, Submodule.mem_pi, Set.mem_univ, forall_true_left,
            LinearMap.proj_apply, LinearEquiv.coe_toLinearMap]
          refine ⟨fun ⟨_, ⟨x, hx, rfl⟩, hb⟩ ↦ ⟨x i, hx i, (hφ_apply x i).symm.trans hb⟩, ?_⟩
          rintro ⟨a, ha, rfl⟩
          refine ⟨φ (Pi.single i a), ⟨Pi.single i a, fun k ↦ ?_, rfl⟩, ?_⟩
          · rcases eq_or_ne k i with rfl | hne
            · simpa using ha
            · simp [Pi.single_eq_of_ne hne]
          · rw [hφ_apply _ i]; simp
        refine ⟨U₂, fun j ↦ ?_, Submodule.map_injective_of_injective φ.symm.injective ?_⟩
        · obtain ⟨i, rfl⟩ := e.surjective j
          rw [hU₂_eval i]; exact ((f i).map_isCyclicFlat_iff _).mpr (hU₁ i)
        · rw [map_symm_map_eq_self, hmap_pi_comap]
          congr 1; funext i; rw [hU₂_eval i, map_symm_map_eq_self]
    · rw [← (comapEquiv (piDirectSum M₂) φ).map_isCyclicFlat_iff Z,
        piDirectSum_isCyclicFlat_iff] at hZ
      rcases hZ with ⟨U₂, -, hZeq⟩
      change Z.map φ.toLinearMap = Submodule.pi Set.univ U₂ at hZeq
      have hZ' : Z = Submodule.pi Set.univ
          (fun i ↦ (U₂ (e i)).map (f i).toLinearEquiv.symm.toLinearMap) := by
        have hm := congrArg (Submodule.map φ.symm.toLinearMap) hZeq
        rwa [map_symm_map_eq_self, hmap_pi_comap] at hm
      rw [comap_rk_apply, hZeq, piDirectSum_rk_pi, hZ', piDirectSum_rk_pi,
        ← Equiv.sum_comp e (fun j ↦ (M₂ j).rk (U₂ j))]
      exact Finset.sum_congr rfl fun i _ ↦ ((f i).symm.map_rk (U₂ (e i))).symm
  { toLinearEquiv := φ
    map_rk' := fun V ↦ by
      have h := congrArg (fun M : QMatroid F (∀ i, E₁ i) ↦ M.rk V) hcomap_eq
      simpa [comap_rk_apply] using h }

/-- Congruence for `piDirectSum` up to linear equivalence: if `e : Fin t ≃ Fin s` and
`∀ i, (M₁ i).IsEquiv (M₂ (e i))`, then `(piDirectSum M₁).IsEquiv (piDirectSum M₂)`. -/
theorem piDirectSum_congr_isEquiv {t s : ℕ} {E₁ : Fin t → Type u₁} {E₂ : Fin s → Type u₂}
    [∀ i, AddCommGroup (E₁ i)] [∀ i, Module F (E₁ i)] [∀ i, FiniteDimensional F (E₁ i)]
    [∀ j, AddCommGroup (E₂ j)] [∀ j, Module F (E₂ j)] [∀ j, FiniteDimensional F (E₂ j)]
    {M₁ : ∀ i, QMatroid F (E₁ i)} {M₂ : ∀ j, QMatroid F (E₂ j)}
    (e : Fin t ≃ Fin s) (h : ∀ i, (M₁ i).IsEquiv (M₂ (e i))) :
    (piDirectSum M₁).IsEquiv (piDirectSum M₂) :=
  ⟨piDirectSumCongrEquiv e fun i ↦ Classical.choice (h i)⟩

/-- Bundled equivalence splitting/combining `piDirectSum M` on `Fin (t₁ + t₂)` as the binary
direct sum of the prefix `t₁` and suffix `t₂` `piDirectSum`s along `piAddLinearEquiv`. -/
noncomputable def piDirectSumAppendEquiv {t₁ t₂ : ℕ} {E : Fin (t₁ + t₂) → Type u}
    [∀ k, AddCommGroup (E k)] [∀ k, Module F (E k)] [∀ k, FiniteDimensional F (E k)]
    (M : ∀ k, QMatroid F (E k)) :
    ((piDirectSum (fun i : Fin t₁ ↦ M (Fin.castAdd t₂ i))).directSum
      (piDirectSum (fun j : Fin t₂ ↦ M (Fin.natAdd t₁ j)))).Equiv (piDirectSum M) :=
  let φ := piAddLinearEquiv F E
  let M₁ := piDirectSum (fun i : Fin t₁ ↦ M (Fin.castAdd t₂ i))
  let M₂ := piDirectSum (fun j : Fin t₂ ↦ M (Fin.natAdd t₁ j))
  have hcomap : (piDirectSum M).comap φ = M₁.directSum M₂ := by
    refine ext_of_isCyclicFlat (fun Z ↦ ?_) (fun Z hZ ↦ ?_)
    · rw [← (comapEquiv (piDirectSum M) φ).map_isCyclicFlat_iff Z, piDirectSum_isCyclicFlat_iff,
        directSum_isCyclicFlat_iff]
      change (∃ U, (∀ k, (M k).IsCyclicFlat (U k)) ∧
          Z.map φ.toLinearMap = Submodule.pi Set.univ U) ↔ _
      refine ⟨?_, ?_⟩
      · rintro ⟨U, hU, hZeq⟩
        refine ⟨Submodule.pi Set.univ (fun i ↦ U (Fin.castAdd t₂ i)),
          Submodule.pi Set.univ (fun j ↦ U (Fin.natAdd t₁ j)),
          piDirectSum_isCyclicFlat_pi _ fun i ↦ hU (Fin.castAdd t₂ i),
          piDirectSum_isCyclicFlat_pi _ fun j ↦ hU (Fin.natAdd t₁ j),
          Submodule.map_injective_of_injective φ.injective
            (hZeq.trans (map_piAddLinearEquiv_prod U).symm)⟩
      · rintro ⟨W₁, W₂, hW₁, hW₂, rfl⟩
        obtain ⟨U₁, hU₁, rfl⟩ := (piDirectSum_isCyclicFlat_iff _ W₁).mp hW₁
        obtain ⟨U₂, hU₂, rfl⟩ := (piDirectSum_isCyclicFlat_iff _ W₂).mp hW₂
        let U : ∀ k : Fin (t₁ + t₂), Submodule F (E k) := Fin.addCases U₁ U₂
        refine ⟨U, fun k ↦ Fin.addCases (fun i ↦ by simpa [U] using hU₁ i)
          (fun j ↦ by simpa [U] using hU₂ j) k, ?_⟩
        rw [← map_piAddLinearEquiv_prod U]
        simp only [U, Fin.addCases_left, Fin.addCases_right]; rfl
    · rw [← (comapEquiv (piDirectSum M) φ).map_isCyclicFlat_iff Z,
        piDirectSum_isCyclicFlat_iff] at hZ
      rcases hZ with ⟨U, -, hZeq⟩
      change Z.map φ.toLinearMap = Submodule.pi Set.univ U at hZeq
      have hZ' : Z = (Submodule.pi Set.univ (fun i ↦ U (Fin.castAdd t₂ i))).prod
          (Submodule.pi Set.univ (fun j ↦ U (Fin.natAdd t₁ j))) :=
        Submodule.map_injective_of_injective φ.injective
          (hZeq.trans (map_piAddLinearEquiv_prod U).symm)
      rw [comap_rk_apply, hZeq, piDirectSum_rk_pi, hZ', directSum_rk_prod, piDirectSum_rk_pi,
        piDirectSum_rk_pi, Fin.sum_univ_add]
  { toLinearEquiv := φ
    map_rk' := fun V ↦ by
      have h := congrArg (fun N : QMatroid F _ ↦ N.rk V) hcomap
      simpa [comap_rk_apply] using h }

/-- Splitting/combining `piDirectSum` on `Fin (t₁ + t₂)` via binary `directSum`. -/
theorem piDirectSum_append_isEquiv {t₁ t₂ : ℕ} {E : Fin (t₁ + t₂) → Type u}
    [∀ k, AddCommGroup (E k)] [∀ k, Module F (E k)] [∀ k, FiniteDimensional F (E k)]
    (M : ∀ k, QMatroid F (E k)) :
    ((piDirectSum (fun i : Fin t₁ ↦ M (Fin.castAdd t₂ i))).directSum
      (piDirectSum (fun j : Fin t₂ ↦ M (Fin.natAdd t₁ j)))).IsEquiv (piDirectSum M) :=
  ⟨piDirectSumAppendEquiv M⟩

/-- Appending two `piDirectSum`s on a common ground space `A` via `Fin.append`. -/
theorem piDirectSum_append_fun_isEquiv {A : Type u} [AddCommGroup A] [Module F A]
    [FiniteDimensional F A] {t₁ t₂ : ℕ} (M₁ : Fin t₁ → QMatroid F A)
    (M₂ : Fin t₂ → QMatroid F A) :
    ((piDirectSum M₁).directSum (piDirectSum M₂)).IsEquiv (piDirectSum (Fin.append M₁ M₂)) := by
  simpa only [Fin.append_left, Fin.append_right] using
    piDirectSum_append_isEquiv (E := fun _ : Fin (t₁ + t₂) ↦ A) (Fin.append M₁ M₂)

end PiDirectSumField

/-! ### 3. Internal Direct Sums and Existence of Irreducible Decomposition -/

section InternalAndExistence

universe u

/-- Canonical linear equivalence `(∀ i : Fin t, Z i) ≃ₗ[F] E` associated to an internal direct-sum
decomposition `hZ : DirectSum.IsInternal Z` of `E`. -/
noncomputable def piInternalLinearEquiv {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] {t : ℕ} {Z : Fin t → Submodule F E} (hZ : DirectSum.IsInternal Z) :
    (∀ i : Fin t, Z i) ≃ₗ[F] E :=
  (DirectSum.linearEquivFunOnFintype F (Fin t) (fun i ↦ Z i)).symm.trans
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap Z) hZ)

/-- Pointwise evaluation of `piInternalLinearEquiv`: `f ↦ ∑ i, (f i : E)`. -/
@[simp, grind =] theorem piInternalLinearEquiv_apply {F E : Type*} [DivisionRing F]
    [AddCommGroup E] [Module F E] {t : ℕ} {Z : Fin t → Submodule F E}
    (hZ : DirectSum.IsInternal Z) (f : ∀ i : Fin t, Z i) :
    piInternalLinearEquiv hZ f = ∑ i : Fin t, (f i : E) := by
  have hsingle : f = ∑ i : Fin t, Pi.single i (f i) := (Finset.univ_sum_single f).symm
  conv_lhs => rw [hsingle]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change DirectSum.coeLinearMap Z
    ((DirectSum.linearEquivFunOnFintype F (Fin t) (fun j ↦ Z j)).symm (Pi.single i (f i))) = _
  rw [DirectSum.linearEquivFunOnFintype_symm_single]
  exact DirectSum.coeLinearMap_of Z i (f i)

/-- Image of a coordinate-product submodule `Submodule.pi Set.univ U` under
`piInternalLinearEquiv hZ` is the internal join `⨆ i, (U i).map (Z i).subtype`. -/
theorem map_piInternalLinearEquiv_pi {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] {t : ℕ} {Z : Fin t → Submodule F E} (hZ : DirectSum.IsInternal Z)
    (U : ∀ i : Fin t, Submodule F (Z i)) :
    (Submodule.pi Set.univ U).map (piInternalLinearEquiv hZ).toLinearMap =
      ⨆ i : Fin t, (U i).map (Z i).subtype := by
  refine le_antisymm ?_ (iSup_le fun i ↦ ?_)
  · rintro _ ⟨f, hf, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, piInternalLinearEquiv_apply]
    exact Submodule.sum_mem _ fun i _ ↦
      le_iSup (fun j ↦ (U j).map (Z j).subtype) i ⟨f i, hf i (Set.mem_univ i), rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    refine ⟨Pi.single i u, fun j _ ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hne
      · simpa using hu
      · simp [Pi.single_eq_of_ne hne]
    · rw [LinearEquiv.coe_toLinearMap, piInternalLinearEquiv_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isInternal_range_single {F : Type*} [DivisionRing F] {t : ℕ} (A : Fin t → Type*)
    [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)] :
    DirectSum.IsInternal (fun i : Fin t ↦ LinearMap.range (LinearMap.single F A i)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]; intro i; rw [disjoint_iff]
    refine le_bot_iff.mp fun x ⟨⟨a, ha⟩, hx2⟩ ↦ ?_; subst ha
    have hker : (⨆ j ≠ i, LinearMap.range (LinearMap.single F A j)) ≤
        LinearMap.ker (LinearMap.proj (R := F) (φ := A) i) :=
      iSup₂_le fun j hne _ ⟨b, hb⟩ ↦ by
        rw [LinearMap.mem_ker, ← hb, LinearMap.proj_apply, LinearMap.single_apply,
          Pi.single_eq_of_ne (Ne.symm hne)]
    have ha0 : a = 0 := by simpa [LinearMap.mem_ker] using hker hx2
    simp [ha0]
  · simp_rw [LinearMap.range_eq_map]; rw [Submodule.iSup_map_single, Submodule.pi_top]

/-- Transporting an external `piDirectSum` equivalence `M.IsEquiv (piDirectSum N)` into an internal
direct-sum decomposition `Z : Fin t → Submodule F E` with `DirectSum.IsInternal Z`, summand
equivalences `(M.restrict (Z i)).IsEquiv (N i)`, and canonical equality
`M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ)`. -/
theorem IsEquiv.exists_isInternal_restrict_piDirectSum {F E : Type*} [Field F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    {t : ℕ} {A : Fin t → Type*} [∀ i, AddCommGroup (A i)] [∀ i, Module F (A i)]
    [∀ i, FiniteDimensional F (A i)] {M : QMatroid F E} {N : ∀ i, QMatroid F (A i)}
    (h : M.IsEquiv (piDirectSum N)) :
    ∃ (Z : Fin t → Submodule F E) (hZ : DirectSum.IsInternal Z),
      (∀ i, (M.restrict (Z i)).IsEquiv (N i)) ∧
      M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ) := by
  obtain ⟨e0⟩ := h; let e : (piDirectSum N).Equiv M := e0.symm; let φ := e.toLinearEquiv
  let Z : Fin t → Submodule F E :=
    fun i ↦ (LinearMap.range (LinearMap.single F A i)).map φ.toLinearMap
  have hZ : DirectSum.IsInternal Z := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    have h0 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
      (isInternal_range_single (F := F) A)
    let oi : Submodule F (∀ i, A i) ≃o Submodule F E :=
      { toFun := Submodule.map φ.toLinearMap, invFun := Submodule.map φ.symm.toLinearMap
        left_inv := map_symm_map_eq_self φ, right_inv := map_map_symm_eq_self φ
        map_rel_iff' := Submodule.map_le_map_iff_of_injective φ.injective _ _ }
    refine ⟨(iSupIndep_map_orderIso_iff oi).mpr h0.1, ?_⟩
    change ⨆ i, oi (LinearMap.range (LinearMap.single F A i)) = ⊤
    rw [← map_iSup oi, h0.2]; exact map_top oi
  let f : ∀ i : Fin t, (N i).Equiv (M.restrict (Z i)) := fun i ↦
    (piDirectSumRestrictSingleEquiv N i).symm.trans (equivRestrictAux e _)
  have hf_val : ∀ (i : Fin t) (a : A i), ((f i).toLinearEquiv a : E) = φ (Pi.single i a) :=
    fun _ _ ↦ rfl
  let eqvCongr := piDirectSumCongrEquiv (M₁ := N) (M₂ := fun i ↦ M.restrict (Z i))
    (_root_.Equiv.refl (Fin t)) f
  let eqvComp : (piDirectSum (fun i ↦ M.restrict (Z i))).Equiv M := eqvCongr.symm.trans e
  have hlin : eqvComp.toLinearEquiv = piInternalLinearEquiv hZ := by
    apply LinearEquiv.ext; intro g
    rw [piInternalLinearEquiv_apply]
    change φ (eqvCongr.toLinearEquiv.symm g) = ∑ i : Fin t, (g i : E)
    have hsum : φ (eqvCongr.toLinearEquiv.symm g) =
        ∑ i : Fin t, φ (Pi.single i ((f i).toLinearEquiv.symm (g i))) := by
      conv_lhs => rw [← Finset.univ_sum_single (eqvCongr.toLinearEquiv.symm g)]
      rw [map_sum]; rfl
    rw [hsum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hf_val i ((f i).toLinearEquiv.symm (g i)), LinearEquiv.apply_symm_apply]
  exact ⟨Z, hZ, fun i ↦ ⟨(f i).symm⟩, by rw [← hlin, eqvComp.mapEquiv_eq]⟩

private lemma exists_isIrreducible_piDirectSum_aux {F : Type*} [Field F] :
    ∀ (n : ℕ) {E : Type u} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
      (M : QMatroid F E), Module.finrank F E = n →
      ∃ (t : ℕ) (Z : Fin t → Submodule F E) (hZ : DirectSum.IsInternal Z),
        (∀ i, (M.restrict (Z i)).IsIrreducible) ∧
        M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro E _ _ _ M hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · let Z : Fin 0 → Submodule F E := Fin.elim0
      have hZ : DirectSum.IsInternal Z := by
        rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
        refine ⟨by rw [iSupIndep_def]; intro i; exact Fin.elim0 i, ?_⟩
        have hbot : (⊤ : Submodule F E) = ⊥ := Submodule.finrank_eq_zero.mp (by rwa [finrank_top])
        rw [hbot]; exact iSup_eq_bot.mpr fun i ↦ Fin.elim0 i
      exact ⟨0, Z, hZ, fun i ↦ Fin.elim0 i, eq_of_finrank_zero_aux hn _ _⟩
    · by_cases hirr : M.IsIrreducible
      · let Z : Fin 1 → Submodule F E := fun _ ↦ ⊤
        have hZ : DirectSum.IsInternal Z := by
          rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
          exact ⟨by rw [iSupIndep_def]; intro i; simp [Fin.eq_zero i], eq_top_iff.mpr (le_iSup Z 0)⟩
        have htop_eqv : (M.restrict (⊤ : Submodule F E)).IsEquiv M := ⟨restrictTopEquiv M⟩
        let eqv1 : (piDirectSum (fun i : Fin 1 ↦ M.restrict (Z i))).Equiv M :=
          (piDirectSumFinOneEquiv _).trans (restrictTopEquiv M)
        have hlin : eqv1.toLinearEquiv = piInternalLinearEquiv hZ := by
          ext f; change (f 0 : E) = ∑ i : Fin 1, (f i : E); simp
        exact ⟨1, Z, hZ, fun _ ↦ (htop_eqv.isIrreducible_iff).mpr hirr,
          by rw [← hlin, eqv1.mapEquiv_eq]⟩
      · have hnt : Nontrivial E := (nontrivial_iff_finrank_pos_aux (F := F)).mpr (by omega)
        have hred : M.IsReducible := by_contra fun hnot ↦ hirr ⟨hnt, hnot⟩
        rcases hred with ⟨E₁, E₂, h1, h2, hcompl, hEq⟩
        have hdim1_pos := (nontrivial_iff_finrank_pos_aux (F := F) (E := E₁)).mp h1
        have hdim2_pos := (nontrivial_iff_finrank_pos_aux (F := F) (E := E₂)).mp h2
        have hsum := Submodule.finrank_sup_add_finrank_inf_eq E₁ E₂
        rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero, hn] at hsum
        obtain ⟨t₁, Z₁, hZ₁, hirr₁, hM₁⟩ :=
          ih (Module.finrank F E₁) (by omega) (M.restrict E₁) rfl
        obtain ⟨t₂, Z₂, hZ₂, hirr₂, hM₂⟩ :=
          ih (Module.finrank F E₂) (by omega) (M.restrict E₂) rfl
        let W : Fin (t₁ + t₂) → Submodule F E :=
          Fin.addCases (fun i ↦ (Z₁ i).map E₁.subtype) (fun j ↦ (Z₂ j).map E₂.subtype)
        have hW₁ : ∀ i : Fin t₁,
            ((M.restrict E₁).restrict (Z₁ i)).IsEquiv (M.restrict (W (Fin.castAdd t₂ i))) :=
          fun i ↦ by
            have hw : W (Fin.castAdd t₂ i) = (Z₁ i).map E₁.subtype := by simp [W]
            rw [hw]; exact ⟨restrictMapSubtypeEquiv M E₁ (Z₁ i)⟩
        have hW₂ : ∀ j : Fin t₂,
            ((M.restrict E₂).restrict (Z₂ j)).IsEquiv (M.restrict (W (Fin.natAdd t₁ j))) :=
          fun j ↦ by
            have hw : W (Fin.natAdd t₁ j) = (Z₂ j).map E₂.subtype := by simp [W]
            rw [hw]; exact ⟨restrictMapSubtypeEquiv M E₂ (Z₂ j)⟩
        have hM₁_eqv : (M.restrict E₁).IsEquiv
            (piDirectSum (fun i ↦ (M.restrict E₁).restrict (Z₁ i))) :=
          ⟨(hM₁ ▸ mapEquivEquiv _ (piInternalLinearEquiv hZ₁)).symm⟩
        have hM₂_eqv : (M.restrict E₂).IsEquiv
            (piDirectSum (fun j ↦ (M.restrict E₂).restrict (Z₂ j))) :=
          ⟨(hM₂ ▸ mapEquivEquiv _ (piInternalLinearEquiv hZ₂)).symm⟩
        have hEq₁ : (M.restrict E₁).IsEquiv
            (piDirectSum (fun i : Fin t₁ ↦ M.restrict (W (Fin.castAdd t₂ i)))) :=
          hM₁_eqv.trans (piDirectSum_congr_isEquiv (_root_.Equiv.refl (Fin t₁)) hW₁)
        have hEq₂ : (M.restrict E₂).IsEquiv
            (piDirectSum (fun j : Fin t₂ ↦ M.restrict (W (Fin.natAdd t₁ j)))) :=
          hM₂_eqv.trans (piDirectSum_congr_isEquiv (_root_.Equiv.refl (Fin t₂)) hW₂)
        have hEq_all : M.IsEquiv (piDirectSum (fun k : Fin (t₁ + t₂) ↦ M.restrict (W k))) :=
          hEq.trans ((hEq₁.directSum hEq₂).trans
            (piDirectSum_append_isEquiv (fun k : Fin (t₁ + t₂) ↦ M.restrict (W k))))
        obtain ⟨Z, hZ, hZ_eqv, hM_eq⟩ := hEq_all.exists_isInternal_restrict_piDirectSum
        have hW_irr : ∀ k : Fin (t₁ + t₂), (M.restrict (W k)).IsIrreducible := fun k ↦
          Fin.addCases (fun i ↦ ((hW₁ i).isIrreducible_iff).mp (hirr₁ i))
            (fun j ↦ ((hW₂ j).isIrreducible_iff).mp (hirr₂ j)) k
        exact ⟨t₁ + t₂, Z, hZ, fun k ↦ ((hZ_eqv k).isIrreducible_iff).mpr (hW_irr k), hM_eq⟩

/-- Existence of an internal irreducible direct-sum decomposition: every $q$-matroid `M` over a
field `F` admits a finite internal direct-sum decomposition `Z : Fin t → Submodule F E` whose
restrictions `M.restrict (Z i)` are all irreducible and whose canonical `piDirectSum` equals `M`. -/
theorem exists_isIrreducible_piDirectSum {F : Type*} [Field F] {E : Type u}
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] (M : QMatroid F E) :
    ∃ (t : ℕ) (Z : Fin t → Submodule F E) (hZ : DirectSum.IsInternal Z),
      (∀ i, (M.restrict (Z i)).IsIrreducible) ∧
      M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ) :=
  exists_isIrreducible_piDirectSum_aux (Module.finrank F E) M rfl

/-- Existential irreducible decomposition up to linear equivalence. -/
theorem exists_isIrreducible_decomp {F : Type*} [Field F] {E : Type u}
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] (M : QMatroid F E) :
    ∃ (t : ℕ) (Z : Fin t → Submodule F E),
      (∀ i, (M.restrict (Z i)).IsIrreducible) ∧
      M.IsEquiv (piDirectSum (fun i ↦ M.restrict (Z i))) := by
  obtain ⟨t, Z, hZ, hirr, hM⟩ := exists_isIrreducible_piDirectSum M
  exact ⟨t, Z, hirr, ⟨(hM ▸ mapEquivEquiv _ (piInternalLinearEquiv hZ)).symm⟩⟩

end InternalAndExistence

/-! ### 4. Uniqueness of Irreducible Decomposition -/

section Uniqueness

/-- Every $q$-matroid on a `1`-dimensional ground space is either trivial or free. -/
theorem eq_trivial_or_free_of_finrank_eq_one {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E} (hdim : Module.finrank F E = 1) :
    M = trivial F E ∨ M = free F E := by
  have hrk := M.rank_le_finrank; rw [hdim] at hrk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hrk with h0 | h1
  · exact Or.inl (ext_rk fun V ↦ by rw [trivial_rk_apply]; have := M.rk_le_rank V; omega)
  · refine Or.inr (ext_rk fun V ↦ ?_)
    rw [free_rk_apply]; have hle := Submodule.finrank_le V; rw [hdim] at hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hV0 | hV1
    · rw [Submodule.finrank_eq_zero.mp hV0, rk_bot, finrank_bot]
    · rw [Submodule.eq_top_of_finrank_eq (hV1.trans hdim.symm), rk_top, h1, finrank_top, hdim]

/-- No `1`-dimensional $q$-matroid over a field is full. -/
theorem not_isFull_of_finrank_eq_one {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E} (hdim : Module.finrank F E = 1) :
    ¬ M.IsFull := by
  intro hfull
  have htop_ne : (⊤ : Submodule F E) ≠ ⊥ := fun h ↦ by
    have := congrArg (fun S : Submodule F E ↦ Module.finrank F S) h
    rw [finrank_top, finrank_bot, hdim] at this; omega
  rcases eq_trivial_or_free_of_finrank_eq_one (M := M) hdim with rfl | rfl
  · exact htop_ne ((eq_top_iff.mpr fun x _ ↦ by simp [mem_closure_iff]).symm.trans
      hfull.closure_bot)
  · exact htop_ne (hfull.cyc_top.symm.trans
      (((free F E).isIndep_iff_cyc_eq_bot ⊤).mp (free_isIndep ⊤)))

private lemma one_lt_finrank_of_isFull_of_nontrivial {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E} (hfull : M.IsFull) [Nontrivial E] :
    1 < Module.finrank F E := by
  have hpos := (nontrivial_iff_finrank_pos_aux (F := F) (E := E)).mp inferInstance
  by_contra hle; exact not_isFull_of_finrank_eq_one (M := M) (by omega) hfull

private lemma isFull_internal_summands {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} (hfull : M.IsFull)
    {t : ℕ} {Z : Fin t → Submodule F E} (hZ : DirectSum.IsInternal Z)
    (hM : M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ)) :
    (∀ i, (M.restrict (Z i)).IsFull) ∧ (∀ i, M.IsCyclicFlat (Z i)) := by
  let M_Z := piDirectSum (fun i ↦ M.restrict (Z i))
  let e_Z : M_Z.Equiv M :=
    { toLinearEquiv := piInternalLinearEquiv hZ
      map_rk' := fun V ↦ by rw [hM]; exact mapEquiv_rk_map M_Z (piInternalLinearEquiv hZ) V }
  have hfull_Z : ∀ i, (M.restrict (Z i)).IsFull :=
    (piDirectSum_isFull_iff _).mp ((e_Z.map_isFull_iff).mp hfull)
  refine ⟨hfull_Z, fun i ↦ ?_⟩
  let U : ∀ k : Fin t, Submodule F (Z k) := fun k ↦ if k = i then ⊤ else ⊥
  have hU_cf : M_Z.IsCyclicFlat (Submodule.pi Set.univ U) :=
    piDirectSum_isCyclicFlat_pi _ fun k ↦ by
      by_cases hk : k = i <;>
        simp [U, hk, (hfull_Z k).isCyclicFlat_top, (hfull_Z k).isCyclicFlat_bot]
  have hmap : (Submodule.pi Set.univ U).map (piInternalLinearEquiv hZ).toLinearMap = Z i := by
    rw [map_piInternalLinearEquiv_pi]
    refine le_antisymm (iSup_le fun k ↦ ?_) ?_
    · by_cases hk : k = i
      · subst hk; simp [U]
      · simp [U, hk]
    · calc Z i = (U i).map (Z i).subtype := by simp [U]
        _ ≤ ⨆ k, (U k).map (Z k).subtype := le_iSup (fun k ↦ (U k).map (Z k).subtype) i
  have hcf := (e_Z.map_isCyclicFlat_iff (Submodule.pi Set.univ U)).mpr hU_cf
  rwa [show e_Z.toLinearEquiv = piInternalLinearEquiv hZ from rfl, hmap] at hcf

private lemma iSup_le_iSup_iff_of_isInternal {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] {t : ℕ} {Z : Fin t → Submodule F E} (hZ : DirectSum.IsInternal Z)
    {W V : Fin t → Submodule F E} (hW : ∀ i, W i ≤ Z i) (hV : ∀ i, V i ≤ Z i) :
    (⨆ i, W i ≤ ⨆ i, V i) ↔ ∀ i, W i ≤ V i := by
  let U_W : ∀ i, Submodule F (Z i) := fun i ↦ (W i).comap (Z i).subtype
  let U_V : ∀ i, Submodule F (Z i) := fun i ↦ (V i).comap (Z i).subtype
  have hUW : ∀ i, (U_W i).map (Z i).subtype = W i :=
    fun i ↦ by rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hW i)]
  have hUV : ∀ i, (U_V i).map (Z i).subtype = V i :=
    fun i ↦ by rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hV i)]
  have hmapW : (Submodule.pi Set.univ U_W).map (piInternalLinearEquiv hZ).toLinearMap =
      ⨆ i, W i := by rw [map_piInternalLinearEquiv_pi]; simp_rw [hUW]
  have hmapV : (Submodule.pi Set.univ U_V).map (piInternalLinearEquiv hZ).toLinearMap =
      ⨆ i, V i := by rw [map_piInternalLinearEquiv_pi]; simp_rw [hUV]
  rw [← hmapW, ← hmapV,
    Submodule.map_le_map_iff_of_injective (piInternalLinearEquiv hZ).injective,
    pi_univ_le_pi_univ_iff]
  refine forall_congr' fun i ↦ ?_
  rw [← Submodule.map_le_map_iff_of_injective (Z i).injective_subtype, hUW i, hUV i]

private lemma isCyclicFlat_iff_of_isInternal_full {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E} (hfull : M.IsFull)
    {t : ℕ} {Z : Fin t → Submodule F E} (hZ : DirectSum.IsInternal Z)
    (hM : M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ))
    (W : Submodule F E) :
    M.IsCyclicFlat W ↔
      ∃ V : Fin t → Submodule F E, (∀ i, V i ≤ Z i ∧ M.IsCyclicFlat (V i)) ∧ W = ⨆ i, V i := by
  have hZ_cf := (isFull_internal_summands hfull hZ hM).2
  let M_Z := piDirectSum (fun i ↦ M.restrict (Z i))
  let e_Z : M_Z.Equiv M :=
    { toLinearEquiv := piInternalLinearEquiv hZ
      map_rk' := fun V ↦ by rw [hM]; exact mapEquiv_rk_map M_Z (piInternalLinearEquiv hZ) V }
  conv_lhs => rw [← map_map_symm_eq_self e_Z.toLinearEquiv W]
  rw [e_Z.map_isCyclicFlat_iff, piDirectSum_isCyclicFlat_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨U, hU, hWeq⟩
    have hW' : W = ⨆ i, (U i).map (Z i).subtype := by
      have hm := congrArg (Submodule.map e_Z.toLinearEquiv.toLinearMap) hWeq
      rwa [map_map_symm_eq_self, show e_Z.toLinearEquiv = piInternalLinearEquiv hZ from rfl,
        map_piInternalLinearEquiv_pi] at hm
    exact ⟨fun i ↦ (U i).map (Z i).subtype,
      fun i ↦ ⟨Submodule.map_subtype_le (Z i) (U i),
        (restrict_isCyclicFlat_iff (hZ_cf i) (U i)).mp (hU i)⟩, hW'⟩
  · rintro ⟨V, hV, hW⟩
    let U : ∀ i, Submodule F (Z i) := fun i ↦ (V i).comap (Z i).subtype
    have hUmap : ∀ i, (U i).map (Z i).subtype = V i :=
      fun i ↦ by rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hV i).1]
    refine ⟨U, fun i ↦ (restrict_isCyclicFlat_comap_iff (hZ_cf i) (hV i).1).mpr (hV i).2,
      Submodule.map_injective_of_injective e_Z.toLinearEquiv.injective ?_⟩
    rw [map_map_symm_eq_self, show e_Z.toLinearEquiv = piInternalLinearEquiv hZ from rfl,
      map_piInternalLinearEquiv_pi]; simp_rw [hUmap]; exact hW

private lemma rk_iSup_eq_sum_of_isInternal {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E}
    {t : ℕ} {Z : Fin t → Submodule F E} (hZ : DirectSum.IsInternal Z)
    (hM : M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ))
    {V : Fin t → Submodule F E} (hV : ∀ i, V i ≤ Z i) :
    M.rk (⨆ i, V i) = ∑ i : Fin t, M.rk (V i) := by
  let U : ∀ i, Submodule F (Z i) := fun i ↦ (V i).comap (Z i).subtype
  have hUmap : ∀ i, (U i).map (Z i).subtype = V i :=
    fun i ↦ by rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hV i)]
  have hmap : (Submodule.pi Set.univ U).map (piInternalLinearEquiv hZ).toLinearMap = ⨆ i, V i := by
    rw [map_piInternalLinearEquiv_pi]; simp_rw [hUmap]
  conv_lhs => rw [← hmap, hM]
  rw [mapEquiv_rk_map, piDirectSum_rk_pi]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [restrict_rk_apply, hUmap i]

private lemma exists_le_of_isInternal_of_isIrreducible {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E} (hfull : M.IsFull)
    {t : ℕ} {Z : Fin t → Submodule F E} (hZ : DirectSum.IsInternal Z)
    (hM : M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ))
    {Z₀ : Submodule F E} (hZ₀_cf : M.IsCyclicFlat Z₀)
    (hZ₀_irr : (M.restrict Z₀).IsIrreducible) (hZ₀_full : (M.restrict Z₀).IsFull) :
    ∃ i : Fin t, Z₀ ≤ Z i := by
  obtain ⟨V, hV, hZ₀_eq⟩ := (isCyclicFlat_iff_of_isInternal_full hfull hZ hM Z₀).mp hZ₀_cf
  have hZ₀_ne : Z₀ ≠ ⊥ := (nontrivial_iff_ne_bot_aux Z₀).mp hZ₀_irr.nontrivial
  have : Nontrivial Z₀ := hZ₀_irr.nontrivial
  have hdim_Z₀ : 1 < Module.finrank F Z₀ := one_lt_finrank_of_isFull_of_nontrivial hZ₀_full
  have hat_most_one : ∀ i₁ i₂ : Fin t, V i₁ ≠ ⊥ → V i₂ ≠ ⊥ → i₁ = i₂ := by
    intro i₁ i₂ hi₁ hi₂; by_contra hne
    let A : Submodule F E := V i₁
    let B : Submodule F E := ⨆ i : Fin t, if i ≠ i₁ then V i else ⊥
    have hAB_sup : A ⊔ B = Z₀ := (sup_iSup_ite_ne V i₁).trans hZ₀_eq.symm
    have hA_le : A ≤ Z₀ := hAB_sup ▸ le_sup_left
    have hB_le : B ≤ Z₀ := hAB_sup ▸ le_sup_right
    let A' : Submodule F Z₀ := A.comap Z₀.subtype
    let B' : Submodule F Z₀ := B.comap Z₀.subtype
    have hA'map : A'.map Z₀.subtype = A := by rw [map_comap_subtype, inf_eq_right.mpr hA_le]
    have hB'map : B'.map Z₀.subtype = B := by rw [map_comap_subtype, inf_eq_right.mpr hB_le]
    have hA'_ne : A' ≠ ⊥ := fun h ↦ hi₁ (by change A = ⊥; rw [← hA'map, h, Submodule.map_bot])
    have hB_ne : B ≠ ⊥ := fun h ↦ hi₂ (eq_bot_iff.mpr <| by
      calc V i₂ = (if i₂ ≠ i₁ then V i₂ else ⊥) := by simp [Ne.symm hne]
        _ ≤ B := le_iSup (fun i ↦ if i ≠ i₁ then V i else ⊥) i₂
        _ = ⊥ := h)
    have hB'_ne : B' ≠ ⊥ := fun h ↦ hB_ne (by rw [← hB'map, h, Submodule.map_bot])
    have hB_cf : M.IsCyclicFlat B := (isCyclicFlat_iff_of_isInternal_full hfull hZ hM B).mpr
      ⟨fun i ↦ if i ≠ i₁ then V i else ⊥, fun i ↦ by
        dsimp only; split_ifs <;> [exact hV i; exact ⟨bot_le, hfull.isCyclicFlat_bot⟩], rfl⟩
    have hAB_inf : A ⊓ B = ⊥ := by
      have hdisj : Disjoint (Z i₁) (⨆ k ≠ i₁, Z k) := (iSupIndep_def.mp hZ.submodule_iSupIndep) i₁
      have hB_le_Z : B ≤ ⨆ k ≠ i₁, Z k := iSup_le fun k ↦ by
        split_ifs with hk
        · exact (hV k).1.trans (le_iSup₂ (f := fun k (_ : k ≠ i₁) ↦ Z k) k hk)
        · exact bot_le
      exact disjoint_iff.mp (hdisj.mono (hV i₁).1 hB_le_Z)
    have hcompl : IsCompl A' B' := IsCompl.of_eq
      (by rw [← Submodule.comap_inf, hAB_inf, Submodule.comap_bot, Submodule.ker_subtype])
      (Submodule.map_injective_of_injective Z₀.injective_subtype
        (by rw [Submodule.map_sup, hA'map, hB'map, hAB_sup, Submodule.map_top,
          Submodule.range_subtype]))
    have hrk : (M.restrict Z₀).rk A' + (M.restrict Z₀).rk B' = (M.restrict Z₀).rank := by
      rw [restrict_rk_apply, restrict_rk_apply, restrict_rank, hA'map, hB'map,
        rk_iSup_eq_sum_of_isInternal hZ hM (V := fun i ↦ if i ≠ i₁ then V i else ⊥)
          (fun i ↦ by split_ifs <;> [exact (hV i).1; exact bot_le]),
        hZ₀_eq, rk_iSup_eq_sum_of_isInternal hZ hM (fun i ↦ (hV i).1)]
      have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ M.rk (V i)) (Finset.mem_univ i₁)
      rw [← hsplit]; congr 1
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ M.rk (if i ≠ i₁ then V i else ⊥))
        (Finset.mem_univ i₁)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, rk_bot, zero_add]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [(Finset.mem_erase.mp hi).1]
    have hcf_iff : ∀ U : Submodule F Z₀, (M.restrict Z₀).IsCyclicFlat U ↔
        ∃ Y₁ Y₂ : Submodule F Z₀,
          Y₁ ≤ A' ∧ (M.restrict Z₀).IsCyclicFlat Y₁ ∧
          Y₂ ≤ B' ∧ (M.restrict Z₀).IsCyclicFlat Y₂ ∧ U = Y₁ ⊔ Y₂ := by
      intro U; refine ⟨fun hU ↦ ?_, fun ⟨Y₁, Y₂, hY₁A, hY₁cf, hY₂B, hY₂cf, hUeq⟩ ↦ ?_⟩
      · obtain ⟨W, hW, hX_eq⟩ := (isCyclicFlat_iff_of_isInternal_full hfull hZ hM _).mp
          ((restrict_isCyclicFlat_iff hZ₀_cf U).mp hU)
        have hW_le_V : ∀ i, W i ≤ V i :=
          (iSup_le_iSup_iff_of_isInternal hZ (fun i ↦ (hW i).1) (fun i ↦ (hV i).1)).mp
            (hX_eq ▸ hZ₀_eq ▸ Submodule.map_subtype_le Z₀ U)
        let X₁ := W i₁; let X₂ := ⨆ i : Fin t, if i ≠ i₁ then W i else ⊥
        have hX₁_le_A : X₁ ≤ A := hW_le_V i₁
        have hX₂_le_B : X₂ ≤ B := iSup_mono fun i ↦ by split_ifs <;> [exact hW_le_V i; exact le_rfl]
        have hX₂_cf : M.IsCyclicFlat X₂ :=
          (isCyclicFlat_iff_of_isInternal_full hfull hZ hM X₂).mpr
            ⟨fun i ↦ if i ≠ i₁ then W i else ⊥, fun i ↦ by
              dsimp only; split_ifs <;> [exact hW i; exact ⟨bot_le, hfull.isCyclicFlat_bot⟩], rfl⟩
        have hX_sup : X₁ ⊔ X₂ = U.map Z₀.subtype := (sup_iSup_ite_ne W i₁).trans hX_eq.symm
        let Y₁ := X₁.comap Z₀.subtype; let Y₂ := X₂.comap Z₀.subtype
        have hY₁map : Y₁.map Z₀.subtype = X₁ := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hX₁_le_A.trans hA_le)]
        have hY₂map : Y₂.map Z₀.subtype = X₂ := by
          rw [Submodule.map_comap_subtype, inf_eq_right.mpr (hX₂_le_B.trans hB_le)]
        exact ⟨Y₁, Y₂, Submodule.comap_mono hX₁_le_A,
          (restrict_isCyclicFlat_comap_iff hZ₀_cf (hX₁_le_A.trans hA_le)).mpr (hW i₁).2,
          Submodule.comap_mono hX₂_le_B,
          (restrict_isCyclicFlat_comap_iff hZ₀_cf (hX₂_le_B.trans hB_le)).mpr hX₂_cf,
          Submodule.map_injective_of_injective Z₀.injective_subtype
            (by rw [Submodule.map_sup, hY₁map, hY₂map, hX_sup])⟩
      · subst hUeq; rw [restrict_isCyclicFlat_iff hZ₀_cf, Submodule.map_sup]
        let X₁ := Y₁.map Z₀.subtype; let X₂ := Y₂.map Z₀.subtype
        have hX₁_cf := (restrict_isCyclicFlat_iff hZ₀_cf Y₁).mp hY₁cf
        have hX₂_cf := (restrict_isCyclicFlat_iff hZ₀_cf Y₂).mp hY₂cf
        have hX₁_le : X₁ ≤ A := by
          simpa only [hA'map] using Submodule.map_mono (f := Z₀.subtype) hY₁A
        have hX₂_le : X₂ ≤ B := by
          simpa only [hB'map] using Submodule.map_mono (f := Z₀.subtype) hY₂B
        obtain ⟨W, hW, hX₂_eq⟩ := (isCyclicFlat_iff_of_isInternal_full hfull hZ hM X₂).mp hX₂_cf
        have hW_i₁ : W i₁ = ⊥ := eq_bot_iff.mpr <| by
          have hle := (iSup_le_iSup_iff_of_isInternal hZ (fun i ↦ (hW i).1)
            (fun i ↦ by split_ifs <;> [exact (hV i).1; exact bot_le])).mp
            (hX₂_eq ▸ hX₂_le) i₁
          simpa using hle
        let W' : Fin t → Submodule F E := fun i ↦ if i = i₁ then X₁ else W i
        refine (isCyclicFlat_iff_of_isInternal_full hfull hZ hM (X₁ ⊔ X₂)).mpr
          ⟨W', fun i ↦ ?_, ?_⟩
        · dsimp only [W']; split_ifs with hi
          · rw [hi]; exact ⟨hX₁_le.trans (hV i₁).1, hX₁_cf⟩
          · exact hW i
        · have hW'_eq : X₁ ⊔ (⨆ i : Fin t, if i ≠ i₁ then W' i else ⊥) = ⨆ i, W' i := by
            have h := sup_iSup_ite_ne W' i₁; simpa [W'] using h
          rw [← hW'_eq, hX₂_eq]; congr 1
          have hW_eq : W i₁ ⊔ (⨆ i : Fin t, if i ≠ i₁ then W i else ⊥) = ⨆ i, W i :=
            sup_iSup_ite_ne W i₁
          rw [← hW_eq, hW_i₁, bot_sup_eq]
          exact iSup_congr fun i ↦ by by_cases hi : i = i₁ <;> simp [W', hi]
    exact ((isIrreducible_iff_isFull_and_not_exists_splitting hdim_Z₀).mp hZ₀_irr).2
      ⟨A', B', hA'_ne, hB'_ne,
        (restrict_isCyclicFlat_comap_iff hZ₀_cf hA_le).mpr (hV i₁).2,
        (restrict_isCyclicFlat_comap_iff hZ₀_cf hB_le).mpr hB_cf, hcompl, hrk, hcf_iff⟩
  have hex : ∃ i : Fin t, V i ≠ ⊥ := by
    by_contra hnot; push Not at hnot
    exact hZ₀_ne (hZ₀_eq.trans (iSup_eq_bot.mpr hnot))
  obtain ⟨i₀, hi₀⟩ := hex
  refine ⟨i₀, hZ₀_eq ▸ iSup_le fun i ↦ ?_⟩
  by_cases hi : i = i₀
  · rw [hi]; exact (hV i₀).1
  · have hbot : V i = ⊥ := by_contra fun hne ↦ hi (hat_most_one i i₀ hne hi₀)
    rw [hbot]; exact bot_le

/-- Internal uniqueness of irreducible direct-sum decompositions for full $q$-matroids:
any two internal direct-sum decompositions of a full $q$-matroid `M` into irreducible summands
have identical summands up to a bijection `e : Fin t ≃ Fin s`. -/
theorem unique_isIrreducible_internal_of_isFull {F E : Type*} [Field F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] {M : QMatroid F E} (hfull : M.IsFull)
    {t s : ℕ} {Z : Fin t → Submodule F E} {Z' : Fin s → Submodule F E}
    (hZ : DirectSum.IsInternal Z) (hZ' : DirectSum.IsInternal Z')
    (hM : M = (piDirectSum (fun i ↦ M.restrict (Z i))).mapEquiv (piInternalLinearEquiv hZ))
    (hM' : M = (piDirectSum (fun j ↦ M.restrict (Z' j))).mapEquiv (piInternalLinearEquiv hZ'))
    (hirr : ∀ i, (M.restrict (Z i)).IsIrreducible)
    (hirr' : ∀ j, (M.restrict (Z' j)).IsIrreducible) :
    ∃ e : Fin t ≃ Fin s, ∀ i, Z i = Z' (e i) := by
  classical
  have hZ_ne : ∀ i, Z i ≠ ⊥ := fun i ↦ (nontrivial_iff_ne_bot_aux (Z i)).mp (hirr i).nontrivial
  have hZ'_ne : ∀ j, Z' j ≠ ⊥ := fun j ↦ (nontrivial_iff_ne_bot_aux (Z' j)).mp (hirr' j).nontrivial
  have hmatch : ∀ {a b : ℕ} {A : Fin a → Submodule F E} {B : Fin b → Submodule F E}
      (hA : DirectSum.IsInternal A) (hB : DirectSum.IsInternal B),
      M = (piDirectSum (fun i ↦ M.restrict (A i))).mapEquiv (piInternalLinearEquiv hA) →
      M = (piDirectSum (fun j ↦ M.restrict (B j))).mapEquiv (piInternalLinearEquiv hB) →
      (∀ i, (M.restrict (A i)).IsIrreducible) → (∀ j, (M.restrict (B j)).IsIrreducible) →
      ∀ i : Fin a, ∃ j : Fin b, A i = B j := fun {a b A B} hA hB hMA hMB hirrA hirrB i ↦ by
    obtain ⟨hA_full, hA_cf⟩ := isFull_internal_summands hfull hA hMA
    obtain ⟨hB_full, hB_cf⟩ := isFull_internal_summands hfull hB hMB
    obtain ⟨j, hij⟩ := exists_le_of_isInternal_of_isIrreducible hfull hB hMB
      (hA_cf i) (hirrA i) (hA_full i)
    obtain ⟨i', hji'⟩ := exists_le_of_isInternal_of_isIrreducible hfull hA hMA
      (hB_cf j) (hirrB j) (hB_full j)
    have hii' : i = i' := by
      by_contra hne
      have hdisj := hA.submodule_iSupIndep.pairwiseDisjoint hne
      have hne_bot : A i ≠ ⊥ := (nontrivial_iff_ne_bot_aux (A i)).mp (hirrA i).nontrivial
      exact hne_bot (eq_bot_iff.mpr (disjoint_iff.mp hdisj ▸ le_inf le_rfl (hij.trans hji')))
    subst hii'; exact ⟨j, le_antisymm hij hji'⟩
  have hfwd := hmatch hZ hZ' hM hM' hirr hirr'
  have hbwd := hmatch hZ' hZ hM' hM hirr' hirr
  let f : Fin t → Fin s := fun i ↦ Classical.choose (hfwd i)
  have hf : ∀ i, Z i = Z' (f i) := fun i ↦ Classical.choose_spec (hfwd i)
  let g : Fin s → Fin t := fun j ↦ Classical.choose (hbwd j)
  have hg : ∀ j, Z' j = Z (g j) := fun j ↦ Classical.choose_spec (hbwd j)
  have hgf : Function.LeftInverse g f := fun i ↦ by
    by_contra hne
    have hdisj := hZ.submodule_iSupIndep.pairwiseDisjoint (Ne.symm hne)
    exact hZ_ne i
      (eq_bot_iff.mpr (disjoint_iff.mp hdisj ▸ le_inf le_rfl ((hf i).trans (hg (f i))).le))
  have hfg : Function.RightInverse g f := fun j ↦ by
    by_contra hne
    have hdisj := hZ'.submodule_iSupIndep.pairwiseDisjoint (Ne.symm hne)
    exact hZ'_ne j
      (eq_bot_iff.mpr (disjoint_iff.mp hdisj ▸ le_inf le_rfl ((hg j).trans (hf (g j))).le))
  exact ⟨⟨f, g, hgf, hfg⟩, hf⟩

private lemma isEquiv_trivial_of_finrank_eq_one {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (hdim : Module.finrank F E = 1) :
    (trivial F E).IsEquiv (trivial F F) :=
  let e : E ≃ₗ[F] F :=
    (Module.finBasisOfFinrankEq F E hdim).equivFun.trans (LinearEquiv.funUnique (Fin 1) F F)
  ⟨{ toLinearEquiv := e, map_rk' := fun _ ↦ by simp }⟩

private lemma isEquiv_free_of_finrank_eq_one {F E : Type*} [DivisionRing F] [AddCommGroup E]
    [Module F E] [FiniteDimensional F E] (hdim : Module.finrank F E = 1) :
    (free F E).IsEquiv (free F F) :=
  let e : E ≃ₗ[F] F :=
    (Module.finBasisOfFinrankEq F E hdim).equivFun.trans (LinearEquiv.funUnique (Fin 1) F F)
  ⟨{ toLinearEquiv := e
     map_rk' := fun V ↦ by
       rw [free_rk_apply, free_rk_apply,
         (Submodule.equivMapOfInjective e.toLinearMap e.injective V).finrank_eq] }⟩

private lemma irreducible_trichotomy {F E : Type*} [Field F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {M : QMatroid F E} (hirr : M.IsIrreducible) :
    (¬ M.IsFull ∧ M.rank = 0 ∧ M.IsEquiv (trivial F F)) ∨
      (¬ M.IsFull ∧ M.rank = 1 ∧ M.IsEquiv (free F F)) ∨
      M.IsFull := by
  have hpos := (nontrivial_iff_finrank_pos_aux (F := F) (E := E)).mp hirr.nontrivial
  by_cases hdim1 : Module.finrank F E = 1
  · have hnotfull := not_isFull_of_finrank_eq_one (M := M) hdim1
    rcases eq_trivial_or_free_of_finrank_eq_one (M := M) hdim1 with rfl | rfl
    · exact Or.inl ⟨hnotfull, trivial_rank, isEquiv_trivial_of_finrank_eq_one hdim1⟩
    · exact Or.inr (Or.inl ⟨hnotfull, by rw [free_rank, hdim1],
        isEquiv_free_of_finrank_eq_one hdim1⟩)
  · exact Or.inr (Or.inr
      ((isIrreducible_iff_isFull_and_not_exists_splitting (M := M) (by omega)).mp hirr).1)

universe u in
private lemma exists_split_three_of_isIrreducible {F : Type*} [Field F] {t : ℕ}
    {E : Fin t → Type u} [∀ i, AddCommGroup (E i)] [∀ i, Module F (E i)]
    [∀ i, FiniteDimensional F (E i)] {M : ∀ i, QMatroid F (E i)}
    (hirr : ∀ i, (M i).IsIrreducible) :
    ∃ (a b c : ℕ) (σ : Fin ((a + b) + c) ≃ Fin t),
      (∀ k : Fin a, (M (σ (Fin.castAdd c (Fin.castAdd b k)))).IsEquiv (trivial F F)) ∧
      (∀ k : Fin b, (M (σ (Fin.castAdd c (Fin.natAdd a k)))).IsEquiv (free F F)) ∧
      (∀ k : Fin c, (M (σ (Fin.natAdd (a + b) k))).IsFull) ∧
      (piDirectSum M).IsEquiv
        (((trivial F (Fin a → F)).directSum (free F (Fin b → F))).directSum
          (piDirectSum (fun k : Fin c ↦ M (σ (Fin.natAdd (a + b) k))))) := by
  classical
  let pT : Fin t → Prop := fun i ↦ ¬ (M i).IsFull ∧ (M i).rank = 0
  let pF : Fin t → Prop := fun i ↦ ¬ (M i).IsFull ∧ (M i).rank = 1
  let pU : Fin t → Prop := fun i ↦ (M i).IsFull
  let a := Fintype.card {i : Fin t // pT i}
  let b := Fintype.card {i : Fin t // pF i}
  let c := Fintype.card {i : Fin t // pU i}
  let eT : {i : Fin t // pT i} ≃ Fin a := Fintype.equivFin _
  let eF : {i : Fin t // pF i} ≃ Fin b := Fintype.equivFin _
  let eU : {i : Fin t // pU i} ≃ Fin c := Fintype.equivFin _
  have hpart : ∀ i : Fin t, pT i ∨ pF i ∨ pU i := fun i ↦ by
    rcases irreducible_trichotomy (hirr i) with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | h3
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr h3)
  let sumEquiv : ({i : Fin t // pT i} ⊕ {i : Fin t // pF i}) ⊕ {i : Fin t // pU i} ≃ Fin t :=
    { toFun := fun x ↦ match x with
        | Sum.inl (Sum.inl i) => i.val
        | Sum.inl (Sum.inr i) => i.val
        | Sum.inr i => i.val
      invFun := fun i ↦
        if h1 : pT i then Sum.inl (Sum.inl ⟨i, h1⟩)
        else if h2 : pF i then Sum.inl (Sum.inr ⟨i, h2⟩)
        else Sum.inr ⟨i, (hpart i).resolve_left h1 |>.resolve_left h2⟩
      left_inv := fun x ↦ by
        rcases x with (⟨i, hi⟩ | ⟨i, hi⟩) | ⟨i, hi⟩
        · simp [hi]
        · have hnot : ¬ pT i := fun h ↦ by have := h.2; have := hi.2; omega
          simp [hnot, hi]
        · have hnot1 : ¬ pT i := fun h ↦ h.1 hi
          have hnot2 : ¬ pF i := fun h ↦ h.1 hi
          simp [hnot1, hnot2]
      right_inv := fun i ↦ by
        by_cases h1 : pT i
        · simp [h1]
        · by_cases h2 : pF i <;> simp [h1, h2] }
  let σ : Fin ((a + b) + c) ≃ Fin t :=
    finSumFinEquiv.symm.trans
      ((Equiv.sumCongr (finSumFinEquiv.symm.trans (Equiv.sumCongr eT.symm eF.symm))
        eU.symm).trans sumEquiv)
  have hσ_T : ∀ k : Fin a, pT (σ (Fin.castAdd c (Fin.castAdd b k))) := fun k ↦ by
    have hval : σ (Fin.castAdd c (Fin.castAdd b k)) = (eT.symm k).val := by
      simp only [σ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl]; rfl
    rw [hval]; exact (eT.symm k).property
  have hσ_F : ∀ k : Fin b, pF (σ (Fin.castAdd c (Fin.natAdd a k))) := fun k ↦ by
    have hval : σ (Fin.castAdd c (Fin.natAdd a k)) = (eF.symm k).val := by
      simp only [σ, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr]; rfl
    rw [hval]; exact (eF.symm k).property
  have hσ_U : ∀ k : Fin c, pU (σ (Fin.natAdd (a + b) k)) := fun k ↦ by
    have hval : σ (Fin.natAdd (a + b) k) = (eU.symm k).val := by
      simp only [σ, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
        Sum.map_inr]; rfl
    rw [hval]; exact (eU.symm k).property
  have hT_eqv : ∀ k : Fin a, (M (σ (Fin.castAdd c (Fin.castAdd b k)))).IsEquiv (trivial F F) :=
    fun k ↦ by
      have hk := hσ_T k
      rcases irreducible_trichotomy (hirr (σ (Fin.castAdd c (Fin.castAdd b k)))) with
        ⟨_, _, h⟩ | ⟨_, h1, _⟩ | hfull
      · exact h
      · exact absurd (hk.2.symm.trans h1) (by decide)
      · exact absurd hfull hk.1
  have hF_eqv : ∀ k : Fin b, (M (σ (Fin.castAdd c (Fin.natAdd a k)))).IsEquiv (free F F) :=
    fun k ↦ by
      have hk := hσ_F k
      rcases irreducible_trichotomy (hirr (σ (Fin.castAdd c (Fin.natAdd a k)))) with
        ⟨_, h0, _⟩ | ⟨_, _, h⟩ | hfull
      · exact absurd (hk.2.symm.trans h0) (by decide)
      · exact h
      · exact absurd hfull hk.1
  let M' : ∀ x : Fin ((a + b) + c), QMatroid F (E (σ x)) := fun x ↦ M (σ x)
  have h1 : (piDirectSum M).IsEquiv (piDirectSum M') :=
    (piDirectSum_congr_isEquiv σ (fun x ↦ isEquiv_refl (M (σ x)))).symm
  have h2 := (piDirectSum_append_isEquiv M').symm
  have h3 := (piDirectSum_append_isEquiv (fun y : Fin (a + b) ↦ M' (Fin.castAdd c y))).symm
  have hT_all : (piDirectSum (fun k : Fin a ↦ M' (Fin.castAdd c (Fin.castAdd b k)))).IsEquiv
      (trivial F (Fin a → F)) :=
    (piDirectSum_congr_isEquiv (_root_.Equiv.refl (Fin a)) hT_eqv).trans
      (piDirectSum_trivial_isEquiv a)
  have hF_all : (piDirectSum (fun k : Fin b ↦ M' (Fin.castAdd c (Fin.natAdd a k)))).IsEquiv
      (free F (Fin b → F)) :=
    (piDirectSum_congr_isEquiv (_root_.Equiv.refl (Fin b)) hF_eqv).trans
      (piDirectSum_free_isEquiv b)
  exact ⟨a, b, c, σ, hT_eqv, hF_eqv, hσ_U,
    h1.trans (h2.trans ((h3.trans (hT_all.directSum hF_all)).directSum (isEquiv_refl _)))⟩

universe u₁ u₂ in
/-- Uniqueness of irreducible direct-sum decompositions: if two finite families of irreducible
$q$-matroids (with ground spaces in arbitrary universes `u₁`, `u₂`) have linearly equivalent
`piDirectSum`s, then there exists a bijection `e : Fin t ≃ Fin s` such that
`(M₁ i).IsEquiv (M₂ (e i))` for every `i : Fin t`. -/
theorem unique_isIrreducible_piDirectSum {F : Type*} [Field F] {t s : ℕ}
    {E₁ : Fin t → Type u₁} {E₂ : Fin s → Type u₂}
    [∀ i, AddCommGroup (E₁ i)] [∀ i, Module F (E₁ i)] [∀ i, FiniteDimensional F (E₁ i)]
    [∀ j, AddCommGroup (E₂ j)] [∀ j, Module F (E₂ j)] [∀ j, FiniteDimensional F (E₂ j)]
    {M₁ : ∀ i, QMatroid F (E₁ i)} {M₂ : ∀ j, QMatroid F (E₂ j)}
    (hirr₁ : ∀ i, (M₁ i).IsIrreducible) (hirr₂ : ∀ j, (M₂ j).IsIrreducible)
    (heqv : (piDirectSum M₁).IsEquiv (piDirectSum M₂)) :
    ∃ e : Fin t ≃ Fin s, ∀ i, (M₁ i).IsEquiv (M₂ (e i)) := by
  obtain ⟨a₁, b₁, c₁, σ₁, hT₁, hF₁, hU₁, hsplit₁⟩ := exists_split_three_of_isIrreducible hirr₁
  obtain ⟨a₂, b₂, c₂, σ₂, hT₂, hF₂, hU₂, hsplit₂⟩ := exists_split_three_of_isIrreducible hirr₂
  let N₁ := piDirectSum (fun k : Fin c₁ ↦ M₁ (σ₁ (Fin.natAdd (a₁ + b₁) k)))
  let N₂ := piDirectSum (fun l : Fin c₂ ↦ M₂ (σ₂ (Fin.natAdd (a₂ + b₂) l)))
  have hN₁_full : N₁.IsFull := (piDirectSum_isFull_iff _).mpr hU₁
  have hN₂_full : N₂.IsFull := (piDirectSum_isFull_iff _).mpr hU₂
  obtain ⟨ha₁, hb₁, hcan₁⟩ := splitOff_full_unique hsplit₁ hN₁_full
  obtain ⟨ha₂, hb₂, hcan₂⟩ := splitOff_full_unique (heqv.trans hsplit₂) hN₂_full
  have ha : a₁ = a₂ := by
    have h1 := ha₁.trans ha₂.symm; rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  have hb : b₁ = b₂ := by
    have h1 := hb₁.trans hb₂.symm; rwa [Module.finrank_fin_fun, Module.finrank_fin_fun] at h1
  obtain ⟨Z₁, hZ₁, hZ₁_eqv, hN₁_eq⟩ := (isEquiv_refl N₁).exists_isInternal_restrict_piDirectSum
  obtain ⟨Z₂, hZ₂, hZ₂_eqv, hN₂_eq⟩ :=
    (hcan₁.trans hcan₂.symm).exists_isInternal_restrict_piDirectSum
  obtain ⟨eU, heU⟩ := unique_isIrreducible_internal_of_isFull hN₁_full hZ₁ hZ₂ hN₁_eq hN₂_eq
    (fun k ↦ ((hZ₁_eqv k).isIrreducible_iff).mpr (hirr₁ _))
    (fun l ↦ ((hZ₂_eqv l).isIrreducible_iff).mpr (hirr₂ _))
  have hU_eqv : ∀ k : Fin c₁,
      (M₁ (σ₁ (Fin.natAdd (a₁ + b₁) k))).IsEquiv (M₂ (σ₂ (Fin.natAdd (a₂ + b₂) (eU k)))) :=
    fun k ↦ (hZ₁_eqv k).symm.trans (by rw [heU k]; exact hZ₂_eqv (eU k))
  let eAB : Fin (a₁ + b₁) ≃ Fin (a₂ + b₂) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (finCongr ha) (finCongr hb)).trans finSumFinEquiv)
  let eMid : Fin ((a₁ + b₁) + c₁) ≃ Fin ((a₂ + b₂) + c₂) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr eAB eU).trans finSumFinEquiv)
  let e : Fin t ≃ Fin s := σ₁.symm.trans (eMid.trans σ₂)
  refine ⟨e, fun i ↦ ?_⟩
  obtain ⟨x, rfl⟩ := σ₁.surjective i
  have he : e (σ₁ x) = σ₂ (eMid x) := by simp [e]
  rw [he]
  refine Fin.addCases (fun y ↦ ?_) (fun k ↦ ?_) x
  · refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) y
    · have hmid : eMid (Fin.castAdd c₁ (Fin.castAdd b₁ k)) =
          Fin.castAdd c₂ (Fin.castAdd b₂ (finCongr ha k)) := by
        simp only [eMid, eAB, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
      rw [hmid]; exact (hT₁ k).trans (hT₂ (finCongr ha k)).symm
    · have hmid : eMid (Fin.castAdd c₁ (Fin.natAdd a₁ k)) =
          Fin.castAdd c₂ (Fin.natAdd a₂ (finCongr hb k)) := by
        simp only [eMid, eAB, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
          finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
          finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]
      rw [hmid]; exact (hF₁ k).trans (hF₂ (finCongr hb k)).symm
  · have hmid : eMid (Fin.natAdd (a₁ + b₁) k) = Fin.natAdd (a₂ + b₂) (eU k) := by
      simp only [eMid, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
        Sum.map_inr, finSumFinEquiv_apply_right]
    rw [hmid]; exact hU_eqv k

universe u₁ u₂ in
/-- Uniqueness of the number of irreducible direct summands. -/
theorem unique_isIrreducible_piDirectSum_card {F : Type*} [Field F] {t s : ℕ}
    {E₁ : Fin t → Type u₁} {E₂ : Fin s → Type u₂}
    [∀ i, AddCommGroup (E₁ i)] [∀ i, Module F (E₁ i)] [∀ i, FiniteDimensional F (E₁ i)]
    [∀ j, AddCommGroup (E₂ j)] [∀ j, Module F (E₂ j)] [∀ j, FiniteDimensional F (E₂ j)]
    {M₁ : ∀ i, QMatroid F (E₁ i)} {M₂ : ∀ j, QMatroid F (E₂ j)}
    (hirr₁ : ∀ i, (M₁ i).IsIrreducible) (hirr₂ : ∀ j, (M₂ j).IsIrreducible)
    (heqv : (piDirectSum M₁).IsEquiv (piDirectSum M₂)) : t = s := by
  obtain ⟨e, _⟩ := unique_isIrreducible_piDirectSum hirr₁ hirr₂ heqv
  simpa using Fintype.card_congr e

universe u₁ u₂ in
/-- Permutation form of uniqueness of irreducible direct-sum decompositions when both families
have length `t`. -/
theorem unique_isIrreducible_piDirectSum_perm {F : Type*} [Field F] {t : ℕ}
    {E₁ : Fin t → Type u₁} {E₂ : Fin t → Type u₂}
    [∀ i, AddCommGroup (E₁ i)] [∀ i, Module F (E₁ i)] [∀ i, FiniteDimensional F (E₁ i)]
    [∀ j, AddCommGroup (E₂ j)] [∀ j, Module F (E₂ j)] [∀ j, FiniteDimensional F (E₂ j)]
    {M₁ : ∀ i, QMatroid F (E₁ i)} {M₂ : ∀ j, QMatroid F (E₂ j)}
    (hirr₁ : ∀ i, (M₁ i).IsIrreducible) (hirr₂ : ∀ j, (M₂ j).IsIrreducible)
    (heqv : (piDirectSum M₁).IsEquiv (piDirectSum M₂)) :
    ∃ σ : Equiv.Perm (Fin t), ∀ i, (M₁ i).IsEquiv (M₂ (σ i)) :=
  unique_isIrreducible_piDirectSum hirr₁ hirr₂ heqv

end Uniqueness

/-! ### 5. Concrete Non-Vacuity Witnesses over `ZMod 2` -/

section Witnesses

/-- Concrete irreducible decomposition witness over `ZMod 2`: `trivial (ZMod 2) (Fin 2 → ZMod 2)`
is linearly equivalent to the `2`-fold `piDirectSum` of the irreducible `1`-dimensional trivial
$q$-matroid `trivial (ZMod 2) (ZMod 2)`. -/
theorem trivial_fin_two_zmod_two_isIrreducible_piDirectSum :
    (∀ _ : Fin 2, (trivial (ZMod 2) (ZMod 2)).IsIrreducible) ∧
      (trivial (ZMod 2) (Fin 2 → ZMod 2)).IsEquiv
        (piDirectSum (fun _ : Fin 2 ↦ trivial (ZMod 2) (ZMod 2))) :=
  ⟨fun _ ↦ trivial_isIrreducible_iff.mpr (Module.finrank_self (ZMod 2)),
    (piDirectSum_trivial_isEquiv (F := ZMod 2) 2).symm⟩

/-- Concrete uniqueness witness over `ZMod 2`: any irreducible `piDirectSum` decomposition of
`trivial (ZMod 2) (Fin 2 → ZMod 2)` has exactly `2` summands, each linearly equivalent to
`trivial (ZMod 2) (ZMod 2)`. -/
theorem trivial_fin_two_zmod_two_unique_decomp {t : ℕ} {E : Fin t → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module (ZMod 2) (E i)] [∀ i, FiniteDimensional (ZMod 2) (E i)]
    {M : ∀ i, QMatroid (ZMod 2) (E i)} (hirr : ∀ i, (M i).IsIrreducible)
    (heqv : (trivial (ZMod 2) (Fin 2 → ZMod 2)).IsEquiv (piDirectSum M)) :
    t = 2 ∧ ∀ i, (M i).IsEquiv (trivial (ZMod 2) (ZMod 2)) := by
  have htriv_irr : ∀ _ : Fin 2, (trivial (ZMod 2) (ZMod 2)).IsIrreducible :=
    fun _ ↦ trivial_isIrreducible_iff.mpr (Module.finrank_self (ZMod 2))
  have hds : (piDirectSum (fun _ : Fin 2 ↦ trivial (ZMod 2) (ZMod 2))).IsEquiv (piDirectSum M) :=
    (piDirectSum_trivial_isEquiv (F := ZMod 2) 2).trans heqv
  obtain ⟨e, he⟩ := unique_isIrreducible_piDirectSum htriv_irr hirr hds
  refine ⟨(by simpa using Fintype.card_congr e : 2 = t).symm, fun i ↦ ?_⟩
  have h := (he (e.symm i)).symm
  rwa [Equiv.apply_symm_apply] at h

/-- Concrete non-trivial permutation uniqueness witness over `ZMod 2`: swapping the two distinct
irreducible uniform summands `uniform ... 1` and `uniform ... 2` on `Fin 3 → ZMod 2` yields
linearly equivalent `piDirectSum`s whose unique matching permutation is `Equiv.swap 0 1`. -/
theorem uniform_zmod_two_swap_unique_decomp_perm :
    let U₁ := uniform (ZMod 2) (Fin 3 → ZMod 2) 1
    let U₂ := uniform (ZMod 2) (Fin 3 → ZMod 2) 2
    let M₁ : Fin 2 → QMatroid (ZMod 2) (Fin 3 → ZMod 2) := ![U₁, U₂]
    let M₂ : Fin 2 → QMatroid (ZMod 2) (Fin 3 → ZMod 2) := ![U₂, U₁]
    (piDirectSum M₁).IsEquiv (piDirectSum M₂) ∧
      ∀ σ : Equiv.Perm (Fin 2), (∀ i, (M₁ i).IsEquiv (M₂ (σ i))) → σ = Equiv.swap 0 1 := by
  intro U₁ U₂ M₁ M₂
  have hds : (piDirectSum M₁).IsEquiv (piDirectSum M₂) :=
    piDirectSum_congr_isEquiv (Equiv.swap (0 : Fin 2) 1) fun i ↦ by
      fin_cases i <;> exact isEquiv_refl _
  refine ⟨hds, fun σ hσ ↦ ?_⟩
  have h0_ne : σ 0 ≠ 0 := fun h0 ↦ by
    have hr := (hσ 0).rank_eq; rw [h0] at hr
    change U₁.rank = U₂.rank at hr
    rw [uniform_rank, uniform_rank, Module.finrank_fin_fun] at hr; omega
  have hσ0 : σ 0 = 1 := by
    generalize h : σ 0 = x; fin_cases x
    · exact absurd h h0_ne
    · rfl
  have hσ1 : σ 1 = 0 := by
    have h1_ne : σ 1 ≠ 1 := fun h1 ↦ (by decide : (1 : Fin 2) ≠ 0) (σ.injective (h1.trans hσ0.symm))
    generalize h : σ 1 = x; fin_cases x
    · rfl
    · exact absurd h h1_ne
  ext i; fin_cases i <;> simp [hσ0, hσ1]

end Witnesses

end QMatroid
