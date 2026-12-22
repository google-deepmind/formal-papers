module

public import PaperLib.LinearAlgebra.PiTensorProduct.Braid
public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Order.Antichain

import Mathlib.Data.Nat.Find
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Slice Rank, Partition Rank, and the Sawin–Tao Antichain Theorem

Module-theoretic and coordinate slice rank and partition rank for `⨂[R] i, M i` and
`(∀ i, X i) → R`, following Tao (2016), Sawin–Tao (2016), Ellenberg–Gijswijt (*Ann. of Math.* 185,
2017), Blasiak et al. (*Discrete Analysis* 2017:3), and Naslund (2020).

## Main declarations
- `IsSliceRankAtMostOne`, `HasSliceRankAtMost`, `sliceRank`, `IsCoordSliceRankAtMostOne`,
  `HasCoordSliceRankAtMost`, `coordSliceRank`, `coordSliceRank_piFunEquiv`, `coordSliceRank_matrix`.
- `IsPartitionRankAtMostOne`, `HasPartitionRankAtMost`, `partitionRank`, `coordPartitionRank`,
  `minCoordSliceCover`, `coordSliceRank_eq_minCoordSliceCover_of_isAntichain`.
- `exists_mem_ncard_support_ge_finrank`, `HasCoordSliceRankAtMost.card_le_of_isDiagonal`,
  `coordSliceRank_eq_card_of_isDiagonal`, `HasCoordSliceRankAtMost.finset_card_le_of_isDiagonalOn`,
  `finset_card_le_coordSliceRank_of_isDiagonalOn`.
- `coDiagonalTensor`, `not_isCoordSliceRankAtMostOne_coDiagonalTensor`,
  `coordSliceRank_coDiagonalTensor`, `coordSliceRank_const_one_finOne_finTwo_rat`,
  `exists_finOne_isDiagonal_coordSliceRank_lt_card`,
  `not_exists_hasCoordSliceRankAtMost_const_one_finZero_rat`.

## References

* W. T. Gowers, *The slice rank of a direct sum*, arXiv:2105.08394 (2021) (source licensed under
  CC BY 4.0).
-/

public section
universe u
open scoped TensorProduct
namespace PiTensorProduct

private def extendSlot {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (y : X i)
    (w : ∀ k : ({i}ᶜ : Set ι), X k) (m : ι) : X m := if h : m = i then h ▸ y else w ⟨m, h⟩

@[simp] private lemma extendSlot_self {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι)
    (y : X i) (w : ∀ k : ({i}ᶜ : Set ι), X k) : extendSlot i y w i = y := by simp [extendSlot]

private lemma extendSlot_ne {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (y : X i)
    (w : ∀ k : ({i}ᶜ : Set ι), X k) (k : ({i}ᶜ : Set ι)) : extendSlot i y w k.val = w k := by
  simp [extendSlot, show k.val ≠ i from k.property]

private lemma extendSlot_eta {ι : Type*} [DecidableEq ι] {X : ι → Type*} (i : ι) (x : ∀ m, X m) :
    extendSlot i (x i) (fun k : ({i}ᶜ : Set ι) ↦ x k.val) = x := funext fun m ↦ by
  by_cases hm : m = i
  · subst hm; simp [extendSlot]
  · simp [extendSlot, hm]

private lemma prod_compl_singleton {α : Type*} {ι : Type*} [CommMonoid α] [Fintype ι]
    [DecidableEq ι] (g : ι → α) (i : ι) : (∏ m : ι, g m) = g i * ∏ k : ({i}ᶜ : Set ι), g k.val :=
  (Fintype.prod_eq_mul_prod_subtype_ne g i).trans
    (congrArg (g i * ·) (Fintype.prod_equiv (Equiv.refl _) _ _ fun _ ↦ rfl))

private lemma csInf_congr_set {P Q : ℕ → Prop} (h : ∀ r, P r ↔ Q r) :
    sInf {r | P r} = sInf {r | Q r} := by simp_rw [h]

private def HasConeSumAtMost {A : Type*} [AddCommMonoid A] (C : A → Prop) (r : ℕ) (T : A) : Prop :=
  ∃ f : Fin r → A, (∀ a, C (f a)) ∧ ∑ a : Fin r, f a = T

private lemma hasConeSumAtMost_zero_iff {A : Type*} [AddCommMonoid A] {C : A → Prop} {T : A} :
    HasConeSumAtMost C 0 T ↔ T = 0 :=
  ⟨fun ⟨_, _, h⟩ ↦ by simpa using h.symm, fun h ↦ h ▸ ⟨Fin.elim0, fun a ↦ a.elim0, by simp⟩⟩

private lemma hasConeSumAtMost_one_iff {A : Type*} [AddCommMonoid A] {C : A → Prop} {T : A} :
    HasConeSumAtMost C 1 T ↔ C T :=
  ⟨fun ⟨f, hf, h⟩ ↦ by simpa [h.symm] using hf 0, fun h ↦ ⟨fun _ ↦ T, fun _ ↦ h, by simp⟩⟩

private lemma hasConeSumAtMost_add {A : Type*} [AddCommMonoid A] {C : A → Prop} {r₁ r₂ : ℕ}
    {T₁ T₂ : A} (h₁ : HasConeSumAtMost C r₁ T₁) (h₂ : HasConeSumAtMost C r₂ T₂) :
    HasConeSumAtMost C (r₁ + r₂) (T₁ + T₂) := by
  rcases h₁ with ⟨f₁, hf₁, rfl⟩; rcases h₂ with ⟨f₂, hf₂, rfl⟩
  refine ⟨fun a ↦ Sum.elim f₁ f₂ (finSumFinEquiv.symm a), fun a ↦ ?_,
    by simpa [Fintype.sum_sum_type] using finSumFinEquiv.symm.sum_comp (Sum.elim f₁ f₂)⟩
  dsimp only; rcases finSumFinEquiv.symm a with b | b
  · exact hf₁ b
  · exact hf₂ b

private lemma hasConeSumAtMost_mono {A : Type*} [AddCommMonoid A] {C : A → Prop} (h0 : C 0)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : A} (hT : HasConeSumAtMost C r₁ T) :
    HasConeSumAtMost C r₂ T := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr
  simpa using hasConeSumAtMost_add (T₂ := 0) hT ⟨fun _ ↦ 0, fun _ ↦ h0, by simp⟩

private lemma hasConeSumAtMost_map {A : Type*} {B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {CA : A → Prop} {CB : B → Prop} {r : ℕ} {T : A} (F : A →+ B) (hF : ∀ x, CA x → CB (F x))
    (h : HasConeSumAtMost CA r T) : HasConeSumAtMost CB r (F T) := by
  rcases h with ⟨f, hf, rfl⟩; exact ⟨fun a ↦ F (f a), fun a ↦ hF _ (hf a), (map_sum F f _).symm⟩

private lemma hasConeSumAtMost_equiv_iff {A : Type*} {B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    {CA : A → Prop} {CB : B → Prop} {r : ℕ} {T : A} (E : A ≃+ B) (hE : ∀ x, CB (E x) ↔ CA x) :
    HasConeSumAtMost CB r (E T) ↔ HasConeSumAtMost CA r T :=
  ⟨fun h ↦ E.symm_apply_apply T ▸ hasConeSumAtMost_map E.symm.toAddMonoidHom
    (fun y hy ↦ (hE (E.symm y)).mp (by simpa using hy)) h,
    hasConeSumAtMost_map E.toAddMonoidHom fun x hx ↦ (hE x).mpr hx⟩

private lemma exists_fin_sum_iff_sum_le {ι : Type*} {A : Type*} [AddCommMonoid A] [Fintype ι]
    [Nonempty ι] {U : ι → Type*} {V : ι → Type*} (eval : ∀ i, U i → V i → A)
    (h0 : ∀ i, ∃ (u₀ : U i) (v₀ : V i), eval i u₀ v₀ = 0) (r : ℕ) (T : A) :
    (∃ (idx : Fin r → ι) (u : ∀ a, U (idx a)) (v : ∀ a, V (idx a)),
      ∑ a : Fin r, eval (idx a) (u a) (v a) = T) ↔
    ∃ cnt : ι → ℕ, (∑ i, cnt i ≤ r) ∧ ∃ (u : ∀ i, Fin (cnt i) → U i) (v : ∀ i, Fin (cnt i) → V i),
      ∑ i : ι, ∑ j : Fin (cnt i), eval i (u i j) (v i j) = T := by
  classical
  constructor
  · rintro ⟨idx, u, v, rfl⟩; let cnt : ι → ℕ := fun i ↦ Fintype.card {a : Fin r // idx a = i}
    have hcnt : ∑ i, cnt i ≤ r := le_of_eq ((Fintype.card_sigma.symm.trans
      (Fintype.card_congr (Equiv.sigmaFiberEquiv idx))).trans (Fintype.card_fin r))
    let e : ∀ i, Fin (cnt i) ≃ {a : Fin r // idx a = i} := fun i ↦ (Fintype.equivFin _).symm
    refine ⟨cnt, hcnt, fun i j ↦ (e i j).property ▸ u (e i j).val, fun i j ↦ (e i j).property ▸ v
        (e i j).val, ?_⟩
    have hterm (i) (j) : eval i ((e i j).property ▸ u (e i j).val) ((e i j).property ▸ v
        (e i j).val) =
        eval (idx (e i j).val) (u (e i j).val) (v (e i j).val) := by rcases e i j with ⟨a, rfl⟩; rfl
    simp_rw [hterm, (e _).sum_comp (fun x : {a // idx a =
        _} ↦ eval (idx x.val) (u x.val) (v x.val))]
    exact Fintype.sum_fiberwise idx fun a ↦ eval (idx a) (u a) (v a)
  · rintro ⟨cnt, hcnt, u, v, rfl⟩; obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨u₀, v₀, hp₀⟩ := h0 i₀
    let e : Fin (∑ i, cnt i) ≃ Σ i : ι, Fin (cnt i) := (Fintype.equivOfCardEq (by simp)).symm
    rcases hasConeSumAtMost_mono (C := fun x ↦ ∃ i u' v', eval i u' v' = x) ⟨i₀, u₀, v₀, hp₀⟩ hcnt
      ⟨fun a ↦ eval (e a).1 (u (e a).1 (e a).2) (v (e a).1 (e a).2), fun a ↦ ⟨(e a).1, _, _, rfl⟩,
        (e.sum_comp _).trans (Fintype.sum_sigma
          (f := fun x : Σ i, Fin (cnt i) ↦ eval x.1 (u x.1 x.2) (v x.1 x.2)))⟩ with ⟨f, hf, hT⟩
    choose idx u' v' hq using hf; exact ⟨idx, u', v', by simpa only [hq] using hT⟩

private lemma singleSlotInsertEquiv_tmul_tprod_extend {R : Type*} [CommSemiring R] {ι : Type*}
    [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (i : ι)
    (u : M i) (m : ∀ k : ({i}ᶜ : Set ι), M k) :
    singleSlotInsertEquiv R M i (u ⊗ₜ[R] tprod R m) = ⨂ₜ[R] k, extendSlot i u m k := by
  let f : ∀ k, M k := extendSlot i u m
  conv_lhs => rw [show u = f i from (extendSlot_self i u m).symm,
    show m = fun k : ({i}ᶜ : Set ι) ↦ f k.val from funext fun k ↦ (extendSlot_ne i u m k).symm]
  exact singleSlotInsertEquiv_self_tmul_tprod (R := R) i f

private lemma subsetInsertEquiv_singleton_tmul {R : Type*} [CommSemiring R] {ι : Type*}
    [DecidableEq ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (i : ι)
    (u : M i) (z : ⨂[R] k : ({i}ᶜ : Set ι), M k) :
    subsetInsertEquiv R M ({i} : Set ι)
      ((⨂ₜ[R] k : ({i} : Set ι), (Set.mem_singleton_iff.mp k.property).symm ▸ u) ⊗ₜ[R] z) =
      singleSlotInsertEquiv R M i (u ⊗ₜ[R] z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, map_smul,
      singleSlotInsertEquiv_tmul_tprod_extend, show tprod R m = ⨂ₜ[R] k, m k from rfl,
      subsetInsertEquiv_tmul_tprod]
    refine congrArg (c • ·) (congrArg (tprod R) (funext fun k ↦ ?_))
    by_cases hk : k = i
    · subst hk; simp
    · simp [hk, show k ∉ ({i} : Set ι) from hk, extendSlot]
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]

private lemma piFunEquiv_subsetInsertEquiv_tmul {R : Type*} [CommSemiring R] {ι : Type*}
    [Finite ι] {X : ι → Type*} [∀ i, Finite (X i)] (S : Set ι) [DecidablePred (· ∈ S)]
    (u : ⨂[R] i : S, (X i → R)) (v : ⨂[R] i : (Sᶜ : Set ι), (X i → R)) :
    piFunEquiv (R := R) X (subsetInsertEquiv R (fun i ↦ X i → R) S (u ⊗ₜ[R] v)) =
      fun x ↦ piFunEquiv (R := R) (fun i : S ↦ X i) u (fun i ↦ x i.val) *
        piFunEquiv (R := R) (fun i : (Sᶜ : Set ι) ↦ X i) v (fun i ↦ x i.val) := by
  cases nonempty_fintype ι; induction u using PiTensorProduct.induction_on with
  | smul_tprod cu mu =>
    induction v using PiTensorProduct.induction_on with
    | smul_tprod cv mv =>
      ext x; have hmu : tprod R mu = ⨂ₜ[R] i : S, mu i := rfl
      have hmv : tprod R mv = ⨂ₜ[R] j : (Sᶜ : Set ι), mv j := rfl
      simp only [TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul, Pi.smul_apply,
        smul_eq_mul, hmu, hmv, subsetInsertEquiv_tmul_tprod, piFunEquiv_tprod_apply]
      let g : ι → R := fun k ↦ if hk : k ∈ S then mu ⟨k, hk⟩ (x k) else mv ⟨k, hk⟩ (x k)
      have hprod : (∏ k : ι, g k) =
          (∏ i : S, mu i (x i.val)) * (∏ j : (Sᶜ : Set ι), mv j (x j.val)) := by
        rw [← (Equiv.Set.sumCompl S).prod_comp g, Fintype.prod_sum_type]
        exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun ⟨i, hi⟩ _ ↦ by simp [g, hi])
          (Finset.prod_congr rfl fun ⟨j, hj⟩ _ ↦ by simp [g, show j ∉ S from hj])
      rw [Finset.prod_congr (s₁ := (Finset.univ : Finset ι)) (g := g) rfl fun k _ ↦ by
        by_cases hk : k ∈ S <;> simp [g, hk], hprod]; ring
    | add y z hy hz => ext x; simp [TensorProduct.tmul_add, hy, hz, mul_add]
  | add y z hy hz => ext x; simp [TensorProduct.add_tmul, hy, hz, add_mul]
section ModuleSliceRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
/-- `T : ⨂[R] i, M i` has slice rank `≤ 1` if `T = singleSlotInsertEquiv R M i (u ⊗ₜ w)`. -/
def IsSliceRankAtMostOne (T : ⨂[R] i, M i) : Prop := let _ : DecidableEq ι := Classical.decEq ι
  ∃ (i : ι) (u : M i) (w : ⨂[R] j : ({i}ᶜ : Set ι), M j),
    singleSlotInsertEquiv R M i (u ⊗ₜ[R] w) = T

theorem isSliceRankAtMostOne_def (T : ⨂[R] i, M i) : IsSliceRankAtMostOne R M T ↔
    let _ : DecidableEq ι := Classical.decEq ι; ∃ (i : ι) (u : M i) (w : ⨂[R] j : ({i}ᶜ : Set ι),
      M j), singleSlotInsertEquiv R M i (u ⊗ₜ[R] w) = T := Iff.rfl

/-- Predicate asserting that `T : ⨂[R] i, M i` is a sum of `r` single-slot tensor insertions. -/
def HasSliceRankAtMost (r : ℕ) (T : ⨂[R] i, M i) : Prop :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∃ (idx : Fin r → ι) (u : ∀ a, M (idx a)) (w : ∀ a, ⨂[R] j : ({idx a}ᶜ : Set ι), M j),
    ∑ a : Fin r, singleSlotInsertEquiv R M (idx a) (u a ⊗ₜ[R] w a) = T

theorem hasSliceRankAtMost_def (r : ℕ) (T : ⨂[R] i, M i) : HasSliceRankAtMost R M r T ↔
    let _ : DecidableEq ι := Classical.decEq ι; ∃ (idx : Fin r → ι) (u : ∀ a, M (idx a))
      (w : ∀ a, ⨂[R] j : ({idx a}ᶜ : Set ι), M j),
      ∑ a : Fin r, singleSlotInsertEquiv R M (idx a) (u a ⊗ₜ[R] w a) = T := Iff.rfl

/-- Module-theoretic slice rank of `T : ⨂[R] i, M i`. -/
noncomputable def sliceRank (T : ⨂[R] i, M i) : ℕ := sInf {r | HasSliceRankAtMost R M r T}

theorem sliceRank_def (T : ⨂[R] i, M i) :
    sliceRank R M T = sInf {r | HasSliceRankAtMost R M r T} := Eq.symm rfl
end ModuleSliceRankDefs
section ModuleSliceRankSemiring
variable {R : Type*} [CommSemiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
@[grind =] theorem isSliceRankAtMostOne_iff [DecidableEq ι] {T : ⨂[R] i, M i} :
    IsSliceRankAtMostOne R M T ↔ ∃ (i : ι) (u : M i) (w : ⨂[R] j : ({i}ᶜ : Set ι), M j),
      singleSlotInsertEquiv R M i (u ⊗ₜ[R] w) = T := by
  rw [isSliceRankAtMostOne_def]; exact Subsingleton.elim (Classical.decEq ι) ‹_› ▸ Iff.rfl

theorem isSliceRankAtMostOne_singleSlotInsertEquiv_tmul [DecidableEq ι] (i : ι) (u : M i)
    (w : ⨂[R] j : ({i}ᶜ : Set ι), M j) :
    IsSliceRankAtMostOne R M (singleSlotInsertEquiv R M i (u ⊗ₜ[R] w)) :=
  isSliceRankAtMostOne_iff.mpr ⟨i, u, w, rfl⟩

@[grind =] theorem hasSliceRankAtMost_iff [DecidableEq ι] {r : ℕ} {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M r T ↔ ∃ (idx : Fin r → ι) (u : ∀ a, M (idx a))
      (w : ∀ a, ⨂[R] j : ({idx a}ᶜ : Set ι), M j),
      ∑ a : Fin r, singleSlotInsertEquiv R M (idx a) (u a ⊗ₜ[R] w a) = T := by
  rw [hasSliceRankAtMost_def]; exact Subsingleton.elim (Classical.decEq ι) ‹_› ▸ Iff.rfl

private lemma hasSliceRankAtMost_iff_cone {r : ℕ} {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M r T ↔ HasConeSumAtMost (IsSliceRankAtMostOne R M) r T := by
  classical
  simp only [hasSliceRankAtMost_iff, HasConeSumAtMost, isSliceRankAtMostOne_iff]
  refine ⟨fun ⟨idx, u, w, h⟩ ↦ ⟨_, fun a ↦ ⟨idx a, u a, w a, rfl⟩, h⟩, fun ⟨f, hf, h⟩ ↦ ?_⟩
  choose idx u w hw using hf; exact ⟨idx, u, w, by simpa only [hw] using h⟩

@[simp] theorem hasSliceRankAtMost_zero_iff {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M 0 T ↔ T = 0 :=
  hasSliceRankAtMost_iff_cone.trans hasConeSumAtMost_zero_iff

@[simp] theorem hasSliceRankAtMost_one_iff {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M 1 T ↔ IsSliceRankAtMostOne R M T :=
  hasSliceRankAtMost_iff_cone.trans hasConeSumAtMost_one_iff

theorem HasSliceRankAtMost.add {r₁ r₂ : ℕ} {T₁ T₂ : ⨂[R] i, M i}
    (h₁ : HasSliceRankAtMost R M r₁ T₁) (h₂ : HasSliceRankAtMost R M r₂ T₂) :
    HasSliceRankAtMost R M (r₁ + r₂) (T₁ + T₂) := hasSliceRankAtMost_iff_cone.mpr
  (hasConeSumAtMost_add (hasSliceRankAtMost_iff_cone.mp h₁) (hasSliceRankAtMost_iff_cone.mp h₂))

theorem HasSliceRankAtMost.smul {r : ℕ} {T : ⨂[R] i, M i} (c : R)
    (hT : HasSliceRankAtMost R M r T) : HasSliceRankAtMost R M r (c • T) := by
  classical
  rcases hasSliceRankAtMost_iff.mp hT with ⟨idx, u, w, rfl⟩
  refine hasSliceRankAtMost_iff.mpr ⟨idx, fun a ↦ c • u a, w, ?_⟩; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by dsimp only; rw [← TensorProduct.smul_tmul', map_smul]

theorem HasSliceRankAtMost.map {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M i →ₗ[R] N i) {r : ℕ} {T : ⨂[R] i, M i} (hT : HasSliceRankAtMost R M r T) :
    HasSliceRankAtMost R N r (PiTensorProduct.map f T) := by
  classical
  rcases hasSliceRankAtMost_iff.mp hT with ⟨idx, u, w, rfl⟩
  refine hasSliceRankAtMost_iff.mpr ⟨idx, fun a ↦ f (idx a) (u a),
    fun a ↦ PiTensorProduct.map (fun j : ({idx a}ᶜ : Set ι) ↦ f j) (w a), ?_⟩
  rw [map_sum]; exact Finset.sum_congr rfl fun a _ ↦ by
    rw [singleSlotInsertEquiv_map_apply, TensorProduct.map_tmul]

private lemma isSliceRankAtMostOne_braidCongr {ι₂ : Type*} {N : ι₂ → Type*}
    [∀ j, AddCommMonoid (N j)] [∀ j, Module R (N j)] (σ : ι₂ ≃ ι) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j)
    {T : ⨂[R] i, M i} (hT : IsSliceRankAtMostOne R M T) :
    IsSliceRankAtMostOne R N (braidCongr R M N σ ϕ T) := by
  classical
  rcases isSliceRankAtMostOne_iff.mp hT with ⟨i, u, w, rfl⟩; clear hT
  obtain ⟨j₀, rfl⟩ := σ.surjective i
  let e : ({j₀}ᶜ : Set ι₂) ≃ ({σ j₀}ᶜ : Set ι) :=
    σ.subtypeEquiv fun _ ↦ by simp [σ.injective.eq_iff]
  refine isSliceRankAtMostOne_iff.mpr ⟨j₀, ϕ j₀ u, braidCongr R (fun k : ({σ j₀}ᶜ : Set ι) ↦ M k)
    (fun k : ({j₀}ᶜ : Set ι₂) ↦ N k) e (fun k ↦ ϕ k.val) w, ?_⟩
  induction w using PiTensorProduct.induction_on with
  | smul_tprod c m =>
    simp only [TensorProduct.tmul_smul, map_smul]; rw [singleSlotInsertEquiv_tmul_tprod_extend,
      show tprod R m = ⨂ₜ[R] k, m k from rfl, braidCongr_tprod (R := R) e (fun k ↦ ϕ k.val) m,
      singleSlotInsertEquiv_tmul_tprod_extend, braidCongr_tprod]
    refine congrArg (c • ·) (congrArg (tprod R) (funext fun j ↦ ?_))
    by_cases hj : j = j₀
    · subst hj; simp [extendSlot]
    · simp only [extendSlot, hj, show σ j ≠ σ j₀ from fun h ↦ hj (σ.injective h), ↓reduceDIte]; rfl
  | add x y hx hy => simp [TensorProduct.tmul_add, hx, hy]

theorem HasSliceRankAtMost.braidCongr {ι₂ : Type*} {N : ι₂ → Type*} [∀ j, AddCommMonoid (N j)]
    [∀ j, Module R (N j)] (σ : ι₂ ≃ ι) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) {r : ℕ}
    {T : ⨂[R] i, M i} (hT : HasSliceRankAtMost R M r T) :
    HasSliceRankAtMost R N r (braidCongr R M N σ ϕ T) :=
  hasSliceRankAtMost_iff_cone.mpr (hasConeSumAtMost_map
    (PiTensorProduct.braidCongr R M N σ ϕ).toAddMonoidHom
    (fun _ ↦ isSliceRankAtMostOne_braidCongr σ ϕ) (hasSliceRankAtMost_iff_cone.mp hT))

@[simp] theorem sliceRank_zero : sliceRank R M 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasSliceRankAtMost_zero_iff.mpr rfl))

/-- Invariance of `PiTensorProduct.sliceRank` under `PiTensorProduct.braidCongr`. -/
@[simp] theorem sliceRank_braidCongr {ι₂ : Type*} {N : ι₂ → Type*} [∀ j, AddCommMonoid (N j)]
    [∀ j, Module R (N j)] (σ : ι₂ ≃ ι) (ϕ : ∀ j : ι₂, M (σ j) ≃ₗ[R] N j) (T : ⨂[R] i, M i) :
    sliceRank R N (braidCongr R M N σ ϕ T) = sliceRank R M T :=
  csInf_congr_set fun _ ↦ ⟨fun h ↦ by
    have h' := h.braidCongr σ.symm
      (fun i ↦ (ϕ (σ.symm i)).symm.trans (LinearEquiv.castIndex R M (σ.apply_symm_apply i)))
    rwa [← braidCongr_symm, LinearEquiv.symm_apply_apply] at h', fun h ↦ h.braidCongr σ ϕ⟩

@[simp] theorem sliceRank_congr {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (e : ∀ i, M i ≃ₗ[R] N i) (T : ⨂[R] i, M i) : sliceRank R N (congr e T) = sliceRank R M T := by
  have heq : (braidCongr R M N (Equiv.refl ι) e).toLinearMap = (congr e).toLinearMap := by
    ext m; simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap, congr_tprod]
    exact braidCongr_tprod (Equiv.refl ι) e m
  simpa using (congrArg (sliceRank R N) (DFunLike.congr_fun heq T)).symm.trans
    (sliceRank_braidCongr (Equiv.refl ι) e T)
variable [Nonempty ι]
@[simp] theorem isSliceRankAtMostOne_zero : IsSliceRankAtMostOne R M 0 := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›; exact isSliceRankAtMostOne_iff.mpr ⟨i, 0, 0, by simp⟩

theorem isSliceRankAtMostOne_tprod (m : ∀ i, M i) : IsSliceRankAtMostOne R M (⨂ₜ[R] i, m i) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact isSliceRankAtMostOne_iff.mpr ⟨i, m i, _, singleSlotInsertEquiv_self_tmul_tprod i m⟩

theorem HasSliceRankAtMost.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : ⨂[R] i, M i}
    (hT : HasSliceRankAtMost R M r₁ T) : HasSliceRankAtMost R M r₂ T :=
  hasSliceRankAtMost_iff_cone.mpr
    (hasConeSumAtMost_mono isSliceRankAtMostOne_zero hr (hasSliceRankAtMost_iff_cone.mp hT))

/-- Coordinate-grouped characterization of `HasSliceRankAtMost` over a nonempty finite index. -/
theorem hasSliceRankAtMost_iff_sum_le [Fintype ι] [DecidableEq ι] {r : ℕ} {T : ⨂[R] i, M i} :
    HasSliceRankAtMost R M r T ↔ ∃ cnt : ι → ℕ, (∑ i, cnt i ≤ r) ∧
      ∃ (u : ∀ i, Fin (cnt i) → M i) (w : ∀ i, Fin (cnt i) → ⨂[R] j : ({i}ᶜ : Set ι), M j),
        ∑ i : ι, ∑ j : Fin (cnt i), singleSlotInsertEquiv R M i (u i j ⊗ₜ[R] w i j) = T :=
  hasSliceRankAtMost_iff.trans (exists_fin_sum_iff_sum_le
    (fun i u w ↦ singleSlotInsertEquiv R M i (u ⊗ₜ[R] w)) (fun _ ↦ ⟨0, 0, by simp⟩) r T)

theorem HasTensorRankAtMost.hasSliceRankAtMost {r : ℕ} {T : ⨂[R] i, M i}
    (hT : HasTensorRankAtMost R M r T) : HasSliceRankAtMost R M r T :=
  let ⟨f, hf⟩ := hT
  hf ▸ hasSliceRankAtMost_iff_cone.mpr ⟨_, fun a ↦ isSliceRankAtMostOne_tprod (f a), rfl⟩

theorem exists_hasSliceRankAtMost (T : ⨂[R] i, M i) : ∃ r : ℕ, HasSliceRankAtMost R M r T :=
  let ⟨r, hr⟩ := exists_hasTensorRankAtMost T; ⟨r, hr.hasSliceRankAtMost⟩

theorem sliceRank_le_iff {T : ⨂[R] i, M i} {r : ℕ} :
    sliceRank R M T ≤ r ↔ HasSliceRankAtMost R M r T :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {k | HasSliceRankAtMost R M k T})
    (exists_hasSliceRankAtMost T)).mono h, fun h ↦ Nat.sInf_le h⟩

@[simp] theorem sliceRank_eq_zero_iff {T : ⨂[R] i, M i} : sliceRank R M T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, sliceRank_le_iff, hasSliceRankAtMost_zero_iff]

theorem sliceRank_add_le (T₁ T₂ : ⨂[R] i, M i) :
    sliceRank R M (T₁ + T₂) ≤ sliceRank R M T₁ + sliceRank R M T₂ :=
  sliceRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).add (sliceRank_le_iff.mp le_rfl))

theorem sliceRank_smul_le (c : R) (T : ⨂[R] i, M i) : sliceRank R M (c • T) ≤ sliceRank R M T :=
  sliceRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).smul c)

theorem sliceRank_map_le {N : ι → Type*} [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (f : ∀ i, M i →ₗ[R] N i) (T : ⨂[R] i, M i) :
    sliceRank R N (PiTensorProduct.map f T) ≤ sliceRank R M T :=
  sliceRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).map f)

theorem sliceRank_le_tensorRank (T : ⨂[R] i, M i) : sliceRank R M T ≤ tensorRank R M T :=
  sliceRank_le_iff.mpr ((tensorRank_le_iff.mp le_rfl).hasSliceRankAtMost)
end ModuleSliceRankSemiring
section ModuleSliceRankRingAndField
@[simp] theorem sliceRank_neg {R : Type*} {ι : Type*} [CommRing R] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (T : ⨂[R] i, M i) :
    sliceRank R M (-T) = sliceRank R M T :=
  csInf_congr_set fun _ ↦ ⟨fun h ↦ by simpa using h.smul (-1 : R),
    fun h ↦ by simpa using h.smul (-1 : R)⟩
variable {K : Type*} {ι : Type*} [Field K] {V : ι → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module K (V i)]
theorem sliceRank_smul_of_ne_zero {c : K} (hc : c ≠ 0) (T : ⨂[K] i, V i) :
    sliceRank K V (c • T) = sliceRank K V T :=
  csInf_congr_set fun _ ↦ ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

/-- Over a field `K`, `sliceRank K V T ≤ Module.finrank K (V i₀)` for finite-dimensional `V i₀`. -/
theorem sliceRank_le_finrank (i₀ : ι) [FiniteDimensional K (V i₀)] (T : ⨂[K] i, V i) :
    sliceRank K V T ≤ Module.finrank K (V i₀) := by
  classical
  have : Nonempty ι := ⟨i₀⟩; rw [sliceRank_le_iff, hasSliceRankAtMost_iff]
  let b := Module.finBasis K (V i₀); let W := ⨂[K] j : ({i₀}ᶜ : Set ι), V j
  let coordMap (a) : (V i₀ ⊗[K] W) →ₗ[K] W :=
    (TensorProduct.lid K W).toLinearMap.comp (TensorProduct.map (b.coord a) LinearMap.id)
  have hz (w : V i₀ ⊗[K] W) : ∑ a, b a ⊗ₜ[K] coordMap a w = w := TensorProduct.inductionOn w
    (fun x y ↦ by simp only [coordMap, LinearMap.comp_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, ←
          TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul]; exact congrArg (· ⊗ₜ[K] y) (b.sum_repr x))
    fun x y hx hy ↦ by simp [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hx, hy]
  exact ⟨fun _ ↦ i₀, b, fun a ↦ coordMap a ((singleSlotInsertEquiv K V i₀).symm T),
    by rw [← map_sum, hz]; exact LinearEquiv.apply_symm_apply _ T⟩
end ModuleSliceRankRingAndField
section CoordSliceRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (X : ι → Type*)
/-- Predicate asserting that `T : (∀ i, X i) → R` factors along a single coordinate `i : ι`. -/
def IsCoordSliceRankAtMostOne (T : (∀ i, X i) → R) : Prop :=
  ∃ (i : ι) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R),
    T = fun x ↦ u (x i) * v (fun j ↦ x j.val)

theorem isCoordSliceRankAtMostOne_def (T : (∀ i, X i) → R) :
    IsCoordSliceRankAtMostOne R X T ↔
      ∃ (i : ι) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R),
        T = fun x ↦ u (x i) * v (fun j ↦ x j.val) := Iff.rfl

/-- Predicate asserting that `T : (∀ i, X i) → R` is a sum of `r` coordinate slices. -/
def HasCoordSliceRankAtMost (r : ℕ) (T : (∀ i, X i) → R) : Prop :=
  ∃ (idx : Fin r → ι) (u : ∀ a, X (idx a) → R) (v : ∀ a, (∀ j : ({idx a}ᶜ : Set ι), X j) → R),
    T = fun x ↦ ∑ a : Fin r, u a (x (idx a)) * v a (fun j ↦ x j.val)

theorem hasCoordSliceRankAtMost_def (r : ℕ) (T : (∀ i, X i) → R) :
    HasCoordSliceRankAtMost R X r T ↔
      ∃ (idx : Fin r → ι) (u : ∀ a, X (idx a) → R)
        (v : ∀ a, (∀ j : ({idx a}ᶜ : Set ι), X j) → R),
        T = fun x ↦ ∑ a : Fin r, u a (x (idx a)) * v a (fun j ↦ x j.val) := Iff.rfl

/-- Coordinate slice rank of a multi-way array `T : (∀ i, X i) → R`. -/
noncomputable def coordSliceRank (T : (∀ i, X i) → R) : ℕ :=
  sInf {r | HasCoordSliceRankAtMost R X r T}

theorem coordSliceRank_def (T : (∀ i, X i) → R) :
    coordSliceRank R X T = sInf {r | HasCoordSliceRankAtMost R X r T} := Eq.symm rfl
end CoordSliceRankDefs
section CoordSliceRank
variable {R : Type*} [CommSemiring R] {ι : Type*} {X : ι → Type*}
@[grind =] theorem isCoordSliceRankAtMostOne_iff {T : (∀ i, X i) → R} :
    IsCoordSliceRankAtMostOne R X T ↔
      ∃ (i : ι) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R),
        T = fun x ↦ u (x i) * v (fun j ↦ x j.val) := Iff.rfl

@[grind =] theorem hasCoordSliceRankAtMost_iff {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X r T ↔ ∃ (idx : Fin r → ι) (u : ∀ a, X (idx a) → R)
      (v : ∀ a, (∀ j : ({idx a}ᶜ : Set ι), X j) → R),
      T = fun x ↦ ∑ a : Fin r, u a (x (idx a)) * v a (fun j ↦ x j.val) := Iff.rfl

private lemma hasCoordSliceRankAtMost_iff_cone {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X r T ↔ HasConeSumAtMost (IsCoordSliceRankAtMostOne R X) r T := by
  simp only [hasCoordSliceRankAtMost_iff, HasConeSumAtMost, isCoordSliceRankAtMostOne_iff]
  refine ⟨fun ⟨idx, u, v, h⟩ ↦ ⟨fun a x ↦ u a (x (idx a)) * v a (fun j ↦ x j.val),
    fun a ↦ ⟨idx a, u a, v a, rfl⟩, by ext x; simp [h]⟩, fun ⟨f, hf, h⟩ ↦ ?_⟩
  choose idx u v hv using hf; exact ⟨idx, u, v, by rw [← h]; ext x; simp [hv]⟩

@[simp] theorem hasCoordSliceRankAtMost_zero_iff {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X 0 T ↔ T = 0 :=
  hasCoordSliceRankAtMost_iff_cone.trans hasConeSumAtMost_zero_iff

theorem hasCoordSliceRankAtMost_one_iff {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X 1 T ↔ IsCoordSliceRankAtMostOne R X T :=
  hasCoordSliceRankAtMost_iff_cone.trans hasConeSumAtMost_one_iff

theorem IsCoordSliceRankAtMostOne.hasCoordSliceRankAtMost_one {T : (∀ i, X i) → R}
    (h : IsCoordSliceRankAtMostOne R X T) : HasCoordSliceRankAtMost R X 1 T :=
  hasCoordSliceRankAtMost_one_iff.mpr h

theorem isCoordSliceRankAtMostOne_zero [Nonempty ι] :
    IsCoordSliceRankAtMostOne R X (0 : (∀ i, X i) → R) := by
  obtain ⟨i⟩ := ‹Nonempty ι›; exact ⟨i, 0, 0, by ext; simp⟩

theorem HasCoordSliceRankAtMost.mono [Nonempty ι] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {T : (∀ i, X i) → R} (hT : HasCoordSliceRankAtMost R X r₁ T) :
    HasCoordSliceRankAtMost R X r₂ T :=
  hasCoordSliceRankAtMost_iff_cone.mpr
    (hasConeSumAtMost_mono isCoordSliceRankAtMostOne_zero hr
      (hasCoordSliceRankAtMost_iff_cone.mp hT))

theorem IsCoordSliceRankAtMostOne.smul {S : (∀ i, X i) → R}
    (h : IsCoordSliceRankAtMostOne R X S) (c : R) : IsCoordSliceRankAtMostOne R X (c • S) := by
  rcases h with ⟨i, u, v, rfl⟩
  exact ⟨i, fun y ↦ c * u y, v, by ext x; simp [mul_assoc]⟩

theorem HasCoordSliceRankAtMost.smul {r : ℕ} {T : (∀ i, X i) → R} (c : R)
    (h : HasCoordSliceRankAtMost R X r T) : HasCoordSliceRankAtMost R X r (c • T) := by
  rcases h with ⟨idx, u, v, hT⟩
  exact ⟨idx, fun a y ↦ c * u a y, v, by rw [hT]; ext x; simp [Finset.mul_sum, mul_assoc]⟩

theorem HasCoordSliceRankAtMost.add {r₁ r₂ : ℕ} {T₁ T₂ : (∀ i, X i) → R}
    (h₁ : HasCoordSliceRankAtMost R X r₁ T₁) (h₂ : HasCoordSliceRankAtMost R X r₂ T₂) :
    HasCoordSliceRankAtMost R X (r₁ + r₂) (T₁ + T₂) := hasCoordSliceRankAtMost_iff_cone.mpr
  (hasConeSumAtMost_add
    (hasCoordSliceRankAtMost_iff_cone.mp h₁) (hasCoordSliceRankAtMost_iff_cone.mp h₂))

theorem HasCoordSliceRankAtMost.sum {κ : Type*} (s : Finset κ)
    {F : κ → (∀ i, X i) → R} {r : κ → ℕ}
    (h : ∀ b ∈ s, HasCoordSliceRankAtMost R X (r b) (F b)) :
    HasCoordSliceRankAtMost R X (∑ b ∈ s, r b) (∑ b ∈ s, F b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasCoordSliceRankAtMost_zero_iff]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

theorem hasCoordSliceRankAtMost_sum_of_isCoordSliceRankAtMostOne {κ : Type*}
    (s : Finset κ) {F : κ → (∀ i, X i) → R} (h : ∀ b ∈ s, IsCoordSliceRankAtMostOne R X (F b)) :
    HasCoordSliceRankAtMost R X s.card (∑ b ∈ s, F b) := by
  simpa using HasCoordSliceRankAtMost.sum s (r := fun _ ↦ 1)
    fun b hb ↦ (h b hb).hasCoordSliceRankAtMost_one

theorem IsCoordSliceRankAtMostOne.comp {Y : ι → Type*} {S : (∀ i, X i) → R}
    (h : IsCoordSliceRankAtMostOne R X S) (φ : ∀ i, Y i → X i) :
    IsCoordSliceRankAtMostOne R Y (fun v ↦ S (fun i ↦ φ i (v i))) := by
  rcases h with ⟨i, u, v, rfl⟩
  exact ⟨i, fun y ↦ u (φ i y), fun w ↦ v (fun j ↦ φ j.val (w j)), rfl⟩

theorem HasCoordSliceRankAtMost.comp {Y : ι → Type*} {T : (∀ i, X i) → R} {r : ℕ}
    (h : HasCoordSliceRankAtMost R X r T) (φ : ∀ i, Y i → X i) :
    HasCoordSliceRankAtMost R Y r (fun v ↦ T (fun i ↦ φ i (v i))) := by
  rcases h with ⟨idx, u, v, hT⟩
  exact ⟨idx, fun a y ↦ u a (φ (idx a) y), fun a w ↦ v a (fun j ↦ φ j.val (w j)),
    by ext y; simp [hT]⟩

theorem hasCoordSliceRankAtMost_comp_equiv_iff {Y : ι → Type*} (e : ∀ i, Y i ≃ X i)
    {T : (∀ i, X i) → R} {r : ℕ} :
    HasCoordSliceRankAtMost R Y r (fun v ↦ T (fun i ↦ e i (v i))) ↔
      HasCoordSliceRankAtMost R X r T :=
  ⟨fun h ↦ by simpa using h.comp fun i ↦ (e i).symm, fun h ↦ h.comp fun i ↦ e i⟩

theorem coordSliceRank_comp_equiv {Y : ι → Type*} (e : ∀ i, Y i ≃ X i)
    (T : (∀ i, X i) → R) :
    coordSliceRank R Y (fun v ↦ T (fun i ↦ e i (v i))) = coordSliceRank R X T := by
  simp only [coordSliceRank_def, hasCoordSliceRankAtMost_comp_equiv_iff e]

theorem IsCoordSliceRankAtMostOne.reindex {ι' : Type*} {I : Type*} {S : (ι → I) → R}
    (h : IsCoordSliceRankAtMostOne R (fun _ ↦ I) S) (σ : ι' ≃ ι) :
    IsCoordSliceRankAtMostOne R (fun _ ↦ I) (fun w ↦ S (fun j ↦ w (σ.symm j))) := by
  rcases h with ⟨i, u, v, rfl⟩
  exact ⟨σ.symm i, u,
    fun w ↦ v (fun j ↦ w ⟨σ.symm j.val, fun hk ↦ j.property (by simpa using congrArg σ hk)⟩), rfl⟩

theorem HasCoordSliceRankAtMost.reindex {ι' : Type*} {I : Type*} {T : (ι → I) → R} {r : ℕ}
    (h : HasCoordSliceRankAtMost R (fun _ ↦ I) r T) (σ : ι' ≃ ι) :
    HasCoordSliceRankAtMost R (fun _ ↦ I) r (fun w ↦ T (fun j ↦ w (σ.symm j))) := by
  rcases h with ⟨idx, u, v, hT⟩
  refine ⟨fun a ↦ σ.symm (idx a), u,
    fun a w ↦ v a (fun j ↦ w ⟨σ.symm j.val, fun hk ↦ j.property
        (by simpa using congrArg σ hk)⟩), ?_⟩
  ext w; simp [hT]

theorem hasCoordSliceRankAtMost_reindex_iff {ι' : Type*} {I : Type*} (σ : ι' ≃ ι)
    {T : (ι → I) → R} {r : ℕ} :
    HasCoordSliceRankAtMost R (fun _ ↦ I) r (fun w ↦ T (fun j ↦ w (σ.symm j))) ↔
      HasCoordSliceRankAtMost R (fun _ ↦ I) r T :=
  ⟨fun h ↦ by simpa using h.reindex σ.symm, fun h ↦ h.reindex σ⟩

theorem coordSliceRank_reindex {ι' : Type*} {I : Type*} (σ : ι' ≃ ι) (T : (ι → I) → R) :
    coordSliceRank R (fun _ ↦ I) (fun w ↦ T (fun j ↦ w (σ.symm j))) =
      coordSliceRank R (fun _ ↦ I) T := by
  simp only [coordSliceRank_def, hasCoordSliceRankAtMost_reindex_iff σ]

theorem hasCoordSliceRankAtMost_iff_sum_le [Fintype ι] [Nonempty ι] {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordSliceRankAtMost R X r T ↔ ∃ cnt : ι → ℕ, (∑ i, cnt i ≤ r) ∧
      ∃ (u : ∀ i, Fin (cnt i) → X i → R)
        (v : ∀ i, Fin (cnt i) → ((∀ j : ({i}ᶜ : Set ι), X j) → R)),
        T = fun x ↦ ∑ i : ι, ∑ j : Fin (cnt i), u i j (x i) * v i j (fun k ↦ x k.val) := by
  let ev (i) (u : X i → R) (v : (∀ j : ({i}ᶜ : Set ι), X j) → R) (x : ∀ k, X k) :=
    u (x i) * v fun k ↦ x k.val
  refine (Iff.intro (fun ⟨idx, u, v, h⟩ ↦ ⟨idx, u, v, by ext x; simp [ev, h]⟩)
    fun ⟨idx, u, v, h⟩ ↦ ⟨idx, u, v, by rw [← h]; ext x; simp [ev]⟩).trans
    ((exists_fin_sum_iff_sum_le ev (fun _ ↦ ⟨0, 0, by ext; simp [ev]⟩) r T).trans
      (exists_congr fun _ ↦ and_congr_right fun _ ↦ exists₂_congr fun _ _ ↦
        ⟨fun h ↦ by rw [← h]; ext x; simp [ev], fun h ↦ by ext x; simp [ev, h]⟩))

theorem coordSliceRank_le {T : (∀ i, X i) → R} {r : ℕ} (hr : HasCoordSliceRankAtMost R X r T) :
    coordSliceRank R X T ≤ r :=
  Nat.sInf_le hr

@[simp] theorem coordSliceRank_zero : coordSliceRank R X 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasCoordSliceRankAtMost_zero_iff.mpr rfl))

theorem hasCoordSliceRankAtMost_card (i₀ : ι) [Fintype (X i₀)] (T : (∀ i, X i) → R) :
    HasCoordSliceRankAtMost R X (Fintype.card (X i₀)) T := by
  classical
  let e : Fin (Fintype.card (X i₀)) ≃ X i₀ := (Fintype.equivFin (X i₀)).symm
  refine ⟨fun _ ↦ i₀, fun a y ↦ if y = e a then 1 else 0,
    fun a z ↦ T (extendSlot i₀ (e a) z), funext fun x ↦ ?_⟩
  rw [Finset.sum_eq_single (e.symm (x i₀))]
  · simp [extendSlot_eta i₀ x]
  · intro a _ ha; simp [show x i₀ ≠ e a from fun h ↦ ha (e.injective (by simp [← h])).symm]
  · simp

theorem coordSliceRank_le_card (i₀ : ι) [Fintype (X i₀)] (T : (∀ i, X i) → R) :
    coordSliceRank R X T ≤ Fintype.card (X i₀) :=
  coordSliceRank_le (hasCoordSliceRankAtMost_card i₀ T)
variable [Finite ι] [∀ i, Finite (X i)]
private lemma piFunEquiv_singleSlotInsertEquiv_tmul [DecidableEq ι] (i : ι) (u : X i → R)
    (w : ⨂[R] j : ({i}ᶜ : Set ι), (X j → R)) :
    piFunEquiv (R := R) X (singleSlotInsertEquiv R (fun k ↦ X k → R) i (u ⊗ₜ[R] w)) =
      fun x ↦ u (x i) * piFunEquiv (R := R) (fun j : ({i}ᶜ : Set ι) ↦ X j) w (fun j ↦ x j.val) := by
  cases nonempty_fintype ι; let _ : Unique ({i} : Set ι) :=
      ⟨⟨⟨i, rfl⟩⟩, fun y ↦ Subtype.ext y.property⟩
  rw [← subsetInsertEquiv_singleton_tmul (R := R) (M := fun k ↦ X k → R) i u w,
    piFunEquiv_subsetInsertEquiv_tmul]
  ext x; congr 1; rw [piFunEquiv_tprod_apply, Fintype.prod_unique]; rfl

theorem isCoordSliceRankAtMostOne_piFunEquiv_iff {T : ⨂[R] i, (X i → R)} :
    IsCoordSliceRankAtMostOne R X (piFunEquiv (R := R) X T) ↔
      IsSliceRankAtMostOne R (fun i ↦ X i → R) T := by
  classical
  rw [isCoordSliceRankAtMostOne_iff, isSliceRankAtMostOne_iff]; constructor
  · rintro ⟨i, u, v, hv⟩
    exact ⟨i, u, (piFunEquiv (R := R) (fun j : ({i}ᶜ : Set ι) ↦ X j)).symm v,
      (piFunEquiv (R := R) X).injective
        (by rw [piFunEquiv_singleSlotInsertEquiv_tmul, LinearEquiv.apply_symm_apply, hv])⟩
  · rintro ⟨i, u, w, rfl⟩
    exact ⟨i, u, piFunEquiv (R := R) _ w, piFunEquiv_singleSlotInsertEquiv_tmul i u w⟩

theorem hasCoordSliceRankAtMost_piFunEquiv_iff {r : ℕ} {T : ⨂[R] i, (X i → R)} :
    HasCoordSliceRankAtMost R X r (piFunEquiv (R := R) X T) ↔
      HasSliceRankAtMost R (fun i ↦ X i → R) r T :=
  hasCoordSliceRankAtMost_iff_cone.trans ((hasConeSumAtMost_equiv_iff
    (piFunEquiv (R := R) X).toAddEquiv fun _ ↦ isCoordSliceRankAtMostOne_piFunEquiv_iff).trans
    hasSliceRankAtMost_iff_cone.symm)

theorem hasSliceRankAtMost_piFunEquiv_symm_iff {r : ℕ} {f : (∀ i, X i) → R} :
    HasSliceRankAtMost R (fun i ↦ X i → R) r ((piFunEquiv (R := R) X).symm f) ↔
      HasCoordSliceRankAtMost R X r f := by
  rw [← hasCoordSliceRankAtMost_piFunEquiv_iff, LinearEquiv.apply_symm_apply]

@[simp] theorem coordSliceRank_piFunEquiv (T : ⨂[R] i, (X i → R)) :
    coordSliceRank R X (piFunEquiv (R := R) X T) = sliceRank R (fun i ↦ X i → R) T := by
  simp only [coordSliceRank_def, sliceRank_def, hasCoordSliceRankAtMost_piFunEquiv_iff]

@[simp] theorem sliceRank_piFunEquiv_symm (f : (∀ i, X i) → R) :
    sliceRank R (fun i ↦ X i → R) ((piFunEquiv (R := R) X).symm f) = coordSliceRank R X f := by
  rw [← coordSliceRank_piFunEquiv (T := (piFunEquiv (R := R) X).symm f),
    LinearEquiv.apply_symm_apply]

/-- Factorwise basis coordinates identify `coordSliceRank` with `sliceRank`. -/
theorem coordSliceRank_basis_piTensorProduct_equivFun {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (b : ∀ i, Module.Basis (X i) R (M i)) (T : ⨂[R] i, M i) :
    coordSliceRank R X ((Basis.piTensorProduct b).equivFun T) = sliceRank R M T := by
  cases nonempty_fintype ι; have hL : (Basis.piTensorProduct b).equivFun.toLinearMap =
      (piFunEquiv (R := R) X).toLinearMap.comp (congr (fun i ↦ (b i).equivFun)).toLinearMap := by
    ext m p; simp [Module.Basis.equivFun_apply, Basis.piTensorProduct_repr_tprod_apply]
  rw [show (Basis.piTensorProduct b).equivFun T = piFunEquiv (R := R) X
    (congr (fun i ↦ (b i).equivFun) T) from DFunLike.congr_fun hL T, coordSliceRank_piFunEquiv,
    sliceRank_congr]

theorem coordSliceRank_le_iff [Nonempty ι] {T : (∀ i, X i) → R} {r : ℕ} :
    coordSliceRank R X T ≤ r ↔ HasCoordSliceRankAtMost R X r T := by
  rw [← sliceRank_piFunEquiv_symm, sliceRank_le_iff, hasSliceRankAtMost_piFunEquiv_symm_iff]

@[simp] theorem coordSliceRank_eq_zero_iff [Nonempty ι] {T : (∀ i, X i) → R} :
    coordSliceRank R X T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, coordSliceRank_le_iff, hasCoordSliceRankAtMost_zero_iff]

theorem coordSliceRank_eq_one_iff [Nonempty ι] {T : (∀ i, X i) → R} :
    coordSliceRank R X T = 1 ↔ T ≠ 0 ∧ IsCoordSliceRankAtMostOne R X T := by
  have hle1 := coordSliceRank_le_iff (R := R) (X := X) (T := T) (r := 1)
  have heq0 := coordSliceRank_eq_zero_iff (R := R) (X := X) (T := T)
  rw [hasCoordSliceRankAtMost_one_iff] at hle1
  exact ⟨fun h ↦ ⟨fun h0 ↦ by simp [h0] at h, hle1.mp h.le⟩,
    fun ⟨hne0, h1⟩ ↦ by have hle := hle1.mpr h1; have hne := mt heq0.mp hne0; omega⟩

theorem coordSliceRank_add_le [Nonempty ι] (T₁ T₂ : (∀ i, X i) → R) :
    coordSliceRank R X (T₁ + T₂) ≤ coordSliceRank R X T₁ + coordSliceRank R X T₂ := by
  simp only [← sliceRank_piFunEquiv_symm, map_add, sliceRank_add_le]

theorem coordSliceRank_smul_le [Nonempty ι] (c : R) (T : (∀ i, X i) → R) :
    coordSliceRank R X (c • T) ≤ coordSliceRank R X T :=
  coordSliceRank_le ((coordSliceRank_le_iff.mp le_rfl).smul c)

theorem coordSliceRank_comp_le [Nonempty ι] {Y : ι → Type*} (T : (∀ i, X i) → R)
    (φ : ∀ i, Y i → X i) :
    coordSliceRank R Y (fun v ↦ T (fun i ↦ φ i (v i))) ≤ coordSliceRank R X T :=
  coordSliceRank_le ((coordSliceRank_le_iff.mp le_rfl).comp φ)
end CoordSliceRank
section CoordSliceRankRing
variable {R : Type*} [CommRing R] {ι : Type*} {X : ι → Type*}
theorem IsCoordSliceRankAtMostOne.neg {S : (∀ i, X i) → R}
    (h : IsCoordSliceRankAtMostOne R X S) : IsCoordSliceRankAtMostOne R X (-S) := by
  simpa using h.smul (-1 : R)

theorem HasCoordSliceRankAtMost.neg {T : (∀ i, X i) → R} {r : ℕ}
    (h : HasCoordSliceRankAtMost R X r T) : HasCoordSliceRankAtMost R X r (-T) := by
  simpa using h.smul (-1 : R)

theorem hasCoordSliceRankAtMost_neg_iff {T : (∀ i, X i) → R} {r : ℕ} :
    HasCoordSliceRankAtMost R X r (-T) ↔ HasCoordSliceRankAtMost R X r T :=
  ⟨fun h ↦ by simpa using h.neg, HasCoordSliceRankAtMost.neg⟩

theorem HasCoordSliceRankAtMost.sub {T₁ T₂ : (∀ i, X i) → R} {r₁ r₂ : ℕ}
    (h₁ : HasCoordSliceRankAtMost R X r₁ T₁) (h₂ : HasCoordSliceRankAtMost R X r₂ T₂) :
    HasCoordSliceRankAtMost R X (r₁ + r₂) (T₁ - T₂) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

@[simp] theorem coordSliceRank_neg (T : (∀ i, X i) → R) :
    coordSliceRank R X (-T) = coordSliceRank R X T := by
  simp only [coordSliceRank_def, hasCoordSliceRankAtMost_neg_iff]

theorem coordSliceRank_sub_le [Finite ι] [Nonempty ι] [∀ i, Finite (X i)]
    (T₁ T₂ : (∀ i, X i) → R) :
    coordSliceRank R X (T₁ - T₂) ≤ coordSliceRank R X T₁ + coordSliceRank R X T₂ := by
  rw [sub_eq_add_neg, ← coordSliceRank_neg T₂]; exact coordSliceRank_add_le T₁ (-T₂)
end CoordSliceRankRing
theorem coordSliceRank_smul_of_ne_zero {K : Type*} {ι : Type*} [Field K] {X : ι → Type*} {c : K}
    (hc : c ≠ 0) (T : (∀ i, X i) → K) : coordSliceRank K X (c • T) = coordSliceRank K X T :=
  csInf_congr_set fun _ ↦
    ⟨fun h ↦ by simpa [inv_smul_smul₀ hc] using h.smul c⁻¹, fun h ↦ h.smul c⟩

theorem hasCoordSliceRankAtMost_matrix_iff {K : Type*} [Field K] {m n : Type u} [Finite n]
    (A : Matrix m n K) (r : ℕ) : HasCoordSliceRankAtMost K
      (Fin.cases (motive := fun _ ↦ Type u) m (Fin.cases (motive := fun _ ↦ Type u) n finZeroElim))
      r (fun x ↦ A (x 0) (x 1)) ↔ A.rank ≤ r := by
  let X : Fin 2 → Type u :=
    Fin.cases (motive := fun _ ↦ Type u) m (Fin.cases (motive := fun _ ↦ Type u) n finZeroElim)
  rw [Matrix.rank_le_iff_exists_eq_mul]; constructor
  · rintro ⟨idx, u, v, hA⟩
    have hk0 {z : Fin 2} (hz : z ≠ 1) : z = 0 :=
      by by_contra h; exact hz (Fin.eq_one_of_ne_zero z h)
    let L : Matrix m (Fin r) K := fun x₀ a ↦ if h : idx a = 0 then u a (h.symm ▸ x₀) else
      v a fun k ↦ cast (congrArg X (hk0 (Fin.eq_one_of_ne_zero (idx a) h ▸ k.property)).symm) x₀
    let R : Matrix (Fin r) n K := fun a x₁ ↦ if h : idx a = 0 then
      v a fun k ↦ cast (congrArg X (Fin.eq_one_of_ne_zero k.val (h ▸ k.property)).symm) x₁ else
      u a ((Fin.eq_one_of_ne_zero (idx a) h).symm ▸ x₁)
    refine ⟨L, R, Matrix.ext fun x₀ x₁ ↦ ?_⟩
    have hx := congrFun hA (Fin.cases x₀ (Fin.cases x₁ finZeroElim)); change A x₀ x₁ = _ at hx
    rw [hx, Matrix.mul_apply]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [L, R]; generalize idx a = i, u a = ua, v a = va
    by_cases hi : i = 0
    · subst hi; simp only [↓reduceDIte]; exact congrArg (ua x₀ * va ·)
        (funext fun ⟨k, hk⟩ ↦ by obtain rfl := Fin.eq_one_of_ne_zero k hk; rfl)
    · obtain rfl := Fin.eq_one_of_ne_zero i hi; simp only [one_ne_zero, ↓reduceDIte]; rw [mul_comm]
      exact congrArg (· * ua x₁) (congrArg va (funext fun ⟨k, hk⟩ ↦ by obtain rfl := hk0 hk; rfl))
  · rintro ⟨L, R, rfl⟩
    exact ⟨fun _ ↦ 0, fun a x₀ ↦ L x₀ a, fun a z ↦ R a (z ⟨1, by simp⟩),
      funext fun x ↦ Matrix.mul_apply (M := L) (N := R) (i := (x 0 : m)) (k := (x 1 : n))⟩

/-- Over a field `K`, the coordinate slice rank of `A : Matrix m n K` equals `A.rank`. -/
theorem coordSliceRank_matrix {K : Type*} [Field K] {m n : Type u} [Finite n]
    (A : Matrix m n K) : coordSliceRank K
      (Fin.cases (motive := fun _ ↦ Type u) m (Fin.cases (motive := fun _ ↦ Type u) n finZeroElim))
      (fun x ↦ A (x 0) (x 1)) = A.rank :=
  le_antisymm (Nat.sInf_le ((hasCoordSliceRankAtMost_matrix_iff A _).mpr le_rfl))
    (le_csInf ⟨_, (hasCoordSliceRankAtMost_matrix_iff A _).mpr le_rfl⟩
      fun r hr ↦ (hasCoordSliceRankAtMost_matrix_iff A r).mp hr)
section PartitionRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (M : ι → Type*) [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
/-- `T : ⨂[R] i, M i` has partition rank `≤ 1` if it splits along some nontrivial `S : Set ι`. -/
def IsPartitionRankAtMostOne (T : ⨂[R] i, M i) : Prop :=
  ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧
    let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
    ∃ (u : ⨂[R] i : S, M i) (v : ⨂[R] i : (Sᶜ : Set ι), M i),
      subsetInsertEquiv R M S (u ⊗ₜ[R] v) = T

theorem isPartitionRankAtMostOne_def (T : ⨂[R] i, M i) : IsPartitionRankAtMostOne R M T ↔
    ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ let _ := Classical.decPred (· ∈ S)
      ∃ (u : ⨂[R] i : S, M i) (v : ⨂[R] i : (Sᶜ : Set ι), M i),
        subsetInsertEquiv R M S (u ⊗ₜ[R] v) = T := Iff.rfl

/-- Predicate asserting that `T : ⨂[R] i, M i` is a sum of `r` tensors of partition rank `≤ 1`. -/
def HasPartitionRankAtMost (r : ℕ) (T : ⨂[R] i, M i) : Prop :=
  ∃ f : Fin r → ⨂[R] i, M i, (∀ a, IsPartitionRankAtMostOne R M (f a)) ∧ ∑ a : Fin r, f a = T

theorem hasPartitionRankAtMost_def (r : ℕ) (T : ⨂[R] i, M i) : HasPartitionRankAtMost R M r T ↔
    ∃ f : Fin r → ⨂[R] i, M i, (∀ a, IsPartitionRankAtMostOne R M (f a)) ∧ ∑ a, f a = T := Iff.rfl

/-- Module-theoretic partition rank of `T : ⨂[R] i, M i`. -/
noncomputable def partitionRank (T : ⨂[R] i, M i) : ℕ := sInf {r | HasPartitionRankAtMost R M r T}

theorem partitionRank_def (T : ⨂[R] i, M i) :
    partitionRank R M T = sInf {r | HasPartitionRankAtMost R M r T} := Eq.symm rfl
end PartitionRankDefs
section PartitionRank
variable {R : Type*} [CommSemiring R] {ι : Type*} {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)]
section
variable [Nontrivial ι]
theorem IsSliceRankAtMostOne.isPartitionRankAtMostOne {T : ⨂[R] i, M i}
    (hT : IsSliceRankAtMostOne R M T) : IsPartitionRankAtMostOne R M T := by
  classical
  obtain ⟨i, u, w, rfl⟩ := isSliceRankAtMostOne_iff.mp hT; obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨{i}, ⟨i, rfl⟩, ⟨j, hj⟩, Subsingleton.elim (Classical.decPred (· ∈ ({i} : Set ι)))
    inferInstance ▸ ⟨_, w, subsetInsertEquiv_singleton_tmul i u w⟩⟩

theorem HasPartitionRankAtMost.mono {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {T : ⨂[R] i, M i}
    (hT : HasPartitionRankAtMost R M r₁ T) : HasPartitionRankAtMost R M r₂ T :=
  hasConeSumAtMost_mono isSliceRankAtMostOne_zero.isPartitionRankAtMostOne hr hT

theorem HasSliceRankAtMost.hasPartitionRankAtMost {r : ℕ} {T : ⨂[R] i, M i}
    (hT : HasSliceRankAtMost R M r T) : HasPartitionRankAtMost R M r T :=
  hasConeSumAtMost_map (AddMonoidHom.id _) (fun _ ↦ IsSliceRankAtMostOne.isPartitionRankAtMostOne)
    (hasSliceRankAtMost_iff_cone.mp hT)

theorem exists_hasPartitionRankAtMost (T : ⨂[R] i, M i) : ∃ r : ℕ, HasPartitionRankAtMost R M r T :=
  let ⟨r, hr⟩ := exists_hasSliceRankAtMost T; ⟨r, hr.hasPartitionRankAtMost⟩

theorem partitionRank_le_iff {T : ⨂[R] i, M i} {r : ℕ} :
    partitionRank R M T ≤ r ↔ HasPartitionRankAtMost R M r T :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {k | HasPartitionRankAtMost R M k T})
    (exists_hasPartitionRankAtMost T)).mono h, fun h ↦ Nat.sInf_le h⟩
end
/-- Rank hierarchy `partitionRank R M T ≤ sliceRank R M T` when `2 ≤ Fintype.card ι`. -/
theorem partitionRank_le_sliceRank [Fintype ι] (hι : 2 ≤ Fintype.card ι) (T : ⨂[R] i, M i) :
    partitionRank R M T ≤ sliceRank R M T := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  exact partitionRank_le_iff.mpr ((sliceRank_le_iff.mp le_rfl).hasPartitionRankAtMost)
end PartitionRank
section CoordPartitionRankDefs
variable (R : Type*) [CommSemiring R] {ι : Type*} (X : ι → Type*)
/-- Coordinate partition-rank-at-most-one predicate on `(∀ i, X i) → R`. -/
def IsCoordPartitionRankAtMostOne (T : (∀ i, X i) → R) : Prop :=
  ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧ ∃ (u : (∀ i : S, X i) → R)
    (v : (∀ i : (Sᶜ : Set ι), X i) → R), T = fun x ↦ u (fun i ↦ x i.val) * v (fun i ↦ x i.val)

theorem isCoordPartitionRankAtMostOne_def (T : (∀ i, X i) → R) :
    IsCoordPartitionRankAtMostOne R X T ↔ ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∃ (u : (∀ i : S, X i) → R) (v : (∀ i : (Sᶜ : Set ι), X i) → R),
        T = fun x ↦ u (fun i ↦ x i.val) * v (fun i ↦ x i.val) := Iff.rfl

/-- Predicate asserting that `T : (∀ i, X i) → R` is a sum of `r` partition-rank-one arrays. -/
def HasCoordPartitionRankAtMost (r : ℕ) (T : (∀ i, X i) → R) : Prop :=
  ∃ f : Fin r → ((∀ i, X i) → R), (∀ a, IsCoordPartitionRankAtMostOne R X (f a)) ∧ ∑ a, f a = T

theorem hasCoordPartitionRankAtMost_def (r : ℕ) (T : (∀ i, X i) → R) :
    HasCoordPartitionRankAtMost R X r T ↔ ∃ f : Fin r → ((∀ i, X i) → R),
      (∀ a, IsCoordPartitionRankAtMostOne R X (f a)) ∧ ∑ a, f a = T := Iff.rfl

/-- Coordinate partition rank of `T : (∀ i, X i) → R`. -/
noncomputable def coordPartitionRank (T : (∀ i, X i) → R) : ℕ :=
  sInf {r | HasCoordPartitionRankAtMost R X r T}

theorem coordPartitionRank_def (T : (∀ i, X i) → R) :
    coordPartitionRank R X T = sInf {r | HasCoordPartitionRankAtMost R X r T} := Eq.symm rfl
end CoordPartitionRankDefs
section CoordPartitionRank
variable {R : Type*} [CommSemiring R] {ι : Type*} {X : ι → Type*}
@[grind =] theorem isCoordPartitionRankAtMostOne_iff {T : (∀ i, X i) → R} :
    IsCoordPartitionRankAtMostOne R X T ↔ ∃ S : Set ι, S.Nonempty ∧ Sᶜ.Nonempty ∧
      ∃ (u : (∀ i : S, X i) → R) (v : (∀ i : (Sᶜ : Set ι), X i) → R),
        T = fun x ↦ u (fun i ↦ x i.val) * v (fun i ↦ x i.val) := Iff.rfl

@[grind =] theorem hasCoordPartitionRankAtMost_iff {r : ℕ} {T : (∀ i, X i) → R} :
    HasCoordPartitionRankAtMost R X r T ↔ ∃ f : Fin r → ((∀ i, X i) → R),
      (∀ a, IsCoordPartitionRankAtMostOne R X (f a)) ∧ ∑ a, f a = T := Iff.rfl

@[simp] theorem hasCoordPartitionRankAtMost_zero_iff {T : (∀ i, X i) → R} :
    HasCoordPartitionRankAtMost R X 0 T ↔ T = 0 :=
  hasConeSumAtMost_zero_iff

@[simp] theorem coordPartitionRank_zero : coordPartitionRank R X 0 = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasCoordPartitionRankAtMost_zero_iff.mpr rfl))
section
variable [Finite ι] [∀ i, Finite (X i)]
theorem isCoordPartitionRankAtMostOne_piFunEquiv_iff {T : ⨂[R] i, (X i → R)} :
    IsCoordPartitionRankAtMostOne R X (piFunEquiv (R := R) X T) ↔
      IsPartitionRankAtMostOne R (fun i ↦ X i → R) T := by
  rw [isCoordPartitionRankAtMostOne_iff, isPartitionRankAtMostOne_def]; constructor
  · rintro ⟨S, hS, hSc, u, v, huv⟩; let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
    exact ⟨S, hS, hSc, (piFunEquiv (R := R) (fun i : S ↦ X i)).symm u,
      (piFunEquiv (R := R) (fun i : (Sᶜ : Set ι) ↦ X i)).symm v, (piFunEquiv (R := R) X).injective
        (by rw [piFunEquiv_subsetInsertEquiv_tmul, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply, huv])⟩
  · rintro ⟨S, hS, hSc, huv⟩; let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
    rcases huv with ⟨u, v, rfl⟩
    exact ⟨S, hS, hSc, piFunEquiv (R := R) _ u, piFunEquiv (R := R) _ v,
      piFunEquiv_subsetInsertEquiv_tmul S u v⟩

theorem hasCoordPartitionRankAtMost_piFunEquiv_iff {r : ℕ} {T : ⨂[R] i, (X i → R)} :
    HasCoordPartitionRankAtMost R X r (piFunEquiv (R := R) X T) ↔
      HasPartitionRankAtMost R (fun i ↦ X i → R) r T :=
  hasConeSumAtMost_equiv_iff (piFunEquiv (R := R) X).toAddEquiv
    fun _ ↦ isCoordPartitionRankAtMostOne_piFunEquiv_iff

theorem hasPartitionRankAtMost_piFunEquiv_symm_iff {r : ℕ} {f : (∀ i, X i) → R} :
    HasPartitionRankAtMost R (fun i ↦ X i → R) r ((piFunEquiv (R := R) X).symm f) ↔
      HasCoordPartitionRankAtMost R X r f := by
  rw [← hasCoordPartitionRankAtMost_piFunEquiv_iff, LinearEquiv.apply_symm_apply]

@[simp] theorem coordPartitionRank_piFunEquiv (T : ⨂[R] i, (X i → R)) :
    coordPartitionRank R X (piFunEquiv (R := R) X T) = partitionRank R (fun i ↦ X i → R) T := by
  simp only [coordPartitionRank_def, partitionRank_def, hasCoordPartitionRankAtMost_piFunEquiv_iff]

@[simp] theorem partitionRank_piFunEquiv_symm (f : (∀ i, X i) → R) :
    partitionRank R (fun i ↦ X i → R) ((piFunEquiv (R := R) X).symm f) = coordPartitionRank R X f :=
  by rw [← coordPartitionRank_piFunEquiv (T := (piFunEquiv (R := R) X).symm f),
      LinearEquiv.apply_symm_apply]

theorem coordPartitionRank_le_iff [Nontrivial ι] {T : (∀ i, X i) → R} {r : ℕ} :
    coordPartitionRank R X T ≤ r ↔ HasCoordPartitionRankAtMost R X r T := by
  rw [← partitionRank_piFunEquiv_symm, partitionRank_le_iff,
    hasPartitionRankAtMost_piFunEquiv_symm_iff]

@[simp] theorem coordPartitionRank_eq_zero_iff [Nontrivial ι] {T : (∀ i, X i) → R} :
    coordPartitionRank R X T = 0 ↔ T = 0 := by
  rw [← Nat.le_zero, coordPartitionRank_le_iff, hasCoordPartitionRankAtMost_zero_iff]
end
theorem coordPartitionRank_le_coordSliceRank [Fintype ι] (hι : 2 ≤ Fintype.card ι)
    [∀ i, Finite (X i)] (T : (∀ i, X i) → R) :
    coordPartitionRank R X T ≤ coordSliceRank R X T := by
  rw [← partitionRank_piFunEquiv_symm, ← sliceRank_piFunEquiv_symm]
  exact partitionRank_le_sliceRank hι _

theorem coordSliceRank_le_tensorRank [Finite ι] [Nonempty ι] [∀ i, Finite (X i)]
    (T : (∀ i, X i) → R) :
    coordSliceRank R X T ≤ tensorRank R (fun i ↦ X i → R) ((piFunEquiv (R := R) X).symm T) := by
  rw [← sliceRank_piFunEquiv_symm]; exact sliceRank_le_tensorRank _
end CoordPartitionRank
/-- Predicate asserting that `S : Set (∀ i, X i)` is covered by `≤ r` coordinate hyperplanes. -/
def HasCoordSliceCoverAtMost {ι : Type*} (X : ι → Type*) (r : ℕ) (S : Set (∀ i, X i)) : Prop :=
  ∃ (idx : Fin r → ι) (val : ∀ a, X (idx a)), ∀ x ∈ S, ∃ a : Fin r, x (idx a) = val a

theorem hasCoordSliceCoverAtMost_def {ι : Type*} (X : ι → Type*) (r : ℕ)
    (S : Set (∀ i, X i)) : HasCoordSliceCoverAtMost X r S ↔
      ∃ (idx : Fin r → ι) (val : ∀ a, X (idx a)), ∀ x ∈ S, ∃ a : Fin r, x (idx a) = val a :=
  Iff.rfl

@[grind =] theorem hasCoordSliceCoverAtMost_iff {ι : Type*} {X : ι → Type*} {r : ℕ}
    {S : Set (∀ i, X i)} : HasCoordSliceCoverAtMost X r S ↔
      ∃ (idx : Fin r → ι) (val : ∀ a, X (idx a)), ∀ x ∈ S, ∃ a : Fin r, x (idx a) = val a :=
  Iff.rfl

@[simp] theorem hasCoordSliceCoverAtMost_zero_iff {ι : Type*} {X : ι → Type*}
    {S : Set (∀ i, X i)} : HasCoordSliceCoverAtMost X 0 S ↔ S = ∅ :=
  ⟨fun ⟨_, _, h⟩ ↦ Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
    let ⟨a, _⟩ := h x hx; Fin.elim0 a, fun h ↦ h ▸ ⟨Fin.elim0, fun a ↦ a.elim0, by simp⟩⟩

theorem HasCoordSliceCoverAtMost.mono {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Nonempty (X i)] {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {S : Set (∀ i, X i)}
    (h : HasCoordSliceCoverAtMost X r₁ S) : HasCoordSliceCoverAtMost X r₂ S := by
  rcases Nat.eq_zero_or_pos r₁ with rfl | hr₁
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; obtain ⟨v₀⟩ := ‹∀ i, Nonempty (X i)› i₀
    have hS : S = ∅ := hasCoordSliceCoverAtMost_zero_iff.mp h
    exact ⟨fun _ ↦ i₀, fun _ ↦ v₀, fun x hx ↦ (Set.notMem_empty x (hS ▸ hx)).elim⟩
  · rcases h with ⟨idx, val, hS⟩
    let f : Fin r₂ → Fin r₁ := fun a ↦ if ha : (a : ℕ) < r₁ then ⟨a, ha⟩ else ⟨0, hr₁⟩
    refine ⟨fun a ↦ idx (f a), fun a ↦ val (f a), fun x hx ↦ ?_⟩
    obtain ⟨a, ha⟩ := hS x hx
    have hfa : f ⟨a, lt_of_lt_of_le a.isLt hr⟩ = a := Fin.ext (by simp [f, a.isLt])
    exact ⟨⟨a, lt_of_lt_of_le a.isLt hr⟩, by dsimp only; rw [hfa]; exact ha⟩

/-- Minimum number of coordinate slices covering `S : Set (∀ i, X i)`. -/
noncomputable def minCoordSliceCover {ι : Type*} (X : ι → Type*) (S : Set (∀ i, X i)) : ℕ :=
  sInf {r | HasCoordSliceCoverAtMost X r S}

theorem minCoordSliceCover_def {ι : Type*} (X : ι → Type*) (S : Set (∀ i, X i)) :
    minCoordSliceCover X S = sInf {r | HasCoordSliceCoverAtMost X r S} := Eq.symm rfl

@[simp] theorem minCoordSliceCover_empty {ι : Type*} {X : ι → Type*} :
    minCoordSliceCover X ∅ = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl (hasCoordSliceCoverAtMost_zero_iff.mpr rfl))

private lemma exists_hasCoordSliceCoverAtMost {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Finite (X i)] (S : Set (∀ i, X i)) : ∃ r : ℕ, HasCoordSliceCoverAtMost X r S := by
  by_cases hE : ∃ i, IsEmpty (X i)
  · rcases hE with ⟨i, hi⟩; exact ⟨0, hasCoordSliceCoverAtMost_zero_iff.mpr
      (Set.eq_empty_iff_forall_notMem.mpr fun x _ ↦ hi.false (x i))⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›; have := Fintype.ofFinite (X i₀)
    let e := (Fintype.equivFin (X i₀)).symm
    exact ⟨Fintype.card (X i₀), fun _ ↦ i₀, e, fun x _ ↦ ⟨e.symm (x i₀), by simp⟩⟩

theorem minCoordSliceCover_le_iff {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] {S : Set (∀ i, X i)} {r : ℕ} :
    minCoordSliceCover X S ≤ r ↔ HasCoordSliceCoverAtMost X r S :=
  ⟨fun h ↦ (Nat.sInf_mem (s := {k | HasCoordSliceCoverAtMost X k S})
    (exists_hasCoordSliceCoverAtMost S)).mono h, fun h ↦ Nat.sInf_le h⟩

@[simp] theorem minCoordSliceCover_eq_zero_iff {ι : Type*} [Nonempty ι] {X : ι → Type*}
    [∀ i, Finite (X i)] {S : Set (∀ i, X i)} :
    minCoordSliceCover X S = 0 ↔ S = ∅ :=
  ⟨fun h ↦ hasCoordSliceCoverAtMost_zero_iff.mp
    (h ▸ Nat.sInf_mem (s := {k | HasCoordSliceCoverAtMost X k S})
      (exists_hasCoordSliceCoverAtMost S)), fun h ↦ h ▸ minCoordSliceCover_empty⟩

theorem HasCoordSliceCoverAtMost.hasCoordSliceRankAtMost {R : Type*} {ι : Type*} [CommSemiring R]
    {X : ι → Type*} {r : ℕ} {T : (∀ i, X i) → R}
    (hcov : HasCoordSliceCoverAtMost X r (Function.support T)) :
    HasCoordSliceRankAtMost R X r T := by
  classical
  induction r generalizing T with
  | zero =>
    exact (show T = 0 from funext fun x ↦ Classical.not_not.mp fun hx ↦ Set.notMem_empty x
      (hasCoordSliceCoverAtMost_zero_iff.mp hcov ▸ Function.mem_support.mpr hx)) ▸
      hasCoordSliceRankAtMost_zero_iff.mpr rfl
  | succ r ih =>
    rcases hcov with ⟨idx, val, hcov⟩
    let T₁ : (∀ i, X i) → R := fun x ↦ if x (idx 0) = val 0 then 0 else T x
    have hcov₁ : HasCoordSliceCoverAtMost X r (Function.support T₁) :=
      ⟨fun b ↦ idx b.succ, fun b ↦ val b.succ, fun x hx ↦ by
        obtain ⟨a, ha⟩ := hcov x (Function.mem_support.mpr fun h ↦ hx (by simp [T₁, h]))
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨b, rfl⟩
        · exact (hx (by simp [T₁, ha])).elim
        · exact ⟨b, ha⟩⟩
    have hsum : (T₁ + fun x ↦ (if x (idx 0) = val 0 then 1 else 0) *
        T (extendSlot (idx 0) (val 0) fun j ↦ x j.val)) = T := funext fun x ↦ by
      by_cases hx : x (idx 0) = val 0
      · simp [T₁, hx, hx ▸ extendSlot_eta (idx 0) x]
      · simp [T₁, hx]
    exact hsum ▸ (ih hcov₁).add ⟨fun _ ↦ idx 0, fun _ y ↦ if y = val 0 then 1 else 0,
      fun _ z ↦ T (extendSlot (idx 0) (val 0) z), by ext; simp⟩

theorem coordSliceRank_le_minCoordSliceCover_support {R : Type*} {ι : Type*} [CommSemiring R]
    [Nonempty ι] {X : ι → Type*} [∀ i, Finite (X i)] (T : (∀ i, X i) → R) :
    coordSliceRank R X T ≤ minCoordSliceCover X (Function.support T) :=
  Nat.sInf_le (Nat.sInf_mem (s := {r | HasCoordSliceCoverAtMost X r (Function.support T)})
    (exists_hasCoordSliceCoverAtMost (Function.support T))).hasCoordSliceRankAtMost

private lemma finrank_le_card_pivots {K : Type*} {α : Type*} [Field K] [Fintype α] [LinearOrder α]
    (U : Submodule K (α → K)) [DecidablePred fun p : α ↦ ∃ f ∈ U, f p ≠ 0 ∧ ∀ y < p, f y = 0] :
    Module.finrank K U ≤
      (Finset.univ.filter fun p : α ↦ ∃ f ∈ U, f p ≠ 0 ∧ ∀ y < p, f y = 0).card := by
  let P := Finset.univ.filter fun p : α ↦ ∃ f ∈ U, f p ≠ 0 ∧ ∀ y < p, f y = 0
  let res : U →ₗ[K] (P → K) := ⟨⟨fun f p ↦ f.val p.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine (LinearMap.finrank_le_finrank_of_injective (f := res) ?_).trans
    (by simp only [Module.finrank_pi, Fintype.card_coe]; exact le_rfl)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf; by_contra hf_ne
  have hex : ∃ x : α, f.val x ≠ 0 := by
    by_contra hall; push Not at hall; exact hf_ne (Subtype.ext (funext hall))
  classical
  let S : Finset α := Finset.univ.filter fun x ↦ f.val x ≠ 0
  have hS : S.Nonempty := let ⟨x, hx⟩ := hex; ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  let p₀ := S.min' hS; have hp₀_ne : f.val p₀ ≠ 0 := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hp₀_lt (y) (hy : y < p₀) : f.val y = 0 := by
    by_contra h; exact not_le.mpr hy (Finset.min'_le S y (Finset.mem_filter.mpr ⟨by simp, h⟩))
  exact hp₀_ne (congrFun (LinearMap.mem_ker.mp hf)
    ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ p₀, f.val, f.property, hp₀_ne, hp₀_lt⟩⟩)

private def piSplitSlotEquiv {ι : Type*} [DecidableEq ι] (X : ι → Type*) (i : ι) :
    (X i × ∀ k : ({i}ᶜ : Set ι), X k) ≃ ∀ m, X m :=
  ⟨fun yw ↦ extendSlot i yw.1 yw.2, fun z ↦ (z i, fun k ↦ z k.val), fun yw ↦
    Prod.ext (extendSlot_self i yw.1 yw.2) (funext (extendSlot_ne i yw.1 yw.2)), extendSlot_eta i⟩

/-- **Sawin–Tao antichain slice-rank theorem**: if `Function.support T` is an antichain for the
product partial order, then `coordSliceRank K X T = minCoordSliceCover X (Function.support T)`. -/
theorem coordSliceRank_eq_minCoordSliceCover_of_isAntichain {K : Type*} {ι : Type*} [Field K]
    [Finite ι] [Nonempty ι] {X : ι → Type*} [∀ i, Finite (X i)] [∀ i, LinearOrder (X i)]
    {T : (∀ i, X i) → K} (hanti : IsAntichain (· ≤ ·) (Function.support T)) :
    coordSliceRank K X T = minCoordSliceCover X (Function.support T) := by
  classical
  cases nonempty_fintype ι; have : ∀ i, Fintype (X i) := fun i ↦ Fintype.ofFinite (X i)
  refine le_antisymm (coordSliceRank_le_minCoordSliceCover_support T) ?_
  rcases hasCoordSliceRankAtMost_iff_sum_le.mp
    ((coordSliceRank_le_iff (R := K) (X := X) (T := T)).mp le_rfl) with ⟨cnt, hcnt, u, v, hT⟩
  let Φ (i) : (X i → K) →ₗ[K] (Fin (cnt i) → K) :=
    ⟨⟨fun f j ↦ ∑ y, f y * u i j y, fun _ _ ↦ by ext j; simp [add_mul, Finset.sum_add_distrib]⟩,
      fun _ _ ↦ by ext j; simp [mul_assoc, Finset.mul_sum]⟩
  let P (i) := Finset.univ.filter fun p ↦ ∃ f ∈ LinearMap.ker (Φ i), f p ≠ 0 ∧ ∀ y < p, f y = 0
  let Q (i) := Finset.univ \ P i; have hQ_le (i : ι) : (Q i).card ≤ cnt i := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Φ i); rw [Module.finrank_pi] at hrn
    have hran : Module.finrank K (LinearMap.range (Φ i)) ≤ cnt i :=
      (Submodule.finrank_le _).trans (by simp)
    have hpiv : Module.finrank K (LinearMap.ker (Φ i)) ≤ (P i).card :=
      finrank_le_card_pivots (LinearMap.ker (Φ i))
    have hsdiff : (Q i).card + (P i).card = Fintype.card (X i) := by
      simpa [Q] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P i))
    omega
  have hcover_mem (x) (hx : x ∈ Function.support T) : ∃ i : ι, x i ∈ Q i := by
    by_contra hno; push Not at hno; have hxP (i) : x i ∈ P i := by
      by_contra h; exact hno i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h⟩)
    choose f hfU hf_ne hf_lt using fun i ↦ (Finset.mem_filter.mp (hxP i)).2
    have hzero : (∑ z : ∀ i, X i, T z * ∏ i : ι, f i (z i)) = 0 := by
      simp_rw [hT, Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← (piSplitSlotEquiv X i).sum_comp, Fintype.sum_prod_type]
      have hker : ∑ y : X i, f i y * u i j y = 0 := congrFun (LinearMap.mem_ker.mp (hfU i)) j
      rw [← zero_mul (∑ w : ∀ k : ({i}ᶜ : Set ι), X k, v i j w * ∏ k, f k.val (w k)), ← hker,
        Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [piSplitSlotEquiv, Equiv.coe_fn_mk]; rw [extendSlot_self,
        funext (extendSlot_ne i y w), prod_compl_singleton _ i, extendSlot_self,
        Finset.prod_congr rfl fun k _ ↦ congrArg (f k.val) (extendSlot_ne i y w k)]; ring
    have hsingle : (∑ z : ∀ i, X i, T z * ∏ i : ι, f i (z i)) = T x * ∏ i : ι, f i (x i) := by
      refine Finset.sum_eq_single x (fun z _ hzx ↦ ?_) (by simp)
      by_contra hzne; have hfz (i : ι) : f i (z i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hzne) i (Finset.mem_univ i)
      exact hanti hx (Function.mem_support.mpr (left_ne_zero_of_mul hzne)) hzx.symm fun i ↦
        le_of_not_gt fun hlt ↦ hfz i (hf_lt i (z i) hlt)
    exact mul_ne_zero (Function.mem_support.mp hx)
      (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hf_ne i) (hsingle ▸ hzero)
  let e : Fin (∑ i : ι, (Q i).card) ≃ Σ i : ι, Q i := (Fintype.equivOfCardEq (by simp)).symm
  have hcov_s : HasCoordSliceCoverAtMost X (∑ i : ι, (Q i).card) (Function.support T) :=
    ⟨fun a ↦ (e a).1, fun a ↦ (e a).2.val, fun x hx ↦ let ⟨i, hi⟩ := hcover_mem x hx
      ⟨e.symm ⟨i, ⟨x i, hi⟩⟩, by dsimp only; rw [e.apply_symm_apply]⟩⟩
  exact (Nat.sInf_le hcov_s).trans ((Finset.sum_le_sum fun i _ ↦ hQ_le i).trans hcnt)

private lemma minCoordSliceCover_eq_two {ι : Type*} {X : ι → Type*} {S : Set (∀ i, X i)}
    (h2 : HasCoordSliceCoverAtMost X 2 S) (hex : ∀ (i : ι) (v : X i), ∃ x ∈ S, x i ≠ v)
    (hne : S.Nonempty) : minCoordSliceCover X S = 2 := by
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨2, h2⟩ fun r hr ↦ ?_)
  match r with
  | 0 => exact (hne.ne_empty (hasCoordSliceCoverAtMost_zero_iff.mp hr)).elim
  | 1 =>
    rcases hr with ⟨idx, val, h⟩; obtain ⟨x, hx, hne⟩ := hex (idx 0) (val 0)
    obtain ⟨a, ha⟩ := h x hx; exact (hne (Fin.eq_zero a ▸ ha)).elim
  | _ + 2 => omega

/-- Weight-one `3`-tensor on `Fin 3 → Fin 2`: antichain support with `coordSliceRank = 2`. -/
theorem coordSliceRank_antichain_fin_three_eq_two (K : Type*) [Field K] :
    let W : (Fin 3 → Fin 2) → K := fun x ↦ if (x 0).val + (x 1).val + (x 2).val = 1 then 1 else 0
    IsAntichain (· ≤ ·) (Function.support W) ∧ coordSliceRank K (fun _ : Fin 3 ↦ Fin 2) W = 2 ∧
      minCoordSliceCover (fun _ : Fin 3 ↦ Fin 2) (Function.support W) = 2 := by
  intro W; let S : Set (Fin 3 → Fin 2) := {x | (x 0).val + (x 1).val + (x 2).val = 1}
  have hsupp : Function.support W = S := by ext x; simp [W, S]
  have hanti : IsAntichain (· ≤ ·) (Function.support W) := fun x hx y hy ↦
    (by decide : ∀ a b : Fin 3 → Fin 2, a ∈ S → b ∈ S → a ≠ b → ¬ a ≤ b) x y (hsupp ▸ hx)
      (hsupp ▸ hy)
  have hex : ∀ (i : Fin 3) (v : Fin 2), ∃ x : Fin 3 → Fin 2, x ∈ S ∧ x i ≠ v := by decide
  have hmin : minCoordSliceCover (fun _ : Fin 3 ↦ Fin 2) (Function.support W) = 2 :=
    hsupp ▸ minCoordSliceCover_eq_two ⟨fun _ ↦ 0, fun a ↦ a, fun x _ ↦ ⟨x 0, rfl⟩⟩ hex
      ⟨![1, 0, 0], by decide⟩
  exact ⟨hanti, (coordSliceRank_eq_minCoordSliceCover_of_isAntichain hanti).trans hmin, hmin⟩

/-- All-ones array on `Fin 2 → Fin 2`: `coordSliceRank = 1 < 2 = minCoordSliceCover`. -/
theorem coordSliceRank_const_lt_minCoordSliceCover (K : Type*) [Field K] :
    let J : (Fin 2 → Fin 2) → K := fun _ ↦ 1
    coordSliceRank K (fun _ : Fin 2 ↦ Fin 2) J = 1 ∧
      minCoordSliceCover (fun _ : Fin 2 ↦ Fin 2) (Function.support J) = 2 := by
  intro J; have hrk_eq : coordSliceRank K (fun _ : Fin 2 ↦ Fin 2) J = 1 := le_antisymm
    (coordSliceRank_le_iff.mpr ⟨fun _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ 1, by ext; simp [J]⟩)
    (Nat.pos_of_ne_zero (coordSliceRank_eq_zero_iff.not.mpr fun h ↦
      one_ne_zero (congrFun h (fun _ ↦ 0))))
  have hex : ∀ (i : Fin 2) (v : Fin 2), ∃ x : Fin 2 → Fin 2, x i ≠ v := by decide
  have hsupp : Function.support J = Set.univ := by ext x; simp [J]
  rw [hsupp]; exact ⟨hrk_eq, minCoordSliceCover_eq_two ⟨fun _ ↦ 0, fun a ↦ a, fun x _ ↦ ⟨x 0, rfl⟩⟩
    (fun i v ↦ let ⟨x, hx⟩ := hex i v; ⟨x, trivial, hx⟩) Set.univ_nonempty⟩

section TaoDiagonal

private lemma exists_mem_support_card_ge_finrank {I K : Type*} [Field K] [DecidableEq K] [Fintype I]
    (V : Submodule K (I → K)) :
    ∃ c ∈ V, Module.finrank K V ≤ (Finset.univ.filter fun x : I ↦ c x ≠ 0).card := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ c ∈ V, (Finset.univ.filter fun x : I ↦ c x ≠ 0).card = k
  let k₀ : ℕ := Nat.findGreatest P (Fintype.card I)
  rcases Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨0, V.zero_mem, by simp⟩ with
    ⟨c, hcV, hc_card⟩
  have hc_max (c') (hc' : c' ∈ V) : (Finset.univ.filter fun x : I ↦ c' x ≠ 0).card ≤ k₀ :=
    Nat.le_findGreatest ((Finset.card_filter_le _ _).trans_eq Finset.card_univ) ⟨c', hc', rfl⟩
  let S : Finset I := Finset.univ.filter fun x : I ↦ c x ≠ 0
  refine ⟨c, hcV, ?_⟩; change Module.finrank K V ≤ S.card; by_contra hlt; push Not at hlt
  let ρ : V →ₗ[K] ({x // x ∈ S} → K) := ⟨⟨fun v s ↦ v.val s.val, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  have hker_pos : 0 < Module.finrank K (LinearMap.ker ρ) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ρ
    have h2 : Module.finrank K (LinearMap.range ρ) ≤ S.card := (Submodule.finrank_le _).trans_eq
      ((Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe S))
    omega
  have hker_ne : LinearMap.ker ρ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hv_zero (x) (hx : x ∈ S) : v.val x = 0 := congrFun hv_ker ⟨x, hx⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : I, v.val x₀ ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (Subtype.ext (funext hall))
  have hx₀_notMem : x₀ ∉ S := fun hx₀S ↦ hx₀ (hv_zero x₀ hx₀S)
  have hc_x₀ : c x₀ = 0 := by
    by_contra hne; exact hx₀_notMem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
  let S' : Finset I := Finset.univ.filter fun x : I ↦ (c + v.val) x ≠ 0
  have hsub : S ⊂ S' := Finset.ssubset_iff_subset_ne.mpr
    ⟨fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp [Pi.add_apply, hv_zero x hx, (Finset.mem_filter.mp hx).2]⟩,
      fun heq ↦ hx₀_notMem (heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simp [Pi.add_apply, hc_x₀, hx₀]⟩)⟩
  have hcard_lt : S.card < S'.card := Finset.card_lt_card hsub
  have hcard_le : S'.card ≤ S.card := hc_card.symm ▸ hc_max (c + v.val) (V.add_mem hcV v.property)
  omega

/-- Over any field `K` and finite index type `I`, every `K`-linear subspace `V ≤ (I → K)` contains
a vector `c ∈ V` whose support has cardinality at least `Module.finrank K V`. -/
theorem exists_mem_ncard_support_ge_finrank {I K : Type*} [Field K] [Finite I]
    (V : Submodule K (I → K)) :
    ∃ c ∈ V, Module.finrank K V ≤ (Function.support c).ncard := by
  classical
  cases nonempty_fintype I
  obtain ⟨c, hcV, hcard⟩ := exists_mem_support_card_ge_finrank V
  refine ⟨c, hcV, hcard.trans_eq ?_⟩
  have hEq : ((Finset.univ.filter fun x : I ↦ c x ≠ 0 : Finset I) : Set I) =
      Function.support c := by ext x; simp [Function.mem_support]
  rw [← Set.ncard_coe_finset, hEq]

private lemma card_le_of_isDiagonal_two {I K : Type*} [Field K] [Fintype I]
    {T : (Fin 2 → I) → K} {r : ℕ} (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin 2 → I, T u ≠ 0 → ∀ i j : Fin 2, u i = u j)
    (hr : HasCoordSliceRankAtMost K (fun _ : Fin 2 ↦ I) r T) :
    Fintype.card I ≤ r := by
  classical
  let A : Matrix I I K := Matrix.diagonal fun x ↦ T fun _ ↦ x
  let X : Fin 2 → Type _ := Fin.cases I (Fin.cases I finZeroElim)
  let e : ∀ i : Fin 2, X i ≃ I :=
    Fin.cases (Equiv.refl I) (Fin.cases (Equiv.refl I) finZeroElim)
  have hdiag_eval (a b : I) : A a b = if a = b then T (fun _ ↦ a) else 0 :=
    Matrix.diagonal_apply _ _ _
  have hT_eq : (fun x : ∀ i, X i ↦ T (fun i ↦ e i (x i))) = fun x ↦ A (x 0) (x 1) := by
    ext x; rw [show A (x 0) (x 1) = A (e 0 (x 0)) (e 1 (x 1)) from rfl, hdiag_eval]
    split_ifs with h01
    · have hconst : (fun i ↦ e i (x i)) = fun _ ↦ e 0 (x 0) := by
        ext i; fin_cases i
        · rfl
        · exact h01.symm
      rw [hconst]
    · by_contra hne; exact h01 (hoff (fun i ↦ e i (x i)) hne 0 1)
  have hM := (hasCoordSliceRankAtMost_comp_equiv_iff (R := K) e).mpr hr
  rw [hT_eq, hasCoordSliceRankAtMost_matrix_iff A r] at hM
  have hrank : A.rank = Fintype.card I := by
    rw [Matrix.rank_diagonal]
    exact Fintype.card_congr ⟨Subtype.val, fun x ↦ ⟨x, hdiag x⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  omega

private lemma card_le_of_isDiagonal_add_two (k : ℕ) {I K : Type*} [Field K] [Fintype I]
    {T : (Fin (k + 2) → I) → K} {r : ℕ} (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin (k + 2) → I, T u ≠ 0 → ∀ i j : Fin (k + 2), u i = u j)
    (hr : HasCoordSliceRankAtMost K (fun _ : Fin (k + 2) ↦ I) r T) :
    Fintype.card I ≤ r := by
  induction k generalizing I r with
  | zero => exact card_le_of_isDiagonal_two hdiag hoff hr
  | succ k ih =>
    classical
    let d' : ℕ := k + 2
    change ∀ u : Fin (d' + 1) → I, T u ≠ 0 → ∀ i j : Fin (d' + 1), u i = u j at hoff
    change HasCoordSliceRankAtMost K (fun _ : Fin (d' + 1) ↦ I) r T at hr
    rcases hr with ⟨idx, u, v, hT⟩
    let A₀ : Finset (Fin r) := Finset.univ.filter fun a : Fin r ↦ idx a = 0
    let A' : Finset (Fin r) := Finset.univ.filter fun a : Fin r ↦ idx a ≠ 0
    have hcard_part : A₀.card + A'.card = r := by
      simpa [A₀, A'] using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin r))) (fun a : Fin r ↦ idx a = 0)
    let Φ : (I → K) →ₗ[K] (A₀ → K) :=
      ⟨⟨fun c a ↦ ∑ x : I, c x * u a.val x,
          fun _ _ ↦ by ext a; simp [add_mul, Finset.sum_add_distrib]⟩,
        fun _ _ ↦ by ext a; simp [mul_assoc, ← Finset.mul_sum]⟩
    have hrank_nullity : Fintype.card I ≤ A₀.card + Module.finrank K (LinearMap.ker Φ) := by
      have h1 := LinearMap.finrank_range_add_finrank_ker Φ
      have hdom : Module.finrank K (I → K) = Fintype.card I := Module.finrank_fintype_fun_eq_card K
      have hcod : Module.finrank K (LinearMap.range Φ) ≤ A₀.card :=
        (Submodule.finrank_le _).trans_eq
          ((Module.finrank_fintype_fun_eq_card K).trans (Fintype.card_coe A₀))
      omega
    obtain ⟨c, hcV, hfinrank_le_U⟩ := exists_mem_support_card_ge_finrank (LinearMap.ker Φ)
    let U : Finset I := Finset.univ.filter fun x : I ↦ c x ≠ 0
    have hU_eq : U.card = (Finset.univ.filter fun x : I ↦ c x ≠ 0).card := rfl
    let J := {x : I // x ∈ U}
    let extW (x : I) (w : Fin d' → J) : Fin (d' + 1) → I := Fin.cons x (fun q ↦ (w q).val)
    let T' : (Fin d' → J) → K := fun w ↦ ∑ x : I, c x * T (extW x w)
    have hdiag' : ∀ y : J, T' (fun _ ↦ y) ≠ 0 := fun y ↦ by
      have hcy : c y.val ≠ 0 := (Finset.mem_filter.mp y.property).2
      have hsum : T' (fun _ ↦ y) = c y.val * T (fun _ ↦ y.val) := by
        simp only [T']; rw [Finset.sum_eq_single y.val]
        · congr 2; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
        · intro x _ hxy
          have h0 : T (extW x (fun _ ↦ y)) = 0 := by
            by_contra hne
            have heq := hoff (extW x (fun _ ↦ y)) hne 0 (Fin.succ 0)
            dsimp only [extW] at heq; rw [Fin.cons_zero, Fin.cons_succ] at heq; exact hxy heq
          rw [h0, mul_zero]
        · intro hmem; exact absurd (Finset.mem_univ y.val) hmem
      rw [hsum]; exact mul_ne_zero hcy (hdiag y.val)
    have hoff' : ∀ w : Fin d' → J, T' w ≠ 0 → ∀ i j : Fin d', w i = w j := fun w hw i j ↦ by
      obtain ⟨x, -, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      have heq := hoff (extW x w) (right_ne_zero_of_mul hxne) (Fin.succ i) (Fin.succ j)
      dsimp only [extW] at heq; rw [Fin.cons_succ, Fin.cons_succ] at heq; exact Subtype.ext heq
    let S' : Fin r → (Fin d' → J) → K := fun a w ↦
      ∑ x : I, c x * (u a (extW x w (idx a)) * v a (fun j ↦ extW x w j.val))
    have hT'_eq : T' = ∑ a ∈ A', S' a := by
      ext w; simp only [T', S', Finset.sum_apply]
      have hsplit : ∑ x : I, c x * T (extW x w) = (∑ a ∈ A₀, S' a w) + (∑ a ∈ A', S' a w) := by
        calc ∑ x : I, c x * T (extW x w)
            = ∑ x : I, ∑ a : Fin r,
                c x * (u a (extW x w (idx a)) * v a (fun j ↦ extW x w j.val)) := by
              simp_rw [hT, Finset.mul_sum]
          _ = ∑ a : Fin r, S' a w := Finset.sum_comm
          _ = _ := by
              rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin r ↦ idx a = 0)]
      rw [hsplit]
      have hzero : ∑ a ∈ A₀, S' a w = 0 := by
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hμ0 : idx a = 0 := (Finset.mem_filter.mp ha).2
        have hc0 : ∑ x : I, c x * u a x = 0 := congrFun hcV ⟨a, ha⟩
        let w₀ : {j : Fin (d' + 1) // j ≠ idx a} → I :=
            fun j ↦ (w (j.val.pred (hμ0 ▸ j.property))).val
        have hconst (x : I) :
            u a (extW x w (idx a)) * v a (fun j ↦ extW x w j.val) = u a x * v a w₀ := by
          congr 1
          · dsimp only [extW]; rw [hμ0, Fin.cons_zero]
          · congr 1; ext j; dsimp only [extW, w₀]
            conv_lhs => rw [← Fin.succ_pred j.val (hμ0 ▸ j.property)]
            rw [Fin.cons_succ]
        calc S' a w = ∑ x : I, c x * (u a x * v a w₀) := by simp_rw [S', hconst]
          _ = (∑ x : I, c x * u a x) * v a w₀ := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
          _ = 0 := by rw [hc0, zero_mul]
      rw [hzero, zero_add]
    have hS'_slice : ∀ a ∈ A', IsCoordSliceRankAtMostOne K (fun _ : Fin d' ↦ J) (S' a) := by
      intro a ha; have hμ_ne : idx a ≠ 0 := (Finset.mem_filter.mp ha).2
      let i' : Fin d' := (idx a).pred hμ_ne
      have hi'_succ : Fin.succ i' = idx a := Fin.succ_pred (idx a) hμ_ne
      refine ⟨i', fun y ↦ u a y.val, fun w₀ ↦ ∑ x : I, c x * v a fun j ↦
        if hj0 : j.val = 0 then x else (w₀ ⟨j.val.pred hj0, fun hqi ↦ j.property (by
          change j.val =
              idx a; rw [← Fin.succ_pred j.val hj0, hqi, hi'_succ])⟩).val, funext fun w ↦ ?_⟩
      simp only [S', Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      have h1 : extW x w (idx a) = (w i').val := by
          dsimp only [extW]; rw [← hi'_succ, Fin.cons_succ]
      have h2 : (fun j : ({idx a}ᶜ : Set (Fin (d' + 1))) ↦ extW x w j.val) =
          (fun j : ({idx a}ᶜ : Set (Fin (d' + 1))) ↦
            if hj0 : j.val = 0 then x else (w (j.val.pred hj0)).val) := by
        ext j; split_ifs with hj0
        · dsimp only [extW]; rw [hj0, Fin.cons_zero]
        · dsimp only [extW]; conv_lhs => rw [← Fin.succ_pred j.val hj0]
          rw [Fin.cons_succ]
      rw [h1, h2]; ring
    have hr' : HasCoordSliceRankAtMost K (fun _ : Fin d' ↦ J) A'.card T' :=
      hT'_eq ▸ hasCoordSliceRankAtMost_sum_of_isCoordSliceRankAtMostOne A' hS'_slice
    have hU_le : U.card ≤ A'.card := by
      have hcardJ := ih hdiag' hoff' hr'; rwa [Fintype.card_coe] at hcardJ
    omega

/-- **Tao's Diagonal Tensor Slice Rank Theorem**: over any field `K` and finite index type `I`, if
an order-`d` tensor `T : (Fin d → I) → K` (`2 ≤ d`) has nonzero diagonal entries and vanishes off
the diagonal, then every coordinate slice-rank upper bound `r` of `T` satisfies
`Fintype.card I ≤ r`. -/
theorem HasCoordSliceRankAtMost.card_le_of_isDiagonal {d : ℕ} (hd : 2 ≤ d) {I K : Type*}
    [Field K] [Fintype I] {T : (Fin d → I) → K} {r : ℕ} (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, T u ≠ 0 → ∀ i j : Fin d, u i = u j)
    (hr : HasCoordSliceRankAtMost K (fun _ : Fin d ↦ I) r T) :
    Fintype.card I ≤ r := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  exact card_le_of_isDiagonal_add_two k hdiag hoff hr

/-- Over any field `K` and finite index type `I`, every order-`d` diagonal tensor
`T : (Fin d → I) → K` (`2 ≤ d`) with nonzero diagonal entries has exact coordinate slice rank
`Fintype.card I`. -/
theorem coordSliceRank_eq_card_of_isDiagonal {d : ℕ} (hd : 2 ≤ d) {I K : Type*} [Field K]
    [Fintype I] {T : (Fin d → I) → K} (hdiag : ∀ x : I, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, T u ≠ 0 → ∀ i j : Fin d, u i = u j) :
    coordSliceRank K (fun _ : Fin d ↦ I) T = Fintype.card I := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine le_antisymm (coordSliceRank_le_card ⟨0, by omega⟩ T) ?_
  exact (coordSliceRank_le_iff.mp le_rfl).card_le_of_isDiagonal hd hdiag hoff

/-- **Diagonal Subtensor Lower Bound**: if `T : (Fin d → I) → K` (`2 ≤ d`) restricts to a diagonal
tensor with nonzero diagonal entries on `S : Finset I`, then every coordinate slice-rank upper
bound `r` of `T` satisfies `S.card ≤ r`. -/
theorem HasCoordSliceRankAtMost.finset_card_le_of_isDiagonalOn {d : ℕ} (hd : 2 ≤ d) {I K : Type*}
    [Field K] {S : Finset I} {T : (Fin d → I) → K} {r : ℕ} (hdiag : ∀ x ∈ S, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, (∀ i : Fin d, u i ∈ S) → T u ≠ 0 → ∀ i j : Fin d, u i = u j)
    (hr : HasCoordSliceRankAtMost K (fun _ : Fin d ↦ I) r T) :
    S.card ≤ r := by
  have hrS := hr.comp (fun _ : Fin d ↦ (Subtype.val : {x : I // x ∈ S} → I))
  have hcard := hrS.card_le_of_isDiagonal hd (fun x ↦ hdiag x.val x.property)
    fun u hne i j ↦ Subtype.ext (hoff (fun k ↦ (u k).val) (fun k ↦ (u k).property) hne i j)
  rwa [Fintype.card_coe] at hcard

/-- If `T : (Fin d → I) → K` (`2 ≤ d`, `[Finite I]`) restricts to a diagonal tensor with nonzero
diagonal entries on `S : Finset I`, then `S.card ≤ coordSliceRank K (fun _ : Fin d ↦ I) T`. -/
theorem finset_card_le_coordSliceRank_of_isDiagonalOn {d : ℕ} (hd : 2 ≤ d) {I K : Type*}
    [Field K] [Finite I] {S : Finset I} {T : (Fin d → I) → K}
    (hdiag : ∀ x ∈ S, T (fun _ ↦ x) ≠ 0)
    (hoff : ∀ u : Fin d → I, (∀ i : Fin d, u i ∈ S) → T u ≠ 0 → ∀ i j : Fin d, u i = u j) :
    S.card ≤ coordSliceRank K (fun _ : Fin d ↦ I) T := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact (coordSliceRank_le_iff.mp le_rfl).finset_card_le_of_isDiagonalOn hd hdiag hoff

end TaoDiagonal

section CoDiagonalDefs

/-- The order-`d` *co-diagonal binary tensor* on `Fin d → Fin 2`, equal to `0` on constant tuples
and `1` on all nonconstant tuples. -/
@[expose] def coDiagonalTensor (d : ℕ) (R : Type*) [Zero R] [One R] : (Fin d → Fin 2) → R :=
  fun u ↦ if ∀ i j : Fin d, u i = u j then 0 else 1

theorem coDiagonalTensor_def (d : ℕ) (R : Type*) [Zero R] [One R] :
    coDiagonalTensor d R = fun u ↦ if ∀ i j : Fin d, u i = u j then 0 else 1 := rfl

@[simp, grind =] theorem coDiagonalTensor_apply (d : ℕ) (R : Type*) [Zero R] [One R]
    (u : Fin d → Fin 2) :
    coDiagonalTensor d R u = if ∀ i j : Fin d, u i = u j then 0 else 1 := rfl

/-- The co-diagonal binary tensor vanishes on constant tuples. -/
theorem coDiagonalTensor_const (d : ℕ) (R : Type*) [Zero R] [One R] (x : Fin 2) :
    coDiagonalTensor d R (fun _ ↦ x) = 0 := by simp

theorem coDiagonalTensor_eq_one_of_ne {d : ℕ} (R : Type*) [Zero R] [One R]
    {u : Fin d → Fin 2} {i j : Fin d} (hij : u i ≠ u j) :
    coDiagonalTensor d R u = 1 := by
  rw [coDiagonalTensor_apply]; split_ifs with hall
  · exact absurd (hall i j) hij
  · rfl

end CoDiagonalDefs

section CoDiagonalSemiring

variable {d : ℕ} {R : Type*} [CommSemiring R] [Nontrivial R]

/-- For `2 ≤ d` over any nontrivial commutative semiring `R`, `coDiagonalTensor d R` does not have
coordinate slice rank at most one. -/
theorem not_isCoordSliceRankAtMostOne_coDiagonalTensor (hd : 2 ≤ d) :
    ¬ IsCoordSliceRankAtMostOne R (fun _ : Fin d ↦ Fin 2) (coDiagonalTensor d R) := by
  rintro ⟨i, f, g, hfg⟩; classical
  let j₀ : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hj₀ : j₀ ≠ i := by
    intro heq; have hval := congrArg Fin.val heq
    by_cases hi0 : i.val = 0
    · simp [j₀, hi0] at hval
    · simp [j₀, hi0] at hval; exact hi0 hval.symm
  have h00 : f 0 * g (fun _ ↦ 0) = 0 := by simpa using (congrFun hfg (fun _ ↦ 0)).symm
  let u₁₀ : Fin d → Fin 2 := fun j ↦ if j = i then 1 else 0
  have h10 : f 1 * g (fun _ ↦ 0) = 1 := by
    have hval : coDiagonalTensor d R u₁₀ = 1 :=
      coDiagonalTensor_eq_one_of_ne R (i := i) (j := j₀) (by simp [u₁₀, hj₀])
    have h := (congrFun hfg u₁₀).symm.trans hval
    have hrest : (fun j : ({i}ᶜ : Set (Fin d)) ↦ u₁₀ j.val) = fun _ ↦ 0 := by
      ext j; simp only [u₁₀]; split_ifs with hj
      · exact absurd hj j.property
      · rfl
    simpa [u₁₀, hrest] using h
  let u₀₁ : Fin d → Fin 2 := fun j ↦ if j = i then 0 else 1
  have h01 : f 0 * g (fun _ ↦ 1) = 1 := by
    have hval : coDiagonalTensor d R u₀₁ = 1 :=
      coDiagonalTensor_eq_one_of_ne R (i := i) (j := j₀) (by simp [u₀₁, hj₀])
    have h := (congrFun hfg u₀₁).symm.trans hval
    have hrest : (fun j : ({i}ᶜ : Set (Fin d)) ↦ u₀₁ j.val) = fun _ ↦ 1 := by
      ext j; simp only [u₀₁]; split_ifs with hj
      · exact absurd hj j.property
      · rfl
    simpa [u₀₁, hrest] using h
  have hone_eq_zero : (1 : R) = 0 := calc
    (1 : R) = f 0 * g (fun _ ↦ 1) := h01.symm
    _ = ((f 1 * g (fun _ ↦ 0)) * f 0) * g (fun _ ↦ 1) := by rw [h10, one_mul]
    _ = (f 1 * (f 0 * g (fun _ ↦ 0))) * g (fun _ ↦ 1) := by ring
    _ = (f 1 * 0) * g (fun _ ↦ 1) := by rw [h00]
    _ = 0 := by simp
  exact one_ne_zero hone_eq_zero

/-- For `2 ≤ d` over any nontrivial commutative semiring `R`, the co-diagonal binary tensor
`coDiagonalTensor d R` has exact coordinate slice rank `2`. -/
theorem coordSliceRank_coDiagonalTensor (hd : 2 ≤ d) :
    coordSliceRank R (fun _ : Fin d ↦ Fin 2) (coDiagonalTensor d R) = 2 := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hle : coordSliceRank R (fun _ : Fin d ↦ Fin 2) (coDiagonalTensor d R) ≤ 2 := by
    simpa using coordSliceRank_le_card ⟨0, by omega⟩ (coDiagonalTensor d R)
  have hne_tensor : coDiagonalTensor d R ≠ 0 := by
    intro hzero; let u : Fin d → Fin 2 := fun j ↦ if j = ⟨0, by omega⟩ then 1 else 0
    have hu1 : coDiagonalTensor d R u = 1 := by
      refine coDiagonalTensor_eq_one_of_ne R (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) ?_
      have h10 : (⟨1, by omega⟩ : Fin d) ≠ ⟨0, by omega⟩ :=
        fun h ↦ by simpa using congrArg Fin.val h
      simp [u, h10]
    exact one_ne_zero (hu1.symm.trans (congrFun hzero u))
  have hne0 : coordSliceRank R (fun _ : Fin d ↦ Fin 2) (coDiagonalTensor d R) ≠ 0 :=
    mt coordSliceRank_eq_zero_iff.mp hne_tensor
  have hne1 : coordSliceRank R (fun _ : Fin d ↦ Fin 2) (coDiagonalTensor d R) ≠ 1 := fun h1 ↦
    not_isCoordSliceRankAtMostOne_coDiagonalTensor hd (coordSliceRank_eq_one_iff.mp h1).2
  omega

end CoDiagonalSemiring

section CoDiagonalSharpness

/-- At order `d = 1`, the constant-`1` tensor on `Fin 1 → Fin 2` over `ℚ` has coordinate slice
rank `1`. -/
theorem coordSliceRank_const_one_finOne_finTwo_rat :
    coordSliceRank ℚ (fun _ : Fin 1 ↦ Fin 2) (fun _ ↦ (1 : ℚ)) = 1 :=
  coordSliceRank_eq_one_iff.mpr
    ⟨fun h0 ↦ one_ne_zero (congrFun h0 fun _ ↦ 0), 0, fun _ ↦ 1, fun _ ↦ 1, funext fun _ ↦
      (one_mul 1).symm⟩

/-- **Sharpness of `2 ≤ d` in Tao's Diagonal Tensor Slice Rank Theorem**: at `d = 1` on `Fin 2`
over `ℚ`, the constant-`1` tensor satisfies both diagonal hypotheses yet has
`coordSliceRank = 1 < 2 = Fintype.card (Fin 2)`. -/
theorem exists_finOne_isDiagonal_coordSliceRank_lt_card :
    ∃ T : (Fin 1 → Fin 2) → ℚ, (∀ x : Fin 2, T (fun _ ↦ x) ≠ 0) ∧
      (∀ u : Fin 1 → Fin 2, T u ≠ 0 → ∀ i j : Fin 1, u i = u j) ∧
      coordSliceRank ℚ (fun _ : Fin 1 ↦ Fin 2) T = 1 ∧
      coordSliceRank ℚ (fun _ : Fin 1 ↦ Fin 2) T < Fintype.card (Fin 2) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ one_ne_zero, fun _ _ i j ↦ Subsingleton.elim i j ▸ rfl,
    coordSliceRank_const_one_finOne_finTwo_rat, ?_⟩
  rw [coordSliceRank_const_one_finOne_finTwo_rat]; decide

/-- **Sharpness of `1 ≤ d` for Finite Slice Decompositions**: at `d = 0` on `Fin 2` over `ℚ`, the
constant-`1` tensor admits no finite coordinate slice decomposition, while `coordSliceRank = 0`. -/
theorem not_exists_hasCoordSliceRankAtMost_const_one_finZero_rat :
    (¬ ∃ r : ℕ, HasCoordSliceRankAtMost ℚ (fun _ : Fin 0 ↦ Fin 2) r (fun _ ↦ 1)) ∧
      coordSliceRank ℚ (fun _ : Fin 0 ↦ Fin 2) (fun _ ↦ 1) = 0 := by
  have hno : ¬ ∃ r : ℕ, HasCoordSliceRankAtMost ℚ (fun _ : Fin 0 ↦ Fin 2) r (fun _ ↦ 1) := by
    rintro ⟨r, idx, _, _, hT⟩
    cases r with
    | zero =>
      have h0 := congrFun hT Fin.elim0
      exact one_ne_zero (by simpa only [Finset.univ_eq_empty, Finset.sum_empty] using h0)
    | succ r' => exact (idx ⟨0, Nat.succ_pos r'⟩).elim0
  exact ⟨hno, by
    rw [coordSliceRank_def, Nat.sInf_eq_zero]
    exact Or.inr (Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ hno ⟨r, hr⟩)⟩

end CoDiagonalSharpness
end PiTensorProduct
