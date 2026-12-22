module

public import PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Basic

import PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Koszul
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.NoncommRing

/-!
# Drensky's Theorem for Upper Triangular Matrix Algebras

This module completes the proof of Drensky's theorem characterizing the verbal $T$-ideal of the
upper triangular matrix algebra
$T_m(K) = \mathrm{Matrix.blockTriangularSubalgebra}\;K\;K\;(\mathrm{id} : \mathrm{Fin}\;m \to
\mathrm{Fin}\;m)$ over an infinite field $K$:

- `Algebra.tIdeal_upperTriangular_eq_commutatorPow`: for any infinite field `K`, alphabet `X`,
  and matrix size `m`, `Algebra.tIdeal K X (T_m K) = FreeAlgebra.commutatorTwoSidedIdealPow K X m`.
- `Algebra.tIdeal_upperTriangular_nat_eq_tIdealSpan`: in `FreeAlgebra K ℕ`, `Algebra.tIdeal K ℕ
  (T_m K)` is generated as a $T$-ideal by the single multilinear product of `m` disjoint
  two-variable commutators.
- Explicit positive and negative witnesses: non-commutativity of `T_2(ℚ)`, vanishing of
  `[x_0, x_1][x_2, x_3]` on `T_2(R)` over every commutative ring `R`, and sharpness of
  `[Infinite K]` via `x_0^2 - x_0` on `T_1(ZMod 2)`.

## Main declarations

- `Algebra.tIdeal_upperTriangular_eq_commutatorPow`
- `Algebra.tIdeal_upperTriangular_nat_eq_tIdealSpan`
- `Matrix.not_satisfiesPoly_commutator_upperTriangular_fin_two`
- `Matrix.satisfiesPoly_commutator_sq_upperTriangular_fin_two`
- `Matrix.exists_mem_tIdeal_upperTriangular_fin_one_zmod_two_notMem_commutator`

## References

* Saikat Panja, Sachchidanand Prasad, *The image of polynomials and Waring type problems on
  upper triangular matrix algebras*, arXiv:2206.08827 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Algebra

section KoszulAndDrensky

private abbrev GenericVar (k n : ℕ) := (Fin (k + 1) × Fin n) ⊕ (Fin k × Fin n)

private def shiftGenericVar {k n : ℕ} : GenericVar k n → GenericVar (k + 1) n :=
  Sum.map (Prod.map Fin.succ _root_.id) (Prod.map Fin.succ _root_.id)

private noncomputable def genericVal (R : Type*) [CommRing R] (k n : ℕ) :
    Fin n → Matrix.blockTriangularSubalgebra R (MvPolynomial (GenericVar k n) R)
      (_root_.id : Fin (k + 1) → Fin (k + 1)) := fun a ↦
  ⟨Matrix.of fun i j ↦
      if i = j then MvPolynomial.X (Sum.inl (i, a))
      else if hi : (i : ℕ) + 1 = (j : ℕ) then
        MvPolynomial.X (Sum.inr (⟨i, by have := j.isLt; omega⟩, a))
      else 0,
    fun i j hij ↦ by
      simp only [Matrix.of_apply]; split_ifs with h1 h2
      · exact False.elim (ne_of_gt hij h1)
      · exact False.elim (by change (j : ℕ) < (i : ℕ) at hij; omega)
      · rfl⟩

private noncomputable def subalgebraToSelf (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    (m : ℕ) :
    Matrix.blockTriangularSubalgebra R S (_root_.id : Fin m → Fin m) →+*
      Matrix.blockTriangularSubalgebra S S (_root_.id : Fin m → Fin m) where
  toFun M := ⟨M.val, M.property⟩
  map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

private theorem lift_commutatorPow_mem_filter_of_commRing {R S X : Type*}
    [CommRing R] [CommRing S] [Algebra R S] {m t : ℕ}
    (v : X → Matrix.blockTriangularSubalgebra R S (_root_.id : Fin m → Fin m))
    {f : FreeAlgebra R X} (hf : f ∈ FreeAlgebra.commutatorTwoSidedIdealPow R X (t + 1)) :
    subalgebraToSelf R S m (FreeAlgebra.lift R v f) ∈ Matrix.upperTriangularFilter S m t := by
  let φ : FreeAlgebra R X →+* Matrix.blockTriangularSubalgebra S S (_root_.id : Fin m → Fin m) :=
    (subalgebraToSelf R S m).comp (FreeAlgebra.lift R v).toRingHom
  change φ f ∈ Matrix.upperTriangularFilter S m t
  induction t generalizing f with
  | zero =>
    rw [FreeAlgebra.commutatorTwoSidedIdealPow_one] at hf
    exact FreeAlgebra.map_mem_of_commutator_mem φ _
      (fun _ _ ↦ Matrix.sub_mul_mem_upperTriangularFilter_zero _ _) hf
  | succ k ih =>
    rw [FreeAlgebra.commutatorTwoSidedIdealPow_succ] at hf
    induction hf using TwoSidedIdeal.span_induction with
    | mem _ hz =>
      rcases hz with ⟨a, ha, b, hb, rfl⟩; rw [map_mul]
      have hb' := FreeAlgebra.map_mem_of_commutator_mem φ _
        (fun _ _ ↦ Matrix.sub_mul_mem_upperTriangularFilter_zero _ _) hb
      simpa [Nat.add_zero] using Matrix.mul_mem_upperTriangularFilter (ih ha) hb'
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg _ _ hx => rw [map_neg]; exact neg_mem hx
    | left_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_left _ _ _ hx
    | right_absorb _ _ _ hx => rw [map_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ hx

private def tailBlockHom (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] (k : ℕ) :
    Matrix.blockTriangularSubalgebra R S (_root_.id : Fin (k + 2) → Fin (k + 2)) →ₐ[R]
      Matrix.blockTriangularSubalgebra R S (_root_.id : Fin (k + 1) → Fin (k + 1)) where
  toFun M :=
    ⟨Matrix.of fun i j ↦ (M : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i.succ j.succ,
      fun i j hij ↦ (Matrix.mem_blockTriangularSubalgebra.mp M.property)
          (Fin.succ_lt_succ_iff.mpr hij)⟩
  map_one' := by apply Subtype.ext; ext i j; simp [Matrix.one_apply, Fin.succ_inj]
  map_mul' A B := by
    apply Subtype.ext; ext i j
    simp only [Subalgebra.coe_mul, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_succ]
    have hA0 : (A : Matrix (Fin (k + 2)) (Fin (k + 2)) S) i.succ 0 = 0 :=
      (Matrix.mem_blockTriangularSubalgebra.mp A.property) (Fin.succ_pos i)
    rw [hA0, zero_mul, zero_add]
  map_zero' := by apply Subtype.ext; ext i j; simp
  map_add' A B := by apply Subtype.ext; ext i j; simp
  commutes' r := by
    apply Subtype.ext; ext i j
    simp [Algebra.algebraMap_eq_smul_one, Matrix.one_apply, Fin.succ_inj]

private def mapUpperTriangular {R S₁ S₂ : Type*} [CommRing R] [CommRing S₁] [CommRing S₂]
    [Algebra R S₁] [Algebra R S₂] (φ : S₁ →ₐ[R] S₂) (m : ℕ) :
    Matrix.blockTriangularSubalgebra R S₁ (_root_.id : Fin m → Fin m) →ₐ[R]
      Matrix.blockTriangularSubalgebra R S₂ (_root_.id : Fin m → Fin m) where
  toFun M := ⟨(M : Matrix (Fin m) (Fin m) S₁).map φ,
    fun i j hij ↦ by simp [(Matrix.mem_blockTriangularSubalgebra.mp M.property) hij]⟩
  map_one' := by
    apply Subtype.ext; ext i j; simp only [Subalgebra.coe_one, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  map_mul' A B := by apply Subtype.ext; ext i j; simp [Matrix.mul_apply]
  map_zero' := by apply Subtype.ext; ext i j; simp
  map_add' A B := by apply Subtype.ext; ext i j; simp
  commutes' r := by
    apply Subtype.ext; ext i j
    simp only [Algebra.algebraMap_eq_smul_one, Subalgebra.coe_smul, Subalgebra.coe_one,
      Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp

private theorem lift_genericVal_succ_succ (R : Type*) [CommRing R] (k n : ℕ)
    (G : FreeAlgebra R (Fin n)) (i j : Fin (k + 1)) :
    (FreeAlgebra.lift R (genericVal R (k + 1) n) G :
        Matrix (Fin (k + 2)) (Fin (k + 2)) (MvPolynomial (GenericVar (k + 1) n) R))
        i.succ j.succ =
      MvPolynomial.rename shiftGenericVar
        ((FreeAlgebra.lift R (genericVal R k n) G :
          Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (GenericVar k n) R)) i j) := by
  have hcomp :
      (tailBlockHom R (MvPolynomial (GenericVar (k + 1) n) R) k).comp
          (FreeAlgebra.lift R (genericVal R (k + 1) n)) =
        (mapUpperTriangular (MvPolynomial.rename (R := R) shiftGenericVar) (k + 1)).comp
          (FreeAlgebra.lift R (genericVal R k n)) := by
    apply FreeAlgebra.hom_ext; funext a; apply Subtype.ext; ext r s
    simp only [Function.comp_apply, AlgHom.comp_apply, FreeAlgebra.lift_ι_apply, tailBlockHom,
      mapUpperTriangular, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Matrix.of_apply, Matrix.map_apply, genericVal, Fin.succ_inj, Fin.val_succ,
      Nat.add_right_cancel_iff]; split_ifs <;> simp [shiftGenericVar]
  exact congrArg (fun M : Matrix.blockTriangularSubalgebra R
      (MvPolynomial (GenericVar (k + 1) n) R) (_root_.id : Fin (k + 1) → Fin (k + 1)) ↦
      (M : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (GenericVar (k + 1) n) R)) i j)
    (DFunLike.congr_fun hcomp G)

private def commPoly (R : Type*) [CommRing R] {n : ℕ} (i j : Fin n) : FreeAlgebra R (Fin n) :=
  FreeAlgebra.ι R i * FreeAlgebra.ι R j - FreeAlgebra.ι R j * FreeAlgebra.ι R i

private def adGen (R : Type*) [CommRing R] {n : ℕ} (a : Fin n) :
    FreeAlgebra R (Fin n) →ₗ[R] FreeAlgebra R (Fin n) where
  toFun u := FreeAlgebra.ι R a * u - u * FreeAlgebra.ι R a
  map_add' _ _ := by noncomm_ring
  map_smul' r u := by
    simp only [RingHom.id_apply, Algebra.smul_def, mul_sub]
    rw [← mul_assoc (FreeAlgebra.ι R a), ← Algebra.commutes, mul_assoc, mul_assoc]

private def foldAd (R : Type*) [CommRing R] {n : ℕ} (l : List (Fin n)) :
    FreeAlgebra R (Fin n) →ₗ[R] FreeAlgebra R (Fin n) :=
  l.foldr (fun a f ↦ (adGen R a).comp f) LinearMap.id

private def canonList {n : ℕ} (e : Fin n →₀ ℕ) : List (Fin n) :=
  (List.finRange n).flatMap fun a ↦ List.replicate (e a) a

private lemma canonList_zero {n : ℕ} : canonList (0 : Fin n →₀ ℕ) = [] := by
  rw [canonList, List.flatMap_eq_nil_iff]; intro a _; simp

private def adMon (R : Type*) [CommRing R] {n : ℕ} (e : Fin n →₀ ℕ) :
    FreeAlgebra R (Fin n) →ₗ[R] FreeAlgebra R (Fin n) := foldAd R (canonList e)

private def canonMon (R : Type*) [CommRing R] {n : ℕ} (e : Fin n →₀ ℕ) : FreeAlgebra R (Fin n) :=
  ((canonList e).map (FreeAlgebra.ι R)).prod

private lemma foldAd_mem_pow {R : Type*} [CommRing R] {n : ℕ} (l : List (Fin n)) {m : ℕ}
    {u : FreeAlgebra R (Fin n)} (hu : u ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) m) :
    foldAd R l u ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) m := by
  induction l with
  | nil => simpa [foldAd] using hu
  | cons a _ ih =>
    change adGen R a (foldAd R _ u) ∈ _
    exact sub_mem (TwoSidedIdeal.mul_mem_left _ _ _ ih) (TwoSidedIdeal.mul_mem_right _ _ _ ih)

private lemma adGen_comm_mem {R : Type*} [CommRing R] {n : ℕ} (a b : Fin n)
    {u : FreeAlgebra R (Fin n)} (hu : u ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n)) :
    adGen R a (adGen R b u) - adGen R b (adGen R a u) ∈
      FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 2 := by
  have hid : adGen R a (adGen R b u) - adGen R b (adGen R a u) =
      commPoly R a b * u - u * commPoly R a b := by
    simp only [adGen, LinearMap.coe_mk, AddHom.coe_mk, commPoly]; noncomm_ring
  rw [hid]
  have hu' : u ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 1 := by
    rwa [FreeAlgebra.commutatorTwoSidedIdealPow_one]
  have hc : commPoly R a b ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 1 := by
    rw [FreeAlgebra.commutatorTwoSidedIdealPow_one]
    exact FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal (FreeAlgebra.ι R a) (FreeAlgebra.ι R b)
  exact sub_mem (FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow hc hu')
    (FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow hu' hc)

private lemma foldAd_perm_sub_mem {R : Type*} [CommRing R] {n : ℕ} {l₁ l₂ : List (Fin n)}
    (hp : l₁.Perm l₂) {u : FreeAlgebra R (Fin n)}
    (hu : u ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n)) :
    foldAd R l₁ u - foldAd R l₂ u ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 2 := by
  induction hp with
  | nil => simp
  | cons x _ ih =>
    change adGen R x (foldAd R _ u) - adGen R x (foldAd R _ u) ∈ _
    rw [← map_sub]
    exact sub_mem (TwoSidedIdeal.mul_mem_left _ _ _ ih) (TwoSidedIdeal.mul_mem_right _ _ _ ih)
  | swap x y l =>
    have hu' : foldAd R l u ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) := by
      rw [← FreeAlgebra.commutatorTwoSidedIdealPow_one]
      exact foldAd_mem_pow l
        ((FreeAlgebra.commutatorTwoSidedIdealPow_one (R := R) (X := Fin n)).symm ▸ hu)
    exact adGen_comm_mem y x hu'
  | trans _ _ ih₁ ih₂ => simpa using add_mem ih₁ ih₂

private lemma count_canonList {n : ℕ} (e : Fin n →₀ ℕ) (b : Fin n) :
    (canonList e).count b = e b := by
  have hnodup : ∀ (l : List (Fin n)), l.Nodup →
      (l.flatMap fun a ↦ List.replicate (e a) a).count b = if b ∈ l then e b else 0 := by
    intro l hl; induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.count_append, ih hl.2, List.count_replicate]
      by_cases hba : b = a
      · subst hba; simp [hl.1]
      · simp [hba, Ne.symm hba]
  rw [canonList, hnodup _ (List.nodup_finRange n), ite_eq_left (List.mem_finRange b)]

private lemma adGen_adMon_sub_mem {R : Type*} [CommRing R] {n : ℕ} (a : Fin n)
    (e : Fin n →₀ ℕ) {u : FreeAlgebra R (Fin n)}
    (hu : u ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n)) :
    adGen R a (adMon R e u) - adMon R (e + Finsupp.single a 1) u ∈
      FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 2 := by
  have hperm : (a :: canonList e).Perm (canonList (e + Finsupp.single a 1)) := by
    rw [List.perm_iff_count]; intro b
    rw [List.count_cons, count_canonList, count_canonList, add_apply, Finsupp.single_apply]
    by_cases h : a = b
    · subst h; simp [add_comm]
    · simp [h, Ne.symm h]
  exact foldAd_perm_sub_mem hperm hu

private lemma list_prod_perm_sub_mem {R : Type*} [CommRing R] {n : ℕ} {l₁ l₂ : List (Fin n)}
    (hp : l₁.Perm l₂) :
    (l₁.map (FreeAlgebra.ι R)).prod - (l₂.map (FreeAlgebra.ι R)).prod ∈
      FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) := by
  induction hp with
  | nil => simp
  | cons _ _ ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_sub]; exact TwoSidedIdeal.mul_mem_left _ _ _ ih
  | swap _ _ _ =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, ← sub_mul]
    exact TwoSidedIdeal.mul_mem_right _ _ _ (FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _)
  | trans _ _ ih₁ ih₂ => simpa using add_mem ih₁ ih₂

private lemma exists_canonMon_decomp {R : Type*} [CommRing R] {n : ℕ}
    (F : FreeAlgebra R (Fin n)) :
    ∃ (S : Finset (Fin n →₀ ℕ)) (c : (Fin n →₀ ℕ) → R),
      F - ∑ e ∈ S, c e • canonMon R e ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) := by
  classical
  induction F using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨{0}, fun _ ↦ r, ?_⟩; simp [canonMon, canonList_zero, Algebra.algebraMap_eq_smul_one]
  | grade1 a =>
    refine ⟨{Finsupp.single a 1}, fun _ ↦ 1, ?_⟩
    have hperm : [a].Perm (canonList (Finsupp.single a 1)) := by
      rw [List.perm_iff_count]; intro b
      rw [count_canonList, List.count_singleton, Finsupp.single_apply]
      by_cases h : a = b
      · subst h; simp
      · simp [h, Ne.symm h]
    simpa [canonMon] using list_prod_perm_sub_mem (R := R) hperm
  | add f g hf hg =>
    obtain ⟨Sf, cf, hcf⟩ := hf; obtain ⟨Sg, cg, hcg⟩ := hg
    refine ⟨Sf ∪ Sg, fun e ↦ (if e ∈ Sf then cf e else 0) + (if e ∈ Sg then cg e else 0), ?_⟩
    have hsum : ∑ e ∈ Sf ∪ Sg, ((if e ∈ Sf then cf e else 0) +
        (if e ∈ Sg then cg e else 0)) • canonMon R e =
        (∑ e ∈ Sf, cf e • canonMon R e) + ∑ e ∈ Sg, cg e • canonMon R e := by
      simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, ← Finset.sum_filter]
      congr 1 <;> refine Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
    rw [hsum, ← sub_add_sub_comm]; exact add_mem hcf hcg
  | mul f g hf hg =>
    obtain ⟨Sf, cf, hcf⟩ := hf; obtain ⟨Sg, cg, hcg⟩ := hg
    let S := Sf.image₂ (· + ·) Sg
    let c : (Fin n →₀ ℕ) → R := fun e ↦
      ∑ p ∈ (Sf ×ˢ Sg).filter (fun p ↦ p.1 + p.2 = e), cf p.1 * cg p.2
    refine ⟨S, c, ?_⟩
    have hfg : f * g - (∑ e₁ ∈ Sf, cf e₁ • canonMon R e₁) * (∑ e₂ ∈ Sg, cg e₂ • canonMon R e₂) ∈
        FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) := by
      rw [show f * g - (∑ e₁ ∈ Sf, cf e₁ • canonMon R e₁) * (∑ e₂ ∈ Sg, cg e₂ • canonMon R e₂) =
        (f - ∑ e₁ ∈ Sf, cf e₁ • canonMon R e₁) * g +
          (∑ e₁ ∈ Sf, cf e₁ • canonMon R e₁) * (g - ∑ e₂ ∈ Sg, cg e₂ • canonMon R e₂) by
        noncomm_ring]
      exact add_mem (TwoSidedIdeal.mul_mem_right _ _ _ hcf) (TwoSidedIdeal.mul_mem_left _ _ _ hcg)
    have hprod : (∑ e₁ ∈ Sf, cf e₁ • canonMon R e₁) * (∑ e₂ ∈ Sg, cg e₂ • canonMon R e₂) -
        ∑ e ∈ S, c e • canonMon R e ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hsum_c : ∑ e ∈ S, c e • canonMon R e =
          ∑ p ∈ Sf ×ˢ Sg, (cf p.1 * cg p.2) • canonMon R (p.1 + p.2) := by
        simp_rw [c, Finset.sum_smul]
        rw [← Finset.sum_fiberwise_of_maps_to (t := S) (g := fun p : (Fin n →₀ ℕ) × _ ↦ p.1 + p.2)
          (fun p hp ↦ Finset.mem_image₂_of_mem (Finset.mem_product.mp hp).1
            (Finset.mem_product.mp hp).2)]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun p hp ↦ by
          rw [(Finset.mem_filter.mp hp).2]
      rw [hsum_c, ← Finset.sum_sub_distrib]; refine sum_mem fun p _ ↦ ?_
      rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, ← smul_sub]
      have hperm : (canonList p.1 ++ canonList p.2).Perm (canonList (p.1 + p.2)) := by
        rw [List.perm_iff_count]; intro b
        rw [List.count_append, count_canonList, count_canonList, count_canonList, add_apply]
      have hsub := list_prod_perm_sub_mem (R := R) hperm
      simp only [List.map_append, List.prod_append] at hsub
      rw [Algebra.smul_def]; exact TwoSidedIdeal.mul_mem_left _ _ _ hsub
    simpa using add_mem hfg hprod

private def normalFormProp (R : Type*) [CommRing R] (k' n : ℕ)
    (G : FreeAlgebra R (Fin n)) : Prop :=
  ∃ (S : Finset (Fin n →₀ ℕ)) (H : Fin n → Fin n → (Fin n →₀ ℕ) → FreeAlgebra R (Fin n)),
    (∀ i j e, H i j e ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k') ∧
    G - ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S, adMon R e (commPoly R i j) * H i j e ∈
      FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2)

private lemma normalFormProp_add {R : Type*} [CommRing R] {k' n : ℕ}
    {a b : FreeAlgebra R (Fin n)} (ha : normalFormProp R k' n a) (hb : normalFormProp R k' n b) :
    normalFormProp R k' n (a + b) := by
  classical
  rcases ha with ⟨Sa, Ha, hHa, ha⟩; rcases hb with ⟨Sb, Hb, hHb, hb⟩
  refine ⟨Sa ∪ Sb, fun i j e ↦
      (if e ∈ Sa then Ha i j e else 0) + (if e ∈ Sb then Hb i j e else 0),
    fun i j e ↦ add_mem
      (by split_ifs; exacts [hHa _ _ _, zero_mem _])
      (by split_ifs; exacts [hHb _ _ _, zero_mem _]), ?_⟩
  have hsum : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ Sa ∪ Sb, adMon R e (commPoly R i j) *
        ((if e ∈ Sa then Ha i j e else 0) + (if e ∈ Sb then Hb i j e else 0))) =
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ Sa, adMon R e (commPoly R i j) * Ha i j e) +
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ Sb, adMon R e (commPoly R i j) * Hb i j e) := by
    simp_rw [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, ← Finset.sum_filter]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
  rw [hsum, ← sub_add_sub_comm]; exact add_mem ha hb

private lemma normalFormProp_mul_left_ι {R : Type*} [CommRing R] {k' n : ℕ} (b : Fin n)
    {a : FreeAlgebra R (Fin n)} (ha : normalFormProp R k' n a) :
    normalFormProp R k' n (FreeAlgebra.ι R b * a) := by
  classical
  rcases ha with ⟨S, H, hH, ha⟩
  let S' := S ∪ S.image (· + Finsupp.single b 1)
  let H' : Fin n → Fin n → (Fin n →₀ ℕ) → FreeAlgebra R (Fin n) := fun i j e' ↦
    (if e' ∈ S then FreeAlgebra.ι R b * H i j e' else 0) +
      (if 1 ≤ e' b ∧ e' - Finsupp.single b 1 ∈ S then H i j (e' - Finsupp.single b 1) else 0)
  refine ⟨S', H', fun i j e' ↦ add_mem
      (by split_ifs; exacts [TwoSidedIdeal.mul_mem_left _ _ _ (hH _ _ _), zero_mem _])
      (by split_ifs; exacts [hH _ _ _, zero_mem _]), ?_⟩
  have h1 : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i,
      (∑ e ∈ S, FreeAlgebra.ι R b * (adMon R e (commPoly R i j) * H i j e)) -
      ((∑ e' ∈ S', adMon R e' (commPoly R i j) *
        if e' ∈ S then FreeAlgebra.ι R b * H i j e' else 0) +
       (∑ e' ∈ S', adMon R e' (commPoly R i j) *
        if 1 ≤ e' b ∧ e' - Finsupp.single b 1 ∈ S then
          H i j (e' - Finsupp.single b 1) else 0)) ∈
      FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2) := by
    intro i j _
    have hp1 : (∑ e' ∈ S', adMon R e' (commPoly R i j) *
          if e' ∈ S then FreeAlgebra.ι R b * H i j e' else 0) =
        ∑ e ∈ S, adMon R e (commPoly R i j) * (FreeAlgebra.ι R b * H i j e) := by
      simp only [mul_ite, mul_zero, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext e; simp [S']) fun _ _ ↦ rfl
    have hp2 : (∑ e' ∈ S', adMon R e' (commPoly R i j) *
          if 1 ≤ e' b ∧ e' - Finsupp.single b 1 ∈ S then
            H i j (e' - Finsupp.single b 1) else 0) =
        ∑ e ∈ S, adMon R (e + Finsupp.single b 1) (commPoly R i j) * H i j e := by
      simp only [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_bij (fun e' _ ↦ e' - Finsupp.single b 1)
        (fun _ he' ↦ (Finset.mem_filter.mp he').2.2) ?_ ?_ ?_
      · intro e₁ he₁ e₂ he₂ heq
        have h1 := (Finset.mem_filter.mp he₁).2.1
        have h2 := (Finset.mem_filter.mp he₂).2.1
        ext c; have hc := congrArg (fun d : Fin n →₀ ℕ ↦ d c) heq
        simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_apply] at hc
        by_cases hcb : c = b
        · subst hcb; simp at hc ⊢; omega
        · simp only [hcb, ↓reduceIte] at hc; exact hc
      · intro e he
        refine ⟨e + Finsupp.single b 1, Finset.mem_filter.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), by simp, by simp [he]⟩, ?_⟩
        ext c; by_cases hbc : b = c <;> simp [hbc]
      · intro e' he'
        have hb1 := (Finset.mem_filter.mp he').2.1
        have heq : e' = e' - Finsupp.single b 1 + Finsupp.single b 1 := by
          ext c; by_cases hbc : b = c
          · subst hbc; simp; omega
          · simp [Ne.symm hbc]
        conv_lhs => rw [heq, add_tsub_cancel_right]
    rw [hp1, hp2, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine sum_mem fun e _ ↦ ?_
    have hid : FreeAlgebra.ι R b * (adMon R e (commPoly R i j) * H i j e) -
        (adMon R e (commPoly R i j) * (FreeAlgebra.ι R b * H i j e) +
         adMon R (e + Finsupp.single b 1) (commPoly R i j) * H i j e) =
        (adGen R b (adMon R e (commPoly R i j)) -
          adMon R (e + Finsupp.single b 1) (commPoly R i j)) * H i j e := by
      simp only [adGen, LinearMap.coe_mk, AddHom.coe_mk]; noncomm_ring
    rw [hid, Nat.add_comm k' 2]
    exact FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow
      (adGen_adMon_sub_mem b e (FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _)) (hH i j e)
  have hmul : FreeAlgebra.ι R b * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
          adMon R e (commPoly R i j) * H i j e) -
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e' ∈ S', adMon R e' (commPoly R i j) * H' i j e') ∈
      FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2) := by
    dsimp only [H']
    simp_rw [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    have hsum2 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
          FreeAlgebra.ι R b * (adMon R e (commPoly R i j) * H i j e)) -
        ((∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e' ∈ S', adMon R e' (commPoly R i j) *
            if e' ∈ S then FreeAlgebra.ι R b * H i j e' else 0) +
         (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e' ∈ S', adMon R e' (commPoly R i j) *
            if 1 ≤ e' b ∧ e' - Finsupp.single b 1 ∈ S then
              H i j (e' - Finsupp.single b 1) else 0)) ∈
        FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine sum_mem fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact sum_mem fun j hj ↦ h1 i j hj
    exact hsum2
  have hsub : FreeAlgebra.ι R b * a - FreeAlgebra.ι R b *
      (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S, adMon R e (commPoly R i j) * H i j e) ∈
      FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2) := by
    rw [← mul_sub]; exact TwoSidedIdeal.mul_mem_left _ _ _ ha
  simpa using add_mem hsub hmul

private theorem exists_normalForm_of_mem_pow_succ (R : Type*) [CommRing R] (k' n : ℕ)
    {F : FreeAlgebra R (Fin n)}
    (hF : F ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 1)) :
    normalFormProp R k' n F := by
  classical
  let I : TwoSidedIdeal (FreeAlgebra R (Fin n)) :=
    TwoSidedIdeal.mk' {G | normalFormProp R k' n G}
      ⟨∅, fun _ _ _ ↦ 0, fun _ _ _ ↦ zero_mem _, by simp⟩
      (fun ha hb ↦ normalFormProp_add ha hb)
      (by
        rintro a ⟨S, H, hH, ha⟩
        refine ⟨S, fun i j e ↦ -H i j e, fun i j e ↦ neg_mem (hH i j e), ?_⟩
        have hsum : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
              adMon R e (commPoly R i j) * (-H i j e)) =
            -(∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S, adMon R e (commPoly R i j) * H i j e) := by
          simp [mul_neg, Finset.sum_neg_distrib]
        rw [hsum, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub]; exact neg_mem ha)
      (by
        intro x a ha
        induction x using FreeAlgebra.induction generalizing a with
        | grade0 r =>
          rcases ha with ⟨S, H, hH, ha⟩
          refine ⟨S, fun i j e ↦ r • H i j e, fun i j e ↦ ?_, ?_⟩
          · dsimp only; rw [Algebra.smul_def]; exact TwoSidedIdeal.mul_mem_left _ _ _ (hH i j e)
          · have hsmul : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
                adMon R e (commPoly R i j) * (r • H i j e)) =
              algebraMap R _ r * (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
                adMon R e (commPoly R i j) * H i j e) := by
              simp_rw [Algebra.mul_smul_comm]; simp_rw [← Finset.smul_sum]; rw [Algebra.smul_def]
            rw [hsmul, ← mul_sub]; exact TwoSidedIdeal.mul_mem_left _ _ _ ha
        | grade1 b => exact normalFormProp_mul_left_ι b ha
        | mul _ _ hu hv => rw [mul_assoc]; exact hu (hv ha)
        | add _ _ hu hv => rw [add_mul]; exact normalFormProp_add (hu ha) (hv ha))
      (by
        rintro a b ⟨S, H, hH, ha⟩
        refine ⟨S, fun i j e ↦ H i j e * b,
          fun i j e ↦ TwoSidedIdeal.mul_mem_right _ _ _ (hH i j e), ?_⟩
        have hmul : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
              adMon R e (commPoly R i j) * (H i j e * b)) =
            (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
              adMon R e (commPoly R i j) * H i j e) * b := by
          simp_rw [← mul_assoc, ← Finset.sum_mul]
        rw [hmul, ← sub_mul]; exact TwoSidedIdeal.mul_mem_right _ _ _ ha)
  have hcomm_prod : ∀ a b g : FreeAlgebra R (Fin n),
      g ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k' → (a * b - b * a) * g ∈ I := by
    intro a b g hg
    induction a using FreeAlgebra.induction generalizing b g with
    | grade0 r =>
      have hc0 : algebraMap R (FreeAlgebra R (Fin n)) r * b -
          b * algebraMap R (FreeAlgebra R (Fin n)) r = 0 := by rw [Algebra.commutes, sub_self]
      rw [hc0, zero_mul]; exact I.zero_mem
    | grade1 i =>
      induction b using FreeAlgebra.induction generalizing g with
      | grade0 r =>
        have hc0 : FreeAlgebra.ι R i * algebraMap R (FreeAlgebra R (Fin n)) r -
            algebraMap R (FreeAlgebra R (Fin n)) r * FreeAlgebra.ι R i = 0 := by
          rw [Algebra.commutes, sub_self]
        rw [hc0, zero_mul]; exact I.zero_mem
      | grade1 j =>
        rcases lt_trichotomy i j with hij | rfl | hji
        · refine ⟨{0}, fun i' j' _ ↦ if i' = i ∧ j' = j then g else 0,
            fun i' j' _ ↦ by dsimp only; split_ifs; exacts [hg, zero_mem _], ?_⟩
          have hsum : (∑ i' : Fin n, ∑ j' ∈ Finset.Ioi i', ∑ e ∈ ({0} : Finset _),
                adMon R e (commPoly R i' j') * (if i' = i ∧ j' = j then g else 0)) =
              commPoly R i j * g := by
            simp only [Finset.sum_singleton, adMon, canonList_zero, foldAd, List.foldr_nil,
              LinearMap.id_apply]
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro j' _ hj'j; simp [hj'j]
              · intro hj; exact absurd (Finset.mem_Ioi.mpr hij) hj
            · intro i' _ hi'i; exact Finset.sum_eq_zero fun j' _ ↦ by simp [hi'i]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          rw [hsum]; simp only [commPoly, sub_zero, sub_self]; exact zero_mem _
        · simp [I.zero_mem]
        · refine ⟨{0}, fun i' j' _ ↦ if i' = j ∧ j' = i then -g else 0,
            fun i' j' _ ↦ by dsimp only; split_ifs; exacts [neg_mem hg, zero_mem _], ?_⟩
          have hsum : (∑ i' : Fin n, ∑ j' ∈ Finset.Ioi i', ∑ e ∈ ({0} : Finset _),
                adMon R e (commPoly R i' j') * (if i' = j ∧ j' = i then -g else 0)) =
              commPoly R i j * g := by
            simp only [Finset.sum_singleton, adMon, canonList_zero, foldAd, List.foldr_nil,
              LinearMap.id_apply]
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single i]
              · simp only [and_self, ↓reduceIte, mul_neg]; simp only [commPoly]; noncomm_ring
              · intro i' _ hi'i; simp [hi'i]
              · intro hi; exact absurd (Finset.mem_Ioi.mpr hji) hi
            · intro j' _ hj'j; exact Finset.sum_eq_zero fun i' _ ↦ by simp [hj'j]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          rw [hsum]; simp only [commPoly, sub_zero, sub_self]; exact zero_mem _
      | add b₁ b₂ hb₁ hb₂ =>
        rw [show (FreeAlgebra.ι R i * (b₁ + b₂) - (b₁ + b₂) * FreeAlgebra.ι R i) * g =
          (FreeAlgebra.ι R i * b₁ - b₁ * FreeAlgebra.ι R i) * g +
            (FreeAlgebra.ι R i * b₂ - b₂ * FreeAlgebra.ι R i) * g by noncomm_ring]
        exact I.add_mem (hb₁ g hg) (hb₂ g hg)
      | mul b₁ b₂ hb₁ hb₂ =>
        rw [show (FreeAlgebra.ι R i * (b₁ * b₂) - (b₁ * b₂) * FreeAlgebra.ι R i) * g =
          b₁ * ((FreeAlgebra.ι R i * b₂ - b₂ * FreeAlgebra.ι R i) * g) +
            (FreeAlgebra.ι R i * b₁ - b₁ * FreeAlgebra.ι R i) * (b₂ * g) by noncomm_ring]
        exact I.add_mem (I.mul_mem_left _ _ (hb₂ g hg))
          (hb₁ (b₂ * g) (TwoSidedIdeal.mul_mem_left _ _ _ hg))
    | add a₁ a₂ ha₁ ha₂ =>
      rw [show ((a₁ + a₂) * b - b * (a₁ + a₂)) * g =
        (a₁ * b - b * a₁) * g + (a₂ * b - b * a₂) * g by noncomm_ring]
      exact I.add_mem (ha₁ b g hg) (ha₂ b g hg)
    | mul a₁ a₂ ha₁ ha₂ =>
      rw [show ((a₁ * a₂) * b - b * (a₁ * a₂)) * g =
        a₁ * ((a₂ * b - b * a₂) * g) + (a₁ * b - b * a₁) * (a₂ * g) by noncomm_ring]
      exact I.add_mem (I.mul_mem_left _ _ (ha₂ b g hg))
        (ha₁ b (a₂ * g) (TwoSidedIdeal.mul_mem_left _ _ _ hg))
  have hle : FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 1) ≤ I := by
    rw [FreeAlgebra.commutatorTwoSidedIdealPow_succ_eq_left_span, TwoSidedIdeal.span_le]
    rintro _ ⟨c, hc, g, hg, rfl⟩; rw [FreeAlgebra.commutatorTwoSidedIdeal_def] at hc
    induction hc using TwoSidedIdeal.span_induction generalizing g with
    | mem _ hz => rcases hz with ⟨a, b, rfl⟩; exact hcomm_prod a b g hg
    | zero => rw [zero_mul]; exact I.zero_mem
    | add _ _ _ _ hx hy => rw [add_mul]; exact I.add_mem (hx g hg) (hy g hg)
    | neg _ _ hx => rw [neg_mul]; exact I.neg_mem (hx g hg)
    | left_absorb _ _ _ hx => rw [mul_assoc]; exact I.mul_mem_left _ _ (hx g hg)
    | right_absorb r _ _ hx =>
      rw [mul_assoc]; exact hx (r * g) (TwoSidedIdeal.mul_mem_left _ _ _ hg)
  have hmemI : F ∈ (I : Set (FreeAlgebra R (Fin n))) := hle hF
  rw [show (I : Set (FreeAlgebra R (Fin n))) = {G | normalFormProp R k' n G} from
    TwoSidedIdeal.coe_mk' _ _ _ _ _ _] at hmemI
  exact hmemI

private lemma prod_X_pow_canonList {S : Type*} [CommRing S] (n : ℕ) (e : Fin n →₀ ℕ)
    (f : Fin n → S) :
    ((canonList e).map f).prod = ∏ a : Fin n, f a ^ e a := by
  have hm : ∀ l : List (Fin n), l.Nodup →
      ((l.flatMap fun a ↦ List.replicate (e a) a).map f).prod = ∏ a ∈ l.toFinset, f a ^ e a := by
    intro l hl; induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.nodup_cons] at hl
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih hl.2, List.map_replicate,
        List.prod_replicate, List.toFinset_cons, Finset.prod_insert (by simp [hl.1])]
  rw [canonList, hm _ (List.nodup_finRange n)]; congr 1; ext a; simp

private theorem lift_genericVal_adMon_zero_one (R : Type*) [CommRing R] (k' n : ℕ)
    (e : Fin n →₀ ℕ) (i j : Fin n) :
    (FreeAlgebra.lift R (genericVal R (k' + 1) n) (adMon R e (commPoly R i j)) :
        Matrix (Fin (k' + 2)) (Fin (k' + 2)) (MvPolynomial (GenericVar (k' + 1) n) R))
        0 (Fin.succ 0) =
      (∏ a : Fin n, (MvPolynomial.X (Sum.inl (0, a)) -
          MvPolynomial.X (Sum.inl (Fin.succ 0, a)) :
          MvPolynomial (GenericVar (k' + 1) n) R) ^ e a) *
        ((MvPolynomial.X (Sum.inl (0, i)) - MvPolynomial.X (Sum.inl (Fin.succ 0, i))) *
            MvPolynomial.X (Sum.inr (0, j)) -
          (MvPolynomial.X (Sum.inl (0, j)) - MvPolynomial.X (Sum.inl (Fin.succ 0, j))) *
            MvPolynomial.X (Sum.inr (0, i))) := by
  let P := MvPolynomial (GenericVar (k' + 1) n) R
  let Δ : Fin n → P := fun a ↦
    MvPolynomial.X (Sum.inl (0, a)) - MvPolynomial.X (Sum.inl (Fin.succ 0, a))
  have had : ∀ (l : List (Fin n)) (U : FreeAlgebra R (Fin n)),
      U ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) →
      (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R l U) :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 (Fin.succ 0) =
        (l.map Δ).prod * (FreeAlgebra.lift R (genericVal R (k' + 1) n) U :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 (Fin.succ 0) := by
    intro l U hU
    induction l with
    | nil => simp [foldAd]
    | cons a as ih =>
      have hmem1 : foldAd R as U ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 1 :=
        foldAd_mem_pow as
          ((FreeAlgebra.commutatorTwoSidedIdealPow_one (R := R) (X := Fin n)).symm ▸ hU)
      have hfilt := lift_commutatorPow_mem_filter_of_commRing (genericVal R (k' + 1) n) hmem1
      rw [Matrix.mem_upperTriangularFilter_iff] at hfilt
      have h00 : (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 0 = 0 := hfilt 0 0 (by simp)
      have h11 : (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) (Fin.succ 0) (Fin.succ 0) = 0 :=
        hfilt (Fin.succ 0) (Fin.succ 0) (by simp)
      change (FreeAlgebra.lift R (genericVal R (k' + 1) n)
          (adGen R a (foldAd R as U)) : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 (Fin.succ 0) = _
      simp only [adGen, LinearMap.coe_mk, AddHom.coe_mk, map_sub, map_mul, FreeAlgebra.lift_ι_apply,
        Subalgebra.coe_sub, Subalgebra.coe_mul, Matrix.sub_apply, Matrix.mul_apply]
      rw [Fin.sum_univ_succ]; conv_lhs => arg 2; rw [Fin.sum_univ_succ]
      have hrest1 : ∀ x : Fin (k' + 1),
          (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 x.succ *
            (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
              Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) x.succ (Fin.succ 0) = 0 := fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · rw [h11, mul_zero]
        · have hx0 : (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
              Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) x.succ (Fin.succ 0) = 0 :=
            (Matrix.mem_blockTriangularSubalgebra.mp
              (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U)).property)
              (Fin.succ_lt_succ_iff.mpr (Fin.pos_iff_ne_zero.mpr hx))
          rw [hx0, mul_zero]
      have hrest2 : ∀ x : Fin (k' + 1),
          (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
              Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 x.succ *
            (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
              x.succ (Fin.succ 0) =
          if x = 0 then (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
              Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 (Fin.succ 0) *
            (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
              (Fin.succ 0) (Fin.succ 0) else 0 := fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · have hx0 : (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
              x.succ (Fin.succ 0) = 0 :=
            (Matrix.mem_blockTriangularSubalgebra.mp (genericVal R (k' + 1) n a).property)
              (Fin.succ_lt_succ_iff.mpr (Fin.pos_iff_ne_zero.mpr hx))
          simp only [hx, ↓reduceIte, hx0, mul_zero]
      have hsum1 : (∑ x : Fin (k' + 1),
          (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 x.succ *
            (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
              Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) x.succ (Fin.succ 0)) = 0 :=
        Finset.sum_eq_zero fun x _ ↦ hrest1 x
      have hsum2 : (∑ x : Fin (k' + 1),
          (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
              Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 x.succ *
            (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
              x.succ (Fin.succ 0)) =
          (FreeAlgebra.lift R (genericVal R (k' + 1) n) (foldAd R as U) :
            Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 (Fin.succ 0) *
          (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
            (Fin.succ 0) (Fin.succ 0) := by
        rw [Finset.sum_congr rfl fun x _ ↦ hrest2 x, Finset.sum_ite_eq']; simp
      rw [h00, zero_mul, zero_add, hsum1, add_zero, hsum2]
      have ha0 : (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 0 =
          MvPolynomial.X (Sum.inl (0, a)) := by simp [genericVal]
      have ha1 : (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
          (Fin.succ 0) (Fin.succ 0) = MvPolynomial.X (Sum.inl (Fin.succ 0, a)) := by
        simp [genericVal]
      rw [ha0, ha1, ih, List.map_cons, List.prod_cons]; ring
  have hcomm01 : (FreeAlgebra.lift R (genericVal R (k' + 1) n) (commPoly R i j) :
        Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 (Fin.succ 0) =
      Δ i * MvPolynomial.X (Sum.inr (0, j)) - Δ j * MvPolynomial.X (Sum.inr (0, i)) := by
    have hmul : ∀ a b : Fin n,
        ((genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) *
          (genericVal R (k' + 1) n b : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)) 0 (Fin.succ 0) =
        MvPolynomial.X (Sum.inl ((0 : Fin (k' + 2)), a)) * MvPolynomial.X (Sum.inr (0, b)) +
          MvPolynomial.X (Sum.inr (0, a)) * MvPolynomial.X (Sum.inl (Fin.succ 0, b)) := by
      intro a b; rw [Matrix.mul_apply, Fin.sum_univ_succ, Fin.sum_univ_succ]
      have hrest : ∀ x : Fin k',
          (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 x.succ.succ *
            (genericVal R (k' + 1) n b : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
              x.succ.succ (Fin.succ 0) = 0 := fun x ↦ by
        have hb0 : (genericVal R (k' + 1) n b : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
            x.succ.succ (Fin.succ 0) = 0 :=
          (Matrix.mem_blockTriangularSubalgebra.mp (genericVal R (k' + 1) n b).property)
            (Fin.succ_lt_succ_iff.mpr (Fin.succ_pos x))
        rw [hb0, mul_zero]
      simp only [hrest, Finset.sum_const_zero, add_zero]
      have ha00 : (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0 0 =
          MvPolynomial.X (Sum.inl (0, a)) := by simp [genericVal]
      have ha01 : (genericVal R (k' + 1) n a : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0
          (Fin.succ 0) = MvPolynomial.X (Sum.inr (0, a)) := by simp [genericVal]
      have hb01 : (genericVal R (k' + 1) n b : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P) 0
          (Fin.succ 0) = MvPolynomial.X (Sum.inr (0, b)) := by simp [genericVal]
      have hb11 : (genericVal R (k' + 1) n b : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P)
          (Fin.succ 0) (Fin.succ 0) = MvPolynomial.X (Sum.inl (Fin.succ 0, b)) := by
        simp [genericVal]
      rw [ha00, ha01, hb01, hb11]
    simp only [commPoly, map_sub, map_mul, FreeAlgebra.lift_ι_apply]
    rw [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_mul, Matrix.sub_apply, hmul i j,
      hmul j i]; dsimp only [Δ]; ring
  rw [adMon, had (canonList e) (commPoly R i j)
      (FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _), hcomm01, prod_X_pow_canonList]

private theorem mem_commutatorTwoSidedIdeal_of_lift_zero (R : Type*) [CommRing R] (n : ℕ)
    (F : FreeAlgebra R (Fin n))
    (hzero : (FreeAlgebra.lift R (genericVal R 0 n) F :
      Matrix (Fin 1) (Fin 1) (MvPolynomial (GenericVar 0 n) R)) 0 0 = 0) :
    F ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) := by
  classical
  obtain ⟨S, c, hF⟩ := exists_canonMon_decomp F
  have hsum_zero : (FreeAlgebra.lift R (genericVal R 0 n) (∑ e ∈ S, c e • canonMon R e) :
      Matrix (Fin 1) (Fin 1) (MvPolynomial (GenericVar 0 n) R)) 0 0 = 0 := by
    have hcomm0 : (FreeAlgebra.lift R (genericVal R 0 n) (F - ∑ e ∈ S, c e • canonMon R e) :
        Matrix (Fin 1) (Fin 1) (MvPolynomial (GenericVar 0 n) R)) 0 0 = 0 := by
      have hmem := lift_commutatorPow_mem_filter_of_commRing (genericVal R 0 n)
        (FreeAlgebra.commutatorTwoSidedIdealPow_one (R := R) (X := Fin n) ▸ hF)
      exact (Matrix.mem_upperTriangularFilter_iff.mp hmem) 0 0 (by simp)
    rw [map_sub, Subalgebra.coe_sub, Matrix.sub_apply, hzero, zero_sub, neg_eq_zero] at hcomm0
    exact hcomm0
  have hcanon : ∀ e : Fin n →₀ ℕ,
      (FreeAlgebra.lift R (genericVal R 0 n) (canonMon R e) :
        Matrix (Fin 1) (Fin 1) (MvPolynomial (GenericVar 0 n) R)) 0 0 =
      MvPolynomial.monomial (e.mapDomain (fun a ↦ Sum.inl ((0 : Fin 1), a))) 1 := by
    intro e
    have hlist : ∀ l : List (Fin n),
        (FreeAlgebra.lift R (genericVal R 0 n) ((l.map (FreeAlgebra.ι R)).prod) :
          Matrix (Fin 1) (Fin 1) (MvPolynomial (GenericVar 0 n) R)) 0 0 =
        (l.map fun a ↦ MvPolynomial.X (Sum.inl ((0 : Fin 1), a))).prod := by
      intro l; induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.map_cons, List.prod_cons, map_mul, Subalgebra.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_one, ih, List.map_cons, List.prod_cons]; congr 1; simp [genericVal]
    rw [canonMon, hlist, prod_X_pow_canonList, MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul,
      ← Fintype.prod_equiv (Equiv.refl (Fin n)) _ _ fun _ ↦ rfl,
      Finsupp.prod_mapDomain_index (by simp) (by intros; simp [pow_add]),
      Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (by intros; simp)]
  have hc0 : ∀ e ∈ S, c e = 0 := by
    intro e he
    have hcoeff := congrArg (fun p : MvPolynomial (GenericVar 0 n) R ↦
      p.coeff (e.mapDomain (fun a ↦ Sum.inl ((0 : Fin 1), a)))) hsum_zero
    let M0 := Matrix.blockTriangularSubalgebra R (MvPolynomial (GenericVar 0 n) R)
      (_root_.id : Fin 1 → Fin 1)
    have hval_sum : ((∑ e' ∈ S, c e' • (FreeAlgebra.lift R (genericVal R 0 n) (canonMon R e') :
          M0) : M0) : Matrix (Fin 1) (Fin 1) (MvPolynomial (GenericVar 0 n) R)) =
        ∑ e' ∈ S, (c e' • (FreeAlgebra.lift R (genericVal R 0 n) (canonMon R e') : M0) :
          Matrix (Fin 1) (Fin 1) (MvPolynomial (GenericVar 0 n) R)) := map_sum M0.val _ S
    rw [map_sum] at hcoeff; simp_rw [map_smul] at hcoeff
    rw [hval_sum, Matrix.sum_apply, Finset.sum_congr rfl fun e' _ ↦ by
      rw [Matrix.smul_apply, hcanon e', Algebra.smul_def, MvPolynomial.algebraMap_eq,
        MvPolynomial.C_mul_monomial, mul_one]] at hcoeff
    simp only [MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero, zero_apply] at hcoeff
    have hcoeff_mon : ∀ (e' : Fin n →₀ ℕ) (r : R),
        (MvPolynomial.monomial
          (e'.mapDomain (fun a ↦ Sum.inl ((0 : Fin 1), a) : Fin n → GenericVar 0 n)) r).coeff
          (e.mapDomain (fun a ↦ Sum.inl ((0 : Fin 1), a) : Fin n → GenericVar 0 n)) =
        if e.mapDomain (fun a ↦ Sum.inl ((0 : Fin 1), a) : Fin n → GenericVar 0 n) =
          e'.mapDomain (fun a ↦ Sum.inl ((0 : Fin 1), a) : Fin n → GenericVar 0 n)
        then r else 0 :=
      fun _ _ ↦ MvPolynomial.coeff_monomial _ _ _
    have hinj : Function.Injective (fun e' : Fin n →₀ ℕ ↦
        e'.mapDomain (fun a ↦ Sum.inl ((0 : Fin 1), a) : Fin n → GenericVar 0 n)) :=
      Finsupp.mapDomain_injective fun _ _ h ↦ by simpa using h
    rw [Finset.sum_congr rfl (fun e' _ ↦ hcoeff_mon e' (c e')), Finset.sum_eq_single e] at hcoeff
    · simpa using hcoeff
    · intro e' _ he'e; simp [hinj.ne he'e.symm]
    · exact fun hnot ↦ absurd he hnot
  have hsum0 : ∑ e ∈ S, c e • canonMon R e = 0 :=
    Finset.sum_eq_zero fun e he ↦ by rw [hc0 e he, zero_smul]
  rwa [hsum0, sub_zero] at hF

private lemma sum_triples_eq {n : ℕ} {A : Type*} [AddCommGroup A]
    (f₁ f₂ f₃ : Fin n → Fin n → Fin n → A) :
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c ∈ Finset.Ioi j, f₁ i j c) -
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c ∈ Finset.Ioi j, f₂ i j c) +
    (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c ∈ Finset.Ioi j, f₃ i j c) =
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c : Fin n,
      (if j < c then f₁ i j c else if i < c ∧ c < j then -f₂ i c j
        else if c < i then f₃ c i j else 0) := by
  have sum_ite_lt : ∀ (a : Fin n) (g : Fin n → A),
      (∑ x : Fin n, if a < x then g x else 0) = ∑ x ∈ Finset.Ioi a, g x := fun a g ↦ by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  have hsplit : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i, ∀ c : Fin n,
      (if j < c then f₁ i j c else if i < c ∧ c < j then -f₂ i c j
        else if c < i then f₃ c i j else 0) =
      (if j < c then f₁ i j c else 0) -
      (if i < c ∧ c < j then f₂ i c j else 0) +
      (if c < i then f₃ c i j else 0) := fun i j hj c ↦ by
    have hij := Finset.mem_Ioi.mp hj
    rcases lt_trichotomy c i with hci | hci | hic
    · have h1 : ¬ j < c := fun h ↦ lt_asymm (hij.trans h) hci
      have h2 : ¬ (i < c ∧ c < j) := fun h ↦ lt_asymm h.1 hci
      simp [hci, h1, h2]
    · subst hci; simp [lt_asymm hij]
    · rcases lt_trichotomy c j with hcj | hcj | hjc
      · simp [hic, hcj, lt_asymm hcj, lt_asymm hic]
      · subst hcj; simp
      · simp [hjc, lt_asymm hjc, lt_asymm (hij.trans hjc)]
  simp_rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
    Finset.sum_congr rfl fun c _ ↦ hsplit i j hj c, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sum_ite_lt j _).symm
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm]
      have h2 : (∑ c : Fin n, ∑ j ∈ Finset.Ioi i, if i < c ∧ c < j then f₂ i c j else 0) =
          ∑ c : Fin n, if i < c then ∑ j ∈ Finset.Ioi c, f₂ i c j else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases hic : i < c
        · simp only [hic, true_and, ↓reduceIte]
          rw [← Finset.sum_subset (Finset.Ioi_subset_Ioi hic.le)
            (fun j _ hj ↦ by
              have hncj : ¬ c < j := fun h ↦ hj (Finset.mem_Ioi.mpr h)
              simp [hncj])]
          exact Finset.sum_congr rfl fun j hj ↦ by
            have hcj : c < j := Finset.mem_Ioi.mp hj
            simp [hcj]
        · simp only [hic, false_and, ↓reduceIte, Finset.sum_const_zero]
      rw [h2, sum_ite_lt i]
  · have h3 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c : Fin n, if c < i then f₃ c i j else 0) =
        ∑ c : Fin n, ∑ i : Fin n, if c < i then ∑ j ∈ Finset.Ioi i, f₃ c i j else 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hci : c < i <;> simp [hci]
    rw [h3]
    exact Finset.sum_congr rfl fun c _ ↦ (sum_ite_lt c fun i ↦ ∑ j ∈ Finset.Ioi i, f₃ c i j).symm

private theorem mem_commutatorTwoSidedIdealPow_succ_of_lift_zero (R : Type*) [CommRing R] (n : ℕ) :
    ∀ (k : ℕ) (F : FreeAlgebra R (Fin n)),
      F ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k →
      (FreeAlgebra.lift R (genericVal R k n) F :
        Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial (GenericVar k n) R)) 0 (Fin.last k) = 0 →
      F ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k + 1)
  | 0, F, _, hzero => by
    rw [FreeAlgebra.commutatorTwoSidedIdealPow_one]
    exact mem_commutatorTwoSidedIdeal_of_lift_zero R n F (by simpa using hzero)
  | k' + 1, F, hF, hzero => by
    classical
    obtain ⟨S, H, hH, hF_nf⟩ := exists_normalForm_of_mem_pow_succ R k' n hF
    let P₁ := MvPolynomial (GenericVar (k' + 1) n) R
    let P₀ := MvPolynomial (GenericVar k' n) R
    let v₁ := genericVal R (k' + 1) n
    let v₀ := genericVal R k' n
    have hnf_zero : (FreeAlgebra.lift R v₁
        (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S, adMon R e (commPoly R i j) * H i j e) :
        Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) 0 (Fin.last (k' + 1)) = 0 := by
      have hdiff_zero : (FreeAlgebra.lift R v₁
          (F - ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S, adMon R e (commPoly R i j) * H i j e) :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) 0 (Fin.last (k' + 1)) = 0 := by
        have hfilt := lift_commutatorPow_mem_filter_of_commRing v₁ hF_nf
        exact (Matrix.mem_upperTriangularFilter_iff.mp hfilt) 0 (Fin.last (k' + 1)) (by simp)
      rw [map_sub, Subalgebra.coe_sub, Matrix.sub_apply, hzero, zero_sub, neg_eq_zero] at hdiff_zero
      exact hdiff_zero
    have hprod_eval : ∀ (i j : Fin n) (e : Fin n →₀ ℕ) (G : FreeAlgebra R (Fin n)),
        G ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k' →
        (FreeAlgebra.lift R v₁ (adMon R e (commPoly R i j) * G) :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) 0 (Fin.last (k' + 1)) =
        (FreeAlgebra.lift R v₁ (adMon R e (commPoly R i j)) :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) 0 (Fin.succ 0) *
        MvPolynomial.rename shiftGenericVar
          ((FreeAlgebra.lift R v₀ G :
            Matrix (Fin (k' + 1)) (Fin (k' + 1)) P₀) 0 (Fin.last k')) := by
      intro i j e G hG
      rw [map_mul, Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_succ]
      have hcomm1 : adMon R e (commPoly R i j) ∈
          FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 1 :=
        foldAd_mem_pow (canonList e)
          ((FreeAlgebra.commutatorTwoSidedIdealPow_one (R := R) (X := Fin n)).symm ▸
            FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _)
      have h00 : (FreeAlgebra.lift R v₁ (adMon R e (commPoly R i j)) :
          Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) 0 0 = 0 :=
        (Matrix.mem_upperTriangularFilter_iff.mp
          (lift_commutatorPow_mem_filter_of_commRing v₁ hcomm1)) 0 0 (by simp)
      rw [h00, zero_mul, zero_add, Fin.sum_univ_succ]
      have hrest : ∑ x : Fin k',
          (FreeAlgebra.lift R v₁ (adMon R e (commPoly R i j)) :
            Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) 0 x.succ.succ *
          (FreeAlgebra.lift R v₁ G : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁)
            x.succ.succ (Fin.last (k' + 1)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rcases k' with _ | k''
        · exact Fin.elim0 x
        · have hGx : (FreeAlgebra.lift R v₁ G : Matrix (Fin (k'' + 3)) (Fin (k'' + 3)) P₁)
              x.succ.succ (Fin.last (k'' + 2)) = 0 :=
            (Matrix.mem_upperTriangularFilter_iff.mp
              (lift_commutatorPow_mem_filter_of_commRing v₁ hG)) _ _ (by simp; omega)
          rw [hGx, mul_zero]
      rw [hrest, add_zero]; congr 1
      exact lift_genericVal_succ_succ R k' n G 0 (Fin.last k')
    let baseHom :
        R →+* MvPolynomial (Fin n) (MvPolynomial (Fin n) (MvPolynomial (GenericVar k' n) R)) :=
      (MvPolynomial.C.comp MvPolynomial.C).comp (MvPolynomial.C (R := R))
    let varMap : GenericVar (k' + 1) n →
        MvPolynomial (Fin n) (MvPolynomial (Fin n) (MvPolynomial (GenericVar k' n) R)) :=
      fun x ↦ match x with
        | Sum.inl (r, a) => Fin.cases
            (MvPolynomial.C (MvPolynomial.X a) +
              MvPolynomial.C (MvPolynomial.C (MvPolynomial.X (Sum.inl (0, a)))))
            (fun r' ↦ MvPolynomial.C (MvPolynomial.C (MvPolynomial.X (Sum.inl (r', a))))) r
        | Sum.inr (r, a) => Fin.cases (MvPolynomial.X a)
            (fun r' ↦ MvPolynomial.C (MvPolynomial.C (MvPolynomial.X (Sum.inr (r', a))))) r
    let Φ : MvPolynomial (GenericVar (k' + 1) n) R →+*
        MvPolynomial (Fin n) (MvPolynomial (Fin n) (MvPolynomial (GenericVar k' n) R)) :=
      MvPolynomial.eval₂Hom baseHom varMap
    have hΦ_Δ : ∀ a : Fin n, Φ (MvPolynomial.X (Sum.inl (0, a)) -
        MvPolynomial.X (Sum.inl (Fin.succ 0, a))) = MvPolynomial.C (MvPolynomial.X a) := fun a ↦ by
      dsimp only [Φ]; rw [map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      dsimp only [varMap]; rw [Fin.cases_zero, Fin.cases_succ]
      exact @add_sub_cancel_right (MvPolynomial (Fin n) (MvPolynomial (Fin n) P₀)) _ _ _
    have hΦ_y : ∀ a : Fin n, Φ (MvPolynomial.X (Sum.inr (0, a))) = MvPolynomial.X a := fun a ↦ by
      dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_X']; simp [varMap]
    have hΦ_shift : ∀ q : P₀, Φ (MvPolynomial.rename shiftGenericVar q) =
        MvPolynomial.C (MvPolynomial.C q) := fun q ↦ by
      induction q using MvPolynomial.induction_on with
      | C r => rw [MvPolynomial.rename_C]; dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_C]; rfl
      | add _ _ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
      | mul_X _ x hp =>
        rw [map_mul, MvPolynomial.rename_X, map_mul, hp]
        dsimp only [Φ]; rw [MvPolynomial.eval₂Hom_X']
        rcases x with ⟨r, a⟩ | ⟨r, a⟩ <;> simp [varMap, shiftGenericVar]
    let evalImg : FreeAlgebra R (Fin n) →+ P₀ :=
      { toFun := fun G ↦ (FreeAlgebra.lift R v₀ G : Matrix (Fin (k' + 1)) (Fin (k' + 1)) P₀) 0
          (Fin.last k')
        map_zero' := by simp
        map_add' := fun _ _ ↦ by simp }
    let W₀ : AddSubgroup P₀ := AddSubgroup.map evalImg
      { carrier := FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k'
        zero_mem' := zero_mem _, add_mem' := add_mem, neg_mem' := neg_mem }
    have hW₀_mem : ∀ G ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k',
        evalImg G ∈ W₀ := fun G hG ↦ ⟨G, hG, rfl⟩
    let toMv : ((Fin n →₀ ℕ) →₀ W₀) →+ MvPolynomial (Fin n) P₀ :=
      { toFun := fun f ↦ f.sum fun e w ↦ MvPolynomial.monomial e (w : P₀)
        map_zero' := Finsupp.sum_zero_index
        map_add' := fun _ _ ↦ Finsupp.sum_add_index' (by simp) (by intros; simp [map_add]) }
    have htoMv_single : ∀ (e : Fin n →₀ ℕ) (w : W₀),
        toMv (Finsupp.single e w) = MvPolynomial.monomial e (w : P₀) := fun e w ↦ by
      change (Finsupp.single e w).sum (fun e' w' ↦ MvPolynomial.monomial e' (w' : P₀)) = _
      rw [Finsupp.sum_single_index (by simp)]
    have htoMv_coeff : ∀ (g : (Fin n →₀ ℕ) →₀ W₀) (e : Fin n →₀ ℕ),
        (toMv g).coeff e = (g e : P₀) := fun g e ↦ by
      induction g using Finsupp.induction with
      | zero => simp
      | single_add d w _ _ _ ih =>
        simp only [map_add, htoMv_single, AddMonoidAlgebra.coeff_add, add_apply,
          MvPolynomial.coeff_monomial, Finsupp.single_apply, ih]
        by_cases hed : e = d <;> simp [hed]
    have htoMv_inj : Function.Injective toMv := by
      rw [injective_iff_map_eq_zero]; intro f hf
      apply Finsupp.ext; intro e; apply Subtype.ext
      have hcoeff := congrArg (fun p : MvPolynomial (Fin n) P₀ ↦ p.coeff e) hf
      rw [htoMv_coeff] at hcoeff
      simpa using hcoeff
    have htoMv_mulX : ∀ (i : Fin n) (f : (Fin n →₀ ℕ) →₀ W₀),
        toMv (Finsupp.shiftAdd i f) = MvPolynomial.X i * toMv f := fun i f ↦ by
      induction f using Finsupp.induction with
      | zero => simp
      | single_add d w _ _ _ ih =>
        simp only [map_add, Finsupp.shiftAdd_single, htoMv_single, mul_add]
        rw [← ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          add_comm (Finsupp.single i 1) d]
    let A_poly : Fin n → Fin n → ((Fin n →₀ ℕ) →₀ W₀) := fun i j ↦
      if hij : i < j then ∑ e ∈ S, Finsupp.single e ⟨evalImg (H i j e), hW₀_mem _ (hH i j e)⟩
      else if hji : j < i then
        -(∑ e ∈ S, Finsupp.single e ⟨evalImg (H j i e), hW₀_mem _ (hH j i e)⟩)
      else 0
    have hA_diag : ∀ i, A_poly i i = 0 := fun i ↦ by simp [A_poly]
    have hA_skew : ∀ i j, A_poly i j = -A_poly j i := fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [A_poly, hij, lt_asymm hij]
      · simp [A_poly]
      · simp [A_poly, hji, lt_asymm hji]
    have hΦ_eq : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        MvPolynomial.C (toMv (A_poly i j)) *
          (MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X j -
           MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.X i) = 0 := by
      have h0 := congrArg Φ hnf_zero; rw [map_zero] at h0
      let M_sub := Matrix.blockTriangularSubalgebra R P₁ (_root_.id : Fin (k' + 2) → Fin (k' + 2))
      have hval_n : ∀ (s : Finset (Fin n)) (g : Fin n → M_sub),
          ((∑ x ∈ s, g x : M_sub) : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) =
            ∑ x ∈ s, (g x : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) :=
        fun s g ↦ map_sum M_sub.val g s
      have hval_S : ∀ (s : Finset (Fin n →₀ ℕ)) (g : (Fin n →₀ ℕ) → M_sub),
          ((∑ x ∈ s, g x : M_sub) : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) =
            ∑ x ∈ s, (g x : Matrix (Fin (k' + 2)) (Fin (k' + 2)) P₁) :=
        fun s g ↦ map_sum M_sub.val g s
      rw [← h0, map_sum, hval_n, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum, hval_n, Matrix.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hA_ij : toMv (A_poly i j) = ∑ e ∈ S, MvPolynomial.monomial e (evalImg (H i j e)) := by
        simp [A_poly, hij, map_sum, htoMv_single]
      rw [hA_ij, map_sum MvPolynomial.C _ S, Finset.sum_mul, map_sum, hval_S, Matrix.sum_apply,
        map_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [hprod_eval i j e (H i j e) (hH i j e), map_mul, lift_genericVal_adMon_zero_one,
        map_mul, map_prod, map_sub, map_mul, map_mul, hΦ_shift]
      simp only [hΦ_Δ, hΦ_y, map_pow]
      have hmon : (∏ a : Fin n, (MvPolynomial.X a : MvPolynomial (Fin n) P₀) ^ e a) *
          MvPolynomial.C (evalImg (H i j e)) = MvPolynomial.monomial e (evalImg (H i j e)) := by
        rw [mul_comm, MvPolynomial.monomial_eq,
          Finsupp.prod_of_support_subset e (Finset.subset_univ _) _ (by intros; simp)]
      simp_rw [← map_pow]
      rw [← map_prod MvPolynomial.C, mul_assoc, mul_comm (_ * MvPolynomial.X j - _), ← mul_assoc]
      rw [show ((FreeAlgebra.lift R v₀ (H i j e) : Matrix (Fin (k' + 1)) (Fin (k' + 1)) P₀)
          0 (Fin.last k')) = evalImg (H i j e) from rfl, ← MvPolynomial.C_mul, hmon]
    have hA_ker : ∀ q : Fin n, ∑ i : Fin n, Finsupp.shiftAdd i (A_poly i q) = 0 := fun q ↦ by
      apply htoMv_inj; rw [map_sum, map_zero]; simp_rw [htoMv_mulX]
      have hcoeff_q := congrArg (fun p : MvPolynomial (Fin n) (MvPolynomial (Fin n) P₀) ↦
        p.coeff (Finsupp.single q 1)) hΦ_eq
      simp only [AddMonoidAlgebra.coeff_zero, zero_apply,
        MvPolynomial.coeff_sum] at hcoeff_q
      have hcoeff_CX : ∀ (a : MvPolynomial (Fin n) P₀) (r : Fin n),
          (MvPolynomial.C a * MvPolynomial.X r).coeff (Finsupp.single q 1) =
            if r = q then a else 0 := fun a r ↦ by
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
        by_cases hrq : r = q
        · subst hrq; simp
        · have hne : (Finsupp.single q 1 : Fin n →₀ ℕ) ≠ Finsupp.single r 1 :=
            fun h ↦ hrq (Finsupp.single_left_injective one_ne_zero h).symm
          simp [hrq, hne]
      have hcoeff_sub : ∀ p₁ p₂ : MvPolynomial (Fin n) (MvPolynomial (Fin n) P₀),
          (p₁ - p₂).coeff (Finsupp.single q 1) =
            p₁.coeff (Finsupp.single q 1) - p₂.coeff (Finsupp.single q 1) := fun _ _ ↦ rfl
      have hsum_q : ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          ((MvPolynomial.C (toMv (A_poly i j)) *
            (MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X j -
             MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.X i)).coeff
              (Finsupp.single q 1)) =
          ∑ i : Fin n, MvPolynomial.X i * toMv (A_poly i q) := by
        have hterm : ∀ i j : Fin n,
            ((MvPolynomial.C (toMv (A_poly i j)) *
              (MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X j -
               MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.X i)).coeff
                (Finsupp.single q 1)) =
            (if j = q then toMv (A_poly i j) * MvPolynomial.X i else 0) -
              (if i = q then toMv (A_poly i j) * MvPolynomial.X j else 0) := fun i j ↦ by
          have hm : MvPolynomial.C (toMv (A_poly i j)) *
              (MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X j -
               MvPolynomial.C (MvPolynomial.X j) * MvPolynomial.X i) =
              MvPolynomial.C (toMv (A_poly i j) * MvPolynomial.X i) * MvPolynomial.X j -
              MvPolynomial.C (toMv (A_poly i j) * MvPolynomial.X j) * MvPolynomial.X i := by
            rw [map_mul MvPolynomial.C, map_mul MvPolynomial.C]; ring
          rw [hm, hcoeff_sub, hcoeff_CX, hcoeff_CX]
        simp_rw [hterm, Finset.sum_sub_distrib]
        have h1 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
              if j = q then toMv (A_poly i j) * MvPolynomial.X i else 0) =
            ∑ i ∈ Finset.Iio q, MvPolynomial.X i * toMv (A_poly i q) := by
          have hIio : (∑ i ∈ Finset.Iio q, MvPolynomial.X i * toMv (A_poly i q)) =
              ∑ i : Fin n, if i < q then MvPolynomial.X i * toMv (A_poly i q) else 0 := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            exact Finset.sum_congr (by ext i; simp) fun _ _ ↦ rfl
          rw [hIio]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hiq : i < q
          · rw [Finset.sum_eq_single q]
            · simp [hiq, mul_comm]
            · intro j _ hjq; simp [hjq]
            · intro hnot; exact absurd (Finset.mem_Ioi.mpr hiq) hnot
          · simp only [hiq, ↓reduceIte]
            exact Finset.sum_eq_zero fun j hj ↦ by
              simp [ne_of_gt (lt_of_le_of_lt (not_lt.mp hiq) (Finset.mem_Ioi.mp hj))]
        have h2 : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
              if i = q then toMv (A_poly i j) * MvPolynomial.X j else 0) =
            ∑ j ∈ Finset.Ioi q, toMv (A_poly q j) * MvPolynomial.X j := by
          rw [Finset.sum_eq_single q]
          · simp
          · intro i _ hiq; exact Finset.sum_eq_zero fun j _ ↦ by simp [hiq]
          · intro hnot; exact absurd (Finset.mem_univ q) hnot
        have hsplit : ∑ i : Fin n, MvPolynomial.X i * toMv (A_poly i q) =
            (∑ i ∈ Finset.Iio q, MvPolynomial.X i * toMv (A_poly i q)) +
              (MvPolynomial.X q * toMv (A_poly q q) +
                ∑ i ∈ Finset.Ioi q, MvPolynomial.X i * toMv (A_poly i q)) := by
          have hIio_eq : Finset.Iio q = Finset.univ.filter (· < q) := by ext i; simp
          have hIoi_eq : Finset.Ioi q = Finset.univ.filter (q < ·) := by ext i; simp
          rw [hIio_eq, hIoi_eq]
          have hdisj : Disjoint (Finset.univ.filter (· < q))
              (insert q (Finset.univ.filter (q < ·))) := by
            rw [Finset.disjoint_insert_right]
            exact ⟨by simp, Finset.disjoint_filter.mpr fun _ _ hi1 hi2 ↦ lt_asymm hi1 hi2⟩
          have huniv : Finset.univ = Finset.univ.filter (· < q) ∪
              insert q (Finset.univ.filter (q < ·)) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_insert, true_and, true_iff]
            rcases lt_trichotomy i q with h | rfl | h <;> tauto
          conv_lhs => rw [huniv, Finset.sum_union hdisj, Finset.sum_insert (by simp)]
        rw [h1, h2, hsplit, hA_diag q, map_zero, mul_zero, zero_add, sub_eq_add_neg,
          ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hA_skew j q, map_neg]; ring
      rw [← hsum_q, hcoeff_q]
    obtain ⟨B, hB_diag, hB_12, hB_23, hB_rec⟩ :=
      Finsupp.koszul_exact_deg_two n A_poly hA_diag hA_skew hA_ker
    let S_B : Finset (Fin n →₀ ℕ) :=
      Finset.univ.biUnion fun i ↦ Finset.univ.biUnion fun j ↦
        Finset.univ.biUnion fun c ↦ (B i j c).support
    let G₀ : Fin n → Fin n → Fin n → (Fin n →₀ ℕ) → FreeAlgebra R (Fin n) := fun i j c e ↦
      Classical.choose (B i j c e).property
    have hG₀_mem : ∀ i j c e, G₀ i j c e ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k' :=
      fun i j c e ↦ (Classical.choose_spec (B i j c e).property).1
    have hG₀_eval : ∀ i j c e, evalImg (G₀ i j c e) = ((B i j c e : P₀)) :=
      fun i j c e ↦ (Classical.choose_spec (B i j c e).property).2
    let G_alt : Fin n → Fin n → Fin n → (Fin n →₀ ℕ) → FreeAlgebra R (Fin n) := fun i j c e ↦
      if i < j ∧ j < c then G₀ i j c e else if i < c ∧ c < j then -G₀ i c j e
      else if c < i ∧ i < j then G₀ c i j e else 0
    have hG_alt_mem : ∀ i j c e,
        G_alt i j c e ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) k' := by
      intro i j c e; dsimp only [G_alt]
      split_ifs; exacts [hG₀_mem _ _ _ _, neg_mem (hG₀_mem _ _ _ _), hG₀_mem _ _ _ _, zero_mem _]
    have hG_alt_eval : ∀ {i j : Fin n}, i < j → ∀ (c : Fin n) (e : Fin n →₀ ℕ),
        evalImg (G_alt i j c e) = ((B i j c e : P₀)) := by
      intro i j hij c e
      rcases lt_trichotomy c i with hci | hci | hic
      · have hG : G_alt i j c e = G₀ c i j e := by
          dsimp only [G_alt]; simp [hci, hij, lt_asymm (hci.trans hij), lt_asymm hci]
        rw [hG, hG₀_eval]
        have hB1 : B c i j = B i j c := by rw [hB_12 i c j, hB_23 i j c, neg_neg]
        exact congrArg (fun f : (Fin n →₀ ℕ) →₀ W₀ ↦ (f e : P₀)) hB1
      · subst hci
        have hG : G_alt c j c e = 0 := by dsimp only [G_alt]; simp [lt_asymm hij]
        rw [hG, map_zero, hB_diag c j c (Or.inr (Or.inr rfl))]; rfl
      · rcases lt_trichotomy c j with hcj | hcj | hjc
        · have hG : G_alt i j c e = -G₀ i c j e := by
            dsimp only [G_alt]; simp [hic, hcj, lt_asymm hcj]
          rw [hG, map_neg, hG₀_eval]
          have hB2 : -B i c j = B i j c := by rw [hB_23 i c j]
          exact congrArg (fun f : (Fin n →₀ ℕ) →₀ W₀ ↦ (f e : P₀)) hB2
        · subst hcj
          have hG : G_alt i c c e = 0 := by dsimp only [G_alt]; simp [lt_asymm hic]
          rw [hG, map_zero, hB_diag i c c (Or.inr (Or.inl rfl))]; rfl
        · have hG : G_alt i j c e = G₀ i j c e := by dsimp only [G_alt]; simp [hij, hjc]
          rw [hG, hG₀_eval]
    let J : FreeAlgebra R (Fin n) :=
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c : Fin n, ∑ e ∈ S_B,
        adMon R (e + Finsupp.single c 1) (commPoly R i j) * G_alt i j c e
    have hJ_mem : J ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2) := by
      have had_swap : ∀ (c : Fin n) (e : Fin n →₀ ℕ) (U : FreeAlgebra R (Fin n)),
          U ∈ FreeAlgebra.commutatorTwoSidedIdeal R (Fin n) →
          adMon R (e + Finsupp.single c 1) U - adMon R e (adGen R c U) ∈
            FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 2 := by
        intro c e U hU
        have hperm : (canonList (e + Finsupp.single c 1)).Perm (canonList e ++ [c]) := by
          rw [List.perm_iff_count]; intro b
          rw [List.count_append, count_canonList, count_canonList, List.count_singleton,
            add_apply, Finsupp.single_apply]
          by_cases hcb : c = b
          · subst hcb; simp
          · simp [hcb, Ne.symm hcb]
        have hfold_append : ∀ (l : List (Fin n))
            (f : FreeAlgebra R (Fin n) →ₗ[R] FreeAlgebra R (Fin n)) (V : FreeAlgebra R (Fin n)),
            (l.foldr (fun a g ↦ (adGen R a).comp g) f) V = foldAd R l (f V) := by
          intro l f V; induction l with | nil => rfl | cons a as ih => simp [foldAd, ih]
        have hsub := foldAd_perm_sub_mem hperm hU
        simp only [foldAd, List.foldr_append, List.foldr_cons, List.foldr_nil] at hsub
        rwa [← foldAd, hfold_append (canonList e) ((adGen R c).comp LinearMap.id) U] at hsub
      let J_base : FreeAlgebra R (Fin n) :=
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c ∈ Finset.Ioi j, ∑ e ∈ S_B,
          adMon R e (adGen R c (commPoly R i j) - adGen R j (commPoly R i c) +
            adGen R i (commPoly R j c)) * G₀ i j c e
      have hJ_base_zero : J_base = 0 := Finset.sum_eq_zero fun i _ ↦
        Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun c _ ↦
          Finset.sum_eq_zero fun e _ ↦ by
            have hjac : adGen R c (commPoly R i j) - adGen R j (commPoly R i c) +
                adGen R i (commPoly R j c) = 0 := by
              simp only [adGen, LinearMap.coe_mk, AddHom.coe_mk, commPoly]; noncomm_ring
            rw [hjac, map_zero, zero_mul]
      have hJ_split : J =
          (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c ∈ Finset.Ioi j, ∑ e ∈ S_B,
            adMon R (e + Finsupp.single c 1) (commPoly R i j) * G₀ i j c e) -
          (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c ∈ Finset.Ioi j, ∑ e ∈ S_B,
            adMon R (e + Finsupp.single j 1) (commPoly R i c) * G₀ i j c e) +
          (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ c ∈ Finset.Ioi j, ∑ e ∈ S_B,
            adMon R (e + Finsupp.single i 1) (commPoly R j c) * G₀ i j c e) := by
        rw [sum_triples_eq]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦
          Finset.sum_congr rfl fun c _ ↦ ?_
        have hij := Finset.mem_Ioi.mp hj; dsimp only [G_alt]
        rcases lt_trichotomy c i with hci | hci | hic
        · have h1 : ¬ j < c := fun h ↦ lt_asymm (hij.trans h) hci
          have h2 : ¬ (i < c ∧ c < j) := fun h ↦ lt_asymm h.1 hci
          simp [hij, hci, h1, h2]
        · subst hci; simp [lt_asymm hij]
        · rcases lt_trichotomy c j with hcj | hcj | hjc
          · simp [hij, hic, hcj, lt_asymm hcj, Finset.sum_neg_distrib]
          · subst hcj; simp [lt_asymm hic]
          · simp [hij, hjc]
      have hJ_diff : J - J_base ∈ FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2) := by
        rw [hJ_split]; dsimp only [J_base]
        simp_rw [map_add, map_sub, add_mul, sub_mul, Finset.sum_add_distrib,
          Finset.sum_sub_distrib]
        rw [show ∀ a b c a' b' c' : FreeAlgebra R (Fin n),
          (a - b + c) - (a' - b' + c') = (a - a') - (b - b') + (c - c') by intros; abel]
        refine add_mem (sub_mem ?_ ?_) ?_ <;>
        · simp_rw [← Finset.sum_sub_distrib]
          refine sum_mem fun i _ ↦ sum_mem fun j _ ↦ sum_mem fun c _ ↦ sum_mem fun e _ ↦ ?_
          rw [← sub_mul, show k' + 2 = 2 + k' by omega]
          exact FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow
            (had_swap _ e _ (FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _))
            (hG₀_mem i j c e)
      simpa [hJ_base_zero] using hJ_diff
    let S_all : Finset (Fin n →₀ ℕ) :=
      S ∪ Finset.univ.biUnion fun c : Fin n ↦ S_B.image (· + Finsupp.single c 1)
    let H_pad : Fin n → Fin n → (Fin n →₀ ℕ) → FreeAlgebra R (Fin n) :=
      fun i j e' ↦ if e' ∈ S then H i j e' else 0
    let G_comb : Fin n → Fin n → (Fin n →₀ ℕ) → FreeAlgebra R (Fin n) := fun i j e' ↦
      ∑ c : Fin n, if 1 ≤ e' c ∧ e' - Finsupp.single c 1 ∈ S_B then
        G_alt i j c (e' - Finsupp.single c 1) else 0
    have h_diff_mem : ∀ i : Fin n, ∀ j ∈ Finset.Ioi i, ∀ e' ∈ S_all,
        H_pad i j e' - G_comb i j e' ∈
          FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 1) := by
      intro i j hj e' _; have hij := Finset.mem_Ioi.mp hj
      refine mem_commutatorTwoSidedIdealPow_succ_of_lift_zero R n k' (H_pad i j e' - G_comb i j e')
        (sub_mem (by dsimp only [H_pad]; split_ifs; exacts [hH _ _ _, zero_mem _])
          (sum_mem fun c _ ↦ by split_ifs; exacts [hG_alt_mem _ _ _ _, zero_mem _])) ?_
      change evalImg (H_pad i j e' - G_comb i j e') = 0; rw [map_sub, sub_eq_zero]
      have hG_eval : evalImg (G_comb i j e') =
          ∑ c : Fin n, ((Finsupp.shiftAdd c (B i j c) e' : W₀) : P₀) := by
        dsimp only [G_comb]; rw [map_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hc : (Finsupp.shiftAdd c (B i j c) e' : P₀) =
            if 1 ≤ e' c ∧ e' - Finsupp.single c 1 ∈ S_B then
              ((B i j c (e' - Finsupp.single c 1) : W₀) : P₀) else 0 := by
          have hmv := congrArg (fun p : MvPolynomial (Fin n) P₀ ↦ p.coeff e')
            (htoMv_mulX c (B i j c)); rw [htoMv_coeff] at hmv
          have hmx : (MvPolynomial.X c * toMv (B i j c)).coeff e' =
              if 1 ≤ e' c then (toMv (B i j c)).coeff (e' - Finsupp.single c 1) else 0 := by
            rw [mul_comm, MvPolynomial.coeff_mul_X']
            by_cases hc1 : 1 ≤ e' c
            · have hmem : c ∈ e'.support := Finsupp.mem_support_iff.mpr (by omega)
              simp [hc1, hmem]
            · have hnmem : c ∉ e'.support :=
                fun h ↦ absurd (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h)) hc1
              simp [hc1, hnmem]
          rw [hmv, hmx, htoMv_coeff]
          by_cases hc1 : 1 ≤ e' c
          · by_cases hsupp : e' - Finsupp.single c 1 ∈ S_B
            · simp [hc1, hsupp]
            · have hnot_mem : e' - Finsupp.single c 1 ∉ (B i j c).support := fun hm ↦ hsupp
                (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
                  ⟨j, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, hm⟩⟩⟩)
              simp [hc1, hsupp, Finsupp.notMem_support_iff.mp hnot_mem]
          · simp [hc1]
        rw [hc]; split_ifs; exacts [hG_alt_eval hij c (e' - Finsupp.single c 1), by simp]
      have hB_sum : ∑ c : Fin n, Finsupp.shiftAdd c (B i j c) e' = A_poly i j e' := by
        simpa using congrArg (fun f : (Fin n →₀ ℕ) →₀ W₀ ↦ f e') (hB_rec i j).symm
      have hB_sum' : (∑ c : Fin n, ((Finsupp.shiftAdd c (B i j c) e' : W₀) : P₀)) =
          ((A_poly i j e' : W₀) : P₀) := by
        rw [show (∑ c : Fin n, ((Finsupp.shiftAdd c (B i j c) e' : W₀) : P₀)) =
            W₀.subtype (∑ c : Fin n, Finsupp.shiftAdd c (B i j c) e') from
          (map_sum W₀.subtype _ _).symm, hB_sum]; rfl
      rw [hG_eval, hB_sum']
      have hA_eval : ((A_poly i j e' : W₀) : P₀) = if e' ∈ S then evalImg (H i j e') else 0 := by
        simp only [A_poly, hij, ↓reduceDIte, sum_apply]
        by_cases heS : e' ∈ S
        · simp only [heS, ↓reduceIte]; rw [Finset.sum_eq_single e']
          · simp
          · intro e _ hee'; simp [hee']
          · exact fun hnot ↦ absurd heS hnot
        · simp only [heS, ↓reduceIte]
          have h0 : (∑ e ∈ S, (Finsupp.single e
              (⟨evalImg (H i j e), hW₀_mem _ (hH i j e)⟩ : W₀)) e') = 0 :=
            Finset.sum_eq_zero fun e he ↦ by simp [show e ≠ e' from fun h ↦ heS (h ▸ he)]
          rw [h0]; rfl
      rw [hA_eval]; dsimp only [H_pad]; split_ifs <;> simp
    have hH_sum_eq : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
          adMon R e (commPoly R i j) * H i j e) =
        ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e' ∈ S_all,
          adMon R e' (commPoly R i j) * H_pad i j e' := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [H_pad, mul_ite, mul_zero, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext e; simp [S_all]) fun _ _ ↦ rfl
    have hJ_eq : J = ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e' ∈ S_all,
        adMon R e' (commPoly R i j) * G_comb i j e' := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [G_comb]; simp_rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      simp only [mul_ite, mul_zero, ← Finset.sum_filter]
      refine Finset.sum_bij (fun e _ ↦ e + Finsupp.single c 1)
        (fun e he ↦ Finset.mem_filter.mpr ⟨Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, Finset.mem_image_of_mem _ he⟩),
          by simp, by simpa⟩)
        (fun _ _ _ _ h ↦ add_right_cancel h) ?_ (fun _ _ ↦ by simp)
      intro e' he'; have hf := Finset.mem_filter.mp he'
      refine ⟨e' - Finsupp.single c 1, hf.2.2, ?_⟩
      ext a; have hc1 := hf.2.1; by_cases hca : c = a
      · subst hca; simp; omega
      · simp [Ne.symm hca]
    have hnf_sub_J : (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
          adMon R e (commPoly R i j) * H i j e) - J ∈
        FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) (k' + 2) := by
      rw [hH_sum_eq, hJ_eq, ← Finset.sum_sub_distrib]; refine sum_mem fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine sum_mem fun j hj ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine sum_mem fun e' he' ↦ ?_
      rw [← mul_sub, show k' + 2 = 1 + (k' + 1) by omega]
      have hcomm1 : adMon R e' (commPoly R i j) ∈
          FreeAlgebra.commutatorTwoSidedIdealPow R (Fin n) 1 :=
        foldAd_mem_pow (canonList e')
          ((FreeAlgebra.commutatorTwoSidedIdealPow_one (R := R) (X := Fin n)).symm ▸
            FreeAlgebra.sub_mul_mem_commutatorTwoSidedIdeal _ _)
      exact FreeAlgebra.mul_mem_commutatorTwoSidedIdealPow hcomm1 (h_diff_mem i j hj e' he')
    have hfinal : F = (F - ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
          adMon R e (commPoly R i j) * H i j e) +
        ((∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∑ e ∈ S,
          adMon R e (commPoly R i j) * H i j e) - J) + J := by abel
    rw [hfinal]; exact add_mem (add_mem hF_nf hnf_sub_J) hJ_mem

private theorem tIdeal_upperTriangular_fin_le_commutatorPow (K : Type*) [Field K] [Infinite K]
    (n m : ℕ) :
    Algebra.tIdeal K (Fin n) (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) ≤
      FreeAlgebra.commutatorTwoSidedIdealPow K (Fin n) m := by
  induction m with
  | zero => simp
  | succ k ih =>
    intro F hF
    have hFk : F ∈ FreeAlgebra.commutatorTwoSidedIdealPow K (Fin n) k := by
      rcases k with _ | k'
      · simp
      · exact ih (Algebra.tIdeal_upperTriangular_succ_succ_le K (Fin n) k' hF)
    rw [Algebra.mem_tIdeal_iff] at hF
    have hzero : (FreeAlgebra.lift K (genericVal K k n) F : Matrix (Fin (k + 1)) (Fin (k + 1))
        (MvPolynomial (GenericVar k n) K)) 0 (Fin.last k) = 0 := by
      apply MvPolynomial.funext; intro α
      let φ : MvPolynomial (GenericVar k n) K →ₐ[K] K := MvPolynomial.aeval α
      let vα : Fin n →
          Matrix.blockTriangularSubalgebra K K (_root_.id : Fin (k + 1) → Fin (k + 1)) :=
        fun a ↦ mapUpperTriangular φ (k + 1) (genericVal K k n a)
      have hcomp : (mapUpperTriangular φ (k + 1)).comp (FreeAlgebra.lift K (genericVal K k n)) =
          FreeAlgebra.lift K vα := by
        apply FreeAlgebra.hom_ext; funext a; apply Subtype.ext; ext r s
        simp [vα, mapUpperTriangular]
      have hmat := congrArg (fun M :
          Matrix.blockTriangularSubalgebra K K (_root_.id : Fin (k + 1) → Fin (k + 1)) ↦
        (M : Matrix (Fin (k + 1)) (Fin (k + 1)) K) 0 (Fin.last k)) (hF vα)
      rw [← hcomp, AlgHom.comp_apply] at hmat
      simpa [φ, mapUpperTriangular, MvPolynomial.coe_aeval_eq_eval] using hmat
    exact mem_commutatorTwoSidedIdealPow_succ_of_lift_zero K n k F hFk hzero

private lemma exists_fin_rename_freeAlgebra {R X : Type*} [CommRing R] [Nonempty X]
    (f : FreeAlgebra R X) :
    ∃ (n : ℕ) (e : Fin (n + 1) → X) (g : FreeAlgebra R (Fin (n + 1))),
      Function.Injective e ∧ FreeAlgebra.rename e g = f := by
  classical
  let S : Finset X :=
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support.biUnion fun w ↦ w.toList.toFinset
  have hS : ∀ w : FreeMonoid X, FreeAlgebra.wordCoeff f w ≠ 0 → ∀ x ∈ w.toList, x ∈ S :=
    fun w hw x hx ↦
      Finset.mem_biUnion.mpr ⟨w, Finsupp.mem_support_iff.mpr hw, List.mem_toFinset.mpr hx⟩
  by_cases hSne : S.Nonempty
  · let eS := S.equivFin
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hSne)
    let e : Fin (n + 1) → X := fun i ↦ (eS.symm (Fin.cast hn.symm i)).val
    have he : Function.Injective e := fun i j hij ↦ Fin.ext <| by
      have hcast : Fin.cast hn.symm i = Fin.cast hn.symm j := eS.symm.injective (Subtype.ext hij)
      simpa using congrArg Fin.val hcast
    let g : FreeAlgebra R (Fin (n + 1)) :=
      ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
        FreeAlgebra.wordCoeff f w •
          (w.toList.map fun x ↦ if hx : x ∈ S then
            FreeAlgebra.ι R (Fin.cast hn (eS ⟨x, hx⟩)) else 0).prod
    refine ⟨n, e, g, he, ?_⟩
    rw [map_sum]; conv_rhs => rw [FreeAlgebra.eq_sum_wordCoeff_list_prod_map_ι f]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    rw [map_smul, map_list_prod, List.map_map]; congr 2
    refine List.map_congr_left fun x hx ↦ ?_; simp [hS w (Finsupp.mem_support_iff.mp hw) x hx, e]
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    have hsupp_const : ∀ w : FreeMonoid X, FreeAlgebra.wordCoeff f w ≠ 0 → w = 1 := by
      intro w hw; ext1; by_contra hne
      cases hwl : w.toList with
      | nil => exact hne (by simpa using hwl)
      | cons x _ => have hxS := hS w hw x (by simp [hwl]); simp [hSne] at hxS
    have hf_const : f = algebraMap R (FreeAlgebra R X) (FreeAlgebra.wordCoeff f 1) := by
      apply FreeAlgebra.ext
      intro w
      rw [FreeAlgebra.wordCoeff_algebraMap]; by_cases hw1 : w = 1
      · subst hw1; simp
      · have hwl : w.toList ≠ [] := fun h ↦ hw1 (FreeMonoid.ext (by simpa using h))
        by_contra hne; exact hw1 (hsupp_const w (by simpa [hwl] using hne))
    obtain ⟨x₀⟩ := ‹Nonempty X›
    exact ⟨0, fun _ ↦ x₀, algebraMap R (FreeAlgebra R (Fin 1)) (FreeAlgebra.wordCoeff f 1),
      fun i j _ ↦ Fin.ext (by omega), by rw [AlgHom.commutes, ← hf_const]⟩

/-- **Drensky's Theorem**: over any infinite field `K`, for any alphabet `X` and matrix size `m`,
the verbal $T$-ideal of the upper triangular matrix algebra `T_m(K)` equals the `m`-th power of
the commutator two-sided ideal of `FreeAlgebra K X`. -/
theorem tIdeal_upperTriangular_eq_commutatorPow (K X : Type*) [Field K] [Infinite K] (m : ℕ) :
    tIdeal K X (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) =
      FreeAlgebra.commutatorTwoSidedIdealPow K X m := by
  classical
  refine le_antisymm ?_ (FreeAlgebra.commutatorTwoSidedIdealPow_le_tIdeal K X m)
  intro f hf
  by_cases hX : Nonempty X
  · obtain ⟨n, e, g, he, rfl⟩ := exists_fin_rename_freeAlgebra f
    let π : X → Fin (n + 1) := Function.invFun e
    have hπe : π ∘ e = _root_.id := funext (Function.leftInverse_invFun he)
    have hg : g ∈ tIdeal K (Fin (n + 1))
        (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) := by
      rw [mem_tIdeal_iff] at hf ⊢
      have hg' : FreeAlgebra.rename π (FreeAlgebra.rename e g) = g := by
        rw [FreeAlgebra.rename_rename, hπe, FreeAlgebra.rename_id, AlgHom.id_apply]
      rw [← hg']; exact hf.rename π
    exact FreeAlgebra.map_mem_commutatorTwoSidedIdealPow (FreeAlgebra.rename e)
      (tIdeal_upperTriangular_fin_le_commutatorPow K (n + 1) m hg)
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hX
    let e : Fin 0 → X := Fin.elim0; let π : X → Fin 0 := fun x ↦ hEmpty.elim x
    have hf' : FreeAlgebra.rename e (FreeAlgebra.rename π f) = f := by
      rw [FreeAlgebra.rename_rename, show e ∘ π = _root_.id from funext fun x ↦ hEmpty.elim x,
        FreeAlgebra.rename_id, AlgHom.id_apply]
    have hg : FreeAlgebra.rename π f ∈ tIdeal K (Fin 0)
        (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) := by
      rw [mem_tIdeal_iff] at hf ⊢; exact hf.rename π
    rw [← hf']
    exact FreeAlgebra.map_mem_commutatorTwoSidedIdealPow (FreeAlgebra.rename e)
      (tIdeal_upperTriangular_fin_le_commutatorPow K 0 m hg)

/-- **Drensky's Theorem (Single-Generator Form on `ℕ`)**: over any infinite field `K`, the verbal
$T$-ideal of `T_m(K)` in `FreeAlgebra K ℕ` is generated as a $T$-ideal by the product of `m`
disjoint two-variable commutators. -/
theorem tIdeal_upperTriangular_nat_eq_tIdealSpan (K : Type*) [Field K] [Infinite K] (m : ℕ) :
    tIdeal K ℕ (Matrix.blockTriangularSubalgebra K K (_root_.id : Fin m → Fin m)) =
      FreeAlgebra.tIdealSpan K {((List.range m).map fun k ↦
        FreeAlgebra.ι K (2 * k) * FreeAlgebra.ι K (2 * k + 1) -
          FreeAlgebra.ι K (2 * k + 1) * FreeAlgebra.ι K (2 * k)).prod} := by
  rw [tIdeal_upperTriangular_eq_commutatorPow K ℕ m,
    FreeAlgebra.commutatorTwoSidedIdealPow_nat_eq_tIdealSpan]

end KoszulAndDrensky

end Algebra

namespace Matrix

/-- Over `ℚ`, the `2 × 2` upper triangular matrix algebra `T_2(ℚ)` is noncommutative: it does not
satisfy `FreeAlgebra.commutatorPoly ℚ`. -/
theorem not_satisfiesPoly_commutator_upperTriangular_fin_two :
    ¬ Algebra.SatisfiesPoly ℚ
      (blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)) (FreeAlgebra.commutatorPoly ℚ) := by
  intro hsat
  let e00 : blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2) :=
    ⟨Matrix.single 0 0 1, Matrix.blockTriangular_single (by decide) 1⟩
  let e01 : blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2) :=
    ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (by decide) 1⟩
  have h := hsat ![e00, e01]; rw [FreeAlgebra.lift_commutatorPoly] at h
  have h01 := congrArg (fun M : blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2) ↦
    (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h; simp [e00, e01] at h01

/-- Over every commutative ring `R`, the `2 × 2` upper triangular matrix algebra `T_2(R)`
satisfies the product of two commutators `[x_0, x_1] * [x_2, x_3]`. -/
theorem satisfiesPoly_commutator_sq_upperTriangular_fin_two (R : Type*) [CommRing R] :
    Algebra.SatisfiesPoly R (blockTriangularSubalgebra R R (id : Fin 2 → Fin 2))
      ((List.range 2).map fun k ↦
        FreeAlgebra.ι R (2 * k) * FreeAlgebra.ι R (2 * k + 1) -
          FreeAlgebra.ι R (2 * k + 1) * FreeAlgebra.ι R (2 * k)).prod := by
  rw [← Algebra.mem_tIdeal_iff]; refine FreeAlgebra.commutatorTwoSidedIdealPow_le_tIdeal R ℕ 2 ?_
  rw [FreeAlgebra.commutatorTwoSidedIdealPow_nat_eq_tIdealSpan]
  exact FreeAlgebra.subset_tIdealSpan (Set.mem_singleton _)

/-- Sharpness of `[Infinite K]` in Drensky's theorem: over `ZMod 2`, the polynomial `x_0 ^ 2 - x_0`
vanishes on `T_1(ZMod 2)` yet does not belong to `FreeAlgebra.commutatorTwoSidedIdeal (ZMod 2) ℕ`
(so `Algebra.tIdeal (ZMod 2) ℕ (T_1(ZMod 2)) ≠
FreeAlgebra.commutatorTwoSidedIdealPow (ZMod 2) ℕ 1`). -/
theorem exists_mem_tIdeal_upperTriangular_fin_one_zmod_two_notMem_commutator :
    (FreeAlgebra.ι (ZMod 2) 0 ^ 2 - FreeAlgebra.ι (ZMod 2) 0) ∈
        Algebra.tIdeal (ZMod 2) ℕ
          (blockTriangularSubalgebra (ZMod 2) (ZMod 2) (id : Fin 1 → Fin 1)) ∧
      (FreeAlgebra.ι (ZMod 2) 0 ^ 2 - FreeAlgebra.ι (ZMod 2) 0) ∉
        FreeAlgebra.commutatorTwoSidedIdeal (ZMod 2) ℕ := by
  refine ⟨?_, ?_⟩
  · rw [Algebra.mem_tIdeal_iff]; intro v; apply Subtype.ext; ext i j
    obtain rfl := Fin.eq_zero i; obtain rfl := Fin.eq_zero j
    simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, Subalgebra.coe_sub, Matrix.sub_apply,
      Matrix.zero_apply, Subalgebra.coe_zero, pow_two]
    rw [Subalgebra.coe_mul, Matrix.mul_apply, Fin.sum_univ_one]
    exact (by decide : ∀ a : ZMod 2, a * a - a = 0) _
  · intro hmem
    let ev : FreeAlgebra (ZMod 2) ℕ →ₐ[ZMod 2] Polynomial (ZMod 2) :=
      FreeAlgebra.lift (ZMod 2) (fun _ ↦ Polynomial.X)
    have hker : FreeAlgebra.commutatorTwoSidedIdeal (ZMod 2) ℕ ≤
        TwoSidedIdeal.ker ev.toRingHom := by
      rw [FreeAlgebra.commutatorTwoSidedIdeal_def, TwoSidedIdeal.span_le]; rintro _ ⟨a, b, rfl⟩
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, map_mul, map_mul, mul_comm, sub_self]
    have h0 : ev (FreeAlgebra.ι (ZMod 2) 0 ^ 2 - FreeAlgebra.ι (ZMod 2) 0) = 0 :=
      (TwoSidedIdeal.mem_ker ev.toRingHom).mp (hker hmem)
    have hX : (Polynomial.X ^ 2 - Polynomial.X : Polynomial (ZMod 2)) = 0 := by simpa [ev] using h0
    have hcoeff := congrArg (fun p : Polynomial (ZMod 2) ↦ p.coeff 2) hX
    simp [Polynomial.coeff_X] at hcoeff

end Matrix
