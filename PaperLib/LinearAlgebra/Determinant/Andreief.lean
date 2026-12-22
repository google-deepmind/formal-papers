/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.Filter.AtTopBot.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix

/-!
# Andreief's Determinantal Identity and Countable Cauchy–Binet Expansions

Reusable linear-algebraic and analytic infrastructure for discrete Andreief / Cauchy–Binet
determinantal identities over arbitrary commutative rings and over `ℂ`:

## Main declarations

* `Matrix.sum_univ_det_mul_det_eq_factorial_mul_det`,
  `Matrix.sum_finset_det_mul_det_eq_factorial_mul_det`: unordered tuple Andreief identities over
  any `CommRing R`, expressing `∑ k : Fin n → ι, det [f i (k j)] * det [g (k i) j]` (and its
  `Finset` restriction) as `n! * det [∑ x, f i x * g x j]`.
* `Matrix.orderEmbProdPermEquivInjective`, `Matrix.strictMonoProdPermEquivInjective`,
  `Matrix.orderEmbFinsetEquivPowersetCard`: canonical bijections decomposing injective `n`-tuples
  into strictly increasing `n`-tuples (or `n`-element subsets) and `Equiv.Perm (Fin n)`.
* `Matrix.sum_emb_det_mul_det_eq_det_sum`, `Matrix.sum_univ_emb_det_mul_det_eq_det_sum`,
  `Matrix.sum_powersetCard_det_mul_det_eq_det_sum`,
  `Matrix.sum_powersetCard_attach_det_mul_det_eq_det_sum`: characteristic-free Cauchy–Binet
  expansions over `Fin n ↪o s` and `Finset.powersetCard n s` for any `CommRing R`.
* `Matrix.summable_norm_mul_of_summable_norm_sq`, `Matrix.summable_det_mul_det`,
  `Matrix.summable_strictMono_det_mul_det`, `Matrix.tsum_univ_det_mul_det_eq_factorial_mul_det`,
  `Matrix.tsum_det_mul_det_eq_det_tsum` (and `_of_sq` variants): absolute summability and
  infinite-sum Andreief identities over `ℂ` for `Fin n → ι` and `{k : Fin n → ι // StrictMono k}`.
* `Matrix.strictMonoInFinset`, `Matrix.mem_strictMonoInFinset`,
  `Matrix.sum_strictMonoInFinset_det_mul_det`, `Matrix.tendsto_strictMonoInFinset_atTop`,
  `Matrix.tendsto_sum_strictMonoInFinset_det_mul_det`,
  `Matrix.tendsto_sum_strictMonoInFinset_det_mul_det_nat`: finite `Finset ι` exhaustion and
  `Filter.Tendsto` bridges for `{k : Fin n → ι // StrictMono k}`.
* `Matrix.andreief_fin_two_witness`, `Matrix.andreief_tsum_geom_witness`: concrete `2 × 3` integer
  matrix witness and `ℕ` geometric series infinite Andreief witness.

## References

* Etienne Granet, *Wavelet representation of hardcore bosons*, arXiv:2303.17494 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Finite Andreief and Cauchy–Binet identities over a commutative ring -/

section FiniteAndreief

private lemma det_mul_det_eq_sum_perm {n : ℕ} {R : Type*} [CommRing R]
    (u v : Fin n → Fin n → R) :
    (Matrix.of u).det * (Matrix.of v).det =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
          ∏ i : Fin n, u (σ i) i * v i (τ i) := by
  rw [Matrix.det_apply (Matrix.of u), ← Matrix.det_transpose (Matrix.of v),
    Matrix.det_apply (Matrix.of v)ᵀ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [Matrix.transpose_apply, Matrix.of_apply, Units.smul_def, zsmul_eq_mul,
    Finset.prod_mul_distrib]
  ring

private lemma sign_mul_sign_mul_eq_sign {n : ℕ} {R : Type*} [CommRing R]
    (σ ρ : Equiv.Perm (Fin n)) :
    (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign (ρ * σ) : ℤ) : R)) =
      ((Equiv.Perm.sign ρ : ℤ) : R) := by
  rw [map_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

private lemma sum_perm_sign_mul_prod_eq_factorial_mul_det {n : ℕ} {R : Type*} [CommRing R]
    (M : Fin n → Fin n → R) :
    ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
        ∏ i : Fin n, M (σ i) (τ i) =
      (n.factorial : R) * (Matrix.of M).det := by
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∑ τ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
          ∏ i : Fin n, M (σ i) (τ i) =
        (Matrix.of M).det := by
    intro σ
    rw [← Matrix.det_transpose (Matrix.of M), Matrix.det_apply]
    refine Fintype.sum_equiv (Equiv.mulRight σ).symm _ _ fun τ ↦ ?_
    simp only [Equiv.mulRight_symm_apply, Matrix.transpose_apply, Matrix.of_apply,
      Units.smul_def, zsmul_eq_mul]
    have hsign :
        (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) =
          ((Equiv.Perm.sign (τ * σ⁻¹) : ℤ) : R) := by
      have h := sign_mul_sign_mul_eq_sign (R := R) σ (τ * σ⁻¹)
      simpa [mul_assoc] using h
    rw [hsign]
    congr 1
    exact Fintype.prod_equiv σ _ _ fun i ↦ by simp
  simp [hterm, Fintype.card_perm, Fintype.card_fin]

/-- **Unordered finite Andreief identity** over an arbitrary commutative ring `R`: summing the
product of `n × n` determinants `det [f i (k j)] * det [g (k i) j]` over all `n`-tuples
`k : Fin n → ι` yields `n! * det [∑ x : ι, f i x * g x j]`. -/
theorem sum_univ_det_mul_det_eq_factorial_mul_det {n : ℕ} {R ι : Type*}
    [CommRing R] [Fintype ι] (f : Fin n → ι → R) (g : ι → Fin n → R) :
    ∑ k : Fin n → ι,
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det =
      (n.factorial : R) * (Matrix.of fun i j ↦ ∑ x : ι, f i x * g x j).det := by
  have hdet : ∀ k : Fin n → ι,
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (((Equiv.Perm.sign σ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
            ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i) :=
    fun k ↦ det_mul_det_eq_sum_perm (fun i j ↦ f i (k j)) (fun i j ↦ g (k i) j)
  simp_rw [hdet]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → ι))), ← Finset.mul_sum]
  have hprod : ∀ σ τ : Equiv.Perm (Fin n),
      ∑ k : Fin n → ι, ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i) =
        ∏ i : Fin n, ∑ x : ι, f (σ i) x * g x (τ i) :=
    fun σ τ ↦ (Fintype.prod_sum fun i x ↦ f (σ i) x * g x (τ i)).symm
  simp_rw [hprod]
  exact sum_perm_sign_mul_prod_eq_factorial_mul_det (fun i j ↦ ∑ x : ι, f i x * g x j)

/-- **Finset-restricted unordered Andreief identity** over an arbitrary commutative ring `R`. -/
theorem sum_finset_det_mul_det_eq_factorial_mul_det {n : ℕ} {R ι : Type*}
    [CommRing R] (s : Finset ι) (f : Fin n → ι → R) (g : ι → Fin n → R) :
    ∑ k : Fin n → s,
      (Matrix.of fun i j ↦ f i (k j : ι)).det * (Matrix.of fun i j ↦ g (k i : ι) j).det =
      (n.factorial : R) * (Matrix.of fun i j ↦ ∑ x ∈ s, f i x * g x j).det := by
  have h := sum_univ_det_mul_det_eq_factorial_mul_det (R := R) (ι := s)
    (fun i x ↦ f i x.val) (fun x j ↦ g x.val j)
  have hsum : ∀ i j, (∑ x : s, f i x.val * g x.val j) = ∑ x ∈ s, f i x * g x j :=
    fun i j ↦ Finset.sum_coe_sort s (fun x ↦ f i x * g x j)
  simpa only [hsum] using h

private lemma det_mul_det_eq_zero_of_not_injective {n : ℕ} {R ι : Type*} [CommRing R]
    (f : Fin n → ι → R) (g : ι → Fin n → R) {k : Fin n → ι} (hk : ¬ Function.Injective k) :
    (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det = 0 := by
  rw [Function.not_injective_iff] at hk
  obtain ⟨j₁, j₂, hkj, hjne⟩ := hk
  have hcol : (Matrix.of fun i j ↦ f i (k j)).det = 0 :=
    Matrix.det_zero_of_column_eq hjne fun i ↦ by simp [hkj]
  rw [hcol, zero_mul]

private lemma det_mul_det_comp_perm {n : ℕ} {R ι : Type*} [CommRing R]
    (f : Fin n → ι → R) (g : ι → Fin n → R) (k : Fin n → ι) (τ : Equiv.Perm (Fin n)) :
    (Matrix.of fun i j ↦ f i (k (τ j))).det * (Matrix.of fun i j ↦ g (k (τ i)) j).det =
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det := by
  have h1 : (Matrix.of fun i j ↦ f i (k (τ j))).det =
      ((Equiv.Perm.sign τ : ℤ) : R) * (Matrix.of fun i j ↦ f i (k j)).det := by
    have hsub : (Matrix.of fun i j ↦ f i (k (τ j))) =
        (Matrix.of fun i j ↦ f i (k j)).submatrix id τ := rfl
    rw [hsub, Matrix.det_permute']
  have h2 : (Matrix.of fun i j ↦ g (k (τ i)) j).det =
      ((Equiv.Perm.sign τ : ℤ) : R) * (Matrix.of fun i j ↦ g (k i) j).det := by
    have hsub : (Matrix.of fun i j ↦ g (k (τ i)) j) =
        (Matrix.of fun i j ↦ g (k i) j).submatrix τ id := rfl
    rw [hsub, Matrix.det_permute]
  rw [h1, h2]
  have hsq : ((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  calc
    (((Equiv.Perm.sign τ : ℤ) : R) * (Matrix.of fun i j ↦ f i (k j)).det) *
        (((Equiv.Perm.sign τ : ℤ) : R) * (Matrix.of fun i j ↦ g (k i) j).det)
      = (((Equiv.Perm.sign τ : ℤ) : R) * ((Equiv.Perm.sign τ : ℤ) : R)) *
          ((Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det) := by ring
    _ = (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det := by
        rw [hsq, one_mul]

/-- Canonical bijection decomposing every injective `n`-tuple `k : Fin n → α` into a strictly
increasing order embedding `Fin n ↪o α` and a permutation `Equiv.Perm (Fin n)`. -/
noncomputable def orderEmbProdPermEquivInjective (n : ℕ) (α : Type*) [LinearOrder α] :
    (Fin n ↪o α) × Equiv.Perm (Fin n) ≃ {k : Fin n → α // Function.Injective k} where
  toFun p := ⟨p.1 ∘ p.2, p.1.injective.comp p.2.injective⟩
  invFun k :=
    let t : Finset α := Finset.univ.image k.val
    have ht : t.card = n :=
      (Finset.card_image_of_injective Finset.univ k.property).trans (Finset.card_fin n)
    let e : Fin n ↪o α := t.orderEmbOfFin ht
    let iso : Fin n ≃o t := t.orderIsoOfFin ht
    let k' : Fin n → t := fun i ↦ ⟨k.val i, Finset.mem_image_of_mem k.val (Finset.mem_univ i)⟩
    have hk' : Function.Bijective k' := by
      refine (Fintype.bijective_iff_injective_and_card k').mpr ⟨?_, ?_⟩
      · intro i j hij
        exact k.property (congrArg Subtype.val hij)
      · rw [Fintype.card_fin, Fintype.card_coe, ht]
    ⟨e, (Equiv.ofBijective k' hk').trans iso.toEquiv.symm⟩
  left_inv p := by
    rcases p with ⟨e, τ⟩
    dsimp only
    set t : Finset α := Finset.univ.image (e ∘ τ)
    have ht : t.card = n :=
      (Finset.card_image_of_injective Finset.univ (e.injective.comp τ.injective)).trans
        (Finset.card_fin n)
    have he : t.orderEmbOfFin ht = e := by
      refine RelEmbedding.ext fun j ↦ ?_
      have huniq := Finset.orderEmbOfFin_unique ht
        (fun i ↦ Finset.mem_image.mpr ⟨τ.symm i, Finset.mem_univ _, by simp⟩) e.strictMono
      exact (congrFun huniq j).symm
    have hk' : Function.Bijective
        (fun j : Fin n ↦ (⟨(e ∘ τ) j,
          Finset.mem_image_of_mem (e ∘ τ) (Finset.mem_univ j)⟩ : t)) := by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
      · intro j₁ j₂ hj
        exact (e.injective.comp τ.injective) (Subtype.ext_iff.mp hj)
      · rw [Fintype.card_fin, Fintype.card_coe, ht]
    refine Prod.ext he (Equiv.ext fun i ↦ ?_)
    have happ : (t.orderEmbOfFin ht)
        (((Equiv.ofBijective _ hk').trans (t.orderIsoOfFin ht).toEquiv.symm) i) =
        e (τ i) := by
      rw [Equiv.trans_apply, Equiv.ofBijective_apply]
      change (t.orderIsoOfFin ht
        ((t.orderIsoOfFin ht).symm
          ⟨(e ∘ τ) i, Finset.mem_image_of_mem (e ∘ τ) (Finset.mem_univ i)⟩) : α) = e (τ i)
      rw [OrderIso.apply_symm_apply]
      rfl
    rw [he] at happ
    exact e.injective happ
  right_inv k := by
    rcases k with ⟨k, hk⟩
    ext i
    simp only [Function.comp_apply, Equiv.trans_apply, Equiv.ofBijective_apply]
    set t : Finset α := Finset.univ.image k
    have ht : t.card = n :=
      (Finset.card_image_of_injective Finset.univ hk).trans (Finset.card_fin n)
    change (t.orderIsoOfFin ht
      ((t.orderIsoOfFin ht).symm ⟨k i, Finset.mem_image_of_mem k (Finset.mem_univ i)⟩) : α) = k i
    rw [OrderIso.apply_symm_apply]

/-- Canonical bijection decomposing every injective `n`-tuple `k : Fin n → α` into a strictly
monotone `n`-tuple `{k : Fin n → α // StrictMono k}` and a permutation `Equiv.Perm (Fin n)`. -/
noncomputable def strictMonoProdPermEquivInjective (n : ℕ) (α : Type*) [LinearOrder α] :
    {k : Fin n → α // StrictMono k} × Equiv.Perm (Fin n) ≃
      {k : Fin n → α // Function.Injective k} :=
  let embEquiv : {k : Fin n → α // StrictMono k} ≃ (Fin n ↪o α) :=
    { toFun := fun k ↦ OrderEmbedding.ofStrictMono k.val k.property
      invFun := fun e ↦ ⟨e, e.strictMono⟩
      left_inv := fun k ↦ by ext i; rfl
      right_inv := fun e ↦ by ext i; rfl }
  (Equiv.prodCongr embEquiv (Equiv.refl _)).trans (orderEmbProdPermEquivInjective n α)

/-- Applying `Matrix.strictMonoProdPermEquivInjective` composes the strictly monotone tuple with the
permutation. -/
@[simp, grind =]
theorem strictMonoProdPermEquivInjective_apply {n : ℕ} {α : Type*} [LinearOrder α]
    (p : {k : Fin n → α // StrictMono k} × Equiv.Perm (Fin n)) (i : Fin n) :
    (strictMonoProdPermEquivInjective n α p).val i = p.1.val (p.2 i) := by rfl

private lemma sum_univ_det_mul_det_eq_factorial_mul_sum_emb {n : ℕ} {R α : Type*}
    [CommRing R] [Fintype α] [LinearOrder α] (f : Fin n → α → R) (g : α → Fin n → R) :
    ∑ k : Fin n → α,
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det =
      (n.factorial : R) *
        ∑ k : Fin n ↪o α,
          (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det := by
  let F : (Fin n → α) → R :=
    fun k ↦ (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det
  let S : Finset (Fin n → α) := Finset.univ.filter Function.Injective
  have hsub : ∑ k : Fin n → α, F k = ∑ k ∈ S, F k := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
    have hinj : ¬ Function.Injective k := by
      simpa [S] using hk
    exact det_mul_det_eq_zero_of_not_injective f g hinj
  have hsub_inj :
      (∑ k : {k : Fin n → α // Function.Injective k}, F k.val) = ∑ k ∈ S, F k :=
    (Finset.sum_subtype S (fun k ↦ by simp [S]) F).symm
  have hsplit : ∑ k : Fin n → α, F k =
      ∑ k : {k : Fin n → α // Function.Injective k}, F k.val :=
    hsub.trans hsub_inj.symm
  rw [hsplit, ← (orderEmbProdPermEquivInjective n α).sum_comp, Fintype.sum_prod_type]
  have hperm : ∀ e : Fin n ↪o α,
      ∑ τ : Equiv.Perm (Fin n), F (orderEmbProdPermEquivInjective n α (e, τ)).val =
        (n.factorial : R) * F e := by
    intro e
    change ∑ τ : Equiv.Perm (Fin n),
        (Matrix.of fun i j ↦ f i (e (τ j))).det * (Matrix.of fun i j ↦ g (e (τ i)) j).det =
      (n.factorial : R) *
        ((Matrix.of fun i j ↦ f i (e j)).det * (Matrix.of fun i j ↦ g (e i) j).det)
    simp_rw [det_mul_det_comp_perm f g e]
    simp [Fintype.card_perm, Fintype.card_fin]
  simp_rw [hperm, ← Finset.mul_sum]
  rfl

/-- **Cauchy–Binet / ordered Andreief identity** over an arbitrary commutative ring `R`: for any
finite subset `s : Finset ι` of a linearly ordered type `ι`, the determinant of the `n × n`
Gram-type matrix `(∑ x ∈ s, f i x * g x j)` equals the sum over order embeddings `k : Fin n ↪o s`
of `det [f i (k j)] * det [g (k i) j]`. -/
theorem sum_emb_det_mul_det_eq_det_sum {n : ℕ} {R ι : Type*}
    [CommRing R] [LinearOrder ι] (s : Finset ι) (f : Fin n → ι → R) (g : ι → Fin n → R) :
    ∑ k : Fin n ↪o s,
      (Matrix.of fun i j ↦ f i (k j : ι)).det * (Matrix.of fun i j ↦ g (k i : ι) j).det =
      (Matrix.of fun i j ↦ ∑ x ∈ s, f i x * g x j).det := by
  let P := MvPolynomial (Fin n × s ⊕ s × Fin n) ℤ
  let F : Fin n → s → P := fun i x ↦ MvPolynomial.X (Sum.inl (i, x))
  let G : s → Fin n → P := fun x j ↦ MvPolynomial.X (Sum.inr (x, j))
  have h1 := sum_univ_det_mul_det_eq_factorial_mul_sum_emb (R := P) (α := s) F G
  have h2 := sum_univ_det_mul_det_eq_factorial_mul_det (R := P) (ι := s) F G
  have hfac : (n.factorial : P) ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval 0) h0
    simp [Nat.factorial_ne_zero] at hev
  have hP :
      ∑ k : Fin n ↪o s,
        (Matrix.of fun i j ↦ F i (k j)).det * (Matrix.of fun i j ↦ G (k i) j).det =
        (Matrix.of fun i j ↦ ∑ x : s, F i x * G x j).det :=
    mul_left_cancel₀ hfac (h1.symm.trans h2)
  let φ : P →+* R :=
    MvPolynomial.eval₂Hom (Int.castRingHom R)
      (Sum.elim (fun p ↦ f p.1 p.2.val) (fun p ↦ g p.1.val p.2))
  have hmap := congrArg φ hP
  simp only [map_sum, map_mul, RingHom.map_det] at hmap
  have hA : ∀ k : Fin n ↪o s,
      φ.mapMatrix (Matrix.of fun i j ↦ F i (k j)) = Matrix.of fun i j ↦ f i (k j : ι) := by
    intro k
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, F, φ]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hB : ∀ k : Fin n ↪o s,
      φ.mapMatrix (Matrix.of fun i j ↦ G (k i) j) = Matrix.of fun i j ↦ g (k i : ι) j := by
    intro k
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, G, φ]
    rw [MvPolynomial.eval₂Hom_X']
    rfl
  have hM :
      φ.mapMatrix (Matrix.of fun i j ↦ ∑ x : s, F i x * G x j) =
        Matrix.of fun i j ↦ ∑ x ∈ s, f i x * g x j := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum, map_mul, F, G]
    have hterm : ∀ x : s,
        φ (MvPolynomial.X (Sum.inl (i, x))) * φ (MvPolynomial.X (Sum.inr (x, j))) =
          f i x.val * g x.val j := by
      intro x
      dsimp only [φ]
      rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
      rfl
    simp_rw [hterm]
    exact Finset.sum_coe_sort s (fun x ↦ f i x * g x j)
  rw [hM] at hmap
  simp_rw [hA, hB] at hmap
  exact hmap

/-- **Full-type Cauchy–Binet / ordered Andreief identity** over `Fintype ι` and `LinearOrder ι`. -/
theorem sum_univ_emb_det_mul_det_eq_det_sum {n : ℕ} {R ι : Type*}
    [CommRing R] [Fintype ι] [LinearOrder ι] (f : Fin n → ι → R) (g : ι → Fin n → R) :
    ∑ k : Fin n ↪o ι,
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det =
      (Matrix.of fun i j ↦ ∑ x : ι, f i x * g x j).det := by
  let e : (Fin n ↪o (Finset.univ : Finset ι)) ≃ (Fin n ↪o ι) :=
    { toFun := fun k ↦ k.trans ⟨⟨Subtype.val, Subtype.val_injective⟩, Iff.rfl⟩
      invFun := fun k ↦
        ⟨⟨fun i ↦ ⟨k i, Finset.mem_univ _⟩, fun i j h ↦ k.injective (congrArg Subtype.val h)⟩,
          fun {i j} ↦ k.le_iff_le⟩
      left_inv := fun k ↦ by ext i; rfl
      right_inv := fun k ↦ by ext i; rfl }
  rw [← e.sum_comp]
  simpa [e] using sum_emb_det_mul_det_eq_det_sum (Finset.univ : Finset ι) f g

/-- Canonical bijection between order embeddings `Fin n ↪o s` and `n`-element subsets of `s`. -/
def orderEmbFinsetEquivPowersetCard (n : ℕ) {ι : Type*} [LinearOrder ι] (s : Finset ι) :
    (Fin n ↪o s) ≃ {t : Finset ι // t ∈ Finset.powersetCard n s} where
  toFun k :=
    ⟨Finset.univ.image (fun i : Fin n ↦ (k i : ι)),
      Finset.mem_powersetCard.mpr
        ⟨fun x hx ↦ by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
          exact (k i).property,
        (Finset.card_image_of_injective Finset.univ
          (Subtype.coe_injective.comp k.injective)).trans (Finset.card_fin n)⟩⟩
  invFun t :=
    have ht : t.val.card = n := (Finset.mem_powersetCard.mp t.property).2
    have hsub : t.val ⊆ s := (Finset.mem_powersetCard.mp t.property).1
    ⟨⟨fun i ↦ ⟨t.val.orderEmbOfFin ht i, hsub (Finset.orderEmbOfFin_mem t.val ht i)⟩,
        fun i j hij ↦ (t.val.orderEmbOfFin ht).injective (Subtype.mk.inj hij)⟩,
      fun {i j} ↦ (t.val.orderEmbOfFin ht).le_iff_le⟩
  left_inv k := by
    ext i
    set img : Finset ι := Finset.univ.image (fun j : Fin n ↦ (k j : ι))
    have himg : img.card = n :=
      (Finset.card_image_of_injective Finset.univ
        (Subtype.coe_injective.comp k.injective)).trans (Finset.card_fin n)
    have huniq : (fun j : Fin n ↦ (k j : ι)) = img.orderEmbOfFin himg :=
      Finset.orderEmbOfFin_unique himg (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (fun _ _ h ↦ k.strictMono h)
    exact (congrFun huniq i).symm
  right_inv t := by
    rcases t with ⟨t, ht⟩
    ext x
    have hcard : t.card = n := (Finset.mem_powersetCard.mp ht).2
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem t hcard i
    · intro hx
      have hrange : x ∈ Set.range (t.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]
        exact hx
      exact hrange

private lemma orderEmbFinsetEquivPowersetCard_apply_coe {n : ℕ} {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (k : Fin n ↪o s)
    (ht : (orderEmbFinsetEquivPowersetCard n s k).val.card = n) (i : Fin n) :
    (orderEmbFinsetEquivPowersetCard n s k).val.orderEmbOfFin ht i = (k i : ι) := by
  have huniq : (fun j : Fin n ↦ (k j : ι)) =
      (orderEmbFinsetEquivPowersetCard n s k).val.orderEmbOfFin ht :=
    Finset.orderEmbOfFin_unique ht (fun j ↦ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (fun _ _ h ↦ k.strictMono h)
  exact (congrFun huniq i).symm

/-- **Powerset-card Cauchy–Binet / Andreief identity** over an arbitrary commutative ring `R`,
indexed by `t ∈ Finset.powersetCard n s` with `t.orderEmbOfFin ht`. -/
theorem sum_powersetCard_det_mul_det_eq_det_sum {n : ℕ} {R ι : Type*}
    [CommRing R] [LinearOrder ι] (s : Finset ι) (f : Fin n → ι → R) (g : ι → Fin n → R) :
    ∑ t ∈ Finset.powersetCard n s,
      (if ht : t.card = n then
        (Matrix.of fun i j ↦ f i (t.orderEmbOfFin ht j)).det *
        (Matrix.of fun i j ↦ g (t.orderEmbOfFin ht i) j).det
      else 0) =
      (Matrix.of fun i j ↦ ∑ x ∈ s, f i x * g x j).det := by
  have hattach :
      ∑ t ∈ Finset.powersetCard n s,
        (if ht : t.card = n then
          (Matrix.of fun i j ↦ f i (t.orderEmbOfFin ht j)).det *
          (Matrix.of fun i j ↦ g (t.orderEmbOfFin ht i) j).det
        else 0) =
        ∑ t : {t : Finset ι // t ∈ Finset.powersetCard n s},
          (Matrix.of fun i j ↦
            f i (t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2 j)).det *
          (Matrix.of fun i j ↦
            g (t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2 i) j).det := by
    rw [← Finset.sum_attach (Finset.powersetCard n s), ← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs with ht
    · rfl
    · exact absurd (Finset.mem_powersetCard.mp t.property).2 ht
  rw [hattach, ← (orderEmbFinsetEquivPowersetCard n s).sum_comp]
  simp_rw [orderEmbFinsetEquivPowersetCard_apply_coe]
  exact sum_emb_det_mul_det_eq_det_sum s f g

/-- **Attached powerset-card Cauchy–Binet / Andreief identity** over
`(Finset.powersetCard n s).attach`. -/
theorem sum_powersetCard_attach_det_mul_det_eq_det_sum {n : ℕ} {R ι : Type*}
    [CommRing R] [LinearOrder ι] (s : Finset ι) (f : Fin n → ι → R) (g : ι → Fin n → R) :
    ∑ t ∈ (Finset.powersetCard n s).attach,
      (Matrix.of fun i j ↦
        f i (t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2 j)).det *
      (Matrix.of fun i j ↦
        g (t.val.orderEmbOfFin (Finset.mem_powersetCard.mp t.property).2 i) j).det =
      (Matrix.of fun i j ↦ ∑ x ∈ s, f i x * g x j).det := by
  rw [← sum_powersetCard_det_mul_det_eq_det_sum s f g,
    ← Finset.sum_attach (Finset.powersetCard n s)]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  split_ifs with ht
  · rfl
  · exact absurd (Finset.mem_powersetCard.mp t.property).2 ht

end FiniteAndreief

/-! ### 2. Countable infinite-sum Andreief identity over `ℂ` and exhaustion bridge -/

section InfiniteAndreief

/-- AM–GM / Cauchy–Schwarz summability bridge: if each row `f i` and column `g · j` is
square-summable on `ι`, then every pointwise product `x ↦ f i x * g x j` is absolutely summable. -/
theorem summable_norm_mul_of_summable_norm_sq {n : ℕ} {ι : Type*}
    {f : Fin n → ι → ℂ} {g : ι → Fin n → ℂ}
    (hf : ∀ i, Summable (fun x ↦ ‖f i x‖ ^ 2))
    (hg : ∀ j, Summable (fun x ↦ ‖g x j‖ ^ 2)) :
    ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖) := by
  intro i j
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    (((hf i).add (hg j)).div_const 2)
  rw [norm_mul]
  have h := two_mul_le_add_sq ‖f i x‖ ‖g x j‖
  linarith

private lemma summable_and_tsum_fintype_prod_of_summable_norm :
    ∀ (n : ℕ) {ι : Type*} (h : Fin n → ι → ℂ),
      (∀ i, Summable (fun x ↦ ‖h i x‖)) →
      Summable (fun k : Fin n → ι ↦ ‖∏ i : Fin n, h i (k i)‖) ∧
        (∑' k : Fin n → ι, ∏ i : Fin n, h i (k i)) = ∏ i : Fin n, ∑' x : ι, h i x
  | 0, ι, h, _ => by
    refine ⟨Summable.of_finite, ?_⟩
    simp
  | n + 1, ι, h, hh => by
    obtain ⟨ih_sum, ih_tsum⟩ :=
      summable_and_tsum_fintype_prod_of_summable_norm n (fun i ↦ h i.succ) (fun i ↦ hh i.succ)
    let e : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) :=
      { toFun := fun k ↦ (k 0, fun i ↦ k i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ by
          ext i
          refine Fin.cases rfl (fun j ↦ rfl) i
        right_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    have hprod_eq : ∀ k : Fin (n + 1) → ι,
        (∏ i : Fin (n + 1), h i (k i)) =
          h 0 (e k).1 * ∏ i : Fin n, h i.succ ((e k).2 i) :=
      fun k ↦ Fin.prod_univ_succ (fun i ↦ h i (k i))
    have hnorm_eq :
        (fun k : Fin (n + 1) → ι ↦ ‖∏ i : Fin (n + 1), h i (k i)‖) =
          (fun p : ι × (Fin n → ι) ↦ ‖h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i)‖) ∘ e := by
      ext k
      rw [Function.comp_apply, hprod_eq]
    refine ⟨?_, ?_⟩
    · rw [hnorm_eq, e.summable_iff]
      exact (hh 0).mul_norm ih_sum
    · simp_rw [hprod_eq]
      rw [e.tsum_eq (fun p : ι × (Fin n → ι) ↦ h 0 p.1 * ∏ i : Fin n, h i.succ (p.2 i)),
        ← tsum_mul_tsum_of_summable_norm (hh 0) ih_sum, ih_tsum, Fin.prod_univ_succ]

/-- Absolute summability of the determinant product `det [f i (k j)] * det [g (k i) j]` over
all tuples `k : Fin n → ι` when each product `x ↦ f i x * g x j` is absolutely summable. -/
theorem summable_norm_det_mul_det {n : ℕ} {ι : Type*}
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hfg : ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖)) :
    Summable (fun k : Fin n → ι ↦
      ‖(Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det‖) := by
  have hterm : ∀ σ τ : Equiv.Perm (Fin n),
      Summable (fun k : Fin n → ι ↦
        ‖(((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i)‖) := by
    intro σ τ
    have hprod :
        Summable (fun k : Fin n → ι ↦ ‖∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i)‖) :=
      (summable_and_tsum_fintype_prod_of_summable_norm n
        (fun i x ↦ f (σ i) x * g x (τ i)) (fun i ↦ hfg (σ i) (τ i))).1
    simpa only [norm_mul] using
      hprod.mul_left ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)‖
  have hsum :
      Summable (fun k : Fin n → ι ↦
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          ‖(((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i)‖) :=
    summable_sum fun σ _ ↦ summable_sum fun τ _ ↦ hterm σ τ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hsum
  rw [det_mul_det_eq_sum_perm (fun i j ↦ f i (k j)) (fun i j ↦ g (k i) j)]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ ↦ norm_sum_le _ _)

/-- Unconditional summability of `det [f i (k j)] * det [g (k i) j]` over `k : Fin n → ι`. -/
theorem summable_det_mul_det {n : ℕ} {ι : Type*}
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hfg : ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖)) :
    Summable (fun k : Fin n → ι ↦
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det) :=
  (summable_norm_det_mul_det f g hfg).of_norm

/-- Unconditional summability of `det [f i (k j)] * det [g (k i) j]` over `k : Fin n → ι`
under row/column `ℓ²` summability hypotheses. -/
theorem summable_det_mul_det_of_sq {n : ℕ} {ι : Type*}
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hf : ∀ i, Summable (fun x ↦ ‖f i x‖ ^ 2))
    (hg : ∀ j, Summable (fun x ↦ ‖g x j‖ ^ 2)) :
    Summable (fun k : Fin n → ι ↦
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det) :=
  summable_det_mul_det f g (summable_norm_mul_of_summable_norm_sq hf hg)

/-- **Unordered infinite-sum Andreief identity** over `ℂ`:
`∑' k : Fin n → ι, det [f i (k j)] * det [g (k i) j] = n! * det [∑' x : ι, f i x * g x j]`. -/
theorem tsum_univ_det_mul_det_eq_factorial_mul_det {n : ℕ} {ι : Type*}
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hfg : ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖)) :
    ∑' k : Fin n → ι,
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det =
      (n.factorial : ℂ) * (Matrix.of fun i j ↦ ∑' x : ι, f i x * g x j).det := by
  have hterm_sum : ∀ σ τ : Equiv.Perm (Fin n),
      Summable (fun k : Fin n → ι ↦
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i)) := by
    intro σ τ
    have hprod :
        Summable (fun k : Fin n → ι ↦ ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i)) :=
      (summable_and_tsum_fintype_prod_of_summable_norm n
        (fun i x ↦ f (σ i) x * g x (τ i)) (fun i ↦ hfg (σ i) (τ i))).1.of_norm
    exact hprod.mul_left _
  have hdet : ∀ k : Fin n → ι,
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det =
        ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i) :=
    fun k ↦ det_mul_det_eq_sum_perm (fun i j ↦ f i (k j)) (fun i j ↦ g (k i) j)
  simp_rw [hdet]
  rw [Summable.tsum_finsetSum fun σ _ ↦ summable_sum fun τ _ ↦ hterm_sum σ τ]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      (∑' k : Fin n → ι, ∑ τ : Equiv.Perm (Fin n),
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
          ∏ i : Fin n, f (σ i) (k i) * g (k i) (τ i)) =
        ∑ τ : Equiv.Perm (Fin n),
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
            ∏ i : Fin n, ∑' x : ι, f (σ i) x * g x (τ i) := by
    intro σ
    rw [Summable.tsum_finsetSum fun τ _ ↦ hterm_sum σ τ]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [tsum_mul_left, (summable_and_tsum_fintype_prod_of_summable_norm n
      (fun i x ↦ f (σ i) x * g x (τ i)) (fun i ↦ hfg (σ i) (τ i))).2]
  simp_rw [hinner]
  exact sum_perm_sign_mul_prod_eq_factorial_mul_det (fun i j ↦ ∑' x : ι, f i x * g x j)

/-- **Unordered infinite-sum Andreief identity** over `ℂ` under `ℓ²` hypotheses. -/
theorem tsum_univ_det_mul_det_eq_factorial_mul_det_of_sq {n : ℕ} {ι : Type*}
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hf : ∀ i, Summable (fun x ↦ ‖f i x‖ ^ 2))
    (hg : ∀ j, Summable (fun x ↦ ‖g x j‖ ^ 2)) :
    ∑' k : Fin n → ι,
      (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det =
      (n.factorial : ℂ) * (Matrix.of fun i j ↦ ∑' x : ι, f i x * g x j).det :=
  tsum_univ_det_mul_det_eq_factorial_mul_det f g (summable_norm_mul_of_summable_norm_sq hf hg)

/-- Unconditional summability of `det [f i (k j)] * det [g (k i) j]` over strictly increasing
tuples `k : {k : Fin n → ι // StrictMono k}`. -/
theorem summable_strictMono_det_mul_det {n : ℕ} {ι : Type*} [LinearOrder ι]
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hfg : ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖)) :
    Summable (fun k : {k : Fin n → ι // StrictMono k} ↦
      (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det) :=
  (summable_det_mul_det f g hfg).comp_injective Subtype.val_injective

/-- Unconditional summability over strictly increasing tuples under `ℓ²` hypotheses. -/
theorem summable_strictMono_det_mul_det_of_sq {n : ℕ} {ι : Type*} [LinearOrder ι]
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hf : ∀ i, Summable (fun x ↦ ‖f i x‖ ^ 2))
    (hg : ∀ j, Summable (fun x ↦ ‖g x j‖ ^ 2)) :
    Summable (fun k : {k : Fin n → ι // StrictMono k} ↦
      (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det) :=
  summable_strictMono_det_mul_det f g (summable_norm_mul_of_summable_norm_sq hf hg)

private lemma tsum_prod_const_right {α β : Type*} [Fintype β] (h : α → ℂ)
    (hh : Summable (fun p : α × β ↦ h p.1)) :
    (∑' p : α × β, h p.1) = (Fintype.card β : ℂ) * ∑' a : α, h a := by
  rw [hh.tsum_prod]
  have hrow : ∀ a : α, (∑' _ : β, h a) = (Fintype.card β : ℂ) * h a := by
    intro a
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hrow, tsum_mul_left]

/-- **Infinite-sum Andreief / Cauchy–Binet identity** over `ℂ` indexed by strictly increasing
tuples `{k : Fin n → ι // StrictMono k}`:
`∑' k, det [f i (k j)] * det [g (k i) j] = det [∑' x, f i x * g x j]`. -/
theorem tsum_det_mul_det_eq_det_tsum {n : ℕ} {ι : Type*} [LinearOrder ι]
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hfg : ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖)) :
    ∑' k : {k : Fin n → ι // StrictMono k},
      (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det =
      (Matrix.of fun i j ↦ ∑' x : ι, f i x * g x j).det := by
  let D : (Fin n → ι) → ℂ :=
    fun k ↦ (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det
  have hD : Summable D := summable_det_mul_det f g hfg
  have hsupp : Function.support D ⊆ {k : Fin n → ι | Function.Injective k} := by
    intro k hk
    by_contra hinj
    exact hk (det_mul_det_eq_zero_of_not_injective f g hinj)
  have hinj_eq : (∑' k : Fin n → ι, D k) = ∑' k : {k : Fin n →
    ι // Function.Injective k}, D k.val :=
    (tsum_subtype_eq_of_support_subset hsupp).symm
  have hinj_sum : Summable (fun k : {k : Fin n → ι // Function.Injective k} ↦ D k.val) :=
    hD.comp_injective Subtype.val_injective
  have hex : ∃ e : {k : Fin n → ι // StrictMono k} × Equiv.Perm (Fin n) ≃
      {k : Fin n → ι // Function.Injective k},
      ∀ p, (e p).val = p.1.val ∘ p.2 :=
    ⟨strictMonoProdPermEquivInjective n ι, fun p ↦ funext fun i ↦
      strictMonoProdPermEquivInjective_apply p i⟩
  obtain ⟨e, he_apply⟩ := hex
  have hprod_sum :
      Summable (fun p : {k : Fin n → ι // StrictMono k} × Equiv.Perm (Fin n) ↦ D (e p).val) :=
    (e.summable_iff).mpr hinj_sum
  have hprod_eq : ∀ p : {k : Fin n → ι // StrictMono k} × Equiv.Perm (Fin n),
      D (e p).val = D p.1.val := by
    intro p
    rw [he_apply p]
    exact det_mul_det_comp_perm f g p.1.val p.2
  have hprod_sum' :
      Summable (fun p : {k : Fin n → ι // StrictMono k} × Equiv.Perm (Fin n) ↦ D p.1.val) :=
    hprod_sum.congr hprod_eq
  have htsum_rel :
      (∑' k : Fin n → ι, D k) =
        (n.factorial : ℂ) * ∑' k : {k : Fin n → ι // StrictMono k}, D k.val := by
    rw [hinj_eq, ← e.tsum_eq (fun k : {k : Fin n → ι // Function.Injective k} ↦ D k.val)]
    simp_rw [hprod_eq]
    rw [tsum_prod_const_right (fun k : {k : Fin n → ι // StrictMono k} ↦ D k.val) hprod_sum',
      Fintype.card_perm, Fintype.card_fin]
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_left_cancel₀ hfac
    (htsum_rel.symm.trans (tsum_univ_det_mul_det_eq_factorial_mul_det f g hfg))

/-- **Infinite-sum Andreief / Cauchy–Binet identity** over `ℂ` under row/column `ℓ²` hypotheses. -/
theorem tsum_det_mul_det_eq_det_tsum_of_sq {n : ℕ} {ι : Type*} [LinearOrder ι]
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hf : ∀ i, Summable (fun x ↦ ‖f i x‖ ^ 2))
    (hg : ∀ j, Summable (fun x ↦ ‖g x j‖ ^ 2)) :
    ∑' k : {k : Fin n → ι // StrictMono k},
      (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det =
      (Matrix.of fun i j ↦ ∑' x : ι, f i x * g x j).det :=
  tsum_det_mul_det_eq_det_tsum f g (summable_norm_mul_of_summable_norm_sq hf hg)

/-- The finite set of strictly monotone `n`-tuples in `ι` taking all values inside
`s : Finset ι`. -/
noncomputable def strictMonoInFinset (n : ℕ) {ι : Type*} [LinearOrder ι] (s : Finset ι) :
    Finset {k : Fin n → ι // StrictMono k} :=
  (Finset.univ : Finset (Fin n ↪o s)).map
    ⟨fun e ↦ ⟨fun i ↦ (e i : ι), fun _ _ h ↦ OrderEmbedding.strictMono e h⟩,
      fun _ _ h ↦ RelEmbedding.ext fun i ↦ Subtype.ext (congrFun (congrArg Subtype.val h) i)⟩

/-- Membership in `Matrix.strictMonoInFinset` holds iff every entry `k.1 i` belongs to `s`. -/
@[simp, grind =]
theorem mem_strictMonoInFinset {n : ℕ} {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (k : {k : Fin n → ι // StrictMono k}) :
    k ∈ strictMonoInFinset n s ↔ ∀ i : Fin n, k.val i ∈ s := by
  simp only [strictMonoInFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e, rfl⟩ i
    exact (e i).property
  · intro hk
    refine ⟨⟨⟨fun i ↦ ⟨k.val i, hk i⟩, fun i j hij ↦ k.property.injective (Subtype.mk.inj hij)⟩,
      fun {i j} ↦ k.property.le_iff_le⟩, ?_⟩
    ext i
    rfl

/-- Exact finite Andreief identity summed over `Matrix.strictMonoInFinset n s` over any
`CommRing R`. -/
theorem sum_strictMonoInFinset_det_mul_det {n : ℕ} {R ι : Type*}
    [CommRing R] [LinearOrder ι] (s : Finset ι) (f : Fin n → ι → R) (g : ι → Fin n → R) :
    ∑ k ∈ strictMonoInFinset n s,
      (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det =
      (Matrix.of fun i j ↦ ∑ x ∈ s, f i x * g x j).det := by
  rw [strictMonoInFinset, Finset.sum_map]
  exact sum_emb_det_mul_det_eq_det_sum s f g

/-- Exhaustion property: as `s` grows along `Filter.atTop` in `Finset ι`,
`Matrix.strictMonoInFinset n s` grows along `Filter.atTop` in
`Finset {k : Fin n → ι // StrictMono k}`. -/
theorem tendsto_strictMonoInFinset_atTop (n : ℕ) (ι : Type*) [LinearOrder ι] :
    Filter.Tendsto (strictMonoInFinset n (ι := ι)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro T
  classical
  refine ⟨T.biUnion fun k ↦ Finset.univ.image k.val, fun s hs k hk ↦ ?_⟩
  rw [mem_strictMonoInFinset]
  intro i
  exact hs (Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)

/-- **Finite `Finset ι` exhaustion / `Tendsto` bridge**: as `s → Filter.atTop`, the finite sums
over `Matrix.strictMonoInFinset n s` converge to the infinite sum over
`{k : Fin n → ι // StrictMono k}` and to `det [∑' x : ι, f i x * g x j]`. -/
theorem tendsto_sum_strictMonoInFinset_det_mul_det {n : ℕ} {ι : Type*} [LinearOrder ι]
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hfg : ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖)) :
    Filter.Tendsto
      (fun s : Finset ι ↦ ∑ k ∈ strictMonoInFinset n s,
        (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det)
      Filter.atTop
      (nhds (Matrix.of fun i j ↦ ∑' x : ι, f i x * g x j).det) := by
  rw [← tsum_det_mul_det_eq_det_tsum f g hfg]
  exact (summable_strictMono_det_mul_det f g hfg).hasSum.comp
    (tendsto_strictMonoInFinset_atTop n ι)

/-- **Sequential `ℕ`-indexed exhaustion bridge**: for any linearly ordered index type `ι`
and any sequence `s : ℕ → Finset ι` eventually covering every element of `ι`, the finite Andreief
sums over `Matrix.strictMonoInFinset n (s m)` converge as `m → ∞` to
`det [∑' x : ι, f i x * g x j]`. -/
theorem tendsto_sum_strictMonoInFinset_det_mul_det_nat {n : ℕ} {ι : Type*}
    [LinearOrder ι] (s : ℕ → Finset ι)
    (hs : ∀ x : ι, ∃ m, ∀ k ≥ m, x ∈ s k)
    (f : Fin n → ι → ℂ) (g : ι → Fin n → ℂ)
    (hfg : ∀ i j, Summable (fun x ↦ ‖f i x * g x j‖)) :
    Filter.Tendsto
      (fun m : ℕ ↦ ∑ k ∈ strictMonoInFinset n (s m),
        (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det)
      Filter.atTop
      (nhds (Matrix.of fun i j ↦ ∑' x : ι, f i x * g x j).det) := by
  have h_atTop : Filter.Tendsto s Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    choose m hm using fun x : T ↦ hs x.val
    refine ⟨Finset.univ.sup m, fun k hk x hx ↦ hm ⟨x, hx⟩ k ?_⟩
    exact (Finset.le_sup (Finset.mem_univ (⟨x, hx⟩ : T))).trans hk
  exact (tendsto_sum_strictMonoInFinset_det_mul_det f g hfg).comp h_atTop

end InfiniteAndreief

/-! ### 3. Concrete finite and infinite witnesses -/

section Witnesses

/-- Concrete `n = 2`, `Fin 3` integer matrix witness for the finite Andreief and Cauchy–Binet
identities (`det = 31`, ordered sum `= 31`, unordered sum `= 2! * 31 = 62`). -/
theorem andreief_fin_two_witness :
    let f : Fin 2 → Fin 3 → ℤ := ![ ![1, 2, 3], ![0, 1, 4] ]
    let g : Fin 3 → Fin 2 → ℤ := ![ ![2, 1], ![1, 3], ![0, 2] ]
    (Matrix.of fun i j ↦ ∑ x : Fin 3, f i x * g x j).det = 31 ∧
      (∑ k : Fin 2 → Fin 3,
        (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det) = 62 ∧
      (∑ k : Fin 2 ↪o (Finset.univ : Finset (Fin 3)),
        (Matrix.of fun i j ↦ f i (k j : Fin 3)).det *
          (Matrix.of fun i j ↦ g (k i : Fin 3) j).det) = 31 ∧
      (∑ k ∈ strictMonoInFinset 2 (Finset.univ : Finset (Fin 3)),
        (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det) =
          31 := by
  intro f g
  have hdet : (Matrix.of fun i j ↦ ∑ x : Fin 3, f i x * g x j).det = 31 := by decide
  have huniv :
      (∑ k : Fin 2 → Fin 3,
        (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det) = 62 := by
    decide
  refine ⟨hdet, huniv, ?_, ?_⟩
  · rw [sum_emb_det_mul_det_eq_det_sum (Finset.univ : Finset (Fin 3)) f g]
    exact hdet
  · rw [sum_strictMonoInFinset_det_mul_det (Finset.univ : Finset (Fin 3)) f g]
    exact hdet

private lemma geom_tsum_inv_nat_mul_inv_nat (a b : ℕ) (ha : 1 < a) (hb : 1 < b) :
    (∑' x : ℕ, ((1 / (a : ℂ)) ^ x) * ((1 / (b : ℂ)) ^ x)) =
      ((a * b : ℂ) / ((a * b : ℂ) - 1)) := by
  have hab_norm : ‖(1 / ((a * b : ℕ) : ℂ))‖ < 1 := by
    have ha' : (1 : ℝ) < a := by exact_mod_cast ha
    have hb' : (1 : ℝ) < b := by exact_mod_cast hb
    have hab_gt : (1 : ℝ) < (a * b : ℕ) := by
      push_cast
      nlinarith
    rw [one_div, norm_inv, Complex.norm_natCast]
    exact inv_lt_one_of_one_lt₀ hab_gt
  have hmul : (fun x : ℕ ↦ ((1 / (a : ℂ)) ^ x) * ((1 / (b : ℂ)) ^ x)) =
      fun x : ℕ ↦ (1 / ((a * b : ℕ) : ℂ)) ^ x := by
    ext x
    rw [← mul_pow]
    congr 1
    push_cast
    ring
  rw [hmul, tsum_geometric_of_norm_lt_one hab_norm]
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  push_cast
  field_simp [ha0, hb0]

private lemma summable_norm_inv_nat_pow_sq (a : ℕ) (ha : 1 < a) :
    Summable (fun x : ℕ ↦ ‖(1 / (a : ℂ)) ^ x‖ ^ 2) := by
  have ha_gt : (1 : ℝ) < a := by exact_mod_cast ha
  have hr : 0 ≤ (1 / (a : ℝ) ^ 2) ∧ (1 / (a : ℝ) ^ 2) < 1 := by
    refine ⟨by positivity, ?_⟩
    rw [one_div, inv_lt_one_iff₀]
    right
    nlinarith
  have heq : (fun x : ℕ ↦ ‖(1 / (a : ℂ)) ^ x‖ ^ 2) = fun x : ℕ ↦ (1 / (a : ℝ) ^ 2) ^ x := by
    ext x
    rw [norm_pow, one_div, norm_inv, Complex.norm_natCast, ← pow_mul, mul_comm x 2, pow_mul,
      one_div, inv_pow]
  rw [heq]
  exact summable_geometric_of_lt_one hr.1 hr.2

/-- Concrete `ℕ` geometric series witness for the countable complex Andreief identity:
with `f i x ∈ {(1/2)^x, (1/3)^x}` and `g x j ∈ {(1/2)^x, (1/4)^x}`, both rows and columns are
square-summable, the strictly increasing `tsum` equals `32 / 385`, and the unordered `tsum`
equals `2! * (32 / 385) = 64 / 385`. -/
theorem andreief_tsum_geom_witness :
    let f : Fin 2 → ℕ → ℂ := ![fun x ↦ (1 / 2 : ℂ) ^ x, fun x ↦ (1 / 3 : ℂ) ^ x]
    let g : ℕ → Fin 2 → ℂ := fun x ↦ ![(1 / 2 : ℂ) ^ x, (1 / 4 : ℂ) ^ x]
    (∀ i, Summable (fun x ↦ ‖f i x‖ ^ 2)) ∧
      (∀ j, Summable (fun x ↦ ‖g x j‖ ^ 2)) ∧
      (∑' k : {k : Fin 2 → ℕ // StrictMono k},
        (Matrix.of fun i j ↦ f i (k.val j)).det * (Matrix.of fun i j ↦ g (k.val i) j).det) =
        (32 / 385 : ℂ) ∧
      (∑' k : Fin 2 → ℕ,
        (Matrix.of fun i j ↦ f i (k j)).det * (Matrix.of fun i j ↦ g (k i) j).det) =
        (64 / 385 : ℂ) := by
  intro f g
  have hf : ∀ i, Summable (fun x ↦ ‖f i x‖ ^ 2) := by
    intro i
    fin_cases i
    · exact summable_norm_inv_nat_pow_sq 2 (by omega)
    · exact summable_norm_inv_nat_pow_sq 3 (by omega)
  have hg : ∀ j, Summable (fun x ↦ ‖g x j‖ ^ 2) := by
    intro j
    fin_cases j
    · exact summable_norm_inv_nat_pow_sq 2 (by omega)
    · exact summable_norm_inv_nat_pow_sq 4 (by omega)
  have hdet : (Matrix.of fun i j ↦ ∑' x : ℕ, f i x * g x j).det = (32 / 385 : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    have h00 : (∑' x : ℕ, f 0 x * g x 0) = (4 / 3 : ℂ) := by
      simpa [f, g] using (geom_tsum_inv_nat_mul_inv_nat 2 2 (by omega) (by omega)).trans
        (by norm_num)
    have h01 : (∑' x : ℕ, f 0 x * g x 1) = (8 / 7 : ℂ) := by
      simpa [f, g] using (geom_tsum_inv_nat_mul_inv_nat 2 4 (by omega) (by omega)).trans
        (by norm_num)
    have h10 : (∑' x : ℕ, f 1 x * g x 0) = (6 / 5 : ℂ) := by
      simpa [f, g] using (geom_tsum_inv_nat_mul_inv_nat 3 2 (by omega) (by omega)).trans
        (by norm_num)
    have h11 : (∑' x : ℕ, f 1 x * g x 1) = (12 / 11 : ℂ) := by
      simpa [f, g] using (geom_tsum_inv_nat_mul_inv_nat 3 4 (by omega) (by omega)).trans
        (by norm_num)
    rw [h00, h01, h10, h11]
    norm_num
  refine ⟨hf, hg, ?_, ?_⟩
  · rw [tsum_det_mul_det_eq_det_tsum_of_sq f g hf hg, hdet]
  · rw [tsum_univ_det_mul_det_eq_factorial_mul_det_of_sq f g hf hg, hdet]
    norm_num

end Witnesses

end Matrix
