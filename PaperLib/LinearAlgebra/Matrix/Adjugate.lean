module

public import TauCeti.LinearAlgebra.Matrix.Compound
public import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.ExteriorPower.Coordinates
public import TauCeti.LinearAlgebra.Matrix.Minor

import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cauchy–Binet Minor Expansions and the Adjugate Rank Trichotomy

This file builds on `TauCeti.LinearAlgebra.Matrix.Compound`,
`TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular`, `TauCeti.LinearAlgebra.Matrix.Minor`, and
`TauCeti.LinearAlgebra.Matrix.Rank` to establish order-embedding forms of the Cauchy–Binet
determinant theorem, the trace of the classical adjugate in terms of codimension-one principal
minors, the sharp rank trichotomy of the classical adjugate matrix over a field, corank-one
outer-product factorizations of the adjugate, and concrete `3 × 3` witnesses across all three rank
regimes.

## Main declarations

* `Matrix.det_mul_eq_sum_fin_orderEmb`, `Matrix.det_mul_eq_sum_orderEmb`: the general Cauchy–Binet
  determinant formula over any commutative ring indexed directly by order embeddings (for `Fin` and
  arbitrary finite linearly ordered index types).
* `Matrix.trace_adjugate_eq_sum_principalMinor_erase`: the trace of `A.adjugate` over any
  commutative ring equals the sum of all codimension-one principal minors of `A`.
* `Matrix.det_eq_zero_iff_rank_lt_card`, `Matrix.rank_adjugate_of_rank_eq_card`,
  `Matrix.adjugate_eq_zero_of_rank_add_two_le`, `Matrix.rank_adjugate_eq_zero_of_rank_add_two_le`,
  `Matrix.adjugate_ne_zero_of_rank_add_one_eq_card`, `Matrix.adjugate_eq_zero_iff`,
  `Matrix.rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero`,
  `Matrix.rank_adjugate_eq_one_of_rank_add_one_eq_card`, `Matrix.rank_adjugate_eq_one_iff`,
  `Matrix.rank_adjugate`: the complete adjugate rank trichotomy over a field across `|n| = 0`,
  `|n| = 1`, and `|n| ≥ 2`.
* `Matrix.range_mulVecLin_adjugate_eq_ker`, `Matrix.range_mulVecLin_adjugate_transpose_eq_ker`,
  `Matrix.exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card`,
  `Matrix.IsSymm.exists_adjugate_eq_smul_vecMulVec_self`: kernel spanning and rank-one outer-product
  factorizations of the adjugate in corank one (and symmetric self-outer-product factorization).
* `Matrix.rank_adjugate_diagonal_one_fin_three`, `Matrix.corank_one_adjugate_witness_fin_three`,
  `Matrix.corank_two_adjugate_witness_fin_three`: concrete `3 × 3` diagonal witnesses over any field
  exhibiting full-rank, corank-one symmetric, and corank-two adjugate regimes.

## References

* Junyi Zhu, Yonghui Kuang, *Cusp solitons to the long-short waves equation and the
  $\bar\partial$-dressing method*, arXiv:1406.6749 (2014) (source licensed under CC BY 3.0).
-/

@[expose] public section

namespace Matrix

/-! ### The Cauchy–Binet formula via order embeddings -/

section CauchyBinet

variable {R : Type*} [CommRing R]

/-- **Cauchy–Binet determinant formula on `Fin`.** For `A : Matrix (Fin m) (Fin n) R` and
`B : Matrix (Fin n) (Fin m) R` over any commutative ring `R`, the determinant of `A * B` equals the
sum over all order embeddings `e : Fin m ↪o Fin n` of the products of the corresponding maximal
minors of `A` and `B`. When `n < m`, the index type `Fin m ↪o Fin n` is empty and the sum is `0`. -/
theorem det_mul_eq_sum_fin_orderEmb {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det = ∑ e : Fin m ↪o Fin n, (A.submatrix id e).det * (B.submatrix e id).det := by
  rw [← submatrix_id_id (A * B), det_submatrix_mul_eq_sum,
    ← Set.powersetCard.ofFinEmbEquiv.sum_comp]
  simp

/-- **Cauchy–Binet determinant formula for finite linearly ordered index types.** Over any
commutative ring `R`, for `A : Matrix m n R` and `B : Matrix n m R` indexed by finite linearly
ordered types `m` and `n`, `(A * B).det` is the sum over all order embeddings `e : m ↪o n` of the
products `(A.submatrix id e).det * (B.submatrix e id).det`. -/
theorem det_mul_eq_sum_orderEmb {m n : Type*} [Fintype m] [LinearOrder m] [Fintype n]
    [LinearOrder n] (A : Matrix m n R) (B : Matrix n m R) :
    (A * B).det = ∑ e : m ↪o n, (A.submatrix id e).det * (B.submatrix e id).det := by
  let em : Fin (Fintype.card m) ≃o m := Fintype.orderIsoFinOfCardEq m rfl
  let en : Fin (Fintype.card n) ≃o n := Fintype.orderIsoFinOfCardEq n rfl
  have hmul : (A * B).submatrix em.toEquiv em.toEquiv =
      A.submatrix em en * B.submatrix en em := by
    ext i j
    simp [Matrix.mul_apply, ← en.toEquiv.sum_comp]
  rw [← det_submatrix_equiv_self em.toEquiv (A * B), hmul, det_mul_eq_sum_fin_orderEmb]
  let equiv : (Fin (Fintype.card m) ↪o Fin (Fintype.card n)) ≃ (m ↪o n) :=
    { toFun := fun f ↦ em.symm.toOrderEmbedding.trans (f.trans en.toOrderEmbedding)
      invFun := fun e ↦ em.toOrderEmbedding.trans (e.trans en.symm.toOrderEmbedding)
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun e ↦ by ext x; simp }
  rw [← equiv.sum_comp]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hA : (A.submatrix em en).submatrix id f =
      (A.submatrix id (equiv f)).submatrix em.toEquiv em.toEquiv := by
    ext i j
    simp [equiv]
  have hB : (B.submatrix en em).submatrix f id =
      (B.submatrix (equiv f) id).submatrix em.toEquiv em.toEquiv := by
    ext i j
    simp [equiv]
  rw [hA, hB, det_submatrix_equiv_self em.toEquiv, det_submatrix_equiv_self em.toEquiv]

end CauchyBinet

/-! ### Trace of the adjugate over a commutative ring -/

section TraceAdjugate

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

private lemma principalMinor_eq_det_submatrix_orderEmbOfFin {ι : Type*} [LinearOrder ι]
    (A : Matrix ι ι R) (s : Finset ι) {k : ℕ} (hs : s.card = k) :
    A.principalMinor s = (A.submatrix (s.orderEmbOfFin hs) (s.orderEmbOfFin hs)).det := by
  rw [principalMinor_def,
    ← det_submatrix_equiv_self (s.orderIsoOfFin hs).toEquiv
      (A.submatrix (Subtype.val : s → ι) Subtype.val),
    submatrix_submatrix]
  rfl

/-- Over any commutative ring, the trace of the adjugate of a finite square matrix `A` equals the
sum over all indices `i : n` of the codimension-one principal minor obtained by erasing `i`. -/
theorem trace_adjugate_eq_sum_principalMinor_erase (A : Matrix n n R) :
    A.adjugate.trace = ∑ i : n, A.principalMinor (Finset.univ.erase i) := by
  cases isEmpty_or_nonempty n with
  | inl _ => simp [Matrix.trace]
  | inr _ =>
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := n))
    let e : Fin (m + 1) ≃ n := (Fintype.equivFinOfCardEq hm).symm
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) R := A.submatrix e e
    rw [Matrix.trace, ← e.sum_comp (diag A.adjugate),
      ← e.sum_comp (fun i ↦ A.principalMinor (Finset.univ.erase i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hdiag : diag A.adjugate (e k) = B.adjugate k k := by
      rw [diag_apply, ← submatrix_apply A.adjugate e e k k, ← adjugate_submatrix_equiv_self]
    rw [hdiag, adjugate_fin_succ_eq_det_submatrix]
    have hsign : ((-1 : R) ^ ((k : ℕ) + k)) = 1 := by
      rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hsign, one_mul]
    have herase_fin : (Finset.univ : Finset (Fin (m + 1))).erase k = ({k}ᶜ : Finset _) := by
      ext x
      simp
    have hcard : ({k}ᶜ : Finset (Fin (m + 1))).card = m := by simp [Finset.card_compl]
    have hBminor : (B.submatrix k.succAbove k.succAbove).det =
        B.principalMinor (Finset.univ.erase k) := by
      rw [herase_fin, principalMinor_eq_det_submatrix_orderEmbOfFin B {k}ᶜ hcard,
        Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb k, Fin.coe_succAboveOrderEmb]
    have hmap : (Finset.univ.erase k).map e.toEmbedding = Finset.univ.erase (e k) := by
      ext x
      simp [← e.symm_apply_eq]
    rw [hBminor]
    change (A.submatrix e.toEmbedding e.toEmbedding).principalMinor (Finset.univ.erase k) = _
    rw [principalMinor_submatrix A e.toEmbedding, hmap]

end TraceAdjugate

/-! ### The adjugate rank trichotomy over a field -/

section AdjugateRank

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

private lemma exists_succAbove_comp_equiv {m : ℕ} (r : Fin m ↪ Fin (m + 1)) :
    ∃ (i : Fin (m + 1)) (σ : Fin m ≃ Fin m), (r : Fin m → Fin (m + 1)) = i.succAbove ∘ σ := by
  have hcard : (Finset.univ.map r)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_map, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hmap : Finset.univ.map r = Finset.univ.map i.succAboveEmb := by
    have hsub : Finset.univ.map i.succAboveEmb ⊆ Finset.univ.map r := by
      intro x hx
      rw [← compl_compl (Finset.univ.map r), hi, Finset.mem_compl, Finset.mem_singleton]
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hx
      exact Fin.succAbove_ne i k
    exact (Finset.eq_of_subset_of_card_le hsub (by simp)).symm
  have hrange : Set.range r = Set.range i.succAbove := by
    simpa [Finset.coe_map] using congrArg (↑· : Finset (Fin (m + 1)) → Set (Fin (m + 1))) hmap
  let er : Fin m ≃ Set.range r := Equiv.ofInjective r r.injective
  let ei : Fin m ≃ Set.range i.succAbove :=
    Equiv.ofInjective i.succAbove (Fin.strictMono_succAbove i).injective
  let esub : Set.range r ≃ Set.range i.succAbove :=
    { toFun := fun y ↦ ⟨y.val, hrange ▸ y.property⟩
      invFun := fun y ↦ ⟨y.val, hrange.symm ▸ y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  refine ⟨i, er.trans (esub.trans ei.symm), ?_⟩
  funext x
  change r x = (Subtype.val : Set.range i.succAbove → Fin (m + 1))
    (ei (ei.symm (esub (er x))))
  rw [ei.apply_symm_apply]
  rfl

/-- Over a field, a square matrix `A : Matrix n n K` has determinant zero if and only if its rank
is strictly less than `Fintype.card n`. -/
theorem det_eq_zero_iff_rank_lt_card {A : Matrix n n K} :
    A.det = 0 ↔ A.rank < Fintype.card n := by
  have hbal := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hbal
  rw [← Matrix.det_mulVecLin, LinearMap.det_eq_zero_iff_ker_ne_bot, ne_eq,
    ← Submodule.finrank_eq_zero.not]
  omega

/-- **Full-rank adjugate case.** Over a field, if `A : Matrix n n K` has full rank
`Fintype.card n`, then `A.adjugate` also has full rank `Fintype.card n`. -/
theorem rank_adjugate_of_rank_eq_card {A : Matrix n n K} (hA : A.rank = Fintype.card n) :
    A.adjugate.rank = Fintype.card n := by
  have hdet : A.det ≠ 0 := by
    rw [ne_eq, det_eq_zero_iff_rank_lt_card]
    omega
  exact rank_of_det_ne_zero (by rw [det_adjugate]; exact pow_ne_zero _ hdet)

/-- **Corank at least two adjugate vanishing.** Over a field, if `A.rank + 2 ≤ Fintype.card n`,
then every `(card n - 1) × (card n - 1)` minor of `A` vanishes and hence `A.adjugate = 0`. -/
theorem adjugate_eq_zero_of_rank_add_two_le {A : Matrix n n K}
    (hA : A.rank + 2 ≤ Fintype.card n) :
    A.adjugate = 0 := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card n ≠ 0)
  let e : Fin (m + 1) ≃ n := (Fintype.equivFinOfCardEq hm).symm
  suffices hB : (A.submatrix e e).adjugate = 0 by
    ext i j
    simpa [adjugate_submatrix_equiv_self] using congr($hB (e.symm i) (e.symm j))
  ext i j
  rw [Matrix.zero_apply, adjugate_fin_succ_eq_det_submatrix]
  have hdet : ((A.submatrix e e).submatrix j.succAbove i.succAbove).det = 0 := by
    by_contra hne
    have hr1 : Fintype.card (Fin m) = ((A.submatrix e e).submatrix j.succAbove i.succAbove).rank :=
      (rank_of_det_ne_zero hne).symm
    have hr2 : ((A.submatrix e e).submatrix j.succAbove i.succAbove).rank ≤ A.rank :=
      (rank_submatrix_le (A.submatrix e e) j.succAbove i.succAbove).trans_eq
        (rank_submatrix A e e)
    rw [Fintype.card_fin] at hr1
    omega
  rw [hdet, mul_zero]

/-- Over a field, if `A.rank + 2 ≤ Fintype.card n`, then `A.adjugate.rank = 0`. -/
theorem rank_adjugate_eq_zero_of_rank_add_two_le {A : Matrix n n K}
    (hA : A.rank + 2 ≤ Fintype.card n) :
    A.adjugate.rank = 0 := by
  rw [adjugate_eq_zero_of_rank_add_two_le hA, rank_zero]

/-- Over a field, if `A : Matrix n n K` has corank one (`A.rank + 1 = Fintype.card n`), then its
adjugate is nonzero. -/
theorem adjugate_ne_zero_of_rank_add_one_eq_card {A : Matrix n n K}
    (hA : A.rank + 1 = Fintype.card n) :
    A.adjugate ≠ 0 := by
  let m := A.rank
  have hm : Fintype.card n = m + 1 := hA.symm
  let e : Fin (m + 1) ≃ n := (Fintype.equivFinOfCardEq hm).symm
  let B : Matrix (Fin (m + 1)) (Fin (m + 1)) K := A.submatrix e e
  have hBrank : m ≤ B.rank := by rw [rank_submatrix A e e]
  obtain ⟨r, c, hrc⟩ := le_rank_iff_exists_det_submatrix_ne_zero.mp hBrank
  obtain ⟨i, σ₁, hr⟩ := exists_succAbove_comp_equiv r
  obtain ⟨j, σ₂, hc⟩ := exists_succAbove_comp_equiv c
  have hsub : B.submatrix r c = (B.submatrix i.succAbove j.succAbove).submatrix σ₁ σ₂ := by
    ext a b
    simp [hr, hc]
  have hdet_ij : (B.submatrix i.succAbove j.succAbove).det ≠ 0 := by
    intro h0
    have hlt : (B.submatrix i.succAbove j.succAbove).rank < Fintype.card (Fin m) :=
      det_eq_zero_iff_rank_lt_card.mp h0
    have heq : (B.submatrix i.succAbove j.succAbove).rank = Fintype.card (Fin m) := by
      rw [← rank_submatrix (B.submatrix i.succAbove j.succAbove) σ₁ σ₂, ← hsub,
        rank_of_det_ne_zero hrc]
    exact hlt.ne heq
  intro hadj0
  have hB0 : B.adjugate j i = 0 := by
    rw [adjugate_submatrix_equiv_self, hadj0, submatrix_apply, Matrix.zero_apply]
  rw [adjugate_fin_succ_eq_det_submatrix] at hB0
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hdet_ij hB0

/-- **Sharp vanishing criterion for the adjugate.** Over a field and a nonempty finite index type
`n`, `A.adjugate = 0` if and only if `A.rank + 2 ≤ Fintype.card n`. -/
theorem adjugate_eq_zero_iff [Nonempty n] {A : Matrix n n K} :
    A.adjugate = 0 ↔ A.rank + 2 ≤ Fintype.card n := by
  refine ⟨fun h0 ↦ ?_, adjugate_eq_zero_of_rank_add_two_le⟩
  have hle := A.rank_le_card_width
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  by_cases hfull : A.rank = Fintype.card n
  · have hr := rank_adjugate_of_rank_eq_card hfull
    rw [h0, rank_zero] at hr
    omega
  · by_cases hcorank1 : A.rank + 1 = Fintype.card n
    · exact False.elim (adjugate_ne_zero_of_rank_add_one_eq_card hcorank1 h0)
    · omega

/-- **Unconditional characterization of corank one via determinant and adjugate.** Over a field, for
any finite index type `n` (including `|n| = 0` and `|n| = 1`), `A.rank + 1 = Fintype.card n` holds
if and only if `A.det = 0` and `A.adjugate ≠ 0`. -/
theorem rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero {A : Matrix n n K} :
    A.rank + 1 = Fintype.card n ↔ A.det = 0 ∧ A.adjugate ≠ 0 := by
  cases isEmpty_or_nonempty n with
  | inl _ =>
    have hadj : A.adjugate = 0 := Subsingleton.elim _ _
    simp [hadj]
  | inr _ =>
    rw [det_eq_zero_iff_rank_lt_card, ne_eq, adjugate_eq_zero_iff]
    omega

/-- **Corank-one adjugate rank.** Over a field, if `A.rank + 1 = Fintype.card n`, then
`A.adjugate.rank = 1`. -/
theorem rank_adjugate_eq_one_of_rank_add_one_eq_card {A : Matrix n n K}
    (hA : A.rank + 1 = Fintype.card n) :
    A.adjugate.rank = 1 := by
  obtain ⟨hdet, hadj⟩ := rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mp hA
  have hne_bot : LinearMap.range A.adjugate.mulVecLin ≠ ⊥ := by
    intro hbot
    apply hadj
    apply Matrix.toLin'.injective
    rw [map_zero, Matrix.toLin'_apply']
    exact LinearMap.range_eq_bot.mp hbot
  have hpos : 0 < A.adjugate.rank := by
    rw [← finrank_range_mulVecLin, Nat.pos_iff_ne_zero]
    exact Submodule.finrank_eq_zero.not.mpr hne_bot
  have hle_ker : LinearMap.range A.adjugate.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mul_adjugate, hdet,
      zero_smul, zero_mulVec]
  have hbal := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hbal
  have hle : A.adjugate.rank ≤ Module.finrank K (LinearMap.ker A.mulVecLin) := by
    rw [← finrank_range_mulVecLin]
    exact Submodule.finrank_mono hle_ker
  omega

/-- Over a field, when `2 ≤ Fintype.card n`, `A.adjugate` has rank `1` if and only if `A` has
corank `1` (`A.rank + 1 = Fintype.card n`). -/
theorem rank_adjugate_eq_one_iff {A : Matrix n n K} (hn : 2 ≤ Fintype.card n) :
    A.adjugate.rank = 1 ↔ A.rank + 1 = Fintype.card n := by
  refine ⟨fun h1 ↦ ?_, rank_adjugate_eq_one_of_rank_add_one_eq_card⟩
  have hle := A.rank_le_card_width
  by_cases hfull : A.rank = Fintype.card n
  · have hr := rank_adjugate_of_rank_eq_card hfull
    omega
  · by_cases htwo : A.rank + 2 ≤ Fintype.card n
    · have hr := rank_adjugate_eq_zero_of_rank_add_two_le htwo
      omega
    · omega

/-- **Adjugate rank trichotomy.** Over any field `K` and any finite index type `n`, the rank of
`A.adjugate` is `Fintype.card n` when `A` has full rank, `1` when `A` has corank `1`, and `0` when
`A` has corank at least `2`. -/
theorem rank_adjugate (A : Matrix n n K) :
    A.adjugate.rank =
      if A.rank = Fintype.card n then Fintype.card n
      else if A.rank + 1 = Fintype.card n then 1
      else 0 := by
  split_ifs with hfull hcorank1
  · exact rank_adjugate_of_rank_eq_card hfull
  · exact rank_adjugate_eq_one_of_rank_add_one_eq_card hcorank1
  · have hle := A.rank_le_card_width
    exact rank_adjugate_eq_zero_of_rank_add_two_le (by omega)

/-! ### Corank-one kernel spanning and outer-product factorizations -/

/-- Over a field, if `A : Matrix n n K` has corank one (`A.rank + 1 = Fintype.card n`), then the
column space of `A.adjugate` equals the right kernel of `A`. -/
theorem range_mulVecLin_adjugate_eq_ker {A : Matrix n n K} (hA : A.rank + 1 = Fintype.card n) :
    LinearMap.range A.adjugate.mulVecLin = LinearMap.ker A.mulVecLin := by
  obtain ⟨hdet, _⟩ := rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mp hA
  have hle_ker : LinearMap.range A.adjugate.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, mul_adjugate, hdet,
      zero_smul, zero_mulVec]
  have hbal := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hbal
  have hadj_rank : Module.finrank K (LinearMap.range A.adjugate.mulVecLin) = 1 :=
    (finrank_range_mulVecLin _).trans (rank_adjugate_eq_one_of_rank_add_one_eq_card hA)
  exact Submodule.eq_of_le_of_finrank_eq hle_ker (by omega)

/-- Over a field, if `A : Matrix n n K` has corank one (`A.rank + 1 = Fintype.card n`), then the
column space of `A.adjugateᵀ` equals the right kernel of `Aᵀ`. -/
theorem range_mulVecLin_adjugate_transpose_eq_ker {A : Matrix n n K}
    (hA : A.rank + 1 = Fintype.card n) :
    LinearMap.range A.adjugateᵀ.mulVecLin = LinearMap.ker Aᵀ.mulVecLin := by
  rw [adjugate_transpose]
  exact range_mulVecLin_adjugate_eq_ker (by rwa [rank_transpose])

/-- **Corank-one outer-product factorization of the adjugate.** Over a field, if
`A : Matrix n n K` satisfies `A.rank + 1 = Fintype.card n`, there exist nonzero right and left
null vectors `u, v : n → K` (`A *ᵥ u = 0` and `Aᵀ *ᵥ v = 0`) such that
`A.adjugate = vecMulVec u v`. -/
theorem exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card {A : Matrix n n K}
    (hA : A.rank + 1 = Fintype.card n) :
    ∃ u v : n → K, u ≠ 0 ∧ v ≠ 0 ∧ A *ᵥ u = 0 ∧ Aᵀ *ᵥ v = 0 ∧ A.adjugate = vecMulVec u v := by
  obtain ⟨hdet, hadj⟩ := rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mp hA
  have hbal := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin, Module.finrank_fintype_fun_eq_card] at hbal
  have hker1 : Module.finrank K (LinearMap.ker A.mulVecLin) = 1 := by omega
  let b : Module.Basis (Fin 1) K (LinearMap.ker A.mulVecLin) :=
    (Module.finBasis K (LinearMap.ker A.mulVecLin)).reindex (finCongr hker1)
  let u : n → K := (b 0 : n → K)
  have hcol (j : n) : (fun i ↦ A.adjugate i j) ∈ LinearMap.ker A.mulVecLin := by
    rw [← range_mulVecLin_adjugate_eq_ker hA]
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp
  let v : n → K := fun j ↦ b.repr ⟨fun i ↦ A.adjugate i j, hcol j⟩ 0
  have huv : A.adjugate = vecMulVec u v := by
    ext i j
    have hrepr := b.sum_repr ⟨fun k ↦ A.adjugate k j, hcol j⟩
    rw [Fin.sum_univ_one] at hrepr
    have hi := congrFun (congrArg Subtype.val hrepr) i
    simpa [u, v, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hi.symm
  have hu_ne : u ≠ 0 := by
    intro hu0
    exact hadj (by simp [huv, hu0])
  have hv_ne : v ≠ 0 := by
    intro hv0
    exact hadj (by simp [huv, hv0])
  have hu_ker : A *ᵥ u = 0 := (b 0).prop
  obtain ⟨i₀, hui₀⟩ := Function.ne_iff.mp hu_ne
  have hv_ker : Aᵀ *ᵥ v = 0 := by
    ext k
    have hmul0 : (A.adjugate * A) i₀ k = 0 := by
      rw [adjugate_mul, hdet, zero_smul, Matrix.zero_apply]
    rw [huv, Matrix.mul_apply] at hmul0
    have hfact : (∑ j : n, vecMulVec u v i₀ j * A j k) = u i₀ * (Aᵀ *ᵥ v) k := by
      simp only [vecMulVec_apply, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfact] at hmul0
    exact (mul_eq_zero.mp hmul0).resolve_left hui₀
  exact ⟨u, v, hu_ne, hv_ne, hu_ker, hv_ker, huv⟩

/-- **Symmetric corank-one adjugate factorization.** Over a field, if `A : Matrix n n K` is
symmetric and has corank one (`A.rank + 1 = Fintype.card n`), there exist a nonzero vector
`u : n → K` in the kernel of `A` and a nonzero scalar `c : K` such that
`A.adjugate = c • vecMulVec u u`. -/
theorem IsSymm.exists_adjugate_eq_smul_vecMulVec_self {A : Matrix n n K} (hsymm : A.IsSymm)
    (hA : A.rank + 1 = Fintype.card n) :
    ∃ (u : n → K) (c : K), u ≠ 0 ∧ c ≠ 0 ∧ A *ᵥ u = 0 ∧ A.adjugate = c • vecMulVec u u := by
  obtain ⟨u, v, hu_ne, hv_ne, hu_ker, _, huv⟩ :=
    exists_adjugate_eq_vecMulVec_of_rank_add_one_eq_card hA
  obtain ⟨i₀, hui₀⟩ := Function.ne_iff.mp hu_ne
  have hsymm_uv : vecMulVec v u = vecMulVec u v := by
    rw [← transpose_vecMulVec, ← huv, hsymm.adjugate.eq]
  let c : K := v i₀ * (u i₀)⁻¹
  have hv_eq : v = c • u := by
    ext j
    have hj := congr($hsymm_uv j i₀)
    simp only [vecMulVec_apply, Pi.smul_apply, smul_eq_mul, c] at hj ⊢
    calc
      v j = v j * u i₀ * (u i₀)⁻¹ := by rw [mul_inv_cancel_right₀ hui₀]
      _ = u j * v i₀ * (u i₀)⁻¹ := by rw [hj]
      _ = v i₀ * (u i₀)⁻¹ * u j := by ring
  have hc_ne : c ≠ 0 := by
    intro hc0
    exact hv_ne (by simp [hv_eq, hc0])
  refine ⟨u, c, hu_ne, hc_ne, hu_ker, ?_⟩
  rw [huv, hv_eq, vecMulVec_smul]

end AdjugateRank

/-! ### Concrete `3 × 3` non-vacuity witnesses across all three rank regimes -/

section Witnesses

variable {K : Type*} [Field K]

/-- Full-rank `3 × 3` witness over any field `K`: `diagonal ![1, 1, 1]` has rank `3` and its
adjugate equals `diagonal ![1, 1, 1]` of rank `3`. -/
theorem rank_adjugate_diagonal_one_fin_three :
    (diagonal ![(1 : K), 1, 1]).rank = 3 ∧
      (diagonal ![(1 : K), 1, 1]).adjugate = diagonal ![(1 : K), 1, 1] ∧
      (diagonal ![(1 : K), 1, 1]).adjugate.rank = 3 := by
  have h1 : diagonal ![(1 : K), 1, 1] = (1 : Matrix (Fin 3) (Fin 3) K) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h1, adjugate_one, rank_one, Fintype.card_fin]
  exact ⟨rfl, rfl, rfl⟩

/-- Corank-one symmetric `3 × 3` witness over any field `K`: `diagonal ![1, 1, 0]` is symmetric of
rank `2`, and its adjugate equals `diagonal ![0, 0, 1] = vecMulVec ![0, 0, 1] ![0, 0, 1]` of
rank `1`. -/
theorem corank_one_adjugate_witness_fin_three :
    (diagonal ![(1 : K), 1, 0]).IsSymm ∧
      (diagonal ![(1 : K), 1, 0]).rank = 2 ∧
      (diagonal ![(1 : K), 1, 0]).adjugate = diagonal ![(0 : K), 0, 1] ∧
      (diagonal ![(1 : K), 1, 0]).adjugate = vecMulVec ![(0 : K), 0, 1] ![(0 : K), 0, 1] ∧
      (diagonal ![(1 : K), 1, 0]).adjugate.rank = 1 := by
  have hadj : (diagonal ![(1 : K), 1, 0]).adjugate = diagonal ![(0 : K), 0, 1] := by
    ext i j
    rw [adjugate_fin_succ_eq_det_submatrix, det_fin_two]
    (fin_cases i <;> fin_cases j <;> simp [Fin.succAbove, Fin.lt_def]); ring
  have hvec : diagonal ![(0 : K), 0, 1] = vecMulVec ![(0 : K), 0, 1] ![(0 : K), 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  have hdet : (diagonal ![(1 : K), 1, 0]).det = 0 := by
    rw [det_diagonal, Fin.prod_univ_three]
    simp
  have hadj_ne : (diagonal ![(1 : K), 1, 0]).adjugate ≠ 0 := by
    intro h0
    have h22 := congr($h0 2 2)
    rw [hadj] at h22
    simp at h22
  have hcorank1 : (diagonal ![(1 : K), 1, 0]).rank + 1 = Fintype.card (Fin 3) :=
    rank_add_one_eq_card_iff_det_eq_zero_and_adjugate_ne_zero.mpr ⟨hdet, hadj_ne⟩
  have hrank : (diagonal ![(1 : K), 1, 0]).rank = 2 := by
    rw [Fintype.card_fin] at hcorank1
    omega
  exact ⟨isSymm_diagonal _, hrank, hadj, hadj.trans hvec,
    rank_adjugate_eq_one_of_rank_add_one_eq_card hcorank1⟩

/-- Corank-two `3 × 3` witness over any field `K`: `diagonal ![1, 0, 0]` has rank `1`, and its
adjugate vanishes with rank `0`. -/
theorem corank_two_adjugate_witness_fin_three :
    (diagonal ![(1 : K), 0, 0]).rank = 1 ∧
      (diagonal ![(1 : K), 0, 0]).adjugate = 0 ∧
      (diagonal ![(1 : K), 0, 0]).adjugate.rank = 0 := by
  have hvec : diagonal ![(1 : K), 0, 0] = vecMulVec ![(1 : K), 0, 0] ![(1 : K), 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [vecMulVec_apply]
  have hle : (diagonal ![(1 : K), 0, 0]).rank ≤ 1 := by
    rw [hvec]
    exact rank_vecMulVec_le _ _
  have hne_bot : LinearMap.range (diagonal ![(1 : K), 0, 0]).mulVecLin ≠ ⊥ := by
    intro hbot
    have h0 : diagonal ![(1 : K), 0, 0] = 0 := by
      apply Matrix.toLin'.injective
      rw [map_zero, Matrix.toLin'_apply']
      exact LinearMap.range_eq_bot.mp hbot
    have h00 := congr($h0 0 0)
    simp at h00
  have hpos : 0 < (diagonal ![(1 : K), 0, 0]).rank := by
    rw [← finrank_range_mulVecLin, Nat.pos_iff_ne_zero]
    exact Submodule.finrank_eq_zero.not.mpr hne_bot
  have hrank : (diagonal ![(1 : K), 0, 0]).rank = 1 := by omega
  have htwo : (diagonal ![(1 : K), 0, 0]).rank + 2 ≤ Fintype.card (Fin 3) := by
    rw [hrank, Fintype.card_fin]
  exact ⟨hrank, adjugate_eq_zero_of_rank_add_two_le htwo,
    rank_adjugate_eq_zero_of_rank_add_two_le htwo⟩

end Witnesses

end Matrix
