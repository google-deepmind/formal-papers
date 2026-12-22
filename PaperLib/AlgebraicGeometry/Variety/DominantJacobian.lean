/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim

import PaperLib.AlgebraicGeometry.Variety.ModuleZariski
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Dominant Polynomial Maps and the Characteristic-Zero Jacobian Criterion

This module develops, under standard Lean axioms, the Zariski-openness of the full-rank Jacobian
locus, the characteristic-zero algebraic Jacobian criterion for algebraically independent polynomial
families, and the two-way equivalence between Zariski dominance on basic open sets and generic
surjectivity of the Jacobian matrix, together with positive and characteristic-`2` sharpness
witnesses.

## Main results

* `AlgebraicGeometry.mulVec_surjective_iff_exists_det_submatrix_ne_zero`: over any field `K`,
  surjectivity of `M.mulVec` is equivalent to the existence of an invertible maximal column
  submatrix of `M`.
* `AlgebraicGeometry.isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt`: over any field `K`,
  the locus `{v | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective}` is Zariski open in `σ → K`.
* `AlgebraicGeometry.exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent`: over a
  field `K` of characteristic `0`, any algebraically independent family `P : τ → MvPolynomial σ K`
  has a nonzero maximal minor of its formal Jacobian matrix over `MvPolynomial σ K`.
* `AlgebraicGeometry.exists_nonempty_isOpen_subset_image_of_mulVec_surjective_jacobiMatrixAt`:
  over an algebraically closed field `K`, surjectivity of `jacobiMatrixAt P v` at a point of a
  nonempty basic open `{x | MvPolynomial.aeval x h ≠ 0}` implies that the image contains a nonempty
  basic Zariski-open subset.
* `AlgebraicGeometry.dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt`: over an infinite
  field `K`, surjectivity of `jacobiMatrixAt P v` at a point of `{x | MvPolynomial.aeval x h ≠ 0}`
  (`h ≠ 0`) implies Zariski density of the image.
* `AlgebraicGeometry.exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image`:
  over a characteristic-`0` field `K`, Zariski density of the image of `{x | aeval x h ≠ 0}`
  (`h ≠ 0`) produces a nonempty Zariski-open subset `V ⊆ {x | aeval x h ≠ 0}` on which
  `jacobiMatrixAt P v` is surjective.
* `AlgebraicGeometry.dense_image_basicOpen_iff_exists_mulVec_surjective_jacobiMatrixAt` and
  `AlgebraicGeometry.dense_image_basicOpen_iff_exists_open_mulVec_surjective_jacobiMatrixAt`:
  over characteristic-`0` fields, two-way equivalence between Zariski density of `P(D(h))` and
  existence of a point (or nonempty Zariski-open subset) in `D(h)` with surjective Jacobian.
* Positive witness on `Fin 2 → ℚ`
  (`AlgebraicGeometry.mulVec_surjective_jacobiMatrixAt_shear_finTwo_rat`,
  `AlgebraicGeometry.dense_image_shear_basicOpen_finTwo_rat`) and characteristic-`2` sharpness
  witness on `AlgebraicClosure (ZMod 2)`
  (`AlgebraicGeometry.dense_range_sq_finOne_algClosure_zmodTwo`,
  `AlgebraicGeometry.not_mulVec_surjective_jacobiMatrixAt_sq_finOne_algClosure_zmodTwo`,
  `AlgebraicGeometry.algebraicIndependent_sq_finOne_algClosure_zmodTwo`).

## References

* D. Eisenbud, *Commutative Algebra: with a View Toward Algebraic Geometry*, Graduate Texts in
  Mathematics 150, Springer, 1995, doi:10.1007/978-1-4612-5350-1.
* J. Harris, *Algebraic Geometry: A First Course*, Graduate Texts in Mathematics 133, Springer,
  1992, doi:10.1007/978-1-4757-2189-8.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer, 1975,
  doi:10.1007/978-1-4684-9443-3.
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1987,
  doi:10.1017/cbo9781139171762.
* I. R. Shafarevich, *Basic Algebraic Geometry 1: Varieties in Projective Space*, Springer, 1994,
  doi:10.1007/978-3-642-57908-0.
* Harm Derksen, Visu Makam, Jeroen Zuiddam, *Subrank and optimal reduction of scalar
  multiplications to generic tensors*, arXiv:2205.15168 (2022) (source licensed under CC BY
  4.0).
-/

public section

open Set

namespace AlgebraicGeometry

open MvPolynomial

/-! ### Zariski openness of the full-rank Jacobian locus -/

section FullRankOpen

private lemma det_submatrix_jacobiMatrixAt_eq
    {K σ τ : Type*} [CommRing K] [Fintype τ] [DecidableEq τ]
    (P : τ → MvPolynomial σ K) (v : σ → K) (cIdx : τ ↪ σ) :
    ((TauCeti.jacobiMatrixAt P v).submatrix id cIdx).det =
      MvPolynomial.aeval v
        (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det := by
  have hmat :
      (TauCeti.jacobiMatrixAt P v).submatrix id cIdx =
        (MvPolynomial.aeval v).toRingHom.mapMatrix
          (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)) := by
    ext i j
    simp [TauCeti.jacobiMatrixAt_apply]
  rw [hmat, ← RingHom.map_det]
  rfl

/-- Over any field `K`, a matrix `M : Matrix τ σ K` induces a surjective map `M.mulVec` if and
only if some maximal square column submatrix `M.submatrix id cIdx` has nonzero determinant. -/
theorem mulVec_surjective_iff_exists_det_submatrix_ne_zero
    {K σ τ : Type*} [Field K] [Fintype σ] [Fintype τ] [DecidableEq τ]
    (M : Matrix τ σ K) :
    M.mulVec.Surjective ↔ ∃ cIdx : τ ↪ σ, (M.submatrix id cIdx).det ≠ 0 :=
  Matrix.mulVec_surjective_iff_linearIndependent_row.trans
    Matrix.linearIndependent_row_iff_exists_det_submatrix_ne_zero

/-- Over an arbitrary field `K`, the locus of points `v : σ → K` at which the Jacobian matrix
`TauCeti.jacobiMatrixAt P v` is surjective is open in `affineZariskiTopology K σ`. -/
theorem isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) :
    @IsOpen (σ → K) (affineZariskiTopology K σ)
      {v : σ → K | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective} := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have heq :
      {v : σ → K | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective} =
        ⋃ cIdx : τ ↪ σ, {v : σ → K |
          MvPolynomial.aeval v
            ((Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det) ≠ 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion,
      mulVec_surjective_iff_exists_det_submatrix_ne_zero,
      det_submatrix_jacobiMatrixAt_eq]
  rw [heq]
  exact isOpen_iUnion fun cIdx ↦ isOpen_affineZariski_basicOpen _

end FullRankOpen

/-! ### Characteristic-zero algebraic Jacobian criterion -/

section AlgebraicJacobianCriterion

private lemma exists_pderiv_eval₂_aeval {K σ ι : Type*} [CommRing K] [Fintype ι]
    (F : ι → MvPolynomial σ K) (a : MvPolynomial σ K)
    (Q : Polynomial (MvPolynomial ι K)) :
    ∃ d : ι → MvPolynomial σ K, ∀ k : σ,
      MvPolynomial.pderiv k (Q.eval₂ (MvPolynomial.aeval F).toRingHom a) =
        Q.derivative.eval₂ (MvPolynomial.aeval F).toRingHom a * MvPolynomial.pderiv k a +
          ∑ u : ι, d u * MvPolynomial.pderiv k (F u) := by
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ =>
    obtain ⟨d₁, hd₁⟩ := hP
    obtain ⟨d₂, hd₂⟩ := hQ
    refine ⟨d₁ + d₂, fun k ↦ ?_⟩
    rw [Polynomial.eval₂_add, map_add, hd₁ k, hd₂ k, Polynomial.derivative_add,
      Polynomial.eval₂_add]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  | monomial n c =>
    refine ⟨fun u ↦ MvPolynomial.aeval F (MvPolynomial.pderiv u c) * a ^ n, fun k ↦ ?_⟩
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      MvPolynomial.pderiv_mul, MvPolynomial.pderiv_aeval, MvPolynomial.pderiv_pow]
    cases n with
    | zero =>
      simp
    | succ m =>
      have hderiv : (Polynomial.C c * Polynomial.X ^ (m + 1)).derivative =
          Polynomial.C (c * ((m + 1 : ℕ) : MvPolynomial ι K)) * Polynomial.X ^ m := by
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
          ← mul_assoc, ← Polynomial.C_mul]
      rw [hderiv, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, RingHom.coe_coe, map_mul, map_natCast, Nat.add_sub_cancel,
        Finset.sum_mul]
      have hsum :
          ∑ u : ι, (MvPolynomial.aeval F (MvPolynomial.pderiv u c) *
              MvPolynomial.pderiv k (F u)) * a ^ (m + 1) =
            ∑ u : ι, (MvPolynomial.aeval F (MvPolynomial.pderiv u c) * a ^ (m + 1)) *
              MvPolynomial.pderiv k (F u) := by
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      rw [hsum]
      ring

private lemma isAlgebraic_X_of_maximal {K σ τ : Type*} [Field K]
    (P : τ → MvPolynomial σ K) (S : Finset σ)
    (hS : AlgebraicIndependent K
      (Sum.elim P (fun j : S ↦ (MvPolynomial.X j.val : MvPolynomial σ K))))
    (hS_max : ∀ T : Finset σ,
      AlgebraicIndependent K
        (Sum.elim P (fun j : T ↦ (MvPolynomial.X j.val : MvPolynomial σ K))) →
      T.card ≤ S.card)
    (s : σ) :
    IsAlgebraic
      (Algebra.adjoin K
        (Set.range (Sum.elim P (fun j : S ↦ (MvPolynomial.X j.val : MvPolynomial σ K)))))
      (MvPolynomial.X s : MvPolynomial σ K) := by
  classical
  let F : τ ⊕ S → MvPolynomial σ K :=
    Sum.elim P (fun j : S ↦ (MvPolynomial.X j.val : MvPolynomial σ K))
  by_cases hs : s ∈ S
  · change IsAlgebraic (Algebra.adjoin K (Set.range F))
      (algebraMap (Algebra.adjoin K (Set.range F)) (MvPolynomial σ K)
        ⟨MvPolynomial.X s, Algebra.subset_adjoin ⟨Sum.inr ⟨s, hs⟩, rfl⟩⟩)
    exact isAlgebraic_algebraMap _
  · let e : Option (τ ⊕ S) ≃ τ ⊕ (insert s S : Finset σ) :=
      { toFun := fun o ↦ match o with
          | none => Sum.inr ⟨s, Finset.mem_insert_self s S⟩
          | some (Sum.inl i) => Sum.inl i
          | some (Sum.inr j) => Sum.inr ⟨j.val, Finset.mem_insert_of_mem j.property⟩
        invFun := fun x ↦ match x with
          | Sum.inl i => some (Sum.inl i)
          | Sum.inr j => if hjs : j.val = s then none else
              some (Sum.inr ⟨j.val, (Finset.mem_insert.1 j.property).resolve_left hjs⟩)
        left_inv := by
          rintro (_ | (i | ⟨j, hj⟩))
          · simp
          · simp
          · have hjs : j ≠ s := fun h ↦ hs (h ▸ hj)
            simp [hjs]
        right_inv := by
          rintro (i | ⟨j, hj⟩)
          · simp
          · by_cases hjs : j = s
            · subst hjs; simp
            · simp [hjs] }
    have hcomp :
        (Sum.elim P (fun j : (insert s S : Finset σ) ↦ (MvPolynomial.X j.val : MvPolynomial σ K))) ∘
            e =
          fun o : Option (τ ⊕ S) ↦ o.elim (MvPolynomial.X s) F := by
      ext (_ | (i | ⟨j, hj⟩)) <;> rfl
    have hnot :
        ¬ AlgebraicIndependent K (fun o : Option (τ ⊕ S) ↦ o.elim (MvPolynomial.X s) F) := by
      intro hopt
      rw [← hcomp, algebraicIndependent_equiv] at hopt
      have hcard := hS_max (insert s S) hopt
      rw [Finset.card_insert_of_notMem hs] at hcard
      omega
    rw [hS.option_iff_transcendental] at hnot
    by_contra halg
    exact hnot halg

private lemma exists_pderiv_relation_of_notMem {K σ τ : Type*} [Field K] [CharZero K]
    [DecidableEq σ] [Fintype τ] (P : τ → MvPolynomial σ K) (S : Finset σ)
    (hS : AlgebraicIndependent K
      (Sum.elim P (fun j : S ↦ (MvPolynomial.X j.val : MvPolynomial σ K))))
    (hS_max : ∀ T : Finset σ,
      AlgebraicIndependent K
        (Sum.elim P (fun j : T ↦ (MvPolynomial.X j.val : MvPolynomial σ K))) →
      T.card ≤ S.card)
    (s : σ) :
    ∃ (c : MvPolynomial σ K) (d : τ → MvPolynomial σ K),
      c ≠ 0 ∧ ∀ k : σ, k ∉ S →
        ∑ i : τ, d i * MvPolynomial.pderiv k (P i) = if s = k then c else 0 := by
  classical
  let F : τ ⊕ S → MvPolynomial σ K :=
    Sum.elim P (fun j : S ↦ (MvPolynomial.X j.val : MvPolynomial σ K))
  -- Step 1: Exhibit a nonzero polynomial relation of minimal positive degree for `X s`.
  have halg : IsAlgebraic (Algebra.adjoin K (Set.range F)) (MvPolynomial.X s) :=
    isAlgebraic_X_of_maximal P S hS hS_max s
  obtain ⟨p₀, hp₀_ne, hp₀_eval⟩ := halg
  let G₀ : Polynomial (MvPolynomial (τ ⊕ S) K) := p₀.map hS.repr.toRingHom
  have hG₀_ne : G₀ ≠ 0 := by
    intro h0
    apply hp₀_ne
    apply Polynomial.map_injective hS.repr.toRingHom hS.aevalEquiv.symm.injective
    simpa [G₀] using h0
  have hG₀_eval : G₀.eval₂ (MvPolynomial.aeval F).toRingHom (MvPolynomial.X s) = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp :
        (MvPolynomial.aeval F).toRingHom.comp hS.repr.toRingHom =
          algebraMap (Algebra.adjoin K (Set.range F)) (MvPolynomial σ K) :=
      RingHom.ext fun x ↦ hS.aeval_repr x
    rw [hcomp]
    exact hp₀_eval
  let degPred : ℕ → Prop := fun n ↦
    ∃ G : Polynomial (MvPolynomial (τ ⊕ S) K),
      G ≠ 0 ∧ G.natDegree = n ∧ G.eval₂ (MvPolynomial.aeval F).toRingHom (MvPolynomial.X s) = 0
  have hdeg_ex : ∃ n, degPred n := ⟨G₀.natDegree, G₀, hG₀_ne, rfl, hG₀_eval⟩
  obtain ⟨G, hG_ne, hG_deg, hG_eval⟩ := Nat.find_spec hdeg_ex
  have hG_min : ∀ Q : Polynomial (MvPolynomial (τ ⊕ S) K),
      Q ≠ 0 → Q.natDegree < G.natDegree →
      Q.eval₂ (MvPolynomial.aeval F).toRingHom (MvPolynomial.X s) ≠ 0 := by
    intro Q hQ_ne hQ_lt hQ_eval
    exact Nat.find_min hdeg_ex (hG_deg ▸ hQ_lt) ⟨Q, hQ_ne, rfl, hQ_eval⟩
  have hG_deg_pos : 0 < G.natDegree := by
    by_contra h0
    have hdeg0 : G.natDegree = 0 := Nat.eq_zero_of_le_zero (Nat.not_lt.1 h0)
    have hGC : G = Polynomial.C (G.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hc0_ne : G.coeff 0 ≠ 0 := fun hc0 ↦ hG_ne (by rw [hGC, hc0, Polynomial.C_0])
    have hev0 : MvPolynomial.aeval F (G.coeff 0) = 0 := by
      rw [hGC, Polynomial.eval₂_C] at hG_eval
      exact hG_eval
    exact hc0_ne (hS.eq_zero_of_aeval_eq_zero _ hev0)
  have hG_deriv_ne : G.derivative ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun Q : Polynomial (MvPolynomial (τ ⊕ S) K) ↦
      Q.coeff (G.natDegree - 1)) h0
    rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, ← Nat.cast_add_one,
      Nat.sub_add_cancel hG_deg_pos, Polynomial.coeff_natDegree] at hcoeff
    have hlead : G.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hG_ne
    have hcast : ((G.natDegree : ℕ) : MvPolynomial (τ ⊕ S) K) ≠ 0 :=
      Nat.cast_ne_zero.2 hG_deg_pos.ne'
    exact (mul_ne_zero hlead hcast) hcoeff
  have hG_deriv_lt : G.derivative.natDegree < G.natDegree :=
    Polynomial.natDegree_derivative_lt hG_deg_pos.ne'
  -- Step 2: Differentiate the minimal relation and isolate the `τ`-component Jacobian rows.
  let c : MvPolynomial σ K :=
    G.derivative.eval₂ (MvPolynomial.aeval F).toRingHom (MvPolynomial.X s)
  have hc_ne : c ≠ 0 := hG_min G.derivative hG_deriv_ne hG_deriv_lt
  obtain ⟨d_all, hd_all⟩ := exists_pderiv_eval₂_aeval F (MvPolynomial.X s) G
  refine ⟨c, fun i ↦ -d_all (Sum.inl i), hc_ne, fun k hk ↦ ?_⟩
  have h0 := hd_all k
  rw [hG_eval, map_zero, Fintype.sum_sum_type] at h0
  have hS_zero : ∑ j : S, d_all (Sum.inr j) * MvPolynomial.pderiv k (F (Sum.inr j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : j.val ≠ k := fun h ↦ hk (h ▸ j.property)
    simp [F, MvPolynomial.pderiv_X_of_ne hne]
  rw [hS_zero, add_zero] at h0
  have hX :
      MvPolynomial.pderiv k (MvPolynomial.X s : MvPolynomial σ K) = if s = k then 1 else 0 := by
    by_cases hsk : s = k
    · subst hsk; simp
    · simp [hsk, MvPolynomial.pderiv_X_of_ne hsk]
  change 0 = c * MvPolynomial.pderiv k (MvPolynomial.X s) +
    ∑ i : τ, d_all (Sum.inl i) * MvPolynomial.pderiv k (P i) at h0
  rw [hX] at h0
  have hsum_neg :
      ∑ i : τ, (-d_all (Sum.inl i)) * MvPolynomial.pderiv k (P i) =
        -(∑ i : τ, d_all (Sum.inl i) * MvPolynomial.pderiv k (P i)) := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [hsum_neg]
  have hsub : -(∑ i : τ, d_all (Sum.inl i) * MvPolynomial.pderiv k (P i)) =
      c * (if s = k then (1 : MvPolynomial σ K) else 0) :=
    neg_eq_iff_add_eq_zero.2 (by rw [add_comm]; exact h0.symm)
  rw [hsub]
  split_ifs <;> simp

/-- **Characteristic-zero algebraic Jacobian criterion.** Over a field `K` of characteristic `0`,
if `P : τ → MvPolynomial σ K` is algebraically independent over `K`, then some `|τ| × |τ|` minor
of the formal Jacobian matrix `(∂(P i)/∂X_j)` is nonzero in `MvPolynomial σ K`. -/
theorem exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent
    {K σ τ : Type*} [Field K] [CharZero K] [Finite σ] [Fintype τ] [DecidableEq τ]
    (P : τ → MvPolynomial σ K) (hP : AlgebraicIndependent K P) :
    ∃ cIdx : τ ↪ σ,
      (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det ≠ 0 := by
  classical
  let _ : Fintype σ := Fintype.ofFinite σ
  -- Step 1: Choose a maximal algebraically independent extension `P ∪ X_S`.
  let 𝒜 : Finset σ → Prop := fun S ↦
    AlgebraicIndependent K
      (Sum.elim P (fun j : S ↦ (MvPolynomial.X j.val : MvPolynomial σ K)))
  have h𝒜_empty : 𝒜 ∅ := by
    have hcomp :
        (Sum.elim P (fun j : (∅ : Finset σ) ↦ (MvPolynomial.X j.val : MvPolynomial σ K))) ∘
            (Equiv.sumEmpty τ (∅ : Finset σ)).symm =
          P := by
      ext i
      rfl
    exact (algebraicIndependent_equiv' (Equiv.sumEmpty τ (∅ : Finset σ)).symm hcomp).1 hP
  let U : Finset (Finset σ) := Finset.univ.filter 𝒜
  have hU_ne : U.Nonempty := ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, h𝒜_empty⟩⟩
  obtain ⟨S, hSU, hS_max⟩ := Finset.exists_max_image U Finset.card hU_ne
  have hS : 𝒜 S := (Finset.mem_filter.1 hSU).2
  have hS_max' : ∀ T : Finset σ, 𝒜 T → T.card ≤ S.card := fun T hT ↦
    hS_max T (Finset.mem_filter.2 ⟨Finset.mem_univ _, hT⟩)
  -- Step 2: Match `|τ|` with `|Sᶜ|` via transcendence degree and build `cIdx : τ ↪ σ`.
  let F : τ ⊕ S → MvPolynomial σ K :=
    Sum.elim P (fun j : S ↦ (MvPolynomial.X j.val : MvPolynomial σ K))
  have halg_ext : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range F)) (MvPolynomial σ K) :=
    (IsTranscendenceBasis.mvPolynomial σ K).isAlgebraic_iff.2
      (isAlgebraic_X_of_maximal P S hS hS_max')
  have htb : IsTranscendenceBasis K F := hS.isTranscendenceBasis_iff_isAlgebraic.2 halg_ext
  have hcard_lift := htb.lift_cardinalMk_eq (IsTranscendenceBasis.mvPolynomial σ K)
  simp only [Cardinal.mk_fintype, Cardinal.lift_natCast, Fintype.card_sum,
    Fintype.card_coe] at hcard_lift
  have hcard_eq : Fintype.card τ + S.card = Fintype.card σ := Nat.cast_injective hcard_lift
  have hcard_compl : Fintype.card τ = Fintype.card {s : σ // s ∈ Sᶜ} := by
    have hcomp := Finset.card_add_card_compl S
    rw [Fintype.card_coe]
    omega
  let eSc : τ ≃ {s : σ // s ∈ Sᶜ} := Fintype.equivOfCardEq hcard_compl
  let cIdx : τ ↪ σ := ⟨fun a ↦ (eSc a).val, fun a b hab ↦ eSc.injective (Subtype.ext hab)⟩
  have hcIdx_notMem (a : τ) : cIdx a ∉ S := Finset.mem_compl.1 (eSc a).property
  -- Step 3: Certify nonvanishing of the minor via the differentiated minimal relations.
  choose c d hc_ne hd using fun a : τ ↦
    exists_pderiv_relation_of_notMem P S hS hS_max' (cIdx a)
  let M : Matrix τ τ (MvPolynomial σ K) := Matrix.of fun a i ↦ d a i
  let J : Matrix τ τ (MvPolynomial σ K) :=
    Matrix.of fun i b ↦ MvPolynomial.pderiv (cIdx b) (P i)
  have hMJ : M * J = Matrix.diagonal c := by
    refine Matrix.ext fun a b ↦ ?_
    simp only [Matrix.mul_apply, Matrix.of_apply, M, J, Matrix.diagonal_apply]
    rw [hd a (cIdx b) (hcIdx_notMem b), cIdx.injective.eq_iff]
    split_ifs <;> rfl
  have hdet_eq : M.det * J.det = ∏ a : τ, c a := by
    rw [← Matrix.det_mul, hMJ, Matrix.det_diagonal]
  have hprod_ne : (∏ a : τ, c a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ ↦ hc_ne a
  rw [← hdet_eq] at hprod_ne
  exact ⟨cIdx, right_ne_zero_of_mul hprod_ne⟩

end AlgebraicJacobianCriterion

/-! ### Two-way equivalence between dominance and generic surjective differential -/

section DominanceEquivalence

private lemma aeval_aeval_eq {K σ τ : Type*} [CommRing K]
    (P : τ → MvPolynomial σ K) (x : σ → K) (q : MvPolynomial τ K) :
    MvPolynomial.aeval x (MvPolynomial.aeval P q) =
      MvPolynomial.aeval (fun j ↦ MvPolynomial.aeval x (P j)) q :=
  DFunLike.congr_fun (MvPolynomial.comp_aeval (R := K) P (MvPolynomial.aeval x)) q

private lemma nonempty_basicOpen_of_ne_zero {K σ : Type*} [Field K] [Infinite K]
    {h : MvPolynomial σ K} (hh : h ≠ 0) :
    {x : σ → K | MvPolynomial.aeval x h ≠ 0}.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  apply hh
  refine MvPolynomial.funext fun x ↦ ?_
  by_contra h0
  have hx : x ∈ ({x : σ → K | MvPolynomial.aeval x h ≠ 0} : Set (σ → K)) := by
    simpa [MvPolynomial.aeval_eq_eval] using h0
  rw [hne] at hx
  exact hx

/-- Over an algebraically closed field `K` (of arbitrary characteristic), if `jacobiMatrixAt P v`
is surjective at some point `v` of a basic open `{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`),
then the image of this basic open under `P` contains a nonempty basic Zariski-open subset
`{y | MvPolynomial.aeval y g ≠ 0}` (`g ≠ 0`). -/
theorem exists_nonempty_isOpen_subset_image_of_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [IsAlgClosed K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0)
    (hv : ∃ v ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0},
      (TauCeti.jacobiMatrixAt P v).mulVec.Surjective) :
    ∃ g : MvPolynomial τ K, g ≠ 0 ∧
      @IsOpen (τ → K) (affineZariskiTopology K τ) {y : τ → K | MvPolynomial.aeval y g ≠ 0} ∧
      {y : τ → K | MvPolynomial.aeval y g ≠ 0}.Nonempty ∧
      {y : τ → K | MvPolynomial.aeval y g ≠ 0} ⊆
        (fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0} := by
  obtain ⟨v, -, hvJ⟩ := hv
  have hAlg : AlgebraicIndependent K P :=
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hvJ
  obtain ⟨g, hg0, hgsub⟩ := hAlg.exists_ne_zero_setOf_eval_ne_zero_subset_image_basicOpen hh
  refine ⟨g, hg0, isOpen_affineZariski_basicOpen g, nonempty_basicOpen_of_ne_zero hg0, ?_⟩
  simpa only [MvPolynomial.aeval_eq_eval] using hgsub

/-- Over an infinite field `K` (of arbitrary characteristic), if `jacobiMatrixAt P v` is surjective
at some point `v` of a basic open `{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`), then the image of
that basic open under `P` is Zariski dense in `τ → K`. -/
theorem dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [Infinite K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0)
    (hv : ∃ v ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0},
      (TauCeti.jacobiMatrixAt P v).mulVec.Surjective) :
    @Dense (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) := by
  obtain ⟨v, -, hvJ⟩ := hv
  have hAlg : AlgebraicIndependent K P :=
    TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hvJ
  rw [dense_affineZariski_iff_vanishingIdeal_eq_bot, eq_bot_iff]
  intro q hq
  rw [Ideal.mem_bot]
  have hmul : h * MvPolynomial.aeval P q = 0 := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [map_zero, eval_mul, ← MvPolynomial.aeval_eq_eval]
    by_cases hx : MvPolynomial.aeval x h = 0
    · rw [hx, zero_mul]
    · rw [aeval_aeval_eq, MvPolynomial.mem_vanishingIdeal_iff.1 hq _ ⟨x, hx, rfl⟩, mul_zero]
  have haeval0 : MvPolynomial.aeval P q = 0 := (mul_eq_zero.1 hmul).resolve_left hh
  exact hAlg.eq_zero_of_aeval_eq_zero q haeval0

/-- Over a field `K` of characteristic `0`, if the image of `{x | MvPolynomial.aeval x h ≠ 0}`
(`h ≠ 0`) under `P` is Zariski dense in `τ → K`, then there exists a nonempty Zariski-open
subset `V ⊆ {x | MvPolynomial.aeval x h ≠ 0}` on which `TauCeti.jacobiMatrixAt P v` is
surjective. -/
theorem exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0)
    (hdense : @Dense (τ → K) (affineZariskiTopology K τ)
      ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0})) :
    ∃ V : Set (σ → K),
      @IsOpen (σ → K) (affineZariskiTopology K σ) V ∧ V.Nonempty ∧
      V ⊆ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
      ∀ v ∈ V, (TauCeti.jacobiMatrixAt P v).mulVec.Surjective := by
  classical
  let _ : Fintype τ := Fintype.ofFinite τ
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hvan :
      MvPolynomial.vanishingIdeal K
          ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) =
        ⊥ :=
    dense_affineZariski_iff_vanishingIdeal_eq_bot.1 hdense
  have hAlg : AlgebraicIndependent K P := by
    rw [algebraicIndependent_iff]
    intro q hq
    rw [← Ideal.mem_bot, ← hvan, MvPolynomial.mem_vanishingIdeal_iff]
    rintro _ ⟨x, -, rfl⟩
    rw [← aeval_aeval_eq, hq, map_zero]
  obtain ⟨cIdx, hcIdx⟩ :=
    exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent P hAlg
  let detPoly : MvPolynomial σ K :=
    (Matrix.of fun i j : τ ↦ MvPolynomial.pderiv (cIdx j) (P i)).det
  have hprod_ne : h * detPoly ≠ 0 := mul_ne_zero hh hcIdx
  obtain ⟨v₀, hv₀⟩ := nonempty_basicOpen_of_ne_zero hprod_ne
  rw [Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff] at hv₀
  let V : Set (σ → K) :=
    {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∩
      {v : σ → K | (TauCeti.jacobiMatrixAt P v).mulVec.Surjective}
  have hv₀_surj : (TauCeti.jacobiMatrixAt P v₀).mulVec.Surjective := by
    rw [mulVec_surjective_iff_exists_det_submatrix_ne_zero]
    exact ⟨cIdx, by rw [det_submatrix_jacobiMatrixAt_eq]; exact hv₀.2⟩
  refine ⟨V, (isOpen_affineZariski_basicOpen h).inter
      (isOpen_affineZariski_mulVec_surjective_jacobiMatrixAt P),
    ⟨v₀, hv₀.1, hv₀_surj⟩, Set.inter_subset_left, fun v hv ↦ hv.2⟩

/-- Over a field `K` of characteristic `0`, Zariski density of the image of a basic open
`{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`) under `P` is equivalent to the existence of a point
`v` in that basic open where `TauCeti.jacobiMatrixAt P v` is surjective. -/
theorem dense_image_basicOpen_iff_exists_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) :
    @Dense (τ → K) (affineZariskiTopology K τ)
        ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) ↔
      ∃ v ∈ {x : σ → K | MvPolynomial.aeval x h ≠ 0},
        (TauCeti.jacobiMatrixAt P v).mulVec.Surjective := by
  refine ⟨fun hdense ↦ ?_, dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt P hh⟩
  obtain ⟨V, -, ⟨v, hv⟩, hVsub, hVsurj⟩ :=
    exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image P hh hdense
  exact ⟨v, hVsub hv, hVsurj v hv⟩

/-- Over a field `K` of characteristic `0`, Zariski density of the image of a basic open
`{x | MvPolynomial.aeval x h ≠ 0}` (`h ≠ 0`) under `P` is equivalent to the existence of a
nonempty Zariski-open subset `V ⊆ {x | MvPolynomial.aeval x h ≠ 0}` on which
`TauCeti.jacobiMatrixAt P v` is surjective. -/
theorem dense_image_basicOpen_iff_exists_open_mulVec_surjective_jacobiMatrixAt
    {K σ τ : Type*} [Field K] [CharZero K] [Fintype σ] [Finite τ]
    (P : τ → MvPolynomial σ K) {h : MvPolynomial σ K} (hh : h ≠ 0) :
    @Dense (τ → K) (affineZariskiTopology K τ)
        ((fun x j ↦ MvPolynomial.aeval x (P j)) '' {x : σ → K | MvPolynomial.aeval x h ≠ 0}) ↔
      ∃ V : Set (σ → K),
        @IsOpen (σ → K) (affineZariskiTopology K σ) V ∧ V.Nonempty ∧
        V ⊆ {x : σ → K | MvPolynomial.aeval x h ≠ 0} ∧
        ∀ v ∈ V, (TauCeti.jacobiMatrixAt P v).mulVec.Surjective := by
  refine ⟨exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image P hh, ?_⟩
  rintro ⟨V, -, ⟨v, hv⟩, hVsub, hVsurj⟩
  exact dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt P hh ⟨v, hVsub hv, hVsurj v hv⟩

end DominanceEquivalence

/-! ### Positive and characteristic-`p` sharpness witnesses -/

section Witnesses

/-- Positive witness over `ℚ`: the nonlinear shear `![X 0, X 0 * X 1]` has surjective Jacobian at
`![1, 1]`. -/
theorem mulVec_surjective_jacobiMatrixAt_shear_finTwo_rat :
    (TauCeti.jacobiMatrixAt
      (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℚ) ![1, 1]).mulVec.Surjective := by
  let P : Fin 2 → MvPolynomial (Fin 2) ℚ :=
    ![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1]
  rw [mulVec_surjective_iff_exists_det_submatrix_ne_zero]
  refine ⟨Function.Embedding.refl (Fin 2), ?_⟩
  have hmat :
      (TauCeti.jacobiMatrixAt P ![1, 1]).submatrix id (Function.Embedding.refl (Fin 2)) =
        Matrix.of (fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then (1 : ℚ) else 0) else 1) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P]
  rw [hmat, Matrix.det_fin_two]
  norm_num

/-- Positive witness over `ℚ`: the image of `{x : Fin 2 → ℚ | MvPolynomial.aeval x (X 0) ≠ 0}`
under the nonlinear shear `![X 0, X 0 * X 1]` is Zariski dense in `Fin 2 → ℚ`. -/
theorem dense_image_shear_basicOpen_finTwo_rat :
    @Dense (Fin 2 → ℚ) (affineZariskiTopology ℚ (Fin 2))
      ((fun x j ↦ MvPolynomial.aeval x
        ((![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
          Fin 2 → MvPolynomial (Fin 2) ℚ) j)) ''
        {x : Fin 2 → ℚ |
          MvPolynomial.aeval x (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ≠ 0}) :=
  dense_image_basicOpen_of_mulVec_surjective_jacobiMatrixAt
    (![MvPolynomial.X 0, MvPolynomial.X 0 * MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 2) ℚ)
    (MvPolynomial.X_ne_zero 0)
    ⟨![1, 1], by simp, mulVec_surjective_jacobiMatrixAt_shear_finTwo_rat⟩

private lemma image_univ_sq_finOne_algClosure_zmodTwo :
    ((fun x j ↦ MvPolynomial.aeval x
      ((fun _ : Fin 1 ↦ (MvPolynomial.X 0 ^ 2 :
        MvPolynomial (Fin 1) (AlgebraicClosure (ZMod 2)))) j)) ''
      (Set.univ : Set (Fin 1 → AlgebraicClosure (ZMod 2)))) = Set.univ := by
  let K := AlgebraicClosure (ZMod 2)
  refine Set.eq_univ_of_forall fun y ↦ ?_
  let q : Polynomial K := Polynomial.X ^ 2 - Polynomial.C (y 0)
  have hdeg : q.degree ≠ 0 := by
    have hnat : q.natDegree = 2 := by
      dsimp only [q]
      rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_X_pow]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.2 (le_of_eq h0)
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
  have hr2 : r ^ 2 = y 0 := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at hr
    exact hr
  refine ⟨fun _ ↦ r, Set.mem_univ _, funext fun j ↦ ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim j 0
  simp [hr2]

/-- Characteristic-`2` sharpness witness: over `AlgebraicClosure (ZMod 2)`, the Frobenius map
`P := fun _ ↦ X 0 ^ 2` is surjective onto `Fin 1 → AlgebraicClosure (ZMod 2)` (and hence its image
on `Set.univ` is Zariski dense). -/
theorem dense_range_sq_finOne_algClosure_zmodTwo :
    @Dense (Fin 1 → AlgebraicClosure (ZMod 2))
      (affineZariskiTopology (AlgebraicClosure (ZMod 2)) (Fin 1))
      ((fun x j ↦ MvPolynomial.aeval x
        ((fun _ : Fin 1 ↦ (MvPolynomial.X 0 ^ 2 :
          MvPolynomial (Fin 1) (AlgebraicClosure (ZMod 2)))) j)) ''
        (Set.univ : Set (Fin 1 → AlgebraicClosure (ZMod 2)))) := by
  let K := AlgebraicClosure (ZMod 2)
  let _ : TopologicalSpace (Fin 1 → K) := affineZariskiTopology K (Fin 1)
  rw [image_univ_sq_finOne_algClosure_zmodTwo]
  exact dense_univ

/-- Characteristic-`2` sharpness witness: the Frobenius map `P := fun _ ↦ X 0 ^ 2` over
`AlgebraicClosure (ZMod 2)` is algebraically independent. -/
theorem algebraicIndependent_sq_finOne_algClosure_zmodTwo :
    AlgebraicIndependent (AlgebraicClosure (ZMod 2))
      (fun _ : Fin 1 ↦ (MvPolynomial.X 0 ^ 2 :
        MvPolynomial (Fin 1) (AlgebraicClosure (ZMod 2)))) := by
  let K := AlgebraicClosure (ZMod 2)
  let P : Fin 1 → MvPolynomial (Fin 1) K := fun _ ↦ MvPolynomial.X 0 ^ 2
  rw [algebraicIndependent_iff]
  intro q hq
  refine MvPolynomial.funext fun y ↦ ?_
  have hy :
      y ∈ (fun x j ↦ MvPolynomial.aeval x (P j)) '' (Set.univ : Set (Fin 1 → K)) := by
    rw [image_univ_sq_finOne_algClosure_zmodTwo]
    exact Set.mem_univ y
  obtain ⟨x, -, rfl⟩ := hy
  rw [← MvPolynomial.aeval_eq_eval, ← aeval_aeval_eq, hq, map_zero, map_zero]

/-- Characteristic-`2` sharpness witness: for every point `v : Fin 1 → AlgebraicClosure (ZMod 2)`,
the Jacobian matrix of `P := fun _ ↦ X 0 ^ 2` vanishes identically and is not surjective, showing
that `[CharZero K]` is necessary in
`exists_nonempty_isOpen_mulVec_surjective_jacobiMatrixAt_of_dense_image` and
`exists_det_submatrix_jacobiMatrix_ne_zero_of_algebraicIndependent`. -/
theorem not_mulVec_surjective_jacobiMatrixAt_sq_finOne_algClosure_zmodTwo
    (v : Fin 1 → AlgebraicClosure (ZMod 2)) :
    ¬ (TauCeti.jacobiMatrixAt
      (fun _ : Fin 1 ↦ (MvPolynomial.X 0 ^ 2 :
        MvPolynomial (Fin 1) (AlgebraicClosure (ZMod 2)))) v).mulVec.Surjective := by
  let K := AlgebraicClosure (ZMod 2)
  have hpderiv :
      MvPolynomial.pderiv (0 : Fin 1) (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 1) K) = 0 := by
    simp only [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one]
    have h2 : ((2 : ℕ) : MvPolynomial (Fin 1) K) = 0 := by
      rw [← map_natCast (MvPolynomial.C : K →+* MvPolynomial (Fin 1) K),
        (CharP.cast_eq_zero_iff K 2 2).2 dvd_rfl, map_zero]
    rw [h2, zero_mul]
  intro hsurj
  obtain ⟨w, hw⟩ := hsurj 1
  have h0 := congrFun hw 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, TauCeti.jacobiMatrixAt_apply,
    hpderiv, map_zero, zero_mul, Pi.one_apply] at h0
  exact zero_ne_one h0

end Witnesses

end AlgebraicGeometry
