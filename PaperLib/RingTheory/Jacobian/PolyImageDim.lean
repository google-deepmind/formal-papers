module

public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.RingTheory.FiniteStability
import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.RingTheory.FiniteType.FaithfullyFlatPoints
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Dominant
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.Constructible.Basic

/-!
# Polynomial Images, Generic Jacobian Rank, and Rational-Map Dominance

This module develops the affine Jacobian theory of polynomial and rational maps: the pointwise
multivariate polynomial chain rule, the vanishing ideal and Zariski tangent containment of an affine
polynomial image `MvPolynomial.polyImage`, the generic maximum Jacobian rank
`MvPolynomial.maxJacobianRank` and its Zariski-open attainment locus, the characteristic-zero affine
polynomial-image Krull dimension theorem, and rational-map open-image dominance over algebraically
closed fields.

## Main declarations

- `MvPolynomial.eval_pderiv_aeval_eq_sum`: pointwise multivariate chain rule for
  `pderiv j (aeval p f)`.
- `MvPolynomial.polyImage`, `MvPolynomial.polyImage_def`, `MvPolynomial.mem_polyImage_iff`,
  `MvPolynomial.vanishingIdeal_polyImage_eq_ker_aeval`,
  `MvPolynomial.range_jacobiMatrixAt_le_zariskiTangentSubspace_vanishingIdeal`: affine image of a
  polynomial map, kernel identification of its vanishing ideal over an infinite field, and
  containment of the Jacobian column space inside the affine Zariski tangent subspace.
- `MvPolynomial.maxJacobianRank`, `MvPolynomial.maxJacobianRank_def`,
  `MvPolynomial.rank_jacobiMatrixAt_le_maxJacobianRank`,
  `MvPolynomial.exists_rank_jacobiMatrixAt_eq_maxJacobianRank`,
  `MvPolynomial.maxJacobianRank_le_card_left`, `MvPolynomial.maxJacobianRank_le_card_right`,
  `MvPolynomial.exists_ne_zero_rank_jacobiMatrixAt_eq_maxJacobianRank`: maximum pointwise Jacobian
  rank, attainment, dimension bounds, and nonempty principal Zariski-open attainment locus.
- `MvPolynomial.ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank`: in
  characteristic zero, the Krull dimension of the coordinate ring of the Zariski closure of
  `polyImage p` equals `maxJacobianRank p`.
- `MvPolynomial.exists_ne_zero_setOf_eval_ne_zero_subset_range_rationalMap`: over an algebraically
  closed field, surjectivity of the quotient-rule numerator Jacobian at a regular point implies
  that the rational map `num / den` hits a nonempty principal Zariski open set.
-/

public section

open Function MvPolynomial Matrix

namespace MvPolynomial

section ChainRuleAndPolyImage
variable {R σ ι : Type*}

private lemma eval_aeval_eq_eval [CommSemiring R] (p : ι → MvPolynomial σ R)
    (f : MvPolynomial ι R) (x : σ → R) :
    eval x (aeval p f) = eval (fun i ↦ eval x (p i)) f := by
  simpa [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun (comp_aeval p (aeval x)) f

private lemma pderiv_rename_of_notMem_range {α β : Type*} [CommSemiring R]
    {f : α → β} {b : β} (hb : b ∉ Set.range f) (g : MvPolynomial α R) :
    pderiv b (rename f g) = 0 := by
  classical
  induction g using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | mul_X _ k ih =>
    have hne : f k ≠ b := fun h ↦ hb ⟨k, h⟩
    simp [map_mul, rename_X, ih, pderiv_X, hne]

/-- Pointwise evaluation chain rule for `pderiv j (aeval p f)` at `x : σ → R`. -/
theorem eval_pderiv_aeval_eq_sum [CommSemiring R] [Fintype ι]
    (p : ι → MvPolynomial σ R) (f : MvPolynomial ι R) (x : σ → R) (j : σ) :
    eval x (pderiv j (aeval p f)) =
      ∑ i : ι, eval (fun i ↦ eval x (p i)) (pderiv i f) * eval x (pderiv j (p i)) := by
  rw [pderiv_aeval, map_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul, eval_aeval_eq_eval]

/-- The affine image of a polynomial map `p : ι → MvPolynomial σ R` in `ι → R`. -/
def polyImage [CommSemiring R] (p : ι → MvPolynomial σ R) : Set (ι → R) :=
  Set.range fun x : σ → R ↦ fun i : ι ↦ eval x (p i)

/-- Definitional unfolding of `MvPolynomial.polyImage`. -/
theorem polyImage_def [CommSemiring R] (p : ι → MvPolynomial σ R) :
    polyImage p = Set.range fun x : σ → R ↦ fun i : ι ↦ eval x (p i) := by rfl

/-- Membership characterization for `MvPolynomial.polyImage`. -/
@[simp, grind =]
theorem mem_polyImage_iff [CommSemiring R] {p : ι → MvPolynomial σ R} {y : ι → R} :
    y ∈ polyImage p ↔ ∃ x : σ → R, (fun i ↦ eval x (p i)) = y := Iff.rfl

/-- Over an infinite field `K`, `vanishingIdeal K (polyImage p) = RingHom.ker (aeval p)`. -/
theorem vanishingIdeal_polyImage_eq_ker_aeval {K : Type*} [Field K] [Infinite K]
    (p : ι → MvPolynomial σ K) :
    vanishingIdeal K (polyImage p) =
      RingHom.ker (aeval p : MvPolynomial ι K →ₐ[K] MvPolynomial σ K).toRingHom := by
  ext f
  simp only [mem_vanishingIdeal_iff, mem_polyImage_iff, forall_exists_index,
    forall_apply_eq_imp_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    aeval_eq_eval]
  exact ⟨fun hf ↦ MvPolynomial.funext fun x ↦ by rw [map_zero, eval_aeval_eq_eval]; exact hf x,
    fun hf x ↦ by rw [← eval_aeval_eq_eval, hf, map_zero]⟩

/-- Over an infinite field `K`, the Jacobian image at `x` lies in the affine Zariski tangent
subspace of `vanishingIdeal K (polyImage p)` at `fun i ↦ eval x (p i)`. -/
theorem range_jacobiMatrixAt_le_zariskiTangentSubspace_vanishingIdeal {K : Type*} [Field K]
    [Infinite K] [Fintype σ] [Fintype ι] (p : ι → MvPolynomial σ K) (x : σ → K) :
    LinearMap.range (TauCeti.jacobiMatrixAt p x).mulVecLin ≤
      LinearMap.ker (TauCeti.jacobiMatrixAt
        (fun g : vanishingIdeal K (polyImage p) ↦ g.val) (fun i ↦ eval x (p i))).mulVecLin := by
  rintro _ ⟨v, rfl⟩
  rw [LinearMap.mem_ker]
  ext ⟨f, hf⟩
  rw [vanishingIdeal_polyImage_eq_ker_aeval] at hf
  simp only [mulVecLin_apply, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, Pi.zero_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcol : ∑ i : ι, eval (fun i ↦ eval x (p i)) (pderiv i f) * eval x (pderiv j (p i)) = 0 := by
    rw [← eval_pderiv_aeval_eq_sum, show aeval p f = 0 from hf, map_zero, map_zero]
  rw [show (∑ i : ι, _) = (∑ i : ι, eval (fun i ↦ eval x (p i)) (pderiv i f) *
      eval x (pderiv j (p i))) * v j by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hcol, zero_mul]

end ChainRuleAndPolyImage

section MaxJacobianRankAndDim
variable {K σ ι : Type*} [Field K]

/-- The maximum rank of `TauCeti.jacobiMatrixAt p x` as `x` ranges over `σ → K`. -/
noncomputable def maxJacobianRank (p : ι → MvPolynomial σ K) : ℕ :=
  sSup {r : ℕ | ∃ x : σ → K, (TauCeti.jacobiMatrixAt p x).rank = r}

/-- Definitional unfolding of `MvPolynomial.maxJacobianRank`. -/
theorem maxJacobianRank_def (p : ι → MvPolynomial σ K) :
    maxJacobianRank p = sSup {r : ℕ | ∃ x : σ → K, (TauCeti.jacobiMatrixAt p x).rank = r} := by rfl

private lemma bddAbove_rank_jacobiMatrixAt [Finite σ] (p : ι → MvPolynomial σ K) :
    BddAbove {r : ℕ | ∃ x : σ → K, (TauCeti.jacobiMatrixAt p x).rank = r} := by
  have : Fintype σ := Fintype.ofFinite σ
  exact ⟨Fintype.card σ, by
    rintro _ ⟨x, rfl⟩; exact (TauCeti.jacobiMatrixAt p x).rank_le_card_width⟩

/-- At every point `x : σ → K`, `(TauCeti.jacobiMatrixAt p x).rank ≤ maxJacobianRank p`. -/
theorem rank_jacobiMatrixAt_le_maxJacobianRank [Finite σ] (p : ι → MvPolynomial σ K) (x : σ → K) :
    (TauCeti.jacobiMatrixAt p x).rank ≤ maxJacobianRank p :=
  le_csSup (bddAbove_rank_jacobiMatrixAt p) ⟨x, rfl⟩

/-- `maxJacobianRank p` is attained at some point `x : σ → K`. -/
theorem exists_rank_jacobiMatrixAt_eq_maxJacobianRank [Finite σ] (p : ι → MvPolynomial σ K) :
    ∃ x : σ → K, (TauCeti.jacobiMatrixAt p x).rank = maxJacobianRank p :=
  Nat.sSup_mem (⟨_, ⟨0, rfl⟩⟩ :
    {r : ℕ | ∃ x : σ → K, (TauCeti.jacobiMatrixAt p x).rank = r}.Nonempty)
    (bddAbove_rank_jacobiMatrixAt p)

/-- `maxJacobianRank p ≤ Fintype.card ι`. -/
theorem maxJacobianRank_le_card_left [Finite σ] [Fintype ι] (p : ι → MvPolynomial σ K) :
    maxJacobianRank p ≤ Fintype.card ι := by
  obtain ⟨x, hx⟩ := exists_rank_jacobiMatrixAt_eq_maxJacobianRank p
  exact hx ▸ (TauCeti.jacobiMatrixAt p x).rank_le_card_height

/-- `maxJacobianRank p ≤ Fintype.card σ`. -/
theorem maxJacobianRank_le_card_right [Fintype σ] (p : ι → MvPolynomial σ K) :
    maxJacobianRank p ≤ Fintype.card σ := by
  obtain ⟨x, hx⟩ := exists_rank_jacobiMatrixAt_eq_maxJacobianRank p
  exact hx ▸ (TauCeti.jacobiMatrixAt p x).rank_le_card_width

private lemma exists_submatrix_row_li {α β : Type*} [Finite α] [Finite β] (M : Matrix α β K) :
    ∃ e : Fin M.rank → α, LinearIndependent K (M.submatrix e id).row := by
  classical
  have : Fintype α := Fintype.ofFinite α
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent K (Set.range M.row)
  let : Fintype s := ((Set.finite_range M.row).subset hs_sub).fintype
  have hcard : Fintype.card s = M.rank := by
    have h := finrank_span_eq_card hs_li
    rwa [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span, M.finrank_span_range_row,
      eq_comm] at h
  let eqv : Fin M.rank ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose e he using fun a : Fin M.rank ↦ hs_sub (eqv a).property
  exact ⟨e, (by ext a j; exact congrFun (he a) j : (M.submatrix e id).row = fun a ↦ (eqv a).val) ▸
    hs_li.comp eqv eqv.injective⟩

private lemma exists_submatrix_det_ne_zero_of_rank [Finite σ] [Finite ι] {A : Matrix ι σ K} {r : ℕ}
    (hr : A.rank = r) : ∃ (e₁ : Fin r → ι) (e₂ : Fin r → σ), (A.submatrix e₁ e₂).det ≠ 0 := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨e₁', hli₁⟩ := exists_submatrix_row_li A
  let e₁ : Fin r → ι := e₁' ∘ finCongr hr.symm
  let B := A.submatrix e₁ id
  have hB_li : LinearIndependent K B.row := hli₁.comp (finCongr hr.symm) (finCongr _).injective
  have hB_rk : B.transpose.rank = r := by
    rw [Matrix.rank_transpose, ← B.finrank_span_range_row, finrank_span_eq_card hB_li,
      Fintype.card_fin]
  obtain ⟨e₂', hli₂⟩ := exists_submatrix_row_li B.transpose
  refine ⟨e₁, e₂' ∘ finCongr hB_rk.symm, ?_⟩
  rw [← Matrix.det_transpose]
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.linearIndependent_row_iff.mp
    (hli₂.comp (finCongr hB_rk.symm) (finCongr _).injective))

/-- The maximum-Jacobian-rank locus contains a nonempty principal Zariski open `{x | eval x g ≠ 0}`
for a nonzero polynomial `g : MvPolynomial σ K`. -/
theorem exists_ne_zero_rank_jacobiMatrixAt_eq_maxJacobianRank [Finite σ] [Finite ι]
    (p : ι → MvPolynomial σ K) :
    ∃ g : MvPolynomial σ K, g ≠ 0 ∧
      ∀ x : σ → K, eval x g ≠ 0 → (TauCeti.jacobiMatrixAt p x).rank = maxJacobianRank p := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨x₀, hx₀⟩ := exists_rank_jacobiMatrixAt_eq_maxJacobianRank p
  obtain ⟨e₁, e₂, hdet⟩ := exists_submatrix_det_ne_zero_of_rank hx₀
  let M : Matrix (Fin (maxJacobianRank p)) (Fin (maxJacobianRank p)) (MvPolynomial σ K) :=
    Matrix.of fun a b ↦ pderiv (e₂ b) (p (e₁ a))
  have hmap : ∀ x, (eval x).mapMatrix M = (TauCeti.jacobiMatrixAt p x).submatrix e₁ e₂ :=
    fun x ↦ by ext a b; simp [M]
  refine ⟨M.det, fun h0 ↦ hdet (by simpa [RingHom.map_det, hmap] using congrArg (eval x₀) h0),
    fun x hx ↦ le_antisymm (rank_jacobiMatrixAt_le_maxJacobianRank p x) ?_⟩
  rw [RingHom.map_det, hmap] at hx
  have hli := Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hx)
  have h1 : maxJacobianRank p = ((TauCeti.jacobiMatrixAt p x).submatrix e₁ e₂).rank := by
    rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hli, Fintype.card_fin]
  have h2 : ((TauCeti.jacobiMatrixAt p x).submatrix e₁ e₂).rank ≤
      ((TauCeti.jacobiMatrixAt p x).submatrix e₁ id).rank := by
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
    exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ ↦ ⟨e₂ b, hb⟩)
  refine h1 ▸ h2.trans ?_
  rw [← Matrix.finrank_span_range_row, ← Matrix.finrank_span_range_row]
  exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨e₁ a, ha⟩)

private lemma pderiv_eval₂_aeval_X [DecidableEq σ] {τ : Type*} [Fintype τ]
    (g : τ → MvPolynomial σ K) (Q : Polynomial (MvPolynomial τ K)) (j k : σ) :
    pderiv k (Polynomial.eval₂ (aeval g).toRingHom (X j) Q) =
      ∑ r : τ, (Q.sum fun m c ↦ aeval g (pderiv r c) * X j ^ m) * pderiv k (g r) +
        (if k = j then Polynomial.eval₂ (aeval g).toRingHom (X j) Q.derivative else 0) := by
  classical
  induction Q using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.eval₂_add, map_add, ih₁, ih₂, Polynomial.derivative_add, Polynomial.eval₂_add]
    have hsum : ∀ r : τ, ((P₁ + P₂).sum fun m c ↦ aeval g (pderiv r c) * X j ^ m) =
        (P₁.sum fun m c ↦ aeval g (pderiv r c) * X j ^ m) +
        (P₂.sum fun m c ↦ aeval g (pderiv r c) * X j ^ m) := fun r ↦
      Polynomial.sum_add_index P₁ P₂ _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [add_mul])
    simp only [hsum, add_mul, Finset.sum_add_distrib]
    split_ifs <;> ring
  | monomial m c =>
    rw [Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Polynomial.eval₂_monomial]
    have hsum : ∀ r : τ, ((Polynomial.monomial m c).sum fun n d ↦ aeval g (pderiv r d) * X j ^ n) =
        aeval g (pderiv r c) * X j ^ m := fun r ↦ by
      by_cases hc : c = 0 <;> simp [Polynomial.sum_def, Polynomial.support_monomial, hc]
    simp only [hsum]
    change pderiv k (aeval g c * X j ^ m) = _
    rw [pderiv_mul, pderiv_aeval, Derivation.leibniz_pow, pderiv_X, Finset.sum_mul]
    by_cases hkj : k = j
    · subst hkj
      simp only [↓reduceIte, Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul, mul_one,
        map_mul, map_natCast, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring) (by ring)
    · simp only [hkj, ↓reduceIte, Pi.single_eq_of_ne (Ne.symm hkj), smul_zero, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trdeg_range_aeval_le_maxJacobianRank [CharZero K] [Finite σ] [Finite ι]
    (p : ι → MvPolynomial σ K) :
    (Algebra.trdeg K (aeval p : MvPolynomial ι K →ₐ[K] MvPolynomial σ K).range).toNat ≤
      maxJacobianRank p := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Fintype ι := Fintype.ofFinite ι
  let f : MvPolynomial ι K →ₐ[K] MvPolynomial σ K := aeval p
  set d := (Algebra.trdeg K f.range).toNat
  have hgen : Algebra.adjoin K (Set.range fun i : ι ↦ f.rangeRestrict (X i)) = ⊤ := eq_top_iff.mpr
    fun ⟨_, q, hq⟩ _ ↦ by
      have h1 : f.rangeRestrict q = aeval (fun i : ι ↦ f.rangeRestrict (X i)) q := by
        simpa [Function.comp_def] using AlgHom.congr_fun (aeval_unique f.rangeRestrict) q
      change (⟨_, q, hq⟩ : f.range) ∈ _
      rw [show (⟨_, q, hq⟩ : f.range) = f.rangeRestrict q from Subtype.ext hq.symm, h1,
        ← MvPolynomial.aeval_range]
      exact ⟨q, rfl⟩
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun i : ι ↦ f.rangeRestrict (X i)))
      f.range := Algebra.isAlgebraic_iff.mpr fun x _ ↦
    isAlgebraic_algebraMap (⟨x, hgen.symm ▸ trivial⟩ : Algebra.adjoin K _)
  obtain ⟨t, ht_sub, ht_basis⟩ :=
    exists_isTranscendenceBasis_subset (R := K) (Set.range fun i : ι ↦ f.rangeRestrict (X i))
  let : Fintype t := ((Set.finite_range _).subset ht_sub).fintype
  let eqv_t : Fin d ≃ t := (Fintype.equivFinOfCardEq (by
    simpa [d, Cardinal.mk_fintype] using
      congrArg Cardinal.toNat ht_basis.lift_cardinalMk_eq_trdeg)).symm
  choose e he using fun a : Fin d ↦ ht_sub (eqv_t a).property
  have hpe_ind : AlgebraicIndependent K (p ∘ e) := by
    have h1 : AlgebraicIndependent K (fun a : Fin d ↦ f.rangeRestrict (X (e a))) :=
      (_root_.funext he : _ = fun a ↦ (eqv_t a).val) ▸ ht_basis.1.comp eqv_t eqv_t.injective
    exact (_root_.funext fun a ↦ by change p (e a) = f (X (e a)); simp [f] :
      p ∘ e = fun a ↦ f.range.val (f.rangeRestrict (X (e a)))) ▸
      h1.map' (f := f.range.val) Subtype.val_injective
  have htop_S : Algebra.adjoin K (Set.range (p ∘ e) ∪ Set.range (X : σ → MvPolynomial σ K)) = ⊤ :=
    eq_top_iff.mpr (MvPolynomial.adjoin_range_X (R := K) (σ := σ) ▸
      Algebra.adjoin_mono Set.subset_union_right)
  have : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range (p ∘ e) ∪
      Set.range (X : σ → MvPolynomial σ K))) (MvPolynomial σ K) :=
    Algebra.isAlgebraic_iff.mpr fun q _ ↦
      isAlgebraic_algebraMap (⟨q, htop_S.symm ▸ trivial⟩ : Algebra.adjoin K _)
  let eqv_pe : Fin d ≃ Set.range (p ∘ e) := Equiv.ofBijective (fun a ↦ ⟨p (e a), ⟨a, rfl⟩⟩)
    ⟨fun _ _ h ↦ hpe_ind.injective (congrArg Subtype.val h), fun ⟨_, a, ha⟩ ↦ ⟨a, Subtype.ext ha⟩⟩
  obtain ⟨u, hpe_u, hu_sub, hu_basis⟩ := exists_isTranscendenceBasis_between (R := K)
    (Set.range (p ∘ e)) (Set.range (p ∘ e) ∪ Set.range (X : σ → MvPolynomial σ K))
    Set.subset_union_left ((algebraicIndependent_equiv' eqv_pe rfl).mp hpe_ind)
  let : Fintype u := (((Set.finite_range _).union (Set.finite_range _)).subset hu_sub).fintype
  have hu_card : Fintype.card σ = Fintype.card u := (Nat.cast_injective (R := Cardinal) <| by
    have h2 : Cardinal.mk u = Algebra.trdeg K (MvPolynomial σ K) := by
      simpa using hu_basis.lift_cardinalMk_eq_trdeg
    rw [← Cardinal.mk_fintype, h2, MvPolynomial.trdeg_of_isDomain]
    simp).symm
  let g : u → MvPolynomial σ K := Subtype.val
  have hex_Q : ∀ j : σ, ∃ Q : Polynomial (MvPolynomial u K),
      Q ≠ 0 ∧ Polynomial.eval₂ (aeval g).toRingHom (X j) Q = 0 ∧
        Polynomial.eval₂ (aeval g).toRingHom (X j) Q.derivative ≠ 0 := fun j ↦ by
    obtain ⟨P, hP0, hPev⟩ := hu_basis.isAlgebraic.isAlgebraic (X j)
    let S : ℕ → Prop := fun m ↦ ∃ Q : Polynomial (MvPolynomial u K),
      Q ≠ 0 ∧ Q.natDegree = m ∧ Polynomial.eval₂ (aeval g).toRingHom (X j) Q = 0
    have hS_ne : ∃ m, S m := by
      let Q₁ := P.map hu_basis.1.repr.toRingHom
      refine ⟨Q₁.natDegree, Q₁, fun hz ↦ hP0 (Polynomial.map_injective _
        hu_basis.1.aevalEquiv.symm.injective (by simpa [Q₁] using hz)), rfl, ?_⟩
      have hcomp : (aeval g).toRingHom.comp hu_basis.1.repr.toRingHom =
          algebraMap (Algebra.adjoin K (Set.range g)) (MvPolynomial σ K) :=
        RingHom.ext fun c ↦ hu_basis.1.aeval_repr c
      rw [Polynomial.eval₂_map, hcomp]
      simpa [Polynomial.aeval_def] using hPev
    obtain ⟨Q, hQ0, hQdeg, hQev⟩ := Nat.find_spec hS_ne
    have hdeg_pos : 0 < Q.natDegree := by
      by_contra h0
      have hQC := Polynomial.eq_C_of_natDegree_eq_zero (by omega : Q.natDegree = 0)
      rw [hQC, Polynomial.eval₂_C] at hQev
      exact hQ0 (by rw [hQC, hu_basis.1.eq_zero_of_aeval_eq_zero _ hQev, map_zero])
    have hd_ne : Q.derivative ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun r ↦ r.coeff (Q.natDegree - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg_pos,
        show ((Q.natDegree - 1 : ℕ) : MvPolynomial u K) + 1 = Q.natDegree by
          exact_mod_cast Nat.sub_add_cancel hdeg_pos, ← Polynomial.leadingCoeff] at hc
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hQ0)
        (Nat.cast_ne_zero.mpr hdeg_pos.ne') hc
    exact ⟨Q, hQ0, hQev, fun hdev ↦ Nat.find_min hS_ne
      (hQdeg ▸ Polynomial.natDegree_derivative_lt hdeg_pos.ne') ⟨Q.derivative, hd_ne, rfl, hdev⟩⟩
  choose Q _ hQev hQderiv using hex_Q
  let eqv_σ : σ ≃ u := Fintype.equivOfCardEq hu_card
  let A_mat : Matrix σ u (MvPolynomial σ K) :=
    Matrix.of fun j r ↦ (Q j).sum fun m c ↦ aeval g (pderiv r c) * X j ^ m
  let J_mat : Matrix u σ (MvPolynomial σ K) := Matrix.of fun r k ↦ pderiv k (g r)
  let D_mat : Matrix σ σ (MvPolynomial σ K) :=
    Matrix.diagonal fun j ↦ -Polynomial.eval₂ (aeval g).toRingHom (X j) (Q j).derivative
  have hmul_sq : A_mat.submatrix id eqv_σ * J_mat.submatrix eqv_σ id = D_mat := by
    refine Matrix.ext fun j k ↦ ?_
    rw [Matrix.mul_apply]
    simp only [Matrix.submatrix_apply, id_eq]
    rw [Equiv.sum_comp eqv_σ fun r ↦ A_mat j r * J_mat r k]
    have h0 := congrArg (pderiv k) (hQev j)
    rw [map_zero, pderiv_eval₂_aeval_X] at h0
    simp only [A_mat, J_mat, D_mat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases hkj : k = j
    · subst hkj; simp only [↓reduceIte] at h0 ⊢; exact eq_neg_of_add_eq_zero_left h0
    · simp only [hkj, ↓reduceIte, add_zero, Ne.symm hkj] at h0 ⊢; exact h0
  have hdet_ne : (J_mat.submatrix eqv_σ id).det ≠ 0 := fun hdet0 ↦
    (Finset.prod_ne_zero_iff.mpr fun j _ ↦ neg_ne_zero.mpr (hQderiv j))
      (by rw [← Matrix.det_diagonal, show Matrix.diagonal _ = D_mat from rfl, ← hmul_sq,
        Matrix.det_mul, hdet0, mul_zero])
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : σ → K, eval x₀ (J_mat.submatrix eqv_σ id).det ≠ 0 := by
    by_contra h; push Not at h; exact hdet_ne (MvPolynomial.funext fun x ↦ by simpa using h x)
  rw [RingHom.map_det] at hx₀
  have hJ_li := Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hx₀)
  let idx : Fin d → σ := fun a ↦ eqv_σ.symm ⟨p (e a), hpe_u ⟨a, rfl⟩⟩
  have hpe_li : LinearIndependent K (fun a : Fin d ↦ (TauCeti.jacobiMatrixAt p x₀).row (e a)) :=
    (by ext a k; simp [J_mat, idx, g] :
      (fun a : Fin d ↦ (TauCeti.jacobiMatrixAt p x₀).row (e a)) =
        ((eval x₀).mapMatrix (J_mat.submatrix eqv_σ id)).row ∘ idx) ▸
      hJ_li.comp idx fun _ _ h ↦ hpe_ind.injective (congrArg Subtype.val (eqv_σ.symm.injective h))
  refine le_trans ?_ (rank_jacobiMatrixAt_le_maxJacobianRank p x₀)
  rw [← Matrix.finrank_span_range_row, ← Fintype.card_fin d, ← finrank_span_eq_card hpe_li]
  exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨a, ha⟩ ↦ ⟨e a, ha⟩)

/-- **Affine Polynomial-Image Dimension Theorem**: over a field `K` of characteristic zero and
finite `σ, ι`, `ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K (polyImage p))` equals
`maxJacobianRank p`. -/
theorem ringKrullDim_quotient_vanishingIdeal_polyImage_eq_maxJacobianRank [CharZero K] [Finite σ]
    [Finite ι] (p : ι → MvPolynomial σ K) :
    ringKrullDim (MvPolynomial ι K ⧸ vanishingIdeal K (polyImage p)) =
      (maxJacobianRank p : WithBot ℕ∞) := by
  classical
  have : Fintype σ := Fintype.ofFinite σ
  have : Fintype ι := Fintype.ofFinite ι
  let f : MvPolynomial ι K →ₐ[K] MvPolynomial σ K := aeval p
  have hker : vanishingIdeal K (polyImage p) =
      RingHom.ker (RingHomClass.toRingHom f.rangeRestrict) := by
    rw [vanishingIdeal_polyImage_eq_ker_aeval]
    ext q
    change f q = 0 ↔ f.rangeRestrict q = 0
    simp [Subtype.ext_iff]
  let eqv := (Ideal.quotientEquivAlgOfEq K hker).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := f.rangeRestrict) f.rangeRestrict_surjective)
  have : Algebra.FiniteType K f.range :=
    Algebra.FiniteType.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  rw [ringKrullDim_eq_of_ringEquiv eqv.toRingEquiv, TauCeti.ringKrullDim_eq_toNat_trdeg K f.range]
  congr 1
  refine le_antisymm (trdeg_range_aeval_le_maxJacobianRank p) ?_
  obtain ⟨x₀, hx₀⟩ := exists_rank_jacobiMatrixAt_eq_maxJacobianRank p
  obtain ⟨e₁, e₂, hdet⟩ := exists_submatrix_det_ne_zero_of_rank hx₀
  have hsurj : (TauCeti.jacobiMatrixAt (p ∘ e₁) x₀).mulVec.Surjective := by
    rw [Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_fin]
    refine le_antisymm ((TauCeti.jacobiMatrixAt (p ∘ e₁) x₀).rank_le_card_height.trans
      (Fintype.card_fin _).le) ?_
    have hli := Matrix.linearIndependent_row_iff.mpr (Matrix.nonsingular_iff_det_ne_zero.mpr hdet)
    have h1 : maxJacobianRank p = ((TauCeti.jacobiMatrixAt p x₀).submatrix e₁ e₂).rank := by
      rw [← Matrix.finrank_span_range_row, finrank_span_eq_card hli, Fintype.card_fin]
    refine le_trans (le_of_eq h1) ?_
    rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col]
    exact Submodule.finrank_mono (Submodule.span_mono fun _ ⟨b, hb⟩ ↦
      ⟨e₂ b, by rw [← hb]; ext a; simp⟩)
  have hind := TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hsurj
  have hindA : AlgebraicIndependent K
      (fun a : Fin (maxJacobianRank p) ↦ f.rangeRestrict (X (e₁ a))) :=
    algebraicIndependent_iff.mpr fun q hq ↦ hind.eq_zero_of_aeval_eq_zero q <| by
      have hmap := congrArg f.range.val hq
      rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at hmap
      rwa [show (fun i ↦ f.range.val (f.rangeRestrict (X (e₁ i)))) = p ∘ e₁ from
        _root_.funext fun a ↦ by change f (X (e₁ a)) = p (e₁ a); simp [f]] at hmap
  simpa using Cardinal.toNat_le_toNat
    (by simpa using hindA.lift_cardinalMk_le_trdeg : (maxJacobianRank p : Cardinal) ≤ _)
    (trdeg_lt_aleph0_of_finiteType (R := K) (S := f.range))

private lemma algebraicIndependent_rationalMap_of_surjective [Fintype σ] [Finite ι]
    (num : ι → MvPolynomial σ K) (den : MvPolynomial σ K) (x₀ : σ → K) (hden : eval x₀ den ≠ 0)
    (hsurj : ((eval x₀ den) • TauCeti.jacobiMatrixAt num x₀ -
        Matrix.of fun i j ↦ eval x₀ (num i) * eval x₀ (pderiv j den)).mulVec.Surjective) :
    AlgebraicIndependent K (fun i : ι ↦ algebraMap (MvPolynomial σ K) (Localization.Away den)
      (num i) * IsLocalization.Away.invSelf den) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let F : Option ι → MvPolynomial (Option σ) K :=
    Option.elim' (X none * rename some den) fun i ↦ X none * rename some (num i)
  let z₀ : Option σ → K := Option.elim' (eval x₀ den)⁻¹ x₀
  have hpderiv_ren : ∀ (g : MvPolynomial σ K) (o : Option σ),
      eval z₀ (pderiv o (X none * rename some g)) =
        Option.elim' (eval x₀ g) (fun j ↦ (eval x₀ den)⁻¹ * eval x₀ (pderiv j g)) o := fun g o ↦ by
    cases o with
    | none =>
      rw [pderiv_mul, pderiv_X_self, pderiv_rename_of_notMem_range (by simp)]
      simp [eval_rename, Function.comp_def, z₀]
    | some j =>
      rw [pderiv_mul, pderiv_rename (Option.some_injective σ), pderiv_X]
      simp [eval_rename, Function.comp_def, z₀]
  have hF_surj : (TauCeti.jacobiMatrixAt F z₀).mulVec.Surjective := fun y ↦ by
    obtain ⟨v, hv⟩ := hsurj ((eval x₀ den) ^ 2 • fun i ↦ y (some i) -
      eval x₀ (num i) / eval x₀ den * y none)
    let a : K := (eval x₀ den)⁻¹ * y none -
      (eval x₀ den)⁻¹ ^ 2 * ∑ j : σ, eval x₀ (pderiv j den) * v j
    refine ⟨Option.elim' a v, ?_⟩
    ext o
    cases o with
    | none =>
      simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, F, Option.elim'_none,
        Fintype.sum_option, hpderiv_ren, Option.elim'_some, mul_assoc, ← Finset.mul_sum, a]
      field_simp [hden]
      ring
    | some i =>
      have hvi := congrFun hv i
      simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        TauCeti.jacobiMatrixAt_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_assoc] at hvi
      simp only [mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, F, Option.elim'_some,
        Fintype.sum_option, hpderiv_ren, Option.elim'_none, mul_assoc, ← Finset.mul_sum, a]
      refine mul_left_cancel₀ (pow_ne_zero 2 hden) ?_
      have hrw : (eval x₀ den) ^ 2 * (eval x₀ (num i) * ((eval x₀ den)⁻¹ * y none -
          (eval x₀ den)⁻¹ ^ 2 * ∑ j : σ, eval x₀ (pderiv j den) * v j) +
          (eval x₀ den)⁻¹ * ∑ j : σ, eval x₀ (pderiv j (num i)) * v j) =
          eval x₀ den * (eval x₀ (num i) * y none) +
          (eval x₀ den * ∑ j : σ, eval x₀ (pderiv j (num i)) * v j -
            eval x₀ (num i) * ∑ j : σ, eval x₀ (pderiv j den) * v j) := by field_simp [hden]; ring
      rw [hrw, hvi]
      field_simp [hden]
      ring
  have hF_ind := TauCeti.algebraicIndependent_of_mulVec_surjective_jacobiMatrixAt hF_surj
  let B := Localization.Away den
  let r : ι → B := fun i ↦ algebraMap (MvPolynomial σ K) B (num i) * IsLocalization.Away.invSelf den
  have hden0 : den ≠ 0 := fun h ↦ hden (by rw [h, map_zero])
  refine algebraicIndependent_iff.mpr fun q hq ↦ ?_
  change aeval r q = 0 at hq
  set D : ℕ := q.totalDegree
  let P := ∑ m ∈ q.support, C (q.coeff m) * den ^ (D - m.degree) * m.prod fun i e ↦ num i ^ e
  have hP0 : P = 0 := by
    apply IsLocalization.injective B (powers_le_nonZeroDivisors_of_noZeroDivisors hden0)
    rw [map_zero]
    refine ((IsUnit.of_mul_eq_one (algebraMap (MvPolynomial σ K) B den)
      (by rw [mul_comm, IsLocalization.Away.mul_invSelf])).pow D).mul_left_eq_zero.mp ?_
    rw [← hq]
    conv_rhs => rw [q.as_sum]
    rw [map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hdeg : m.degree ≤ D := le_totalDegree hm
    have hC : algebraMap (MvPolynomial σ K) B (C (q.coeff m)) = algebraMap K B (q.coeff m) := by
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    have hprod : (m.prod fun i e ↦ algebraMap (MvPolynomial σ K) B (num i) ^ e) *
        (IsLocalization.Away.invSelf den) ^ m.degree = m.prod fun i e ↦ r i ^ e := by
      rw [show m.degree = ∑ i ∈ m.support, m i from rfl, ← Finset.prod_pow_eq_pow_sum,
        Finsupp.prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by rw [← mul_pow]
    have hpow : (IsLocalization.Away.invSelf den : B) ^ D =
        (IsLocalization.Away.invSelf den) ^ (D - m.degree) *
        (IsLocalization.Away.invSelf den) ^ m.degree := by rw [← pow_add, Nat.sub_add_cancel hdeg]
    have hc : algebraMap (MvPolynomial σ K) B den ^ (D - m.degree) *
        (IsLocalization.Away.invSelf den) ^ (D - m.degree) = 1 := by
      rw [← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    rw [aeval_monomial, map_mul, map_mul, map_pow, map_finsuppProd, hC, ← hprod, hpow]
    simp only [map_pow]
    linear_combination (algebraMap K B (q.coeff m) *
      (m.prod fun i e ↦ algebraMap (MvPolynomial σ K) B (num i) ^ e) *
      IsLocalization.Away.invSelf den ^ m.degree) * hc
  let q_hom : MvPolynomial (Option ι) K := ∑ m ∈ q.support,
    monomial (Finsupp.single none (D - m.degree) + Finsupp.mapDomain some m) (q.coeff m)
  have hqhom0 : aeval F q_hom = 0 := by
    rw [show aeval F q_hom = (X none : MvPolynomial (Option σ) K) ^ D * rename some P by
      simp only [q_hom, P, map_sum, aeval_monomial, map_mul, map_pow, map_finsuppProd, rename_C,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdeg : m.degree ≤ D := le_totalDegree hm
      have hdisj : Disjoint (Finsupp.single (none : Option ι) (D - m.degree)).support
          (Finsupp.mapDomain some m).support := Finset.disjoint_left.mpr fun o ho1 ho2 ↦ by
        obtain rfl : o = none := Finset.mem_singleton.mp (Finsupp.support_single_subset ho1)
        exact Finsupp.mem_support_iff.mp ho2 (by simp [Finsupp.mapDomain_of_notMem_range])
      rw [Finsupp.prod_add_index_of_disjoint hdisj,
        Finsupp.prod_single_index (h := fun i k ↦ F i ^ k) (pow_zero _),
        Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod, Finsupp.prod]
      simp only [F, Option.elim'_none, Option.elim'_some, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum, MvPolynomial.algebraMap_eq]
      rw [show (∑ i ∈ m.support, m i) = m.degree from rfl,
        show (X none : MvPolynomial (Option σ) K) ^ D =
          X none ^ (D - m.degree) * X none ^ m.degree from by
          rw [← pow_add, Nat.sub_add_cancel hdeg]]
      ring, hP0, map_zero, mul_zero]
  have hq0 := hF_ind.eq_zero_of_aeval_eq_zero q_hom hqhom0
  ext m₀
  change q.coeff m₀ = 0
  by_cases hm₀ : m₀ ∈ q.support
  · have hc := congrArg (fun p : MvPolynomial (Option ι) K ↦
      p.coeff (Finsupp.single none (D - m₀.degree) + Finsupp.mapDomain some m₀)) hq0
    rw [show (0 : MvPolynomial (Option ι) K).coeff _ = 0 from rfl, coeff_sum,
      Finset.sum_eq_single m₀] at hc
    · simpa [coeff_monomial] using hc
    · intro m _ hne
      have hd : Finsupp.single (none : Option ι) (D - m.degree) + Finsupp.mapDomain some m ≠
          Finsupp.single none (D - m₀.degree) + Finsupp.mapDomain some m₀ := fun h ↦ hne <| by
        ext i
        simpa [Finsupp.mapDomain_apply_of_injective (Option.some_injective ι)] using
          congrArg (fun f : Option ι →₀ ℕ ↦ f (some i)) h
      rw [coeff_monomial, ite_eq_right]
      exact fun h ↦ (hd h.symm).elim
    · exact fun h ↦ (h hm₀).elim
  · exact notMem_support_iff.mp hm₀

/-- **Rational-Map Open-Image Dominance Theorem**: over `[IsAlgClosed K]`, if `eval x₀ den ≠ 0` and
the quotient-rule numerator Jacobian `den(x₀) • J(num, x₀) - num(x₀) ⊗ ∇den(x₀)` is surjective,
then the rational map `num / den` hits a nonempty principal Zariski open `{y | eval y g ≠ 0}`. -/
theorem exists_ne_zero_setOf_eval_ne_zero_subset_range_rationalMap [Fintype σ] [Finite ι]
    [IsAlgClosed K]
    (num : ι → MvPolynomial σ K) (den : MvPolynomial σ K) (x₀ : σ → K) (hden : eval x₀ den ≠ 0)
    (hsurj : ((eval x₀ den) • TauCeti.jacobiMatrixAt num x₀ -
        Matrix.of fun i j ↦ eval x₀ (num i) * eval x₀ (pderiv j den)).mulVec.Surjective) :
    ∃ g : MvPolynomial ι K, g ≠ 0 ∧ {y : ι → K | eval y g ≠ 0} ⊆
        {y : ι → K | ∃ x : σ → K, eval x den ≠ 0 ∧ ∀ i, y i = eval x (num i) / eval x den} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let B := Localization.Away den
  let r : ι → B := fun i ↦ algebraMap (MvPolynomial σ K) B (num i) * IsLocalization.Away.invSelf den
  let f : MvPolynomial ι K →ₐ[K] B := aeval r
  have hft : f.FiniteType := RingHom.FiniteType.of_comp_finiteType (f := algebraMap K _)
    (g := f.toRingHom) (f.comp_algebraMap.symm ▸ RingHom.finiteType_algebraMap.mpr
      (Algebra.FiniteType.trans (S := MvPolynomial σ K) inferInstance inferInstance))
  obtain ⟨P₀, hP₀⟩ := ((PrimeSpectrum.isConstructible_range_comap
    (RingHom.FinitePresentation.of_finiteType.mp hft)).dense_interior
      (RingHom.denseRange_comap_of_injective f.toRingHom
        (algebraicIndependent_rationalMap_of_surjective num den x₀ hden hsurj))).nonempty
  obtain ⟨_, ⟨g, rfl⟩, hP₀g, hg⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hP₀ isOpen_interior
  refine ⟨g, fun h ↦ hP₀g (by simp [h]), fun y hy ↦ ?_⟩
  obtain ⟨P, hP⟩ := interior_subset (hg (show (⟨RingHom.ker
    (aeval y : MvPolynomial ι K →ₐ[K] K).toRingHom, RingHom.ker_isPrime _⟩ :
    PrimeSpectrum (MvPolynomial ι K)) ∈ PrimeSpectrum.basicOpen g by simpa using hy))
  obtain ⟨q, hq⟩ := AlgHom.exists_comp_eq_of_comap_eq_ker f hft (aeval y) P hP
  let x : σ → K := fun j ↦ q (algebraMap (MvPolynomial σ K) B (X j))
  have hq_poly : ∀ h : MvPolynomial σ K, q (algebraMap (MvPolynomial σ K) B h) = eval x h := by
    have heq : q.comp (IsScalarTower.toAlgHom K (MvPolynomial σ K) B) = aeval x := by
      ext j; simp [x]
    intro h; simpa [aeval_eq_eval] using DFunLike.congr_fun heq h
  have hinv : eval x den * q (IsLocalization.Away.invSelf den) = 1 := by
    rw [← hq_poly, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine ⟨x, left_ne_zero_of_mul_eq_one hinv, fun i ↦ ?_⟩
  have hqi := DFunLike.congr_fun hq (X i)
  simp only [AlgHom.comp_apply, f, aeval_X, r, map_mul, hq_poly] at hqi
  rw [eq_inv_of_mul_eq_one_right hinv, ← div_eq_mul_inv] at hqi
  exact hqi.symm

end MaxJacobianRankAndDim
end MvPolynomial
