module

public import PaperLib.AlgebraicGeometry.ProjectiveEmbeddings.LinearProjection
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.SegreCharts
public import PaperLib.LinearAlgebra.Projectivization.SegreVeronese
public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps

/-!
# Segre Embeddings, Determinantal Zero Loci, Secant Rank Stratification, and Projective Spectra

This module develops extrinsic and scheme-theoretic Segre embeddings: coordinate-free tensor and
arbitrary-index coordinate Segre maps on `Projectivization` with standard affine-open slice left
inverses; quadratic Segre binomials, `2 × 2` determinantal zero loci, and higher `k`-secant matrix
rank stratification over arbitrary fields; and the scheme-theoretic Segre closed immersion,
twisting-sheaf pullback isomorphisms, and determinantal subscheme isomorphism on `Proj` over
arbitrary commutative rings.

## Main declarations

- `Projectivization.segreTensor`, `Projectivization.segre`, `Projectivization.segreColSlice`,
  `Projectivization.segreRowSlice`, `Projectivization.segreTensor_injective`,
  `Projectivization.segre_injective`: tensor and coordinate Segre maps, slices, and injectivity.
- `MvPolynomial.segreBinomial`, `Projectivization.range_segre_eq_zeroLocus_segreBinomial`,
  `Projectivization.range_segre_eq_zeroLocus_determinantalIdeal`: quadratic Segre binomials and
  `2 × 2` determinantal zero loci.
- `Projectivization.mem_secantLocus_range_segre_iff_rank_le`,
  `Projectivization.mem_range_segre_iff_rank_eq_one`,
  `Projectivization.mem_secantSet_range_segre_iff_rank_le_two`,
  `Projectivization.exists_mem_and_notMem_range_segre_rat`: higher `k`-secant matrix-rank
  stratification and concrete separation witnesses over `ℚ`.
- `MvPolynomial.segreGradedAlgHom`, `AlgebraicGeometry.Proj.segreClosedImmersion`,
  `AlgebraicGeometry.Proj.segrePullbackTwistingSheafIso`,
  `AlgebraicGeometry.Proj.determinantalClosedImmersion`,
  `AlgebraicGeometry.Proj.segreDeterminantalIso`: scheme-theoretic Segre closed immersion,
  twisting-sheaf pullback, and determinantal subscheme isomorphism on `Proj`.

## References

* Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein, *Linear system of hypersurfaces passing
  through a Galois orbit*, arXiv:2310.10361 (2023) (source licensed under CC BY 4.0).
-/

public section

open MvPolynomial CategoryTheory AlgebraicGeometry HomogeneousIdeal
open scoped LinearAlgebra.Projectivization TensorProduct

/-! ### Quadratic Segre binomials, `2 × 2` determinantal zero locus, and secant ranks -/

namespace MvPolynomial

section Binomials

variable (R : Type*) [CommRing R] {σ τ : Type*}

/-- The quadratic Segre binomial `X (i₁, j₁) * X (i₂, j₂) - X (i₁, j₂) * X (i₂, j₁)` in
`MvPolynomial (σ × τ) R` associated to row indices `i₁, i₂ : σ` and column indices `j₁, j₂ : τ`. -/
noncomputable def segreBinomial (i₁ i₂ : σ) (j₁ j₂ : τ) : MvPolynomial (σ × τ) R :=
  X (i₁, j₁) * X (i₂, j₂) - X (i₁, j₂) * X (i₂, j₁)

/-- Unfolding equation for `MvPolynomial.segreBinomial`. -/
theorem segreBinomial_def (i₁ i₂ : σ) (j₁ j₂ : τ) :
    segreBinomial R i₁ i₂ j₁ j₂ = X (i₁, j₁) * X (i₂, j₂) - X (i₁, j₂) * X (i₂, j₁) := by rfl

/-- Evaluating `segreBinomial R i₁ i₂ j₁ j₂` at `M` computes the corresponding `2 × 2` minor. -/
@[simp, grind =]
theorem eval_segreBinomial (i₁ i₂ : σ) (j₁ j₂ : τ) (M : σ × τ → R) :
    eval M (segreBinomial R i₁ i₂ j₁ j₂) = M (i₁, j₁) * M (i₂, j₂) - M (i₁, j₂) * M (i₂, j₁) := by
  simp [segreBinomial_def]

/-- Every quadratic Segre binomial is homogeneous of total degree `2`. -/
theorem isHomogeneous_segreBinomial (i₁ i₂ : σ) (j₁ j₂ : τ) :
    (segreBinomial R i₁ i₂ j₁ j₂).IsHomogeneous 2 := by
  rw [segreBinomial_def]
  exact ((isHomogeneous_X R _).mul (isHomogeneous_X R _)).sub
    ((isHomogeneous_X R _).mul (isHomogeneous_X R _))

/-- Every quadratic Segre binomial belongs to `determinantalIdeal R σ τ (Fin 2)`. -/
theorem segreBinomial_mem_determinantalIdeal (i₁ i₂ : σ) (j₁ j₂ : τ) :
    segreBinomial R i₁ i₂ j₁ j₂ ∈ determinantalIdeal R σ τ (Fin 2) := by
  rw [segreBinomial_def]
  exact minor_binomial_mem_determinantalIdeal_fin_two i₁ i₂ j₁ j₂

/-- The ideal spanned by all quadratic Segre binomials coincides with the `2 × 2` determinantal
ideal `determinantalIdeal R σ τ (Fin 2)`. -/
theorem span_range_segreBinomial_eq_determinantalIdeal :
    Ideal.span (Set.range fun q : (σ × σ) × (τ × τ) ↦
      segreBinomial R q.1.1 q.1.2 q.2.1 q.2.2) = determinantalIdeal R σ τ (Fin 2) := by
  refine le_antisymm
    ((Ideal.span_le.trans Set.range_subset_iff).mpr fun q ↦
      segreBinomial_mem_determinantalIdeal R q.1.1 q.1.2 q.2.1 q.2.2) ?_
  rw [determinantalIdeal_le_iff]
  intro row col
  have hminor : Matrix.mvPolynomialMinor R row col =
      segreBinomial R (row 0) (row 1) (col 0) (col 1) := by
    rw [Matrix.mvPolynomialMinor_eq_det_submatrix, Matrix.det_fin_two, segreBinomial_def]
    simp [Matrix.mvPolynomialX]
  exact hminor ▸ Ideal.subset_span ⟨((row 0, row 1), (col 0, col 1)), rfl⟩

end Binomials

end MvPolynomial

namespace Projectivization

section DeterminantalZeroLocus

variable (K : Type*) [Field K] {σ τ : Type*}

/-- Over any field `K` and arbitrary index types `σ, τ`, the image of `Projectivization.segre K`
coincides with the projective zero locus of all quadratic Segre binomials. -/
theorem range_segre_eq_zeroLocus_segreBinomial :
    Set.range (segre K (σ := σ) (τ := τ)) =
      zeroLocus
        (fun q : (σ × σ) × (τ × τ) ↦ MvPolynomial.segreBinomial K q.1.1 q.1.2 q.2.1 q.2.2) := by
  have hhom : ∀ q : (σ × σ) × (τ × τ),
      (MvPolynomial.segreBinomial K q.1.1 q.1.2 q.2.1 q.2.2).IsHomogeneous 2 :=
    fun q ↦ MvPolynomial.isHomogeneous_segreBinomial K q.1.1 q.1.2 q.2.1 q.2.2
  ext z
  constructor
  · rintro ⟨⟨p, q⟩, rfl⟩
    induction p using ind with | h v hv =>
    induction q using ind with | h w hw =>
    rw [segre_mk, mk_mem_zeroLocus_iff hhom]
    intro idx
    rw [MvPolynomial.eval_segreBinomial]
    simp only [segreVec_apply]
    ring
  · intro hz
    induction z using ind with | h M hM =>
    rw [mk_mem_zeroLocus_iff hhom] at hz
    obtain ⟨⟨i₀, j₀⟩, hM₀⟩ := Function.ne_iff.mp hM
    refine ⟨(mk K (fun i ↦ M (i, j₀)) (Function.ne_iff.mpr ⟨i₀, hM₀⟩),
      mk K (fun j ↦ M (i₀, j)) (Function.ne_iff.mpr ⟨j₀, hM₀⟩)), ?_⟩
    rw [segre_mk, mk_eq_mk_iff']
    refine ⟨M (i₀, j₀), funext fun ⟨i, j⟩ ↦ ?_⟩
    have hbin := hz ((i, i₀), (j, j₀))
    rw [MvPolynomial.eval_segreBinomial, sub_eq_zero] at hbin
    simp only [Pi.smul_apply, smul_eq_mul, segreVec_apply]
    rw [← hbin, mul_comm (M (i, j))]

/-- Over any field `K` and arbitrary index types `σ, τ`, the image of `Projectivization.segre K`
coincides with the projective zero locus of `determinantalIdeal K σ τ (Fin 2)`. -/
theorem range_segre_eq_zeroLocus_determinantalIdeal :
    Set.range (segre K (σ := σ) (τ := τ)) =
      zeroLocus (Subtype.val : determinantalIdeal K σ τ (Fin 2) → MvPolynomial (σ × τ) K) := by
  rw [range_segre_eq_zeroLocus_segreBinomial]
  refine zeroLocus_eq_of_span_eq ?_
  rw [MvPolynomial.span_range_segreBinomial_eq_determinantalIdeal, Subtype.range_coe_subtype]
  exact (Ideal.span_eq (determinantalIdeal K σ τ (Fin 2))).symm

end DeterminantalZeroLocus

section SecantRank

private lemma matrix_rank_finset_sum_le {K σ τ ι : Type*} [Field K] [Finite τ]
    (s : Finset ι) (f : ι → Matrix σ τ K) :
    (∑ a ∈ s, f a).rank ≤ ∑ a ∈ s, (f a).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

private lemma matrix_rank_smul_le {K σ τ : Type*} [Field K] [Finite τ]
    (c : K) (A : Matrix σ τ K) : (c • A).rank ≤ A.rank := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [Matrix.rank_smul_of_mem_nonZeroDivisors A (mem_nonZeroDivisors_of_ne_zero hc)]

private lemma matrix_rank_segreVec_le_one {K σ τ : Type*} [Field K] [Finite τ]
    (v : σ → K) (w : τ → K) :
    (Matrix.of (Function.curry (segreVec K v w))).rank ≤ 1 :=
  (congrArg Matrix.rank (Matrix.ext fun _ _ ↦ rfl)).trans_le (Matrix.rank_vecMulVec_le v w)

private lemma matrix_rank_mk_eq {K σ τ : Type*} [Field K] [Finite τ]
    {M : σ × τ → K} (hM : M ≠ 0) :
    (Matrix.of (Function.curry (mk K M hM).rep)).rank =
      (Matrix.of (Function.curry M)).rank := by
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K M hM
  have hmat : Matrix.of (Function.curry (mk K M hM).rep) = (u : K) • Matrix.of (Function.curry M) :=
    Matrix.ext fun i j ↦ by simpa [Units.smul_def] using (congrFun hu (i, j)).symm
  rw [hmat, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero u.ne_zero)]

private lemma matrix_rank_rep_pos {K σ τ : Type*} [Field K] [Finite τ]
    (z : ℙ K (σ × τ → K)) :
    1 ≤ (Matrix.of (Function.curry z.rep)).rank := by
  classical
  have := Fintype.ofFinite τ
  let M : Matrix σ τ K := Matrix.of (Function.curry z.rep)
  obtain ⟨⟨i₀, j₀⟩, hij⟩ := Function.ne_iff.mp z.rep_ne_zero
  have hcol_ne : M.mulVecLin (Pi.single j₀ 1) ≠ 0 := fun h0 ↦ hij <| by
    have hi := congrFun h0 i₀
    rwa [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at hi
  have hnt : Nontrivial ↥(LinearMap.range M.mulVecLin) :=
    ⟨⟨0, ⟨M.mulVecLin (Pi.single j₀ 1), Pi.single j₀ 1, rfl⟩,
      fun h ↦ hcol_ne (congrArg Subtype.val h).symm⟩⟩
  change 1 ≤ M.rank
  rw [← M.finrank_range_mulVecLin]
  exact Module.finrank_pos

private lemma exists_finset_sum_rep_of_mem_iSup {K V : Type*} [DivisionRing K]
    [AddCommGroup V] [Module K V] (S : Finset (ℙ K V)) {u : V}
    (hu : u ∈ ⨆ p ∈ S, p.submodule) :
    ∃ c : ℙ K V → K, u = ∑ p ∈ S, c p • p.rep := by
  classical
  induction S using Finset.induction_on generalizing u with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hu
    exact ⟨0, by simp [hu]⟩
  | insert q T hqT ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hu
    obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := hu
    obtain ⟨cq, rfl⟩ := Submodule.mem_span_singleton.mp (q.submodule_eq ▸ hu₁)
    obtain ⟨cT, rfl⟩ := ih hu₂
    refine ⟨Function.update cT q cq, ?_⟩
    rw [Finset.sum_insert hqT, Function.update_self]
    exact congrArg (cq • q.rep + ·) (Finset.sum_congr rfl fun p hp ↦ by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hp hqT)])

variable {K σ τ : Type*} [Field K] [Finite τ]

/-- **Higher `k`-Secant Matrix-Rank Stratification of the Segre Variety.**
Over any field `K`, arbitrary row index type `σ`, and finite column index type `τ`, for every
`k : ℕ` and every point `z : ℙ K (σ × τ → K)`, `z` belongs to `secantLocus k (Set.range (segre K))`
if and only if `(Matrix.of (Function.curry z.rep)).rank ≤ k`. -/
theorem mem_secantLocus_range_segre_iff_rank_le (k : ℕ) (z : ℙ K (σ × τ → K)) :
    z ∈ secantLocus k (Set.range (segre K (σ := σ) (τ := τ))) ↔
      (Matrix.of (Function.curry z.rep)).rank ≤ k := by
  classical
  constructor
  · intro hz
    obtain ⟨S, hS, hcard, hle⟩ := mem_secantLocus_iff_submodule_le.mp hz
    obtain ⟨c, hc⟩ := exists_finset_sum_rep_of_mem_iSup S
      (hle (z.submodule_eq ▸ Submodule.mem_span_singleton_self z.rep))
    have hmat_eq : Matrix.of (Function.curry z.rep) =
        ∑ p ∈ S, c p • Matrix.of (Function.curry p.rep) :=
      Matrix.ext fun i j ↦ by
        rw [Matrix.of_apply, Function.curry_apply, hc, Matrix.sum_apply]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
          Matrix.of_apply, Function.curry_apply]
    have hp_rk : ∀ p ∈ S, (c p • Matrix.of (Function.curry p.rep)).rank ≤ 1 := by
      intro p hpS
      obtain ⟨⟨p₁, p₂⟩, hp_eq⟩ := hS hpS
      induction p₁ using ind with | h v hv =>
      induction p₂ using ind with | h w hw =>
      rw [segre_mk] at hp_eq
      exact (matrix_rank_smul_le _ _).trans
        ((hp_eq ▸ matrix_rank_mk_eq (segreVec_ne_zero hv hw)).trans_le
          (matrix_rank_segreVec_le_one v w))
    calc
      (Matrix.of (Function.curry z.rep)).rank
        ≤ ∑ p ∈ S, (c p • Matrix.of (Function.curry p.rep)).rank :=
          hmat_eq ▸ matrix_rank_finset_sum_le _ _
      _ ≤ ∑ _p ∈ S, 1 := Finset.sum_le_sum hp_rk
      _ = S.card := by simp
      _ ≤ k := hcard
  · intro hrk
    have := Fintype.ofFinite τ
    let M : Matrix σ τ K := Matrix.of (Function.curry z.rep)
    let U : Submodule K (σ → K) := LinearMap.range M.mulVecLin
    let r : ℕ := Module.finrank K U
    have hr_eq : r = M.rank := M.finrank_range_mulVecLin
    have hr_pos : 0 < r := hr_eq ▸ matrix_rank_rep_pos z
    let b : Module.Basis (Fin r) K U := Module.finBasis K U
    let v : Fin r → σ → K := fun s ↦ (b s : σ → K)
    have hv_ne : ∀ s : Fin r, v s ≠ 0 := fun s hv0 ↦ b.ne_zero s (Subtype.ext hv0)
    have hcol_mem : ∀ j : τ, (fun i : σ ↦ M i j) ∈ U :=
      fun j ↦ ⟨Pi.single j 1, funext fun i ↦ congrFun (Matrix.mulVec_single_one M j) i⟩
    let w : Fin r → τ → K := fun s j ↦ b.repr ⟨fun i ↦ M i j, hcol_mem j⟩ s
    have hM_sum : M = ∑ s : Fin r, Matrix.of (Function.curry (segreVec K (v s) (w s))) := by
      ext i j
      have hrepr := congrFun (congrArg Subtype.val (b.sum_repr ⟨fun i' ↦ M i' j, hcol_mem j⟩)) i
      rw [Submodule.coe_sum, Finset.sum_apply] at hrepr
      rw [Matrix.sum_apply]
      exact hrepr.symm.trans (Finset.sum_congr rfl fun s _ ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
          Function.curry_apply, segreVec_apply, v, w, mul_comm])
    have hw_ne : ∀ s : Fin r, w s ≠ 0 := by
      intro s hs0
      have h0 : Matrix.of (Function.curry (segreVec K (v s) (w s))) = 0 := by
        ext i j; simp [hs0]
      have hsub : M = ∑ t ∈ Finset.univ.erase s,
          Matrix.of (Function.curry (segreVec K (v t) (w t))) := by
        rw [hM_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s), h0, zero_add]
      have hrk_lt : M.rank < r := calc
        M.rank ≤ ∑ t ∈ Finset.univ.erase s,
            (Matrix.of (Function.curry (segreVec K (v t) (w t)))).rank :=
              hsub ▸ matrix_rank_finset_sum_le _ _
        _ ≤ ∑ _t ∈ Finset.univ.erase s, 1 :=
              Finset.sum_le_sum fun t _ ↦ matrix_rank_segreVec_le_one (v t) (w t)
        _ = r - 1 := by simp [Finset.card_erase_of_mem]
        _ < r := Nat.sub_lt hr_pos Nat.one_pos
      exact lt_irrefl M.rank (hr_eq ▸ hrk_lt)
    let pts : Fin r → ℙ K (σ × τ → K) :=
      fun s ↦ mk K (segreVec K (v s) (w s)) (segreVec_ne_zero (hv_ne s) (hw_ne s))
    let S : Finset (ℙ K (σ × τ → K)) := Finset.univ.image pts
    rw [mem_secantLocus_iff_submodule_le]
    refine ⟨S, ?_, Finset.card_image_le.trans ((Fintype.card_fin r).le.trans (hr_eq ▸ hrk)), ?_⟩
    · intro p hp
      rcases Finset.mem_image.mp hp with ⟨s, -, rfl⟩
      exact ⟨(mk K (v s) (hv_ne s), mk K (w s) (hw_ne s)), segre_mk K (hv_ne s) (hw_ne s)⟩
    · rw [z.submodule_eq, Submodule.span_singleton_le_iff_mem]
      have hz_sum : z.rep = ∑ s : Fin r, segreVec K (v s) (w s) := funext fun ⟨i, j⟩ ↦ by
        have hij := congrFun (congrFun hM_sum i) j
        rw [show M i j = z.rep (i, j) from rfl, Matrix.sum_apply] at hij
        rw [hij, Finset.sum_apply]; rfl
      rw [hz_sum]
      refine Submodule.sum_mem _ fun s _ ↦ ?_
      have hle_sup : (pts s).submodule ≤ ⨆ p ∈ S, p.submodule :=
        le_biSup (fun p ↦ p.submodule) (Finset.mem_image_of_mem pts (Finset.mem_univ s))
      exact hle_sup (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self _)

/-- A point `z : ℙ K (σ × τ → K)` belongs to `Set.range (segre K)` if and only if
`Matrix.of (Function.curry z.rep)` has rank `1`. -/
theorem mem_range_segre_iff_rank_eq_one (z : ℙ K (σ × τ → K)) :
    z ∈ Set.range (segre K (σ := σ) (τ := τ)) ↔
      (Matrix.of (Function.curry z.rep)).rank = 1 := by
  rw [← secantLocus_one (Set.range (segre K (σ := σ) (τ := τ))),
    mem_secantLocus_range_segre_iff_rank_le]
  have hpos := matrix_rank_rep_pos z
  omega

/-- A point `z : ℙ K (σ × τ → K)` belongs to `secantSet (Set.range (segre K))` if and only if
`Matrix.of (Function.curry z.rep)` has rank at most `2`. -/
theorem mem_secantSet_range_segre_iff_rank_le_two (z : ℙ K (σ × τ → K)) :
    z ∈ secantSet (Set.range (segre K (σ := σ) (τ := τ))) ↔
      (Matrix.of (Function.curry z.rep)).rank ≤ 2 := by
  rw [← secantLocus_two, mem_secantLocus_range_segre_iff_rank_le]

/-- Concrete separation witness in `ℙ ℚ (Fin 2 × Fin 2 → ℚ)`: the rank-`1` matrix `E_{0, 0}` lies on
`Set.range (segre ℚ)`, whereas the rank-`2` identity matrix `I_2` lies in
`secantSet (Set.range (segre ℚ))` outside `Set.range (segre ℚ)`. -/
theorem exists_mem_and_notMem_range_segre_rat :
    ∃ z₁ z₂ : ℙ ℚ (Fin 2 × Fin 2 → ℚ),
      z₁ ∈ Set.range (segre ℚ (σ := Fin 2) (τ := Fin 2)) ∧
      (Matrix.of (Function.curry z₁.rep)).rank = 1 ∧
      z₂ ∈ secantSet (Set.range (segre ℚ (σ := Fin 2) (τ := Fin 2))) ∧
      z₂ ∉ Set.range (segre ℚ (σ := Fin 2) (τ := Fin 2)) ∧
      (Matrix.of (Function.curry z₂.rep)).rank = 2 := by
  let M₁ : Fin 2 × Fin 2 → ℚ := fun p ↦ if p = (0, 0) then 1 else 0
  have hM₁ : M₁ ≠ 0 := Function.ne_iff.mpr ⟨(0, 0), by simp [M₁]⟩
  let z₁ : ℙ ℚ (Fin 2 × Fin 2 → ℚ) := mk ℚ M₁ hM₁
  have hv₀ : (![1, 0] : Fin 2 → ℚ) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  have hz₁_segre : z₁ = segre ℚ (mk ℚ ![1, 0] hv₀, mk ℚ ![1, 0] hv₀) := by
    rw [segre_mk, mk_eq_mk_iff']
    exact ⟨1, funext fun ⟨i, j⟩ ↦ by fin_cases i <;> fin_cases j <;> simp [M₁, segreVec_apply]⟩
  have hz₁_mem : z₁ ∈ Set.range (segre ℚ (σ := Fin 2) (τ := Fin 2)) :=
    ⟨(mk ℚ ![1, 0] hv₀, mk ℚ ![1, 0] hv₀), hz₁_segre.symm⟩
  let M₂ : Fin 2 × Fin 2 → ℚ := fun p ↦ if p.1 = p.2 then 1 else 0
  have hM₂ : M₂ ≠ 0 := Function.ne_iff.mpr ⟨(0, 0), by simp [M₂]⟩
  let z₂ : ℙ ℚ (Fin 2 × Fin 2 → ℚ) := mk ℚ M₂ hM₂
  have hmat₂ : Matrix.of (Function.curry M₂) = (1 : Matrix (Fin 2) (Fin 2) ℚ) :=
    Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl
  have hz₂_rk : (Matrix.of (Function.curry z₂.rep)).rank = 2 := by
    rw [matrix_rank_mk_eq hM₂, hmat₂, Matrix.rank_one, Fintype.card_fin]
  exact ⟨z₁, z₂, hz₁_mem, (mem_range_segre_iff_rank_eq_one z₁).mp hz₁_mem,
    (mem_secantSet_range_segre_iff_rank_le_two z₂).mpr hz₂_rk.le,
    by rw [mem_range_segre_iff_rank_eq_one, hz₂_rk]; decide, hz₂_rk⟩

end SecantRank

end Projectivization

/-! ### Part 3: Scheme-theoretic Segre closed immersion and determinantal isomorphism on `Proj` -/

section SchemeSegre

universe u

namespace MvPolynomial

variable (R σ τ : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  MvPolynomial.SegreSubalgebra.gradedAlgebraLeft

private lemma segreHom_mem_segreSubalgebra (p : MvPolynomial (σ × τ) R) :
    segreHom R σ τ p ∈ segreSubalgebra R σ τ :=
  range_segreHom (R := R) (σ := σ) (τ := τ) ▸ ⟨p, rfl⟩

private lemma segreHom_mem_weightedLeft {n : ℕ} {p : MvPolynomial (σ × τ) R}
    (hp : p ∈ homogeneousSubmodule (σ × τ) R n) :
    segreHom R σ τ p ∈
      weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)) n := by
  rw [mem_homogeneousSubmodule] at hp
  rw [← p.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ fun u hu ↦ ?_
  have hu_deg : u.degree = n := by
    rw [Finsupp.degree_eq_weight_one, ← Pi.one_def]
    exact hp (mem_support_iff.mp hu)
  rw [segreHom_monomial, mem_weightedHomogeneousSubmodule]
  refine isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← degLeft_apply_eq_weight, degLeft_linearCombination_segreExponent, hu_deg]

/-- Canonical surjective `ℕ`-graded `R`-algebra homomorphism from `MvPolynomial (σ × τ) R` onto
`segreSubalgebra R σ τ` equipped with its diagonal bidegree `ℕ`-grading. -/
noncomputable def segreGradedAlgHom :
    homogeneousSubmodule (σ × τ) R →ₐᵍ[R]
      (segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))) where
  toAlgHom := (segreHom R σ τ).codRestrict (segreSubalgebra R σ τ)
    (segreHom_mem_segreSubalgebra R σ τ)
  map_mem hp := Subalgebra.mem_grading_iff _ _ |>.mpr (segreHom_mem_weightedLeft R σ τ hp)

/-- Coercing `segreGradedAlgHom R σ τ p` back to `MvPolynomial (σ ⊕ τ) R` equals `segreHom`. -/
@[simp, grind =]
theorem coe_segreGradedAlgHom_apply (p : MvPolynomial (σ × τ) R) :
    (segreGradedAlgHom R σ τ p : MvPolynomial (σ ⊕ τ) R) = segreHom R σ τ p := by rfl

/-- `segreGradedAlgHom R σ τ` sends the variable `X (i, j)` to `SegreSubalgebra.gen i j`. -/
@[simp, grind =]
theorem segreGradedAlgHom_X (p : σ × τ) :
    segreGradedAlgHom R σ τ (X p) = SegreSubalgebra.gen p.1 p.2 :=
  Subtype.ext <| (coe_segreGradedAlgHom_apply R σ τ (X p)).trans
    ((segreHom_X p).trans (SegreSubalgebra.coe_gen p.1 p.2).symm)

/-- `segreGradedAlgHom R σ τ` is surjective onto `segreSubalgebra R σ τ`. -/
theorem segreGradedAlgHom_surjective :
    Function.Surjective (segreGradedAlgHom R σ τ) := by
  rintro ⟨a, ha⟩
  obtain ⟨p, rfl⟩ := range_segreHom (R := R) (σ := σ) (τ := τ) ▸ ha
  exact ⟨p, rfl⟩

/-- The kernel of `segreGradedAlgHom R σ τ` coincides with `determinantalIdeal R σ τ (Fin 2)`. -/
@[simp]
theorem ker_segreGradedAlgHom :
    RingHom.ker (segreGradedAlgHom R σ τ : MvPolynomial (σ × τ) R →+* segreSubalgebra R σ τ) =
      determinantalIdeal R σ τ (Fin 2) := by
  rw [← ker_segreHom_eq_determinantalIdeal]
  ext p
  rw [RingHom.mem_ker, RingHom.mem_ker, Subtype.ext_iff]
  exact coe_segreGradedAlgHom_apply R σ τ p ▸ Iff.rfl

/-- Surjective graded `R`-algebra quotient map onto `MvPolynomial (σ × τ) R` modulo
`determinantalIdeal R σ τ (Fin 2)`. -/
noncomputable def quotientDeterminantalMkGradedAlgHom :
    homogeneousSubmodule (σ × τ) R →ₐᵍ[R]
      (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading where
  toAlgHom := Ideal.Quotient.mkₐ R (determinantalIdeal R σ τ (Fin 2))
  map_mem hp := TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _ hp

/-- Evaluation of `quotientDeterminantalMkGradedAlgHom R σ τ` as the quotient map modulo
`determinantalIdeal R σ τ (Fin 2)`. -/
@[simp]
theorem quotientDeterminantalMkGradedAlgHom_apply (p : MvPolynomial (σ × τ) R) :
    quotientDeterminantalMkGradedAlgHom R σ τ p =
      Ideal.Quotient.mk (determinantalIdeal R σ τ (Fin 2)) p := by rfl

/-- `quotientDeterminantalMkGradedAlgHom R σ τ` is surjective. -/
theorem quotientDeterminantalMkGradedAlgHom_surjective :
    Function.Surjective (quotientDeterminantalMkGradedAlgHom R σ τ) :=
  Ideal.Quotient.mk_surjective

/-- Graded `R`-algebra homomorphism from the `2 × 2` determinantal quotient onto the diagonally
graded Segre subalgebra, lifting `SegreSubalgebra.quotientDeterminantalIdealAlgEquiv`. -/
noncomputable def quotientDeterminantalToSegreGradedAlgHom :
    (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading →ₐᵍ[R]
      (segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))) where
  toAlgHom := (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).toAlgHom
  map_mem := by
    intro n x hx
    obtain ⟨p, hp, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp hx
    rw [Subalgebra.mem_grading_iff]
    change (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ
      (Ideal.Quotient.mk (determinantalIdeal R σ τ (Fin 2)) p) : MvPolynomial (σ ⊕ τ) R) ∈ _
    rw [SegreSubalgebra.coe_quotientDeterminantalIdealAlgEquiv_mk]
    exact segreHom_mem_weightedLeft R σ τ hp

/-- Evaluation of `quotientDeterminantalToSegreGradedAlgHom R σ τ` as
`SegreSubalgebra.quotientDeterminantalIdealAlgEquiv`. -/
@[simp]
theorem quotientDeterminantalToSegreGradedAlgHom_apply
    (x : MvPolynomial (σ × τ) R ⧸ determinantalIdeal R σ τ (Fin 2)) :
    quotientDeterminantalToSegreGradedAlgHom R σ τ x =
      SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ x := by rfl

/-- Inverse graded `R`-algebra homomorphism from the diagonally graded Segre subalgebra to the
`2 × 2` determinantal quotient, lifting
`(SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm`. -/
noncomputable def segreToQuotientDeterminantalGradedAlgHom :
    (segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))) →ₐᵍ[R]
      (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading where
  toAlgHom := (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm.toAlgHom
  map_mem {d a} ha := by
    let Q := MvPolynomial (σ × τ) R ⧸ (segreDeterminantalHomogeneousIdeal R σ τ).toIdeal
    set x : Q := (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm a
    have hx : x = (DirectSum.decompose
        (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading x d : Q) :=
      (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).injective <| by
        change (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom x =
          (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom _
        rw [(quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom.map_directSumDecompose]
        have hgx : (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom x = a :=
          (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).apply_symm_apply a
        rw [hgx, DirectSum.decompose_of_mem_same _ ha]
    change x ∈ _; rw [hx]; exact SetLike.coe_mem _

/-- Evaluation of `segreToQuotientDeterminantalGradedAlgHom R σ τ` as the inverse of
`SegreSubalgebra.quotientDeterminantalIdealAlgEquiv`. -/
@[simp]
theorem segreToQuotientDeterminantalGradedAlgHom_apply (a : segreSubalgebra R σ τ) :
    segreToQuotientDeterminantalGradedAlgHom R σ τ a =
      (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm a := by rfl

/-- `segreToQuotientDeterminantalGradedAlgHom` is right-inverse to
`quotientDeterminantalToSegreGradedAlgHom`. -/
theorem rightInverse_segreToQuotientDeterminantal : Function.RightInverse
    (segreToQuotientDeterminantalGradedAlgHom R σ τ).toGradedRingHom
    (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom :=
  fun a ↦ (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).apply_symm_apply a

/-- `segreToQuotientDeterminantalGradedAlgHom` is left-inverse to
`quotientDeterminantalToSegreGradedAlgHom`. -/
theorem leftInverse_segreToQuotientDeterminantal : Function.LeftInverse
    (segreToQuotientDeterminantalGradedAlgHom R σ τ).toGradedRingHom
    (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom :=
  fun x ↦ (SegreSubalgebra.quotientDeterminantalIdealAlgEquiv R σ τ).symm_apply_apply x

end MvPolynomial

namespace AlgebraicGeometry.Proj

variable (R σ τ : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra
  MvPolynomial.SegreSubalgebra.gradedAlgebraLeft

private lemma iSup_basicOpen_X_prod_eq_top :
    (⨆ p : σ × τ, Proj.basicOpen (homogeneousSubmodule (σ × τ) R) (X p)) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' (homogeneousSubmodule (σ × τ) R)
    (fun p : σ × τ ↦ X p) (fun p ↦ ⟨1, isHomogeneous_X R p⟩) (Algebra.eq_top_iff.mpr fun f ↦ ?_)
  induction f using MvPolynomial.induction_on with
  | C r =>
    exact Subalgebra.algebraMap_mem _ (⟨C r, isHomogeneous_C (σ × τ) r⟩ :
      homogeneousSubmodule (σ × τ) R 0)
  | add _ _ hp hq => exact Subalgebra.add_mem _ hp hq
  | mul_X _ q hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨q, rfl⟩)

/-- **Scheme-theoretic Segre closed immersion**: the morphism of projective spectra
`Proj (S_Seg) ⟶ Proj (R[Z_{i, j}])` induced by `MvPolynomial.segreGradedAlgHom R σ τ`. -/
@[expose] noncomputable def segreClosedImmersion :
    Proj ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) ⟶
      Proj (homogeneousSubmodule (σ × τ) R) :=
  Proj.map (segreGradedAlgHom R σ τ).toGradedRingHom
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (segreGradedAlgHom_surjective R σ τ))

/-- Unfolding equation for `AlgebraicGeometry.Proj.segreClosedImmersion`. -/
theorem segreClosedImmersion_def :
    segreClosedImmersion R σ τ = Proj.map (segreGradedAlgHom R σ τ).toGradedRingHom
      (irrelevant_le_map_of_surjective _ (segreGradedAlgHom_surjective R σ τ)) := rfl

/-- `segreClosedImmersion R σ τ` is a closed immersion of schemes. -/
instance isClosedImmersion_segreClosedImmersion :
    IsClosedImmersion (segreClosedImmersion R σ τ) :=
  Proj.isClosedImmersion_map _ _ (segreGradedAlgHom_surjective R σ τ)

/-- `segreClosedImmersion R σ τ` commutes with structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem segreClosedImmersion_toSpecCoeff :
    segreClosedImmersion R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ × τ) R) =
      Proj.toSpecCoeff ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) :=
  Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext ((segreGradedAlgHom R σ τ).commutes r)

/-- The preimage of `D₊(X p)` under `segreClosedImmersion` is `D₊(SegreSubalgebra.gen p.1 p.2)`. -/
@[simp]
theorem segreClosedImmersion_preimage_basicOpen_X (p : σ × τ) :
    segreClosedImmersion R σ τ ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (σ × τ) R) (X p) =
      Proj.basicOpen
        ((segreSubalgebra R σ τ).grading
          (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ))))
        (SegreSubalgebra.gen p.1 p.2) :=
  (Proj.map_preimage_basicOpen _ _ (X p)).trans
    (congrArg (Proj.basicOpen _) (segreGradedAlgHom_X R σ τ p))

/-- Canonical twisting-sheaf pullback isomorphism `(segreClosedImmersion R σ τ)^* 𝒪(n) ≅ 𝒪(n)` on
`Proj` of the diagonally graded Segre subalgebra for every `n : ℤ`. -/
noncomputable def segrePullbackTwistingSheafIso (n : ℤ) :
    (Scheme.Modules.pullback (segreClosedImmersion R σ τ)).obj
        (Proj.twistingSheaf (homogeneousSubmodule (σ × τ) R) n) ≅
      Proj.twistingSheaf ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) n :=
  Proj.pullbackTwistingSheafIso
    (segreGradedAlgHom R σ τ).toGradedRingHom
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (segreGradedAlgHom_surjective R σ τ))
    (fun p : σ × τ ↦ X p) (fun p ↦ isHomogeneous_X R p)
    (iSup_basicOpen_X_prod_eq_top R σ τ) n

/-- The forward morphism of `segrePullbackTwistingSheafIso R σ τ n` equals
`Proj.pullbackTwistingSheafMap` for `segreGradedAlgHom R σ τ`. -/
@[simp]
theorem segrePullbackTwistingSheafIso_hom (n : ℤ) : (segrePullbackTwistingSheafIso R σ τ n).hom =
    Proj.pullbackTwistingSheafMap (segreGradedAlgHom R σ τ).toGradedRingHom
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _ (segreGradedAlgHom_surjective R σ τ)) n :=
  Proj.pullbackTwistingSheafIso_hom _ _ _ _ _ n

/-- Canonical closed immersion of the `2 × 2` determinantal projective subscheme
`Proj (R[Z_{i, j}] ⧸ I_2) ⟶ Proj (R[Z_{i, j}])`. -/
noncomputable def determinantalClosedImmersion :
    Proj (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading ⟶
      Proj (homogeneousSubmodule (σ × τ) R) :=
  Proj.map (quotientDeterminantalMkGradedAlgHom R σ τ).toGradedRingHom
    (HomogeneousIdeal.irrelevant_le_map_of_surjective _
      (quotientDeterminantalMkGradedAlgHom_surjective R σ τ))

/-- Unfolding equation for `AlgebraicGeometry.Proj.determinantalClosedImmersion`. -/
theorem determinantalClosedImmersion_def : determinantalClosedImmersion R σ τ =
    Proj.map (quotientDeterminantalMkGradedAlgHom R σ τ).toGradedRingHom
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (quotientDeterminantalMkGradedAlgHom_surjective R σ τ)) := by rfl

/-- `determinantalClosedImmersion R σ τ` is a closed immersion of schemes. -/
instance isClosedImmersion_determinantalClosedImmersion :
    IsClosedImmersion (determinantalClosedImmersion R σ τ) :=
  Proj.isClosedImmersion_map _ _ (quotientDeterminantalMkGradedAlgHom_surjective R σ τ)

/-- `determinantalClosedImmersion R σ τ` commutes with structure morphisms to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem determinantalClosedImmersion_toSpecCoeff :
    determinantalClosedImmersion R σ τ ≫ Proj.toSpecCoeff (homogeneousSubmodule (σ × τ) R) =
      Proj.toSpecCoeff (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading := by
  rw [determinantalClosedImmersion_def]
  exact Proj.map_toSpecCoeff _ _ _ fun r ↦ Subtype.ext
    ((quotientDeterminantalMkGradedAlgHom R σ τ).commutes r)

/-- **Scheme-theoretic Determinantal Presentation of the Segre Variety**: canonical isomorphism of
projective spectra `Proj (S_Seg) ≅ Proj (R[Z_{i, j}] ⧸ I_2)` over `Spec (.of R)`. -/
noncomputable def segreDeterminantalIso :
    Proj ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) ≅
      Proj (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading :=
  Proj.mapIso
    (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom
    (segreToQuotientDeterminantalGradedAlgHom R σ τ).toGradedRingHom
    (rightInverse_segreToQuotientDeterminantal R σ τ)
    (leftInverse_segreToQuotientDeterminantal R σ τ)

/-- Unfolding equation for `AlgebraicGeometry.Proj.segreDeterminantalIso`. -/
theorem segreDeterminantalIso_def : segreDeterminantalIso R σ τ = Proj.mapIso
    (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom
    (segreToQuotientDeterminantalGradedAlgHom R σ τ).toGradedRingHom
    (rightInverse_segreToQuotientDeterminantal R σ τ)
    (leftInverse_segreToQuotientDeterminantal R σ τ) := by rfl

/-- Forward morphism of `segreDeterminantalIso R σ τ`. -/
theorem segreDeterminantalIso_hom : (segreDeterminantalIso R σ τ).hom =
    Proj.map (quotientDeterminantalToSegreGradedAlgHom R σ τ).toGradedRingHom
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (rightInverse_segreToQuotientDeterminantal R σ τ).surjective) := by
  rw [segreDeterminantalIso_def, Proj.mapIso_hom]

/-- Inverse morphism of `segreDeterminantalIso R σ τ`. -/
theorem segreDeterminantalIso_inv : (segreDeterminantalIso R σ τ).inv =
    Proj.map (segreToQuotientDeterminantalGradedAlgHom R σ τ).toGradedRingHom
      (HomogeneousIdeal.irrelevant_le_map_of_surjective _
        (leftInverse_segreToQuotientDeterminantal R σ τ).surjective) := by
  rw [segreDeterminantalIso_def, Proj.mapIso_inv]

/-- `segreDeterminantalIso R σ τ` commutes with the canonical closed immersions into
`Proj (homogeneousSubmodule (σ × τ) R)`. -/
@[reassoc (attr := simp)]
theorem segreDeterminantalIso_hom_comp_determinantalClosedImmersion :
    (segreDeterminantalIso R σ τ).hom ≫ determinantalClosedImmersion R σ τ =
      segreClosedImmersion R σ τ := by
  rw [segreDeterminantalIso_hom, determinantalClosedImmersion_def, ← Proj.map_comp,
    segreClosedImmersion_def]
  refine Proj.map_congr (GradedRingHom.ext fun p ↦ Subtype.ext ?_) _ _
  change (quotientDeterminantalToSegreGradedAlgHom R σ τ
    (quotientDeterminantalMkGradedAlgHom R σ τ p) : MvPolynomial (σ ⊕ τ) R) =
    (segreGradedAlgHom R σ τ p : MvPolynomial (σ ⊕ τ) R)
  rw [quotientDeterminantalMkGradedAlgHom_apply, quotientDeterminantalToSegreGradedAlgHom_apply,
    SegreSubalgebra.coe_quotientDeterminantalIdealAlgEquiv_mk, coe_segreGradedAlgHom_apply]

/-- Inverse commutation of `segreDeterminantalIso R σ τ` with the closed immersions into
`Proj (homogeneousSubmodule (σ × τ) R)`. -/
@[reassoc (attr := simp)]
theorem segreDeterminantalIso_inv_comp_segreClosedImmersion :
    (segreDeterminantalIso R σ τ).inv ≫ segreClosedImmersion R σ τ =
      determinantalClosedImmersion R σ τ := by
  rw [Iso.inv_comp_eq, segreDeterminantalIso_hom_comp_determinantalClosedImmersion]

/-- `segreDeterminantalIso R σ τ` is an isomorphism of schemes over `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem segreDeterminantalIso_hom_toSpecCoeff :
    (segreDeterminantalIso R σ τ).hom ≫
        Proj.toSpecCoeff (segreDeterminantalHomogeneousIdeal R σ τ).quotientGrading =
      Proj.toSpecCoeff ((segreSubalgebra R σ τ).grading
        (weightedHomogeneousSubmodule R (Sum.elim (1 : σ → ℕ) (0 : τ → ℕ)))) := by
  rw [← determinantalClosedImmersion_toSpecCoeff,
    segreDeterminantalIso_hom_comp_determinantalClosedImmersion_assoc,
    segreClosedImmersion_toSpecCoeff]

end AlgebraicGeometry.Proj

end SchemeSegre
