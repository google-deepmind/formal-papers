module

public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import TauCeti.Analysis.PSeries

/-!
# Finite Unions of Riesz Sequences and Feichtinger Partitions

Definition and foundational API for families of vectors in an inner product space that decompose
into finitely many pairwise disjoint Riesz sequences (Feichtinger partitions), together with
base cases under standard Lean axioms (orthonormal families, Hilbert bases, and finite nonzero
Hilbert frames) and hypothesis-sharpness counterexamples on `ℓ²(ℕ, 𝕜)`.

## Main definitions

- `PaperLib.InnerProductSpace.IsFiniteUnionOfRieszSequences`: predicate stating that an indexed
  family admits a finite pairwise disjoint partition into Riesz sequences.

## Main results

- Partition API and invariances:
  `PaperLib.InnerProductSpace.isFiniteUnionOfRieszSequences_def`,
  `PaperLib.InnerProductSpace.isFiniteUnionOfRieszSequences_iff`,
  `PaperLib.InnerProductSpace.IsRieszSequence.mono`,
  `PaperLib.InnerProductSpace.IsRieszSequence.isFiniteUnionOfRieszSequences`,
  `PaperLib.InnerProductSpace.isFiniteUnionOfRieszSequences_iff_uniform_bounds`,
  `PaperLib.InnerProductSpace.isFiniteUnionOfRieszSequences_iff_nonempty_parts`,
  `PaperLib.InnerProductSpace.isFiniteUnionOfRieszSequences_comp_equiv_iff`,
  `PaperLib.InnerProductSpace.isFiniteUnionOfRieszSequences_map_linearIsometryEquiv_iff`.
- Base cases (under standard Lean axioms):
  `PaperLib.InnerProductSpace.Orthonormal.isFiniteUnionOfRieszSequences`,
  `PaperLib.InnerProductSpace.HilbertBasis.isFiniteUnionOfRieszSequences`,
  `PaperLib.InnerProductSpace.IsBesselFamily.norm_sq_le`,
  `PaperLib.InnerProductSpace.IsHilbertFrame.isFiniteUnionOfRieszSequences_of_finite`.
- Hypothesis-sharpness counterexamples on `lp (fun _ : ℕ ↦ 𝕜) 2`:
  `PaperLib.InnerProductSpace.not_isFiniteUnionOfRieszSequences_zero_cons_lp_two` and
  `PaperLib.InnerProductSpace.exists_hilbertFrame_forall_ne_zero_not_isFiniteUnionOfRieszSequences`

## References

- P. Casazza, O. Christensen, A. Lindner, R. Vershynin, *Frames and the Feichtinger conjecture*,
  Proc. Amer. Math. Soc. 133 (2005), no. 4, 1025–1033, DOI 10.1090/s0002-9939-04-07594-x.
- P. G. Casazza, J. C. Tremain, *The Kadison–Singer Problem in mathematics and engineering*,
  Proc. Natl. Acad. Sci. USA 103 (2006), no. 7, 2032–2039, DOI 10.1073/pnas.0507888103.
- A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison–Singer problem*, Ann. of Math. (2) 182 (2015), no. 1, 327–350,
  DOI 10.4007/annals.2015.182.1.8.
- P. R. Halmos, *A Hilbert Space Problem Book*, 2nd ed., Springer, 1982,
  DOI 10.1007/978-1-4684-9330-6.
- J. B. Conway, *A Course in Functional Analysis*, Springer, 1985,
  DOI 10.1007/978-1-4757-3828-5.
- T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces*, Springer, 2016,
  DOI 10.1007/978-3-319-48520-1.
* K. Mahesh Krishna, *Localized Bounded Below Approximate Schauder Frames are Finite Unions of
  Approximate Riesz Sequences*, arXiv:2301.03365 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal Function lp
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Finite unions of Riesz sequences: definition and invariance laws -/

section DefsAndAPI

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` over `𝕜` is a finite union of Riesz sequences if there exist
`N > 0` and a pairwise disjoint partition `Q : Fin N → Set ι` covering `Set.univ` such that each
restriction `fun i : Q j ↦ v i` is a Riesz sequence. -/
def IsFiniteUnionOfRieszSequences (v : ι → H) : Prop :=
  ∃ (N : ℕ) (Q : Fin N → Set ι), 0 < N ∧ Pairwise (Disjoint on Q) ∧
    (⋃ j, Q j) = Set.univ ∧ ∀ j, ∃ A B : ℝ, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A B

variable (𝕜) in
/-- Definitional equation for `PaperLib.InnerProductSpace.IsFiniteUnionOfRieszSequences`. -/
theorem isFiniteUnionOfRieszSequences_def (v : ι → H) :
    IsFiniteUnionOfRieszSequences 𝕜 v =
      (∃ (N : ℕ) (Q : Fin N → Set ι), 0 < N ∧ Pairwise (Disjoint on Q) ∧
        (⋃ j, Q j) = Set.univ ∧ ∀ j, ∃ A B : ℝ, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A B) := by
  rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsFiniteUnionOfRieszSequences`. -/
@[grind =] theorem isFiniteUnionOfRieszSequences_iff {v : ι → H} :
    IsFiniteUnionOfRieszSequences 𝕜 v ↔
      ∃ (N : ℕ) (Q : Fin N → Set ι), 0 < N ∧ Pairwise (Disjoint on Q) ∧
        (⋃ j, Q j) = Set.univ ∧ ∀ j, ∃ A B : ℝ, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A B := by
  rfl

/-- Monotonicity of Riesz sequence bounds `(A, B)`: shrinking `A' ≤ A` (with `0 < A'`) and
enlarging `B ≤ B'` preserves `IsRieszSequence`. -/
theorem IsRieszSequence.mono {v : ι → H} {A A' B B' : ℝ} (hr : IsRieszSequence 𝕜 v A B)
    (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') : IsRieszSequence 𝕜 v A' B' := by
  have hr' := isRieszSequence_iff.mp hr
  refine isRieszSequence_iff.mpr ⟨hA', hAA'.trans (hr'.2.1.trans hBB'), fun c ↦ ?_⟩
  have hnn : 0 ≤ ∑ i ∈ c.support, ‖c i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact ⟨(mul_le_mul_of_nonneg_right hAA' hnn).trans (hr'.2.2 c).1,
    (hr'.2.2 c).2.trans (mul_le_mul_of_nonneg_right hBB' hnn)⟩

/-- Every Riesz sequence is a finite union of Riesz sequences (using `N = 1`). -/
theorem IsRieszSequence.isFiniteUnionOfRieszSequences {v : ι → H} {A B : ℝ}
    (hr : IsRieszSequence 𝕜 v A B) : IsFiniteUnionOfRieszSequences 𝕜 v :=
  ⟨1, fun _ ↦ Set.univ, zero_lt_one, Subsingleton.pairwise, Set.iUnion_const _, fun _ ↦
    ⟨A, B, (isRieszSequence_comp_equiv_iff (Equiv.Set.univ ι)).mpr hr⟩⟩

/-- A family `v` is a finite union of Riesz sequences iff it admits a finite disjoint partition
covering `Set.univ` whose parts satisfy uniform Riesz bounds `A, B : ℝ`. -/
theorem isFiniteUnionOfRieszSequences_iff_uniform_bounds {v : ι → H} :
    IsFiniteUnionOfRieszSequences 𝕜 v ↔
      ∃ (N : ℕ) (Q : Fin N → Set ι) (A B : ℝ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
        (⋃ j, Q j) = Set.univ ∧ ∀ j, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A B := by
  refine ⟨fun ⟨N, Q, hN, hdisj, huniv, hparts⟩ ↦ ?_,
    fun ⟨N, Q, A, B, hN, hdisj, huniv, hparts⟩ ↦ ⟨N, Q, hN, hdisj, huniv, fun j ↦ ⟨A, B, hparts j⟩⟩⟩
  choose A_ B_ hAB using hparts
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  refine ⟨N, Q, Finset.univ.inf' hne A_, Finset.univ.sup' hne B_, hN, hdisj, huniv, fun j ↦ ?_⟩
  have hA_pos : 0 < Finset.univ.inf' hne A_ :=
    (Finset.lt_inf'_iff hne).mpr fun k _ ↦ (isRieszSequence_iff.mp (hAB k)).1
  exact IsRieszSequence.mono (hAB j) hA_pos (Finset.inf'_le A_ (Finset.mem_univ j))
    (Finset.le_sup' B_ (Finset.mem_univ j))

/-- When `ι` is nonempty, a finite union of Riesz sequences admits a finite partition into nonempty
pairwise disjoint parts covering `Set.univ`. -/
theorem isFiniteUnionOfRieszSequences_iff_nonempty_parts [Nonempty ι] {v : ι → H} :
    IsFiniteUnionOfRieszSequences 𝕜 v ↔
      ∃ (N : ℕ) (Q : Fin N → Set ι), 0 < N ∧ Pairwise (Disjoint on Q) ∧
        (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
        ∀ j, ∃ A B : ℝ, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A B := by
  classical
  refine ⟨fun ⟨N, Q, _, hdisj, huniv, hparts⟩ ↦ ?_,
    fun ⟨N, Q, hN, hdisj, huniv, _, hparts⟩ ↦ ⟨N, Q, hN, hdisj, huniv, hparts⟩⟩
  let S : Finset (Fin N) := Finset.univ.filter fun j ↦ (Q j).Nonempty
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hi₀ : i₀ ∈ ⋃ j, Q j := huniv ▸ Set.mem_univ i₀
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp hi₀
  have hS_ne : S.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨i₀, hj₀⟩⟩⟩
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  refine ⟨S.card, fun k ↦ Q (e k).val, hS_ne.card_pos, fun k₁ k₂ hne ↦ ?_, ?_,
    fun k ↦ (Finset.mem_filter.mp (e k).property).2, fun k ↦ hparts (e k).val⟩
  · exact hdisj fun hval ↦ hne (e.injective (Subtype.ext hval))
  · ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have hi : i ∈ ⋃ j, Q j := huniv ▸ Set.mem_univ i
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hj⟩⟩
    refine ⟨e.symm ⟨j, hjS⟩, ?_⟩
    simpa [e.apply_symm_apply] using hj

private lemma isFiniteUnionOfRieszSequences_comp_equiv_mp {α β : Type*} {w : β → H}
    (τ : α ≃ β) (hw : IsFiniteUnionOfRieszSequences 𝕜 w) :
    IsFiniteUnionOfRieszSequences 𝕜 (w ∘ τ) := by
  obtain ⟨N, Q, hN, hdisj, huniv, hparts⟩ := hw
  refine ⟨N, fun j ↦ τ ⁻¹' Q j, hN, fun j₁ j₂ hne ↦ (hdisj hne).preimage τ, ?_, fun j ↦ ?_⟩
  · rw [← Set.preimage_iUnion, huniv, Set.preimage_univ]
  · obtain ⟨A, B, hr⟩ := hparts j
    let e_j : (τ ⁻¹' Q j : Set α) ≃ Q j :=
      { toFun := fun i ↦ ⟨τ i.val, i.property⟩
        invFun := fun i ↦ ⟨τ.symm i.val, by simp⟩
        left_inv := fun i ↦ Subtype.ext (τ.symm_apply_apply i.val)
        right_inv := fun i ↦ Subtype.ext (τ.apply_symm_apply i.val) }
    exact ⟨A, B, (isRieszSequence_comp_equiv_iff e_j).mpr hr⟩

/-- Equivalence of `IsFiniteUnionOfRieszSequences` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isFiniteUnionOfRieszSequences_comp_equiv_iff {ι' : Type*} {v : ι → H} (σ : ι' ≃ ι) :
    IsFiniteUnionOfRieszSequences 𝕜 (v ∘ σ) ↔ IsFiniteUnionOfRieszSequences 𝕜 v :=
  ⟨fun hw ↦ by
    simpa [Function.comp_def, Equiv.apply_symm_apply] using
      isFiniteUnionOfRieszSequences_comp_equiv_mp σ.symm hw,
    isFiniteUnionOfRieszSequences_comp_equiv_mp σ⟩

/-- Invariance of `IsFiniteUnionOfRieszSequences` under a surjective linear isometry
`e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isFiniteUnionOfRieszSequences_map_linearIsometryEquiv_iff
    {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H'] {v : ι → H}
    (e : H ≃ₗᵢ[𝕜] H') :
    IsFiniteUnionOfRieszSequences 𝕜 (fun i ↦ e (v i)) ↔ IsFiniteUnionOfRieszSequences 𝕜 v := by
  simp only [isFiniteUnionOfRieszSequences_iff, isRieszSequence_map_linearIsometryEquiv_iff]

end DefsAndAPI

/-! ### Base cases (under standard Lean axioms) -/

section BaseCases

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Every orthonormal family in an inner product space is a finite union of Riesz sequences
(using `N = 1`). -/
theorem Orthonormal.isFiniteUnionOfRieszSequences {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsFiniteUnionOfRieszSequences 𝕜 v :=
  IsRieszSequence.isFiniteUnionOfRieszSequences hv.isRieszSequence

/-- Every `HilbertBasis` is a finite union of Riesz sequences. -/
theorem HilbertBasis.isFiniteUnionOfRieszSequences (b : HilbertBasis ι 𝕜 H) :
    IsFiniteUnionOfRieszSequences 𝕜 b :=
  Orthonormal.isFiniteUnionOfRieszSequences b.orthonormal

/-- Every vector in a `B`-Bessel family satisfies `‖v i‖ ^ 2 ≤ B`. -/
theorem IsBesselFamily.norm_sq_le {v : ι → H} {B : ℝ} (hv : IsBesselFamily 𝕜 v B) (i : ι) :
    ‖v i‖ ^ 2 ≤ B := by
  by_cases hvi : v i = 0
  · simpa [hvi] using hv.nonneg
  have hpos : 0 < ‖v i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hvi)
  have hsingle : ‖⟪v i, v i⟫_𝕜‖ ^ 2 ≤ ∑' j, ‖⟪v j, v i⟫_𝕜‖ ^ 2 :=
    (hv.summable (v i)).le_tsum i fun j _ ↦ sq_nonneg _
  have hsq : ‖v i‖ ^ 2 * ‖v i‖ ^ 2 ≤ ‖v i‖ ^ 2 * B := by
    calc ‖v i‖ ^ 2 * ‖v i‖ ^ 2 = ‖⟪v i, v i⟫_𝕜‖ ^ 2 := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg _)]
          ring
      _ ≤ ∑' j, ‖⟪v j, v i⟫_𝕜‖ ^ 2 := hsingle
      _ ≤ B * ‖v i‖ ^ 2 := hv.tsum_le (v i)
      _ = ‖v i‖ ^ 2 * B := mul_comm _ _
  exact le_of_mul_le_mul_left hsq hpos

/-- Every finite Hilbert frame consisting of nonzero vectors is a finite union of Riesz sequences
(partitioned into singletons). -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences_of_finite [Finite ι]
    {v : ι → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) (hv : ∀ i, v i ≠ 0) :
    IsFiniteUnionOfRieszSequences 𝕜 v := by
  classical
  have hf' := isHilbertFrame_iff.mp hf
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · refine ⟨1, fun _ ↦ ∅, zero_lt_one, Subsingleton.pairwise, ?_, fun _ ↦ ⟨A, B, ?_⟩⟩
    · ext i; exact (hEmpty.false i).elim
    · refine isRieszSequence_iff_finset.mpr ⟨hf'.1, hf'.2.1, fun s c ↦ ?_⟩
      have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ hEmpty.false x.val
      simp [hs]
  · obtain ⟨N, ⟨e₀⟩⟩ := Finite.exists_equiv_fin ι
    let e : Fin N ≃ ι := e₀.symm
    obtain ⟨i₀⟩ := hNonempty
    have hN : 0 < N := Fin.pos_iff_nonempty.mpr ⟨e.symm i₀⟩
    refine ⟨N, fun j ↦ {e j}, hN, fun j₁ j₂ hne ↦ ?_, ?_, fun j ↦ ?_⟩
    · exact Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦
        hne (e.injective ((Set.mem_singleton_iff.mp hx1).symm.trans (Set.mem_singleton_iff.mp hx2)))
    · ext i
      simp only [Set.mem_iUnion, Set.mem_singleton_iff, Set.mem_univ, iff_true]
      exact ⟨e.symm i, (e.apply_symm_apply i).symm⟩
    · refine ⟨‖v (e j)‖ ^ 2, B, isRieszSequence_iff_finset.mpr
        ⟨sq_pos_of_pos (norm_pos_iff.mpr (hv (e j))),
          IsBesselFamily.norm_sq_le hf.isBesselFamily (e j), fun s c ↦ ?_⟩⟩
      let pt : ({e j} : Set ι) := ⟨e j, rfl⟩
      have hsub : ∀ x y : ({e j} : Set ι), x = y := fun x y ↦
        Subtype.ext ((Set.mem_singleton_iff.mp x.property).trans
            (Set.mem_singleton_iff.mp y.property).symm)
      by_cases hpt : pt ∈ s
      · have hs : s = {pt} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hpt, fun x _ ↦ hsub x pt⟩
        have hnorm : ‖c pt • v (e j)‖ ^ 2 = ‖v (e j)‖ ^ 2 * ‖c pt‖ ^ 2 := by
          rw [norm_smul, mul_pow, mul_comm]
        rw [hs, Finset.sum_singleton, Finset.sum_singleton, hnorm]
        exact ⟨le_rfl, mul_le_mul_of_nonneg_right
          (IsBesselFamily.norm_sq_le hf.isBesselFamily (e j)) (sq_nonneg _)⟩
      · have hs : s = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ hpt (hsub x pt ▸ hx)
        simp [hs]

end BaseCases

/-! ### Hypothesis-sharpness counterexamples on `ℓ²(ℕ, 𝕜)` -/

section SharpnessCounterexamples

private lemma lp_two_summable_norm_sq {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)

private lemma lp_two_tsum_norm_sq {𝕜 : Type*} [RCLike 𝕜] (x : lp (fun _ : ℕ ↦ 𝕜) 2) :
    ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
  rw [h2] at hn
  simpa [Real.rpow_two] using hn.symm

/-- Prepending `0` to the canonical orthonormal basis `(lp.single 2 n 1)` of `ℓ²(ℕ, 𝕜)` gives a
Parseval Hilbert frame (`IsParsevalFrame`) with `⨅ n, ‖v n‖ = 0` that is not a finite union of
Riesz sequences (since `0` cannot belong to any linearly independent Riesz sequence). -/
theorem not_isFiniteUnionOfRieszSequences_zero_cons_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    IsParsevalFrame 𝕜 (fun n : ℕ ↦
      match n with | 0 => (0 : lp (fun _ : ℕ ↦ 𝕜) 2) | k + 1 => lp.single 2 k 1) ∧
    (⨅ n : ℕ, ‖(match n with
      | 0 => (0 : lp (fun _ : ℕ ↦ 𝕜) 2) | k + 1 => lp.single 2 k 1)‖) = 0 ∧
    ¬ IsFiniteUnionOfRieszSequences 𝕜 (fun n : ℕ ↦
      match n with | 0 => (0 : lp (fun _ : ℕ ↦ 𝕜) 2) | k + 1 => lp.single 2 k 1) := by
  let v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ match n with | 0 => 0 | k + 1 => lp.single 2 k 1
  refine ⟨?_, ?_, ?_⟩
  · refine isParsevalFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩)
    have hsucc : (fun k : ℕ ↦ ‖⟪v (k + 1), x⟫_𝕜‖ ^ 2) = fun k : ℕ ↦ ‖x k‖ ^ 2 := by
      ext k
      simp [v, lp.inner_single_left]
    have hsum : Summable (fun n : ℕ ↦ ‖⟪v n, x⟫_𝕜‖ ^ 2) :=
      (summable_nat_add_iff 1).mp (hsucc ▸ lp_two_summable_norm_sq x)
    have htsum : (∑' n : ℕ, ‖⟪v n, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := by
      rw [hsum.tsum_eq_zero_add, hsucc, lp_two_tsum_norm_sq x]
      simp [v]
    exact ⟨hsum, by change 1 * ‖x‖ ^ 2 ≤ ∑' n, ‖⟪v n, x⟫_𝕜‖ ^ 2; rw [htsum, one_mul],
      by change (∑' n, ‖⟪v n, x⟫_𝕜‖ ^ 2) ≤ 1 * ‖x‖ ^ 2; rw [htsum, one_mul]⟩
  · have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖v n‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    exact le_antisymm ((ciInf_le hbdd 0).trans_eq (by simp [v])) (le_ciInf fun _ ↦ norm_nonneg _)
  · rintro ⟨N, Q, _, _, huniv, hparts⟩
    have h0 : (0 : ℕ) ∈ ⋃ j, Q j := huniv ▸ Set.mem_univ 0
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h0
    obtain ⟨A, B, hr⟩ := hparts j
    exact hr.linearIndependent.ne_zero ⟨0, hj⟩ (by rfl)

private noncomputable def feichtingerSharpSeq (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    lp (fun _ : ℕ ↦ 𝕜) 2 :=
  if n % 2 = 0 then (((((n / 2 : ℕ) : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • lp.single 2 0 1
  else lp.single 2 (n / 2) 1

private lemma feichtingerSharpSeq_two_mul (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    feichtingerSharpSeq 𝕜 (2 * k) = ((((k : ℝ) + 1)⁻¹ : ℝ) : 𝕜) • lp.single 2 0 1 := by
  simp [feichtingerSharpSeq, Nat.mul_mod_right, Nat.mul_div_right k two_pos]

private lemma feichtingerSharpSeq_two_mul_add_one (𝕜 : Type*) [RCLike 𝕜] (k : ℕ) :
    feichtingerSharpSeq 𝕜 (2 * k + 1) = lp.single 2 k 1 := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [feichtingerSharpSeq, hdiv]

/-- There exists a `(1, 3)`-Hilbert frame `v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2` with `∀ n, v n ≠ 0` and
`⨅ n, ‖v n‖ = 0` that is not a finite union of Riesz sequences (witnessing that `[Finite ι]` in
`PaperLib.InnerProductSpace.IsHilbertFrame.isFiniteUnionOfRieszSequences_of_finite` cannot be
dropped, and that pointwise `∀ n, v n ≠ 0` cannot replace uniform `0 < ⨅ n, ‖v n‖`). -/
theorem exists_hilbertFrame_forall_ne_zero_not_isFiniteUnionOfRieszSequences
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2,
      IsHilbertFrame 𝕜 v 1 3 ∧ (∀ n, v n ≠ 0) ∧ (⨅ n, ‖v n‖) = 0 ∧
        ¬ IsFiniteUnionOfRieszSequences 𝕜 v := by
  let v := feichtingerSharpSeq 𝕜
  have hnorm_even : ∀ k : ℕ, ‖v (2 * k)‖ = ((k : ℝ) + 1)⁻¹ := fun k ↦ by
    rw [show v (2 * k) = feichtingerSharpSeq 𝕜 (2 * k) from rfl, feichtingerSharpSeq_two_mul,
      norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, RCLike.norm_ofReal,
      abs_of_pos (by positivity)]
  have hnorm_odd : ∀ k : ℕ, ‖v (2 * k + 1)‖ = 1 := fun k ↦ by
    rw [show v (2 * k + 1) = feichtingerSharpSeq 𝕜 (2 * k + 1) from rfl,
      feichtingerSharpSeq_two_mul_add_one, lp.norm_single (by norm_num), norm_one]
  refine ⟨v, isHilbertFrame_iff.mpr ⟨zero_lt_one, by norm_num, fun x ↦ ?_⟩, ?_, ?_, ?_⟩
  · have h_even_eq : ∀ k : ℕ, ‖⟪v (2 * k), x⟫_𝕜‖ ^ 2 = ((k : ℝ) + 1)⁻¹ ^ 2 * ‖x 0‖ ^ 2 := by
      intro k
      have hinner : ⟪v (2 * k), x⟫_𝕜 = ((((k : ℝ) + 1)⁻¹ : ℝ) : 𝕜) * x 0 := by
        rw [show v (2 * k) = feichtingerSharpSeq 𝕜 (2 * k) from rfl, feichtingerSharpSeq_two_mul,
          inner_smul_left, RCLike.conj_ofReal, lp.inner_single_left]
        simp
      rw [hinner, norm_mul, RCLike.norm_ofReal, abs_of_pos (by positivity), mul_pow]
    have h_odd_eq : ∀ k : ℕ, ‖⟪v (2 * k + 1), x⟫_𝕜‖ ^ 2 = ‖x k‖ ^ 2 := fun k ↦ by
      rw [show v (2 * k + 1) = feichtingerSharpSeq 𝕜 (2 * k + 1) from rfl,
        feichtingerSharpSeq_two_mul_add_one, lp.inner_single_left]
      simp
    have hp_nat : Summable (fun m : ℕ ↦ (m : ℝ) ^ (-(2 : ℝ))) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hp_shift : Summable (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2) := by
      have hshift : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) =
          fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ ^ 2 := by
        ext k
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
      exact hshift ▸ ((summable_nat_add_iff 1).mpr hp_nat)
    have hsum_even : Summable (fun k : ℕ ↦ ‖⟪v (2 * k), x⟫_𝕜‖ ^ 2) := by
      simp_rw [h_even_eq]
      exact hp_shift.mul_right (‖x 0‖ ^ 2)
    have hsum_odd : Summable (fun k : ℕ ↦ ‖⟪v (2 * k + 1), x⟫_𝕜‖ ^ 2) := by
      simp_rw [h_odd_eq]
      exact lp_two_summable_norm_sq x
    have hsum : Summable (fun n : ℕ ↦ ‖⟪v n, x⟫_𝕜‖ ^ 2) :=
      hsum_even.even_add_odd hsum_odd
    have htsum_split : (∑' n : ℕ, ‖⟪v n, x⟫_𝕜‖ ^ 2) =
        (∑' k : ℕ, ‖⟪v (2 * k), x⟫_𝕜‖ ^ 2) + (∑' k : ℕ, ‖⟪v (2 * k + 1), x⟫_𝕜‖ ^ 2) :=
      (tsum_even_add_odd hsum_even hsum_odd).symm
    have htsum_odd : (∑' k : ℕ, ‖⟪v (2 * k + 1), x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := by
      simp_rw [h_odd_eq]
      exact lp_two_tsum_norm_sq x
    have hp_le_two : (∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2) ≤ 2 := by
      have hzero := hp_nat.tsum_eq_zero_add
      rw [Nat.cast_zero, Real.zero_rpow (by norm_num), zero_add] at hzero
      have hterm : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(2 : ℝ))) =
          ∑' k : ℕ, ((k : ℝ) + 1)⁻¹ ^ 2 := by
        refine tsum_congr fun k ↦ ?_
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
      have htau := TauCeti.tsum_nat_rpow_neg_le_two (t := 2) le_rfl
      linarith
    have hx0_le : ‖x 0‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [← lp_two_tsum_norm_sq x]
      exact (lp_two_summable_norm_sq x).le_tsum 0 fun _ _ ↦ sq_nonneg _
    have htsum_even_le : (∑' k : ℕ, ‖⟪v (2 * k), x⟫_𝕜‖ ^ 2) ≤ 2 * ‖x‖ ^ 2 := by
      simp_rw [h_even_eq]
      rw [tsum_mul_right]
      exact mul_le_mul hp_le_two hx0_le (sq_nonneg _) (by norm_num)
    refine ⟨hsum, ?_, ?_⟩
    · have heven_nn : 0 ≤ ∑' k : ℕ, ‖⟪v (2 * k), x⟫_𝕜‖ ^ 2 := tsum_nonneg fun _ ↦ sq_nonneg _
      linarith
    · linarith
  · intro n
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · exact norm_pos_iff.mp (by rw [hnorm_even k]; positivity)
    · exact norm_pos_iff.mp (by rw [hnorm_odd k]; norm_num)
  · have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖v n‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (le_ciInf fun _ ↦ norm_nonneg _)
    obtain ⟨k, hk⟩ := exists_nat_gt (⨅ n, ‖v n‖)⁻¹
    have hle : (⨅ n, ‖v n‖) ≤ ((k : ℝ) + 1)⁻¹ := (ciInf_le hbdd (2 * k)).trans_eq (hnorm_even k)
    have hlt : ((k : ℝ) + 1)⁻¹ < ⨅ n, ‖v n‖ :=
      (inv_lt_comm₀ (by positivity) hpos).mpr (hk.trans (lt_add_one (k : ℝ)))
    linarith
  · rintro ⟨N, Q, _, _, huniv, hparts⟩
    have hmem : ∀ k : ℕ, ∃ j : Fin N, 2 * k ∈ Q j := fun k ↦
      Set.mem_iUnion.mp (huniv ▸ Set.mem_univ (2 * k))
    let f : ℕ → Fin N := fun k ↦ Classical.choose (hmem k)
    obtain ⟨k₁, k₂, hne, hfeq⟩ := Finite.exists_ne_map_eq_of_infinite f
    set j : Fin N := f k₁
    have hk₁ : 2 * k₁ ∈ Q j := Classical.choose_spec (hmem k₁)
    have hk₂ : 2 * k₂ ∈ Q j := hfeq ▸ Classical.choose_spec (hmem k₂)
    obtain ⟨A, B, hr⟩ := hparts j
    let i₁ : Q j := ⟨2 * k₁, hk₁⟩
    let i₂ : Q j := ⟨2 * k₂, hk₂⟩
    have hi_ne : i₁ ≠ i₂ := fun heq ↦
      hne (Nat.mul_left_cancel two_pos (congrArg Subtype.val heq))
    let a₁ : 𝕜 := ((((k₁ : ℝ) + 1)⁻¹ : ℝ) : 𝕜)
    let a₂ : 𝕜 := ((((k₂ : ℝ) + 1)⁻¹ : ℝ) : 𝕜)
    let c : Q j → 𝕜 := fun i ↦ if i = i₁ then a₂ else -a₁
    have hsum_vec : ∑ i ∈ ({i₁, i₂} : Finset (Q j)), c i • v i = 0 := by
      rw [Finset.sum_pair hi_ne]
      simp only [c, ↓reduceIte, hi_ne.symm]
      have hv₁ : v i₁ = a₁ • lp.single 2 0 (1 : 𝕜) := feichtingerSharpSeq_two_mul 𝕜 k₁
      have hv₂ : v i₂ = a₂ • lp.single 2 0 (1 : 𝕜) := feichtingerSharpSeq_two_mul 𝕜 k₂
      rw [hv₁, hv₂, smul_smul, smul_smul, ← add_smul]
      have hzero : a₂ * a₁ + -a₁ * a₂ = 0 := by ring
      rw [hzero, zero_smul]
    have hbound := hr.le_norm_sum_sq {i₁, i₂} c
    rw [hsum_vec, norm_zero, sq, mul_zero, Finset.sum_pair hi_ne] at hbound
    simp only [c, ↓reduceIte, hi_ne.symm, norm_neg] at hbound
    have ha₂ : 0 < ‖a₂‖ ^ 2 := by
      rw [RCLike.norm_ofReal, abs_of_pos (by positivity)]
      positivity
    nlinarith [(isRieszSequence_iff.mp hr).1, sq_nonneg ‖a₁‖]

end SharpnessCounterexamples

end PaperLib.InnerProductSpace
