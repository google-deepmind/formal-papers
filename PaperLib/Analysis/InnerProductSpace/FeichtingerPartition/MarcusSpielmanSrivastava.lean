module

public import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.Basic

import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.HermitianIsotropicPartition
import PaperLib.Analysis.SchauderFrame.Unconditional

/-!
# Marcus–Spielman–Srivastava Feichtinger Theorem

Unconditional formalization (under standard Lean axioms) of the Marcus–Spielman–Srivastava
resolution of the Feichtinger partition problem for Hilbert frames with uniformly bounded-below
vector norms, together with Tychonoff compactness lifting from finite subfamilies, uniform-bound,
nonempty-part, countable-index, tight-frame, Parseval-frame, and canonical dual-frame
specializations, as well as concrete base-case and hypothesis-sharpness witnesses on `ℓ²(ℕ, 𝕜)`.

## Main results

* Main theorem and compactness lifting (`PaperLib.InnerProductSpace`):
  `marcusSpielmanSrivastava_feichtinger`,
  `exists_riesz_partition_of_finset_partitions`.
* Interfaces and specializations (`PaperLib.InnerProductSpace`):
  `IsHilbertFrame.isFiniteUnionOfRieszSequences`,
  `IsHilbertFrame.isFiniteUnionOfRieszSequences_of_exists_pos_le`,
  `IsHilbertFrame.isFiniteUnionOfRieszSequences_uniform_bounds`,
  `IsHilbertFrame.isFiniteUnionOfRieszSequences_uniform_bounds_of_exists_pos_le`,
  `IsHilbertFrame.isFiniteUnionOfRieszSequences_nonempty_parts`,
  `IsHilbertFrame.isFiniteUnionOfRieszSequences_pnat`,
  `IsHilbertFrame.isFiniteUnionOfRieszSequences_nat`,
  `IsTightFrame.isFiniteUnionOfRieszSequences`,
  `IsParsevalFrame.isFiniteUnionOfRieszSequences`,
  `IsHilbertFrame.dualFamily_isFiniteUnionOfRieszSequences`.
* Base cases and sharpness results (`PaperLib.InnerProductSpace`):
  `IsHilbertFrame.pos_iInf_norm_dualFamily`,
  `hilbertBasis_nat_isFiniteUnionOfRieszSequences`,
  `IsRieszBasis.isFiniteUnionOfRieszSequences_and_pos_iInf_norm`,
  `isFiniteUnionOfRieszSequences_double_lp_two`,
  `not_isFiniteUnionOfRieszSequences_zero_cons_lp_two_sharpness`,
  `not_forall_ne_zero_isFiniteUnionOfRieszSequences_sharpness`,
  `exists_hilbertFrame_pnat_forall_ne_zero_not_isFiniteUnionOfRieszSequences`,
  `not_isFiniteUnionOfRieszSequences_unbounded_orthogonal_lp_two`.

## References

* A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing families II: Mixed characteristic
  polynomials and the Kadison–Singer problem*, Ann. of Math. (2) **182** (2015), no. 1, 327–350,
  doi:10.4007/annals.2015.182.1.8.
* R. V. Kadison and I. M. Singer, *Extensions of pure states*, Amer. J. Math. **81** (1959),
  no. 2, 383–400, doi:10.2307/2372748.
* N. Weaver, *The Kadison–Singer problem in discrepancy theory*, Discrete Math. **278** (2004),
  no. 1–3, 227–239, doi:10.1016/s0012-365x(03)00253-x.
* P. G. Casazza and J. C. Tremain, *The Kadison–Singer problem in mathematics and engineering*,
  Proc. Natl. Acad. Sci. USA **103** (2006), no. 7, 2032–2039, doi:10.1073/pnas.0507888103.
* K. Mahesh Krishna, *Localized Bounded Below Approximate Schauder Frames are Finite Unions of
  Approximate Riesz Sequences*, arXiv:2301.03365 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal lp Function Matrix MatrixOrder ComplexOrder
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Tychonoff compactness and finite Bessel Gram-complement partitioning -/

section BesselPartitionAndCompactness

/-- **Tychonoff Compactness Extension from Finite Subfamilies**: if there exist `N > 0` and Riesz
bounds `0 < α ≤ β` such that every finite subset `J : Finset ι` admits an `N`-coloring whose color
classes satisfy the `(α, β)`-Riesz inequalities on `J`, then the full family `v : ι → H` is a
finite union of Riesz sequences. -/
theorem exists_riesz_partition_of_finset_partitions {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {v : ι → H} {N : ℕ} {α β : ℝ}
    (hN : 0 < N) (hα : 0 < α) (hαβ : α ≤ β)
    (hfin : ∀ J : Finset ι, ∃ partJ : J → Fin N,
      ∀ (a : Fin N) (s : Finset ι) (hs : s ⊆ J),
        (∀ i (hi : i ∈ s), partJ ⟨i, hs hi⟩ = a) → ∀ c : ι → 𝕜,
          α * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 ∧
            ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ β * (∑ i ∈ s, ‖c i‖ ^ 2)) :
    IsFiniteUnionOfRieszSequences 𝕜 v := by
  classical
  let C (J : Finset ι) : Set (ι → Fin N) :=
    {π | ∀ (a : Fin N) (s : Finset ι), s ⊆ J → (∀ i ∈ s, π i = a) → ∀ c : ι → 𝕜,
      α * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 ∧
        ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ β * (∑ i ∈ s, ‖c i‖ ^ 2)}
  have hC_anti {J₁ J₂ : Finset ι} (hJ : J₁ ⊆ J₂) : C J₂ ⊆ C J₁ :=
    fun π hπ a s hs hpa c ↦ hπ a s (hs.trans hJ) hpa c
  have hC_dir : Directed (· ⊇ ·) C := fun J₁ J₂ ↦
    ⟨J₁ ∪ J₂, hC_anti Finset.subset_union_left, hC_anti Finset.subset_union_right⟩
  have hC_ne (J : Finset ι) : (C J).Nonempty := by
    obtain ⟨partJ, hpartJ⟩ := hfin J
    let a₀ : Fin N := ⟨0, hN⟩
    refine ⟨fun i ↦ if hi : i ∈ J then partJ ⟨i, hi⟩ else a₀, fun a s hs hpa c ↦
      hpartJ a s hs (fun i hi ↦ ?_) c⟩
    have hpi := hpa i hi
    simpa [hs hi] using hpi
  have hC_closed (J : Finset ι) : IsClosed (C J) := by
    let resJ : (ι → Fin N) → (J → Fin N) := fun π x ↦ π x.val
    let G : Set (J → Fin N) :=
      {π₀ | ∀ (a : Fin N) (s : Finset ι) (hs : s ⊆ J),
        (∀ i (hi : i ∈ s), π₀ ⟨i, hs hi⟩ = a) → ∀ c : ι → 𝕜,
          α * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • v i‖ ^ 2 ∧
            ‖∑ i ∈ s, c i • v i‖ ^ 2 ≤ β * (∑ i ∈ s, ‖c i‖ ^ 2)}
    have heq : C J = resJ ⁻¹' G := by ext π; rfl
    rw [heq]
    exact (isClosed_discrete G).preimage (continuous_pi fun x ↦ continuous_apply x.val)
  obtain ⟨π₀, hπ₀⟩ := Set.nonempty_iInter.mp
    (IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C hC_dir hC_ne
      (fun J ↦ (hC_closed J).isCompact) hC_closed)
  let Q : Fin N → Set ι := fun a ↦ {i : ι | π₀ i = a}
  refine isFiniteUnionOfRieszSequences_iff.mpr
    ⟨N, Q, hN, fun a₁ a₂ hne ↦ Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ hne (hi₁.symm.trans hi₂),
      ?_, fun a ↦ ⟨α, β, isRieszSequence_iff_finset.mpr ⟨hα, hαβ, fun s c ↦ ?_⟩⟩⟩
  · ext i
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Q, Set.mem_ofPred_eq]
    exact ⟨π₀ i, rfl⟩
  · let emb : Q a ↪ ι := Function.Embedding.subtype _
    let s' : Finset ι := s.map emb
    let c' : ι → 𝕜 := fun i ↦ if hi : i ∈ Q a then c ⟨i, hi⟩ else 0
    have hs'_part (i : ι) (hi : i ∈ s') : π₀ i = a := by
      rcases Finset.mem_map.mp hi with ⟨x, -, rfl⟩
      exact x.property
    have hbounds := hπ₀ s' a s' Finset.Subset.rfl hs'_part c'
    have hsum_c : ∑ i ∈ s', ‖c' i‖ ^ 2 = ∑ x ∈ s, ‖c x‖ ^ 2 := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [c', emb, x.property]
    have hsum_v : ∑ i ∈ s', c' i • v i = ∑ x ∈ s, c x • v x.val := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [c', emb, x.property]
    rwa [hsum_c, hsum_v] at hbounds

private noncomputable def rclikeToComplex {𝕜 : Type*} [RCLike 𝕜] : 𝕜 →+* ℂ where
  toFun z := ⟨RCLike.re z, RCLike.im z⟩
  map_zero' := by apply Complex.ext <;> simp
  map_one' := by apply Complex.ext <;> simp
  map_add' z w := by apply Complex.ext <;> simp
  map_mul' z w := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, RCLike.mul_re, RCLike.mul_im]

private lemma rclikeToComplex_re {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (rclikeToComplex z).re = RCLike.re z := rfl

private lemma rclikeToComplex_im {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    (rclikeToComplex z).im = RCLike.im z := rfl

private lemma rclikeToComplex_star {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    rclikeToComplex (star z) = star (rclikeToComplex z) := by
  apply Complex.ext <;>
    simp [rclikeToComplex_re, rclikeToComplex_im, RCLike.conj_re, RCLike.conj_im]

private lemma rclikeToComplex_ofReal {𝕜 : Type*} [RCLike 𝕜] (r : ℝ) :
    rclikeToComplex (r : 𝕜) = (r : ℂ) := by
  apply Complex.ext <;> simp [rclikeToComplex_re, rclikeToComplex_im]

private lemma norm_rclikeToComplex_sq {𝕜 : Type*} [RCLike 𝕜] (z : 𝕜) :
    ‖rclikeToComplex z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, rclikeToComplex_re, rclikeToComplex_im,
    RCLike.norm_sq_eq_def]

private lemma re_star_dotProduct_self_eq_sum_norm_sq' {S : Type*} [Fintype S] (z : S → ℂ) :
    (star z ⬝ᵥ z).re = ∑ s : S, ‖z s‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm]

private lemma im_star_dotProduct_mulVec_complex'' {d : Type*} [Fintype d]
    {M : Matrix d d ℂ} (hM : M.IsHermitian) (x : d → ℂ) :
    (star x ⬝ᵥ M *ᵥ x).im = 0 := by
  have hconj : star (star x ⬝ᵥ M *ᵥ x) = star x ⬝ᵥ M *ᵥ x := by
    calc star (star x ⬝ᵥ M *ᵥ x)
        = star (M *ᵥ x) ⬝ᵥ x := by simp [dotProduct, mul_comm]
      _ = star x ⬝ᵥ Mᴴ *ᵥ x := by rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]
      _ = star x ⬝ᵥ M *ᵥ x := by rw [hM.eq]
  exact Complex.conj_eq_iff_im.mp hconj

private lemma posSemidef_complex_iff_re' {d : Type*} [Fintype d] {M : Matrix d d ℂ} :
    M.PosSemidef ↔ M.IsHermitian ∧ ∀ x : d → ℂ, 0 ≤ (star x ⬝ᵥ M *ᵥ x).re := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨hM, h⟩ ↦ ⟨hM, fun x ↦ (Complex.nonneg_iff.mp (h x)).1⟩,
    fun ⟨hM, h⟩ ↦ ⟨hM, fun x ↦ Complex.nonneg_iff.mpr ⟨h x, ?_⟩⟩⟩
  exact (im_star_dotProduct_mulVec_complex'' hM x).symm

private lemma matrix_complex_le_iff_re' {d : Type*} [Fintype d]
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ x : d → ℂ, (star x ⬝ᵥ A *ᵥ x).re ≤ (star x ⬝ᵥ B *ᵥ x).re := by
  rw [Matrix.le_iff, posSemidef_complex_iff_re']
  refine ⟨fun ⟨_, h⟩ x ↦ ?_, fun h ↦ ⟨hB.sub hA, fun x ↦ ?_⟩⟩
  · simpa only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using h x
  · simpa only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, sub_nonneg] using h x

private lemma gram_complex_quad_bounds {𝕜 H S : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [Fintype S] (u : S → H) {M : ℝ} (hM : 0 ≤ M)
    (hbessel : ∀ x : H, ∑ s : S, ‖⟪u s, x⟫_𝕜‖ ^ 2 ≤ M * ‖x‖ ^ 2) (z : S → ℂ) :
    let G_C : Matrix S S ℂ := Matrix.of fun s t ↦ rclikeToComplex ⟪u s, u t⟫_𝕜
    0 ≤ (star z ⬝ᵥ G_C *ᵥ z).re ∧ (star z ⬝ᵥ G_C *ᵥ z).re ≤ M * ∑ s : S, ‖z s‖ ^ 2 := by
  intro G_C
  have hgram_K (c : S → 𝕜) :
      RCLike.re (∑ s : S, ∑ t : S, star (c s) * c t * ⟪u s, u t⟫_𝕜) =
        ‖∑ s : S, c s • u s‖ ^ 2 ∧
      ‖∑ s : S, c s • u s‖ ^ 2 ≤ M * ∑ s : S, ‖c s‖ ^ 2 := by
    have hexp : ‖∑ s : S, c s • u s‖ ^ 2 =
        RCLike.re (∑ s : S, ∑ t : S, star (c s) * c t * ⟪u s, u t⟫_𝕜) := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      congr 1
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by simp [mul_assoc]
    refine ⟨hexp.symm, ?_⟩
    set w : H := ∑ s : S, c s • u s
    by_cases hw0 : ‖w‖ ^ 2 = 0
    · rw [hw0]; exact mul_nonneg hM (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hw_pos : 0 < ‖w‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hw0)
    have hww : ⟪w, w⟫_𝕜 = ∑ s : S, star (c s) * ⟪u s, w⟫_𝕜 := by
      calc ⟪w, w⟫_𝕜 = ⟪∑ s : S, c s • u s, w⟫_𝕜 := rfl
        _ = ∑ s : S, ⟪c s • u s, w⟫_𝕜 := sum_inner Finset.univ (fun s ↦ c s • u s) w
        _ = ∑ s : S, star (c s) * ⟪u s, w⟫_𝕜 :=
            Finset.sum_congr rfl fun s _ ↦ inner_smul_left _ _ _
    have hcs1 : ‖w‖ ^ 2 ≤ ∑ s : S, ‖c s‖ * ‖⟪u s, w⟫_𝕜‖ := by
      calc ‖w‖ ^ 2 = RCLike.re ⟪w, w⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) w).symm
        _ ≤ ‖⟪w, w⟫_𝕜‖ := RCLike.re_le_norm _
        _ = ‖∑ s : S, star (c s) * ⟪u s, w⟫_𝕜‖ := by rw [hww]
        _ ≤ ∑ s : S, ‖c s‖ * ‖⟪u s, w⟫_𝕜‖ := by
            simpa [norm_mul] using norm_sum_le Finset.univ fun s ↦ star (c s) * ⟪u s, w⟫_𝕜
    have hcs2 : (‖w‖ ^ 2) * (‖w‖ ^ 2) ≤ (‖w‖ ^ 2) * (M * ∑ s : S, ‖c s‖ ^ 2) := by
      calc (‖w‖ ^ 2) * (‖w‖ ^ 2) = (‖w‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (∑ s : S, ‖c s‖ * ‖⟪u s, w⟫_𝕜‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs1 2
        _ ≤ (∑ s : S, ‖c s‖ ^ 2) * (∑ s : S, ‖⟪u s, w⟫_𝕜‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
        _ ≤ (∑ s : S, ‖c s‖ ^ 2) * (M * ‖w‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hbessel w) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        _ = (‖w‖ ^ 2) * (M * ∑ s : S, ‖c s‖ ^ 2) := by ring
    exact le_of_mul_le_mul_left hcs2 hw_pos
  rcases RCLike.I_eq_zero_or_im_I_eq_one (K := 𝕜) with hI0 | hI1
  · let x : S → 𝕜 := fun s ↦ ((z s).re : 𝕜)
    let y : S → 𝕜 := fun s ↦ ((z s).im : 𝕜)
    have him0 (w : 𝕜) : RCLike.im w = 0 := by
      have h := RCLike.I_im w
      rw [hI0, RCLike.zero_im, mul_zero] at h
      exact h.symm
    have hsplit : (star z ⬝ᵥ G_C *ᵥ z).re =
        RCLike.re (∑ s : S, ∑ t : S, star (x s) * x t * ⟪u s, u t⟫_𝕜) +
          RCLike.re (∑ s : S, ∑ t : S, star (y s) * y t * ⟪u s, u t⟫_𝕜) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum, map_sum, G_C,
        Matrix.of_apply, Pi.star_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      have hl : (star (z s) * (rclikeToComplex ⟪u s, u t⟫_𝕜 * z t)).re =
          ((z s).re * (z t).re + (z s).im * (z t).im) * RCLike.re ⟪u s, u t⟫_𝕜 := by
        rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.mul_re,
          Complex.mul_im, rclikeToComplex_re, rclikeToComplex_im, him0 ⟪u s, u t⟫_𝕜]
        ring
      have hr : RCLike.re (star (x s) * x t * ⟪u s, u t⟫_𝕜) +
          RCLike.re (star (y s) * y t * ⟪u s, u t⟫_𝕜) =
          ((z s).re * (z t).re + (z s).im * (z t).im) * RCLike.re ⟪u s, u t⟫_𝕜 := by
        dsimp [x, y]
        rw [RCLike.conj_ofReal, RCLike.conj_ofReal, ← RCLike.ofReal_mul,
          ← RCLike.ofReal_mul, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul]
        ring
      exact hl.trans hr.symm
    have hnorm_xy : (∑ s : S, ‖x s‖ ^ 2) + (∑ s : S, ‖y s‖ ^ 2) = ∑ s : S, ‖z s‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      dsimp [x, y]
      rw [RCLike.norm_ofReal, RCLike.norm_ofReal, sq_abs, sq_abs, Complex.sq_norm,
        Complex.normSq_apply]
      ring
    have hM_xy : M * (∑ s : S, ‖x s‖ ^ 2) + M * (∑ s : S, ‖y s‖ ^ 2) =
        M * ∑ s : S, ‖z s‖ ^ 2 := by
      rw [← mul_add, hnorm_xy]
    obtain ⟨hx_eq, hx_le⟩ := hgram_K x
    obtain ⟨hy_eq, hy_le⟩ := hgram_K y
    rw [hsplit, hx_eq, hy_eq]
    exact ⟨add_nonneg (sq_nonneg _) (sq_nonneg _), by linarith⟩
  · let c : S → 𝕜 := fun s ↦ ((z s).re : 𝕜) + ((z s).im : 𝕜) * RCLike.I
    have hI_map : rclikeToComplex (RCLike.I : 𝕜) = Complex.I := by
      apply Complex.ext <;> simp [rclikeToComplex_re, rclikeToComplex_im, RCLike.I_re, hI1]
    have hc_map (s : S) : rclikeToComplex (c s) = z s := by
      simp [c, map_add, map_mul, rclikeToComplex_ofReal, hI_map, Complex.re_add_im]
    have hc_norm (s : S) : ‖c s‖ ^ 2 = ‖z s‖ ^ 2 := by
      rw [← norm_rclikeToComplex_sq, hc_map]
    have hquad_eq : (star z ⬝ᵥ G_C *ᵥ z).re =
        RCLike.re (∑ s : S, ∑ t : S, star (c s) * c t * ⟪u s, u t⟫_𝕜) := by
      rw [← rclikeToComplex_re]
      congr 1
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, G_C, Matrix.of_apply,
        Pi.star_apply, map_sum, map_mul, rclikeToComplex_star, hc_map]
      exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    obtain ⟨hc_eq, hc_le⟩ := hgram_K c
    simp_rw [hc_norm] at hc_le
    rw [hquad_eq, hc_eq]
    exact ⟨sq_nonneg _, hc_le⟩

private lemma gamma_bound_quarter {M' : ℝ} (hM' : 2 ≤ M') :
    let r : ℕ := Nat.ceil (16 * M' ^ 2) + 1
    let α : ℝ := 1 - M'⁻¹
    let γ : ℝ := (1 / Real.sqrt r + Real.sqrt α) ^ 2
    1 ≤ r ∧ 1 / 2 ≤ α ∧ (1 / 4 : ℝ) ≤ (1 - γ) * M' := by
  intro r α γ
  have hM'_pos : 0 < M' := by linarith
  have hδ_pos : 0 < M'⁻¹ := inv_pos.mpr hM'_pos
  have hδ_le_half : M'⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hM'_pos (by norm_num)]; linarith
  have hα_half : 1 / 2 ≤ α := by dsimp [α]; linarith
  have hsqrt_α : Real.sqrt α ≤ 1 - M'⁻¹ / 2 := by
    refine (Real.sqrt_le_iff).mpr ⟨by linarith, ?_⟩
    dsimp [α]
    nlinarith [sq_nonneg M'⁻¹]
  have hr_ge : 16 * M' ^ 2 ≤ (r : ℝ) :=
    (Nat.le_ceil (16 * M' ^ 2)).trans (by exact_mod_cast Nat.le_succ _)
  have hsqrt_r_ge : 4 * M' ≤ Real.sqrt r := by
    refine (Real.le_sqrt (by positivity) (by positivity)).mpr ?_
    nlinarith
  have hinv_sqrt_r : 1 / Real.sqrt r ≤ M'⁻¹ / 4 := by
    have hsr_pos : 0 < Real.sqrt r := by linarith
    rw [div_le_iff₀ hsr_pos]
    calc (1 : ℝ) = (M'⁻¹ / 4) * (4 * M') := by field_simp [hM'_pos.ne']
      _ ≤ (M'⁻¹ / 4) * Real.sqrt r := mul_le_mul_of_nonneg_left hsqrt_r_ge (by positivity)
  have hsum_le : 1 / Real.sqrt r + Real.sqrt α ≤ 1 - M'⁻¹ / 4 := by linarith
  have hsum_nn : 0 ≤ 1 / Real.sqrt r + Real.sqrt α := by positivity
  have hγ_le : γ ≤ 1 - M'⁻¹ / 4 := by
    calc γ = (1 / Real.sqrt r + Real.sqrt α) ^ 2 := rfl
      _ ≤ (1 - M'⁻¹ / 4) ^ 2 := pow_le_pow_left₀ hsum_nn hsum_le 2
      _ ≤ 1 - M'⁻¹ / 4 := by nlinarith [hδ_pos, hδ_le_half]
  have h1_sub : M'⁻¹ / 4 ≤ 1 - γ := by linarith
  have hquarter : (1 / 4 : ℝ) ≤ (1 - γ) * M' := by
    calc (1 / 4 : ℝ) = (M'⁻¹ / 4) * M' := by field_simp [hM'_pos.ne']
      _ ≤ (1 - γ) * M' := mul_le_mul_of_nonneg_right h1_sub hM'_pos.le
  exact ⟨Nat.succ_pos _, hα_half, hquarter⟩

private lemma exists_finset_riesz_partition_unit_bessel {𝕜 H ι : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] {u : ι → H} {M : ℝ}
    (hu_norm : ∀ i : ι, ‖u i‖ = 1) (hb : IsBesselFamily 𝕜 u M) :
    let M' : ℝ := max M 2
    let N : ℕ := Nat.ceil (16 * M' ^ 2) + 1
    0 < N ∧ ∀ J : Finset ι, ∃ partJ : J → Fin N,
      ∀ (a : Fin N) (s : Finset ι) (hs : s ⊆ J),
        (∀ i (hi : i ∈ s), partJ ⟨i, hs hi⟩ = a) → ∀ c : ι → 𝕜,
          (1 / 4 : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • u i‖ ^ 2 ∧
            ‖∑ i ∈ s, c i • u i‖ ^ 2 ≤ M' * (∑ i ∈ s, ‖c i‖ ^ 2) := by
  classical
  intro M' N
  have hM'2 : 2 ≤ M' := le_max_right M 2
  have hM'_pos : 0 < M' := by linarith
  have hb' : IsBesselFamily 𝕜 u M' := hb.mono (le_max_left M 2)
  obtain ⟨hr1, hα_half, hquarter⟩ := gamma_bound_quarter hM'2
  refine ⟨hr1, fun J ↦ ?_⟩
  let G_C : Matrix J J ℂ := Matrix.of fun s t ↦ rclikeToComplex ⟪u s.val, u t.val⟫_𝕜
  have hG_herm : G_C.IsHermitian := by
    ext s t
    simp only [G_C, Matrix.conjTranspose_apply, Matrix.of_apply, ← rclikeToComplex_star,
      RCLike.star_def, inner_conj_symm]
  have hJ_bessel (x : H) : ∑ s : J, ‖⟪u s.val, x⟫_𝕜‖ ^ 2 ≤ M' * ‖x‖ ^ 2 := by
    rw [Finset.univ_eq_attach,
      show ∑ s ∈ J.attach, ‖⟪u s.val, x⟫_𝕜‖ ^ 2 = ∑ i ∈ J, ‖⟪u i, x⟫_𝕜‖ ^ 2 from
        Finset.sum_attach J fun i ↦ ‖⟪u i, x⟫_𝕜‖ ^ 2]
    exact ((hb'.summable x).sum_le_tsum J fun _ _ ↦ sq_nonneg _).trans (hb'.tsum_le x)
  let T : Matrix J J ℂ := 1 - M'⁻¹ • G_C
  have hT_herm : T.IsHermitian :=
    Matrix.isHermitian_one.sub (IsSelfAdjoint.smul (.of_nonneg (inv_nonneg.mpr hM'_pos.le)) hG_herm)
  have hT_psd : T.PosSemidef := by
    rw [posSemidef_complex_iff_re']
    refine ⟨hT_herm, fun z ↦ ?_⟩
    obtain ⟨_, hhi⟩ := gram_complex_quad_bounds (fun s : J ↦ u s.val) hM'_pos.le hJ_bessel z
    simp only [T, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul,
      re_star_dotProduct_self_eq_sum_norm_sq', sub_nonneg]
    exact (inv_mul_le_iff₀ hM'_pos).mpr hhi
  have hT_le : T ≤ (1 : Matrix J J ℂ) := by
    rw [matrix_complex_le_iff_re' hT_herm Matrix.isHermitian_one]
    intro z
    obtain ⟨hlo, _⟩ := gram_complex_quad_bounds (fun s : J ↦ u s.val) hM'_pos.le hJ_bessel z
    simp only [T, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul]
    linarith [mul_nonneg (inv_nonneg.mpr hM'_pos.le) hlo]
  have hT_diag (s : J) : (T s s).re ≤ 1 - M'⁻¹ := by
    have hss : ⟪u s.val, u s.val⟫_𝕜 = 1 := by simp [inner_self_eq_norm_sq_to_K, hu_norm s.val]
    have hTss : T s s = (1 : ℂ) - M'⁻¹ • rclikeToComplex ⟪u s.val, u s.val⟫_𝕜 := by
      simp [T, G_C]
    rw [hTss, hss, map_one, Complex.real_smul, mul_one, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re]
  obtain ⟨partJ, hpartJ⟩ :=
    PaperLib.Matrix.exists_partition_quadForm_le_of_posSemidef_le_one hT_psd hT_le
      hα_half hT_diag N hr1
  refine ⟨partJ, fun a s hs hpart_s c ↦ ?_⟩
  let z : J → ℂ := fun j ↦ if j.val ∈ s then rclikeToComplex (c j.val) else 0
  have hz_supp (j : J) (hj : partJ j ≠ a) : z j = 0 := by
    by_cases hjs : j.val ∈ s
    · exact (hj (hpart_s j.val hjs)).elim
    · simp [z, hjs]
  have hz_norm : ∑ j : J, ‖z j‖ ^ 2 = ∑ i ∈ s, ‖c i‖ ^ 2 := by
    rw [Finset.univ_eq_attach]
    have hsub : (∑ j ∈ J.attach, ‖z j‖ ^ 2) = ∑ i ∈ J, if i ∈ s then ‖c i‖ ^ 2 else 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans
        (Finset.sum_attach J fun i ↦ if i ∈ s then ‖c i‖ ^ 2 else 0)
      by_cases hjs : j.val ∈ s
      · simp [z, hjs, norm_rclikeToComplex_sq]
      · simp [z, hjs]
    rw [hsub, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
  have hz_gram : (star z ⬝ᵥ G_C *ᵥ z).re = ‖∑ i ∈ s, c i • u i‖ ^ 2 := by
    have hexp : ‖∑ i ∈ s, c i • u i‖ ^ 2 =
        RCLike.re (∑ i ∈ s, ∑ k ∈ s, star (c i) * c k * ⟪u i, u k⟫_𝕜) := by
      rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [mul_assoc]
    have hmap_re : RCLike.re (∑ i ∈ s, ∑ k ∈ s, star (c i) * c k * ⟪u i, u k⟫_𝕜) =
        (∑ i ∈ s, ∑ k ∈ s, star (rclikeToComplex (c i)) * rclikeToComplex (c k) *
          rclikeToComplex ⟪u i, u k⟫_𝕜).re := by
      rw [← rclikeToComplex_re]
      simp only [map_sum, map_mul, rclikeToComplex_star]
    rw [hexp, hmap_re]
    congr 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, G_C, Matrix.of_apply, Pi.star_apply]
    have hrow (j : J) :
        (∑ k : J, star (z j) * (rclikeToComplex ⟪u j.val, u k.val⟫_𝕜 * z k)) =
          if j.val ∈ s then
            ∑ m ∈ s, star (rclikeToComplex (c j.val)) * rclikeToComplex (c m) *
              rclikeToComplex ⟪u j.val, u m⟫_𝕜
          else 0 := by
      by_cases hjs : j.val ∈ s
      · simp only [z, hjs, ↓reduceIte]
        rw [Finset.univ_eq_attach]
        have h1 : (∑ k ∈ J.attach, star (rclikeToComplex (c j.val)) *
            (rclikeToComplex ⟪u j.val, u k.val⟫_𝕜 *
              if k.val ∈ s then rclikeToComplex (c k.val) else 0)) =
            ∑ m ∈ J, if m ∈ s then star (rclikeToComplex (c j.val)) * rclikeToComplex (c m) *
              rclikeToComplex ⟪u j.val, u m⟫_𝕜 else 0 := by
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans (Finset.sum_attach J _)
          by_cases hks : k.val ∈ s
          · simp [hks]; ring
          · simp [hks]
        rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
      · simp [z, hjs]
    simp_rw [hrow]
    rw [Finset.univ_eq_attach,
      Finset.sum_attach J (fun i ↦ if i ∈ s then
        ∑ m ∈ s, star (rclikeToComplex (c i)) * rclikeToComplex (c m) *
          rclikeToComplex ⟪u i, u m⟫_𝕜 else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hs]
  have hT_bound := hpartJ a z hz_supp
  simp only [T, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, Complex.real_smul, Complex.sub_re, Complex.re_ofReal_mul,
    re_star_dotProduct_self_eq_sum_norm_sq', hz_norm, hz_gram] at hT_bound
  set γ : ℝ := (1 / Real.sqrt N + Real.sqrt (1 - M'⁻¹)) ^ 2
  have hlo : (1 / 4 : ℝ) * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • u i‖ ^ 2 := by
    have h1 : (1 - γ) * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ M'⁻¹ * ‖∑ i ∈ s, c i • u i‖ ^ 2 := by linarith
    have h2 : (1 - γ) * M' * (∑ i ∈ s, ‖c i‖ ^ 2) ≤ ‖∑ i ∈ s, c i • u i‖ ^ 2 := by
      calc (1 - γ) * M' * (∑ i ∈ s, ‖c i‖ ^ 2)
          = M' * ((1 - γ) * (∑ i ∈ s, ‖c i‖ ^ 2)) := by ring
        _ ≤ M' * (M'⁻¹ * ‖∑ i ∈ s, c i • u i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hM'_pos.le
        _ = (M' * M'⁻¹) * ‖∑ i ∈ s, c i • u i‖ ^ 2 := by ring
        _ = ‖∑ i ∈ s, c i • u i‖ ^ 2 := by rw [mul_inv_cancel₀ hM'_pos.ne', one_mul]
    exact (mul_le_mul_of_nonneg_right hquarter (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans h2
  obtain ⟨_, hhi⟩ := gram_complex_quad_bounds (fun j : J ↦ u j.val) hM'_pos.le hJ_bessel z
  rw [hz_gram, hz_norm] at hhi
  exact ⟨hlo, hhi⟩

private lemma isFiniteUnionOfRieszSequences_of_isBesselFamily_of_pos_le
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {v : ι → H} {B c : ℝ} (hb : IsBesselFamily 𝕜 v B) (hc : 0 < c)
    (hle : ∀ i : ι, c ≤ ‖v i‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v := by
  let B₀ : ℝ := max B (c ^ 2)
  have hB₀_pos : 0 < B₀ := lt_of_lt_of_le (sq_pos_of_pos hc) (le_max_right B (c ^ 2))
  have hb₀ : IsBesselFamily 𝕜 v B₀ := hb.mono (le_max_left B (c ^ 2))
  let u : ι → H := fun i ↦ ((‖v i‖⁻¹ : ℝ) : 𝕜) • v i
  have hv_pos (i : ι) : 0 < ‖v i‖ := hc.trans_le (hle i)
  have hu_norm (i : ι) : ‖u i‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hv_pos i)),
      inv_mul_cancel₀ (hv_pos i).ne']
  have hu_bessel : IsBesselFamily 𝕜 u (B₀ / c ^ 2) := by
    refine isBesselFamily_iff.mpr ⟨div_nonneg hB₀_pos.le (sq_nonneg c), fun x ↦ ?_⟩
    have hle_term (i : ι) : ‖⟪u i, x⟫_𝕜‖ ^ 2 ≤ (c ^ 2)⁻¹ * ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
      have hinner : ⟪u i, x⟫_𝕜 = ((‖v i‖⁻¹ : ℝ) : 𝕜) * ⟪v i, x⟫_𝕜 := by
        simp [u, inner_smul_left]
      have hinv_le : ‖v i‖⁻¹ ^ 2 ≤ (c ^ 2)⁻¹ := by
        rw [inv_pow]
        exact inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le (hle i) 2)
      rw [hinner, norm_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr (hv_pos i)), mul_pow]
      exact mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
    have hsum_u : Summable (fun i ↦ ‖⟪u i, x⟫_𝕜‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle_term
        ((hb₀.summable x).mul_left (c ^ 2)⁻¹)
    refine ⟨hsum_u, ?_⟩
    calc (∑' i, ‖⟪u i, x⟫_𝕜‖ ^ 2)
        ≤ ∑' i, (c ^ 2)⁻¹ * ‖⟪v i, x⟫_𝕜‖ ^ 2 :=
          hsum_u.tsum_le_tsum hle_term ((hb₀.summable x).mul_left (c ^ 2)⁻¹)
      _ = (c ^ 2)⁻¹ * ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := tsum_mul_left
      _ ≤ (c ^ 2)⁻¹ * (B₀ * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hb₀.tsum_le x) (inv_nonneg.mpr (sq_nonneg c))
      _ = (B₀ / c ^ 2) * ‖x‖ ^ 2 := by ring
  obtain ⟨hN, hfin_u⟩ := exists_finset_riesz_partition_unit_bessel hu_norm hu_bessel
  obtain ⟨N, Q, hN_pos, hdisj, huniv, hparts_u⟩ := isFiniteUnionOfRieszSequences_iff.mp
    (exists_riesz_partition_of_finset_partitions hN (by norm_num)
      (by linarith [le_max_right (B₀ / c ^ 2) 2]) hfin_u)
  refine isFiniteUnionOfRieszSequences_iff.mpr ⟨N, Q, hN_pos, hdisj, huniv, fun j ↦ ?_⟩
  obtain ⟨A_u, B_u, hr_u⟩ := hparts_u j
  have hAu_pos : 0 < A_u := (isRieszSequence_iff.mp hr_u).1
  have hAc_le : A_u * c ^ 2 ≤ max B₀ (B_u * B₀) := by
    have hAuBu : A_u ≤ B_u := (isRieszSequence_iff.mp hr_u).2.1
    have hcB₀ : c ^ 2 ≤ B₀ := le_max_right B (c ^ 2)
    have h1 : A_u * c ^ 2 ≤ B_u * B₀ :=
      mul_le_mul hAuBu hcB₀ (sq_nonneg c) (hAu_pos.le.trans hAuBu)
    exact h1.trans (le_max_right _ _)
  refine ⟨A_u * c ^ 2, max B₀ (B_u * B₀),
    isRieszSequence_iff_finset.mpr ⟨mul_pos hAu_pos (sq_pos_of_pos hc), hAc_le, fun s d ↦ ?_⟩⟩
  let d' : Q j → 𝕜 := fun x ↦ ((‖v x.val‖ : ℝ) : 𝕜) * d x
  have hd'_vec : ∑ x ∈ s, d' x • u x.val = ∑ x ∈ s, d x • v x.val :=
    Finset.sum_congr rfl fun x _ ↦ by
      have hne : ((‖v x.val‖ : ℝ) : 𝕜) ≠ 0 := by exact_mod_cast (hv_pos x.val).ne'
      have hinv : (((‖v x.val‖⁻¹ : ℝ) : 𝕜)) = (((‖v x.val‖ : ℝ) : 𝕜))⁻¹ := by simp
      dsimp [d', u]
      rw [smul_smul, hinv, mul_comm _ (d x), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hd'_lo : c ^ 2 * (∑ x ∈ s, ‖d x‖ ^ 2) ≤ ∑ x ∈ s, ‖d' x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hv_pos x.val), mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (hle x.val) 2) (sq_nonneg _)
  have hd'_hi : ∑ x ∈ s, ‖d' x‖ ^ 2 ≤ B₀ * ∑ x ∈ s, ‖d x‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (hv_pos x.val), mul_pow]
    exact mul_le_mul_of_nonneg_right (IsBesselFamily.norm_sq_le hb₀ x.val) (sq_nonneg _)
  refine ⟨?_, ?_⟩
  · calc A_u * c ^ 2 * (∑ x ∈ s, ‖d x‖ ^ 2)
        = A_u * (c ^ 2 * ∑ x ∈ s, ‖d x‖ ^ 2) := by ring
      _ ≤ A_u * ∑ x ∈ s, ‖d' x‖ ^ 2 := mul_le_mul_of_nonneg_left hd'_lo hAu_pos.le
      _ ≤ ‖∑ x ∈ s, d' x • u x.val‖ ^ 2 := hr_u.le_norm_sum_sq s d'
      _ = ‖∑ x ∈ s, d x • v x.val‖ ^ 2 := by rw [hd'_vec]
  · have hBu_nn : 0 ≤ B_u := hAu_pos.le.trans (isRieszSequence_iff.mp hr_u).2.1
    calc ‖∑ x ∈ s, d x • v x.val‖ ^ 2
        = ‖∑ x ∈ s, d' x • u x.val‖ ^ 2 := by rw [hd'_vec]
      _ ≤ B_u * ∑ x ∈ s, ‖d' x‖ ^ 2 := hr_u.norm_sum_sq_le s d'
      _ ≤ B_u * (B₀ * ∑ x ∈ s, ‖d x‖ ^ 2) := mul_le_mul_of_nonneg_left hd'_hi hBu_nn
      _ = (B_u * B₀) * ∑ x ∈ s, ‖d x‖ ^ 2 := by ring
      _ ≤ max B₀ (B_u * B₀) * ∑ x ∈ s, ‖d x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end BesselPartitionAndCompactness

/-! ### Marcus–Spielman–Srivastava Feichtinger Theorem -/

section MainTheorem

/-- **Marcus–Spielman–Srivastava Feichtinger Theorem**: every `(A, B)`-Hilbert frame `v : ι → H`
over `𝕜` (`[RCLike 𝕜]`) in a complete Hilbert space `H` indexed by a nonempty type `ι` with
`0 < ⨅ i : ι, ‖v i‖` decomposes into finitely many pairwise disjoint Riesz sequences.
(Marcus–Spielman–Srivastava 2015, *Ann. of Math.* (2) 182, 327–350, resolving Weaver's $KS_2$
problem and the Feichtinger partition problem via Casazza–Fickus–Tremain–Weber.) -/
theorem marcusSpielmanSrivastava_feichtinger
    (𝕜 : Type*) {H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v := by
  obtain ⟨c, hc, hle⟩ := (pos_iInf_norm_iff_exists_pos_le v).mp hb
  have hv_rec : (fun i ↦ hf.isBesselFamily.frameCLM (hf.dualFamily i)) = v :=
    funext fun i ↦ by rw [hf.dualFamily_apply, hf.frameCLM_frameEquiv_symm]
  rw [← hv_rec, hv_rec]
  exact isFiniteUnionOfRieszSequences_of_isBesselFamily_of_pos_le hf.isBesselFamily hc hle

end MainTheorem

/-! ### Interfaces and specializations -/

section Specializations

/-- Wrapper for `PaperLib.InnerProductSpace.marcusSpielmanSrivastava_feichtinger`: an
`(A, B)`-Hilbert frame `v` over a nonempty index type `ι` with `0 < ⨅ i, ‖v i‖` is a finite union
of Riesz sequences. -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v :=
  marcusSpielmanSrivastava_feichtinger 𝕜 hf hb

/-- Every `(A, B)`-Hilbert frame `v : ι → H` in a complete Hilbert space `H` whose vectors satisfy
a uniform positive lower norm bound `∃ c > 0, ∀ i, c ≤ ‖v i‖` is a finite union of Riesz
sequences (including when `ι` is empty). -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences_of_exists_pos_le
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : ∃ c > 0, ∀ i : ι, c ≤ ‖v i‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · exact IsHilbertFrame.isFiniteUnionOfRieszSequences_of_finite hf fun i ↦ (hEmpty.false i).elim
  · exact marcusSpielmanSrivastava_feichtinger 𝕜 hf
      ((pos_iInf_norm_iff_exists_pos_le v).mpr hb)

/-- Every `(A, B)`-Hilbert frame `v : ι → H` (`[Nonempty ι]`) with `0 < ⨅ i, ‖v i‖` admits a
finite disjoint partition covering `Set.univ` whose parts satisfy uniform Riesz bounds
`(A', B')`. -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences_uniform_bounds
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    ∃ (N : ℕ) (Q : Fin N → Set ι) (A' B' : ℝ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ ∀ j, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A' B' :=
  isFiniteUnionOfRieszSequences_iff_uniform_bounds.mp
    (marcusSpielmanSrivastava_feichtinger 𝕜 hf hb)

/-- Every `(A, B)`-Hilbert frame `v : ι → H` with `∃ c > 0, ∀ i, c ≤ ‖v i‖` admits a finite
disjoint partition covering `Set.univ` whose parts satisfy uniform Riesz bounds `(A', B')`. -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences_uniform_bounds_of_exists_pos_le
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : ∃ c > 0, ∀ i : ι, c ≤ ‖v i‖) :
    ∃ (N : ℕ) (Q : Fin N → Set ι) (A' B' : ℝ), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ ∀ j, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A' B' :=
  isFiniteUnionOfRieszSequences_iff_uniform_bounds.mp
    (IsHilbertFrame.isFiniteUnionOfRieszSequences_of_exists_pos_le hf hb)

/-- Every `(A, B)`-Hilbert frame `v : ι → H` (`[Nonempty ι]`) with `0 < ⨅ i, ‖v i‖` admits a
finite partition into nonempty pairwise disjoint parts covering `Set.univ`, each of which is a Riesz
sequence. -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences_nonempty_parts
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    ∃ (N : ℕ) (Q : Fin N → Set ι), 0 < N ∧ Pairwise (Disjoint on Q) ∧
      (⋃ j, Q j) = Set.univ ∧ (∀ j, (Q j).Nonempty) ∧
      ∀ j, ∃ A' B' : ℝ, IsRieszSequence 𝕜 (fun i : Q j ↦ v i) A' B' :=
  isFiniteUnionOfRieszSequences_iff_nonempty_parts.mp
    (marcusSpielmanSrivastava_feichtinger 𝕜 hf hb)

/-- Explicit `ℕ+`-indexed specialization of `marcusSpielmanSrivastava_feichtinger`. -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences_pnat
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {v : ℕ+ → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ n : ℕ+, ‖v n‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v :=
  marcusSpielmanSrivastava_feichtinger 𝕜 hf hb

/-- Explicit `ℕ`-indexed specialization of `marcusSpielmanSrivastava_feichtinger`. -/
theorem IsHilbertFrame.isFiniteUnionOfRieszSequences_nat
    {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {v : ℕ → H} {A B : ℝ} (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ n : ℕ, ‖v n‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v :=
  marcusSpielmanSrivastava_feichtinger 𝕜 hf hb

/-- Every `A`-tight frame `v : ι → H` (`[Nonempty ι]`) with `0 < ⨅ i, ‖v i‖` is a finite union
of Riesz sequences. -/
theorem IsTightFrame.isFiniteUnionOfRieszSequences
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A : ℝ}
    (hf : IsTightFrame 𝕜 v A) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v :=
  marcusSpielmanSrivastava_feichtinger 𝕜 (isTightFrame_iff.mp hf) hb

/-- Every Parseval frame `v : ι → H` (`[Nonempty ι]`) with `0 < ⨅ i, ‖v i‖` is a finite union
of Riesz sequences. -/
theorem IsParsevalFrame.isFiniteUnionOfRieszSequences
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H}
    (hf : IsParsevalFrame 𝕜 v) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    IsFiniteUnionOfRieszSequences 𝕜 v :=
  marcusSpielmanSrivastava_feichtinger 𝕜 (isParsevalFrame_iff.mp hf) hb

end Specializations

/-! ### Base cases and sharpness witnesses -/

section BaseAndSharpness

/-- For any `(A, B)`-Hilbert frame `v` with `0 < ⨅ i, ‖v i‖`, the canonical dual frame
`hf.dualFamily` also satisfies `0 < ⨅ i, ‖hf.dualFamily i‖` (since `S_v (S_v⁻¹ v_i) = v_i` and
`‖S_v‖ ≤ B`). -/
theorem IsHilbertFrame.pos_iInf_norm_dualFamily
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    0 < ⨅ i : ι, ‖hf.dualFamily i‖ := by
  obtain ⟨c, hc, hle⟩ := (pos_iInf_norm_iff_exists_pos_le v).mp hb
  have hB : 0 < B := (isHilbertFrame_iff.mp hf).1.trans_le (isHilbertFrame_iff.mp hf).2.1
  refine (pos_iInf_norm_iff_exists_pos_le hf.dualFamily).mpr ⟨c / B, div_pos hc hB, fun i ↦ ?_⟩
  have hrec : hf.isBesselFamily.frameCLM (hf.dualFamily i) = v i := by
    rw [hf.dualFamily_apply, hf.frameCLM_frameEquiv_symm]
  have hbound : ‖v i‖ ≤ B * ‖hf.dualFamily i‖ := by
    calc ‖v i‖ = ‖hf.isBesselFamily.frameCLM (hf.dualFamily i)‖ := by rw [hrec]
      _ ≤ ‖hf.isBesselFamily.frameCLM‖ * ‖hf.dualFamily i‖ :=
          hf.isBesselFamily.frameCLM.le_opNorm _
      _ ≤ B * ‖hf.dualFamily i‖ :=
          mul_le_mul_of_nonneg_right hf.isBesselFamily.norm_frameCLM_le (norm_nonneg _)
  exact (div_le_iff₀' hB).mpr ((hle i).trans hbound)

/-- Every `HilbertBasis ℕ 𝕜 H` is a Parseval frame with `⨅ n, ‖b n‖ = 1` and is a finite union
of Riesz sequences (proved directly under standard Lean axioms). -/
theorem hilbertBasis_nat_isFiniteUnionOfRieszSequences
    (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    (b : HilbertBasis ℕ 𝕜 H) :
    IsParsevalFrame 𝕜 b ∧ (⨅ n : ℕ, ‖b n‖) = 1 ∧
      IsFiniteUnionOfRieszSequences 𝕜 b := by
  have hnorm : ∀ n : ℕ, ‖b n‖ = 1 := b.orthonormal.1
  have hiInf : (⨅ n : ℕ, ‖b n‖) = 1 := by
    have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖b n‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    exact le_antisymm ((ciInf_le hbdd 0).trans_eq (hnorm 0))
      (le_ciInf fun n ↦ (hnorm n).ge)
  exact ⟨b.isParsevalFrame, hiInf, HilbertBasis.isFiniteUnionOfRieszSequences b⟩

/-- Every `(A, B)`-Riesz basis `v : ι → H` (`[Nonempty ι]`) of a complete Hilbert space `H` is an
`(A, B)`-Hilbert frame with `0 < ⨅ i, ‖v i‖` and is a finite union of Riesz sequences (proved
directly under standard Lean axioms). -/
theorem IsRieszBasis.isFiniteUnionOfRieszSequences_and_pos_iInf_norm
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A B : ℝ} (hb : IsRieszBasis 𝕜 v A B) :
    IsHilbertFrame 𝕜 v A B ∧ 0 < ⨅ i : ι, ‖v i‖ ∧ IsFiniteUnionOfRieszSequences 𝕜 v := by
  have hr : IsRieszSequence 𝕜 v A B := (isRieszBasis_iff.mp hb).1
  have hA : 0 < A := (isRieszSequence_iff.mp hr).1
  have hpos : 0 < ⨅ i : ι, ‖v i‖ := by
    refine (pos_iInf_norm_iff_exists_pos_le v).mpr ⟨√A, Real.sqrt_pos.mpr hA, fun i ↦ ?_⟩
    have hsq := hr.le_norm_sum_sq {i} (fun _ ↦ (1 : 𝕜))
    simp only [Finset.sum_singleton, norm_one, one_pow, mul_one, one_smul] at hsq
    rw [← Real.sqrt_sq (norm_nonneg (v i))]
    exact Real.sqrt_le_sqrt hsq
  exact ⟨hb.isHilbertFrame, hpos, IsRieszSequence.isFiniteUnionOfRieszSequences hr⟩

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

/-- Infinite-dimensional redundant tight-frame witness under standard Lean axioms: duplicating
every canonical basis vector of `lp (fun _ : ℕ ↦ 𝕜) 2` yields a `2`-tight frame with
`⨅ n, ‖v n‖ = 1` that is not a Riesz sequence yet explicitly partitions into `2` Riesz
sequences. -/
theorem isFiniteUnionOfRieszSequences_double_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2,
      IsTightFrame 𝕜 v 2 ∧ (⨅ n : ℕ, ‖v n‖) = 1 ∧
        (∀ A B : ℝ, ¬ IsRieszSequence 𝕜 v A B) ∧ IsFiniteUnionOfRieszSequences 𝕜 v := by
  let v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ lp.single 2 (n / 2) 1
  have hnorm : ∀ n : ℕ, ‖v n‖ = 1 := fun n ↦ by
    simp [v, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2)]
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · refine isTightFrame_iff.mpr (isHilbertFrame_iff.mpr ⟨by norm_num, le_rfl, fun x ↦ ?_⟩)
    have heven : (fun k : ℕ ↦ ‖⟪v (2 * k), x⟫_𝕜‖ ^ 2) = fun k : ℕ ↦ ‖x k‖ ^ 2 := by
      ext k
      have hdiv : (2 * k) / 2 = k := Nat.mul_div_right k two_pos
      simp [v, hdiv, lp.inner_single_left]
    have hodd : (fun k : ℕ ↦ ‖⟪v (2 * k + 1), x⟫_𝕜‖ ^ 2) = fun k : ℕ ↦ ‖x k‖ ^ 2 := by
      ext k
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simp [v, hdiv, lp.inner_single_left]
    have hsum_e : Summable (fun k : ℕ ↦ ‖⟪v (2 * k), x⟫_𝕜‖ ^ 2) :=
      heven ▸ lp_two_summable_norm_sq x
    have hsum_o : Summable (fun k : ℕ ↦ ‖⟪v (2 * k + 1), x⟫_𝕜‖ ^ 2) :=
      hodd ▸ lp_two_summable_norm_sq x
    have hsum : Summable (fun n : ℕ ↦ ‖⟪v n, x⟫_𝕜‖ ^ 2) := hsum_e.even_add_odd hsum_o
    have htsum : (∑' n : ℕ, ‖⟪v n, x⟫_𝕜‖ ^ 2) = 2 * ‖x‖ ^ 2 := by
      rw [← tsum_even_add_odd (f := fun n ↦ ‖⟪v n, x⟫_𝕜‖ ^ 2) hsum_e hsum_o,
        heven, hodd, lp_two_tsum_norm_sq x, two_mul]
    exact ⟨hsum, htsum.ge, htsum.le⟩
  · have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖v n‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    exact le_antisymm ((ciInf_le hbdd 0).trans_eq (hnorm 0)) (le_ciInf fun n ↦ (hnorm n).ge)
  · intro A B hr
    have h01 : (0 : ℕ) ≠ 1 := Nat.zero_ne_one
    have hsum0 : ∑ i ∈ ({0, 1} : Finset ℕ), (if i = 0 then (1 : 𝕜) else -1) • v i = 0 := by
      rw [Finset.sum_pair h01]
      simp [v]
    have hle := hr.le_norm_sum_sq {0, 1} (fun i ↦ if i = 0 then (1 : 𝕜) else -1)
    rw [hsum0, norm_zero, sq, mul_zero, Finset.sum_pair h01] at hle
    simp only [↓reduceIte, h01.symm, norm_one, norm_neg, one_pow] at hle
    linarith [(isRieszSequence_iff.mp hr).1]
  · refine isFiniteUnionOfRieszSequences_iff.mpr
      ⟨2, fun j : Fin 2 ↦ {n : ℕ | n % 2 = j.val}, by norm_num, fun j₁ j₂ hne ↦ ?_, ?_, fun j ↦ ?_⟩
    · exact Set.disjoint_left.mpr fun n hn₁ hn₂ ↦
        hne (Fin.ext (hn₁.symm.trans hn₂))
    · ext n
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨⟨n % 2, Nat.mod_lt n two_pos⟩, rfl⟩
    · refine ⟨1, 1, Orthonormal.isRieszSequence ⟨fun i ↦ hnorm i.val, fun i₁ i₂ hne ↦ ?_⟩⟩
      have hdiv_ne : i₁.val / 2 ≠ i₂.val / 2 := by
        have hm₁ : i₁.val % 2 = j.val := i₁.property
        have hm₂ : i₂.val % 2 = j.val := i₂.property
        have hval_ne : i₁.val ≠ i₂.val := fun h ↦ hne (Subtype.ext h)
        omega
      dsimp only [v]
      rw [lp.inner_single_left, lp.single_apply, Pi.single_eq_of_ne hdiv_ne]
      simp

/-- Sharpness of `0 < ⨅ n, ‖v n‖` for Parseval frames on `lp (fun _ : ℕ ↦ 𝕜) 2`: omitting the
strictly positive infimum-norm hypothesis fails for Parseval frames, witnessed by prepending `0` to
the canonical orthonormal basis (`not_isFiniteUnionOfRieszSequences_zero_cons_lp_two`). -/
theorem not_isFiniteUnionOfRieszSequences_zero_cons_lp_two_sharpness (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∀ (v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2),
      IsParsevalFrame 𝕜 v → IsFiniteUnionOfRieszSequences 𝕜 v := by
  intro h
  obtain ⟨hf, _, hnot⟩ := not_isFiniteUnionOfRieszSequences_zero_cons_lp_two 𝕜
  exact hnot (h _ hf)

/-- Sharpness of `0 < ⨅ n, ‖v n‖` versus pointwise nonvanishing `∀ n, v n ≠ 0` on
`lp (fun _ : ℕ ↦ 𝕜) 2`: even for `(1, 3)`-Hilbert frames with `∀ n, v n ≠ 0`, dropping the uniform
lower norm bound violates `IsFiniteUnionOfRieszSequences`. -/
theorem not_forall_ne_zero_isFiniteUnionOfRieszSequences_sharpness (𝕜 : Type*) [RCLike 𝕜] :
    ¬ ∀ (v : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2) (A B : ℝ),
      IsHilbertFrame 𝕜 v A B → (∀ n, v n ≠ 0) → IsFiniteUnionOfRieszSequences 𝕜 v := by
  intro h
  obtain ⟨v, hf, hne, _, hnot⟩ :=
    exists_hilbertFrame_forall_ne_zero_not_isFiniteUnionOfRieszSequences 𝕜
  exact hnot (h v 1 3 hf hne)

/-- Sharpness witness indexed by `ℕ+`: there exists a `(1, 3)`-Hilbert frame
`v : ℕ+ → lp (fun _ : ℕ ↦ 𝕜) 2` with `∀ n, v n ≠ 0` and `⨅ n, ‖v n‖ = 0` that is not a finite
union of Riesz sequences. -/
theorem exists_hilbertFrame_pnat_forall_ne_zero_not_isFiniteUnionOfRieszSequences
    (𝕜 : Type*) [RCLike 𝕜] :
    ∃ v : ℕ+ → lp (fun _ : ℕ ↦ 𝕜) 2,
      IsHilbertFrame 𝕜 v 1 3 ∧ (∀ n, v n ≠ 0) ∧ (⨅ n : ℕ+, ‖v n‖) = 0 ∧
        ¬ IsFiniteUnionOfRieszSequences 𝕜 v := by
  obtain ⟨v₀, hf₀, hne₀, hiInf₀, hnot₀⟩ :=
    exists_hilbertFrame_forall_ne_zero_not_isFiniteUnionOfRieszSequences 𝕜
  let e := Equiv.pnatEquivNat
  refine ⟨v₀ ∘ e, (isHilbertFrame_comp_equiv_iff e).mpr hf₀, fun n ↦ hne₀ (e n), ?_, ?_⟩
  · have hrng : (Set.range fun n : ℕ+ ↦ ‖(v₀ ∘ e) n‖) = Set.range fun k : ℕ ↦ ‖v₀ k‖ := by
      ext r
      simp only [Set.mem_range, Function.comp_apply]
      exact ⟨fun ⟨n, hn⟩ ↦ ⟨e n, hn⟩, fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩⟩
    rw [iInf, hrng, ← iInf, hiInf₀]
  · rwa [isFiniteUnionOfRieszSequences_comp_equiv_iff e]

/-- Sharpness of the Bessel upper bound in `IsHilbertFrame`: on `lp (fun _ : ℕ ↦ 𝕜) 2`, the
orthogonal family `n ↦ (n + 1) • lp.single 2 n 1` satisfies `⨅ n, ‖w n‖ = 1 > 0`, fails every
Bessel bound `B`, and is not a finite union of Riesz sequences. -/
theorem not_isFiniteUnionOfRieszSequences_unbounded_orthogonal_lp_two (𝕜 : Type*) [RCLike 𝕜] :
    ∃ w : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2,
      (⨅ n : ℕ, ‖w n‖) = 1 ∧ (∀ m n : ℕ, m ≠ n → ⟪w m, w n⟫_𝕜 = 0) ∧
        (∀ B : ℝ, ¬ IsBesselFamily 𝕜 w B) ∧ ¬ IsFiniteUnionOfRieszSequences 𝕜 w := by
  let w : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 :=
    fun n ↦ ((((n : ℝ) + 1) : ℝ) : 𝕜) • lp.single 2 n 1
  have hnorm : ∀ n : ℕ, ‖w n‖ = (n : ℝ) + 1 := fun n ↦ by
    rw [norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one, mul_one,
      RCLike.norm_ofReal, abs_of_pos (by positivity)]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · have hbdd : BddBelow (Set.range fun n : ℕ ↦ ‖w n‖) :=
      ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
    refine le_antisymm ((ciInf_le hbdd 0).trans_eq (by simpa using hnorm 0)) (le_ciInf fun n ↦ ?_)
    rw [hnorm n]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · intro m n hne
    dsimp only [w]
    rw [inner_smul_left, inner_smul_right, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne hne]
    simp
  · intro B hB
    obtain ⟨n, hn⟩ := exists_nat_gt B
    have hle := IsBesselFamily.norm_sq_le hB n
    rw [hnorm n] at hle
    have h1 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  · intro hw
    obtain ⟨N, Q, _, _, huniv, hparts⟩ := isFiniteUnionOfRieszSequences_iff.mp hw
    have hinf : ∃ j : Fin N, (Q j).Infinite := by
      by_contra hfin
      push Not at hfin
      have hU_fin : (⋃ j, Q j).Finite := Set.finite_iUnion hfin
      rw [huniv] at hU_fin
      exact Set.infinite_univ hU_fin
    obtain ⟨j, hj_inf⟩ := hinf
    obtain ⟨A, B, hr⟩ := hparts j
    obtain ⟨M, hM⟩ := exists_nat_gt B
    obtain ⟨n, hnQ, hn_ge⟩ := hj_inf.exists_notMem_finset (Finset.range (M + 1))
    have hMn : M < n := by
      by_contra hle
      exact hn_ge (Finset.mem_range.mpr (by omega))
    have hle := hr.norm_sum_sq_le {⟨n, hnQ⟩} (fun _ ↦ (1 : 𝕜))
    simp only [Finset.sum_singleton, one_smul, norm_one, one_pow, mul_one, hnorm n] at hle
    have hBn : B < ((n : ℝ) + 1) ^ 2 := by
      have hn_real : (M : ℝ) < (n : ℝ) := by exact_mod_cast hMn
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    linarith

end BaseAndSharpness

/-! ### Canonical dual-frame Feichtinger corollary -/

section DualCorollary

/-- The canonical dual family `hf.dualFamily` of any `(A, B)`-Hilbert frame `v` (`[Nonempty ι]`)
with `0 < ⨅ i, ‖v i‖` is also a finite union of Riesz sequences. -/
theorem IsHilbertFrame.dualFamily_isFiniteUnionOfRieszSequences
    {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] [Nonempty ι] {v : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 v A B) (hb : 0 < ⨅ i : ι, ‖v i‖) :
    IsFiniteUnionOfRieszSequences 𝕜 hf.dualFamily :=
  marcusSpielmanSrivastava_feichtinger 𝕜 hf.isHilbertFrame_dualFamily
    (IsHilbertFrame.pos_iInf_norm_dualFamily hf hb)

end DualCorollary

end PaperLib.InnerProductSpace
