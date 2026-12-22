module

public import PaperLib.Analysis.InnerProductSpace.FusionFrame.Defs

/-!
# Fusion Frames: Local-to-Global Theorem and Fusion Frame Systems

Local-to-global frame theory for weighted subspace families `(V i, v i)` equipped with local
vector families `φ i : J i → V i` over an `RCLike` scalar field `𝕜` with arbitrary index types
`ι` and `J i`: monotonicity and uniformization of Hilbert frame bounds, the global vector family
`globalFrame V v φ` over `Σ i, J i`, the Casazza–Kutyniok local-to-global frame equivalence and
quantitative bound transfers, the `IsFusionFrameSystemWithBounds` and `IsFusionFrameSystem`
predicates, and a concrete non-tight witness on `EuclideanSpace ℂ (Fin 2)` under standard Lean
axioms.

## Main declarations

- Frame bound monotonicity (`PaperLib.InnerProductSpace`): `IsHilbertFrame.mono`,
  `isHilbertFrame_uniform_of_per_index`, `forall_isHilbertFrame_iInf_iSup`.
- Global vector family (`PaperLib.InnerProductSpace`): `globalFrame`, `globalFrame_def`,
  `globalFrame_apply`, `inner_globalFrame_eq`, `norm_inner_globalFrame_sq`.
- Local-to-global theorem (`PaperLib.InnerProductSpace`):
  `isHilbertFrame_globalFrame_of_isFusionFrameWithBounds`,
  `isFusionFrameWithBounds_of_isHilbertFrame_globalFrame`,
  `isFusionFrame_iff_isHilbertFrame_globalFrame`,
  `isHilbertFrame_globalFrame_of_per_index`,
  `isFusionFrame_iff_isHilbertFrame_globalFrame_of_per_index`,
  `isHilbertFrame_globalFrame_of_isFusionFrameWithBounds_iInf_iSup`,
  `isFusionFrameWithBounds_of_isHilbertFrame_globalFrame_iInf_iSup`,
  `isFusionFrame_iff_isHilbertFrame_globalFrame_iInf_iSup`.
- Fusion frame systems and witness (`PaperLib.InnerProductSpace`):
  `IsFusionFrameSystemWithBounds`, `isFusionFrameSystemWithBounds_def`,
  `isFusionFrameSystemWithBounds_iff`, `IsFusionFrameSystemWithBounds.isFusionFrame`,
  `IsFusionFrameSystemWithBounds.weight_pos`, `IsFusionFrameSystemWithBounds.lower_pos`,
  `IsFusionFrameSystemWithBounds.le`, `IsFusionFrameSystemWithBounds.upper_pos`,
  `IsFusionFrameSystemWithBounds.localFrame`, `IsFusionFrameSystemWithBounds.mono`,
  `IsFusionFrameSystemWithBounds.isHilbertFrame_globalFrame`,
  `IsFusionFrameSystemWithBounds.exists_isHilbertFrame_globalFrame`, `IsFusionFrameSystem`,
  `isFusionFrameSystem_def`, `isFusionFrameSystem_iff`,
  `IsFusionFrameSystemWithBounds.isFusionFrameSystem`, `IsFusionFrameSystem.isFusionFrame`,
  `IsFusionFrameSystem.weight_pos`, `IsFusionFrameSystem.exists_localFrame_bounds`,
  `IsFusionFrameSystem.exists_isHilbertFrame_globalFrame`,
  `exists_fusionFrameSystemWithBounds_euclideanFinTwo`.

## References

* P. G. Casazza and G. Kutyniok, *Frames of subspaces*, Contemp. Math. **345** (2004), 87–113,
  `doi:10.1090/conm/345/06242`.
* P. G. Casazza, M. Fickus, D. G. Mixon, Y. Wang, and Z. Zhou, *Constructing tight fusion frames*,
  Appl. Comput. Harmon. Anal. **30** (2011), 175–187, `doi:10.1016/j.acha.2010.05.002`.
* G. Kutyniok, A. Pezeshki, R. Calderbank, and T. Liu, *Robust dimension reduction, fusion frames,
  and Grassmannian packings*, Appl. Comput. Harmon. Anal. **26** (2009), 64–76,
  `doi:10.1016/j.acha.2008.03.001`.
* Lukas Köhldorfer, Peter Balazs, *On the relation of the frame-related operators of fusion
  frame systems*, arXiv:2303.15129 (2023) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped InnerProductSpace ComplexConjugate

section FusionFrameLocalGlobal
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### Monotonicity and uniformization of Hilbert frame bounds -/

section FrameMonotonicity

variable {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- Widening the bounds of an `(A, B)`-Hilbert frame to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsHilbertFrame.mono {ψ : κ → E} {A B A' B' : ℝ}
    (hψ : IsHilbertFrame 𝕜 ψ A B) (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    IsHilbertFrame 𝕜 ψ A' B' := by
  rw [isHilbertFrame_iff] at hψ ⊢
  refine ⟨hA', hAA'.trans (hψ.2.1.trans hBB'), fun x ↦ ⟨(hψ.2.2 x).1, ?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hAA' (sq_nonneg ‖x‖)).trans (hψ.2.2 x).2.1
  · exact (hψ.2.2 x).2.2.trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))

/-- Passing from per-index local frame bounds `A_i i, B_i i` to common bounds `A ≤ A_i i`,
`B_i i ≤ B` with `0 < A`. -/
theorem isHilbertFrame_uniform_of_per_index {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    {J : ι → Type*} {φ : ∀ i, J i → F i} {A B : ℝ} {A_i B_i : ι → ℝ}
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA : 0 < A) (hA_le : ∀ i, A ≤ A_i i) (hB_ge : ∀ i, B_i i ≤ B) :
    ∀ i, IsHilbertFrame 𝕜 (φ i) A B :=
  fun i ↦ IsHilbertFrame.mono (hφ i) hA (hA_le i) (hB_ge i)

/-- Bounded per-index frame bounds `A_i i, B_i i` with `0 < ⨅ i, A_i i` yield uniform local
frame bounds `(⨅ i, A_i i, ⨆ i, B_i i)`. -/
theorem forall_isHilbertFrame_iInf_iSup {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    {J : ι → Type*} {φ : ∀ i, J i → F i} {A_i B_i : ι → ℝ}
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_pos : 0 < ⨅ i, A_i i) (hA_bdd : BddBelow (Set.range A_i))
    (hB_bdd : BddAbove (Set.range B_i)) :
    ∀ i, IsHilbertFrame 𝕜 (φ i) (⨅ k, A_i k) (⨆ k, B_i k) :=
  isHilbertFrame_uniform_of_per_index hφ hA_pos (fun i ↦ ciInf_le hA_bdd i)
    (fun i ↦ le_ciSup hB_bdd i)

private lemma iInf_le_iSup_of_isHilbertFrame [Nonempty ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    {J : ι → Type*} {φ : ∀ i, J i → F i} {A_i B_i : ι → ℝ}
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_bdd : BddBelow (Set.range A_i)) (hB_bdd : BddAbove (Set.range B_i)) :
    (⨅ i, A_i i) ≤ ⨆ i, B_i i := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (ciInf_le hA_bdd i₀).trans
    (((isHilbertFrame_iff.mp (hφ i₀)).2.1).trans (le_ciSup hB_bdd i₀))

end FrameMonotonicity

/-! ### Global vector family and Casazza–Kutyniok local-to-global theorem -/

section GlobalFrame

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The global vector family `p ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)` over `Σ i, J i` associated with
a weighted subspace family `(V, v)` and local families `φ i`. -/
def globalFrame (V : ι → Submodule 𝕜 H) (v : ι → ℝ) {J : ι → Type*}
    (φ : ∀ i, J i → V i) : (Σ i, J i) → H :=
  fun p ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H)

/-- Definitional equation for `PaperLib.InnerProductSpace.globalFrame`. -/
theorem globalFrame_def (V : ι → Submodule 𝕜 H) (v : ι → ℝ) {J : ι → Type*}
    (φ : ∀ i, J i → V i) : globalFrame V v φ = fun p ↦ (v p.1 : 𝕜) • (φ p.1 p.2 : H) := by rfl

/-- Pointwise evaluation `globalFrame V v φ p = (v p.1 : 𝕜) • (φ p.1 p.2 : H)`. -/
@[grind =] theorem globalFrame_apply (V : ι → Submodule 𝕜 H) (v : ι → ℝ) {J : ι → Type*}
    (φ : ∀ i, J i → V i) (p : Σ i, J i) :
    globalFrame V v φ p = (v p.1 : 𝕜) • (φ p.1 p.2 : H) := by rfl

section Projection

variable (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)] (v : ι → ℝ)
variable {J : ι → Type*} (φ : ∀ i, J i → V i)

/-- Fundamental inner-product identity
`⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 = (v i : 𝕜) * ⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜`. -/
theorem inner_globalFrame_eq (i : ι) (j : J i) (f : H) :
    ⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜 =
      (v i : 𝕜) * ⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜 := by
  rw [globalFrame_apply, inner_smul_left, RCLike.conj_ofReal]
  congr 1
  have horth : ⟪(φ i j : H), f - (V i).starProjection f⟫_𝕜 = 0 :=
    inner_eq_zero_symm.mp ((V i).starProjection_inner_eq_zero f (φ i j : H) (φ i j).property)
  rw [inner_sub_right, sub_eq_zero] at horth
  dsimp only
  rw [← Submodule.coe_orthogonalProjectionOnto_apply] at horth
  exact horth

/-- Squared inner-product identity for `globalFrame` via orthogonal projection onto `V i`. -/
theorem norm_inner_globalFrame_sq (i : ι) (j : J i) (f : H) :
    ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2 =
      v i ^ 2 * ‖⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜‖ ^ 2 := by
  rw [inner_globalFrame_eq, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs]

end Projection

section LocalToGlobal

variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
variable {J : ι → Type*} {φ : ∀ i, J i → V i} {A B A_V B_V A_g B_g : ℝ}

private lemma local_fiber_norm_sq_bounds (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) A B)
    (f : H) (i : ι) :
    Summable (fun j : J i ↦ ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) ∧
      A * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) ≤
        (∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) ∧
      (∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) ≤
        B * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := by
  have hfi := (isHilbertFrame_iff.mp (hφ i)).2.2 ((V i).orthogonalProjectionOnto f)
  have hnorm_proj : ‖(V i).orthogonalProjectionOnto f‖ = ‖(V i).starProjection f‖ := by
    rw [← Submodule.coe_orthogonalProjectionOnto_apply]; rfl
  rw [hnorm_proj] at hfi
  have hsum : Summable (fun j : J i ↦ ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) := by
    simpa only [norm_inner_globalFrame_sq] using hfi.1.mul_left (v i ^ 2)
  have htsum : (∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) =
      v i ^ 2 * ∑' j : J i, ‖⟪φ i j, (V i).orthogonalProjectionOnto f⟫_𝕜‖ ^ 2 := by
    simp_rw [norm_inner_globalFrame_sq, tsum_mul_left]
  refine ⟨hsum, ?_, ?_⟩
  · rw [htsum, mul_left_comm]; exact mul_le_mul_of_nonneg_left hfi.2.1 (sq_nonneg _)
  · rw [htsum, mul_left_comm]; exact mul_le_mul_of_nonneg_left hfi.2.2 (sq_nonneg _)

/-- Casazza–Kutyniok local-to-global frame theorem (forward direction): if `(V, v)` is an
`(A_V, B_V)`-fusion frame and each `φ i` is an `(A, B)`-Hilbert frame for `V i` (`0 < A ≤ B`),
then `globalFrame V v φ` is an `(A_V * A, B_V * B)`-Hilbert frame for `H`. -/
theorem isHilbertFrame_globalFrame_of_isFusionFrameWithBounds
    (hV : IsFusionFrameWithBounds V v A_V B_V) (hA : 0 < A) (hAB : A ≤ B)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) A B) :
    IsHilbertFrame 𝕜 (globalFrame V v φ) (A_V * A) (B_V * B) := by
  refine isHilbertFrame_iff.mpr ⟨mul_pos hV.lower_pos hA,
    mul_le_mul hV.le hAB hA.le hV.upper_pos.le, fun f ↦ ?_⟩
  have hfib : ∀ i, Summable (fun j : J i ↦ ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) :=
    fun i ↦ (local_fiber_norm_sq_bounds hφ f i).1
  have hB_nonneg : 0 ≤ B := (hA.trans_le hAB).le
  have hsum_s : Summable (fun i ↦ ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _)
      (fun i ↦ (local_fiber_norm_sq_bounds hφ f i).2.2) ((hV.summable f).mul_left B)
  have hsum_g : Summable (fun p : Σ i, J i ↦ ‖⟪globalFrame V v φ p, f⟫_𝕜‖ ^ 2) :=
    (summable_sigma_of_nonneg fun _ ↦ sq_nonneg _).mpr ⟨hfib, hsum_s⟩
  have htsum_eq : (∑' p : Σ i, J i, ‖⟪globalFrame V v φ p, f⟫_𝕜‖ ^ 2) =
      ∑' i, ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2 :=
    hsum_g.tsum_sigma' hfib
  refine ⟨hsum_g, ?_, ?_⟩
  · rw [htsum_eq]
    calc A_V * A * ‖f‖ ^ 2 = A * (A_V * ‖f‖ ^ 2) := by ring
      _ ≤ A * ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (hV.lower_le f) hA.le
      _ = ∑' i, A * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := tsum_mul_left.symm
      _ ≤ ∑' i, ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2 :=
        ((hV.summable f).mul_left A).tsum_le_tsum
          (fun i ↦ (local_fiber_norm_sq_bounds hφ f i).2.1) hsum_s
  · rw [htsum_eq]
    calc (∑' i, ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2)
        ≤ ∑' i, B * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
          hsum_s.tsum_le_tsum (fun i ↦ (local_fiber_norm_sq_bounds hφ f i).2.2)
            ((hV.summable f).mul_left B)
      _ = B * ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2 := tsum_mul_left
      _ ≤ B * (B_V * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left (hV.le_upper f) hB_nonneg
      _ = B_V * B * ‖f‖ ^ 2 := by ring

/-- Casazza–Kutyniok local-to-global frame theorem (converse direction): if `∀ i, 0 < v i`,
each `φ i` is an `(A, B)`-Hilbert frame for `V i` (`0 < A ≤ B`), and `globalFrame V v φ` is an
`(A_g, B_g)`-Hilbert frame for `H`, then `(V, v)` is an `(A_g / B, B_g / A)`-fusion frame for `H`.
-/
theorem isFusionFrameWithBounds_of_isHilbertFrame_globalFrame
    (hv : ∀ i, 0 < v i) (hA : 0 < A) (hAB : A ≤ B) (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) A B)
    (hg : IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g) :
    IsFusionFrameWithBounds V v (A_g / B) (B_g / A) := by
  have hg_pos : 0 < A_g := (isHilbertFrame_iff.mp hg).1
  have hg_le : A_g ≤ B_g := (isHilbertFrame_iff.mp hg).2.1
  have hB : 0 < B := hA.trans_le hAB
  have hlow_le : A_g / B ≤ B_g / A :=
    (div_le_div_iff_of_pos_right hB).mpr hg_le |>.trans
      (div_le_div_of_nonneg_left (hg_pos.le.trans hg_le) hA hAB)
  refine isFusionFrameWithBounds_iff.mpr ⟨hv, div_pos hg_pos hB, hlow_le, fun f ↦ ?_⟩
  have hgf := (isHilbertFrame_iff.mp hg).2.2 f
  have hsig := (summable_sigma_of_nonneg fun p : Σ i, J i ↦
    sq_nonneg ‖⟪globalFrame V v φ p, f⟫_𝕜‖).mp hgf.1
  have hsum_s : Summable (fun i ↦ ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2) := hsig.2
  have htsum_eq : (∑' p : Σ i, J i, ‖⟪globalFrame V v φ p, f⟫_𝕜‖ ^ 2) =
      ∑' i, ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2 :=
    hgf.1.tsum_sigma' hsig.1
  have hsum_V : Summable (fun i ↦ v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (fun i ↦ (le_inv_mul_iff₀ hA).mpr (local_fiber_norm_sq_bounds hφ f i).2.1)
      (hsum_s.mul_left A⁻¹)
  refine ⟨hsum_V, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    calc A_g * ‖f‖ ^ 2 ≤ ∑' p : Σ i, J i, ‖⟪globalFrame V v φ p, f⟫_𝕜‖ ^ 2 := hgf.2.1
      _ = ∑' i, ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2 := htsum_eq
      _ ≤ ∑' i, B * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) :=
        hsum_s.tsum_le_tsum (fun i ↦ (local_fiber_norm_sq_bounds hφ f i).2.2) (hsum_V.mul_left B)
      _ = (∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) * B := by rw [tsum_mul_left, mul_comm]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hA, mul_comm _ A]
    calc A * ∑' i, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2
        = ∑' i, A * (v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) := tsum_mul_left.symm
      _ ≤ ∑' i, ∑' j : J i, ‖⟪globalFrame V v φ ⟨i, j⟩, f⟫_𝕜‖ ^ 2 :=
        (hsum_V.mul_left A).tsum_le_tsum
          (fun i ↦ (local_fiber_norm_sq_bounds hφ f i).2.1) hsum_s
      _ = ∑' p : Σ i, J i, ‖⟪globalFrame V v φ p, f⟫_𝕜‖ ^ 2 := htsum_eq.symm
      _ ≤ B_g * ‖f‖ ^ 2 := hgf.2.2

/-- Casazza–Kutyniok local-to-global equivalence: assuming `∀ i, 0 < v i` and uniform local frame
bounds `0 < A ≤ B`, `(V, v)` is a fusion frame iff `globalFrame V v φ` is a Hilbert frame. -/
theorem isFusionFrame_iff_isHilbertFrame_globalFrame
    (hv : ∀ i, 0 < v i) (hA : 0 < A) (hAB : A ≤ B) (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) A B) :
    IsFusionFrame V v ↔ ∃ A_g B_g, IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g :=
  ⟨fun hV ↦
    let ⟨_, _, hVB⟩ := isFusionFrame_iff.mp hV
    ⟨_, _, isHilbertFrame_globalFrame_of_isFusionFrameWithBounds hVB hA hAB hφ⟩,
    fun ⟨_, _, hg⟩ ↦ isFusionFrame_iff.mpr
      ⟨_, _, isFusionFrameWithBounds_of_isHilbertFrame_globalFrame hv hA hAB hφ hg⟩⟩

/-- Per-index local-to-global frame bounds with `0 < A ≤ A_i i`, `B_i i ≤ B`, and `A ≤ B`. -/
theorem isHilbertFrame_globalFrame_of_per_index {A_i B_i : ι → ℝ}
    (hV : IsFusionFrameWithBounds V v A_V B_V)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA : 0 < A) (hA_le : ∀ i, A ≤ A_i i) (hB_ge : ∀ i, B_i i ≤ B) (hAB : A ≤ B) :
    IsHilbertFrame 𝕜 (globalFrame V v φ) (A_V * A) (B_V * B) :=
  isHilbertFrame_globalFrame_of_isFusionFrameWithBounds hV hA hAB
    (isHilbertFrame_uniform_of_per_index hφ hA hA_le hB_ge)

/-- Per-index Casazza–Kutyniok local-to-global equivalence. -/
theorem isFusionFrame_iff_isHilbertFrame_globalFrame_of_per_index {A_i B_i : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA : 0 < A) (hA_le : ∀ i, A ≤ A_i i) (hB_ge : ∀ i, B_i i ≤ B) (hAB : A ≤ B) :
    IsFusionFrame V v ↔ ∃ A_g B_g, IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g :=
  isFusionFrame_iff_isHilbertFrame_globalFrame hv hA hAB
    (isHilbertFrame_uniform_of_per_index hφ hA hA_le hB_ge)

/-- Casazza–Kutyniok forward bound with `A = ⨅ i, A_i i` and `B = ⨆ i, B_i i`. -/
theorem isHilbertFrame_globalFrame_of_isFusionFrameWithBounds_iInf_iSup [Nonempty ι]
    {A_i B_i : ι → ℝ} (hV : IsFusionFrameWithBounds V v A_V B_V)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_pos : 0 < ⨅ i, A_i i) (hA_bdd : BddBelow (Set.range A_i))
    (hB_bdd : BddAbove (Set.range B_i)) :
    IsHilbertFrame 𝕜 (globalFrame V v φ) (A_V * ⨅ i, A_i i) (B_V * ⨆ i, B_i i) :=
  isHilbertFrame_globalFrame_of_isFusionFrameWithBounds hV hA_pos
    (iInf_le_iSup_of_isHilbertFrame hφ hA_bdd hB_bdd)
    (forall_isHilbertFrame_iInf_iSup hφ hA_pos hA_bdd hB_bdd)

/-- Casazza–Kutyniok converse bound with `A = ⨅ i, A_i i` and `B = ⨆ i, B_i i`. -/
theorem isFusionFrameWithBounds_of_isHilbertFrame_globalFrame_iInf_iSup [Nonempty ι]
    {A_i B_i : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_pos : 0 < ⨅ i, A_i i) (hA_bdd : BddBelow (Set.range A_i))
    (hB_bdd : BddAbove (Set.range B_i))
    (hg : IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g) :
    IsFusionFrameWithBounds V v (A_g / ⨆ i, B_i i) (B_g / ⨅ i, A_i i) :=
  isFusionFrameWithBounds_of_isHilbertFrame_globalFrame hv hA_pos
    (iInf_le_iSup_of_isHilbertFrame hφ hA_bdd hB_bdd)
    (forall_isHilbertFrame_iInf_iSup hφ hA_pos hA_bdd hB_bdd) hg

/-- Casazza–Kutyniok local-to-global equivalence with `0 < ⨅ i, A_i i` and `⨆ i, B_i i < ∞`
on a nonempty index type `ι`. -/
theorem isFusionFrame_iff_isHilbertFrame_globalFrame_iInf_iSup [Nonempty ι]
    {A_i B_i : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hφ : ∀ i, IsHilbertFrame 𝕜 (φ i) (A_i i) (B_i i))
    (hA_pos : 0 < ⨅ i, A_i i) (hA_bdd : BddBelow (Set.range A_i))
    (hB_bdd : BddAbove (Set.range B_i)) :
    IsFusionFrame V v ↔ ∃ A_g B_g, IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g :=
  isFusionFrame_iff_isHilbertFrame_globalFrame hv hA_pos
    (iInf_le_iSup_of_isHilbertFrame hφ hA_bdd hB_bdd)
    (forall_isHilbertFrame_iInf_iSup hφ hA_pos hA_bdd hB_bdd)

end LocalToGlobal

end GlobalFrame

/-! ### Fusion frame system predicates and concrete witness -/

section FusionFrameSystemPredicates

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {V : ι → Submodule 𝕜 H} [∀ i, CompleteSpace (V i)] {v : ι → ℝ}
variable {J : ι → Type*} {φ : ∀ i, J i → V i} {A B A' B' A_V B_V : ℝ}

/-- A triple `(V, v, φ)` is a **fusion frame system with common local bounds `(A, B)`** if
`(V, v)` is a fusion frame, `0 < A ≤ B`, and every `φ i` is an `(A, B)`-Hilbert frame for `V i`.
-/
def IsFusionFrameSystemWithBounds (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) {J : ι → Type*} (φ : ∀ i, J i → V i) (A B : ℝ) : Prop :=
  IsFusionFrame V v ∧ 0 < A ∧ A ≤ B ∧ ∀ i, IsHilbertFrame 𝕜 (φ i) A B

/-- Definitional equation for `PaperLib.InnerProductSpace.IsFusionFrameSystemWithBounds`. -/
theorem isFusionFrameSystemWithBounds_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) {J : ι → Type*} (φ : ∀ i, J i → V i) (A B : ℝ) :
    IsFusionFrameSystemWithBounds V v φ A B =
      (IsFusionFrame V v ∧ 0 < A ∧ A ≤ B ∧ ∀ i, IsHilbertFrame 𝕜 (φ i) A B) := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsFusionFrameSystemWithBounds`. -/
@[grind =] theorem isFusionFrameSystemWithBounds_iff :
    IsFusionFrameSystemWithBounds V v φ A B ↔
      IsFusionFrame V v ∧ 0 < A ∧ A ≤ B ∧ ∀ i, IsHilbertFrame 𝕜 (φ i) A B := by rfl

/-- Underlying fusion frame property of a fusion frame system with bounds `(A, B)`. -/
theorem IsFusionFrameSystemWithBounds.isFusionFrame
    (h : IsFusionFrameSystemWithBounds V v φ A B) : IsFusionFrame V v := h.1

/-- Positivity of the weights `v i` of a fusion frame system with bounds `(A, B)`. -/
theorem IsFusionFrameSystemWithBounds.weight_pos
    (h : IsFusionFrameSystemWithBounds V v φ A B) (i : ι) : 0 < v i := h.isFusionFrame.weight_pos i

/-- Positivity of the common lower local frame bound `A`. -/
theorem IsFusionFrameSystemWithBounds.lower_pos
    (h : IsFusionFrameSystemWithBounds V v φ A B) : 0 < A := h.2.1

/-- Ordering `A ≤ B` between the common local frame bounds. -/
theorem IsFusionFrameSystemWithBounds.le
    (h : IsFusionFrameSystemWithBounds V v φ A B) : A ≤ B := h.2.2.1

/-- Positivity of the common upper local frame bound `B`. -/
theorem IsFusionFrameSystemWithBounds.upper_pos
    (h : IsFusionFrameSystemWithBounds V v φ A B) : 0 < B := h.lower_pos.trans_le h.le

/-- Each local family `φ i` is an `(A, B)`-Hilbert frame for `V i`. -/
theorem IsFusionFrameSystemWithBounds.localFrame
    (h : IsFusionFrameSystemWithBounds V v φ A B) (i : ι) : IsHilbertFrame 𝕜 (φ i) A B := h.2.2.2 i

/-- Widening the common local bounds of a fusion frame system to `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsFusionFrameSystemWithBounds.mono
    (h : IsFusionFrameSystemWithBounds V v φ A B) (hA' : 0 < A') (hAA' : A' ≤ A) (hBB' : B ≤ B') :
    IsFusionFrameSystemWithBounds V v φ A' B' :=
  ⟨h.isFusionFrame, hA', hAA'.trans (h.le.trans hBB'),
    fun i ↦ IsHilbertFrame.mono (h.localFrame i) hA' hAA' hBB'⟩

/-- Quantitative local-to-global frame bounds for a fusion frame system. -/
theorem IsFusionFrameSystemWithBounds.isHilbertFrame_globalFrame
    (h : IsFusionFrameSystemWithBounds V v φ A B) (hV : IsFusionFrameWithBounds V v A_V B_V) :
    IsHilbertFrame 𝕜 (globalFrame V v φ) (A_V * A) (B_V * B) :=
  isHilbertFrame_globalFrame_of_isFusionFrameWithBounds hV h.lower_pos h.le h.localFrame

/-- Existence of global Hilbert frame bounds for `globalFrame V v φ`. -/
theorem IsFusionFrameSystemWithBounds.exists_isHilbertFrame_globalFrame
    (h : IsFusionFrameSystemWithBounds V v φ A B) :
    ∃ A_g B_g, IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g :=
  let ⟨_, _, hV⟩ := isFusionFrame_iff.mp h.isFusionFrame
  ⟨_, _, h.isHilbertFrame_globalFrame hV⟩

/-- A triple `(V, v, φ)` is a **fusion frame system** for `H` if `(V, v)` is a fusion frame and
the local frames `φ i` admit common local Hilbert frame bounds `0 < A ≤ B`. -/
def IsFusionFrameSystem (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) {J : ι → Type*} (φ : ∀ i, J i → V i) : Prop :=
  ∃ A B, IsFusionFrameSystemWithBounds V v φ A B

/-- Definitional equation for `PaperLib.InnerProductSpace.IsFusionFrameSystem`. -/
theorem isFusionFrameSystem_def (V : ι → Submodule 𝕜 H) [∀ i, CompleteSpace (V i)]
    (v : ι → ℝ) {J : ι → Type*} (φ : ∀ i, J i → V i) :
    IsFusionFrameSystem V v φ = ∃ A B, IsFusionFrameSystemWithBounds V v φ A B := by rfl

/-- Characterization of `PaperLib.InnerProductSpace.IsFusionFrameSystem`. -/
@[grind =] theorem isFusionFrameSystem_iff :
    IsFusionFrameSystem V v φ ↔ ∃ A B, IsFusionFrameSystemWithBounds V v φ A B := by rfl

/-- Every fusion frame system with bounds `(A, B)` is a fusion frame system. -/
theorem IsFusionFrameSystemWithBounds.isFusionFrameSystem
    (h : IsFusionFrameSystemWithBounds V v φ A B) : IsFusionFrameSystem V v φ := ⟨A, B, h⟩

/-- Underlying fusion frame property of a fusion frame system. -/
theorem IsFusionFrameSystem.isFusionFrame (h : IsFusionFrameSystem V v φ) : IsFusionFrame V v :=
  let ⟨_, _, hS⟩ := h; hS.isFusionFrame

/-- Positivity of the weights `v i` of a fusion frame system. -/
theorem IsFusionFrameSystem.weight_pos (h : IsFusionFrameSystem V v φ) (i : ι) : 0 < v i :=
  h.isFusionFrame.weight_pos i

/-- Every local family `φ i` of a fusion frame system is a Hilbert frame for `V i`. -/
theorem IsFusionFrameSystem.exists_localFrame_bounds (h : IsFusionFrameSystem V v φ) (i : ι) :
    ∃ A B, IsHilbertFrame 𝕜 (φ i) A B :=
  let ⟨A, B, hS⟩ := h; ⟨A, B, hS.localFrame i⟩

/-- The global family `globalFrame V v φ` of a fusion frame system is a Hilbert frame for `H`. -/
theorem IsFusionFrameSystem.exists_isHilbertFrame_globalFrame (h : IsFusionFrameSystem V v φ) :
    ∃ A_g B_g, IsHilbertFrame 𝕜 (globalFrame V v φ) A_g B_g :=
  let ⟨_, _, hS⟩ := h; hS.exists_isHilbertFrame_globalFrame

end FusionFrameSystemPredicates

section Witness

/-- Concrete non-tight fusion frame system witness on `EuclideanSpace ℂ (Fin 2)` built from the
two proper coordinate subspaces `ℂ ∙ e₀` and `ℂ ∙ e₁`, weights `![1, 2]`, and dependent local
index types `Fin (i.val + 1)`, yielding `(1, 4)`-fusion frame bounds, `(1, 2)`-local frame bounds,
and `(1, 8)`-global Hilbert frame bounds. -/
theorem exists_fusionFrameSystemWithBounds_euclideanFinTwo :
    ∃ (V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2)))
      (_ : ∀ i, CompleteSpace (V i)) (v : Fin 2 → ℝ) (J : Fin 2 → Type)
      (φ : ∀ i, J i → V i),
      (∀ i, V i ≠ ⊥ ∧ V i ≠ ⊤) ∧
      IsFusionFrameWithBounds V v 1 4 ∧
      IsFusionFrameSystemWithBounds V v φ 1 2 ∧
      IsHilbertFrame ℂ (globalFrame V v φ) 1 8 := by
  let e : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℂ
  let V : Fin 2 → Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := fun i ↦ ℂ ∙ e i
  let v : Fin 2 → ℝ := ![1, 2]
  let J : Fin 2 → Type := fun i ↦ Fin (i.val + 1)
  let φ : ∀ i, J i → V i := fun i _ ↦ ⟨e i, Submodule.mem_span_singleton_self (e i)⟩
  have he_inner := orthonormal_iff_ite.mp e.orthonormal
  have hproper : ∀ i, V i ≠ ⊥ ∧ V i ≠ ⊤ := by
    intro i
    refine ⟨fun hbot ↦ ?_, fun htop ↦ ?_⟩
    · have he0 : e i ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin 2))) :=
        hbot ▸ Submodule.mem_span_singleton_self (e i)
      rw [Submodule.mem_bot] at he0
      have hnorm : ‖e i‖ = 1 := e.orthonormal.1 i
      simp [he0] at hnorm
    · let k : Fin 2 := if i = 0 then 1 else 0
      have hik : i ≠ k := by fin_cases i <;> decide
      have hmem : e k ∈ V i := htop ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
      have horth : ⟪e i, e k⟫_ℂ = 0 := by simp [he_inner, hik]
      rw [← hc, inner_smul_right] at horth
      have hc0 : c = 0 := by simpa [he_inner] using horth
      have hek0 : e k = 0 := by simpa [hc0] using hc.symm
      have hnorm : ‖e k‖ = 1 := e.orthonormal.1 k
      simp [hek0] at hnorm
  have hV_onb : IsOrthonormalFusionBasis V := by
    refine isOrthonormalFusionBasis_iff.mpr ⟨fun i k hik x hx y hy ↦ ?_, ?_⟩
    · obtain ⟨cx, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨cy, rfl⟩ := Submodule.mem_span_singleton.mp hy
      simp [inner_smul_left, inner_smul_right, he_inner, hik.symm]
    · have hspan : ⨆ i, V i = ⊤ := by
        rw [← Submodule.span_range_eq_iSup, ← OrthonormalBasis.coe_toBasis]
        exact e.toBasis.span_eq
      exact eq_top_iff.mpr fun x hx ↦ Submodule.le_topologicalClosure _ (hspan ▸ hx)
  have hV_pars : IsParsevalFusionFrame V (fun _ ↦ 1) := hV_onb.isParsevalFusionFrame
  have hV : IsFusionFrameWithBounds V v 1 4 := by
    refine isFusionFrameWithBounds_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> norm_num [v], zero_lt_one, by norm_num, fun f ↦ ?_⟩
    have hpars := hV_pars.tsum_eq f
    rw [tsum_fintype, Fin.sum_univ_two] at hpars
    simp only [one_pow, one_mul] at hpars
    have hsum_v : (∑' i : Fin 2, v i ^ 2 * ‖(V i).starProjection f‖ ^ 2) =
        ‖(V 0).starProjection f‖ ^ 2 + 4 * ‖(V 1).starProjection f‖ ^ 2 := by
      rw [tsum_fintype, Fin.sum_univ_two]
      norm_num [v]
    have h0 : 0 ≤ ‖(V 0).starProjection f‖ ^ 2 := sq_nonneg _
    have h1 : 0 ≤ ‖(V 1).starProjection f‖ ^ 2 := sq_nonneg _
    exact ⟨Summable.of_finite, by linarith, by linarith⟩
  have hφ : ∀ i, IsHilbertFrame ℂ (φ i) 1 2 := by
    intro i
    have hi_tight : IsHilbertFrame ℂ (φ i) (i.val + 1 : ℝ) (i.val + 1 : ℝ) := by
      refine isHilbertFrame_iff.mpr ⟨by positivity, le_rfl, fun x ↦ ?_⟩
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.property
      have hx_norm : ‖x‖ ^ 2 = ‖c‖ ^ 2 := by
        change ‖(x : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = ‖c‖ ^ 2
        rw [← hc, norm_smul, e.orthonormal.1 i, mul_one]
      have hinner : ∀ j : J i, ‖⟪φ i j, x⟫_ℂ‖ ^ 2 = ‖c‖ ^ 2 := by
        intro j
        change ‖⟪e i, (x : EuclideanSpace ℂ (Fin 2))⟫_ℂ‖ ^ 2 = ‖c‖ ^ 2
        rw [← hc, inner_smul_right]
        simp
      have htsum : (∑' j : J i, ‖⟪φ i j, x⟫_ℂ‖ ^ 2) = (i.val + 1 : ℝ) * ‖x‖ ^ 2 := by
        rw [tsum_fintype]
        simp_rw [hinner, ← hx_norm]
        simp [J]
      exact ⟨Summable.of_finite, htsum.ge, htsum.le⟩
    have hle1 : (1 : ℝ) ≤ (i.val + 1 : ℝ) := by linarith
    have hle2 : (i.val + 1 : ℝ) ≤ 2 := by
      have hi2 : i.val < 2 := i.isLt
      have hi_le : i.val ≤ 1 := Nat.lt_succ_iff.mp hi2
      exact_mod_cast Nat.succ_le_succ hi_le
    exact IsHilbertFrame.mono hi_tight zero_lt_one hle1 hle2
  have hSys : IsFusionFrameSystemWithBounds V v φ 1 2 :=
    isFusionFrameSystemWithBounds_iff.mpr ⟨hV.isFusionFrame, zero_lt_one, by norm_num, hφ⟩
  have hGlob : IsHilbertFrame ℂ (globalFrame V v φ) 1 8 := by
    convert hSys.isHilbertFrame_globalFrame hV <;> norm_num
  exact ⟨V, inferInstance, v, J, φ, hproper, hV, hSys, hGlob⟩

end Witness

end PaperLib.InnerProductSpace
end FusionFrameLocalGlobal

end
