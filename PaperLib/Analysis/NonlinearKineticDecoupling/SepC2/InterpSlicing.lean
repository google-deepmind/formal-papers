module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.FubiniSlicing
public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.WeightedAverages

import PaperLib.Analysis.HarmonicAnalysis.FlatDecoupling

/-!
# Model Decoupling Interpolation, Affine Subspace Slicing, and Telescoping

Reusable $\ell^p(L^p)$ decoupling infrastructure bridging critical model decoupling
(`ModelDecouplingProp m`) with lower-dimensional narrow-hyperplane induction and multiscale
telescoping: regular `r`-grid snapping, Riesz–Thorin exponent and thick-cap reduction from
`critExp m` to every `2 ≤ p ≤ critExp m`, specialization to signed quadratic paraboloids
`quadPhase σ`, affine subspace slicing in arbitrary codimension `r_flat`, overlapping flat 1D slab
decoupling, and multi-level tree telescoping.

## Main declarations

* Basic decoupling, support, and grid-snapping helpers:
  `MeasureTheory.hypersurfaceDecouplingBound_mono`,
  `MeasureTheory.hypersurfaceDecouplingBound_of_equiv_fin`,
  `MeasureTheory.tsupp_four_sepSum_sub`,
  `MeasureTheory.tsupport_affineCubeCutoff_subset`,
  `MeasureTheory.isClosed_sepC2VertNbhd`,
  `MeasureTheory.abs_sub_lt_half_of_mem_interior_cube`,
  `MeasureTheory.snapGrid`, `MeasureTheory.snapGrid_def`, `MeasureTheory.snapGrid_apply`,
  `MeasureTheory.mem_hypersurfaceCube_snapGrid`,
  `MeasureTheory.isPartialCubeTiling_image_snapGrid`.
* Critical model decoupling predicate and thick-cap interpolation:
  `MeasureTheory.modelDecouplingScale`, `MeasureTheory.modelDecouplingScale_def`,
  `MeasureTheory.modelDecouplingScale_apply`, `MeasureTheory.modelDecouplingScale_pos`,
  `MeasureTheory.ModelDecouplingProp`,
  `MeasureTheory.modelDecouplingProp_le_critExp_thick`.
* Signed quadratic phases and affine subspace slicing:
  `MeasureTheory.quadPhase`, `MeasureTheory.quadPhase_def`, `MeasureTheory.quadPhase_apply`,
  `MeasureTheory.continuous_quadPhase`,
  `MeasureTheory.flipLastCLE`, `MeasureTheory.flipLastCLE_castSucc`,
  `MeasureTheory.flipLastCLE_last`, `MeasureTheory.flipLastCLE_symm`,
  `MeasureTheory.flipLastCLE_flipLastCLE`,
  `MeasureTheory.quadratic_modelDecoupling_at_p`,
  `MeasureTheory.decouple_affine_subspace_model`,
  `MeasureTheory.decouple_affine_subspace_quad`.
* Overlapping flat 1D slabs and multi-level telescoping:
  `MeasureTheory.flat_overlapping_slab_lp_decoupling`,
  `MeasureTheory.telescoping_decoupling`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal SchwartzMap RealInnerProductSpace

/-! ### Section 1: Basic `HypersurfaceDecouplingBound` and Cutoff Support Helpers -/

section BasicHelpers

/-- Monotonicity of `HypersurfaceDecouplingBound` in the decoupling constant. -/
lemma hypersurfaceDecouplingBound_mono {ι : Type*} {d : ℕ} {S : Finset ι}
    {f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} {p q C₁ C₂ : ℝ} (hC : C₁ ≤ C₂)
    (hb : HypersurfaceDecouplingBound S f p q C₁) :
    HypersurfaceDecouplingBound S f p q C₂ := by
  rw [hypersurfaceDecouplingBound_iff] at hb ⊢
  exact hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

/-- Reindexing `HypersurfaceDecouplingBound` from `Fin N` to a `Finset` via an equivalence. -/
lemma hypersurfaceDecouplingBound_of_equiv_fin {ι : Type*} {d N : ℕ} {S : Finset ι}
    (e : Fin N ≃ S) (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p q C : ℝ}
    (hb : HypersurfaceDecouplingBound Finset.univ (fun i ↦ f (e i).val) p q C) :
    HypersurfaceDecouplingBound S f p q C := by
  rw [hypersurfaceDecouplingBound_iff] at hb ⊢
  have hsum1 : (∑ c ∈ S, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) =
      ∑ i : Fin N, (f (e i).val : EuclideanSpace ℝ (Fin d) → ℂ) := by
    rw [← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv e (fun i ↦ (f (e i).val : EuclideanSpace ℝ (Fin d) → ℂ))
      (fun c ↦ (f c.val : EuclideanSpace ℝ (Fin d) → ℂ)) fun _ ↦ rfl).symm
  have hsum2 : ∑ c ∈ S,
        eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q =
      ∑ i : Fin N, eLpNorm (f (e i).val : EuclideanSpace ℝ (Fin d) → ℂ)
        (ENNReal.ofReal p) volume ^ q := by
    rw [← Finset.sum_coe_sort S]
    exact (Fintype.sum_equiv e
      (fun i ↦ eLpNorm (f (e i).val : _ → ℂ) (ENNReal.ofReal p) volume ^ q)
      (fun c ↦ eLpNorm (f c.val : _ → ℂ) (ENNReal.ofReal p) volume ^ q)
      fun _ ↦ rfl).symm
  rwa [hsum1, hsum2]

/-- The Fourier topological support of a finite sum of Schwartz functions lies in the union of
the individual Fourier topological supports. -/
lemma tsupp_four_sepSum_sub {ι : Type*} {d : ℕ} (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tsupport (𝓕 ((∑ i ∈ S, f i : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
      ⋃ i ∈ S, tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  refine closure_minimal (fun ξ hξ ↦ ?_)
    (Set.Finite.isClosed_biUnion S.finite_toSet fun _ _ ↦ isClosed_tsupport _)
  rw [Function.mem_support, ← SchwartzMap.fourier_coe] at hξ
  have hsum : (𝓕 (∑ i ∈ S, f i : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ =
      ∑ i ∈ S, (𝓕 (f i : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ := by
    have hmap := map_sum (fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) f S
    change (fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ) (∑ i ∈ S, f i)) ξ = _
    rw [hmap]
    simp [fourierCLM]
  rw [hsum] at hξ
  obtain ⟨i, hiS, hi_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  refine Set.mem_iUnion₂.mpr ⟨i, hiS, subset_tsupport _ ?_⟩
  rw [Function.mem_support, ← SchwartzMap.fourier_coe]
  exact hi_ne

/-- Topological support of `affineCubeCutoff L b` lies in `{ξ | L ξ + b ∈ Q(0, 3/2)}`. -/
lemma tsupport_affineCubeCutoff_subset {n : ℕ}
    (L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n))
    (b : EuclideanSpace ℝ (Fin n)) :
    tsupport (affineCubeCutoff L b : EuclideanSpace ℝ (Fin n) → ℂ) ⊆
      {ξ | L ξ + b ∈ hypersurfaceCube 0 (3 / 2)} := by
  refine closure_minimal (fun ξ hξ ↦ ?_)
    ((isClosed_hypersurfaceCube 0 (3 / 2)).preimage (L.continuous.add continuous_const))
  rw [Function.mem_support] at hξ
  exact tsupport_stdCubeCutoff_subset n (subset_tsupport _ (by
    simpa [Function.mem_support, affineCubeCutoff_apply] using hξ))

/-- The vertical neighborhood of a continuous phase over a closed base set is closed. -/
lemma isClosed_sepC2VertNbhd {m : ℕ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
    (hφ : Continuous φ) (δ : ℝ) {S : Set (EuclideanSpace ℝ (Fin m))} (hS : IsClosed S) :
    IsClosed (hypersurfaceVerticalNbhd φ δ S) := by
  have heq : hypersurfaceVerticalNbhd φ δ S =
      (hypersurfaceHorizProj ⁻¹' S) ∩
        ((fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)|) ⁻¹' Set.Iic δ) := by
    ext ξ; simp [mem_hypersurfaceVerticalNbhd_iff]
  rw [heq]
  have hproj : Continuous (hypersurfaceHorizProj :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin m)) :=
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp
      (continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ j.castSucc))
  refine (hS.preimage hproj).inter (isClosed_Iic.preimage ?_)
  exact ((PiLp.continuous_apply 2 _ (Fin.last m)).sub (hφ.comp hproj)).abs

/-- Every interior point of `hypersurfaceCube c r` satisfies strict coordinate bounds
`|y j - c j| < r / 2`. -/
lemma abs_sub_lt_half_of_mem_interior_cube {m : ℕ} {c y : EuclideanSpace ℝ (Fin m)} {r : ℝ}
    (hy : y ∈ interior (hypersurfaceCube c r)) (j : Fin m) :
    |y j - c j| < r / 2 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  let s : ℝ := if 0 ≤ y j - c j then 1 else -1
  have hs_abs : |s| = 1 := by by_cases h : 0 ≤ y j - c j <;> simp [s, h]
  let z : EuclideanSpace ℝ (Fin m) := y + (δ / 2 * s) • EuclideanSpace.single j (1 : ℝ)
  have hz_ball : z ∈ Metric.ball y δ := by
    have hzy : z - y = (δ / 2 * s) • EuclideanSpace.single j (1 : ℝ) := by dsimp [z]; abel
    have hnorm_single : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp
    rw [Metric.mem_ball, dist_eq_norm, hzy, norm_smul, hnorm_single, mul_one,
      Real.norm_eq_abs, abs_mul, abs_of_pos (half_pos hδ), hs_abs, mul_one]
    linarith
  have hz_j := mem_hypersurfaceCube_iff.mp (hball hz_ball) j
  have hzj : z j - c j = (y j - c j) + δ / 2 * s := by
    simp [z]; ring
  rw [hzj] at hz_j
  by_cases h : 0 ≤ y j - c j
  · have hs1 : s = 1 := by simp [s, h]
    rw [hs1, mul_one, abs_of_nonneg (by linarith)] at hz_j
    rw [abs_of_nonneg h]; linarith
  · have hs1 : s = -1 := by simp [s, h]
    rw [hs1, mul_neg_one, abs_of_neg (by linarith)] at hz_j
    rw [abs_of_neg (not_le.mp h)]; linarith

/-- Snaps a point `u ∈ ℝ^m` to the center of the unique half-open `r`-grid cube containing `u`.
-/
noncomputable def snapGrid {m : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun j ↦ (⌊u j / r⌋ : ℝ) * r + r / 2

/-- Definitional unfolding of `snapGrid`. -/
lemma snapGrid_def {m : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    snapGrid r u = WithLp.toLp 2 fun j ↦ (⌊u j / r⌋ : ℝ) * r + r / 2 := rfl

/-- Coordinate evaluation of the `r`-grid snapping map `snapGrid r u`. -/
@[simp]
lemma snapGrid_apply {m : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    snapGrid r u j = (⌊u j / r⌋ : ℝ) * r + r / 2 := rfl

/-- Every point `u ∈ ℝ^m` lies in the closed side-`r` cube centered at `snapGrid r u` (`0 < r`). -/
lemma mem_hypersurfaceCube_snapGrid {m : ℕ} {r : ℝ} (hr : 0 < r)
    (u : EuclideanSpace ℝ (Fin m)) :
    u ∈ hypersurfaceCube (snapGrid r u) r := by
  rw [mem_hypersurfaceCube_iff]
  intro j
  have h1 : (⌊u j / r⌋ : ℝ) * r ≤ u j := (le_div_iff₀ hr).mp (Int.floor_le (u j / r))
  have h2 : u j < ((⌊u j / r⌋ : ℝ) + 1) * r :=
    (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (u j / r))
  rw [snapGrid_apply, abs_le]
  constructor <;> linarith

/-- Snapping any finite subset of `[-1, 1]^m` to an `r`-grid (`0 < r ≤ 1`) produces a valid
`IsPartialCubeTiling m r` inside `[-2, 2]^m`. -/
lemma isPartialCubeTiling_image_snapGrid {m : ℕ} {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : ∀ u ∈ S, ∀ j, |u j| ≤ 1) :
    IsPartialCubeTiling m r (S.image (snapGrid r)) := by
  refine ⟨hr, ?_, ?_⟩
  · intro q hq x hx j
    obtain ⟨u, huS, rfl⟩ := Finset.mem_image.mp hq
    have h1 := mem_hypersurfaceCube_iff.mp hx j
    have h2 := mem_hypersurfaceCube_iff.mp (mem_hypersurfaceCube_snapGrid hr u) j
    have h3 := hS u huS j
    have htri : |x j| ≤ |x j - snapGrid r u j| + |u j - snapGrid r u j| + |u j| := by
      calc |x j| = |(x j - snapGrid r u j) + (snapGrid r u j - u j) + u j| := by congr 1; ring
        _ ≤ |(x j - snapGrid r u j) + (snapGrid r u j - u j)| + |u j| := abs_add_le _ _
        _ ≤ |x j - snapGrid r u j| + |snapGrid r u j - u j| + |u j| :=
              add_le_add_left (abs_add_le _ _) _
        _ = |x j - snapGrid r u j| + |u j - snapGrid r u j| + |u j| := by
              rw [abs_sub_comm (snapGrid r u j) (u j)]
    linarith
  · intro q₁ hq₁ q₂ hq₂ hne
    obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hq₂
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    ext j
    have h1 := abs_sub_lt_half_of_mem_interior_cube hy₁ j
    have h2 := abs_sub_lt_half_of_mem_interior_cube hy₂ j
    rw [snapGrid_apply, abs_lt] at h1 h2
    have hf1 : ⌊y j / r⌋ = ⌊u₁ j / r⌋ :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hr).mpr (by linarith),
        (div_lt_iff₀ hr).mpr (by linarith)⟩
    have hf2 : ⌊y j / r⌋ = ⌊u₂ j / r⌋ :=
      Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hr).mpr (by linarith),
        (div_lt_iff₀ hr).mpr (by linarith)⟩
    simp [snapGrid_apply, ← hf1, hf2]

end BasicHelpers

/-! ### Section 2: Model Decoupling Proposition and Riesz–Thorin Thick-Cap Reduction -/

section ModelDecouplingInterp

/-- Canonical $\ell^p(L^p)$ decoupling scale factor
`(√δ)^{-(m + 1)(1/2 - 1/p)}` for an `(m + 1)`-dimensional hypersurface in `ℝ^{m + 2}`. -/
noncomputable def modelDecouplingScale (m : ℕ) (p δ : ℝ) : ℝ :=
  (Real.sqrt δ) ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))

/-- Definitional unfolding of `modelDecouplingScale`. -/
lemma modelDecouplingScale_def (m : ℕ) (p δ : ℝ) :
    modelDecouplingScale m p δ =
      (Real.sqrt δ) ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := rfl

/-- Evaluation of the model decoupling scale factor `modelDecouplingScale m p δ`. -/
@[simp]
lemma modelDecouplingScale_apply (m : ℕ) (p δ : ℝ) :
    modelDecouplingScale m p δ =
      (Real.sqrt δ) ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := rfl

/-- Positivity of `modelDecouplingScale m p δ` whenever `0 < δ`. -/
lemma modelDecouplingScale_pos (m : ℕ) (p : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < modelDecouplingScale m p δ :=
  Real.rpow_pos_of_pos (Real.sqrt_pos.mpr hδ) _

/-- Critical $\ell^{p_c}(L^{p_c})$ decoupling proposition for all `(m + 1)`-dimensional model
hypersurfaces `modelPhase η σ` in `ℝ^{m + 2}` on partial `√δ`-cube tilings of `[-2, 2]^{m + 1}`.
-/
def ModelDecouplingProp (m : ℕ) : Prop :=
  ∀ {ε M c_eta A : ℝ}, 0 < ε → 0 ≤ M → 0 < c_eta → 1 ≤ A →
    ∃ B : ℝ, 0 < B ∧
      ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin m → ℝ), IsSignTuple σ →
            ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 1)))),
              IsPartialCubeTiling (m + 1) (Real.sqrt δ) 𝓣 →
              ∀ (f : EuclideanSpace ℝ (Fin (m + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ)),
                (∀ c ∈ 𝓣,
                  tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η σ) δ
                      (hypersurfaceCube c (A * Real.sqrt δ))) →
                HypersurfaceDecouplingBound 𝓣 f (critExp m) (critExp m)
                  (B * δ ^ (-ε) * modelDecouplingScale m (critExp m) δ)

/-- Reverse Taylor inclusion: the `3/2`-enlarged cap cutoff `affineCubeCutoff L_c b_c` is supported
inside the vertical neighborhood of `modelPhase η σ` of thickness `C_ver * r^2` over the
`(3/2) A r`-cube centered at `c`. -/
private lemma tsupport_capCutoff_subset_verticalNbhd {m : ℕ}
    {η : ℝ → ℝ} {M c_eta A C_t r : ℝ}
    (hη : IsModelCurve η M c_eta) {σ : Fin m → ℝ} (hσ : IsSignTuple σ)
    (hA : 0 < A) (hCt : 0 < C_t) (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin (m + 1))) :
    let L := capAffineCLE (modelGrad η σ c) (mul_pos hA hr).ne'
      (mul_pos hCt (pow_pos hr 2)).ne'
    let b := -L (graphPoint (modelPhase η σ) c)
    tsupport (affineCubeCutoff L b : EuclideanSpace ℝ (Fin (m + 2)) → ℂ) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) ((C_t + (M + 1) * (m + 1 : ℝ) * A ^ 2) * r ^ 2)
        (hypersurfaceCube c (((3 / 2 : ℝ) * A) * r)) := by
  intro L b ξ hξ
  have hmem := tsupport_affineCubeCutoff_subset L b hξ
  rw [Set.mem_ofPred_eq, mem_hypersurfaceCube_iff] at hmem
  have hLb : L ξ + b = L (ξ - graphPoint (modelPhase η σ) c) := by
    simp [b, sub_eq_add_neg]
  rw [hLb] at hmem
  rw [mem_hypersurfaceVerticalNbhd_iff]
  have hhor : hypersurfaceHorizProj ξ ∈ hypersurfaceCube c (((3 / 2 : ℝ) * A) * r) := by
    rw [mem_hypersurfaceCube_iff]
    intro j
    have hj := hmem j.castSucc
    simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, L, capAffineCLE_castSucc,
      WithLp.ofLp_sub, Pi.sub_apply, graphPoint_castSucc, abs_mul, abs_inv,
      abs_of_pos (mul_pos hA hr)] at hj
    have hj' := (inv_mul_le_iff₀ (mul_pos hA hr)).mp hj
    rw [hypersurfaceHorizProj_apply]
    linarith
  refine ⟨hhor, ?_⟩
  have hlast := hmem (Fin.last (m + 1))
  simp only [WithLp.ofLp_zero, Pi.zero_apply, sub_zero, L, capAffineCLE_last,
    abs_mul, abs_inv, abs_of_pos (mul_pos hCt (pow_pos hr 2))] at hlast
  have hlast' := (inv_mul_le_iff₀ (mul_pos hCt (pow_pos hr 2))).mp hlast
  have hhor_sub : hypersurfaceHorizProj (ξ - graphPoint (modelPhase η σ) c) =
      hypersurfaceHorizProj ξ - c := by ext j; simp
  have hlast_sub : (ξ - graphPoint (modelPhase η σ) c) (Fin.last (m + 1)) =
      ξ (Fin.last (m + 1)) - modelPhase η σ c := by simp
  rw [hhor_sub, hlast_sub] at hlast'
  have htay := abs_modelPhase_taylor_error_le hη hσ c (hypersurfaceHorizProj ξ)
  have hnorm_sq : ‖hypersurfaceHorizProj ξ - c‖ ^ 2 ≤
      (m + 1 : ℝ) * (((3 / 2 : ℝ) * A * r) / 2) ^ 2 := by
    have h1 := norm_sub_le_sqrt_mul_half_of_mem_cube (by positivity) hhor
    calc ‖hypersurfaceHorizProj ξ - c‖ ^ 2
        ≤ (Real.sqrt (m + 1 : ℕ) * (((3 / 2 : ℝ) * A * r) / 2)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (m + 1 : ℝ) * (((3 / 2 : ℝ) * A * r) / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; rfl
  have hsplit : ξ (Fin.last (m + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ) =
      (ξ (Fin.last (m + 1)) - modelPhase η σ c -
          ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫) -
        (modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ c -
          ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫) := by ring
  have hM : 0 ≤ M := hη.1
  calc |ξ (Fin.last (m + 1)) - modelPhase η σ (hypersurfaceHorizProj ξ)|
      ≤ |ξ (Fin.last (m + 1)) - modelPhase η σ c -
            ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫| +
          |modelPhase η σ (hypersurfaceHorizProj ξ) - modelPhase η σ c -
            ⟪modelGrad η σ c, hypersurfaceHorizProj ξ - c⟫| := by
        rw [hsplit]; exact abs_sub _ _
    _ ≤ C_t * r ^ 2 * (3 / 2 / 2) +
          ((M + 1) / 2) * ((m + 1 : ℝ) * (((3 / 2 : ℝ) * A * r) / 2) ^ 2) :=
        add_le_add hlast' (htay.trans (mul_le_mul_of_nonneg_left hnorm_sq (by linarith)))
    _ ≤ (C_t + (M + 1) * (m + 1 : ℝ) * A ^ 2) * r ^ 2 := by
        have h1 : 0 ≤ (M + 1) * (m + 1 : ℝ) * A ^ 2 * r ^ 2 := by positivity
        have h2 : 0 ≤ C_t * r ^ 2 := by positivity
        nlinarith

/-- Endpoint thick-cap decoupling at `critExp m` deduced from `ModelDecouplingProp m` by
parabolic rescaling with `s = 2 √C_ver` and snapping onto an `(r/2)`-grid. -/
private lemma modelDecouplingProp_critExp_thick {m : ℕ} (hm : ModelDecouplingProp m)
    {ε M c_eta A C_ver : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc : 0 < c_eta)
    (hA : 1 ≤ A) (hCver : 2 ≤ C_ver) :
    ∃ C_end : ℝ, 0 < C_end ∧
      ∀ {r : ℝ}, 0 < r → r ≤ 1 →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin m → ℝ), IsSignTuple σ →
            ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 1)))),
              IsPartialCubeTiling (m + 1) r 𝓣 →
              ∀ (f : EuclideanSpace ℝ (Fin (m + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ)),
                (∀ c ∈ 𝓣,
                  tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η σ) (C_ver * r ^ 2)
                      (hypersurfaceCube c (((3 / 2 : ℝ) * A) * r))) →
                HypersurfaceDecouplingBound 𝓣 f (critExp m) (critExp m)
                  (C_end * r ^ (-ε) *
                    r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp m)))) := by
  let A' : ℝ := (3 / 2 : ℝ) * A + 1
  have hA' : 1 ≤ A' := by dsimp [A']; linarith
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := hm (half_pos hε) hM hc hA'
  let s : ℝ := 2 * Real.sqrt C_ver
  have hs_ge2 : 2 ≤ s := by
    have h1 : (1 : ℝ) ≤ Real.sqrt C_ver := Real.one_le_sqrt.mpr (by linarith)
    dsimp [s]; linarith
  have hs_pos : 0 < s := by linarith
  have hs_sq : s ^ 2 = 4 * C_ver := by
    dsimp [s]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  let expCrit : ℝ := (m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp m)
  let C_fib : ℝ := ((s / 2 + 2) ^ (m + 1)) ^ (1 - 1 / critExp m)
  let C_end : ℝ := B₀ * (2 : ℝ) ^ ε * (2 : ℝ) ^ expCrit * C_fib
  have hC_end_pos : 0 < C_end := by positivity
  refine ⟨C_end, hC_end_pos, fun {r} hr hr1 η hη σ hσ 𝓣 h𝓣 f hsupp ↦ ?_⟩
  let δ₀ : ℝ := r ^ 2 / 4
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt1 : δ₀ < 1 := by
    have hr2 : r ^ 2 ≤ 1 := by nlinarith
    dsimp [δ₀]; linarith
  have hsqrt_δ₀ : Real.sqrt δ₀ = r / 2 := by
    dsimp [δ₀]
    rw [Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let L_s := sepC2ParabRescCLE (modelGrad η σ 0) hs_pos.ne'
  let b_s := graphPoint (modelPhase η σ) 0
  let η_s := parabolicRescaleCurve η 0 s
  have hη_s : IsModelCurve η_s M c_eta := parabolicRescaleCurve_isModelCurve hη 0 hs_pos
  let g : EuclideanSpace ℝ (Fin (m + 1)) → 𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ) :=
    fun c ↦ sepSchFreqAff L_s b_s (f c)
  refine hypersurfaceDecouplingBound_freqAffine L_s b_s f (critExp_pos m) ?_
  let r₀ : ℝ := r / 2
  have hr₀_pos : 0 < r₀ := half_pos hr
  have hr₀_le1 : r₀ ≤ 1 := by dsimp [r₀]; linarith
  let π : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun c ↦ snapGrid r₀ (s⁻¹ • c)
  let S_scaled : Finset (EuclideanSpace ℝ (Fin (m + 1))) := 𝓣.image (fun c ↦ s⁻¹ • c)
  let I : Finset (EuclideanSpace ℝ (Fin (m + 1))) := S_scaled.image (snapGrid r₀)
  have hI_eq : I = 𝓣.image π := by
    ext q; simp [I, S_scaled, π]
  have hS_bd : ∀ u ∈ S_scaled, ∀ j, |u j| ≤ 1 := by
    intro u hu j
    obtain ⟨c, hc𝓣, rfl⟩ := Finset.mem_image.mp hu
    have hc2 : |c j| ≤ 2 :=
      h𝓣.2.1 c hc𝓣
        (mem_hypersurfaceCube_iff.mpr fun _ ↦ by simp only [sub_self, abs_zero]; positivity) j
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv,
      abs_of_pos hs_pos]
    rw [inv_mul_le_iff₀ hs_pos]
    linarith
  have hI_tiling : IsPartialCubeTiling (m + 1) (Real.sqrt δ₀) I := by
    rw [hsqrt_δ₀]
    exact isPartialCubeTiling_image_snapGrid hr₀_pos hr₀_le1 S_scaled hS_bd
  have hπ_maps : ∀ c ∈ 𝓣, π c ∈ I := fun c hc ↦ by
    rw [hI_eq]; exact Finset.mem_image_of_mem π hc
  have hg_supp : ∀ c ∈ 𝓣,
      tsupport (𝓕 (g c : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) ⊆
        hypersurfaceVerticalNbhd (modelPhase η_s σ) δ₀
          (hypersurfaceCube (π c) (A' * Real.sqrt δ₀)) := fun c hc ↦ by
    have h1 := tsupport_fourier_parabolicRescale_subset η σ 0 c hs_pos (f c) (hsupp c hc)
    refine h1.trans fun ζ hζ ↦ ?_
    rw [mem_hypersurfaceVerticalNbhd_iff] at hζ ⊢
    refine ⟨?_, ?_⟩
    · rw [mem_hypersurfaceCube_iff]
      intro j
      have hhor := mem_hypersurfaceCube_iff.mp hζ.1 j
      have hsnap := mem_hypersurfaceCube_iff.mp
        (mem_hypersurfaceCube_snapGrid hr₀_pos (s⁻¹ • c)) j
      simp only [sub_zero] at hhor
      rw [hsqrt_δ₀]
      have htri : |hypersurfaceHorizProj ζ j - π c j| ≤
          |hypersurfaceHorizProj ζ j - (s⁻¹ • c) j| + |(s⁻¹ • c) j - π c j| := by
        calc |hypersurfaceHorizProj ζ j - π c j|
            = |(hypersurfaceHorizProj ζ j - (s⁻¹ • c) j) +
                ((s⁻¹ • c) j - π c j)| := by congr 1; ring
          _ ≤ _ := abs_add_le _ _
      have hle_s : (3 / 2 : ℝ) * A * r / s / 2 ≤ ((3 / 2 : ℝ) * A) * (r / 2) / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (3 / 2 : ℝ) * A * r / s * 2 = (3 / 2 : ℝ) * A * r * (2 / s) := by ring
        rw [this]
        have h2s : 2 / s ≤ 1 := (div_le_one hs_pos).mpr hs_ge2
        have hnn : 0 ≤ (3 / 2 : ℝ) * A * r := by positivity
        nlinarith
      dsimp only [A', r₀] at hsnap ⊢
      linarith
    · have hδ_eq : C_ver * r ^ 2 / s ^ 2 = δ₀ := by
        rw [hs_sq]; dsimp [δ₀]; field_simp [show C_ver ≠ 0 by linarith]
      simpa [hδ_eq] using hζ.2
  have houter : HypersurfaceDecouplingBound I
      (fun q ↦ ∑ c ∈ 𝓣.filter fun c ↦ π c = q, g c) (critExp m) (critExp m)
      (B₀ * δ₀ ^ (-(ε / 2)) * modelDecouplingScale m (critExp m) δ₀) := by
    refine hB₀ hδ₀_pos hδ₀_lt1 η_s hη_s σ hσ I hI_tiling _ fun q _ ↦ ?_
    refine (tsupp_four_sepSum_sub _ _).trans ?_
    refine Set.iUnion₂_subset fun c hc ↦ ?_
    obtain ⟨hc𝓣, hπc⟩ := Finset.mem_filter.mp hc
    simpa [hπc] using hg_supp c hc𝓣
  have hinner : ∀ q ∈ I, HypersurfaceDecouplingBound (𝓣.filter fun c ↦ π c = q) g
      (critExp m) (critExp m) C_fib := fun q _ ↦ by
    have htriv := hypersurfaceDecouplingBound_trivial (𝓣.filter fun c ↦ π c = q) g
      (p := critExp m) (by linarith [critExp_gt_two m])
    refine hypersurfaceDecouplingBound_mono ?_ htriv
    have hcard : ((𝓣.filter fun c ↦ π c = q).card : ℝ) ≤ (s / 2 + 2) ^ (m + 1) := by
      have hpack := h𝓣.card_filter_inter_cube_le (A := 1) (R := s * r₀)
        zero_le_one (by positivity) (s • q) (𝓣.filter fun c ↦ π c = q)
        (Finset.filter_subset _ _) (fun c hc ↦ by
          obtain ⟨_, hπc⟩ := Finset.mem_filter.mp hc
          refine ⟨c, mem_hypersurfaceCube_iff.mpr fun j ↦ by
            simp only [sub_self, abs_zero, one_mul]; positivity, ?_⟩
          rw [mem_hypersurfaceCube_iff]
          intro j
          have hsn := mem_hypersurfaceCube_iff.mp
            (mem_hypersurfaceCube_snapGrid hr₀_pos (s⁻¹ • c)) j
          change snapGrid r₀ (s⁻¹ • c) = q at hπc
          rw [hπc] at hsn
          simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hsn ⊢
          have heq : c j - s * q j = s * (s⁻¹ * c j - q j) := by field_simp [hs_pos.ne']
          rw [heq, abs_mul, abs_of_pos hs_pos]
          nlinarith)
      refine hpack.trans_eq ?_
      congr 1; dsimp [r₀]; field_simp [hr.ne']; ring
    have hexp_nn : 0 ≤ 1 - 1 / critExp m := by
      have h1 : 1 / critExp m ≤ 1 :=
        (div_le_one (critExp_pos m)).mpr (by linarith [critExp_gt_two m])
      linarith
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hcard hexp_nn
  have hC1_nn : 0 ≤ B₀ * δ₀ ^ (-(ε / 2)) * modelDecouplingScale m (critExp m) δ₀ :=
    mul_nonneg (mul_nonneg hB₀_pos.le (Real.rpow_nonneg hδ₀_pos.le _))
      (modelDecouplingScale_pos m (critExp m) hδ₀_pos).le
  have hrep := hypersurfaceDecouplingBound_repartition I 𝓣 π hπ_maps g (critExp_pos m)
    hC1_nn houter hinner
  refine hypersurfaceDecouplingBound_mono ?_ hrep
  have hδ_pow : δ₀ ^ (-(ε / 2)) = (2 : ℝ) ^ ε * r ^ (-ε) := by
    have h4 : δ₀ = (r / 2) ^ 2 := by dsimp [δ₀]; ring
    rw [h4, ← Real.rpow_natCast (r / 2) 2, ← Real.rpow_mul (by positivity),
      show ((2 : ℕ) : ℝ) * -(ε / 2) = -ε by push_cast; ring,
      Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) ε, div_inv_eq_mul, mul_comm]
  have hscale :
      modelDecouplingScale m (critExp m) δ₀ = (2 : ℝ) ^ expCrit * r ^ (-expCrit) := by
    rw [modelDecouplingScale_apply, hsqrt_δ₀]
    change (r / 2) ^ (-expCrit) = _
    rw [Real.div_rpow hr.le (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) expCrit, div_inv_eq_mul, mul_comm]
  rw [hδ_pow, hscale]
  dsimp [C_end, expCrit]
  linarith [le_of_eq (by ring :
    B₀ * ((2 : ℝ) ^ ε * r ^ (-ε)) * ((2 : ℝ) ^ expCrit * r ^ (-expCrit)) * C_fib =
      B₀ * (2 : ℝ) ^ ε * (2 : ℝ) ^ expCrit * C_fib * r ^ (-ε) * r ^ (-expCrit))]

/-- **Thick-cap, subcritical-exponent model decoupling**: assuming `ModelDecouplingProp m`, any
partial `r`-tiling `𝓣` (`0 < r ≤ 1`) of `[-2, 2]^{m + 1}` with vertical thickness `C_v * r^2`
(`1 ≤ C_v`) and horizontal side `A * r` (`1 ≤ A`) satisfies $\ell^p(L^p)$ decoupling for every
`2 ≤ p ≤ critExp m` with constant `B * r ^ (-ε) * r ^ (-((m + 1) * (1 / 2 - 1 / p)))`. -/
theorem modelDecouplingProp_le_critExp_thick {m : ℕ} (hm : ModelDecouplingProp m)
    {ε M c_eta A C_v : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A)
    (hCv : 1 ≤ C_v) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {p r : ℝ}, 2 ≤ p → p ≤ critExp m → 0 < r → r ≤ 1 →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin m → ℝ), IsSignTuple σ →
            ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 1)))),
              IsPartialCubeTiling (m + 1) r 𝓣 →
              ∀ (f : EuclideanSpace ℝ (Fin (m + 1)) →
                𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ)),
                (∀ c ∈ 𝓣,
                  tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) ⊆
                    hypersurfaceVerticalNbhd (modelPhase η σ) (C_v * r ^ 2)
                      (hypersurfaceCube c (A * r))) →
                HypersurfaceDecouplingBound 𝓣 f p p
                  (B * r ^ (-ε) * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by
  let C_t : ℝ := 2 * C_v + (M + 1) * (m + 1 : ℝ) * A ^ 2
  have hCt_pos : 0 < C_t := by positivity
  let C_ver : ℝ := C_t + (M + 1) * (m + 1 : ℝ) * A ^ 2
  have hCver_ge2 : 2 ≤ C_ver := by
    have hnn : 0 ≤ (M + 1) * (m + 1 : ℝ) * A ^ 2 := by positivity
    dsimp [C_ver, C_t]; linarith
  obtain ⟨C_end, hC_end_pos, hC_end⟩ :=
    modelDecouplingProp_critExp_thick hm hε hM hc hA hCver_ge2
  let B_ov : ℕ := ⌈((3 / 2 : ℝ) * A + 1) ^ (m + 1)⌉₊
  have hB_ov_ge1 : 1 ≤ B_ov := by
    have h1 : (1 : ℝ) ≤ ((3 / 2 : ℝ) * A + 1) ^ (m + 1) :=
      one_le_pow₀ (by linarith)
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by linarith)).ne'
  let B : ℝ := cubeCutoffL1Norm (m + 2) * Real.sqrt B_ov * max 1 C_end
  have hB_pos : 0 < B :=
    mul_pos (mul_pos (cubeCutoffL1Norm_pos (m + 2))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  refine ⟨B, hB_pos, fun {p r} hp2 hpc hr hr1 η hη σ hσ 𝓣 h𝓣 f hsupp ↦ ?_⟩
  let e : Fin 𝓣.card ≃ 𝓣 := 𝓣.equivFin.symm
  refine hypersurfaceDecouplingBound_of_equiv_fin e f ?_
  have hrA_pos : 0 < A * r := by positivity
  have ht_pos : 0 < C_t * r ^ 2 := by positivity
  let L_of : EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 2))) :=
    fun c ↦ capAffineCLE (modelGrad η σ c) hrA_pos.ne' ht_pos.ne'
  let b_of : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 2)) :=
    fun c ↦ -L_of c (graphPoint (modelPhase η σ) c)
  let m_fn : Fin 𝓣.card → 𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ) :=
    fun i ↦ affineCubeCutoff (L_of (e i).val) (b_of (e i).val)
  have hm_supp : ∀ i : Fin 𝓣.card,
      tsupport (m_fn i : EuclideanSpace ℝ (Fin (m + 2)) → ℂ) ⊆
        hypersurfaceVerticalNbhd (modelPhase η σ) (C_ver * r ^ 2)
          (hypersurfaceCube (e i).val (((3 / 2 : ℝ) * A) * r)) := fun i ↦
    tsupport_capCutoff_subset_verticalNbhd hη hσ (by linarith) hCt_pos hr (e i).val
  have hov : ∀ ξ : EuclideanSpace ℝ (Fin (m + 2)),
      (Finset.univ.filter fun i : Fin 𝓣.card ↦ m_fn i ξ ≠ 0).card ≤ B_ov := fun ξ ↦ by
    let T_i := Finset.univ.filter fun i : Fin 𝓣.card ↦ m_fn i ξ ≠ 0
    let T_c : Finset (EuclideanSpace ℝ (Fin (m + 1))) := T_i.image (fun i ↦ (e i).val)
    have hcard_eq : T_i.card = T_c.card := by
      refine (Finset.card_image_of_injective T_i ?_).symm
      intro i₁ i₂ h
      exact e.injective (Subtype.ext h)
    rw [hcard_eq]
    have hpack : (T_c.card : ℝ) ≤ ((3 / 2 : ℝ) * A + 1) ^ (m + 1) := by
      have h1 := h𝓣.card_filter_inter_cube_le (A := (3 / 2 : ℝ) * A) (R := 0)
        (by positivity) le_rfl (hypersurfaceHorizProj ξ) T_c
        (fun c hc ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc; exact (e i).property)
        (fun c hc ↦ by
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
          have hne : m_fn i ξ ≠ 0 := (Finset.mem_filter.mp hi).2
          have hmem := hm_supp i (subset_tsupport _ hne)
          exact ⟨hypersurfaceHorizProj ξ, (mem_hypersurfaceVerticalNbhd_iff.mp hmem).1,
            mem_hypersurfaceCube_iff.mpr fun j ↦ by simp⟩)
      refine h1.trans_eq ?_
      congr 1; field_simp [hr.ne']; ring
    exact Nat.le_ceil _ |>.trans' (Nat.cast_le.mp (hpack.trans (Nat.le_ceil _)))
  have hker : ∀ i : Fin 𝓣.card,
      ∫ z, ‖(𝓕⁻ (m_fn i) : 𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ)) z‖ ≤
        cubeCutoffL1Norm (m + 2) := fun i ↦
    (integral_norm_fourierInv_affineCubeCutoff (L_of (e i).val) (b_of (e i).val)).le
  let M₁ : ℝ := C_end * r ^ (-ε) * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp m)))
  have hM₁_pos : 0 < M₁ := by positivity
  have hend : ∀ g : Fin 𝓣.card → 𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ),
      (∀ i, tsupport (𝓕 (g i : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) ⊆
        tsupport (m_fn i : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) →
      HypersurfaceDecouplingBound Finset.univ g (critExp m) (critExp m) M₁ := fun g hg ↦ by
    let g_c : EuclideanSpace ℝ (Fin (m + 1)) → 𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ) :=
      fun c ↦ if h : c ∈ 𝓣 then g (e.symm ⟨c, h⟩) else 0
    have hgb : HypersurfaceDecouplingBound 𝓣 g_c (critExp m) (critExp m) M₁ := by
      refine hC_end hr hr1 η hη σ hσ 𝓣 h𝓣 g_c fun c hc ↦ ?_
      simp only [g_c, hc, ↓reduceDIte]
      have h1 := (hg (e.symm ⟨c, hc⟩)).trans (hm_supp (e.symm ⟨c, hc⟩))
      simpa using h1
    rw [hypersurfaceDecouplingBound_iff] at hgb ⊢
    have hsum1 : (∑ i : Fin 𝓣.card, (g i : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) =
        ∑ c ∈ 𝓣, (g_c c : EuclideanSpace ℝ (Fin (m + 2)) → ℂ) := by
      rw [← Finset.sum_coe_sort 𝓣]
      exact Fintype.sum_equiv e (fun i ↦ (g i : EuclideanSpace ℝ (Fin (m + 2)) → ℂ))
        (fun c ↦ (g_c c.val : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) fun i ↦ by
          simp [g_c, (e i).property]
    have hsum2 : ∑ i : Fin 𝓣.card,
          eLpNorm (g i : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)
            (ENNReal.ofReal (critExp m)) volume ^ critExp m =
        ∑ c ∈ 𝓣, eLpNorm (g_c c : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)
            (ENNReal.ofReal (critExp m)) volume ^ critExp m := by
      rw [← Finset.sum_coe_sort 𝓣]
      exact Fintype.sum_equiv e
        (fun i ↦ eLpNorm (g i : _ → ℂ) (ENNReal.ofReal (critExp m)) volume ^ critExp m)
        (fun c ↦ eLpNorm (g_c c.val : _ → ℂ) (ENNReal.ofReal (critExp m)) volume ^ critExp m)
        fun i ↦ by simp [g_c, (e i).property]
    rwa [hsum1, hsum2]
  have hsupp_one : ∀ i : Fin 𝓣.card,
      ∀ ξ ∈ tsupport (𝓕 (f (e i).val : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)),
        m_fn i ξ = 1 := by
    intro i ξ hξ
    have ht_ge : 2 * (C_v * r ^ 2 + ((M + 1) / 2) * (m + 1 : ℝ) * (A * r / 2) ^ 2) ≤
        C_t * r ^ 2 := by
      have hnn : 0 ≤ (M + 1) * (m + 1 : ℝ) * A ^ 2 * r ^ 2 := by positivity
      dsimp [C_t]; nlinarith
    have hcap := capAffineCLE_maps_cap_into_unitCube hη hσ (e i).val hrA_pos ht_pos ht_ge
    exact affineCubeCutoff_eq_one _ _ _ (hcap (hsupp (e i).val (e i).property hξ))
  have hinterp := decoupling_interp_from_endpoint m_fn hB_ov_ge1 (cubeCutoffL1Norm_pos (m + 2))
    (critExp_gt_two m) hM₁_pos hov hker hend hp2 hpc (fun i ↦ f (e i).val) hsupp_one
  refine hypersurfaceDecouplingBound_mono ?_ hinterp
  let θ : ℝ := ((1 : ℝ) / 2 - 1 / p) / ((1 : ℝ) / 2 - 1 / critExp m)
  have hden_pos : 0 < (1 : ℝ) / 2 - 1 / critExp m := by
    rw [sub_pos]; exact one_div_lt_one_div_of_lt zero_lt_two (critExp_gt_two m)
  have hnum_nn : 0 ≤ (1 : ℝ) / 2 - 1 / p := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le zero_lt_two hp2
  have hθ0 : 0 ≤ θ := div_nonneg hnum_nn hden_pos.le
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one hden_pos]
    have hp_pos : 0 < p := by linarith
    linarith [one_div_le_one_div_of_le hp_pos hpc]
  have hsqrtB_le : Real.sqrt B_ov ^ (1 - θ) ≤ Real.sqrt B_ov := by
    have hge1 : (1 : ℝ) ≤ Real.sqrt B_ov := Real.one_le_sqrt.mpr (by exact_mod_cast hB_ov_ge1)
    calc Real.sqrt B_ov ^ (1 - θ) ≤ Real.sqrt B_ov ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
      _ = Real.sqrt B_ov := Real.rpow_one _
  have hCend_le : C_end ^ θ ≤ max 1 C_end := by
    have h1 : C_end ^ θ ≤ (max 1 C_end) ^ θ :=
      Real.rpow_le_rpow hC_end_pos.le (le_max_right _ _) hθ0
    have h2 : (max 1 C_end) ^ θ ≤ (max 1 C_end) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hθ1
    simpa using h1.trans h2
  have hr_eps_le : (r ^ (-ε)) ^ θ ≤ r ^ (-ε) := by
    have hge1 : (1 : ℝ) ≤ r ^ (-ε) := by
      rw [Real.rpow_neg hr.le, one_le_inv₀ (Real.rpow_pos_of_pos hr _)]
      exact Real.rpow_le_one hr.le hr1 hε.le
    calc (r ^ (-ε)) ^ θ ≤ (r ^ (-ε)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hge1 hθ1
      _ = r ^ (-ε) := Real.rpow_one _
  have hr_scale_eq :
      (r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp m)))) ^ θ =
        r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
    rw [← Real.rpow_mul hr.le]
    congr 1; dsimp [θ]
    rw [neg_mul, mul_assoc, mul_div_cancel₀ _ hden_pos.ne']
  have hM1_pow : M₁ ^ θ =
      C_end ^ θ * (r ^ (-ε)) ^ θ *
        (r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / critExp m)))) ^ θ := by
    dsimp [M₁]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC_end_pos.le (by positivity)]
  rw [hM1_pow, hr_scale_eq]
  have hnn1 : 0 ≤ cubeCutoffL1Norm (m + 2) := (cubeCutoffL1Norm_pos (m + 2)).le
  have hnn2 : 0 ≤ r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by positivity
  calc cubeCutoffL1Norm (m + 2) * Real.sqrt B_ov ^ (1 - θ) *
        (C_end ^ θ * (r ^ (-ε)) ^ θ * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))))
      ≤ cubeCutoffL1Norm (m + 2) * Real.sqrt B_ov *
          (max 1 C_end * r ^ (-ε) * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hsqrtB_le hnn1) ?_ (by positivity)
          (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul hCend_le hr_eps_le (by positivity) (le_trans zero_le_one (le_max_left _ _)))
          hnn2
    _ = B * r ^ (-ε) * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p))) := by
        dsimp [B]; ring

end ModelDecouplingInterp

/-! ### Section 3: Signed Quadratic Phases and Affine Subspace Slicing -/

section AffineSubspaceSlicing

/-- Pure signed quadratic phase `x ↦ (1 / 2) ∑ σ_i x_i^2` on `ℝ^{m + 1}`. -/
noncomputable def quadPhase {m : ℕ} (σ : Fin (m + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin (m + 1), σ i * (x i) ^ 2

/-- Definitional unfolding of `quadPhase` as a function on `ℝ^{m + 1}`. -/
lemma quadPhase_def {m : ℕ} (σ : Fin (m + 1) → ℝ) :
    quadPhase σ = fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin (m + 1), σ i * (x i) ^ 2 := rfl

/-- Pointwise evaluation of the signed quadratic phase `quadPhase σ x`. -/
@[simp]
lemma quadPhase_apply {m : ℕ} (σ : Fin (m + 1) → ℝ) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    quadPhase σ x = (1 / 2 : ℝ) * ∑ i : Fin (m + 1), σ i * (x i) ^ 2 := rfl

/-- Orthogonal reflection negating the last coordinate `Fin.last d` of `ℝ^{d + 1}`. -/
noncomputable def flipLastCLE (d : ℕ) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦
        WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ ξ i.castSucc) (-ξ (Fin.last d))),
      invFun := fun ξ ↦
        WithLp.toLp 2 (Fin.snoc (fun i : Fin d ↦ ξ i.castSucc) (-ξ (Fin.last d))),
      map_add' := fun x y ↦ by
        ext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simp; ring
        · simp
      map_smul' := fun a x ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      left_inv := fun x ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun x ↦ by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp }

/-- `flipLastCLE d` fixes every non-final coordinate `j.castSucc`. -/
@[simp]
lemma flipLastCLE_castSucc {d : ℕ} (ξ : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin d) :
    flipLastCLE d ξ j.castSucc = ξ j.castSucc := by
  simp [flipLastCLE]

/-- `flipLastCLE d` negates the final coordinate `Fin.last d`. -/
@[simp]
lemma flipLastCLE_last {d : ℕ} (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    flipLastCLE d ξ (Fin.last d) = -ξ (Fin.last d) := by
  simp [flipLastCLE]

/-- `flipLastCLE d` is self-inverse: `(flipLastCLE d).symm = flipLastCLE d`. -/
@[simp]
lemma flipLastCLE_symm (d : ℕ) : (flipLastCLE d).symm = flipLastCLE d := rfl

/-- `flipLastCLE d` is an involution on `ℝ^{d + 1}`. -/
@[simp]
lemma flipLastCLE_flipLastCLE {d : ℕ} (ξ : EuclideanSpace ℝ (Fin (d + 1))) :
    flipLastCLE d (flipLastCLE d ξ) = ξ := by
  ext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- The signed quadratic phase `quadPhase σ` is continuous on `ℝ^{m + 1}`. -/
lemma continuous_quadPhase {m : ℕ} (σ : Fin (m + 1) → ℝ) : Continuous (quadPhase σ) := by
  rw [quadPhase_def]
  fun_prop

/-- **Signed quadratic paraboloid decoupling at all `2 ≤ p ≤ critExp m`**: derived from
`modelDecouplingProp_le_critExp_thick` using `η₀(t) = (1/2) t^2`, flipping the last coordinate
when `σ 0 = -1`. -/
theorem quadratic_modelDecoupling_at_p {m : ℕ} (hm : ModelDecouplingProp m)
    {ε A C_v : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) (hCv : 1 ≤ C_v) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {p r : ℝ}, 2 ≤ p → p ≤ critExp m → 0 < r → r ≤ 1 →
        ∀ (σ : Fin (m + 1) → ℝ), IsSignTuple σ →
          ∀ (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 1)))),
            IsPartialCubeTiling (m + 1) r 𝓣 →
            ∀ (f : EuclideanSpace ℝ (Fin (m + 1)) →
              𝓢(EuclideanSpace ℝ (Fin (m + 2)), ℂ)),
              (∀ c ∈ 𝓣,
                tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin (m + 2)) → ℂ)) ⊆
                  hypersurfaceVerticalNbhd (quadPhase σ) (C_v * r ^ 2)
                    (hypersurfaceCube c (A * r))) →
              HypersurfaceDecouplingBound 𝓣 f p p
                (B * r ^ (-ε) * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by
  obtain ⟨B, hB_pos, hB⟩ :=
    modelDecouplingProp_le_critExp_thick hm hε zero_le_one zero_lt_one hA hCv
  refine ⟨B, hB_pos, fun {p r} hp2 hpc hr hr1 σ hσ 𝓣 h𝓣 f hsupp ↦ ?_⟩
  let η₀ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2
  rcases hσ 0 with h0 | h0
  · have hphase : quadPhase σ = modelPhase η₀ (fun j : Fin m ↦ σ j.succ) := by
      ext x
      rw [quadPhase_apply, modelPhase_apply, Fin.sum_univ_succ, mul_add, h0, one_mul]
    have hσ' : IsSignTuple (fun j : Fin m ↦ σ j.succ) := fun j ↦ hσ j.succ
    rw [hphase] at hsupp
    exact hB hp2 hpc hr hr1 η₀ isModelCurve_half_sq _ hσ' 𝓣 h𝓣 f hsupp
  · have hσ' : IsSignTuple (fun j : Fin m ↦ -σ j.succ) := fun j ↦ by
      rcases hσ j.succ with h | h
      · right; linarith
      · left; linarith
    have hphase_neg : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        -quadPhase σ x = modelPhase η₀ (fun j : Fin m ↦ -σ j.succ) x := fun x ↦ by
      rw [quadPhase_apply, modelPhase_apply, Fin.sum_univ_succ, mul_add, h0]
      dsimp [η₀]
      rw [neg_add]
      congr 1
      · ring
      · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
    refine hypersurfaceDecouplingBound_freqAffine (flipLastCLE (m + 1)) 0 f (by linarith) ?_
    refine hB hp2 hpc hr hr1 η₀ isModelCurve_half_sq _ hσ' 𝓣 h𝓣 _ fun c hc ζ hζ ↦ ?_
    have hmem := hsupp c hc (tsupport_fourier_schwartzFreqAffine_subset _ _ (f c) hζ)
    dsimp only at hmem
    rw [add_zero] at hmem
    rw [mem_hypersurfaceVerticalNbhd_iff] at hmem ⊢
    have hhor : hypersurfaceHorizProj (flipLastCLE (m + 1) ζ) = hypersurfaceHorizProj ζ := by
      ext j; simp
    rw [hhor] at hmem
    refine ⟨hmem.1, ?_⟩
    rw [← hphase_neg, sub_neg_eq_add]
    have hlast : flipLastCLE (m + 1) ζ (Fin.last (m + 1)) = -ζ (Fin.last (m + 1)) :=
      flipLastCLE_last ζ
    rw [hlast] at hmem
    have heq : ζ (Fin.last (m + 1)) + quadPhase σ (hypersurfaceHorizProj ζ) =
        -(-ζ (Fin.last (m + 1)) - quadPhase σ (hypersurfaceHorizProj ζ)) := by ring
    rw [heq, abs_neg]
    exact hmem.2

/-- **Affine subspace model decoupling**: if an invertible frequency affine map `ξ ↦ T ξ + b`
from `ℝ^n` to `ℝ^{(m + 2) + r_flat}` projects each `tsupport (𝓕 (f c))` into the
`(m + 2)`-dimensional vertical neighborhood of `modelPhase η σ`, then `f` decouples at every
`2 ≤ p ≤ critExp m` via `hypersurfaceDecouplingBound_freqAffine` and `fubini_slice_decoupling`. -/
theorem decouple_affine_subspace_model {m : ℕ} (hm : ModelDecouplingProp m)
    (r_flat : ℕ) {n : ℕ} (hn : n = (m + 2) + r_flat)
    {ε M c_eta A C_v : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hc : 0 < c_eta) (hA : 1 ≤ A)
    (hCv : 1 ≤ C_v) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {p r : ℝ}, 2 ≤ p → p ≤ critExp m → 0 < r → r ≤ 1 →
        ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
          ∀ (σ : Fin m → ℝ), IsSignTuple σ →
            ∀ (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
                EuclideanSpace ℝ (Fin ((m + 2) + r_flat)))
              (b : EuclideanSpace ℝ (Fin ((m + 2) + r_flat)))
              (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 1)))),
              IsPartialCubeTiling (m + 1) r 𝓣 →
              ∀ (f : EuclideanSpace ℝ (Fin (m + 1)) →
                𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
                (∀ c ∈ 𝓣,
                  ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin n) → ℂ)),
                    (splitEuclideanCLE (m + 2) r_flat (T ξ + b)).1 ∈
                      hypersurfaceVerticalNbhd (modelPhase η σ) (C_v * r ^ 2)
                        (hypersurfaceCube c (A * r))) →
                HypersurfaceDecouplingBound 𝓣 f p p
                  (B * r ^ (-ε) * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by
  subst hn
  obtain ⟨B, hB_pos, hB⟩ := modelDecouplingProp_le_critExp_thick hm hε hM hc hA hCv
  refine ⟨B, hB_pos, fun {p r} hp2 hpc hr hr1 η hη σ hσ T b 𝓣 h𝓣 f hsupp ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin (m + 1)) →
      𝓢(EuclideanSpace ℝ (Fin ((m + 2) + r_flat)), ℂ) :=
    fun c ↦ sepSchFreqAff T.symm (-T.symm b) (f c)
  refine hypersurfaceDecouplingBound_freqAffine T.symm (-T.symm b) f (by linarith) ?_
  refine fubini_slice_decoupling 𝓣 g (by linarith) fun x₂ ↦ ?_
  refine hB hp2 hpc hr hr1 η hη σ hσ 𝓣 h𝓣 _ fun c hc ↦ ?_
  refine tsupp_four_sepSchSlice_sub x₂ (g c)
    (isClosed_sepC2VertNbhd (continuous_modelPhase hη.2.2.1.continuous σ) _
      (isClosed_hypersurfaceCube _ _)) fun ξ hξ ↦ ?_
  have hpre := tsupport_fourier_schwartzFreqAffine_subset T.symm (-T.symm b) (f c) hξ
  have hT_eq : T (T.symm ξ + -T.symm b) + b = ξ := by simp [map_add, map_neg]
  simpa [hT_eq] using hsupp c hc _ hpre

/-- **Affine subspace signed quadratic decoupling**: identical to `decouple_affine_subspace_model`
for `quadPhase σ` (all sign tuples `σ : Fin (m + 1) → ℝ`). -/
theorem decouple_affine_subspace_quad {m : ℕ} (hm : ModelDecouplingProp m)
    (r_flat : ℕ) {n : ℕ} (hn : n = (m + 2) + r_flat)
    {ε A C_v : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) (hCv : 1 ≤ C_v) :
    ∃ B : ℝ, 0 < B ∧
      ∀ {p r : ℝ}, 2 ≤ p → p ≤ critExp m → 0 < r → r ≤ 1 →
        ∀ (σ : Fin (m + 1) → ℝ), IsSignTuple σ →
          ∀ (T : EuclideanSpace ℝ (Fin n) ≃L[ℝ]
              EuclideanSpace ℝ (Fin ((m + 2) + r_flat)))
            (b : EuclideanSpace ℝ (Fin ((m + 2) + r_flat)))
            (𝓣 : Finset (EuclideanSpace ℝ (Fin (m + 1)))),
            IsPartialCubeTiling (m + 1) r 𝓣 →
            ∀ (f : EuclideanSpace ℝ (Fin (m + 1)) →
              𝓢(EuclideanSpace ℝ (Fin n), ℂ)),
              (∀ c ∈ 𝓣,
                ∀ ξ ∈ tsupport (𝓕 (f c : EuclideanSpace ℝ (Fin n) → ℂ)),
                  (splitEuclideanCLE (m + 2) r_flat (T ξ + b)).1 ∈
                    hypersurfaceVerticalNbhd (quadPhase σ) (C_v * r ^ 2)
                      (hypersurfaceCube c (A * r))) →
              HypersurfaceDecouplingBound 𝓣 f p p
                (B * r ^ (-ε) * r ^ (-((m + 1 : ℝ) * ((1 : ℝ) / 2 - 1 / p)))) := by
  subst hn
  obtain ⟨B, hB_pos, hB⟩ := quadratic_modelDecoupling_at_p hm hε hA hCv
  refine ⟨B, hB_pos, fun {p r} hp2 hpc hr hr1 σ hσ T b 𝓣 h𝓣 f hsupp ↦ ?_⟩
  let g : EuclideanSpace ℝ (Fin (m + 1)) →
      𝓢(EuclideanSpace ℝ (Fin ((m + 2) + r_flat)), ℂ) :=
    fun c ↦ sepSchFreqAff T.symm (-T.symm b) (f c)
  refine hypersurfaceDecouplingBound_freqAffine T.symm (-T.symm b) f (by linarith) ?_
  refine fubini_slice_decoupling 𝓣 g (by linarith) fun x₂ ↦ ?_
  refine hB hp2 hpc hr hr1 σ hσ 𝓣 h𝓣 _ fun c hc ↦ ?_
  refine tsupp_four_sepSchSlice_sub x₂ (g c)
    (isClosed_sepC2VertNbhd (continuous_quadPhase σ) _
      (isClosed_hypersurfaceCube _ _)) fun ξ hξ ↦ ?_
  have hpre := tsupport_fourier_schwartzFreqAffine_subset T.symm (-T.symm b) (f c) hξ
  have hT_eq : T (T.symm ξ + -T.symm b) + b = ξ := by simp [map_add, map_neg]
  simpa [hT_eq] using hsupp c hc _ hpre

end AffineSubspaceSlicing

/-! ### Section 4: Overlapping Flat 1D Slabs and Telescoping Refinement -/

section FlatSlabsAndTelescoping

/-- **Overlapping flat 1D slab $\ell^p(L^p)$ decoupling**: for `N` Schwartz functions supported in
parallel slabs `|⟪ξ, u⟫ - (a₀ + i * r)| ≤ M_w * r / 2` (`M_w ≥ 1`) along a unit vector `u`,
splitting into `q = ⌈M_w⌉₊` congruence classes mod `q` reduces to
`flat_direction_slab_lp_decoupling` with slab spacing `q * r`. -/
theorem flat_overlapping_slab_lp_decoupling {N d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1)))
    (hu : ‖u‖ = 1) (a₀ : ℝ) {r M_w p : ℝ} (hr : 0 < r) (hMw : 1 ≤ M_w) (hp2 : 2 ≤ p)
    (f : Fin N → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ))
    (hsupp : ∀ i : Fin N,
      ∀ ξ ∈ tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin (d + 1)) → ℂ)),
        |⟪ξ, u⟫ - (a₀ + (i : ℝ) * r)| ≤ M_w * r / 2) :
    let q : ℕ := ⌈M_w⌉₊
    HypersurfaceDecouplingBound Finset.univ f p p
      ((q : ℝ) ^ (1 - 1 / p) * (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) *
        (N : ℝ) ^ (1 - 2 / p))) := by
  intro q
  have hq_pos : 0 < q := Nat.ceil_pos.mpr (by linarith)
  have hq_ge : M_w ≤ (q : ℝ) := Nat.le_ceil M_w
  let π : Fin N → Fin q := fun i ↦ ⟨i.val % q, Nat.mod_lt _ hq_pos⟩
  have houter : HypersurfaceDecouplingBound (Finset.univ : Finset (Fin q))
      (fun t ↦ ∑ i ∈ Finset.univ.filter fun i ↦ π i = t, f i) p p
      ((q : ℝ) ^ (1 - 1 / p)) := by
    have htriv := hypersurfaceDecouplingBound_trivial (Finset.univ : Finset (Fin q))
      (fun t ↦ ∑ i ∈ Finset.univ.filter fun i ↦ π i = t, f i) (p := p) (by linarith)
    simpa using htriv
  have hinner : ∀ t : Fin q, t ∈ (Finset.univ : Finset (Fin q)) →
      HypersurfaceDecouplingBound (Finset.univ.filter fun i : Fin N ↦ π i = t) f p p
        (cubeCutoffL1Norm 1 * Real.sqrt 5 ^ (2 / p) * (N : ℝ) ^ (1 - 2 / p)) := fun t _ ↦ by
    let g : Fin N → 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) := fun j ↦
      if h : t.val + j.val * q < N then f ⟨t.val + j.val * q, h⟩ else 0
    have hqr_pos : 0 < (q : ℝ) * r := mul_pos (Nat.cast_pos.mpr hq_pos) hr
    have hg_supp : ∀ j : Fin N, ∀ ξ ∈ tsupport (𝓕 (g j : _ → ℂ)),
        |⟪ξ, u⟫ - ((a₀ + (t : ℝ) * r) + (j : ℝ) * ((q : ℝ) * r))| ≤
          (q : ℝ) * r / 2 := by
      intro j ξ hξ
      by_cases hlt : t.val + j.val * q < N
      · simp only [g, hlt, ↓reduceDIte] at hξ
        have hi := hsupp ⟨t.val + j.val * q, hlt⟩ ξ hξ
        have hcast : ((⟨t.val + j.val * q, hlt⟩ : Fin N) : ℝ) =
            (t : ℝ) + (j : ℝ) * (q : ℝ) := by push_cast; rfl
        rw [hcast] at hi
        have heq : a₀ + ((t : ℝ) + (j : ℝ) * (q : ℝ)) * r =
            (a₀ + (t : ℝ) * r) + (j : ℝ) * ((q : ℝ) * r) := by ring
        rw [heq] at hi
        exact hi.trans (by nlinarith)
      · simp only [g, hlt, ↓reduceDIte] at hξ
        have hzero : 𝓕 ((0 : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ)) : _ → ℂ) = 0 := by
          ext y; simp [Real.fourier_eq]
        rw [hzero, tsupport_zero] at hξ
        exact False.elim hξ
    have hflat :=
      flat_direction_slab_lp_decoupling u hu (a₀ + (t : ℝ) * r) hqr_pos hp2 g hg_supp
    let S_fib : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ π i = t
    let S_j : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ t.val + j.val * q < N
    have hbij : ∀ (α : Type) [AddCommMonoid α]
        (F : 𝓢(EuclideanSpace ℝ (Fin (d + 1)), ℂ) → α), F 0 = 0 →
        ∑ i ∈ S_fib, F (f i) = ∑ j : Fin N, F (g j) := fun α _ F hF0 ↦ by
      have h1 : ∑ j : Fin N, F (g j) = ∑ j ∈ S_j, F (g j) := by
        refine (Finset.sum_subset (Finset.subset_univ S_j) fun j _ hj ↦ ?_).symm
        have hnot : ¬(t.val + j.val * q < N) := by simpa [S_j] using hj
        simp [g, hnot, hF0]
      rw [h1]
      refine Finset.sum_bij
        (fun i _ ↦ ⟨i.val / q, lt_of_le_of_lt (Nat.div_le_self _ _) i.isLt⟩)
        (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_) (fun j hj ↦ ?_) (fun i hi ↦ ?_)
      · have hmod : i.val % q = t.val := congr_arg Fin.val (Finset.mem_filter.mp hi).2
        simp only [S_j, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiv : t.val + i.val / q * q = i.val := by
          rw [← hmod, mul_comm]; exact Nat.mod_add_div i.val q
        omega
      · have hmod1 : i₁.val % q = t.val := congr_arg Fin.val (Finset.mem_filter.mp hi₁).2
        have hmod2 : i₂.val % q = t.val := congr_arg Fin.val (Finset.mem_filter.mp hi₂).2
        have hdiv_eq : i₁.val / q = i₂.val / q := by simpa [Fin.mk.injEq] using h
        apply Fin.ext
        have h1' := Nat.mod_add_div i₁.val q
        have h2' := Nat.mod_add_div i₂.val q
        have hmul_eq : q * (i₁.val / q) = q * (i₂.val / q) := congr_arg (q * ·) hdiv_eq
        omega
      · have hlt : t.val + j.val * q < N := (Finset.mem_filter.mp hj).2
        refine ⟨⟨t.val + j.val * q, hlt⟩, ?_, ?_⟩
        · simp only [S_fib, Finset.mem_filter, Finset.mem_univ, true_and, π]
          apply Fin.ext
          change (t.val + j.val * q) % q = t.val
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt t.isLt]
        · apply Fin.ext
          change (t.val + j.val * q) / q = j.val
          rw [Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt t.isLt, zero_add]
      · have hmod : i.val % q = t.val := congr_arg Fin.val (Finset.mem_filter.mp hi).2
        have hdiv : t.val + i.val / q * q = i.val := by
          rw [← hmod, mul_comm]; exact Nat.mod_add_div i.val q
        have hlt : t.val + i.val / q * q < N := by omega
        simp only [g, hlt, ↓reduceDIte]
        exact congr_arg (fun x ↦ F (f x)) (Fin.ext hdiv.symm)
    rw [hypersurfaceDecouplingBound_iff] at hflat ⊢
    have hlhs := hbij (EuclideanSpace ℝ (Fin (d + 1)) → ℂ) (fun h ↦ (h : _ → ℂ)) rfl
    have hrhs := hbij ℝ≥0∞
      (fun h ↦ eLpNorm (h : _ → ℂ) (ENNReal.ofReal p) volume ^ p)
      (by simp [eLpNorm_zero, ENNReal.zero_rpow_of_pos (by linarith : (0 : ℝ) < p)])
    rwa [hlhs, hrhs]
  exact hypersurfaceDecouplingBound_repartition Finset.univ Finset.univ π
    (fun _ _ ↦ Finset.mem_univ _) f (by linarith) (by positivity) houter hinner

/-- **Multi-level telescoping decoupling**: composing `J` refinement steps along maps `π j`
multiplies the per-step decoupling constants `C j`. -/
theorem telescoping_decoupling {α : Type*} {d : ℕ} [DecidableEq α] :
    ∀ (J : ℕ) (I : Fin (J + 1) → Finset α) (π : Fin J → α → α)
      (_hπ : ∀ j : Fin J, ∀ a ∈ I j.succ, π j a ∈ I j.castSucc)
      (f : Fin (J + 1) → α → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
      (_hf_sum : ∀ j : Fin J, ∀ b ∈ I j.castSucc,
        f j.castSucc b = ∑ a ∈ (I j.succ).filter fun a ↦ π j a = b, f j.succ a)
      {p : ℝ} (_hp : 0 < p) {C₀ : ℝ} (_hC₀ : 0 ≤ C₀)
      (C : Fin J → ℝ) (_hC : ∀ j, 0 ≤ C j)
      (_h0 : HypersurfaceDecouplingBound (I 0) (f 0) p p C₀)
      (_hstep : ∀ j : Fin J, ∀ b ∈ I j.castSucc,
        HypersurfaceDecouplingBound ((I j.succ).filter fun a ↦ π j a = b)
          (f j.succ) p p (C j)),
      HypersurfaceDecouplingBound (I (Fin.last J)) (f (Fin.last J)) p p
        (C₀ * ∏ j : Fin J, C j)
  | 0, I, _, _, f, _, _, _, C₀, _, C, _, h0, _ => by
    simpa using h0
  | J + 1, I, π, hπ, f, hf_sum, p, hp, C₀, hC₀, C, hC, h0, hstep => by
    have hprev := telescoping_decoupling J
      (fun j ↦ I j.castSucc) (fun j ↦ π j.castSucc)
      (fun j a ha ↦ hπ j.castSucc a ha)
      (fun j ↦ f j.castSucc)
      (fun j b hb ↦ hf_sum j.castSucc b hb)
      hp hC₀ (fun j ↦ C j.castSucc) (fun j ↦ hC j.castSucc) h0
      (fun j b hb ↦ hstep j.castSucc b hb)
    have houter : HypersurfaceDecouplingBound (I (Fin.last J).castSucc)
        (fun b ↦ ∑ a ∈ (I (Fin.last J).succ).filter fun a ↦ π (Fin.last J) a = b,
          f (Fin.last J).succ a) p p (C₀ * ∏ j : Fin J, C j.castSucc) := by
      rw [hypersurfaceDecouplingBound_iff] at hprev ⊢
      have h1 : ∀ b ∈ I (Fin.last J).castSucc,
          f (Fin.last J).castSucc b =
            ∑ a ∈ (I (Fin.last J).succ).filter fun a ↦ π (Fin.last J) a = b,
              f (Fin.last J).succ a :=
        fun b hb ↦ hf_sum (Fin.last J) b hb
      have hsum1 : (∑ b ∈ I (Fin.last J).castSucc,
            ((∑ a ∈ (I (Fin.last J).succ).filter fun a ↦ π (Fin.last J) a = b,
              f (Fin.last J).succ a : 𝓢(_, ℂ)) : _ → ℂ)) =
          ∑ b ∈ I (Fin.last J).castSucc, (f (Fin.last J).castSucc b : _ → ℂ) :=
        Finset.sum_congr rfl fun b hb ↦ by rw [← h1 b hb]
      have hsum2 : ∑ b ∈ I (Fin.last J).castSucc,
            eLpNorm ((∑ a ∈ (I (Fin.last J).succ).filter fun a ↦ π (Fin.last J) a = b,
              f (Fin.last J).succ a : 𝓢(_, ℂ)) : _ → ℂ) (ENNReal.ofReal p) volume ^ p =
          ∑ b ∈ I (Fin.last J).castSucc,
            eLpNorm (f (Fin.last J).castSucc b : _ → ℂ) (ENNReal.ofReal p) volume ^ p :=
        Finset.sum_congr rfl fun b hb ↦ by rw [← h1 b hb]
      rwa [hsum1, hsum2]
    have hrep := hypersurfaceDecouplingBound_repartition
      (I (Fin.last J).castSucc) (I (Fin.last J).succ) (π (Fin.last J))
      (hπ (Fin.last J)) (f (Fin.last J).succ) hp
      (mul_nonneg hC₀ (Finset.prod_nonneg fun j _ ↦ hC j.castSucc))
      houter (hstep (Fin.last J))
    have hprod : C₀ * ∏ j : Fin (J + 1), C j =
        (C₀ * ∏ j : Fin J, C j.castSucc) * C (Fin.last J) := by
      rw [Fin.prod_univ_castSucc]; ring
    simpa [Fin.succ_last, hprod] using hrep

end FlatSlabsAndTelescoping

end MeasureTheory
