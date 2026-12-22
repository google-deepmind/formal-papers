/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.QSubharmonic

/-!
# Continuous $q$-Subharmonic Functions on Compact Sets

This module develops continuous $q$-subharmonic functions on compact subsets of finite-dimensional
complex inner product spaces `V` (Sibony 1987, *Duke Math. J.* 55; Fu–Straube 2001; Klimek 1991;
Straube 2010), defined as continuous functions on `X` that can be uniformly approximated on `X` by
continuous $q$-subharmonic functions on open neighborhoods of `X`, together with restriction, subset
monotonicity, pointwise maximum, cone closure, uniform-limit closure, and smooth
radial-mollification approximation on open neighborhoods.

## Main definitions

* `Complex.IsCompactQSubharmonic`: uniform-closure definition of continuous $q$-subharmonic
  functions on subsets `X ⊆ V`.

## Main results

* `Complex.isCompactQSubharmonic_def`, `Complex.isCompactQSubharmonic_iff`: definitional and
  logical characterizations of `Complex.IsCompactQSubharmonic`.
* `Complex.IsCompactQSubharmonic.continuousOn`, `Complex.IsCompactQSubharmonic.of_isQSubharmonicOn`,
  `Complex.IsCompactQSubharmonic.mono_set`: continuity, open-neighborhood restriction, and subset
  monotonicity.
* `Complex.IsCompactQSubharmonic.max`, `Complex.IsCompactQSubharmonic.add`,
  `Complex.IsCompactQSubharmonic.const_smul`, `Complex.IsCompactQSubharmonic.const`,
  `Complex.IsCompactQSubharmonic.of_uniform_limit`: pointwise maximum, convex cone, constant, and
  uniform-limit closure properties.
* `Complex.IsCompactQSubharmonic.exists_smooth_approx`: uniform approximation on a compact set `X`
  by `ContDiffOn ℝ ∞` continuous $q$-subharmonic functions on open neighborhoods of `X`.
* `Complex.isCompactQSubharmonic_norm_sq_closedBall_fin_two`: continuous $q$-subharmonicity of
  `z ↦ ‖z‖ ^ 2` on the closed unit ball of `EuclideanSpace ℂ (Fin 2)`.

## References

* N. Sibony, *Une classe de domaines pseudoconvexes*, Duke Math. J. **55** (1987), no. 2, 299–319,
  `doi:10.1215/s0012-7094-87-05516-5`.
* S. Fu and E. J. Straube, *Compactness in the $\overline{\partial}$-Neumann problem*, Complex
  Analysis and Geometry (Columbus, OH, 1999), Ohio State Univ. Math. Res. Inst. Publ., vol. 9,
  de Gruyter, Berlin, 2001, pp. 141–160, `doi:10.1515/9783110867817-009`.
* M. Klimek, *Pluripotential Theory*, London Math. Soc. Monogr. (N.S.), vol. 6, Oxford Univ. Press,
  New York, 1991, `doi:10.1093/oso/9780198535683.001.0001`.
* E. J. Straube, *Lectures on the $\mathcal{L}^2$-Sobolev Theory of the
  $\overline{\partial}$-Neumann Problem*, ESI Lect. Math. Phys., European Mathematical Society,
  Zürich, 2010, `doi:10.4171/076`.
* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).

## Tags

several complex variables, q-subharmonic, compact set, radial mollification, smooth approximation
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Complex

/-! ### Continuous $q$-Subharmonic Functions on Compact Sets -/

section CompactSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]

/-- A real-valued function `f : V → ℝ` is **continuous $q$-subharmonic** on a set `X ⊆ V` (for
compact `X`, in the sense of Sibony 1987) if `f` is continuous on `X` and can be uniformly
approximated on `X` by continuous $q$-subharmonic functions defined on open neighborhoods of `X`. -/
@[expose] def IsCompactQSubharmonic (q : ℕ) (X : Set V) (f : V → ℝ) : Prop :=
  ContinuousOn f X ∧
    ∀ ε > 0, ∃ (U : Set V) (u : V → ℝ),
      IsOpen U ∧ X ⊆ U ∧ IsQSubharmonicOn q u U ∧ ∀ z ∈ X, |u z - f z| < ε

/-- Definitional unfolding of `Complex.IsCompactQSubharmonic`. -/
theorem isCompactQSubharmonic_def (q : ℕ) (X : Set V) (f : V → ℝ) :
    IsCompactQSubharmonic q X f =
      (ContinuousOn f X ∧
        ∀ ε > 0, ∃ (U : Set V) (u : V → ℝ),
          IsOpen U ∧ X ⊆ U ∧ IsQSubharmonicOn q u U ∧ ∀ z ∈ X, |u z - f z| < ε) :=
  rfl

/-- Logical equivalence unfolding `Complex.IsCompactQSubharmonic`. -/
theorem isCompactQSubharmonic_iff {q : ℕ} {X : Set V} {f : V → ℝ} :
    IsCompactQSubharmonic q X f ↔
      ContinuousOn f X ∧
        ∀ ε > 0, ∃ (U : Set V) (u : V → ℝ),
          IsOpen U ∧ X ⊆ U ∧ IsQSubharmonicOn q u U ∧ ∀ z ∈ X, |u z - f z| < ε :=
  Iff.rfl

/-- A continuous $q$-subharmonic function on `X` is continuous on `X`. -/
theorem IsCompactQSubharmonic.continuousOn {q : ℕ} {X : Set V} {f : V → ℝ}
    (hf : IsCompactQSubharmonic q X f) : ContinuousOn f X :=
  hf.1

/-- Restriction of a continuous $q$-subharmonic function on an open neighborhood `U ⊇ X` is
continuous $q$-subharmonic on `X`. -/
theorem IsCompactQSubharmonic.of_isQSubharmonicOn {q : ℕ} {X U : Set V} {u : V → ℝ}
    (hU : IsOpen U) (hXU : X ⊆ U) (hu : IsQSubharmonicOn q u U) :
    IsCompactQSubharmonic q X u :=
  ⟨hu.1.mono hXU, fun ε hε ↦ ⟨U, u, hU, hXU, hu, fun z _ ↦ by rwa [sub_self, abs_zero]⟩⟩

/-- Continuous $q$-subharmonicity on compact sets is hereditary under subsets. -/
theorem IsCompactQSubharmonic.mono_set {q : ℕ} {X Y : Set V} {f : V → ℝ}
    (hf : IsCompactQSubharmonic q X f) (hYX : Y ⊆ X) : IsCompactQSubharmonic q Y f := by
  refine ⟨hf.1.mono hYX, fun ε hε ↦ ?_⟩
  obtain ⟨U, u, hU, hXU, hu, ha⟩ := hf.2 ε hε
  exact ⟨U, u, hU, hYX.trans hXU, hu, fun z hz ↦ ha z (hYX hz)⟩

/-- The pointwise maximum of two continuous $q$-subharmonic functions on `X` is continuous
$q$-subharmonic on `X`. -/
theorem IsCompactQSubharmonic.max {q : ℕ} {X : Set V} {f g : V → ℝ}
    (hf : IsCompactQSubharmonic q X f) (hg : IsCompactQSubharmonic q X g) :
    IsCompactQSubharmonic q X (fun z ↦ Max.max (f z) (g z)) := by
  refine ⟨hf.1.sup hg.1, fun ε hε ↦ ?_⟩
  obtain ⟨U₁, u₁, hU₁, hXU₁, hu₁, ha₁⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨U₂, u₂, hU₂, hXU₂, hu₂, ha₂⟩ := hg.2 (ε / 2) (half_pos hε)
  refine ⟨U₁ ∩ U₂, fun z ↦ Max.max (u₁ z) (u₂ z), hU₁.inter hU₂, subset_inter hXU₁ hXU₂,
    (hu₁.mono inter_subset_left).max (hu₂.mono inter_subset_right) (hU₁.inter hU₂),
    fun z hz ↦ ?_⟩
  have h1 : |Max.max (u₁ z) (u₂ z) - Max.max (f z) (u₂ z)| ≤ |u₁ z - f z| :=
    abs_max_sub_max_le_abs (u₁ z) (f z) (u₂ z)
  have h2 : |Max.max (f z) (u₂ z) - Max.max (f z) (g z)| ≤ |u₂ z - g z| := by
    rw [max_comm (f z) (u₂ z), max_comm (f z) (g z)]
    exact abs_max_sub_max_le_abs (u₂ z) (g z) (f z)
  calc |Max.max (u₁ z) (u₂ z) - Max.max (f z) (g z)|
      ≤ |Max.max (u₁ z) (u₂ z) - Max.max (f z) (u₂ z)| +
          |Max.max (f z) (u₂ z) - Max.max (f z) (g z)| := abs_sub_le _ _ _
    _ ≤ |u₁ z - f z| + |u₂ z - g z| := add_le_add h1 h2
    _ < ε / 2 + ε / 2 := add_lt_add (ha₁ z hz) (ha₂ z hz)
    _ = ε := add_halves ε

/-- A uniform limit on `X` of continuous $q$-subharmonic functions on `X` is continuous
$q$-subharmonic on `X`. -/
theorem IsCompactQSubharmonic.of_uniform_limit {q : ℕ} {X : Set V}
    {fseq : ℕ → V → ℝ} {f : V → ℝ}
    (hf : ∀ k, IsCompactQSubharmonic q X (fseq k))
    (hunif : TendstoUniformlyOn fseq f Filter.atTop X) :
    IsCompactQSubharmonic q X f := by
  refine ⟨hunif.continuousOn (Filter.Eventually.of_forall fun k ↦ (hf k).1).frequently,
    fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (half_pos hε)).exists
  obtain ⟨U, u, hU, hXU, hu, ha⟩ := (hf N).2 (ε / 2) (half_pos hε)
  refine ⟨U, u, hU, hXU, hu, fun z hz ↦ ?_⟩
  have h1 : |fseq N z - f z| < ε / 2 := by
    rw [← Real.dist_eq, dist_comm]
    exact hN z hz
  calc |u z - f z| ≤ |u z - fseq N z| + |fseq N z - f z| := abs_sub_le _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (ha z hz) h1
    _ = ε := add_halves ε

/-- The pointwise sum of two continuous $q$-subharmonic functions on `X` is continuous
$q$-subharmonic on `X`. -/
theorem IsCompactQSubharmonic.add {q : ℕ} {X : Set V} {f g : V → ℝ}
    (hf : IsCompactQSubharmonic q X f) (hg : IsCompactQSubharmonic q X g) :
    IsCompactQSubharmonic q X (fun z ↦ f z + g z) := by
  refine ⟨hf.1.add hg.1, fun ε hε ↦ ?_⟩
  obtain ⟨U₁, u₁, hU₁, hXU₁, hu₁, ha₁⟩ := hf.2 (ε / 2) (half_pos hε)
  obtain ⟨U₂, u₂, hU₂, hXU₂, hu₂, ha₂⟩ := hg.2 (ε / 2) (half_pos hε)
  refine ⟨U₁ ∩ U₂, fun z ↦ u₁ z + u₂ z, hU₁.inter hU₂, subset_inter hXU₁ hXU₂,
    (hu₁.mono inter_subset_left).add (hu₂.mono inter_subset_right) (hU₁.inter hU₂),
    fun z hz ↦ ?_⟩
  calc |(u₁ z + u₂ z) - (f z + g z)| = |(u₁ z - f z) + (u₂ z - g z)| := by rw [add_sub_add_comm]
    _ ≤ |u₁ z - f z| + |u₂ z - g z| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add (ha₁ z hz) (ha₂ z hz)
    _ = ε := add_halves ε

/-- Scaling a continuous $q$-subharmonic function on `X` by a nonnegative real scalar preserves
continuous $q$-subharmonicity on `X`. -/
theorem IsCompactQSubharmonic.const_smul {q : ℕ} {X : Set V} {f : V → ℝ}
    (hf : IsCompactQSubharmonic q X f) {c : ℝ} (hc : 0 ≤ c) :
    IsCompactQSubharmonic q X (fun z ↦ c * f z) := by
  refine ⟨hf.1.const_smul c, fun ε hε ↦ ?_⟩
  obtain ⟨U, u, hU, hXU, hu, ha⟩ := hf.2 (ε / (c + 1)) (div_pos hε (by linarith))
  refine ⟨U, fun z ↦ c * u z, hU, hXU, hu.const_smul hc, fun z hz ↦ ?_⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  calc c * |u z - f z| ≤ c * (ε / (c + 1)) := mul_le_mul_of_nonneg_left (ha z hz).le hc
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
      nlinarith

/-- Every real constant function is continuous $q$-subharmonic on any set `X`. -/
theorem IsCompactQSubharmonic.const (q : ℕ) (X : Set V) (c : ℝ) :
    IsCompactQSubharmonic q X (fun _ : V ↦ c) :=
  IsCompactQSubharmonic.of_isQSubharmonicOn isOpen_univ (Set.subset_univ X)
    (isQSubharmonicOn_const q c Set.univ)

omit [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [MeasurableSpace V] [BorelSpace V] in
private lemma exists_pos_subset_shrunkDomain_of_isCompact {X U₀ : Set V}
    (hX : IsCompact X) (hXne : X.Nonempty) (hU₀ : IsOpen U₀) (hXU₀ : X ⊆ U₀) :
    ∃ r₀ > 0, X ⊆ Metric.shrunkDomain U₀ r₀ := by
  rcases eq_or_ne U₀ univ with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ _ ↦ Metric.mem_shrunkDomain_iff.mpr ⟨trivial, Or.inl rfl⟩⟩
  · have hcompl_ne : U₀ᶜ.Nonempty := nonempty_compl.mpr hne
    obtain ⟨x₀, hx₀X, hx₀_min⟩ := hX.exists_isMinOn hXne
      (Metric.continuous_infDist_pt U₀ᶜ).continuousOn
    have hd₀ : 0 < infDist x₀ U₀ᶜ :=
      (hU₀.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (notMem_compl_iff.mpr (hXU₀ hx₀X))
    refine ⟨infDist x₀ U₀ᶜ / 2, half_pos hd₀, fun x hx ↦
      Metric.mem_shrunkDomain_iff.mpr ⟨hXU₀ hx, Or.inr ?_⟩⟩
    have hle : infDist x₀ U₀ᶜ ≤ infDist x U₀ᶜ := hx₀_min hx
    linarith

/-- **Smooth approximation on compact sets**: if `X ⊆ V` is compact and `f` is continuous
$q$-subharmonic on `X`, then for every `ε > 0` there exist an open neighborhood `U ⊇ X` and a
smooth (`ContDiffOn ℝ ∞`) continuous $q$-subharmonic function `g` on `U` with `|g z - f z| < ε`
for all `z ∈ X`. -/
theorem IsCompactQSubharmonic.exists_smooth_approx {q : ℕ} {X : Set V} {f : V → ℝ}
    (hX : IsCompact X) (hf : IsCompactQSubharmonic q X f) {ε : ℝ} (hε : 0 < ε) :
    ∃ (U : Set V) (g : V → ℝ),
      IsOpen U ∧ X ⊆ U ∧ ContDiffOn ℝ ∞ g U ∧ IsQSubharmonicOn q g U ∧
        ∀ z ∈ X, |g z - f z| < ε := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
  obtain ⟨U₀, u, hU₀, hXU₀, hu, ha⟩ := hf.2 (ε / 2) (half_pos hε)
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · exact ⟨U₀, fun _ ↦ 0, hU₀, empty_subset _, contDiffOn_const,
      isQSubharmonicOn_const q 0 U₀, fun _ hz ↦ False.elim hz⟩
  · -- Step 1: Shrink `U₀` uniformly inside `U₀` while keeping `X` strictly interior.
    obtain ⟨r₀, hr₀, hXr₀⟩ := exists_pos_subset_shrunkDomain_of_isCompact hX hXne hU₀ hXU₀
    obtain ⟨s, hsX, hcover⟩ := hX.elim_nhds_subcover (fun x ↦ ball x (r₀ / 2))
      (fun x _ ↦ ball_mem_nhds x (half_pos hr₀))
    let K : Set V := ⋃ x ∈ s, closedBall x r₀
    have hK_comp : IsCompact K := s.isCompact_biUnion fun x _ ↦ isCompact_closedBall x r₀
    have hKU₀ : K ⊆ U₀ := iUnion₂_subset fun x hx ↦
      Metric.closedBall_subset_of_mem_shrunkDomain (hXr₀ (hsX x hx))
    have hXK : X ⊆ K := hcover.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by linarith)))
    -- Step 2: Mollify `u` at scale `δ` matching uniform continuity of `u` on `K`.
    obtain ⟨δ₁, hδ₁, hunif⟩ := Metric.uniformContinuousOn_iff.mp
      (hK_comp.uniformContinuousOn_of_continuous (hu.1.mono hKU₀)) (ε / 4) (by positivity)
    let δ : ℝ := min (r₀ / 2) (δ₁ / 2)
    have hδ : 0 < δ := lt_min (half_pos hr₀) (half_pos hδ₁)
    let U : Set V := Metric.shrunkDomain U₀ δ
    let g : V → ℝ := MeasureTheory.radialMollification MeasureTheory.normalizedRadialBump δ u
    have hXU : X ⊆ U := hXr₀.trans (Metric.shrunkDomain_anti_right
      ((min_le_left _ _).trans (by linarith)))
    refine ⟨U, g, hU₀.shrunkDomain δ, hXU,
      contDiffOn_radialMollification_normalizedRadialBump hu.1 hδ,
      isQSubharmonicOn_radialMollification hU₀ hu hδ, fun z hz ↦ ?_⟩
    -- Step 3: Bound `|g z - u z| ≤ ε / 4` on `X` via uniform continuity on `K` and `ha`.
    obtain ⟨xᵢ, hxᵢs, hzxᵢ⟩ := mem_iUnion₂.mp (hcover hz)
    have hzyK : ∀ y ∈ closedBall (0 : V) δ, z - y ∈ K := fun y hy ↦ by
      refine mem_iUnion₂.mpr ⟨xᵢ, hxᵢs, mem_closedBall.mpr ?_⟩
      have hy_norm : ‖y‖ ≤ r₀ / 2 := (mem_closedBall_zero_iff.mp hy).trans (min_le_left _ _)
      calc dist (z - y) xᵢ ≤ dist (z - y) z + dist z xᵢ := dist_triangle (z - y) z xᵢ
        _ ≤ r₀ / 2 + r₀ / 2 := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact add_le_add hy_norm (mem_ball.mp hzxᵢ).le
        _ = r₀ := add_halves r₀
    have hgu : |g z - u z| ≤ ε / 4 :=
      abs_radialMollification_sub_le_of_ball (hu.1.mono hKU₀) hδ hzyK fun y hy ↦ by
        have hdist : dist (z - y) z < δ₁ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact (mem_closedBall_zero_iff.mp hy).trans_lt
            ((min_le_right _ _).trans_lt (half_lt_self hδ₁))
        rw [← Real.dist_eq]
        exact (hunif (z - y) (hzyK y hy) z (hXK hz) hdist).le
    calc |g z - f z| ≤ |g z - u z| + |u z - f z| := abs_sub_le _ _ _
      _ < ε / 4 + ε / 2 := add_lt_add_of_le_of_lt hgu (ha z hz)
      _ < ε := by linarith

end CompactSets

/-! ### Concrete Example -/

section Witness

/-- On the closed unit ball of `EuclideanSpace ℂ (Fin 2)`, the squared Euclidean norm
`z ↦ ‖z‖ ^ 2` is continuous $q$-subharmonic for every `q : ℕ`. -/
theorem isCompactQSubharmonic_norm_sq_closedBall_fin_two (q : ℕ) :
    IsCompactQSubharmonic q (Metric.closedBall (0 : EuclideanSpace ℂ (Fin 2)) 1)
      (fun z ↦ ‖z‖ ^ 2) :=
  IsCompactQSubharmonic.of_isQSubharmonicOn isOpen_univ (Set.subset_univ _)
    (isQSubharmonicOn_norm_sq_fin_two q)

end Witness

end Complex
