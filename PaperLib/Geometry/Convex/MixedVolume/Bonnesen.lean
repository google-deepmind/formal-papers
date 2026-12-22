module

public import PaperLib.Geometry.Convex.DualCurvature.Variational
public import PaperLib.Geometry.Convex.MixedVolume.RelativeRadii

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The Planar Relative Bonnesen Inequality

This module establishes the planar Steiner--Minkowski quadratic area expansion
$$|K + t L| = |K| + 2 t V(K, L) + t^2 |L| \qquad (t \ge 0)$$
and the planar relative Bonnesen inequality
$$2 V(K, L) \ge \frac{|K|}{t} + t |L| \qquad (r(K, L) \le t \le R(K, L))$$
(Schneider, *Convex Bodies: The Brunn--Minkowski Theory*, Section 7.2, Theorem 7.2.2), proved via
the inner parallel body family $K_s = \{ x \in \mathbb{R}^2 : x + s L \subseteq K \}$ and
Aleksandrov's first variational formula for Wulff perturbations, together with its Minkowski-sum
corollary and equality/strict-inequality witnesses.

## Main declarations

- `ConvexBody.volumeReal_add_smul_fin_two`: planar Steiner--Minkowski area expansion
  $|K + t L| = |K| + 2 t V(K, L) + t^2 |L|$.
- `ConvexBody.relative_bonnesen_fin_two`: planar relative Bonnesen inequality
  $2 V(K, L) \ge |K|/t + t |L|$ for $r(K, L) \le t \le R(K, L)$.
- `ConvexBody.relative_bonnesen_add_fin_two`: Minkowski-sum corollary
  $|K + L| \ge (1 + 1/t) |K| + (1 + t) |L|$.
- `ConvexBody.relative_bonnesen_unitBall_fin_two`, `ConvexBody.relative_bonnesen_strict_fin_two`:
  equality and strict-inequality witnesses on `EuclideanSpace ℝ (Fin 2)`.

## References

* Dongmeng Xi, *A very short unified proof of Dar's conjecture and Log-Brunn--Minkowski in the
  plane*, arXiv:2609.08495 (2026) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped BigOperators ENNReal Pointwise RealInnerProductSpace

namespace ConvexBody

section PlanarBonnesen

/-- In the plane $\mathbb{R}^2$, the area of $K + t L$ for $t \ge 0$ expands as
$|K + t L| = |K| + 2 t V(K, L) + t^2 |L|$. -/
theorem volumeReal_add_smul_fin_two (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {t : ℝ} (ht : 0 ≤ t) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K + t • L : ConvexBody _) : Set _) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) +
        2 * t * mixedVolume ![K, L] +
        t ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) := by
  let B : Fin 2 → ConvexBody (EuclideanSpace ℝ (Fin 2)) := ![K, L]
  let c : Fin 2 → ℝ := ![(1 : ℝ), t]
  have hsum : (∑ r : Fin 2, c r • B r : ConvexBody (EuclideanSpace ℝ (Fin 2))) = K + t • L := by
    rw [Fin.sum_univ_two]; simp [B, c]
  rw [← hsum]
  have hpoly := volume_sum_smul_eq_sum_mixedVolume (n := 2) (m := 2) (by decide) B c
    (fun r ↦ by fin_cases r <;> simp [c, ht])
  rw [hpoly]
  have hfin : ∀ f : Fin 2 → Fin 2,
      (fun i : Fin 2 ↦ B (f i)) = ![B (f 0), B (f 1)] := fun f ↦ by
    ext i; fin_cases i <;> rfl
  have hcard : (∑ j : Fin 2 → Fin 2, mixedVolume (B ∘ j) * ∏ i : Fin 2, c (j i)) =
      mixedVolume ![K, K] * (1 * 1) + mixedVolume ![K, L] * (1 * t) +
        mixedVolume ![L, K] * (t * 1) + mixedVolume ![L, L] * (t * t) := by
    let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun f ↦ (f 0, f 1)
        invFun := fun p ↦ ![p.1, p.2]
        left_inv := fun f ↦ by ext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by simp }
    rw [Fintype.sum_equiv e _ (fun p : Fin 2 × Fin 2 ↦
      mixedVolume ![B p.1, B p.2] * (c p.1 * c p.2)) (fun f ↦ by
      simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_two]
      congr 1; exact congrArg mixedVolume (hfin f))]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [B, c]; ring
  rw [hcard]
  have hKK : mixedVolume ![K, K] =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) := by
    have := mixedVolume_const (n := 2) (by decide) K
    convert this using 1; congr 1; ext i; fin_cases i <;> rfl
  have hLL : mixedVolume ![L, L] =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) := by
    have := mixedVolume_const (n := 2) (by decide) L
    convert this using 1; congr 1; ext i; fin_cases i <;> rfl
  have hLK : mixedVolume ![L, K] = mixedVolume ![K, L] := by
    have := mixedVolume_comp_perm (n := 2) ![K, L] (Equiv.swap (0 : Fin 2) 1)
    convert this using 1; congr 1; ext i; fin_cases i <;> rfl
  rw [hKK, hLL, hLK]; ring

private lemma monotone_of_leftContinuous_of_rightDeriv_nonneg {φ : ℝ → ℝ}
    (hleft : ∀ s ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt φ (Iic s) s)
    (hderiv : ∀ s ∈ Ico (0 : ℝ) 1, ∃ d ≥ 0, HasDerivWithinAt φ d (Ici s) s) :
    φ 0 ≤ φ 1 := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let ψ : ℝ → ℝ := fun s ↦ φ s + ε * s
  suffices h : ψ 0 ≤ ψ 1 by simp only [ψ, mul_zero, add_zero, mul_one] at h; linarith
  by_contra hlt
  push Not at hlt
  let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | ∀ t ∈ Icc (0 : ℝ) s, ψ 0 ≤ ψ t}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, fun t ht ↦ by
    have : t = 0 := le_antisymm ht.2 ht.1; subst this; exact le_rfl⟩
  have hSbdd : BddAbove S := ⟨1, fun _ hs ↦ hs.1.2⟩
  let s₀ := sSup S
  have hs₀_ge : 0 ≤ s₀ := le_csSup hSbdd h0S
  have hs₀_le : s₀ ≤ 1 := csSup_le ⟨0, h0S⟩ fun _ hs ↦ hs.1.2
  have hψ_ge_lt : ∀ t ∈ Ico (0 : ℝ) s₀, ψ 0 ≤ ψ t := fun t ht ↦ by
    obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ ht.2
    exact hsS.2 t ⟨ht.1, hts.le⟩
  have hψs₀ : ψ 0 ≤ ψ s₀ := by
    by_cases hs₀0 : s₀ = 0
    · rw [hs₀0]
    · have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_ge (Ne.symm hs₀0)
      have hψ_left : ContinuousWithinAt ψ (Iic s₀) s₀ :=
        (hleft s₀ ⟨hs₀_pos, hs₀_le⟩).add (continuous_const.mul continuous_id).continuousWithinAt
      have hmem_nhds : Ioo (0 : ℝ) s₀ ∈ 𝓝[<] s₀ := Ioo_mem_nhdsLT hs₀_pos
      have hev : ∀ᶠ t in 𝓝[<] s₀, ψ 0 ≤ ψ t :=
        Filter.mem_of_superset hmem_nhds fun t ht ↦ hψ_ge_lt t ⟨ht.1.le, ht.2⟩
      have hlim : Tendsto ψ (𝓝[<] s₀) (𝓝 (ψ s₀)) :=
        hψ_left.tendsto.mono_left (nhdsWithin_mono s₀ Iio_subset_Iic_self)
      have : NeBot (𝓝[<] s₀) := nhdsLT_neBot s₀
      exact ge_of_tendsto hlim hev
  have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_le fun h1 ↦ by rw [h1] at hψs₀; linarith
  obtain ⟨d, hd, hφd⟩ := hderiv s₀ ⟨hs₀_ge, hs₀_lt1⟩
  have hlin_d : HasDerivWithinAt (fun s : ℝ ↦ ε * s) ε (Ici s₀) s₀ := by
    simpa [mul_one] using ((hasDerivAt_id s₀).const_mul ε).hasDerivWithinAt
  have hψd : HasDerivWithinAt ψ (d + ε) (Ici s₀) s₀ := hφd.add hlin_d
  have hslope : Tendsto (fun t ↦ (t - s₀)⁻¹ * (ψ t - ψ s₀)) (𝓝[>] s₀) (𝓝 (d + ε)) := by
    have hsub : Ioi s₀ ⊆ Ici s₀ \ {s₀} := fun x hx ↦ ⟨le_of_lt hx, ne_of_gt hx⟩
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hψd).mono_left (nhdsWithin_mono s₀ hsub)
    refine h1.congr fun t ↦ by simp [slope_def_field, div_eq_inv_mul]
  have hpos_ev : ∀ᶠ t in 𝓝[>] s₀, 0 < (t - s₀)⁻¹ * (ψ t - ψ s₀) :=
    hslope.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hpos_ev)
  let s₁ : ℝ := min 1 (s₀ + δ / 2)
  have hs₁_gt : s₀ < s₁ := lt_min hs₀_lt1 (by linarith)
  have hs₁_in : s₁ ∈ S := by
    refine ⟨⟨hs₀_ge.trans hs₁_gt.le, min_le_left _ _⟩, fun t ht ↦ ?_⟩
    by_cases hts₀ : t < s₀
    · exact hψ_ge_lt t ⟨ht.1, hts₀⟩
    · by_cases hteq : t = s₀
      · rwa [hteq]
      · have hgt : s₀ < t := lt_of_le_of_ne (not_lt.mp hts₀) (Ne.symm hteq)
        have hdist : dist t s₀ < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          have : t ≤ s₀ + δ / 2 := ht.2.trans (min_le_right _ _)
          linarith
        have hpos := hδ_prop hdist hgt
        have hsub : 0 < ψ t - ψ s₀ :=
          (mul_pos_iff_of_pos_left (inv_pos.mpr (sub_pos.mpr hgt))).mp hpos
        linarith
  have := le_csSup hSbdd hs₁_in
  linarith

private lemma innerParallel_eq_wulffPerturb
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))))
    (hLK : L ≤ K) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    {x : EuclideanSpace ℝ (Fin 2) |
        x +ᵥ ((s + δ) • (L : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
          (K : Set (EuclideanSpace ℝ (Fin 2)))} =
      Convex.wulffPerturb
        {x : EuclideanSpace ℝ (Fin 2) |
          x +ᵥ (s • (L : Set (EuclideanSpace ℝ (Fin 2)))) ⊆
            (K : Set (EuclideanSpace ℝ (Fin 2)))}
        (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ -L.innerSupportFun v.val) δ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let Ks_set : Set E := {x | x +ᵥ (s • (L : Set E)) ⊆ (K : Set E)}
  have hKs_conv : Convex ℝ Ks_set := by
    intro x hx y hy a b ha hb hab z hz
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
    have h1 : x + s • w ∈ (K : Set E) := hx (Set.mem_vadd_set.mpr ⟨s • w, ⟨w, hw, rfl⟩, rfl⟩)
    have h2 : y + s • w ∈ (K : Set E) := hy (Set.mem_vadd_set.mpr ⟨s • w, ⟨w, hw, rfl⟩, rfl⟩)
    have hcomb := K.convex h1 h2 ha hb hab
    convert hcomb using 1
    simp only [vadd_eq_add]
    calc a • x + b • y + s • w = a • x + b • y + (a + b) • (s • w) := by rw [hab, one_smul]
      _ = a • (x + s • w) + b • (y + s • w) := by module
  have hKs_cl : IsClosed Ks_set := by
    have : Ks_set = ⋂ w ∈ (L : Set E), {x : E | x + s • w ∈ (K : Set E)} := by
      ext x; simp [Ks_set, Set.subset_def, Set.mem_vadd_set, Set.mem_smul_set]
    rw [this]
    exact isClosed_biInter fun w _ ↦ K.isClosed.preimage (continuous_id.add continuous_const)
  have hKs_sub_K : Ks_set ⊆ (K : Set E) := fun x hx ↦ by
    have h0mem : (0 : E) ∈ (L : Set E) := interior_subset h0L
    simpa [vadd_eq_add] using hx (Set.mem_vadd_set.mpr ⟨s • (0 : E), ⟨0, h0mem, rfl⟩, rfl⟩)
  have hKs_cpt : IsCompact Ks_set := K.isCompact.of_isClosed_subset hKs_cl hKs_sub_K
  have hKs_ne : Ks_set.Nonempty := ⟨0, by
    intro z hz
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
    have h0mem : (0 : E) ∈ (L : Set E) := interior_subset h0L
    have hsw : s • w ∈ (L : Set E) := by
      have := L.convex hw h0mem hs0 (sub_nonneg.mpr hs1.le) (by ring)
      simpa using this
    simpa [vadd_eq_add] using hLK hsw⟩
  let Ks : ConvexBody E := ⟨Ks_set, hKs_conv, hKs_cpt, hKs_ne⟩
  have hstep1 : {x : E | x +ᵥ ((s + δ) • (L : Set E)) ⊆ (K : Set E)} =
      {x : E | x +ᵥ (δ • (L : Set E)) ⊆ Ks_set} := by
    ext x; constructor
    · intro hx z₁ hz₁ z₂ hz₂
      obtain ⟨u₁, hu₁, rfl⟩ := Set.mem_vadd_set.mp hz₁
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu₁
      obtain ⟨u₂, hu₂, rfl⟩ := Set.mem_vadd_set.mp hz₂
      obtain ⟨z, hz, rfl⟩ := Set.mem_smul_set.mp hu₂
      by_cases hsd : s + δ = 0
      · have hs' : s = 0 := by linarith
        have hδ' : δ = 0 := by linarith
        subst hs'; subst hδ'
        simpa [vadd_eq_add] using hx (Set.mem_vadd_set.mpr ⟨0, ⟨y, hy, by simp⟩, rfl⟩)
      · have hsd_pos : 0 < s + δ := lt_of_le_of_ne (by linarith) (Ne.symm hsd)
        let u : E := (δ / (s + δ)) • y + (s / (s + δ)) • z
        have hu : u ∈ (L : Set E) := L.convex hy hz (div_nonneg hδ hsd_pos.le)
          (div_nonneg hs0 hsd_pos.le) (by field_simp; ring)
        have hmem := hx (Set.mem_vadd_set.mpr ⟨(s + δ) • u, ⟨u, hu, rfl⟩, rfl⟩)
        convert hmem using 1
        simp only [vadd_eq_add, u, smul_add, smul_smul, mul_div_cancel₀ _ hsd_pos.ne']
        abel
    · intro hx z hz
      obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
      have h1 : x + δ • y ∈ Ks_set := hx (Set.mem_vadd_set.mpr ⟨δ • y, ⟨y, hy, rfl⟩, rfl⟩)
      have h2 := h1 (Set.mem_vadd_set.mpr ⟨s • y, ⟨y, hy, rfl⟩, rfl⟩)
      convert h2 using 1
      simp only [vadd_eq_add, add_smul]; abel
  rw [hstep1]
  ext x
  rw [Convex.mem_wulffPerturb_iff]
  change (x +ᵥ (δ • (L : Set E)) ⊆ (Ks : Set E)) ↔ _
  have h_iff : (x +ᵥ (δ • (L : Set E)) ⊆ (Ks : Set E)) ↔
      ∀ v : Metric.sphere (0 : E) 1,
        ⟪x, v.val⟫ + δ * L.innerSupportFun v.val ≤ Ks.innerSupportFun v.val := by
    constructor
    · intro hx v
      obtain ⟨y, hy, hyEq⟩ := L.exists_mem_inner_eq_innerSupportFun v.val
      have hmem : x + δ • y ∈ (Ks : Set E) := hx (Set.mem_vadd_set.mpr ⟨δ • y, ⟨y, hy, rfl⟩, rfl⟩)
      have hle := Ks.inner_le_innerSupportFun v.val hmem
      rw [inner_add_left, real_inner_smul_left, hyEq] at hle
      exact hle
    · intro hv z hz
      obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
      rw [← Convex.wulffShape_innerSupportFun_eq Ks, Convex.mem_wulffShape_iff]
      intro v
      rw [vadd_eq_add, inner_add_left, real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left (L.inner_le_innerSupportFun v.val hy) hδ, hv v]
  rw [h_iff]
  refine forall_congr' fun v ↦ ?_
  have hsf : Convex.supportFun Ks_set v.val = Ks.innerSupportFun v.val :=
    Convex.supportFun_eq_innerSupportFun Ks v.val
  rw [hsf]; constructor <;> intro h <;> linarith

private lemma relative_bonnesen_unit_inradius
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (h0L : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin 2))))
    (hLK : L ≤ K) (hr : relativeInradius K L = 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) +
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤
      2 * mixedVolume ![K, L] := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hL_int : (interior (L : Set E)).Nonempty := ⟨0, h0L⟩
  let Kset : ℝ → Set E := fun s ↦ {x : E | x +ᵥ (s • (L : Set E)) ⊆ (K : Set E)}
  have hKset_sub_K : ∀ s ∈ Icc (0 : ℝ) 1, Kset s ⊆ (K : Set E) := fun s _ x hx ↦ by
    simpa [vadd_eq_add] using
      hx (Set.mem_vadd_set.mpr ⟨s • (0 : E), ⟨0, interior_subset h0L, rfl⟩, rfl⟩)
  have hKset_cl : ∀ s : ℝ, IsClosed (Kset s) := fun s ↦ by
    have : Kset s = ⋂ w ∈ (L : Set E), {x : E | x + s • w ∈ (K : Set E)} := by
      ext x; simp [Kset, Set.subset_def, Set.mem_vadd_set, Set.mem_smul_set]
    rw [this]
    exact isClosed_biInter fun w _ ↦ K.isClosed.preimage (continuous_id.add continuous_const)
  have hKset_conv : ∀ s : ℝ, Convex ℝ (Kset s) := fun s x hx y hy a b ha hb hab z hz ↦ by
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
    have h1 := hx (Set.mem_vadd_set.mpr ⟨s • w, ⟨w, hw, rfl⟩, rfl⟩)
    have h2 := hy (Set.mem_vadd_set.mpr ⟨s • w, ⟨w, hw, rfl⟩, rfl⟩)
    convert K.convex h1 h2 ha hb hab using 1
    simp only [vadd_eq_add]
    calc a • x + b • y + s • w = a • x + b • y + (a + b) • (s • w) := by rw [hab, one_smul]
      _ = a • (x + s • w) + b • (y + s • w) := by module
  have hKset_ge_smul : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • (L : Set E) ⊆ Kset s := by
    intro s hs z₁ hz₁ z₂ hz₂
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hz₁
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz₂
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
    exact hLK (L.convex hy hw (sub_nonneg.mpr hs.2) hs.1 (by ring))
  have hKset_anti : AntitoneOn Kset (Icc (0 : ℝ) 1) := by
    intro s₁ hs₁ s₂ hs₂ h12 x hx z hz
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
    obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
    have h0mem : (0 : E) ∈ (L : Set E) := interior_subset h0L
    by_cases hs₂0 : s₂ = 0
    · have hs₁0 : s₁ = 0 := le_antisymm (h12.trans hs₂0.le) hs₁.1
      subst hs₁0; subst hs₂0
      exact hx (Set.mem_vadd_set.mpr ⟨(0 : ℝ) • w, ⟨w, hw, rfl⟩, rfl⟩)
    · have hs₂pos : 0 < s₂ := lt_of_le_of_ne hs₂.1 (Ne.symm hs₂0)
      have hcomb : (s₁ / s₂) • w ∈ (L : Set E) := by
        have := L.convex hw h0mem (div_nonneg hs₁.1 hs₂pos.le)
          (sub_nonneg.mpr ((div_le_one hs₂pos).mpr h12)) (by ring)
        simpa using this
      have hmem := hx (Set.mem_vadd_set.mpr ⟨s₂ • ((s₁ / s₂) • w), ⟨_, hcomb, rfl⟩, rfl⟩)
      rwa [smul_smul, mul_div_cancel₀ _ hs₂pos.ne'] at hmem
  have hKset0 : Kset 0 = (K : Set E) := by
    ext x
    constructor
    · intro hx; obtain ⟨w, hw⟩ := L.nonempty
      simpa [vadd_eq_add] using hx (Set.mem_vadd_set.mpr ⟨(0 : ℝ) • w, ⟨w, hw, rfl⟩, rfl⟩)
    · intro hx z hz
      obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
      obtain ⟨w, _, rfl⟩ := Set.mem_smul_set.mp hu
      simpa [vadd_eq_add] using hx
  -- At s = 1, Kset 1 has empty interior, hence Lebesgue measure zero.
  have hKset1_vol : (volume : Measure E).real (Kset 1) = 0 := by
    have hint_empty : interior (Kset 1) = ∅ := by
      by_contra hne
      obtain ⟨x₁, hx₁⟩ := Set.ne_empty_iff_nonempty.mp hne
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₁)
      obtain ⟨R, hR⟩ := L.isBounded.subset_closedBall (0 : E)
      let M : ℝ := max R 1
      have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
      let ε : ℝ := δ / (2 * M)
      have hε : 0 < ε := by positivity
      have hsub : x₁ +ᵥ ((1 + ε) • (L : Set E)) ⊆ (K : Set E) := by
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
        have hxy : x₁ + ε • y ∈ Kset 1 := hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg hε.le]
          have hyM : ‖y‖ ≤ M := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 1)
          calc ε * ‖y‖ ≤ ε * M := mul_le_mul_of_nonneg_left hyM hε.le
            _ = δ / 2 := by dsimp [ε]; field_simp
            _ < δ := half_lt_self hδ
        have hmem := hxy (Set.mem_vadd_set.mpr ⟨(1 : ℝ) • y, ⟨y, hy, rfl⟩, rfl⟩)
        convert hmem using 1
        simp only [vadd_eq_add, add_smul, one_smul]; abel
      have hle := le_relativeInradius hL_int (by linarith : 0 < 1 + ε) hsub
      linarith
    have hnot_top : affineSpan ℝ (Kset 1) ≠ ⊤ := fun htop ↦ by
      have hne_int := (hKset_conv 1).interior_nonempty_iff_affineSpan_eq_top.mpr htop
      rw [hint_empty] at hne_int; exact Set.not_nonempty_empty hne_int
    have hzero : (volume : Measure E) (Kset 1) = 0 :=
      measure_mono_null (subset_affineSpan ℝ (Kset 1))
        (Measure.addHaar_affineSubspace volume (affineSpan ℝ (Kset 1)) hnot_top)
    simp [Measure.real, hzero]
  let g : ℝ → ℝ := fun s ↦ (volume : Measure E).real (Kset s)
  let φ : ℝ → ℝ := fun s ↦
    g s + 2 * s * mixedVolume ![K, L] - s ^ 2 * (volume : Measure E).real (L : Set E)
  -- Left continuity of g on (0, 1] from continuity of finite measure from above.
  have hg_left : ∀ s₀ ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt g (Iic s₀) s₀ := by
    intro s₀ hs₀
    let a : ℕ → ℝ := fun n ↦ s₀ * (1 - (n + 2 : ℝ)⁻¹)
    have ha_mem : ∀ n, a n ∈ Icc (0 : ℝ) 1 := fun n ↦ by
      have h1 : (n + 2 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have h2 : (0 : ℝ) ≤ (n + 2 : ℝ)⁻¹ := by positivity
      exact ⟨mul_nonneg hs₀.1.le (by linarith),
        (mul_le_of_le_one_right hs₀.1.le (by linarith)).trans hs₀.2⟩
    have ha_lt : ∀ n, a n < s₀ := fun n ↦ by
      have : (0 : ℝ) < (n + 2 : ℝ)⁻¹ := by positivity
      dsimp [a]; nlinarith [hs₀.1]
    have ha_mono : Monotone a := fun m n hmn ↦ by
      dsimp [a]
      refine mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ 1) hs₀.1.le
      exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    have ha_tend : Tendsto a atTop (𝓝 s₀) := by
      have hinv1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      have hinv : Tendsto (fun n : ℕ ↦ (n + 2 : ℝ)⁻¹) atTop (𝓝 0) := by
        have hcomp := hinv1.comp (tendsto_add_atTop_nat 1)
        refine hcomp.congr fun n ↦ ?_
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring_nf
      have h1 := tendsto_const_nhds (x := s₀).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hinv)
      simpa [a] using h1
    have hInter : (⋂ n : ℕ, Kset (a n)) = Kset s₀ := by
      ext x; simp only [mem_iInter]; constructor
      · intro hx z hz
        obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
        obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hu
        have hlim : Tendsto (fun n ↦ x + a n • w) atTop (𝓝 (x + s₀ • w)) :=
          tendsto_const_nhds.add (ha_tend.smul_const w)
        exact K.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦
          hx n (Set.mem_vadd_set.mpr ⟨a n • w, ⟨w, hw, rfl⟩, rfl⟩))
      · intro hx n
        exact hKset_anti (ha_mem n) ⟨hs₀.1.le, hs₀.2⟩ (ha_lt n).le hx
    have hmeas_tend : Tendsto (fun n ↦ (volume : Measure E) (Kset (a n)))
        atTop (𝓝 ((volume : Measure E) (Kset s₀))) := by
      rw [← hInter]
      exact tendsto_measure_iInter_atTop
        (fun n ↦ (hKset_cl (a n)).nullMeasurableSet)
        (fun m n hmn ↦ hKset_anti (ha_mem m) (ha_mem n) (ha_mono hmn))
        ⟨0, (measure_mono (hKset_sub_K (a 0) (ha_mem 0))).trans_lt K.isCompact.measure_lt_top |>.ne⟩
    have hg_seq : Tendsto (fun n ↦ g (a n)) atTop (𝓝 (g s₀)) := by
      have hfin0 : (volume : Measure E) (Kset s₀) ≠ ⊤ :=
        ((measure_mono (hKset_sub_K s₀ ⟨hs₀.1.le, hs₀.2⟩)).trans_lt
          K.isCompact.measure_lt_top).ne
      exact (ENNReal.continuousAt_toReal hfin0).tendsto.comp hmeas_tend
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg_seq) ε hε
    refine ⟨s₀ - a N, sub_pos.mpr (ha_lt N), fun s hs hdist ↦ ?_⟩
    have hs_ge : a N ≤ s := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs)] at hdist; linarith
    have hs_mem : s ∈ Icc (0 : ℝ) 1 := ⟨(ha_mem N).1.trans hs_ge, hs.trans hs₀.2⟩
    have hle1 : g s₀ ≤ g s :=
      ENNReal.toReal_mono ((measure_mono (hKset_sub_K s hs_mem)).trans_lt
        K.isCompact.measure_lt_top).ne (measure_mono (hKset_anti hs_mem ⟨hs₀.1.le, hs₀.2⟩ hs))
    have hle2 : g s ≤ g (a N) :=
      ENNReal.toReal_mono ((measure_mono (hKset_sub_K (a N) (ha_mem N))).trans_lt
        K.isCompact.measure_lt_top).ne (measure_mono (hKset_anti (ha_mem N) hs_mem hs_ge))
    have hN' := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonneg (by linarith)] at hN' ⊢
    linarith
  -- Right derivative of g at every s ∈ [0, 1) equals -2 * V(K_s, L), hence φ'_+(s) ≥ 0.
  have hφ_deriv : ∀ s ∈ Ico (0 : ℝ) 1, ∃ d ≥ 0, HasDerivWithinAt φ d (Ici s) s := by
    intro s hs
    have hKs_cpt : IsCompact (Kset s) := K.isCompact.of_isClosed_subset (hKset_cl s)
      (hKset_sub_K s ⟨hs.1, hs.2.le⟩)
    have hKs_ne : (Kset s).Nonempty := ⟨0, hKset_ge_smul s ⟨hs.1, hs.2.le⟩
      ⟨0, interior_subset h0L, smul_zero _⟩⟩
    let Ks : ConvexBody E := ⟨Kset s, hKset_conv s, hKs_cpt, hKs_ne⟩
    have h0Ks : (0 : E) ∈ interior (Ks : Set E) := by
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      have h0smul : (0 : E) ∈ interior ((1 - s) • (L : Set E)) := by
        have hImg : (1 - s) • (L : Set E) =
            (Homeomorph.smulOfNeZero (1 - s) h1s.ne') '' (L : Set E) := by
          ext z; simp [Set.mem_smul_set]
        rw [hImg, ← (Homeomorph.smulOfNeZero (1 - s) h1s.ne').image_interior]
        exact ⟨0, h0L, by simp⟩
      exact interior_mono (hKset_ge_smul s ⟨hs.1, hs.2.le⟩) h0smul
    have hQ : Convex.IsStarBody (Metric.closedBall (0 : E) 1) :=
      Convex.isStarBody_closedBall zero_lt_one
    have hf_cont : Continuous (fun v : Metric.sphere (0 : E) 1 ↦ L.innerSupportFun v.val) :=
      Convex.continuous_innerSupportFun_sphere L
    have hdim2 : (Module.finrank ℝ E : ℝ) = 2 := by
      simp [E]
    have hvol_deriv : ∀ (f : Metric.sphere (0 : E) 1 → ℝ), Continuous f →
        HasDerivAt (fun δ ↦ (volume : Measure E).real (Convex.wulffPerturb (Ks : Set E) f δ))
          (2 * ∫ v, f v / Ks.innerSupportFun v.val ∂
            (Convex.dualCurvatureMeasure 2 Ks (Metric.closedBall (0 : E) 1))) 0 := by
      intro f hf
      have hd := Convex.hasDerivAt_dualMixedVolume_wulffPerturb Ks h0Ks hQ hf 2
      have hKs_orig : Convex.IsOriginConvexBody (Ks : Set E) :=
        (Convex.isOriginConvexBody_toConvexBody_iff Ks).mpr h0Ks
      obtain ⟨δ₀, hδ₀, _, _, _, _, hbounds⟩ := Convex.exists_bounds_wulffPerturb hKs_orig hf
      have hEq : (fun δ ↦ Convex.dualMixedVolume 2 (Convex.wulffPerturb (Ks : Set E) f δ)
          (Metric.closedBall (0 : E) 1)) =ᶠ[𝓝 0]
          (fun δ ↦ (volume : Measure E).real (Convex.wulffPerturb (Ks : Set E) f δ)) := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ₀) fun δ hδ ↦ ?_
        have hsb := (hbounds δ (by simpa [Real.dist_eq] using hδ)).1.isStarBody
        rw [← hdim2]
        exact Convex.dualMixedVolume_finrank_eq_volumeReal hsb _
      exact hd.congr_of_eventuallyEq hEq.symm
    have hpos_deriv := hvol_deriv (fun v ↦ L.innerSupportFun v.val) hf_cont
    have hadd_eq : ∀ δ : ℝ, 0 ≤ δ →
        Convex.wulffPerturb (Ks : Set E) (fun v ↦ L.innerSupportFun v.val) δ =
          ((Ks + δ • L : ConvexBody E) : Set E) := fun δ hδ ↦ by
      rw [← Convex.wulffShape_innerSupportFun_eq (Ks + δ • L), Convex.wulffPerturb_def]
      congr 1; ext v
      rw [Convex.supportFun_eq_innerSupportFun, ConvexBody.innerSupportFun_add,
        ConvexBody.innerSupportFun_smul hδ]
    have hadd_deriv : HasDerivWithinAt
        (fun δ ↦ (volume : Measure E).real (Convex.wulffPerturb (Ks : Set E)
          (fun v ↦ L.innerSupportFun v.val) δ)) (2 * mixedVolume ![Ks, L]) (Ici 0) 0 := by
      have hpoly_deriv : HasDerivAt
          (fun δ : ℝ ↦ (volume : Measure E).real (Ks : Set E) + 2 * δ * mixedVolume ![Ks, L] +
            δ ^ 2 * (volume : Measure E).real (L : Set E)) (2 * mixedVolume ![Ks, L]) 0 := by
        have h1 : HasDerivAt
            (fun δ : ℝ ↦ (volume : Measure E).real (Ks : Set E) + 2 * δ * mixedVolume ![Ks, L] +
              δ ^ 2 * (volume : Measure E).real (L : Set E))
            (0 + 2 * 1 * mixedVolume ![Ks, L] +
              (2 * (0 : ℝ) ^ (2 - 1)) * (volume : Measure E).real (L : Set E)) 0 :=
          ((hasDerivAt_const (0 : ℝ) ((volume : Measure E).real (Ks : Set E))).add
            (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (mixedVolume ![Ks, L]))).add
            ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((volume : Measure E).real (L : Set E)))
        convert h1 using 1; ring
      exact hpoly_deriv.hasDerivWithinAt.congr
        (fun δ hδ ↦ by rw [hadd_eq δ hδ, volumeReal_add_smul_fin_two Ks L hδ])
        (by rw [hadd_eq 0 le_rfl, volumeReal_add_smul_fin_two Ks L le_rfl])
    have hint_eq : 2 * ∫ v, L.innerSupportFun v.val / Ks.innerSupportFun v.val ∂
        (Convex.dualCurvatureMeasure 2 Ks (Metric.closedBall (0 : E) 1)) =
        2 * mixedVolume ![Ks, L] :=
      (hpos_deriv.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hadd_deriv.derivWithin (uniqueDiffWithinAt_Ici 0))
    have hneg_deriv := hvol_deriv (fun v ↦ -L.innerSupportFun v.val) hf_cont.neg
    have hneg_val : 2 * ∫ v, (-L.innerSupportFun v.val) / Ks.innerSupportFun v.val ∂
        (Convex.dualCurvatureMeasure 2 Ks (Metric.closedBall (0 : E) 1)) =
        -(2 * mixedVolume ![Ks, L]) := by
      simp_rw [neg_div, integral_neg, mul_neg, hint_eq]
    rw [hneg_val] at hneg_deriv
    have hg_deriv : HasDerivWithinAt g (-(2 * mixedVolume ![Ks, L])) (Ici s) s := by
      have hshift : HasDerivWithinAt (fun δ ↦ g (s + δ)) (-(2 * mixedVolume ![Ks, L])) (Ici 0) 0 :=
        hneg_deriv.hasDerivWithinAt.congr
          (fun δ hδ ↦ by
            dsimp only [g, Kset]
            rw [innerParallel_eq_wulffPerturb K L h0L hLK hs.1 hs.2 hδ]; rfl)
          (by
            dsimp only [g, Kset]
            rw [innerParallel_eq_wulffPerturb K L h0L hLK hs.1 hs.2 le_rfl]; rfl)
      have hsub_d : HasDerivWithinAt (fun t : ℝ ↦ t - s) 1 (Ici s) s :=
        ((hasDerivAt_id s).sub_const s).hasDerivWithinAt
      have hcomp := HasDerivWithinAt.comp s (by simpa [sub_self] using hshift) hsub_d
        (fun t (ht : s ≤ t) ↦ sub_nonneg.mpr ht)
      simp only [mul_one] at hcomp
      exact hcomp.congr (fun t _ ↦ by dsimp only [Function.comp_apply]; rw [add_sub_cancel])
        (by dsimp only [Function.comp_apply]; rw [add_sub_cancel])
    have hKs_add_le : Ks + s • L ≤ K := by
      change ((Ks + s • L : ConvexBody E) : Set E) ⊆ (K : Set E)
      rw [ConvexBody.coe_add, ConvexBody.coe_smul]
      rintro _ ⟨x, hx, u, hu, rfl⟩
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
      exact hx (Set.mem_vadd_set.mpr ⟨s • y, ⟨y, hy, rfl⟩, rfl⟩)
    have hV_mono : mixedVolume ![Ks, L] + s * (volume : Measure E).real (L : Set E) ≤
        mixedVolume ![K, L] := by
      have h1 : mixedVolume ![Ks + s • L, L] ≤ mixedVolume ![K, L] :=
        mixedVolume_mono fun i ↦ by fin_cases i <;> [exact hKs_add_le; exact le_rfl]
      have h2 : mixedVolume ![Ks + s • L, L] =
          mixedVolume ![Ks, L] + s * mixedVolume ![L, L] := by
        have hupd : ![Ks + s • L, L] = Function.update ![Ks, L] 0 (Ks + s • L) := by
          ext i; fin_cases i <;> rfl
        rw [hupd, mixedVolume_update_add, mixedVolume_update_smul _ _ hs.1]
        congr 1
        · congr 1; ext i; fin_cases i <;> rfl
        · congr 2; ext i; fin_cases i <;> rfl
      have hLL : mixedVolume ![L, L] = (volume : Measure E).real (L : Set E) := by
        have := mixedVolume_const (n := 2) (by decide) L
        convert this using 1; congr 1; ext i; fin_cases i <;> rfl
      rw [h2, hLL] at h1
      exact h1
    refine ⟨-(2 * mixedVolume ![Ks, L]) + 2 * mixedVolume ![K, L] -
      2 * s * (volume : Measure E).real (L : Set E), by linarith, ?_⟩
    have hpoly : HasDerivAt (fun t : ℝ ↦ 2 * t * mixedVolume ![K, L] -
        t ^ 2 * (volume : Measure E).real (L : Set E))
        (2 * mixedVolume ![K, L] - 2 * s * (volume : Measure E).real (L : Set E)) s := by
      have h1 : HasDerivAt
          (fun t : ℝ ↦ 2 * t * mixedVolume ![K, L] -
            t ^ 2 * (volume : Measure E).real (L : Set E))
          (2 * 1 * mixedVolume ![K, L] -
            (2 * s ^ (2 - 1)) * (volume : Measure E).real (L : Set E)) s :=
        (((hasDerivAt_id s).const_mul 2).mul_const (mixedVolume ![K, L])).sub
          ((hasDerivAt_pow 2 s).mul_const ((volume : Measure E).real (L : Set E)))
      convert h1 using 1; ring
    have hsum := hg_deriv.add hpoly.hasDerivWithinAt
    convert hsum using 1
    · ext t; simp only [φ, Pi.add_apply]; ring
    · ring
  have hφ_left : ∀ s ∈ Ioc (0 : ℝ) 1, ContinuousWithinAt φ (Iic s) s := fun s hs ↦
    ((hg_left s hs).add
      ((continuous_const.mul continuous_id).mul continuous_const).continuousWithinAt).sub
      ((continuous_pow 2).mul continuous_const).continuousWithinAt
  have h01 := monotone_of_leftContinuous_of_rightDeriv_nonneg hφ_left hφ_deriv
  simp only [φ, g, hKset0, hKset1_vol] at h01
  linarith

private lemma relative_bonnesen_at_inradius
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) +
      relativeInradius K L ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤
      2 * relativeInradius K L * mixedVolume ![K, L] := by
  let E := EuclideanSpace ℝ (Fin 2)
  let r := relativeInradius K L
  have hr : 0 < r := relativeInradius_pos hK hL
  obtain ⟨x₀, hx₀⟩ := exists_vadd_smul_le_of_relativeInradius hK hL
  obtain ⟨y₀, hy₀⟩ := hL
  let L' : ConvexBody E := (-(r • y₀)) +ᵥ (r • L)
  let K' : ConvexBody E := (-(x₀ + r • y₀)) +ᵥ K
  have h0L' : (0 : E) ∈ interior (L' : Set E) := by
    have h1 : r • y₀ ∈ interior ((r • L : ConvexBody E) : Set E) := by
      rw [ConvexBody.coe_smul]
      have hImg : r • (L : Set E) = (Homeomorph.smulOfNeZero r hr.ne') '' (L : Set E) := by
        ext z; simp [Set.mem_smul_set]
      rw [hImg, ← (Homeomorph.smulOfNeZero r hr.ne').image_interior]
      exact ⟨y₀, hy₀, rfl⟩
    rw [ConvexBody.coe_vadd]
    have hImg2 : (-(r • y₀)) +ᵥ ((r • L : ConvexBody E) : Set E) =
        (Homeomorph.addLeft (-(r • y₀))) '' ((r • L : ConvexBody E) : Set E) := by
      ext z
      constructor
      · intro hz; obtain ⟨y, hy, rfl⟩ := Set.mem_vadd_set.mp hz; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact Set.mem_vadd_set.mpr ⟨y, hy, rfl⟩
    rw [hImg2, ← (Homeomorph.addLeft (-(r • y₀))).image_interior]
    exact ⟨r • y₀, h1, neg_add_cancel _⟩
  have hL'K' : L' ≤ K' := by
    change (L' : Set E) ⊆ (K' : Set E)
    intro z hz
    rw [ConvexBody.coe_vadd] at hz
    obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
    rw [ConvexBody.coe_smul] at hu
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
    rw [ConvexBody.coe_vadd]
    refine Set.mem_vadd_set.mpr ⟨x₀ + r • y,
      hx₀ (Set.mem_vadd_set.mpr ⟨r • y, ⟨y, hy, rfl⟩, rfl⟩), ?_⟩
    simp only [vadd_eq_add]; abel
  have hr' : relativeInradius K' L' = 1 := by
    rw [show K' = (-(x₀ + r • y₀)) +ᵥ K from rfl, show L' = (-(r • y₀)) +ᵥ (r • L) from rfl,
      relativeInradius_vadd_left, relativeInradius_vadd_right,
      relativeInradius_smul_right hK ⟨y₀, hy₀⟩ hr, inv_mul_cancel₀ hr.ne']
  have hmain := relative_bonnesen_unit_inradius K' L' h0L' hL'K' hr'
  have hvolK' : (volume : Measure E).real (K' : Set E) = (volume : Measure E).real (K : Set E) := by
    rw [ConvexBody.coe_vadd, Measure.real, Measure.real, measure_vadd]
  have hvolL' : (volume : Measure E).real (L' : Set E) =
      r ^ 2 * (volume : Measure E).real (L : Set E) := by
    rw [ConvexBody.coe_vadd, Measure.real, measure_vadd, ConvexBody.coe_smul,
      Measure.addHaar_smul, finrank_euclideanSpace_fin, abs_of_pos (pow_pos hr 2)]
    simp [Measure.real, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le 2)]
  have hVK'L' : mixedVolume ![K', L'] = r * mixedVolume ![K, L] := by
    have h1 : mixedVolume ![K', L'] = mixedVolume ![K, r • L] := by
      have := mixedVolume_vadd (n := 2) ![-(x₀ + r • y₀), -(r • y₀)] ![K, r • L]
      convert this using 1; congr 1; ext i; fin_cases i <;> rfl
    rw [h1]
    have h2 : ![K, r • L] = Function.update ![K, L] 1 (r • L) := by
      ext i; fin_cases i <;> rfl
    rw [h2, mixedVolume_update_smul _ _ hr.le]
    congr 2; ext i; fin_cases i <;> rfl
  rw [hvolK', hvolL', hVK'L'] at hmain
  linarith

/-- **Planar Relative Bonnesen Inequality** (Schneider, Theorem 7.2.2): for planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors and any $t \in [r(K, L), R(K, L)]$,
$$2 V(K, L) \ge \frac{|K|}{t} + t |L|.$$ -/
theorem relative_bonnesen_fin_two
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {t : ℝ} (htr : relativeInradius K L ≤ t) (htR : t ≤ relativeOutradius K L) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) / t +
      t * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤
      2 * mixedVolume ![K, L] := by
  let r := relativeInradius K L
  let R := relativeOutradius K L
  have hr_pos : 0 < r := relativeInradius_pos hK hL
  have hR_pos : 0 < R := relativeOutradius_pos hK hL
  have ht_pos : 0 < t := lt_of_lt_of_le hr_pos htr
  suffices hf : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
      2 * t * mixedVolume ![K, L] +
      t ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤ 0 by
    have hdiv : ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) +
        t ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) / t ≤
        (2 * t * mixedVolume ![K, L]) / t :=
      div_le_div_of_nonneg_right (by linarith) ht_pos.le
    rw [add_div, mul_div_right_comm, sq, mul_div_cancel_right₀ _ ht_pos.ne',
      mul_div_right_comm, mul_div_cancel_right₀ _ ht_pos.ne'] at hdiv
    exact hdiv
  have hfr : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
      2 * r * mixedVolume ![K, L] +
      r ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤ 0 := by
    linarith [relative_bonnesen_at_inradius K L hK hL]
  have hfR : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
      2 * R * mixedVolume ![K, L] +
      R ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤ 0 := by
    have hsym := relative_bonnesen_at_inradius L K hL hK
    have hLK : mixedVolume ![L, K] = mixedVolume ![K, L] := by
      have := mixedVolume_comp_perm (n := 2) ![K, L] (Equiv.swap (0 : Fin 2) 1)
      convert this using 1; congr 1; ext i; fin_cases i <;> rfl
    have hrinv : relativeInradius L K = R⁻¹ := relativeInradius_eq_inv_relativeOutradius hL hK
    rw [hLK, hrinv] at hsym
    have hmul := mul_le_mul_of_nonneg_left hsym (sq_nonneg R)
    have halg : R ^ 2 * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) +
        (R⁻¹) ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _)) =
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) +
        R ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) := by
      field_simp [hR_pos.ne']; ring
    have halg2 : R ^ 2 * (2 * R⁻¹ * mixedVolume ![K, L]) = 2 * R * mixedVolume ![K, L] := by
      field_simp [hR_pos.ne']
    linarith
  by_cases hEq : r = R
  · have htEq : t = r := le_antisymm (htR.trans_eq hEq.symm) htr
    rwa [htEq]
  · have hRr : 0 < R - r := sub_pos.mpr (lt_of_le_of_ne (htr.trans htR) hEq)
    let a : ℝ := (R - t) / (R - r)
    let b : ℝ := (t - r) / (R - r)
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr htR) hRr.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr htr) hRr.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hRr.ne']; ring
    have ht_eq : t = a * r + b * R := by dsimp [a, b]; field_simp [hRr.ne']; ring
    have hsq : t ^ 2 ≤ a * r ^ 2 + b * R ^ 2 := by
      have : a * r ^ 2 + b * R ^ 2 - t ^ 2 = a * b * (R - r) ^ 2 := by
        rw [ht_eq]; have : a = 1 - b := by linarith
        rw [this]; ring
      nlinarith [mul_nonneg ha hb, sq_nonneg (R - r)]
    have hL_nn : 0 ≤ (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) :=
      ENNReal.toReal_nonneg
    have hcomb : a * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
        2 * r * mixedVolume ![K, L] +
        r ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) +
        b * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
        2 * R * mixedVolume ![K, L] +
        R ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hfr) (mul_nonpos_of_nonneg_of_nonpos hb hfR)
    have hlin : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
        2 * t * mixedVolume ![K, L] +
        t ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤
        a * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
        2 * r * mixedVolume ![K, L] +
        r ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) +
        b * ((volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) -
        2 * R * mixedVolume ![K, L] +
        R ^ 2 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _)) := by
      have h1 : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) =
          (a + b) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) := by
        rw [hab, one_mul]
      have h2 := mul_le_mul_of_nonneg_right hsq hL_nn
      rw [ht_eq] at *
      linarith
    exact hlin.trans hcomb

/-- Minkowski-sum corollary of the planar relative Bonnesen inequality: for planar convex bodies
$K, L \subset \mathbb{R}^2$ with nonempty interiors and $r(K, L) \le t \le R(K, L)$,
$$|K + L| \ge \left(1 + \frac{1}{t}\right) |K| + (1 + t) |L|.$$ -/
theorem relative_bonnesen_add_fin_two
    (K L : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty)
    {t : ℝ} (htr : relativeInradius K L ≤ t) (htR : t ≤ relativeOutradius K L) :
    (1 + 1 / t) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) +
      (1 + t) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K + L : ConvexBody _) : Set _) := by
  have h1 := volumeReal_add_smul_fin_two K L zero_le_one
  rw [one_smul, mul_one, one_pow, one_mul] at h1
  have h2 := relative_bonnesen_fin_two K L hK hL htr htR
  have hdiv : (1 + 1 / t) * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) +
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) / t := by
    rw [add_mul, one_mul, one_div_mul_eq_div]
  linarith

/-! ### Non-vacuity and sharpness witnesses -/

/-- Equality witness for the planar relative Bonnesen inequality: on two copies of the unit disk
$B^2 \subset \mathbb{R}^2$, $r(B^2, B^2) = R(B^2, B^2) = 1$ and equality holds at $t = 1$. -/
theorem relative_bonnesen_unitBall_fin_two :
    relativeInradius (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) = 1 ∧
      relativeOutradius (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
        (closedUnitBall (EuclideanSpace ℝ (Fin 2))) = 1 ∧
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set _) / 1 +
        1 * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
          (closedUnitBall (EuclideanSpace ℝ (Fin 2)) : Set _) =
        2 * mixedVolume ![closedUnitBall (EuclideanSpace ℝ (Fin 2)),
          closedUnitBall (EuclideanSpace ℝ (Fin 2))] := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin 2))
  have hB : (interior (B : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty :=
    interior_closedUnitBall_nonempty
  refine ⟨relativeInradius_self hB, relativeOutradius_self hB, ?_⟩
  have hmv : mixedVolume ![B, B] =
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (B : Set _) := by
    have := mixedVolume_const (n := 2) (by decide) B
    convert this using 1; congr 1; ext i; fin_cases i <;> rfl
  rw [hmv]; ring

private lemma volumeReal_box_fin_two {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} =
      (b - a) * (d - c) := by
  have hmp : MeasurePreserving (@WithLp.ofLp 2 (Fin 2 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 2)
  have hset : {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc a b ∧ x 1 ∈ Icc c d} =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' (Set.univ.pi ![Icc a b, Icc c d]) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · intro ⟨h0, h1⟩ i; fin_cases i <;> [exact h0; exact h1]
    · intro h; exact ⟨h 0, h 1⟩
  have hmeas : MeasurableSet (Set.univ.pi ![Icc a b, Icc c d]) :=
    MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc
  rw [hset, Measure.real, hmp.measure_preimage hmeas.nullMeasurableSet,
    MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hab), ENNReal.toReal_ofReal
      (mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd))]

/-- Strict inequality witness for the planar relative Bonnesen inequality: on the rectangle
$K = [0, 1] \times [0, 2]$ and the square $L = [0, 1] \times [0, 1]$ (for which
$r(K, L) = 1$, $R(K, L) = 2$, $|K| = 2$, $|L| = 1$, and $2 V(K, L) = 3$), strict inequality holds
at the interior value $t = 3 / 2 \in [r, R]$. -/
theorem relative_bonnesen_strict_fin_two :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin 2)),
      (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty ∧
      ∃ t : ℝ, relativeInradius K L ≤ t ∧ t ≤ relativeOutradius K L ∧
        (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) / t +
          t * (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) <
          2 * mixedVolume ![K, L] := by
  let K : ConvexBody (EuclideanSpace ℝ (Fin 2)) := rectOneTwoEuclideanFinTwo
  let L : ConvexBody (EuclideanSpace ℝ (Fin 2)) := (1 / 2 : ℝ) • unitSquareEuclideanFinTwo
  have hL_coe : (L : Set (EuclideanSpace ℝ (Fin 2))) =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Icc (-1 / 2) (1 / 2) ∧ x 1 ∈ Icc (-1 / 2) (1 / 2)} := by
    ext x
    rw [ConvexBody.coe_smul, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [SetLike.mem_coe, mem_unitSquareEuclideanFinTwo] at hy
      exact ⟨⟨by simp; linarith [hy.1.1], by simp; linarith [hy.1.2]⟩,
        ⟨by simp; linarith [hy.2.1], by simp; linarith [hy.2.2]⟩⟩
    · intro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      refine ⟨(2 : ℝ) • x, ?_, by rw [smul_smul]; norm_num⟩
      rw [SetLike.mem_coe, mem_unitSquareEuclideanFinTwo]
      exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hK_int : (interior (K : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    refine ⟨WithLp.toLp 2 ![(1 / 2 : ℝ), 1], ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 4, by norm_num, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo]
    have h0 : |x 0 - 1 / 2| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (x - WithLp.toLp 2 ![(1 / 2 : ℝ), 1]) 0).trans_lt
        (by simpa [dist_eq_norm] using hx)
      simpa [Real.norm_eq_abs] using h
    have h1 : |x 1 - 1| < 1 / 4 := by
      have h := (PiLp.norm_apply_le (x - WithLp.toLp 2 ![(1 / 2 : ℝ), 1]) 1).trans_lt
        (by simpa [dist_eq_norm] using hx)
      simpa [Real.norm_eq_abs] using h
    exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩
  have hL_int : (interior (L : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1 / 4, by norm_num, fun x hx ↦ ?_⟩
    rw [hL_coe]
    have h0 : |x 0| < 1 / 4 := by
      have h := (PiLp.norm_apply_le x 0).trans_lt (by simpa [dist_eq_norm] using hx)
      simpa [Real.norm_eq_abs] using h
    have h1 : |x 1| < 1 / 4 := by
      have h := (PiLp.norm_apply_le x 1).trans_lt (by simpa [dist_eq_norm] using hx)
      simpa [Real.norm_eq_abs] using h
    exact ⟨⟨by linarith [(abs_lt.mp h0).1], by linarith [(abs_lt.mp h0).2]⟩,
      ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩⟩
  have hr_le : relativeInradius K L ≤ 1 := by
    rw [relativeInradius_def]
    refine csSup_le ?_ ?_
    · refine ⟨1, zero_lt_one, WithLp.toLp 2 ![(1 / 2 : ℝ), 1], ?_⟩
      intro z hz
      obtain ⟨u, hu, rfl⟩ := Set.mem_vadd_set.mp hz
      obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hu
      rw [hL_coe] at hy
      rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo]
      simp only [vadd_eq_add, one_smul, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩,
        ⟨by linarith [hy.2.1], by linarith [hy.2.2]⟩⟩
    · rintro t ⟨_, x, hsub⟩
      let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
      let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(-1 / 2 : ℝ), 0]
      have hp : p ∈ (L : Set (EuclideanSpace ℝ (Fin 2))) := by rw [hL_coe]; simp [p]; norm_num
      have hq : q ∈ (L : Set (EuclideanSpace ℝ (Fin 2))) := by rw [hL_coe]; simp [q]; norm_num
      have h1 := hsub (Set.mem_vadd_set.mpr ⟨t • p, ⟨p, hp, rfl⟩, rfl⟩)
      have h2 := hsub (Set.mem_vadd_set.mpr ⟨t • q, ⟨q, hq, rfl⟩, rfl⟩)
      rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo] at h1 h2
      have h1' : x 0 + t * (1 / 2) ≤ 1 := by simpa [vadd_eq_add, p] using h1.1.2
      have h2' : 0 ≤ x 0 + t * (-1 / 2) := by simpa [vadd_eq_add, q] using h2.1.1
      linarith
  have hR_ge : 2 ≤ relativeOutradius K L := by
    rw [relativeOutradius_def]
    refine le_csInf ?_ ?_
    · refine ⟨2, by norm_num, WithLp.toLp 2 ![(1 / 2 : ℝ), 1], fun z hz ↦ ?_⟩
      rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo] at hz
      refine Set.mem_vadd_set.mpr ⟨z - WithLp.toLp 2 ![(1 / 2 : ℝ), 1], ?_, by simp [vadd_eq_add]⟩
      refine Set.mem_smul_set.mpr ⟨(1 / 2 : ℝ) • (z - WithLp.toLp 2 ![(1 / 2 : ℝ), 1]), ?_,
        by rw [smul_smul]; norm_num⟩
      rw [hL_coe]
      exact ⟨⟨by simp; linarith [hz.1.1], by simp; linarith [hz.1.2]⟩,
        ⟨by simp; linarith [hz.2.1], by simp; linarith [hz.2.2]⟩⟩
    · rintro t ⟨ht, x, hsub⟩
      have h1 := hsub (show (0 : EuclideanSpace ℝ (Fin 2)) ∈ (K : Set _) by
        rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo]; simp)
      have h2 := hsub (show WithLp.toLp 2 ![(0 : ℝ), 2] ∈ (K : Set _) by
        rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo]; simp)
      obtain ⟨u₁, hu₁, heq₁⟩ := Set.mem_vadd_set.mp h1
      obtain ⟨y₁, hy₁, rfl⟩ := Set.mem_smul_set.mp hu₁
      obtain ⟨u₂, hu₂, heq₂⟩ := Set.mem_vadd_set.mp h2
      obtain ⟨y₂, hy₂, rfl⟩ := Set.mem_smul_set.mp hu₂
      rw [hL_coe] at hy₁ hy₂
      have he1 : x 1 + t * y₁ 1 = 0 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq₁
        simpa [vadd_eq_add] using this
      have he2 : x 1 + t * y₂ 1 = 2 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq₂
        simpa [vadd_eq_add] using this
      have hdiff : t * (y₂ 1 - y₁ 1) = 2 := by linarith
      have hy_le : y₂ 1 - y₁ 1 ≤ 1 := by linarith [hy₁.2.1, hy₂.2.2]
      nlinarith
  have hKL_coe : ((K + L : ConvexBody (EuclideanSpace ℝ (Fin 2))) : Set _) =
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Icc (-1 / 2) (3 / 2) ∧ x 1 ∈ Icc (-1 / 2) (5 / 2)} := by
    ext x
    rw [ConvexBody.coe_add, Set.mem_add]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo] at ha
      rw [hL_coe] at hb
      exact ⟨⟨by simp; linarith [ha.1.1, hb.1.1], by simp; linarith [ha.1.2, hb.1.2]⟩,
        ⟨by simp; linarith [ha.2.1, hb.2.1], by simp; linarith [ha.2.2, hb.2.2]⟩⟩
    · intro ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩⟩
      let a0 : ℝ := max 0 (min 1 (x 0))
      let a1 : ℝ := max 0 (min 2 (x 1))
      refine ⟨WithLp.toLp 2 ![a0, a1], ?_, x - WithLp.toLp 2 ![a0, a1], ?_, by abel⟩
      · rw [SetLike.mem_coe, mem_rectOneTwoEuclideanFinTwo]
        exact ⟨⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩,
          ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩
      · rw [hL_coe]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simp only [PiLp.sub_apply, Matrix.cons_val_zero, a0]
          have h1 : min 1 (x 0) ≤ x 0 + 1 / 2 := (min_le_right 1 (x 0)).trans (by linarith)
          linarith [max_le (by linarith : (0 : ℝ) ≤ x 0 + 1 / 2) h1]
        · simp only [PiLp.sub_apply, Matrix.cons_val_zero, a0]
          have h1 : x 0 - 1 / 2 ≤ min 1 (x 0) := le_min (by linarith) (by linarith)
          linarith [h1.trans (le_max_right 0 (min 1 (x 0)))]
        · simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, a1]
          have h1 : min 2 (x 1) ≤ x 1 + 1 / 2 := (min_le_right 2 (x 1)).trans (by linarith)
          linarith [max_le (by linarith : (0 : ℝ) ≤ x 1 + 1 / 2) h1]
        · simp only [PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero, a1]
          have h1 : x 1 - 1 / 2 ≤ min 2 (x 1) := le_min (by linarith) (by linarith)
          linarith [h1.trans (le_max_right 0 (min 2 (x 1)))]
  have hvolK : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (K : Set _) = 2 := by
    rw [coe_rectOneTwoEuclideanFinTwo, volumeReal_box_fin_two (by norm_num) (by norm_num)]
    norm_num
  have hvolL : (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (L : Set _) = 1 := by
    rw [hL_coe, volumeReal_box_fin_two (by norm_num) (by norm_num)]
    norm_num
  have hvolKL :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))).real ((K + L : ConvexBody _) : Set _) = 6 := by
    rw [hKL_coe, volumeReal_box_fin_two (by norm_num) (by norm_num)]
    norm_num
  have hexp := volumeReal_add_smul_fin_two K L zero_le_one
  rw [one_smul, mul_one, one_pow, one_mul, hvolK, hvolL, hvolKL] at hexp
  refine ⟨K, L, hK_int, hL_int, 3 / 2, by linarith, by linarith, ?_⟩
  rw [hvolK, hvolL]
  linarith

end PlanarBonnesen

end ConvexBody
