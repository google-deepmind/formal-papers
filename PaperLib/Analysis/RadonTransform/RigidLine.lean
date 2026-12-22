module

public import PaperLib.Analysis.RadonTransform.GaussianInversion

/-!
# Planar Radon Line Loci, Chord Indicator Integrals, and Roto-Translation Equivariance

This module develops the affine line geometry, compact-support and finite-sum properties, chord
indicator evaluations, and Euclidean rigid-motion (roto-translation) equivariance of the planar
Radon transform `MeasureTheory.planarRadonTransform` on $\mathbb{R} \times \mathbb{R}$:

1. **Planar Radon line locus and arc-length isometry**: `MeasureTheory.planarRadonLine`, implicit
   normal-equation and Euclidean inner-product characterizations, isometric arc-length displacement
   along `MeasureTheory.planarRadonLinePoint`, compact-support preservation of line slices and
   sinogram profiles, finite-sum and list-sum linearity, and exact chord-interval indicator
   formulas over $[s_1, s_2]$, $(s_1, s_2)$, and $\emptyset$.
2. **Planar roto-translations and Radon equivariance**: `MeasureTheory.planarRotoTranslate` and its
   inverse `MeasureTheory.planarRotoTranslateInv`, bundled equivalences and homeomorphisms,
   Euclidean distance and Lebesgue volume preservation, exact action on `planarRadonLinePoint`, and
   full roto-translation, translation, and rotation equivariance of `planarRadonTransform`.

## Main declarations

- `MeasureTheory.planarRadonLine`, `MeasureTheory.mem_planarRadonLine_iff`,
  `MeasureTheory.dist_planarEuclideanEquiv_planarRadonLinePoint`,
  `MeasureTheory.isometry_planarEuclideanEquiv_planarRadonLinePoint`: planar Radon line locus,
  normal-equation characterization, and Euclidean arc-length isometry.
- `MeasureTheory.hasCompactSupport_planarRadonLinePoint_comp`,
  `MeasureTheory.hasCompactSupport_planarRadonTransform`,
  `MeasureTheory.planarRadonTransform_finset_sum`,
  `MeasureTheory.planarRadonTransform_list_sum`,
  `MeasureTheory.planarRadonTransform_indicator_of_preimage_eq_Icc`,
  `MeasureTheory.planarRadonTransform_indicator_of_preimage_eq_Ioo`,
  `MeasureTheory.planarRadonTransform_indicator_of_preimage_eq_empty`: compact-support sinogram
  properties, finite-sum linearity, and chord indicator Radon formulas.
- `MeasureTheory.planarRotoTranslate`, `MeasureTheory.planarRotoTranslateInv`,
  `MeasureTheory.planarRotoTranslateEquiv`, `MeasureTheory.planarRotoTranslateHomeomorph`,
  `MeasureTheory.measurePreserving_planarRotoTranslate`: planar roto-translation frame, inverse,
  homeomorphism, and two-dimensional Lebesgue measure preservation.
- `MeasureTheory.planarRotoTranslate_planarRadonLinePoint`,
  `MeasureTheory.planarRadonTransform_comp_planarRotoTranslate`,
  `MeasureTheory.planarRadonTransform_translate`,
  `MeasureTheory.planarRadonTransform_rotate`: exact Radon line transformation and rigid-motion
  equivariance of `planarRadonTransform`.

## References

* Monica Dessole, Marta Gatto, Davide Poggiali, Francesca Tedeschi, *Exact sinogram: an
  analytical approach to the Radon transform of phantoms*, arXiv:2302.06283 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

section PlanarRadonLineAndChords

open InnerProductSpace

/-- The planar Radon line locus $\ell_{\theta, p} = \mathrm{range}(\gamma_{\theta, p}) \subseteq
\mathbb{R} \times \mathbb{R}$ at normal angle $\theta$ and signed distance $p$ from the origin. -/
noncomputable def planarRadonLine (θ p : ℝ) : Set (ℝ × ℝ) :=
  Set.range (planarRadonLinePoint θ p)

/-- Definitional unfolding of `MeasureTheory.planarRadonLine`. -/
lemma planarRadonLine_def (θ p : ℝ) :
    planarRadonLine θ p = Set.range (planarRadonLinePoint θ p) := rfl

/-- Every parameterized point $\gamma_{\theta, p}(s)$ belongs to `planarRadonLine θ p`. -/
theorem planarRadonLinePoint_mem_planarRadonLine (θ p s : ℝ) :
    planarRadonLinePoint θ p s ∈ planarRadonLine θ p :=
  ⟨s, rfl⟩

/-- The orthogonal base point $(p\cos\theta, p\sin\theta) = \gamma_{\theta, p}(0)$ belongs to
`planarRadonLine θ p`. -/
theorem basePoint_mem_planarRadonLine (θ p : ℝ) :
    (p * Real.cos θ, p * Real.sin θ) ∈ planarRadonLine θ p := by
  refine ⟨0, ?_⟩
  ext <;> simp [planarRadonLinePoint_fst, planarRadonLinePoint_snd]

/-- Implicit normal-equation characterization of `planarRadonLine`: a point $xy \in \mathbb{R}
\times \mathbb{R}$ lies on $\ell_{\theta, p}$ if and only if $xy_1 \cos\theta + xy_2 \sin\theta =
p$. -/
@[simp, grind =]
theorem mem_planarRadonLine_iff (θ p : ℝ) (xy : ℝ × ℝ) :
    xy ∈ planarRadonLine θ p ↔ xy.1 * Real.cos θ + xy.2 * Real.sin θ = p := by
  rw [planarRadonLine_def, Set.mem_range]
  constructor
  · rintro ⟨s, rfl⟩
    rw [planarRadonLinePoint_fst, planarRadonLinePoint_snd]
    linear_combination p * Real.cos_sq_add_sin_sq θ
  · intro h
    refine ⟨-xy.1 * Real.sin θ + xy.2 * Real.cos θ, ?_⟩
    ext
    · rw [planarRadonLinePoint_fst, ← h]
      linear_combination xy.1 * Real.cos_sq_add_sin_sq θ
    · rw [planarRadonLinePoint_snd, ← h]
      linear_combination xy.2 * Real.cos_sq_add_sin_sq θ

/-- Coordinate normal-orthogonality characterization of `planarRadonLine`: $xy \in \ell_{\theta, p}$
if and only if $(xy_1 - p\cos\theta, xy_2 - p\sin\theta)$ has zero coordinate dot product with
`planarUnitNormal θ`. -/
theorem mem_planarRadonLine_iff_sub_mul_planarUnitNormal (θ p : ℝ) (xy : ℝ × ℝ) :
    xy ∈ planarRadonLine θ p ↔
      (xy.1 - p * Real.cos θ) * (planarUnitNormal θ).1 +
        (xy.2 - p * Real.sin θ) * (planarUnitNormal θ).2 = 0 := by
  rw [mem_planarRadonLine_iff, planarUnitNormal_fst, planarUnitNormal_snd]
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  constructor <;> intro h
  · linear_combination h - p * hsc
  · linear_combination h + p * hsc

/-- Euclidean inner-product normal-orthogonality characterization of `planarRadonLine`:
$xy \in \ell_{\theta, p}$ if and only if $J(xy) - p\,J(\omega(\theta))$ is orthogonal to
$J(\omega(\theta))$ in `EuclideanSpace ℝ (Fin 2)`. -/
theorem mem_planarRadonLine_iff_inner_planarEuclideanEquiv (θ p : ℝ) (xy : ℝ × ℝ) :
    xy ∈ planarRadonLine θ p ↔
      inner ℝ (planarEuclideanEquiv xy - p • planarEuclideanEquiv (planarUnitNormal θ))
        (planarEuclideanEquiv (planarUnitNormal θ)) = 0 := by
  rw [mem_planarRadonLine_iff_sub_mul_planarUnitNormal, ← map_smul, ← map_sub,
    inner_planarEuclideanEquiv_pair]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    planarUnitNormal_fst, planarUnitNormal_snd]

/-- Unit Euclidean norm $\|J(\omega^\perp(\theta))\| = 1$ of the embedded planar unit tangent. -/
theorem norm_planarEuclideanEquiv_planarUnitTangent (θ : ℝ) :
    ‖planarEuclideanEquiv (planarUnitTangent θ)‖ = 1 := by
  have hsq : ‖planarEuclideanEquiv (planarUnitTangent θ)‖ ^ 2 = 1 ^ 2 := by
    rw [norm_planarEuclideanEquiv_pair_sq, one_pow, planarUnitTangent_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Euclidean displacement along `planarRadonLinePoint`:
$J(\gamma_{\theta, p}(s_2)) - J(\gamma_{\theta, p}(s_1)) = (s_2 - s_1)\,J(\omega^\perp(\theta))$. -/
theorem planarEuclideanEquiv_planarRadonLinePoint_sub (θ p s₂ s₁ : ℝ) :
    planarEuclideanEquiv (planarRadonLinePoint θ p s₂) -
      planarEuclideanEquiv (planarRadonLinePoint θ p s₁) =
      (s₂ - s₁) • planarEuclideanEquiv (planarUnitTangent θ) := by
  rw [planarEuclideanEquiv_planarRadonLinePoint, planarEuclideanEquiv_planarRadonLinePoint,
    perpUnit2_planarEuclideanEquiv_planarUnitNormal, add_sub_add_left_eq_sub, ← sub_smul]

/-- Euclidean arc-length chord distance along `planarRadonLinePoint`:
$\mathrm{dist}(J(\gamma_{\theta, p}(s_2)), J(\gamma_{\theta, p}(s_1))) = |s_2 - s_1|$. -/
@[grind =]
theorem dist_planarEuclideanEquiv_planarRadonLinePoint (θ p s₂ s₁ : ℝ) :
    dist (planarEuclideanEquiv (planarRadonLinePoint θ p s₂))
      (planarEuclideanEquiv (planarRadonLinePoint θ p s₁)) = |s₂ - s₁| := by
  rw [dist_eq_norm, planarEuclideanEquiv_planarRadonLinePoint_sub, norm_smul, Real.norm_eq_abs,
    norm_planarEuclideanEquiv_planarUnitTangent, mul_one]

/-- Oriented Euclidean chord distance along `planarRadonLinePoint` when $s_1 \le s_2$:
$\mathrm{dist}(J(\gamma_{\theta, p}(s_2)), J(\gamma_{\theta, p}(s_1))) = s_2 - s_1$. -/
theorem dist_planarEuclideanEquiv_planarRadonLinePoint_of_le {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (θ p : ℝ) :
    dist (planarEuclideanEquiv (planarRadonLinePoint θ p s₂))
      (planarEuclideanEquiv (planarRadonLinePoint θ p s₁)) = s₂ - s₁ := by
  rw [dist_planarEuclideanEquiv_planarRadonLinePoint, abs_of_nonneg (sub_nonneg.mpr hs)]

/-- The Euclidean line parameterization $s \mapsto J(\gamma_{\theta, p}(s))$ is an isometry from
$\mathbb{R}$ into `EuclideanSpace ℝ (Fin 2)`. -/
theorem isometry_planarEuclideanEquiv_planarRadonLinePoint (θ p : ℝ) :
    Isometry (fun s : ℝ ↦ planarEuclideanEquiv (planarRadonLinePoint θ p s)) :=
  Isometry.of_dist_eq fun s₂ s₁ ↦ by
    rw [dist_planarEuclideanEquiv_planarRadonLinePoint, Real.dist_eq]

/-- Continuity of the Radon line parameterization $s \mapsto \gamma_{\theta, p}(s)$ on
$\mathbb{R}$. -/
theorem continuous_planarRadonLinePoint (θ p : ℝ) :
    Continuous (planarRadonLinePoint θ p) := by
  rw [planarRadonLinePoint_def]
  fun_prop

/-- Every continuous compactly supported function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
is Lebesgue integrable on $\mathbb{R} \times \mathbb{R}$. -/
theorem integrable_of_continuous_of_hasCompactSupport {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Integrable f volume :=
  hf_cont.integrable_of_hasCompactSupport hf_supp

private lemma exists_radius_planarRadonLinePoint_eq_zero_of_hasCompactSupport
    {f : ℝ × ℝ → ℝ} (hf_supp : HasCompactSupport f) :
    ∃ M ≥ (0 : ℝ), ∀ θ p s : ℝ, M ^ 2 < p ^ 2 + s ^ 2 →
      f (planarRadonLinePoint θ p s) = 0 := by
  have hK : IsCompact (planarEuclideanEquiv '' tsupport f) :=
    hf_supp.isCompact.image planarEuclideanEquiv.continuous
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  refine ⟨max C 0, le_max_right C 0, fun θ p s hgt ↦ ?_⟩
  by_contra hne
  have hmem : planarEuclideanEquiv (planarRadonLinePoint θ p s) ∈
      planarEuclideanEquiv '' tsupport f :=
    ⟨planarRadonLinePoint θ p s, subset_tsupport f (Function.mem_support.mpr hne), rfl⟩
  have hle : ‖planarEuclideanEquiv (planarRadonLinePoint θ p s)‖ ≤ max C 0 :=
    (hC _ hmem).trans (le_max_left C 0)
  have hsq : p ^ 2 + s ^ 2 ≤ (max C 0) ^ 2 := by
    have hnorm : ‖planarEuclideanEquiv (planarRadonLinePoint θ p s)‖ ^ 2 = p ^ 2 + s ^ 2 := by
      rw [norm_planarEuclideanEquiv_pair_sq, planarRadonLinePoint_fst, planarRadonLinePoint_snd,
        planarRadonLinePoint_norm_sq]
    nlinarith [norm_nonneg (planarEuclideanEquiv (planarRadonLinePoint θ p s))]
  linarith

/-- If $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ has compact support, then every Radon line
slice $s \mapsto f(\gamma_{\theta, p}(s))$ has compact support on $\mathbb{R}$. -/
theorem hasCompactSupport_planarRadonLinePoint_comp {f : ℝ × ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (θ p : ℝ) :
    HasCompactSupport (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) := by
  obtain ⟨M, hM, hzero⟩ := exists_radius_planarRadonLinePoint_eq_zero_of_hasCompactSupport hf_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
    fun s hs ↦ ?_
  rw [Function.mem_support] at hs
  rw [Set.mem_Icc, ← abs_le]
  by_contra hlt
  push Not at hlt
  have hsq : M ^ 2 < p ^ 2 + s ^ 2 := by
    have habs : M ^ 2 < |s| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hM, abs_abs])
    rw [sq_abs] at habs
    nlinarith [sq_nonneg p]
  exact hs (hzero θ p s hsq)

/-- Every continuous compactly supported function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
is Lebesgue integrable along every Radon line $s \mapsto f(\gamma_{\theta, p}(s))$. -/
theorem integrable_planarRadonLinePoint_of_continuous_of_hasCompactSupport {f : ℝ × ℝ → ℝ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) (θ p : ℝ) :
    Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume :=
  (hf_cont.comp (continuous_planarRadonLinePoint θ p)).integrable_of_hasCompactSupport
    (hasCompactSupport_planarRadonLinePoint_comp hf_supp θ p)

/-- If $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ has compact support, then for every angle
$\theta \in \mathbb{R}$ the Radon sinogram slice $p \mapsto \mathcal{R}f(\theta, p)$ has compact
support on $\mathbb{R}$. -/
theorem hasCompactSupport_planarRadonTransform {f : ℝ × ℝ → ℝ}
    (hf_supp : HasCompactSupport f) (θ : ℝ) :
    HasCompactSupport (planarRadonTransform f θ) := by
  obtain ⟨M, hM, hzero⟩ := exists_radius_planarRadonLinePoint_eq_zero_of_hasCompactSupport hf_supp
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M))
    fun p hp ↦ ?_
  rw [Function.mem_support] at hp
  rw [Set.mem_Icc, ← abs_le]
  by_contra hlt
  push Not at hlt
  have hp_sq : M ^ 2 < p ^ 2 := by
    have habs : M ^ 2 < |p| ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_nonneg hM, abs_abs])
    simpa only [sq_abs] using habs
  have hrad_zero : planarRadonTransform f θ p = 0 := by
    rw [planarRadonTransform_apply]
    have hfun : (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) = fun _ ↦ 0 := by
      ext s
      exact hzero θ p s (by nlinarith [sq_nonneg s])
    rw [hfun, integral_zero]
  exact hp hrad_zero

/-- Line integrability is preserved under finite `Finset` sums of planar functions. -/
theorem integrable_planarRadonLinePoint_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ × ℝ → ℝ} (θ p : ℝ)
    (hF : ∀ i ∈ s, Integrable (fun t : ℝ ↦ F i (planarRadonLinePoint θ p t)) volume) :
    Integrable (fun t : ℝ ↦ ∑ i ∈ s, F i (planarRadonLinePoint θ p t)) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Finite `Finset`-sum linearity of `planarRadonTransform` for line-integrable summands. -/
theorem planarRadonTransform_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → ℝ × ℝ → ℝ} (θ p : ℝ)
    (hF : ∀ i ∈ s, Integrable (fun t : ℝ ↦ F i (planarRadonLinePoint θ p t)) volume) :
    planarRadonTransform (fun xy ↦ ∑ i ∈ s, F i xy) θ p =
      ∑ i ∈ s, planarRadonTransform (F i) θ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_int : Integrable (fun t : ℝ ↦ F a (planarRadonLinePoint θ p t)) volume :=
      hF a (Finset.mem_insert_self a s)
    have hs_int : ∀ i ∈ s, Integrable (fun t : ℝ ↦ F i (planarRadonLinePoint θ p t)) volume :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [planarRadonTransform_add θ p ha_int
      (integrable_planarRadonLinePoint_finset_sum s θ p hs_int), ih hs_int]

/-- Line integrability is preserved under finite `List` sums of planar functions. -/
theorem integrable_planarRadonLinePoint_list_sum (L : List (ℝ × ℝ → ℝ)) (θ p : ℝ)
    (hL : ∀ f ∈ L, Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume) :
    Integrable (fun s : ℝ ↦ L.sum (planarRadonLinePoint θ p s)) volume := by
  induction L with
  | nil => simp
  | cons f fs ih =>
    simp only [List.sum_cons, Pi.add_apply]
    exact (hL f List.mem_cons_self).add (ih fun g hg ↦ hL g (List.mem_cons_of_mem f hg))

/-- Finite `List`-sum linearity of `planarRadonTransform` for line-integrable summands. -/
theorem planarRadonTransform_list_sum (L : List (ℝ × ℝ → ℝ)) (θ p : ℝ)
    (hL : ∀ f ∈ L, Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume) :
    planarRadonTransform L.sum θ p = (L.map (fun f ↦ planarRadonTransform f θ p)).sum := by
  induction L with
  | nil => simp
  | cons f fs ih =>
    have hf : Integrable (fun s : ℝ ↦ f (planarRadonLinePoint θ p s)) volume :=
      hL f List.mem_cons_self
    have hfs : ∀ g ∈ fs, Integrable (fun s : ℝ ↦ g (planarRadonLinePoint θ p s)) volume :=
      fun g hg ↦ hL g (List.mem_cons_of_mem f hg)
    simp only [List.sum_cons, List.map_cons]
    change planarRadonTransform (fun xy ↦ f xy + fs.sum xy) θ p = _
    rw [planarRadonTransform_add θ p hf (integrable_planarRadonLinePoint_list_sum fs θ p hfs),
      ih hfs]

/-- Line integrability for a mapped `List` sum $(x, y) \mapsto \sum_{a \in L} F_a(x, y)$. -/
theorem integrable_planarRadonLinePoint_list_map_sum {ι : Type*} (L : List ι)
    (F : ι → ℝ × ℝ → ℝ) (θ p : ℝ)
    (hL : ∀ i ∈ L, Integrable (fun s : ℝ ↦ F i (planarRadonLinePoint θ p s)) volume) :
    Integrable (fun s : ℝ ↦ (L.map (fun i ↦ F i (planarRadonLinePoint θ p s))).sum) volume := by
  have hsum : (fun s : ℝ ↦ (L.map (fun i ↦ F i (planarRadonLinePoint θ p s))).sum) =
      fun s : ℝ ↦ (L.map F).sum (planarRadonLinePoint θ p s) := by
    ext s
    rw [Pi.list_sum_apply, List.map_map]
    rfl
  rw [hsum]
  refine integrable_planarRadonLinePoint_list_sum (L.map F) θ p fun g hg ↦ ?_
  rw [List.mem_map] at hg
  rcases hg with ⟨i, hi, rfl⟩
  exact hL i hi

/-- Mapped `List`-sum linearity of `planarRadonTransform` for line-integrable summands. -/
theorem planarRadonTransform_list_map_sum {ι : Type*} (L : List ι)
    (F : ι → ℝ × ℝ → ℝ) (θ p : ℝ)
    (hL : ∀ i ∈ L, Integrable (fun s : ℝ ↦ F i (planarRadonLinePoint θ p s)) volume) :
    planarRadonTransform (fun xy ↦ (L.map (fun i ↦ F i xy)).sum) θ p =
      (L.map (fun i ↦ planarRadonTransform (F i) θ p)).sum := by
  have hsum : (fun xy : ℝ × ℝ ↦ (L.map (fun i ↦ F i xy)).sum) = (L.map F).sum := by
    ext xy
    rw [Pi.list_sum_apply, List.map_map]
    rfl
  rw [hsum, planarRadonTransform_list_sum (L.map F) θ p, List.map_map]
  · rfl
  · intro g hg
    rw [List.mem_map] at hg
    rcases hg with ⟨i, hi, rfl⟩
    exact hL i hi

private lemma indicator_planarRadonLinePoint_eq {Ω : Set (ℝ × ℝ)} (δ θ p : ℝ) :
    (fun s : ℝ ↦ Set.indicator Ω (fun _ ↦ δ) (planarRadonLinePoint θ p s)) =
      Set.indicator {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} (fun _ ↦ δ) := rfl

/-- Line integrability of a constant indicator $\mathbf{1}_\Omega^\delta$ when the Radon line
preimage $\{s \in \mathbb{R} \mid \gamma_{\theta, p}(s) \in \Omega\}$ equals a closed interval
$[s_1, s_2]$. -/
theorem integrable_planarRadonLinePoint_indicator_of_preimage_eq_Icc {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Icc s₁ s₂) :
    Integrable (fun s : ℝ ↦ Set.indicator Ω (fun _ ↦ δ) (planarRadonLinePoint θ p s)) volume := by
  rw [indicator_planarRadonLinePoint_eq, hpre, integrable_indicator_iff measurableSet_Icc]
  exact integrableOn_const isCompact_Icc.measure_ne_top

/-- Exact Radon evaluation $\mathcal{R}(\delta\,\mathbf{1}_\Omega)(\theta, p) =
\delta \max(0, s_2 - s_1)$ when $\{s \mid \gamma_{\theta, p}(s) \in \Omega\} = [s_1, s_2]$. -/
theorem planarRadonTransform_indicator_of_preimage_eq_Icc_max {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Icc s₁ s₂) :
    planarRadonTransform (Set.indicator Ω (fun _ ↦ δ)) θ p = δ * max 0 (s₂ - s₁) := by
  rw [planarRadonTransform_apply, indicator_planarRadonLinePoint_eq, hpre,
    integral_indicator measurableSet_Icc, setIntegral_const, Measure.real_def, Real.volume_Icc,
    smul_eq_mul]
  rcases le_total 0 (s₂ - s₁) with hle | hle
  · rw [ENNReal.toReal_ofReal hle, max_eq_right hle, mul_comm]
  · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle, zero_mul, mul_zero]

/-- Exact Radon evaluation $\mathcal{R}(\delta\,\mathbf{1}_\Omega)(\theta, p) = \delta(s_2 - s_1)$
when $\{s \mid \gamma_{\theta, p}(s) \in \Omega\} = [s_1, s_2]$ with $s_1 \le s_2$. -/
theorem planarRadonTransform_indicator_of_preimage_eq_Icc {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Icc s₁ s₂)
    (hs : s₁ ≤ s₂) :
    planarRadonTransform (Set.indicator Ω (fun _ ↦ δ)) θ p = δ * (s₂ - s₁) := by
  rw [planarRadonTransform_indicator_of_preimage_eq_Icc_max δ hpre,
    max_eq_right (sub_nonneg.mpr hs)]

/-- Euclidean chord-distance form of `planarRadonTransform_indicator_of_preimage_eq_Icc` when
$s_1 \le s_2$. -/
theorem planarRadonTransform_indicator_of_preimage_eq_Icc_dist {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Icc s₁ s₂)
    (hs : s₁ ≤ s₂) :
    planarRadonTransform (Set.indicator Ω (fun _ ↦ δ)) θ p =
      δ * dist (planarEuclideanEquiv (planarRadonLinePoint θ p s₂))
        (planarEuclideanEquiv (planarRadonLinePoint θ p s₁)) := by
  rw [planarRadonTransform_indicator_of_preimage_eq_Icc δ hpre hs,
    dist_planarEuclideanEquiv_planarRadonLinePoint_of_le hs θ p]

/-- Line integrability of a constant indicator $\mathbf{1}_\Omega^\delta$ when the Radon line
preimage $\{s \in \mathbb{R} \mid \gamma_{\theta, p}(s) \in \Omega\}$ equals an open interval
$(s_1, s_2)$. -/
theorem integrable_planarRadonLinePoint_indicator_of_preimage_eq_Ioo {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Ioo s₁ s₂) :
    Integrable (fun s : ℝ ↦ Set.indicator Ω (fun _ ↦ δ) (planarRadonLinePoint θ p s)) volume := by
  rw [indicator_planarRadonLinePoint_eq, hpre, integrable_indicator_iff measurableSet_Ioo]
  have hfin : volume (Set.Ioo s₁ s₂) ≠ ⊤ := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  exact integrableOn_const hfin

/-- Exact Radon evaluation $\mathcal{R}(\delta\,\mathbf{1}_\Omega)(\theta, p) =
\delta \max(0, s_2 - s_1)$ when $\{s \mid \gamma_{\theta, p}(s) \in \Omega\} = (s_1, s_2)$. -/
theorem planarRadonTransform_indicator_of_preimage_eq_Ioo_max {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Ioo s₁ s₂) :
    planarRadonTransform (Set.indicator Ω (fun _ ↦ δ)) θ p = δ * max 0 (s₂ - s₁) := by
  rw [planarRadonTransform_apply, indicator_planarRadonLinePoint_eq, hpre,
    integral_indicator measurableSet_Ioo, setIntegral_const, Measure.real_def, Real.volume_Ioo,
    smul_eq_mul]
  rcases le_total 0 (s₂ - s₁) with hle | hle
  · rw [ENNReal.toReal_ofReal hle, max_eq_right hle, mul_comm]
  · rw [ENNReal.ofReal_of_nonpos hle, ENNReal.toReal_zero, max_eq_left hle, zero_mul, mul_zero]

/-- Exact Radon evaluation $\mathcal{R}(\delta\,\mathbf{1}_\Omega)(\theta, p) = \delta(s_2 - s_1)$
when $\{s \mid \gamma_{\theta, p}(s) \in \Omega\} = (s_1, s_2)$ with $s_1 \le s_2$. -/
theorem planarRadonTransform_indicator_of_preimage_eq_Ioo {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Ioo s₁ s₂)
    (hs : s₁ ≤ s₂) :
    planarRadonTransform (Set.indicator Ω (fun _ ↦ δ)) θ p = δ * (s₂ - s₁) := by
  rw [planarRadonTransform_indicator_of_preimage_eq_Ioo_max δ hpre,
    max_eq_right (sub_nonneg.mpr hs)]

/-- Euclidean chord-distance form of `planarRadonTransform_indicator_of_preimage_eq_Ioo` when
$s_1 \le s_2$. -/
theorem planarRadonTransform_indicator_of_preimage_eq_Ioo_dist {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p s₁ s₂ : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = Set.Ioo s₁ s₂)
    (hs : s₁ ≤ s₂) :
    planarRadonTransform (Set.indicator Ω (fun _ ↦ δ)) θ p =
      δ * dist (planarEuclideanEquiv (planarRadonLinePoint θ p s₂))
        (planarEuclideanEquiv (planarRadonLinePoint θ p s₁)) := by
  rw [planarRadonTransform_indicator_of_preimage_eq_Ioo δ hpre hs,
    dist_planarEuclideanEquiv_planarRadonLinePoint_of_le hs θ p]

/-- Line integrability of a constant indicator $\mathbf{1}_\Omega^\delta$ when the Radon line misses
$\Omega$ ($\{s \in \mathbb{R} \mid \gamma_{\theta, p}(s) \in \Omega\} = \emptyset$). -/
theorem integrable_planarRadonLinePoint_indicator_of_preimage_eq_empty {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = ∅) :
    Integrable (fun s : ℝ ↦ Set.indicator Ω (fun _ ↦ δ) (planarRadonLinePoint θ p s)) volume := by
  rw [indicator_planarRadonLinePoint_eq, hpre, Set.indicator_empty]
  exact integrable_zero ℝ ℝ volume

/-- Vanishing Radon evaluation $\mathcal{R}(\delta\,\mathbf{1}_\Omega)(\theta, p) = 0$ when the
Radon line misses $\Omega$ ($\{s \mid \gamma_{\theta, p}(s) \in \Omega\} = \emptyset$). -/
theorem planarRadonTransform_indicator_of_preimage_eq_empty {Ω : Set (ℝ × ℝ)} (δ : ℝ)
    {θ p : ℝ} (hpre : {s : ℝ | planarRadonLinePoint θ p s ∈ Ω} = ∅) :
    planarRadonTransform (Set.indicator Ω (fun _ ↦ δ)) θ p = 0 := by
  rw [planarRadonTransform_apply, indicator_planarRadonLinePoint_eq, hpre, Set.indicator_empty,
    integral_zero]

end PlanarRadonLineAndChords

section PlanarRotoTranslation

/-- Planar roto-translation map $T_{x_0, y_0, \varphi}(x, y) =
((x - x_0)\cos\varphi + (y - y_0)\sin\varphi,\; (y - y_0)\cos\varphi - (x - x_0)\sin\varphi)$
expressing plane coordinates in the frame centered at $(x_0, y_0)$ and rotated counterclockwise by
$\varphi$. -/
noncomputable def planarRotoTranslate (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) : ℝ × ℝ :=
  ((xy.1 - x₀) * Real.cos φ + (xy.2 - y₀) * Real.sin φ,
    (xy.2 - y₀) * Real.cos φ - (xy.1 - x₀) * Real.sin φ)

/-- Function-level unfolding of `MeasureTheory.planarRotoTranslate`. -/
lemma planarRotoTranslate_def (x₀ y₀ φ : ℝ) :
    planarRotoTranslate x₀ y₀ φ = fun xy : ℝ × ℝ ↦
      ((xy.1 - x₀) * Real.cos φ + (xy.2 - y₀) * Real.sin φ,
        (xy.2 - y₀) * Real.cos φ - (xy.1 - x₀) * Real.sin φ) := rfl

/-- Pair-variable equation lemma for `MeasureTheory.planarRotoTranslate`. -/
lemma planarRotoTranslate_eq (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    planarRotoTranslate x₀ y₀ φ xy =
      ((xy.1 - x₀) * Real.cos φ + (xy.2 - y₀) * Real.sin φ,
        (xy.2 - y₀) * Real.cos φ - (xy.1 - x₀) * Real.sin φ) := rfl

/-- Pointwise evaluation of `MeasureTheory.planarRotoTranslate` on an ordered pair $(x, y)$. -/
@[simp, grind =]
theorem planarRotoTranslate_apply (x₀ y₀ φ x y : ℝ) :
    planarRotoTranslate x₀ y₀ φ (x, y) =
      ((x - x₀) * Real.cos φ + (y - y₀) * Real.sin φ,
        (y - y₀) * Real.cos φ - (x - x₀) * Real.sin φ) := rfl

/-- First coordinate $(xy_1 - x_0)\cos\varphi + (xy_2 - y_0)\sin\varphi$ of
`planarRotoTranslate`. -/
theorem planarRotoTranslate_fst (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    (planarRotoTranslate x₀ y₀ φ xy).1 =
      (xy.1 - x₀) * Real.cos φ + (xy.2 - y₀) * Real.sin φ := rfl

/-- Second coordinate $(xy_2 - y_0)\cos\varphi - (xy_1 - x_0)\sin\varphi$ of
`planarRotoTranslate`. -/
theorem planarRotoTranslate_snd (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    (planarRotoTranslate x₀ y₀ φ xy).2 =
      (xy.2 - y₀) * Real.cos φ - (xy.1 - x₀) * Real.sin φ := rfl

/-- At trivial center $(0, 0)$ and angle $0$, `planarRotoTranslate` is the identity on
$\mathbb{R} \times \mathbb{R}$. -/
@[simp, grind =]
theorem planarRotoTranslate_zero_zero_zero (xy : ℝ × ℝ) :
    planarRotoTranslate 0 0 0 xy = xy := by
  ext <;> simp [planarRotoTranslate_fst, planarRotoTranslate_snd]

/-- At rotation angle $\varphi = 0$, `planarRotoTranslate` reduces to pure coordinate translation
$(x, y) \mapsto (x - x_0, y - y_0)$. -/
theorem planarRotoTranslate_zero_angle (x₀ y₀ : ℝ) (xy : ℝ × ℝ) :
    planarRotoTranslate x₀ y₀ 0 xy = (xy.1 - x₀, xy.2 - y₀) := by
  ext <;> simp [planarRotoTranslate_fst, planarRotoTranslate_snd]

/-- At center $(0, 0)$, `planarRotoTranslate` reduces to pure clockwise coordinate rotation by
$\varphi$. -/
theorem planarRotoTranslate_zero_center (φ : ℝ) (xy : ℝ × ℝ) :
    planarRotoTranslate 0 0 φ xy =
      (xy.1 * Real.cos φ + xy.2 * Real.sin φ,
        xy.2 * Real.cos φ - xy.1 * Real.sin φ) := by
  ext <;> simp [planarRotoTranslate_fst, planarRotoTranslate_snd]

/-- Inverse planar roto-translation map $T_{x_0, y_0, \varphi}^{-1}(u, v) =
(x_0 + u\cos\varphi - v\sin\varphi,\; y_0 + u\sin\varphi + v\cos\varphi)$ mapping local frame
coordinates back to ambient plane coordinates. -/
noncomputable def planarRotoTranslateInv (x₀ y₀ φ : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ :=
  (x₀ + uv.1 * Real.cos φ - uv.2 * Real.sin φ,
    y₀ + uv.1 * Real.sin φ + uv.2 * Real.cos φ)

/-- Function-level unfolding of `MeasureTheory.planarRotoTranslateInv`. -/
lemma planarRotoTranslateInv_def (x₀ y₀ φ : ℝ) :
    planarRotoTranslateInv x₀ y₀ φ = fun uv : ℝ × ℝ ↦
      (x₀ + uv.1 * Real.cos φ - uv.2 * Real.sin φ,
        y₀ + uv.1 * Real.sin φ + uv.2 * Real.cos φ) := rfl

/-- Pair-variable equation lemma for `MeasureTheory.planarRotoTranslateInv`. -/
lemma planarRotoTranslateInv_eq (x₀ y₀ φ : ℝ) (uv : ℝ × ℝ) :
    planarRotoTranslateInv x₀ y₀ φ uv =
      (x₀ + uv.1 * Real.cos φ - uv.2 * Real.sin φ,
        y₀ + uv.1 * Real.sin φ + uv.2 * Real.cos φ) := rfl

/-- Pointwise evaluation of `MeasureTheory.planarRotoTranslateInv` on an ordered pair $(u, v)$. -/
@[simp, grind =]
theorem planarRotoTranslateInv_apply (x₀ y₀ φ u v : ℝ) :
    planarRotoTranslateInv x₀ y₀ φ (u, v) =
      (x₀ + u * Real.cos φ - v * Real.sin φ,
        y₀ + u * Real.sin φ + v * Real.cos φ) := rfl

/-- First coordinate $x_0 + uv_1 \cos\varphi - uv_2 \sin\varphi$ of `planarRotoTranslateInv`. -/
theorem planarRotoTranslateInv_fst (x₀ y₀ φ : ℝ) (uv : ℝ × ℝ) :
    (planarRotoTranslateInv x₀ y₀ φ uv).1 =
      x₀ + uv.1 * Real.cos φ - uv.2 * Real.sin φ := rfl

/-- Second coordinate $y_0 + uv_1 \sin\varphi + uv_2 \cos\varphi$ of `planarRotoTranslateInv`. -/
theorem planarRotoTranslateInv_snd (x₀ y₀ φ : ℝ) (uv : ℝ × ℝ) :
    (planarRotoTranslateInv x₀ y₀ φ uv).2 =
      y₀ + uv.1 * Real.sin φ + uv.2 * Real.cos φ := rfl

/-- Right-inverse identity $T_{x_0, y_0, \varphi}(T_{x_0, y_0, \varphi}^{-1}(uv)) = uv$. -/
@[simp, grind =]
theorem planarRotoTranslate_planarRotoTranslateInv (x₀ y₀ φ : ℝ) (uv : ℝ × ℝ) :
    planarRotoTranslate x₀ y₀ φ (planarRotoTranslateInv x₀ y₀ φ uv) = uv := by
  ext
  · rw [planarRotoTranslate_fst, planarRotoTranslateInv_fst, planarRotoTranslateInv_snd]
    linear_combination uv.1 * Real.cos_sq_add_sin_sq φ
  · rw [planarRotoTranslate_snd, planarRotoTranslateInv_fst, planarRotoTranslateInv_snd]
    linear_combination uv.2 * Real.cos_sq_add_sin_sq φ

/-- Left-inverse identity $T_{x_0, y_0, \varphi}^{-1}(T_{x_0, y_0, \varphi}(xy)) = xy$. -/
@[simp, grind =]
theorem planarRotoTranslateInv_planarRotoTranslate (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    planarRotoTranslateInv x₀ y₀ φ (planarRotoTranslate x₀ y₀ φ xy) = xy := by
  ext
  · rw [planarRotoTranslateInv_fst, planarRotoTranslate_fst, planarRotoTranslate_snd]
    linear_combination (xy.1 - x₀) * Real.cos_sq_add_sin_sq φ
  · rw [planarRotoTranslateInv_snd, planarRotoTranslate_fst, planarRotoTranslate_snd]
    linear_combination (xy.2 - y₀) * Real.cos_sq_add_sin_sq φ

/-- Bundled bijection `planarRotoTranslateEquiv` on $\mathbb{R} \times \mathbb{R}$ induced by
`planarRotoTranslate` and `planarRotoTranslateInv`. -/
noncomputable def planarRotoTranslateEquiv (x₀ y₀ φ : ℝ) : (ℝ × ℝ) ≃ (ℝ × ℝ) where
  toFun := planarRotoTranslate x₀ y₀ φ
  invFun := planarRotoTranslateInv x₀ y₀ φ
  left_inv := planarRotoTranslateInv_planarRotoTranslate x₀ y₀ φ
  right_inv := planarRotoTranslate_planarRotoTranslateInv x₀ y₀ φ

/-- Definitional unfolding of `MeasureTheory.planarRotoTranslateEquiv`. -/
lemma planarRotoTranslateEquiv_def (x₀ y₀ φ : ℝ) :
    planarRotoTranslateEquiv x₀ y₀ φ =
      ⟨planarRotoTranslate x₀ y₀ φ, planarRotoTranslateInv x₀ y₀ φ,
        planarRotoTranslateInv_planarRotoTranslate x₀ y₀ φ,
        planarRotoTranslate_planarRotoTranslateInv x₀ y₀ φ⟩ := rfl

/-- Forward application of `planarRotoTranslateEquiv`. -/
@[simp, grind =]
theorem planarRotoTranslateEquiv_apply (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    planarRotoTranslateEquiv x₀ y₀ φ xy = planarRotoTranslate x₀ y₀ φ xy := rfl

/-- Inverse application of `planarRotoTranslateEquiv`. -/
@[simp, grind =]
theorem planarRotoTranslateEquiv_symm_apply (x₀ y₀ φ : ℝ) (uv : ℝ × ℝ) :
    (planarRotoTranslateEquiv x₀ y₀ φ).symm uv = planarRotoTranslateInv x₀ y₀ φ uv := rfl

/-- Continuity of `planarRotoTranslate x₀ y₀ φ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_planarRotoTranslate (x₀ y₀ φ : ℝ) :
    Continuous (planarRotoTranslate x₀ y₀ φ) := by
  rw [planarRotoTranslate_def]
  fun_prop

/-- Continuity of `planarRotoTranslateInv x₀ y₀ φ` on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_planarRotoTranslateInv (x₀ y₀ φ : ℝ) :
    Continuous (planarRotoTranslateInv x₀ y₀ φ) := by
  rw [planarRotoTranslateInv_def]
  fun_prop

/-- Bundled homeomorphism `planarRotoTranslateHomeomorph` of $\mathbb{R} \times \mathbb{R}$ induced
by `planarRotoTranslate` and `planarRotoTranslateInv`. -/
noncomputable def planarRotoTranslateHomeomorph (x₀ y₀ φ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toEquiv := planarRotoTranslateEquiv x₀ y₀ φ
  continuous_toFun := continuous_planarRotoTranslate x₀ y₀ φ
  continuous_invFun := continuous_planarRotoTranslateInv x₀ y₀ φ

/-- Definitional unfolding of `MeasureTheory.planarRotoTranslateHomeomorph`. -/
lemma planarRotoTranslateHomeomorph_def (x₀ y₀ φ : ℝ) :
    planarRotoTranslateHomeomorph x₀ y₀ φ =
      ⟨planarRotoTranslateEquiv x₀ y₀ φ, continuous_planarRotoTranslate x₀ y₀ φ,
        continuous_planarRotoTranslateInv x₀ y₀ φ⟩ := rfl

/-- Forward application of `planarRotoTranslateHomeomorph`. -/
@[simp, grind =]
theorem planarRotoTranslateHomeomorph_apply (x₀ y₀ φ : ℝ) (xy : ℝ × ℝ) :
    planarRotoTranslateHomeomorph x₀ y₀ φ xy = planarRotoTranslate x₀ y₀ φ xy := rfl

/-- Inverse application of `planarRotoTranslateHomeomorph`. -/
@[simp, grind =]
theorem planarRotoTranslateHomeomorph_symm_apply (x₀ y₀ φ : ℝ) (uv : ℝ × ℝ) :
    (planarRotoTranslateHomeomorph x₀ y₀ φ).symm uv = planarRotoTranslateInv x₀ y₀ φ uv := rfl

/-- `planarRotoTranslate` preserves Euclidean distance in `EuclideanSpace ℝ (Fin 2)` under
`planarEuclideanEquiv`. -/
@[grind =]
theorem dist_planarEuclideanEquiv_planarRotoTranslate (x₀ y₀ φ : ℝ) (xy₁ xy₂ : ℝ × ℝ) :
    dist (planarEuclideanEquiv (planarRotoTranslate x₀ y₀ φ xy₁))
      (planarEuclideanEquiv (planarRotoTranslate x₀ y₀ φ xy₂)) =
      dist (planarEuclideanEquiv xy₁) (planarEuclideanEquiv xy₂) := by
  have hsq : dist (planarEuclideanEquiv (planarRotoTranslate x₀ y₀ φ xy₁))
      (planarEuclideanEquiv (planarRotoTranslate x₀ y₀ φ xy₂)) ^ 2 =
      dist (planarEuclideanEquiv xy₁) (planarEuclideanEquiv xy₂) ^ 2 := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, norm_planarEuclideanEquiv_pair_sq,
      norm_planarEuclideanEquiv_pair_sq]
    simp only [Prod.fst_sub, Prod.snd_sub, planarRotoTranslate_fst, planarRotoTranslate_snd]
    linear_combination ((xy₁.1 - xy₂.1) ^ 2 + (xy₁.2 - xy₂.2) ^ 2) * Real.cos_sq_add_sin_sq φ
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq

private lemma planarRotation_map_add (φ : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    planarEuclideanEquiv (planarRotoTranslate 0 0 φ (planarEuclideanEquiv.symm (u + v))) =
      planarEuclideanEquiv (planarRotoTranslate 0 0 φ (planarEuclideanEquiv.symm u)) +
        planarEuclideanEquiv (planarRotoTranslate 0 0 φ (planarEuclideanEquiv.symm v)) := by
  rw [← map_add]
  congr 1
  rw [map_add]
  rcases planarEuclideanEquiv.symm u with ⟨x₁, y₁⟩
  rcases planarEuclideanEquiv.symm v with ⟨x₂, y₂⟩
  simp only [Prod.mk_add_mk, planarRotoTranslate_apply]
  ext <;> dsimp only <;> ring

private lemma planarRotation_map_smul (φ c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarEuclideanEquiv (planarRotoTranslate 0 0 φ (planarEuclideanEquiv.symm (c • v))) =
      (RingHom.id ℝ) c •
        planarEuclideanEquiv (planarRotoTranslate 0 0 φ (planarEuclideanEquiv.symm v)) := by
  rw [RingHom.id_apply, ← map_smul]
  congr 1
  rw [map_smul]
  rcases planarEuclideanEquiv.symm v with ⟨x, y⟩
  simp only [Prod.smul_mk, smul_eq_mul, planarRotoTranslate_apply]
  ext <;> dsimp only <;> ring

/-- Auxiliary linear isometry equivalence on `EuclideanSpace ℝ (Fin 2)` induced by pure rotation
`planarRotoTranslate 0 0 φ`. -/
private noncomputable def planarRotationLinearIsometryEquiv (φ : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planarEuclideanEquiv (planarRotoTranslate 0 0 φ (planarEuclideanEquiv.symm v))
  map_add' := planarRotation_map_add φ
  map_smul' := planarRotation_map_smul φ
  invFun w := planarEuclideanEquiv (planarRotoTranslateInv 0 0 φ (planarEuclideanEquiv.symm w))
  left_inv v := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, planarRotoTranslateInv_planarRotoTranslate,
      ContinuousLinearEquiv.apply_symm_apply]
  right_inv w := by
    simp only [ContinuousLinearEquiv.symm_apply_apply, planarRotoTranslate_planarRotoTranslateInv,
      ContinuousLinearEquiv.apply_symm_apply]
  norm_map' v := by
    have hz : planarRotoTranslate 0 0 φ (0, 0) = (0, 0) := by
      simp [planarRotoTranslate_apply]
    have hsymm0 : planarEuclideanEquiv (0, 0) = 0 := map_zero planarEuclideanEquiv
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) =
        planarEuclideanEquiv (planarRotoTranslate 0 0 φ (0, 0)) := by
      rw [hz, hsymm0]
    have hd := dist_planarEuclideanEquiv_planarRotoTranslate 0 0 φ (planarEuclideanEquiv.symm v)
      (0, 0)
    dsimp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← dist_zero_right, ← dist_zero_right (a := v)]
    nth_rw 1 [h0]
    rw [hd, ContinuousLinearEquiv.apply_symm_apply, hsymm0]

/-- `planarRotoTranslate` preserves two-dimensional Lebesgue measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurePreserving_planarRotoTranslate (x₀ y₀ φ : ℝ) :
    MeasurePreserving (planarRotoTranslate x₀ y₀ φ) volume volume := by
  let z₀ : EuclideanSpace ℝ (Fin 2) := planarEuclideanEquiv (x₀, y₀)
  have hcomp : planarRotoTranslate x₀ y₀ φ =
      planarEuclideanEquiv.symm ∘ planarRotationLinearIsometryEquiv φ ∘
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ v + (-z₀)) ∘ planarEuclideanEquiv := by
    funext ⟨x, y⟩
    have hsub : planarEuclideanEquiv (x, y) + (-z₀) =
        planarEuclideanEquiv ((x, y) - (x₀, y₀)) := by
      rw [← sub_eq_add_neg, ← map_sub]
    dsimp only [Function.comp_apply]
    rw [hsub]
    dsimp only [planarRotationLinearIsometryEquiv, LinearIsometryEquiv.coe_mk,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [ContinuousLinearEquiv.symm_apply_apply, Prod.mk_sub_mk,
      planarRotoTranslate_apply, sub_zero]
  rw [hcomp]
  exact measurePreserving_planarEuclideanEquiv_symm.comp
    ((planarRotationLinearIsometryEquiv φ).measurePreserving.comp
      ((measurePreserving_add_right volume (-z₀)).comp measurePreserving_planarEuclideanEquiv))

/-- `planarRotoTranslateInv` preserves two-dimensional Lebesgue measure on
$\mathbb{R} \times \mathbb{R}$. -/
theorem measurePreserving_planarRotoTranslateInv (x₀ y₀ φ : ℝ) :
    MeasurePreserving (planarRotoTranslateInv x₀ y₀ φ) volume volume := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (planarRotoTranslateHomeomorph x₀ y₀ φ).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume := measurePreserving_planarRotoTranslate x₀ y₀ φ
  exact hmp.symm e

/-- Two-dimensional Lebesgue integrability on $\mathbb{R} \times \mathbb{R}$ is invariant under
precomposition with `planarRotoTranslate`. -/
theorem integrable_comp_planarRotoTranslate_iff (g : ℝ × ℝ → ℝ) (x₀ y₀ φ : ℝ) :
    Integrable (fun xy ↦ g (planarRotoTranslate x₀ y₀ φ xy)) volume ↔ Integrable g volume := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (planarRotoTranslateHomeomorph x₀ y₀ φ).toMeasurableEquiv
  exact (measurePreserving_planarRotoTranslate x₀ y₀ φ).integrable_comp_emb e.measurableEmbedding

/-- Two-dimensional Lebesgue integral invariance on $\mathbb{R} \times \mathbb{R}$ under
`planarRotoTranslate`. -/
theorem integral_comp_planarRotoTranslate (g : ℝ × ℝ → ℝ) (x₀ y₀ φ : ℝ) :
    (∫ xy : ℝ × ℝ, g (planarRotoTranslate x₀ y₀ φ xy)) = ∫ uv : ℝ × ℝ, g uv := by
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (planarRotoTranslateHomeomorph x₀ y₀ φ).toMeasurableEquiv
  exact (measurePreserving_planarRotoTranslate x₀ y₀ φ).integral_comp' (f := e) g

/-- Exact action of `planarRotoTranslate` on `planarRadonLinePoint`:
$T_{x_0, y_0, \varphi}(\gamma_{\theta, p}(s)) =
\gamma_{\theta - \varphi,\; p - x_0\cos\theta - y_0\sin\theta}(s + x_0\sin\theta - y_0\cos\theta)$.
-/
theorem planarRotoTranslate_planarRadonLinePoint (x₀ y₀ φ θ p s : ℝ) :
    planarRotoTranslate x₀ y₀ φ (planarRadonLinePoint θ p s) =
      planarRadonLinePoint (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ)
        (s + x₀ * Real.sin θ - y₀ * Real.cos θ) := by
  ext
  · rw [planarRotoTranslate_fst, planarRadonLinePoint_fst, planarRadonLinePoint_snd,
      planarRadonLinePoint_fst, Real.cos_sub, Real.sin_sub]
    linear_combination (x₀ * Real.cos φ + y₀ * Real.sin φ) * Real.cos_sq_add_sin_sq θ
  · rw [planarRotoTranslate_snd, planarRadonLinePoint_fst, planarRadonLinePoint_snd,
      planarRadonLinePoint_snd, Real.cos_sub, Real.sin_sub]
    linear_combination (-x₀ * Real.sin φ + y₀ * Real.cos φ) * Real.cos_sq_add_sin_sq θ

/-- Radon line-integrability transfer under `planarRotoTranslate`: the slice along $(\theta, p)$ of
$g \circ T_{x_0, y_0, \varphi}$ is Lebesgue integrable if and only if the slice of $g$ along
$(\theta - \varphi, p - x_0\cos\theta - y_0\sin\theta)$ is Lebesgue integrable. -/
theorem integrable_planarRadonLinePoint_comp_planarRotoTranslate_iff
    (g : ℝ × ℝ → ℝ) (x₀ y₀ φ θ p : ℝ) :
    Integrable (fun s : ℝ ↦ g (planarRotoTranslate x₀ y₀ φ (planarRadonLinePoint θ p s)))
        volume ↔
      Integrable
        (fun s : ℝ ↦
          g (planarRadonLinePoint (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ) s))
        volume := by
  simp_rw [planarRotoTranslate_planarRadonLinePoint, add_sub_assoc]
  let c : ℝ := x₀ * Real.sin θ - y₀ * Real.cos θ
  exact (measurePreserving_add_right volume c).integrable_comp_emb
    (Homeomorph.addRight c).measurableEmbedding
    (g := fun s : ℝ ↦ g (planarRadonLinePoint (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ) s))

/-- Exact roto-translation equivariance of `planarRadonTransform`:
$\mathcal{R}(g \circ T_{x_0, y_0, \varphi})(\theta, p) =
\mathcal{R}g(\theta - \varphi, p - x_0\cos\theta - y_0\sin\theta)$. -/
theorem planarRadonTransform_comp_planarRotoTranslate
    (g : ℝ × ℝ → ℝ) (x₀ y₀ φ θ p : ℝ) :
    planarRadonTransform (fun xy ↦ g (planarRotoTranslate x₀ y₀ φ xy)) θ p =
      planarRadonTransform g (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ) := by
  rw [planarRadonTransform_apply, planarRadonTransform_apply]
  simp_rw [planarRotoTranslate_planarRadonLinePoint, add_sub_assoc]
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight (x₀ * Real.sin θ - y₀ * Real.cos θ)).toMeasurableEquiv
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_add_right volume (x₀ * Real.sin θ - y₀ * Real.cos θ)
  exact hmp.integral_comp'
    (f := e)
    (fun s : ℝ ↦ g (planarRadonLinePoint (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ) s))

/-- Roto-translation equivariance of `planarRadonTransform` on preimage attenuation indicators
$\mathbf{1}_{T_{x_0, y_0, \varphi}^{-1}(\Omega)}^\delta$. -/
theorem planarRadonTransform_indicator_preimage_planarRotoTranslate
    (Ω : Set (ℝ × ℝ)) (δ x₀ y₀ φ θ p : ℝ) :
    planarRadonTransform (Set.indicator (planarRotoTranslate x₀ y₀ φ ⁻¹' Ω) (fun _ ↦ δ)) θ p =
      planarRadonTransform (Set.indicator Ω (fun _ ↦ δ))
        (θ - φ) (p - x₀ * Real.cos θ - y₀ * Real.sin θ) := by
  have hcomp : Set.indicator (planarRotoTranslate x₀ y₀ φ ⁻¹' Ω) (fun _ ↦ δ) =
      fun xy ↦ Set.indicator Ω (fun _ ↦ δ) (planarRotoTranslate x₀ y₀ φ xy) := rfl
  rw [hcomp]
  exact planarRadonTransform_comp_planarRotoTranslate (Set.indicator Ω (fun _ ↦ δ)) x₀ y₀ φ θ p

/-- Pure translation equivariance ($\varphi = 0$) of `planarRadonTransform`:
$\mathcal{R}((x, y) \mapsto g(x - x_0, y - y_0))(\theta, p) =
\mathcal{R}g(\theta, p - x_0\cos\theta - y_0\sin\theta)$. -/
theorem planarRadonTransform_translate (g : ℝ × ℝ → ℝ) (x₀ y₀ θ p : ℝ) :
    planarRadonTransform (fun xy ↦ g (xy.1 - x₀, xy.2 - y₀)) θ p =
      planarRadonTransform g θ (p - x₀ * Real.cos θ - y₀ * Real.sin θ) := by
  simpa only [planarRotoTranslate_zero_angle, sub_zero] using
    planarRadonTransform_comp_planarRotoTranslate g x₀ y₀ 0 θ p

/-- Pure rotation equivariance ($x_0 = y_0 = 0$) of `planarRadonTransform`:
$\mathcal{R}((x, y) \mapsto g(x\cos\varphi + y\sin\varphi, y\cos\varphi - x\sin\varphi))(\theta, p)
= \mathcal{R}g(\theta - \varphi, p)$. -/
theorem planarRadonTransform_rotate (g : ℝ × ℝ → ℝ) (φ θ p : ℝ) :
    planarRadonTransform
        (fun xy ↦ g (xy.1 * Real.cos φ + xy.2 * Real.sin φ,
          xy.2 * Real.cos φ - xy.1 * Real.sin φ)) θ p =
      planarRadonTransform g (θ - φ) p := by
  simpa only [planarRotoTranslate_zero_center, zero_mul, sub_zero] using
    planarRadonTransform_comp_planarRotoTranslate g 0 0 φ θ p

end PlanarRotoTranslation

end MeasureTheory
