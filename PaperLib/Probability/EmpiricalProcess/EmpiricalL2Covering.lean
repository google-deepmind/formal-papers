module

public import PaperLib.Probability.EmpiricalProcess.Chaining

/-!
# Empirical $L^2$ Covering Stability and Lipschitz-Cube Covering Bounds

Finiteness, algebraic stability (translation, differences, and bounded products), and parametric
Lipschitz-cube metric-entropy bounds for internal covering numbers under the empirical
$L^2(\hat{P}_x)$ pseudometric `ProbabilityTheory.empiricalL2Dist` (`ProbabilityTheory.EmpiricalL2`
via `ProbabilityTheory.toEmpiricalL2`) under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.coveringNumber_empiricalL2_ne_top_of_bdd`: finiteness of empirical $L^2$
  covering numbers for uniformly bounded function classes at positive scales.
- `ProbabilityTheory.coveringNumber_empiricalL2_sub_const_eq`: translation invariance under
  subtracting a fixed function.
- `ProbabilityTheory.coveringNumber_empiricalL2_sub_le`: difference stability of empirical $L^2$
  covering numbers.
- `ProbabilityTheory.coveringNumber_empiricalL2_mul_le`,
  `ProbabilityTheory.coveringNumber_mul_le_of_bdd`: product stability for bounded function classes
  and preservation of polynomial empirical $L^2$ covering bounds under pointwise multiplication.
- `ProbabilityTheory.coveringNumber_empiricalL2_lipschitz_cube_le`: explicit polynomial covering
  bound `(1 + 2 * δ * L / ε) ^ d` for a Lipschitz parametric family over a $d$-dimensional cube.

## References

* Cheikh Tidiane Seck, Salha Mamane, *Strong uniform convergence rates of the linear wavelet
  estimator of a multivariate copula density*, arXiv:2303.05627 (2023) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Empirical $L^2$ Distance Helpers and Covering Finiteness -/

private lemma empiricalL2Dist_le_of_forall_abs_sub_le {α κ : Type*} [Fintype κ] (x : κ → α)
    {f g : α → ℝ} {r : ℝ} (hr : 0 ≤ r) (hfg : ∀ i : κ, |f (x i) - g (x i)| ≤ r) :
    empiricalL2Dist x f g ≤ r := by
  by_cases hκ : Nonempty κ
  · rw [empiricalL2Dist_def]
    refine (Real.sqrt_le_sqrt ((empiricalExpectation_mono (x := x) (g := fun _ ↦ r ^ 2)
      fun i ↦ by
        rw [← sq_abs (f (x i) - g (x i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (hfg i) 2).trans_eq
      (empiricalExpectation_const x (r ^ 2)))).trans_eq (Real.sqrt_sq hr)
  · have : IsEmpty κ := not_nonempty_iff.mp hκ; simp [hr]

private lemma empiricalL2Dist_mul_le_left {α κ : Type*} [Fintype κ] (x : κ → α)
    {f g h : α → ℝ} {M : ℝ} (hM : 0 ≤ M) (hh : ∀ a, |h a| ≤ M) :
    empiricalL2Dist x (f * h) (g * h) ≤ M * empiricalL2Dist x f g := by
  rw [empiricalL2Dist_def, empiricalL2Dist_def, ← Real.sqrt_sq hM, ← Real.sqrt_mul (sq_nonneg M)]
  refine Real.sqrt_le_sqrt (by
    rw [← empiricalExpectation_const_mul]; refine empiricalExpectation_mono fun i ↦ ?_
    have hsq : (h (x i)) ^ 2 ≤ M ^ 2 := by
      rw [← sq_abs (h (x i))]; exact pow_le_pow_left₀ (abs_nonneg _) (hh (x i)) 2
    calc (f (x i) * h (x i) - g (x i) * h (x i)) ^ 2
        = (h (x i)) ^ 2 * (f (x i) - g (x i)) ^ 2 := by ring
      _ ≤ M ^ 2 * (f (x i) - g (x i)) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _))

private lemma edist_le_coe_iff {X : Type*} [PseudoMetricSpace X] {u v : X} {r : ℝ≥0} :
    edist u v ≤ (r : ℝ≥0∞) ↔ dist u v ≤ (r : ℝ) := by
  rw [eDist_nnDist, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnDist]

private lemma abs_sub_grid_center_le {y a r w : ℝ} (hw : 0 < w) (hlo : a ≤ y) (hhi : y ≤ a + r) :
    let j := min (Nat.floor ((y - a) / w)) (Nat.floor (r / w))
    |y - (a + ((j : ℝ) + 1 / 2) * w)| ≤ w / 2 := by
  intro j
  have hj : j = Nat.floor ((y - a) / w) :=
    min_eq_left (Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hw.le))
  have h1 : (j : ℝ) * w ≤ y - a := by
    rw [hj]; exact (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg (by linarith) hw.le))
  have h2 : y - a < ((j : ℝ) + 1) * w := by
    rw [hj]; exact (div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Finiteness of empirical $L^2$ covering numbers: if every `f ∈ ℱ` satisfies `|f a| ≤ M`
everywhere, then `Metric.coveringNumber ε (toEmpiricalL2 x '' ℱ) ≠ ⊤` for every `ε > 0`. -/
theorem coveringNumber_empiricalL2_ne_top_of_bdd {α κ : Type*} [Fintype κ] (x : κ → α)
    {ℱ : Set (α → ℝ)} {M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (toEmpiricalL2 x '' ℱ) ≠ ⊤ := by
  classical
  let k : ℕ := Nat.floor (2 * M / (ε : ℝ)) + 1
  let center : Fin k → ℝ := fun j ↦ -M + ((j : ℝ) + 1 / 2) * (ε : ℝ)
  let idx : ℝ → Fin k := fun y ↦
    ⟨min (Nat.floor ((y - -M) / (ε : ℝ))) (Nat.floor (2 * M / (ε : ℝ))),
      Nat.lt_succ_of_le (min_le_right _ _)⟩
  let g : (κ → Fin k) → α → ℝ := fun c a ↦
    if h : a ∈ Set.range x then center (c h.choose) else 0
  let C : Set (EmpiricalL2 x) := Set.range fun c : κ → Fin k ↦ toEmpiricalL2 x (g c)
  have hC_cov : Metric.IsCover (ε / 2) (toEmpiricalL2 x '' ℱ) C := by
    rintro _ ⟨f, hf, rfl⟩; let c : κ → Fin k := fun i ↦ idx (f (x i))
    refine ⟨toEmpiricalL2 x (g c), Set.mem_range_self c, ?_⟩
    change edist (toEmpiricalL2 x f) (toEmpiricalL2 x (g c)) ≤ ((ε / 2 : ℝ≥0) : ℝ≥0∞)
    rw [edist_le_coe_iff, NNReal.coe_div, NNReal.coe_two, dist_toEmpiricalL2]
    refine empiricalL2Dist_le_of_forall_abs_sub_le x (by positivity) fun i ↦ ?_
    have hi : x i ∈ Set.range x := Set.mem_range_self i
    have hgx : g c (x i) = center (idx (f (x i))) := by
      dsimp only [g]; split_ifs; dsimp only [c]; rw [‹x i ∈ Set.range x›.choose_spec]
    rw [hgx]; have hbd := abs_le.mp (hbdd f hf (x i))
    exact abs_sub_grid_center_le (NNReal.coe_pos.mpr hε) (by linarith) (by linarith)
  have hle : Metric.coveringNumber ε (toEmpiricalL2 x '' ℱ) ≤ C.encard := by
    rw [show ε = 2 * (ε / 2) by ring]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans
      hC_cov.externalCoveringNumber_le_encard
  exact ne_top_of_le_ne_top (Set.finite_range _).encard_lt_top.ne hle

/-! ### 2. Algebraic Covering Stability -/

/-- Translation invariance of empirical $L^2$ covering numbers under subtracting a fixed
function `g₀`. -/
theorem coveringNumber_empiricalL2_sub_const_eq {α κ : Type*} [Fintype κ] (x : κ → α)
    (ε : ℝ≥0) (ℱ : Set (α → ℝ)) (g₀ : α → ℝ) :
    Metric.coveringNumber ε (toEmpiricalL2 x '' ((fun f ↦ f - g₀) '' ℱ)) =
      Metric.coveringNumber ε (toEmpiricalL2 x '' ℱ) := by
  let φ : EmpiricalL2 x → EmpiricalL2 x := fun u ↦ u - toEmpiricalL2 x g₀
  have hφ : Isometry φ := isometry_iff_dist_eq.mpr fun u v ↦ by
    change dist (u - toEmpiricalL2 x g₀) (v - toEmpiricalL2 x g₀) = dist u v
    rw [← (toEmpiricalL2 x).apply_symm_apply u, ← (toEmpiricalL2 x).apply_symm_apply v,
      ← toEmpiricalL2_sub, ← toEmpiricalL2_sub, dist_toEmpiricalL2, dist_toEmpiricalL2,
      empiricalL2Dist_sub_right]
  have himg : toEmpiricalL2 x '' ((fun f ↦ f - g₀) '' ℱ) = φ '' (toEmpiricalL2 x '' ℱ) := by
    ext u; simp only [Set.mem_image, exists_exists_and_eq_and]
    exact exists_congr fun f ↦ and_congr_right fun _ ↦ by simp [φ]
  rw [himg]; exact hφ.coveringNumber_image' sub_left_injective.injOn

private lemma coveringNumber_empiricalL2_image2_le {α κ : Type*} [Fintype κ] (x : κ → α)
    (op : (α → ℝ) → (α → ℝ) → α → ℝ) {c₁ c₂ ε₁ ε₂ : ℝ≥0} {ℱ 𝒢 : Set (α → ℝ)}
    (hop : ∀ f ∈ ℱ, ∀ f' ∈ ℱ, ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢,
      empiricalL2Dist x (op f g) (op f' g') ≤
        (c₁ : ℝ) * empiricalL2Dist x f f' + (c₂ : ℝ) * empiricalL2Dist x g g') :
    Metric.coveringNumber (c₁ * ε₁ + c₂ * ε₂) (toEmpiricalL2 x '' Set.image2 op ℱ 𝒢) ≤
      Metric.coveringNumber ε₁ (toEmpiricalL2 x '' ℱ) *
        Metric.coveringNumber ε₂ (toEmpiricalL2 x '' 𝒢) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ; · simp
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢; · simp
  by_cases h1 : Metric.coveringNumber ε₁ (toEmpiricalL2 x '' ℱ) = ⊤
  · rw [h1, ENat.top_mul (Metric.coveringNumber_pos_iff.mpr (h𝒢.image _)).ne']; exact le_top
  by_cases h2 : Metric.coveringNumber ε₂ (toEmpiricalL2 x '' 𝒢) = ⊤
  · rw [h2, ENat.mul_top (Metric.coveringNumber_pos_iff.mpr (hℱ.image _)).ne']; exact le_top
  obtain ⟨C₁, hC₁_sub, _, hC₁_cov, hC₁_card⟩ := Metric.exists_set_encard_eq_coveringNumber h1
  obtain ⟨C₂, hC₂_sub, _, hC₂_cov, hC₂_card⟩ := Metric.exists_set_encard_eq_coveringNumber h2
  let opMap : EmpiricalL2 x × EmpiricalL2 x → EmpiricalL2 x := fun p ↦
    toEmpiricalL2 x (op ((toEmpiricalL2 x).symm p.1) ((toEmpiricalL2 x).symm p.2))
  let C : Set (EmpiricalL2 x) := opMap '' (C₁ ×ˢ C₂)
  have hC_sub : C ⊆ toEmpiricalL2 x '' Set.image2 op ℱ 𝒢 := by
    rintro _ ⟨⟨u', v'⟩, ⟨hu', hv'⟩, rfl⟩
    obtain ⟨f', hf', rfl⟩ := hC₁_sub hu'; obtain ⟨g', hg', rfl⟩ := hC₂_sub hv'
    exact ⟨op f' g', Set.mem_image2_of_mem hf' hg', rfl⟩
  have hC_cov :
      Metric.IsCover (c₁ * ε₁ + c₂ * ε₂) (toEmpiricalL2 x '' Set.image2 op ℱ 𝒢) C := by
    rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
    obtain ⟨u', hu', hu⟩ := hC₁_cov (Set.mem_image_of_mem _ hf)
    obtain ⟨v', hv', hv⟩ := hC₂_cov (Set.mem_image_of_mem _ hg)
    obtain ⟨f', hf', rfl⟩ := hC₁_sub hu'; obtain ⟨g', hg', rfl⟩ := hC₂_sub hv'
    refine ⟨toEmpiricalL2 x (op f' g'),
      ⟨⟨toEmpiricalL2 x f', toEmpiricalL2 x g'⟩, ⟨hu', hv'⟩, rfl⟩, ?_⟩
    change edist (toEmpiricalL2 x (op f g)) (toEmpiricalL2 x (op f' g')) ≤
      ((c₁ * ε₁ + c₂ * ε₂ : ℝ≥0) : ℝ≥0∞)
    rw [edist_le_coe_iff, dist_toEmpiricalL2]; push_cast
    exact (hop f hf f' hf' g hg g' hg').trans (add_le_add
      (mul_le_mul_of_nonneg_left
        (by simpa [dist_toEmpiricalL2] using edist_le_coe_iff.mp hu) c₁.coe_nonneg)
      (mul_le_mul_of_nonneg_left
        (by simpa [dist_toEmpiricalL2] using edist_le_coe_iff.mp hv) c₂.coe_nonneg))
  exact (hC_cov.coveringNumber_le_encard hC_sub).trans
    (((Set.encard_image_le _ _).trans_eq Set.encard_prod).trans_eq (by rw [hC₁_card, hC₂_card]))

/-- Difference stability for empirical $L^2$ covering numbers: the covering number of
`{f - g | f ∈ ℱ, g ∈ 𝒢}` at radius `ε₁ + ε₂` is bounded by the product of the `ε₁`-covering
number of `ℱ` and the `ε₂`-covering number of `𝒢`. -/
theorem coveringNumber_empiricalL2_sub_le {α κ : Type*} [Fintype κ] (x : κ → α)
    (ε₁ ε₂ : ℝ≥0) (ℱ 𝒢 : Set (α → ℝ)) :
    Metric.coveringNumber (ε₁ + ε₂) (toEmpiricalL2 x '' Set.image2 (· - ·) ℱ 𝒢) ≤
      Metric.coveringNumber ε₁ (toEmpiricalL2 x '' ℱ) *
        Metric.coveringNumber ε₂ (toEmpiricalL2 x '' 𝒢) := by
  simpa using coveringNumber_empiricalL2_image2_le x (· - ·) (c₁ := 1) (c₂ := 1)
    fun f _ f' _ g _ g' _ ↦ by
      refine (empiricalL2Dist_triangle x (f - g) (f' - g) (f' - g')).trans_eq ?_
      simp only [NNReal.coe_one, one_mul, empiricalL2Dist_sub_right]
      congr 1; rw [empiricalL2Dist_def, empiricalL2Dist_def]; congr 2; ext a; simp; ring

/-- Product stability for empirical $L^2$ covering numbers of bounded function classes:
if `|f a| ≤ M₁` on `ℱ` and `|g a| ≤ M₂` on `𝒢` (`M₁, M₂ ≥ 0`), then the
`(M₂ * ε₁ + M₁ * ε₂)`-covering number of `ℱ * 𝒢` is bounded by the product of the
`ε₁`-covering number of `ℱ` and the `ε₂`-covering number of `𝒢`. -/
theorem coveringNumber_empiricalL2_mul_le {α κ : Type*} [Fintype κ] (x : κ → α)
    {ℱ 𝒢 : Set (α → ℝ)} {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hF : ∀ f ∈ ℱ, ∀ a, |f a| ≤ M₁) (hG : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ M₂)
    (ε₁ ε₂ : ℝ≥0) :
    Metric.coveringNumber (M₂.toNNReal * ε₁ + M₁.toNNReal * ε₂)
        (toEmpiricalL2 x '' Set.image2 (· * ·) ℱ 𝒢) ≤
      Metric.coveringNumber ε₁ (toEmpiricalL2 x '' ℱ) *
        Metric.coveringNumber ε₂ (toEmpiricalL2 x '' 𝒢) := by
  refine coveringNumber_empiricalL2_image2_le x (· * ·) fun f _ f' hf' g hg g' _ ↦ ?_
  rw [Real.coe_toNNReal _ hM₂, Real.coe_toNNReal _ hM₁]
  refine (empiricalL2Dist_triangle x (f * g) (f' * g) (f' * g')).trans
    (add_le_add (empiricalL2Dist_mul_le_left x hM₂ (hG g hg)) ?_)
  rw [show empiricalL2Dist x (f' * g) (f' * g') = empiricalL2Dist x (g * f') (g' * f') from by
    rw [empiricalL2Dist_def, empiricalL2Dist_def]; congr 2; ext a; simp; ring]
  exact empiricalL2Dist_mul_le_left x hM₁ (hF f' hf')

/-- Polynomial covering stability under products of bounded classes:
if `|f a| ≤ U₁` on `ℱ` (`0 < U₁`), `|g a| ≤ U₂` on `𝒢` (`0 < U₂`), and `ℱ, 𝒢` satisfy
polynomial empirical $L^2$ covering bounds with constants `(C₁, v₁)` and `(C₂, v₂)`,
then for every `0 < ε ≤ U₁ * U₂`, the empirical $L^2$ covering number of `ℱ * 𝒢` at scale `ε`
is at most `(C₁ * C₂ * 2 ^ (v₁ + v₂)) * ((U₁ * U₂) / ε) ^ (v₁ + v₂)`. -/
theorem coveringNumber_mul_le_of_bdd {α κ : Type*} [Fintype κ] (x : κ → α)
    {ℱ 𝒢 : Set (α → ℝ)} {U₁ U₂ C₁ C₂ v₁ v₂ : ℝ} (hU₁ : 0 < U₁) (hU₂ : 0 < U₂)
    (hF : ∀ f ∈ ℱ, ∀ a, |f a| ≤ U₁) (hG : ∀ g ∈ 𝒢, ∀ a, |g a| ≤ U₂)
    (hcovF : ∀ ε : ℝ, 0 < ε → ε ≤ U₁ →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' ℱ)).toNat : ℝ) ≤
        C₁ * (U₁ / ε) ^ v₁)
    (hcovG : ∀ ε : ℝ, 0 < ε → ε ≤ U₂ →
      ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ) ≤
        C₂ * (U₂ / ε) ^ v₂)
    {ε : ℝ} (hε0 : 0 < ε) (hεU : ε ≤ U₁ * U₂) :
    ((Metric.coveringNumber (Real.toNNReal ε)
        (toEmpiricalL2 x '' Set.image2 (· * ·) ℱ 𝒢)).toNat : ℝ) ≤
      (C₁ * C₂ * (2 : ℝ) ^ (v₁ + v₂)) * ((U₁ * U₂) / ε) ^ (v₁ + v₂) := by
  let ε₁ : ℝ := ε / (2 * U₂)
  let ε₂ : ℝ := ε / (2 * U₁)
  have hε₁_pos : 0 < ε₁ := by positivity
  have hε₂_pos : 0 < ε₂ := by positivity
  have hε₁_le : ε₁ ≤ U₁ := by dsimp only [ε₁]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hε₂_le : ε₂ ≤ U₂ := by dsimp only [ε₂]; rw [div_le_iff₀ (by positivity)]; nlinarith
  have hrad : U₂.toNNReal * ε₁.toNNReal + U₁.toNNReal * ε₂.toNNReal = ε.toNNReal := by
    apply NNReal.coe_injective; push_cast
    rw [Real.coe_toNNReal _ hU₂.le, Real.coe_toNNReal _ hU₁.le,
      Real.coe_toNNReal _ hε₁_pos.le, Real.coe_toNNReal _ hε₂_pos.le,
      Real.coe_toNNReal _ hε0.le]
    dsimp only [ε₁, ε₂]; field_simp; ring
  have hN₁_ne := coveringNumber_empiricalL2_ne_top_of_bdd x hF (Real.toNNReal_pos.mpr hε₁_pos)
  have hN₂_ne := coveringNumber_empiricalL2_ne_top_of_bdd x hG (Real.toNNReal_pos.mpr hε₂_pos)
  have hmul := coveringNumber_empiricalL2_mul_le x hU₁.le hU₂.le hF hG ε₁.toNNReal ε₂.toNNReal
  rw [hrad] at hmul
  have hcast : ((Metric.coveringNumber ε.toNNReal
      (toEmpiricalL2 x '' Set.image2 (· * ·) ℱ 𝒢)).toNat : ℝ) ≤
      ((Metric.coveringNumber ε₁.toNNReal (toEmpiricalL2 x '' ℱ)).toNat : ℝ) *
        ((Metric.coveringNumber ε₂.toNNReal (toEmpiricalL2 x '' 𝒢)).toNat : ℝ) := by
    exact_mod_cast ENat.toNat_le_of_le_natCast (hmul.trans_eq (by
      rw [Nat.cast_mul, ENat.natCast_toNat hN₁_ne, ENat.natCast_toNat hN₂_ne]))
  have hF_le := hcovF ε₁ hε₁_pos hε₁_le
  have hG_le := hcovG ε₂ hε₂_pos hε₂_le
  refine hcast.trans ((mul_le_mul hF_le hG_le (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hF_le)).trans_eq ?_)
  rw [show U₁ / ε₁ = 2 * ((U₁ * U₂) / ε) from by dsimp only [ε₁]; field_simp,
    show U₂ / ε₂ = 2 * ((U₁ * U₂) / ε) from by dsimp only [ε₂]; field_simp,
    Real.mul_rpow zero_le_two (by positivity), Real.mul_rpow zero_le_two (by positivity),
    Real.rpow_add zero_lt_two, Real.rpow_add (by positivity)]
  ring

/-! ### 3. Lipschitz Parametric Family Over a Cube -/

/-- Empirical $L^2$ covering bound for a Lipschitz parametric family `{φ u | u ∈ K}` over a
$d$-dimensional cube `K ⊆ ∏ m, [a m, a m + δ]`: for all `x : κ → α` and `ε > 0`,
`N(ε, toEmpiricalL2 x '' (φ '' K)) ≤ (1 + 2 * δ * L / ε) ^ d`. -/
theorem coveringNumber_empiricalL2_lipschitz_cube_le {α κ : Type*} [Fintype κ] (x : κ → α)
    {d : ℕ} {φ : (Fin d → ℝ) → α → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ u v a, |φ u a - φ v a| ≤ L * ‖u - v‖)
    {K : Set (Fin d → ℝ)} {a : Fin d → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hK : K ⊆ Set.pi Set.univ fun m ↦ Set.Icc (a m) (a m + δ))
    {ε : ℝ} (hε : 0 < ε) :
    ((Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' (φ '' K))).toNat : ℝ) ≤
      (1 + 2 * δ * L / ε) ^ d := by
  let k : ℕ := Nat.floor (δ * L / ε) + 1
  let pt : (Fin d → Fin k) → Fin d → ℝ := fun c m ↦ a m + ((c m : ℝ) + 1 / 2) * (ε / L)
  let C : Set (EmpiricalL2 x) := Set.range fun c : Fin d → Fin k ↦ toEmpiricalL2 x (φ (pt c))
  have hC_card : C.encard ≤ (k ^ d : ℕ) := by
    rw [show C = (fun c : Fin d → Fin k ↦ toEmpiricalL2 x (φ (pt c))) '' Set.univ by simp [C]]
    exact (Set.encard_image_le _ _).trans_eq (by simp [Fintype.card_fin])
  have hC_cov : Metric.IsCover (Real.toNNReal (ε / 2)) (toEmpiricalL2 x '' (φ '' K)) C := by
    rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    have hu_box := fun m ↦ hK hu m (Set.mem_univ m)
    let c : Fin d → Fin k := fun m ↦
      ⟨min (Nat.floor ((u m - a m) * L / ε)) (Nat.floor (δ * L / ε)),
        Nat.lt_succ_of_le (min_le_right _ _)⟩
    refine ⟨toEmpiricalL2 x (φ (pt c)), Set.mem_range_self c, ?_⟩
    change edist (toEmpiricalL2 x (φ u)) (toEmpiricalL2 x (φ (pt c))) ≤
      ((Real.toNNReal (ε / 2) : ℝ≥0) : ℝ≥0∞)
    rw [edist_le_coe_iff, dist_toEmpiricalL2, Real.coe_toNNReal _ (by positivity)]
    refine empiricalL2Dist_le_of_forall_abs_sub_le x (by positivity) fun i ↦
      (hLip u (pt c) (x i)).trans ?_
    rcases hL.eq_or_lt with rfl | hL_pos
    · simp only [zero_mul]; linarith
    calc L * ‖u - pt c‖
        ≤ L * (ε / L / 2) := mul_le_mul_of_nonneg_left
            ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ by
              have hc := abs_sub_grid_center_le (div_pos hε hL_pos) (hu_box m).1 (hu_box m).2
              have hdiv : ∀ z : ℝ, z / (ε / L) = z * L / ε := fun z ↦ by field_simp
              simp only [hdiv] at hc
              simpa [Real.norm_eq_abs, Pi.sub_apply, pt, c] using hc) hL_pos.le
      _ = ε / 2 := by field_simp
  have hcov_le : Metric.coveringNumber (Real.toNNReal ε) (toEmpiricalL2 x '' (φ '' K)) ≤
      (k ^ d : ℕ) := by
    rw [show Real.toNNReal ε = 2 * Real.toNNReal (ε / 2) from by
      apply NNReal.coe_injective; push_cast
      rw [Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ (by positivity)]; ring]
    exact (Metric.coveringNumber_two_mul_le_externalCoveringNumber _ _).trans
      (hC_cov.externalCoveringNumber_le_encard.trans hC_card)
  have hk_le : (k : ℝ) ≤ 1 + 2 * δ * L / ε := by
    have hfl := Nat.floor_le (div_nonneg (mul_nonneg hδ hL) hε.le)
    have htwo : δ * L / ε ≤ 2 * δ * L / ε :=
      div_le_div_of_nonneg_right (by linarith [mul_nonneg hδ hL]) hε.le
    dsimp only [k]; push_cast; linarith
  exact (show ((Metric.coveringNumber (Real.toNNReal ε)
      (toEmpiricalL2 x '' (φ '' K))).toNat : ℝ) ≤ (k : ℝ) ^ d from by
    exact_mod_cast ENat.toNat_le_of_le_natCast hcov_le).trans
    (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le d)

end ProbabilityTheory
