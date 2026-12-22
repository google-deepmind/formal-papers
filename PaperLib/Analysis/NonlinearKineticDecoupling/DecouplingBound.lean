module

public import PaperLib.Analysis.NonlinearKineticDecoupling.HypersurfaceGeometry

/-!
# Hypersurface Decoupling Inequality Framework

Under standard Lean axioms, decoupling inequality predicate
`MeasureTheory.HypersurfaceDecouplingBound`, discrete
Hölder $\ell^2 \to \ell^p$ upgrade, unconditional zero-family and single-tile base cases, and
sub-unit constant sharpness refutations, relocated from `CurvedHypersurface` so downstream
decoupling-engine modules can build on `HypersurfaceDecouplingBound` without circular imports.

## Main declarations

* `MeasureTheory.HypersurfaceDecouplingBound`,
* `MeasureTheory.hypersurfaceDecouplingBound_def`,
* `MeasureTheory.hypersurfaceDecouplingBound_iff`,
* `MeasureTheory.HypersurfaceDecouplingBound.mono_const`,
* `MeasureTheory.HypersurfaceDecouplingBound.toReal_le`,
* `MeasureTheory.rpow_two_sum_le_card_rpow_mul_lp_sum`,
* `MeasureTheory.ennreal_l2_sum_le_card_rpow_mul_lp_sum`,
* `MeasureTheory.eLpNorm_sum_lp_le_of_l2_bound`,
* `MeasureTheory.HypersurfaceDecouplingBound.lp_of_l2`,
* `MeasureTheory.isNonvanishingC2CurveOnUnitInterval_half_sq`,
* `MeasureTheory.eLpNorm_sum_zero_family_le`,
* `MeasureTheory.eLpNorm_sum_single_tile_le`,
* `MeasureTheory.eLpNorm_sum_single_tile_l2_le`,
* `MeasureTheory.eLpNorm_sum_single_tile_lp_le`,
* `MeasureTheory.exists_hypersurfaceDecouplingBound_fin2`,
* `MeasureTheory.not_hypersurfaceDecouplingBound_single_tile_of_lt_one`,
* `MeasureTheory.exists_not_hypersurfaceDecouplingBound_of_lt_one`,
* `MeasureTheory.exists_not_hypersurfaceDecouplingBound_fin2`.
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal SchwartzMap

/-! ### standard Lean axioms Decoupling Framework, Discrete Hölder Upgrade, Base Cases, and
Sharpness -/

section HypersurfaceDecouplingBase

/-- Quantitative $\ell^q(L^p)$ decoupling inequality
$\lVert \sum_{c \in \mathcal{T}} f_c \rVert_{L^p(\mathbb{R}^d)} \le C
\bigl(\sum_{c \in \mathcal{T}} \lVert f_c \rVert_{L^p(\mathbb{R}^d)}^q\bigr)^{1 / q}$
in extended nonnegative reals. -/
def HypersurfaceDecouplingBound {ι : Type*} {d : ℕ} (𝓣 : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (p q C : ℝ) : Prop :=
  eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) (ENNReal.ofReal p) volume ≤
    ENNReal.ofReal C *
      (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q) ^
        (1 / q)

/-- Definitional equality unfolding `HypersurfaceDecouplingBound`. -/
lemma hypersurfaceDecouplingBound_def {ι : Type*} {d : ℕ} (𝓣 : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (p q C : ℝ) :
    HypersurfaceDecouplingBound 𝓣 f p q C =
      (eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q) ^
            (1 / q)) := rfl

/-- Unfolding characterization of `HypersurfaceDecouplingBound`. -/
@[simp, grind =]
lemma hypersurfaceDecouplingBound_iff {ι : Type*} {d : ℕ} {𝓣 : Finset ι}
    {f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} {p q C : ℝ} :
    HypersurfaceDecouplingBound 𝓣 f p q C ↔
      eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal C *
          (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q) ^
            (1 / q) := Iff.rfl

/-- Monotonicity of `HypersurfaceDecouplingBound` in the decoupling constant $C$. -/
theorem HypersurfaceDecouplingBound.mono_const {ι : Type*} {d : ℕ} {𝓣 : Finset ι}
    {f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} {p q C₁ C₂ : ℝ}
    (hb : HypersurfaceDecouplingBound 𝓣 f p q C₁) (hC : C₁ ≤ C₂) :
    HypersurfaceDecouplingBound 𝓣 f p q C₂ :=
  hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hC) _)

/-- Real-valued `ENNReal.toReal` extraction for any `HypersurfaceDecouplingBound` on Schwartz
pieces. -/
theorem HypersurfaceDecouplingBound.toReal_le {ι : Type*} {d : ℕ} {𝓣 : Finset ι}
    {f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} {p q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C)
    (hb : HypersurfaceDecouplingBound 𝓣 f p q C) :
    (eLpNorm (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) (ENNReal.ofReal p) volume).toReal ≤
      C * (∑ c ∈ 𝓣, (eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
        (ENNReal.ofReal p) volume).toReal ^ q) ^ (1 / q) := by
  have hfin : ∀ c ∈ 𝓣,
      eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ := by
    intro c _
    by_cases hp : 0 < p
    · exact ((f c).memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' volume).eLpNorm_ne_top
    · rw [ENNReal.ofReal_of_nonpos (le_of_not_gt hp),
        eLpNorm_exponent_zero (f c).continuous.aestronglyMeasurable]
      exact ENNReal.zero_ne_top
  have hrhs : ENNReal.ofReal C *
      (∑ c ∈ 𝓣, eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q) ^
        (1 / q) =
      ENNReal.ofReal (C * (∑ c ∈ 𝓣, (eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ)
        (ENNReal.ofReal p) volume).toReal ^ q) ^ (1 / q)) := by
    rw [ENNReal.ofReal_mul hC, ← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q]
    congr 2
    exact Finset.sum_congr rfl fun c hc ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
        ENNReal.ofReal_toReal (hfin c hc)]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC (Real.rpow_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q) _)) (hrhs ▸ hb)

/-- Discrete Hölder comparison $\bigl(\sum_{c \in \mathcal{T}} a_c^2\bigr)^{1 / 2} \le
(\#\mathcal{T})^{1 / 2 - 1 / p} \bigl(\sum_{c \in \mathcal{T}} a_c^p\bigr)^{1 / p}$ for
nonnegative sequences and $p \ge 2$. -/
theorem rpow_two_sum_le_card_rpow_mul_lp_sum {α : Type*} (𝓣 : Finset α) {a : α → ℝ}
    (ha : ∀ c ∈ 𝓣, 0 ≤ a c) {p : ℝ} (hp : 2 ≤ p) :
    (∑ c ∈ 𝓣, a c ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p) * (∑ c ∈ 𝓣, a c ^ p) ^ (1 / p) := by
  rcases 𝓣.eq_empty_or_nonempty with rfl | h𝓣
  · rw [Finset.sum_empty, Finset.sum_empty, Real.zero_rpow (by positivity),
      Real.zero_rpow (by positivity), mul_zero]
  · rcases eq_or_lt_of_le hp with rfl | hp_gt
    · norm_num
    · have hcard_pos : (0 : ℝ) < (𝓣.card : ℝ) := Nat.cast_pos.mpr h𝓣.card_pos
      let r : ℝ := p / 2
      let q : ℝ := p / (p - 2)
      have hp0 : p ≠ 0 := by linarith
      have hp2 : p - 2 ≠ 0 := by linarith
      have hrq : r.HolderConjugate q := Real.holderConjugate_iff.mpr
        ⟨by dsimp [r]; linarith, by dsimp [r, q]; field_simp [hp0, hp2]; ring⟩
      have hhold := Real.inner_le_Lp_mul_Lq_of_nonneg 𝓣 hrq (f := fun c ↦ a c ^ (2 : ℝ))
        (g := fun _ ↦ (1 : ℝ)) (fun c hc ↦ Real.rpow_nonneg (ha c hc) 2) (fun _ _ ↦ zero_le_one)
      have hsum_r1 : ∑ c ∈ 𝓣, (a c ^ (2 : ℝ)) ^ r = ∑ c ∈ 𝓣, a c ^ p :=
        Finset.sum_congr rfl fun c hc ↦ by
          rw [← Real.rpow_mul (ha c hc)]; congr 1; dsimp [r]; ring
      have hsum_r2 : (∑ _ ∈ 𝓣, (1 : ℝ) ^ q) ^ (1 / q) = (𝓣.card : ℝ) ^ (1 - 2 / p) := by
        simp only [Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one]; congr 1
        dsimp [q]; field_simp [hp0, hp2]
      simp only [mul_one, hsum_r1, hsum_r2,
        show 1 / r = 2 / p by dsimp [r]; field_simp] at hhold
      have hpow := Real.rpow_le_rpow
        (Finset.sum_nonneg fun c hc ↦ Real.rpow_nonneg (ha c hc) 2)
        hhold (by positivity : (0 : ℝ) ≤ 1 / 2)
      rwa [Real.mul_rpow
          (Real.rpow_nonneg (Finset.sum_nonneg fun c hc ↦ Real.rpow_nonneg (ha c hc) p) _)
          (Real.rpow_nonneg hcard_pos.le _),
        ← Real.rpow_mul (Finset.sum_nonneg fun c hc ↦ Real.rpow_nonneg (ha c hc) p),
        ← Real.rpow_mul hcard_pos.le, show (2 / p) * (1 / 2) = 1 / p by ring,
        show (1 - 2 / p) * (1 / 2) = (1 : ℝ) / 2 - 1 / p by ring, mul_comm] at hpow

/-- Discrete Hölder comparison $\bigl(\sum_{c \in \mathcal{T}} A_c^2\bigr)^{1 / 2} \le
(\#\mathcal{T})^{1 / 2 - 1 / p} \bigl(\sum_{c \in \mathcal{T}} A_c^p\bigr)^{1 / p}$ for finite
terms in $\mathbb{R}_{\ge 0\infty}$ and $p \ge 2$. -/
theorem ennreal_l2_sum_le_card_rpow_mul_lp_sum {α : Type*} (𝓣 : Finset α) {A : α → ℝ≥0∞}
    (hfin : ∀ c ∈ 𝓣, A c ≠ ⊤) {p : ℝ} (hp : 2 ≤ p) :
    (∑ c ∈ 𝓣, A c ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≤
      ENNReal.ofReal ((𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) *
        (∑ c ∈ 𝓣, A c ^ p) ^ (1 / p) := by
  have hreal := rpow_two_sum_le_card_rpow_mul_lp_sum 𝓣
    (a := fun c ↦ (A c).toReal) (fun _ _ ↦ ENNReal.toReal_nonneg) hp
  have hpow_eq : ∀ q : ℝ, 0 < q → (∑ c ∈ 𝓣, A c ^ q) ^ (1 / q) =
      ENNReal.ofReal ((∑ c ∈ 𝓣, (A c).toReal ^ q) ^ (1 / q)) := fun q hq ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q) (by positivity),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg q]
    congr 1
    exact Finset.sum_congr rfl fun c hc ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq.le,
        ENNReal.ofReal_toReal (hfin c hc)]
  rw [hpow_eq 2 zero_lt_two, hpow_eq p (by linarith),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Any $\ell^2(L^p)$ decoupling inequality for Schwartz pieces upgrades unconditionally to an
$\ell^p(L^p)$ decoupling inequality with constant $C (\#\mathcal{T})^{1 / 2 - 1 / p}$ for
$p \ge 2$ and $C \ge 0$. -/
theorem eLpNorm_sum_lp_le_of_l2_bound {ι : Type*} {d : ℕ} (𝓣 : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p C : ℝ} (hp : 2 ≤ p) (hC : 0 ≤ C)
    (hl2 : HypersurfaceDecouplingBound 𝓣 f p 2 C) :
    HypersurfaceDecouplingBound 𝓣 f p p (C * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) := by
  have hfin : ∀ c ∈ 𝓣,
      eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ≠ ⊤ :=
    fun c _ ↦ ((f c).memLp (ENNReal.ofReal p)
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' volume).eLpNorm_ne_top
  rw [hypersurfaceDecouplingBound_iff] at hl2 ⊢
  rw [ENNReal.ofReal_mul hC, mul_assoc]
  exact hl2.trans (by gcongr; exact ennreal_l2_sum_le_card_rpow_mul_lp_sum 𝓣 hfin hp)

/-- Dot-notation discrete Hölder upgrade of an $\ell^2(L^p)$ `HypersurfaceDecouplingBound` to an
$\ell^p(L^p)$ bound for $p \ge 2$ and $C \ge 0$. -/
theorem HypersurfaceDecouplingBound.lp_of_l2 {ι : Type*} {d : ℕ} {𝓣 : Finset ι}
    {f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} {p C : ℝ}
    (hl2 : HypersurfaceDecouplingBound 𝓣 f p 2 C) (hp : 2 ≤ p) (hC : 0 ≤ C) :
    HypersurfaceDecouplingBound 𝓣 f p p (C * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
  eLpNorm_sum_lp_le_of_l2_bound 𝓣 f hp hC hl2

/-- The standard quadratic parabola $\eta(t) = \frac{1}{2} t^2$ is a nonvanishing $C^2$ curve on
$[-1, 1]$ with parameters $M = 1$ and $c_\eta = 1$. -/
theorem isNonvanishingC2CurveOnUnitInterval_half_sq :
    IsNonvanishingC2CurveOnUnitInterval (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) 1 1 := by
  have hsm : ContDiff ℝ 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) :=
    contDiff_const.mul (contDiff_fun_id.pow 2)
  have hd1 : deriv (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = id := by ext t; simp
  have hd2 : iteratedDeriv 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) = fun _ ↦ 1 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1]
    ext t; exact deriv_id t
  refine (isNonvanishingC2CurveOnUnitInterval_iff_of_contDiff hsm).mpr
    ⟨zero_le_one, zero_lt_one, fun t ht ↦ ?_⟩
  have habs : |t| ≤ 1 := abs_le.mpr ht
  refine ⟨?_, by rwa [hd1], by rw [hd2, abs_one], by rw [hd2, abs_one]⟩
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2), abs_pow, sq_abs]
  linarith [show t ^ 2 ≤ 1 by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg t) habs]

/-- Unconditional $\ell^q(L^p)$ decoupling inequality for an identically zero family of pieces. -/
theorem eLpNorm_sum_zero_family_le {ι : Type*} {d : ℕ} (𝓣 : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf : ∀ c ∈ 𝓣, f c = 0) (p q C : ℝ) :
    HypersurfaceDecouplingBound 𝓣 f p q C := by
  rw [hypersurfaceDecouplingBound_iff,
    Finset.sum_eq_zero fun c hc ↦ by simp [hf c hc], eLpNorm_zero]
  exact zero_le

/-- Unconditional $\ell^q(L^p)$ decoupling inequality for a family supported on a single active
tile $c_0 \in \mathcal{T}$ with any $q > 0$ and constant $C \ge 1$. -/
theorem eLpNorm_sum_single_tile_le {ι : Type*} {d : ℕ} (𝓣 : Finset ι) {c₀ : ι} (hc₀ : c₀ ∈ 𝓣)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf : ∀ c ∈ 𝓣, c ≠ c₀ → f c = 0) {p q C : ℝ}
    (hq : 0 < q) (hC : 1 ≤ C) : HypersurfaceDecouplingBound 𝓣 f p q C := by
  rw [hypersurfaceDecouplingBound_iff]
  have hsum : (∑ c ∈ 𝓣, (f c : EuclideanSpace ℝ (Fin d) → ℂ)) =
      (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ) :=
    Finset.sum_eq_single c₀ (fun c hc hne ↦ by simp [hf c hc hne]) (fun hnot ↦ absurd hc₀ hnot)
  have hrhs : ∑ c ∈ 𝓣,
        eLpNorm (f c : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q =
      eLpNorm (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ q :=
    Finset.sum_eq_single c₀
      (fun c hc hne ↦ by simp [hf c hc hne, ENNReal.zero_rpow_of_pos hq])
      (fun hnot ↦ absurd hc₀ hnot)
  rw [hsum, hrhs, ← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
  calc eLpNorm (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume =
        1 * eLpNorm (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume :=
        (one_mul _).symm
    _ ≤ ENNReal.ofReal C * eLpNorm (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume := by
        gcongr; exact ENNReal.one_le_ofReal.mpr hC

/-- Unconditional $\ell^2(L^p)$ decoupling inequality for a family supported on a single active
tile $c_0 \in \mathcal{T}$ with any constant $C \ge 1$. -/
theorem eLpNorm_sum_single_tile_l2_le {ι : Type*} {d : ℕ} (𝓣 : Finset ι) {c₀ : ι} (hc₀ : c₀ ∈ 𝓣)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf : ∀ c ∈ 𝓣, c ≠ c₀ → f c = 0) {p C : ℝ}
    (hC : 1 ≤ C) : HypersurfaceDecouplingBound 𝓣 f p 2 C :=
  eLpNorm_sum_single_tile_le 𝓣 hc₀ f hf zero_lt_two hC

/-- Unconditional $\ell^p(L^p)$ decoupling inequality for a family supported on a single active
tile $c_0 \in \mathcal{T}$ with any constant $C \ge 1$ and $p \ge 2$. -/
theorem eLpNorm_sum_single_tile_lp_le {ι : Type*} {d : ℕ} (𝓣 : Finset ι) {c₀ : ι} (hc₀ : c₀ ∈ 𝓣)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf : ∀ c ∈ 𝓣, c ≠ c₀ → f c = 0) {p C : ℝ}
    (hp : 2 ≤ p) (hC : 1 ≤ C) :
    HypersurfaceDecouplingBound 𝓣 f p p (C * (𝓣.card : ℝ) ^ ((1 : ℝ) / 2 - 1 / p)) :=
  (eLpNorm_sum_single_tile_l2_le 𝓣 hc₀ f hf hC).lp_of_l2 hp (zero_le_one.trans hC)

/-- Nonzero Schwartz wave-packet family witnessing `HypersurfaceDecouplingBound` on a single tile
in dimension $2$. -/
theorem exists_hypersurfaceDecouplingBound_fin2 :
    ∃ f : {f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) // f 0 ≠ 0},
      HypersurfaceDecouplingBound {0} f.val 2 2 1 := by
  obtain ⟨f, _⟩ := exists_isHypersurfaceDecouplingSupported_fin2
  exact ⟨f, eLpNorm_sum_single_tile_l2_le {0} (Finset.mem_singleton_self 0) f.val
    (fun c hc hne ↦ absurd (Finset.mem_singleton.mp hc) hne) le_rfl⟩

/-- Sub-unit constant sharpness: for every $p > 0$, $q > 0$, and $C < 1$, any nonzero Schwartz
piece on a singleton tile $\{c_0\}$ refutes `HypersurfaceDecouplingBound {c₀} f p q C`. -/
theorem not_hypersurfaceDecouplingBound_single_tile_of_lt_one {ι : Type*} {d : ℕ}
    (c₀ : ι) (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (hf₀ : f c₀ ≠ 0)
    {p q C : ℝ} (hp : 0 < p) (hq : 0 < q) (hC : C < 1) :
    ¬ HypersurfaceDecouplingBound {c₀} f p q C := by
  intro hb
  have hnorm : eLpNorm (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume = 0 := by
    by_cases hC0 : 0 ≤ C
    · have hreal := hb.toReal_le hq hC0
      rw [Finset.sum_singleton, Finset.sum_singleton, ← Real.rpow_mul ENNReal.toReal_nonneg,
        mul_one_div_cancel hq.ne', Real.rpow_one] at hreal
      have hzero : (eLpNorm (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ)
          (ENNReal.ofReal p) volume).toReal = 0 :=
        le_antisymm (by nlinarith [ENNReal.toReal_nonneg (a :=
          eLpNorm (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume)])
          ENNReal.toReal_nonneg
      exact ((ENNReal.toReal_eq_zero_iff _).mp hzero).resolve_right
        (((f c₀).memLp (ENNReal.ofReal p) (ENNReal.ofReal_pos.mpr hp).ne' volume).eLpNorm_ne_top)
    · rw [hypersurfaceDecouplingBound_iff, Finset.sum_singleton,
        ENNReal.ofReal_of_nonpos (le_of_not_ge hC0), zero_mul] at hb
      exact nonpos_iff_eq_zero.mp hb
  have hae : (f c₀ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 :=
    (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr hp).ne').mp hnorm
  exact hf₀ (DFunLike.coe_injective (Measure.eq_of_ae_eq hae (f c₀).continuous continuous_zero))

/-- For every $p > 0$, $q > 0$, and sub-unit constant $C < 1$, there exists a Schwartz family on
$\mathbb{R}^2$ refuting `HypersurfaceDecouplingBound {0} f p q C`. -/
theorem exists_not_hypersurfaceDecouplingBound_of_lt_one {p q C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hC : C < 1) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      ¬ HypersurfaceDecouplingBound {0} f p q C := by
  obtain ⟨⟨f, hf0⟩, _⟩ := exists_isHypersurfaceDecouplingSupported_fin2
  exact ⟨f, not_hypersurfaceDecouplingBound_single_tile_of_lt_one 0 f hf0 hp hq hC⟩

/-- Nonzero Schwartz piece refuting `HypersurfaceDecouplingBound` for the positive sub-unit
constant $C = 1 / 2 < 1$. -/
theorem exists_not_hypersurfaceDecouplingBound_fin2 :
    ∃ f : EuclideanSpace ℝ (Fin 2) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      ¬ HypersurfaceDecouplingBound {0} f 2 2 (1 / 2) :=
  exists_not_hypersurfaceDecouplingBound_of_lt_one zero_lt_two zero_lt_two (by norm_num)

end HypersurfaceDecouplingBase

end MeasureTheory
