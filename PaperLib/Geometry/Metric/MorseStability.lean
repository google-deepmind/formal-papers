module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import TauCeti.Topology.MetricSpace.Length

import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic

/-!
# Morse Stability of Quasi-Geodesics in Gromov Hyperbolic Spaces

Continuous and discrete quasi-geodesics, tame Lipschitz piecewise-geodesic extensions, Gromov's
dyadic deviation and exponential detour bounds, two-sided Morse stability of discrete and
continuous quasi-geodesics in Gromov $\delta$-hyperbolic spaces, uniform quasi-convexity and
bounded-step chains for quasi-isometrically embedded group orbits, and concrete witnesses on
$\mathbb{R}$ and `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Metric.IsQuasiGeodesic`, `Metric.isQuasiGeodesic_iff_isQuasiIsometricEmbedding`,
  `Metric.IsDiscreteQuasiGeodesic`, `Metric.IsDiscreteQuasiGeodesic.exists_tame_extension`.
- `Metric.IsGromovHyperbolicWith.dyadic_deviation`,
  `Metric.IsGromovHyperbolicWith.exponential_detour_discrete`,
  `Metric.IsGromovHyperbolicWith.exponential_detour_lipschitzOn`.
- `Metric.IsGromovHyperbolicWith.morse_stability_discrete`,
  `Metric.IsGromovHyperbolic.morse_stability_discrete`,
  `Metric.IsGromovHyperbolicWith.morse_stability_continuous`,
  `Metric.IsGromovHyperbolic.morse_stability_continuous`.
- `Metric.IsQuasiConvex`, `Metric.IsGromovHyperbolicWith.morse_orbit_quasiConvex`,
  `Metric.IsGromovHyperbolic.morse_orbit_quasiConvex`.
- `Metric.morse_stability_real`, `Metric.not_morse_stability_euclideanSpace_fin_two`.
-/

@[expose] public section

namespace Metric

open Set TauCeti

private lemma exists_lt_of_zero_of_not {P : ℕ → Prop} (N : ℕ) (h0 : P 0) (hN : ¬ P N) :
    ∃ i < N, P i ∧ ¬ P (i + 1) := by
  by_contra! hall
  exact hN <| (Nat.rec (motive := fun i ↦ i ≤ N → P i) (fun _ ↦ h0)
    (fun i ih hi ↦ hall i (Nat.lt_of_succ_le hi) (ih (Nat.le_of_succ_le hi))) N) le_rfl

private lemma exists_pow_two_sandwich :
    ∀ {m : ℕ}, 1 ≤ m → ∃ k : ℕ, m ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * m
  | 0, hm => by omega
  | 1, _ => ⟨0, le_rfl, by omega⟩
  | m + 2, _ => by
    obtain ⟨k, hk₁, hk₂⟩ := exists_pow_two_sandwich (m := m + 1) (by omega)
    by_cases hle : m + 2 ≤ 2 ^ k; · exact ⟨k, hle, by omega⟩
    have heq : 2 ^ k = m + 1 := by omega
    exact ⟨k + 1, by rw [Nat.pow_succ, heq]; omega, by rw [Nat.pow_succ, heq]; omega⟩

private lemma le_mul_of_inv_mul_le {K x y : ℝ} (hK : 0 < K) (h : K⁻¹ * x ≤ y) : x ≤ K * y := by
  have := mul_le_mul_of_nonneg_left h hK.le; rwa [mul_inv_cancel_left₀ hK.ne'] at this

/-! ### Continuous and Discrete Quasi-Geodesics -/

section QuasiGeodesics

variable {X : Type*} [PseudoMetricSpace X]

/-- A curve $\gamma : \mathbb{R} \to X$ is a *$(K, C)$-quasi-geodesic* on $[a, b]$ if $a \le b$,
$1 \le K$, $0 \le C$, and
$K^{-1} |s - t| - C \le \mathrm{dist}(\gamma(s), \gamma(t)) \le K |s - t| + C$ on $[a, b]$. -/
def IsQuasiGeodesic (K C : ℝ) (γ : ℝ → X) (a b : ℝ) : Prop :=
  a ≤ b ∧ 1 ≤ K ∧ 0 ≤ C ∧ ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
    K⁻¹ * |s - t| - C ≤ dist (γ s) (γ t) ∧ dist (γ s) (γ t) ≤ K * |s - t| + C

@[simp, grind =]
theorem isQuasiGeodesic_iff {K C : ℝ} {γ : ℝ → X} {a b : ℝ} :
    IsQuasiGeodesic K C γ a b ↔ a ≤ b ∧ 1 ≤ K ∧ 0 ≤ C ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        K⁻¹ * |s - t| - C ≤ dist (γ s) (γ t) ∧
          dist (γ s) (γ t) ≤ K * |s - t| + C := Iff.rfl

variable {K C a b : ℝ} {γ : ℝ → X}

/-- Pointwise lower distance bound of a $(K, C)$-quasi-geodesic. -/
theorem IsQuasiGeodesic.le_dist (h : IsQuasiGeodesic K C γ a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : K⁻¹ * |s - t| - C ≤ dist (γ s) (γ t) :=
  (h.2.2.2 s hs t ht).1

/-- Pointwise upper distance bound of a $(K, C)$-quasi-geodesic. -/
theorem IsQuasiGeodesic.dist_le (h : IsQuasiGeodesic K C γ a b) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) : dist (γ s) (γ t) ≤ K * |s - t| + C :=
  (h.2.2.2 s hs t ht).2

/-- Monotonicity of `Metric.IsQuasiGeodesic` in both constants $K$ and $C$. -/
theorem IsQuasiGeodesic.mono {K' C' : ℝ} (h : IsQuasiGeodesic K C γ a b)
    (hK : K ≤ K') (hC : C ≤ C') : IsQuasiGeodesic K' C' γ a b :=
  ⟨h.1, h.2.1.trans hK, h.2.2.1.trans hC, fun s hs t ht ↦ ⟨by
      have := mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le h.2.1) hK)
        (abs_nonneg (s - t))
      linarith [h.le_dist hs ht],
    by linarith [h.dist_le hs ht, mul_le_mul_of_nonneg_right hK (abs_nonneg (s - t))]⟩⟩

/-- Equivalence between `Metric.IsQuasiGeodesic K C γ a b` and `a ≤ b` together with
`Metric.IsQuasiIsometricEmbedding K C ((Set.Icc a b).domRestrict γ)`. -/
theorem isQuasiGeodesic_iff_isQuasiIsometricEmbedding :
    IsQuasiGeodesic K C γ a b ↔
      a ≤ b ∧ IsQuasiIsometricEmbedding K C ((Icc a b).domRestrict γ) := by
  rw [isQuasiGeodesic_iff, isQuasiIsometricEmbedding_iff]
  exact ⟨fun ⟨hab, hK, hC, h⟩ ↦ ⟨hab, hK, hC, fun s t ↦ by
      simpa only [domRestrict_apply, Subtype.dist_eq, Real.dist_eq] using h s.val s.property t.val
          t.property⟩,
    fun ⟨hab, hK, hC, h⟩ ↦ ⟨hab, hK, hC, fun s hs t ht ↦ by
      simpa only [domRestrict_apply, Subtype.dist_eq, Real.dist_eq] using
        h ⟨s, hs⟩ ⟨t, ht⟩⟩⟩

/-- A sequence $f : \mathbb{N} \to X$ is a *discrete $(K, C)$-quasi-geodesic* on $\{0, \dots, N\}$
if $1 \le K$, $0 \le C$, and
$K^{-1} |i - j| - C \le \mathrm{dist}(f(i), f(j)) \le K |i - j| + C$ for $i, j \le N$. -/
def IsDiscreteQuasiGeodesic (K C : ℝ) (N : ℕ) (f : ℕ → X) : Prop :=
  1 ≤ K ∧ 0 ≤ C ∧ ∀ i ≤ N, ∀ j ≤ N,
    K⁻¹ * |(i : ℝ) - (j : ℝ)| - C ≤ dist (f i) (f j) ∧
      dist (f i) (f j) ≤ K * |(i : ℝ) - (j : ℝ)| + C

@[simp, grind =]
theorem isDiscreteQuasiGeodesic_iff {K C : ℝ} {N : ℕ} {f : ℕ → X} :
    IsDiscreteQuasiGeodesic K C N f ↔ 1 ≤ K ∧ 0 ≤ C ∧ ∀ i ≤ N, ∀ j ≤ N,
      K⁻¹ * |(i : ℝ) - (j : ℝ)| - C ≤ dist (f i) (f j) ∧
        dist (f i) (f j) ≤ K * |(i : ℝ) - (j : ℝ)| + C := Iff.rfl

variable {N : ℕ} {f : ℕ → X}

/-- Pointwise lower distance bound of a discrete $(K, C)$-quasi-geodesic. -/
theorem IsDiscreteQuasiGeodesic.le_dist (h : IsDiscreteQuasiGeodesic K C N f) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) : K⁻¹ * |(i : ℝ) - (j : ℝ)| - C ≤ dist (f i) (f j) :=
  (h.2.2 i hi j hj).1

/-- Pointwise upper distance bound of a discrete $(K, C)$-quasi-geodesic. -/
theorem IsDiscreteQuasiGeodesic.dist_le (h : IsDiscreteQuasiGeodesic K C N f) {i j : ℕ}
    (hi : i ≤ N) (hj : j ≤ N) : dist (f i) (f j) ≤ K * |(i : ℝ) - (j : ℝ)| + C :=
  (h.2.2 i hi j hj).2

/-- Consecutive-step bound $\mathrm{dist}(f(i), f(i + 1)) \le K + C$. -/
theorem IsDiscreteQuasiGeodesic.dist_step_le (h : IsDiscreteQuasiGeodesic K C N f) {i : ℕ}
    (hi : i < N) : dist (f i) (f (i + 1)) ≤ K + C := by
  have h1 := h.dist_le hi.le hi
  rw [show |(i : ℝ) - ((i + 1 : ℕ) : ℝ)| = 1 by
    push_cast; rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, abs_neg, abs_one], mul_one] at h1
  exact h1

/-- Monotonicity of `Metric.IsDiscreteQuasiGeodesic` in both constants $K$ and $C$. -/
theorem IsDiscreteQuasiGeodesic.mono {K' C' : ℝ} (h : IsDiscreteQuasiGeodesic K C N f)
    (hK : K ≤ K') (hC : C ≤ C') : IsDiscreteQuasiGeodesic K' C' N f :=
  ⟨h.1.trans hK, h.2.1.trans hC, fun i hi j hj ↦ ⟨by
      have := mul_le_mul_of_nonneg_right (inv_anti₀ (zero_lt_one.trans_le h.1) hK)
        (abs_nonneg ((i : ℝ) - (j : ℝ)))
      linarith [h.le_dist hi hj],
    by linarith [h.dist_le hi hj,
      mul_le_mul_of_nonneg_right hK (abs_nonneg ((i : ℝ) - (j : ℝ)))]⟩⟩

/-- Every discrete $(K, C)$-quasi-geodesic $f : \{0, \dots, N\} \to X$ in a geodesic space extends
to a $(K + C)$-Lipschitz (hence continuous and rectifiable) piecewise-geodesic
$(K, 3K + 3C)$-quasi-geodesic $\gamma : \mathbb{R} \to X$ on $[0, N]$ agreeing with $f$ on
$\{0, \dots, N\}$ and staying within distance $K + C$ of $\{f(0), \dots, f(N)\}$. -/
theorem IsDiscreteQuasiGeodesic.exists_tame_extension [IsGeodesicSpace X]
    (hf : IsDiscreteQuasiGeodesic K C N f) :
    ∃ γ : ℝ → X, (∀ i ≤ N, γ (i : ℝ) = f i) ∧
      LipschitzOnWith ⟨K + C, by linarith [hf.1, hf.2.1]⟩ γ (Icc 0 (N : ℝ)) ∧
      eVariationOn γ (Icc 0 (N : ℝ)) ≤ ENNReal.ofReal ((K + C) * (N : ℝ)) ∧
      IsQuasiGeodesic K (3 * K + 3 * C) γ 0 (N : ℝ) ∧
      ∀ t ∈ Icc (0 : ℝ) (N : ℝ), ∃ i ≤ N, dist (γ t) (f i) ≤ K + C := by
  classical
  have hK := hf.1; have hC := hf.2.1; have hKC : 0 ≤ K + C := by linarith
  choose σ hσ using fun i : ℕ ↦ IsGeodesicSpace.exists_isGeodesicSegment (f i) (f (i + 1))
  let γ : ℝ → X := fun t ↦ if ⌊t⌋₊ < N then σ ⌊t⌋₊ (t - (⌊t⌋₊ : ℝ)) else f N
  let I : Set ℝ := Icc (0 : ℝ) (N : ℝ)
  have hγ_nat : ∀ i ≤ N, γ (i : ℝ) = f i := fun i hi ↦ by
    by_cases hiN : i < N
    · simp only [γ, Nat.floor_natCast, hiN, ↓reduceIte, sub_self, (hσ i).source]
    · obtain rfl : i = N := by omega
      simp [γ]
  have hseg : ∀ i < N, ∀ t ∈ Icc (i : ℝ) ((i : ℝ) + 1), γ t = σ i (t - (i : ℝ)) :=
    fun i hi t ht ↦ by
    by_cases htop : t = (i : ℝ) + 1
    · rw [htop, add_sub_cancel_left, (hσ i).target, ← Nat.cast_add_one, hγ_nat (i + 1) hi]
    have hfl := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans ht.1)).mpr
      ⟨ht.1, lt_of_le_of_ne ht.2 htop⟩
    simp only [γ, hfl, hi, ↓reduceIte]
  have hseg_lip : ∀ i < N, ∀ s ∈ Icc (i : ℝ) ((i : ℝ) + 1), ∀ t ∈ Icc (i : ℝ) ((i : ℝ) + 1),
      dist (γ s) (γ t) ≤ (K + C) * |s - t| := fun i hi s hs t ht ↦ by
    rw [hseg i hi s hs, hseg i hi t ht, (hσ i).dist_eq _ ⟨by linarith [hs.1], by linarith [hs.2]⟩ _
      ⟨by linarith [ht.1], by linarith [ht.2]⟩, sub_sub_sub_cancel_right, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf.dist_step_le hi) (abs_nonneg _)
  have hind : ∀ d : ℕ, ∀ {s t : ℝ}, s ∈ I → t ∈ I → s ≤ t → ⌊t⌋₊ - ⌊s⌋₊ ≤ d →
      dist (γ s) (γ t) ≤ (K + C) * (t - s) := fun d ↦ by
    induction d with
    | zero =>
      intro s t hs ht hst hd; rcases hst.eq_or_lt with rfl | hlt; · simp
      have hfs : ⌊s⌋₊ < N := Nat.cast_lt.mp ((Nat.floor_le hs.1).trans_lt (hlt.trans_le ht.2))
      have hfeq : ⌊t⌋₊ = ⌊s⌋₊ := by have := Nat.floor_mono hst; omega
      have h := hseg_lip ⌊s⌋₊ hfs s ⟨Nat.floor_le hs.1, (Nat.lt_floor_add_one s).le⟩ t
        ⟨(Nat.floor_le hs.1).trans hst, hfeq ▸ (Nat.lt_floor_add_one t).le⟩
      rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h
    | succ d ih =>
      intro s t hs ht hst hd; by_cases hle : ⌊t⌋₊ - ⌊s⌋₊ ≤ d; · exact ih hs ht hst hle
      have hflt : ⌊s⌋₊ < ⌊t⌋₊ := by omega
      have hfs : ⌊s⌋₊ < N := lt_of_lt_of_le hflt (Nat.floor_le_of_le ht.2)
      have hsm : s ≤ (⌊s⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one s).le
      have h1 := hseg_lip ⌊s⌋₊ hfs s ⟨Nat.floor_le hs.1, hsm⟩ ((⌊s⌋₊ : ℝ) + 1) ⟨by linarith, le_rfl⟩
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsm)] at h1
      have hmn : ((⌊s⌋₊ + 1 : ℕ) : ℝ) = (⌊s⌋₊ : ℝ) + 1 := by push_cast; rfl
      have h2 := ih ⟨by positivity, hmn ▸ Nat.cast_le.mpr hfs⟩ ht
        (hmn ▸ (Nat.cast_le.mpr hflt).trans (Nat.floor_le ht.1))
        (by rw [← hmn, Nat.floor_natCast]; omega)
      linarith [dist_triangle (γ s) (γ ((⌊s⌋₊ : ℝ) + 1)) (γ t)]
  let M : NNReal := ⟨K + C, hKC⟩
  have hlip : LipschitzOnWith M γ I := LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
    change dist (γ s) (γ t) ≤ (K + C) * dist s t; rw [Real.dist_eq]
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]; exact hind _ hs ht hst le_rfl
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hind _ ht hs hts le_rfl
  have hvar : eVariationOn γ I ≤ ENNReal.ofReal ((K + C) * (N : ℝ)) := by
    have h := hlip.comp_eVariationOn_le (mapsTo_id I)
    rw [Function.comp_id, eVariationOn_id_Icc, sub_zero] at h
    rwa [ENNReal.ofReal_mul hKC, ENNReal.ofReal_eq_coe_nnreal hKC]
  have hnear : ∀ t ∈ I, ∃ i ≤ N,
      0 ≤ t - (i : ℝ) ∧ t - (i : ℝ) ≤ 1 ∧ dist (γ t) (f i) ≤ K + C := fun t ht ↦ by
    have hi : ⌊t⌋₊ ≤ N := Nat.floor_le_of_le ht.2
    refine ⟨⌊t⌋₊, hi, sub_nonneg.mpr (Nat.floor_le ht.1), by linarith [Nat.lt_floor_add_one t], ?_⟩
    rw [← hγ_nat ⌊t⌋₊ hi, dist_comm]
    nlinarith [hind _ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr hi⟩ ht (Nat.floor_le ht.1) le_rfl,
      Nat.lt_floor_add_one t]
  refine ⟨γ, hγ_nat, hlip, hvar, ⟨Nat.cast_nonneg N, hK, by linarith, fun s hs t ht ↦ ?_⟩,
    fun t ht ↦ let ⟨i, hiN, _, _, hd⟩ := hnear t ht; ⟨i, hiN, hd⟩⟩
  obtain ⟨i, hiN, hsi0, hsi1, hdsi⟩ := hnear s hs; obtain ⟨j, hjN, htj0, htj1, hdtj⟩ := hnear t ht
  have hdiff : |(s - t) - ((i : ℝ) - (j : ℝ))| ≤ 1 := by
    rw [show (s - t) - ((i : ℝ) - (j : ℝ)) = (s - (i : ℝ)) - (t - (j : ℝ)) by ring, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hlo := (abs_sub_abs_le_abs_sub (s - t) ((i : ℝ) - (j : ℝ))).trans hdiff
  have hdiff' : |((i : ℝ) - (j : ℝ)) - (s - t)| ≤ 1 := by rwa [abs_sub_comm]
  have hhi := (abs_sub_abs_le_abs_sub ((i : ℝ) - (j : ℝ)) (s - t)).trans hdiff'
  have h1 := dist_triangle4 (f i) (γ s) (γ t) (f j); rw [dist_comm (f i) (γ s)] at h1
  have h2 := dist_triangle4 (γ s) (f i) (f j) (γ t); rw [dist_comm (f j) (γ t)] at h2
  have hlo' := mul_le_mul_of_nonneg_left (by linarith : |s - t| - 1 ≤ |(i : ℝ) - (j : ℝ)|)
    (inv_nonneg.mpr (by linarith : 0 ≤ K))
  have hhi' := mul_le_mul_of_nonneg_left (by linarith : |(i : ℝ) - (j : ℝ)| ≤ |s - t| + 1)
    (by linarith : 0 ≤ K)
  exact ⟨by linarith [hf.le_dist hiN hjN, (inv_le_one_of_one_le₀ hK).trans hK],
    by linarith [hf.dist_le hiN hjN]⟩

end QuasiGeodesics

/-! ### Dyadic Deviation and Exponential Detour Bounds -/

section ExponentialDetour

variable {δ : ℝ} {X : Type*} [PseudoMetricSpace X]

/-- **Dyadic Deviation Lemma**: in a $\delta$-hyperbolic geodesic space, for any chain
$z_0, \dots, z_N$ with $N \le 2^k$ and step size $\le L$ ($0 \le L$), every point on any geodesic
segment from $z_0$ to $z_N$ lies within distance $4 k \delta + L / 2$ of $\{z_0, \dots, z_N\}$. -/
theorem IsGromovHyperbolicWith.dyadic_deviation [IsGeodesicSpace X]
    (hX : IsGromovHyperbolicWith δ X) :
    ∀ (k N : ℕ), N ≤ 2 ^ k → ∀ {L : ℝ}, 0 ≤ L → ∀ (z : ℕ → X),
      (∀ i < N, dist (z i) (z (i + 1)) ≤ L) →
      ∀ (γ : ℝ → X), IsGeodesicSegment γ (z 0) (z N) →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ i ≤ N, dist (γ t) (z i) ≤ 4 * (k : ℝ) * δ + L / 2 := by
  have hrips : IsRipsHyperbolic X (4 * δ) :=
    (isDeltaHyperbolic_iff.mpr (isGromovHyperbolicWith_iff.mp hX)).isThinHyperbolic.isRipsHyperbolic
  have hδ := hX.nonneg
  intro k; induction k with
  | zero =>
    intro N hN L hL z hstep γ hγ t ht; rw [pow_zero] at hN
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hN with rfl | rfl
    · have hd := hγ.dist_source_apply ht; rw [dist_self, mul_zero, dist_comm] at hd
      exact ⟨0, le_rfl, by simp [hd]; linarith⟩
    · rcases le_total t (1 / 2) with ht12 | ht12
      · exact ⟨0, Nat.zero_le 1, by
          rw [dist_comm, hγ.dist_source_apply ht]
          simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
          nlinarith [hstep 0 Nat.zero_lt_one, ht.1]⟩
      · exact ⟨1, le_rfl, by
          rw [hγ.dist_apply_target ht]
          simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add]
          nlinarith [hstep 0 Nat.zero_lt_one, ht.2]⟩
  | succ k ih =>
    intro N hN L hL z hstep γ hγ t ht
    by_cases hle : N ≤ 2 ^ k
    · obtain ⟨i, hiN, hdi⟩ := ih N hle hL z hstep γ hγ t ht
      exact ⟨i, hiN, hdi.trans (by push_cast; linarith)⟩
    let m : ℕ := 2 ^ k; have hm_lt : m < N := lt_of_not_ge hle
    have hNm : N - m ≤ 2 ^ k := by rw [Nat.pow_succ] at hN; omega
    obtain ⟨γ₁, hγ₁⟩ := IsGeodesicSpace.exists_isGeodesicSegment (z 0) (z m)
    obtain ⟨γ₂, hγ₂⟩ := IsGeodesicSpace.exists_isGeodesicSegment (z m) (z N)
    obtain ⟨q, ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩, hq⟩ :=
      (hrips.2 (z 0) (z m) (z N) γ₁ γ₂ γ hγ₁ hγ₂ hγ).2.2.2 t ht
    · obtain ⟨i, him, hdi⟩ :=
        ih m le_rfl hL z (fun j hj ↦ hstep j (hj.trans hm_lt)) γ₁ hγ₁ s hs
      exact ⟨i, him.trans hm_lt.le,
        by have := dist_triangle (γ t) (γ₁ s) (z i); push_cast; linarith⟩
    · obtain ⟨j, hjNm, hdj⟩ := ih (N - m) hNm hL (fun r ↦ z (m + r))
        (fun r hr ↦ by simpa only [Nat.add_assoc] using hstep (m + r) (by omega))
        γ₂ (by simpa only [Nat.add_zero, Nat.add_sub_of_le hm_lt.le] using hγ₂) s hs
      exact ⟨m + j, by omega,
        by have := dist_triangle (γ t) (γ₂ s) (z (m + j)); push_cast; linarith⟩

/-- **Discrete Exponential Deviation of Detours (Gromov's Logarithm Lemma)**: in a
$\delta$-hyperbolic geodesic space with $\delta > 0$, if a chain $z_0, \dots, z_N$ ($N \ge 1$,
step $\le L$) avoids the open $R$-ball around $\gamma(t)$ on a geodesic $[z_0, z_N]$, then
$2^{(R - 4\delta - L/2) / (4\delta)} \le N$. -/
theorem IsGromovHyperbolicWith.exponential_detour_discrete [IsGeodesicSpace X]
    (hX : IsGromovHyperbolicWith δ X) (hδ : 0 < δ) {N : ℕ} (hN : 1 ≤ N)
    {L R t : ℝ} (hL : 0 ≤ L) {z : ℕ → X} (hstep : ∀ i < N, dist (z i) (z (i + 1)) ≤ L)
    {γ : ℝ → X} (hγ : IsGeodesicSegment γ (z 0) (z N)) (ht : t ∈ Icc (0 : ℝ) 1)
    (hdetour : ∀ i ≤ N, R ≤ dist (γ t) (z i)) :
    (2 : ℝ) ^ ((R - 4 * δ - L / 2) / (4 * δ)) ≤ (N : ℝ) := by
  obtain ⟨k, hNk, hk2N⟩ := exists_pow_two_sandwich hN
  obtain ⟨i, hiN, hdi⟩ := hX.dyadic_deviation k N hNk hL z hstep γ hγ t ht
  have hexp : (R - 4 * δ - L / 2) / (4 * δ) ≤ (k : ℝ) - 1 :=
    (div_le_iff₀ (by positivity : 0 < 4 * δ)).mpr (by linarith [hdetour i hiN])
  have hcast : (2 : ℝ) ^ k ≤ 2 * (N : ℝ) := by exact_mod_cast hk2N
  have hpow := (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp).trans_eq
    (by rw [Real.rpow_sub zero_lt_two, Real.rpow_natCast, Real.rpow_one])
  linarith

/-- **Continuous Exponential Deviation of Detours (Gromov's Logarithm Lemma for Lipschitz
Curves)**: in a $\delta$-hyperbolic geodesic space with $\delta > 0$, if an $M$-Lipschitz curve
$\alpha$ on $[a, b]$ ($a \le b$) avoids the open $R$-ball around $\gamma(t)$ on a geodesic
$[\alpha(a), \alpha(b)]$, then $2^{(R - 4\delta - 1/2) / (4\delta)} - 1 \le M (b - a)$. -/
theorem IsGromovHyperbolicWith.exponential_detour_lipschitzOn [IsGeodesicSpace X]
    (hX : IsGromovHyperbolicWith δ X) (hδ : 0 < δ) {M : NNReal} {α γ : ℝ → X} {a b t R : ℝ}
    (hab : a ≤ b) (hα : LipschitzOnWith M α (Icc a b)) (hγ : IsGeodesicSegment γ (α a) (α b))
    (ht : t ∈ Icc (0 : ℝ) 1) (hdetour : ∀ s ∈ Icc a b, R ≤ dist (γ t) (α s)) :
    (2 : ℝ) ^ ((R - 4 * δ - 1 / 2) / (4 * δ)) - 1 ≤ (M : ℝ) * (b - a) := by
  let L : ℝ := (M : ℝ) * (b - a); have hL_nn : 0 ≤ L := mul_nonneg M.coe_nonneg (sub_nonneg.mpr hab)
  let N : ℕ := ⌊L⌋₊ + 1; have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let h : ℝ := (b - a) / (N : ℝ); have hh_nn : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hN_pos.le
  let ts : ℕ → ℝ := fun i ↦ a + (i : ℝ) * h
  have hts_mem : ∀ i ≤ N, ts i ∈ Icc a b := fun i hi ↦ by
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hh_nn
    rw [mul_div_cancel₀ _ hN_pos.ne'] at h1
    exact ⟨by linarith [mul_nonneg (Nat.cast_nonneg i) hh_nn], by linarith⟩
  have hstep : ∀ i < N, dist (α (ts i)) (α (ts (i + 1))) ≤ 1 := fun i hi ↦ by
    have hd := hα.dist_le_mul (ts i) (hts_mem i hi.le) (ts (i + 1)) (hts_mem (i + 1) hi)
    have hts_d : dist (ts i) (ts (i + 1)) = h := by
      rw [Real.dist_eq]; simp only [ts, Nat.cast_add, Nat.cast_one]
      rw [show a + (i : ℝ) * h - (a + ((i : ℝ) + 1) * h) = -h by ring, abs_neg, abs_of_nonneg hh_nn]
    rw [hts_d] at hd
    have hMh : (M : ℝ) * h = L / (N : ℝ) := by simp only [L, h]; ring
    have hLN : L ≤ (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one L).le
    linarith [(div_le_one hN_pos).mpr hLN]
  have hdisc := hX.exponential_detour_discrete hδ (Nat.succ_le_succ (Nat.zero_le _)) zero_le_one
    hstep (by rwa [show ts 0 = a by simp [ts], show ts N = b by
      simp only [ts, h]; rw [mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel]]) ht
    (fun i hi ↦ hdetour (ts i) (hts_mem i hi))
  have hN_le : (N : ℝ) ≤ L + 1 := by
    simp only [N, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le hL_nn]
  linarith

end ExponentialDetour

/-! ### The Morse Lemma (Discrete and Continuous Stability of Quasi-Geodesics) -/

section MorseLemma

variable {δ : ℝ} {X : Type*} [PseudoMetricSpace X]

private lemma geodesicSegment_discretize {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) :
    ∃ (N : ℕ) (α : ℕ → X), 1 ≤ N ∧ α 0 = x ∧ α N = y ∧
      (∀ u ≤ N, ∃ t ∈ Icc (0 : ℝ) 1, α u = γ t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ u ≤ N, dist (γ t) (α u) ≤ 1) ∧
      (∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ N → |(j : ℝ) - (i : ℝ) - dist (α i) (α j)| ≤ 1) := by
  let N : ℕ := max 1 ⌈dist x y⌉₊; have hN1 : 1 ≤ N := le_max_left 1 _
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hN1)
  have hd_le_N : dist x y ≤ (N : ℝ) :=
    (Nat.le_ceil (dist x y)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hN_le_d1 : (N : ℝ) ≤ dist x y + 1 := by
    rcases le_total (1 : ℕ) ⌈dist x y⌉₊ with hle | hle
    · rw [show N = ⌈dist x y⌉₊ from max_eq_right hle]; exact (Nat.ceil_lt_add_one dist_nonneg).le
    · rw [show N = 1 from max_eq_left hle, Nat.cast_one]; linarith [dist_nonneg (x := x) (y := y)]
  let α : ℕ → X := fun u ↦ γ ((u : ℝ) / (N : ℝ))
  have hα_mem : ∀ u ≤ N, (u : ℝ) / (N : ℝ) ∈ Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨div_nonneg (Nat.cast_nonneg u) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hu)⟩
  refine ⟨N, α, hN1, by simp [α, hγ.source], by simp [α, div_self hN_pos.ne', hγ.target],
    fun u hu ↦ ⟨(u : ℝ) / (N : ℝ), hα_mem u hu, rfl⟩, fun t ht ↦ ?_, fun i j hij hjN ↦ ?_⟩
  · let u : ℕ := ⌊t * (N : ℝ)⌋₊; have huN : u ≤ N := Nat.floor_le_of_le (by nlinarith [ht.2])
    refine ⟨u, huN, ?_⟩
    rw [show α u = γ ((u : ℝ) / (N : ℝ)) from rfl, hγ.dist_eq t ht _ (hα_mem u huN),
      abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hN_pos).mpr
        (Nat.floor_le (mul_nonneg ht.1 hN_pos.le))))]
    have hsub : t - (u : ℝ) / (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [le_div_iff₀ hN_pos]; field_simp [hN_pos.ne']
      linarith [Nat.lt_floor_add_one (t * (N : ℝ))]
    exact (mul_le_mul hsub hd_le_N dist_nonneg (div_nonneg zero_le_one hN_pos.le)).trans_eq
      (one_div_mul_cancel hN_pos.ne')
  · have hdist : dist (α i) (α j) = (((j : ℝ) - (i : ℝ)) / (N : ℝ)) * dist x y := by
      change dist (γ ((i : ℝ) / (N : ℝ))) (γ ((j : ℝ) / (N : ℝ))) = _
      rw [hγ.dist_eq _ (hα_mem i (hij.trans hjN)) _ (hα_mem j hjN), ← sub_div, abs_div,
        abs_of_pos hN_pos, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    have hdn : 0 ≤ ((j : ℝ) - (i : ℝ)) / (N : ℝ) :=
      div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij)) hN_pos.le
    have hdl : ((j : ℝ) - (i : ℝ)) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr
      (by linarith [(Nat.cast_le (α := ℝ)).mpr hjN, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
    rw [hdist, show (j : ℝ) - (i : ℝ) - ((j : ℝ) - (i : ℝ)) / (N : ℝ) * dist x y =
      (((j : ℝ) - (i : ℝ)) / (N : ℝ)) * ((N : ℝ) - dist x y) by field_simp [hN_pos.ne'],
      abs_of_nonneg (mul_nonneg hdn (sub_nonneg.mpr hd_le_N))]
    nlinarith

/-- **Discrete Morse Stability Lemma**: in a $\delta$-hyperbolic pseudometric space, for any
$K \ge 1$ and $C \ge 0$, there exists $H \ge 0$ (depending only on $\delta, K, C$) such that every
discrete $(K, C)$-quasi-geodesic $f : \{0, \dots, M\} \to X$ and every geodesic segment $\gamma$
from $f(0)$ to $f(M)$ lie within two-sided Hausdorff distance $H$ of each other. -/
theorem IsGromovHyperbolicWith.morse_stability_discrete
    (hX : IsGromovHyperbolicWith δ X) {K C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (M : ℕ) (f : ℕ → X) (γ : ℝ → X),
      IsDiscreteQuasiGeodesic K C M f → IsGeodesicSegment γ (f 0) (f M) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ≤ M, dist (γ t) (f s) ≤ H) ∧
        (∀ s ≤ M, ∃ t ∈ Icc (0 : ℝ) 1, dist (f s) (γ t) ≤ H) := by
  classical
  obtain ⟨H₀, hH₀, hmorse⟩ := hX.exists_morse_bound zero_le_one hK hC
  have hK_pos : 0 < K := zero_lt_one.trans_le hK
  let J : ℝ := K * (2 * H₀ + 2 + C); let H : ℝ := H₀ + K * J + C + 1
  have hH : 0 ≤ H := by positivity
  refine ⟨H, hH, fun M f γ hf hγ ↦ ?_⟩
  obtain ⟨N, α, hN1, hα0, hαN, hα_mem, hγ_near, hα_rg⟩ := geodesicSegment_discretize hγ
  have hf_ord : ∀ ⦃i j : ℕ⦄, i ≤ j → j ≤ M →
      K⁻¹ * ((j : ℝ) - (i : ℝ)) - C ≤ dist (f i) (f j) ∧
        dist (f i) (f j) ≤ K * ((j : ℝ) - (i : ℝ)) + C := fun i j hij hjM ↦ by
    have habs : |(i : ℝ) - (j : ℝ)| = (j : ℝ) - (i : ℝ) := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    have h1 := hf.le_dist (hij.trans hjM) hjM; have h2 := hf.dist_le (hij.trans hjM) hjM
    rw [habs] at h1 h2; exact ⟨h1, h2⟩
  have hα_to_f := hmorse N M α f hα0 hαN hα_rg hf_ord
  refine ⟨fun t ht ↦ ?_, fun s hsM ↦ ?_⟩
  · obtain ⟨u, huN, hdu⟩ := hγ_near t ht; obtain ⟨s, hsM, hds⟩ := hα_to_f u huN
    exact ⟨s, hsM, by
      have := dist_triangle (γ t) (α u) (f s); nlinarith [show 0 ≤ J by positivity]⟩
  · by_cases hsM_eq : s = M
    · exact ⟨1, right_mem_Icc.mpr zero_le_one, by rw [hsM_eq, hγ.target, dist_self]; exact hH⟩
    have hN0 : N ≠ 0 := by omega
    let φ : ℕ → ℕ := fun u ↦ if u = 0 then 0 else if u = N then M else
      if hu : u ≤ N then Classical.choose (hα_to_f u hu) else 0
    have hφ : ∀ u ≤ N, φ u ≤ M ∧ dist (α u) (f (φ u)) ≤ H₀ := fun u hu ↦ by
      by_cases hu0 : u = 0; · simp [φ, hu0, hα0, hH₀]
      by_cases huN : u = N; · subst huN; simp [φ, hN0, hαN, hH₀]
      simp only [φ, hu0, huN, ↓reduceIte, hu, ↓reduceDIte]
      exact Classical.choose_spec (hα_to_f u hu)
    obtain ⟨u, huN, hlo_u, hhi_not⟩ := exists_lt_of_zero_of_not N (P := fun u ↦ φ u ≤ s)
      (by simp [φ]) (by simp only [φ, hN0, ↓reduceIte]; omega)
    have hhi_u : s < φ (u + 1) := not_le.mp hhi_not
    have hjump : (φ (u + 1) : ℝ) - (φ u : ℝ) ≤ J := by
      have hd_α : dist (α u) (α (u + 1)) ≤ 2 := by
        have h := (abs_sub_le_iff.mp (hα_rg (Nat.le_succ u) huN)).2; push_cast at h; linarith
      have hd_f : dist (f (φ u)) (f (φ (u + 1))) ≤ 2 * H₀ + 2 := by
        linarith [dist_triangle4 (f (φ u)) (α u) (α (u + 1)) (f (φ (u + 1))),
          (hφ u huN.le).2, (hφ (u + 1) huN).2, dist_comm (f (φ u)) (α u)]
      exact le_mul_of_inv_mul_le hK_pos
        (by linarith [(hf_ord (hlo_u.trans hhi_u.le) (hφ (u + 1) huN).1).1])
    obtain ⟨t, ht, hαt⟩ := hα_mem u huN.le; refine ⟨t, ht, ?_⟩; rw [← hαt]
    have hd1 : dist (f s) (f (φ u)) ≤ K * J + C := by
      rw [dist_comm]; nlinarith [(hf_ord hlo_u hsM).2, (Nat.cast_le (α := ℝ)).mpr hhi_u.le]
    linarith [dist_triangle (f s) (f (φ u)) (α u), (hφ u huN.le).2, dist_comm (α u) (f (φ u))]

/-- Qualitative discrete Morse stability in any Gromov hyperbolic pseudometric space. -/
theorem IsGromovHyperbolic.morse_stability_discrete [IsGromovHyperbolic X]
    {K C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (M : ℕ) (f : ℕ → X) (γ : ℝ → X),
      IsDiscreteQuasiGeodesic K C M f → IsGeodesicSegment γ (f 0) (f M) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ≤ M, dist (γ t) (f s) ≤ H) ∧
        (∀ s ≤ M, ∃ t ∈ Icc (0 : ℝ) 1, dist (f s) (γ t) ≤ H) :=
  let ⟨_, hδ⟩ := (isGromovHyperbolic_iff X).mp ‹IsGromovHyperbolic X›
  hδ.morse_stability_discrete hK hC

/-- **Continuous Morse Stability Lemma**: in a $\delta$-hyperbolic pseudometric space, for any
$K \ge 1$ and $C \ge 0$, there exists $H \ge 0$ (depending only on $\delta, K, C$) such that every
$(K, C)$-quasi-geodesic $q : [a, b] \to X$ and every geodesic segment $\gamma$ from $q(a)$ to
$q(b)$ lie within two-sided Hausdorff distance $H$ of each other. -/
theorem IsGromovHyperbolicWith.morse_stability_continuous
    (hX : IsGromovHyperbolicWith δ X) {K C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (a b : ℝ) (q γ : ℝ → X),
      IsQuasiGeodesic K C q a b → IsGeodesicSegment γ (q a) (q b) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (γ t) (q s) ≤ H) ∧
        (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (γ t) ≤ H) := by
  have h2K : 1 ≤ 2 * K := by linarith
  obtain ⟨H₁, hH₁, hdisc⟩ := hX.morse_stability_discrete h2K hC
  refine ⟨H₁ + 2 * K + C, by positivity, fun a b q γ hq hγ ↦ ?_⟩
  have hab : a ≤ b := hq.1
  by_cases hlen : b - a ≤ 1
  · have hqab : dist (q a) (q b) ≤ K + C := by
      have h := hq.dist_le (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h; nlinarith
    refine ⟨fun t ht ↦ ⟨a, left_mem_Icc.mpr hab, ?_⟩,
      fun s hs ↦ ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩⟩
    · rw [dist_comm, hγ.dist_source_apply ht]
      linarith [mul_le_of_le_one_left (dist_nonneg (x := q a) (y := q b)) ht.2]
    · rw [hγ.source]; have h := hq.dist_le hs (left_mem_Icc.mpr hab)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h; nlinarith [hs.2]
  · push Not at hlen
    let M : ℕ := ⌊b - a⌋₊; have hM1 : 1 ≤ M := Nat.le_floor (by push_cast; linarith)
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hM1)
    let h : ℝ := (b - a) / (M : ℝ); have hMh : (M : ℝ) * h = b - a := mul_div_cancel₀ _ hM_pos.ne'
    have hh_ge : 1 ≤ h := (one_le_div hM_pos).mpr (Nat.floor_le (by linarith))
    have hh_le : h ≤ 2 := (div_le_iff₀ hM_pos).mpr
      (by linarith [Nat.lt_floor_add_one (b - a), (Nat.one_le_cast (α := ℝ)).mpr hM1])
    let f : ℕ → X := fun i ↦ q (a + (i : ℝ) * h)
    have hpt_mem : ∀ i ≤ M, a + (i : ℝ) * h ∈ Icc a b := fun i hi ↦
      ⟨by linarith [mul_nonneg (Nat.cast_nonneg i) (by linarith : 0 ≤ h)],
        by linarith [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by linarith : 0 ≤ h)]⟩
    have hf_dqg : IsDiscreteQuasiGeodesic (2 * K) C M f := ⟨h2K, hC, fun i hi j hj ↦ by
      have hsub : |(a + (i : ℝ) * h) - (a + (j : ℝ) * h)| = h * |(i : ℝ) - (j : ℝ)| := by
        rw [show (a + (i : ℝ) * h) - (a + (j : ℝ) * h) = h * ((i : ℝ) - (j : ℝ)) by ring,
          abs_mul, abs_of_pos (by linarith : 0 < h)]
      have hlo := hq.le_dist (hpt_mem i hi) (hpt_mem j hj)
      have hhi := hq.dist_le (hpt_mem i hi) (hpt_mem j hj); rw [hsub] at hlo hhi
      exact ⟨by
        have := (mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) (by linarith : K ≤ 2 * K))
          (abs_nonneg ((i : ℝ) - (j : ℝ)))).trans (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (abs_nonneg _) hh_ge) (inv_nonneg.mpr (by linarith : 0 ≤ K)))
        linarith, by
        have := mul_le_mul_of_nonneg_right (by nlinarith : K * h ≤ 2 * K)
          (abs_nonneg ((i : ℝ) - (j : ℝ)))
        rw [mul_assoc] at this; linarith⟩⟩
    obtain ⟨h1, h2⟩ := hdisc M f γ hf_dqg (by rwa [show f 0 = q a by simp [f],
      show f M = q b by simp only [f]; rw [hMh, add_sub_cancel]])
    refine ⟨fun t ht ↦ let ⟨i, hiM, hdi⟩ := h1 t ht
        ⟨a + (i : ℝ) * h, hpt_mem i hiM, hdi.trans (by linarith)⟩, fun s hs ↦ ?_⟩
    let i : ℕ := ⌊(s - a) / h⌋₊
    have hi_le : i ≤ M := Nat.floor_le_of_le
      ((div_le_iff₀ (by linarith : 0 < h)).mpr (by linarith [hs.2]))
    obtain ⟨t, ht, hdt⟩ := h2 i hi_le; refine ⟨t, ht, ?_⟩
    have hsi : |s - (a + (i : ℝ) * h)| ≤ 2 := by
      have h1' := (le_div_iff₀ (by linarith : 0 < h)).mp
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr hs.1) (by linarith)))
      have h2' := (div_lt_iff₀ (by linarith : 0 < h)).mp (Nat.lt_floor_add_one ((s - a) / h))
      rw [abs_of_nonneg (by linarith)]; nlinarith
    nlinarith [hq.dist_le hs (hpt_mem i hi_le), dist_triangle (q s) (f i) (γ t)]

/-- Qualitative continuous Morse stability in any Gromov hyperbolic pseudometric space. -/
theorem IsGromovHyperbolic.morse_stability_continuous [IsGromovHyperbolic X]
    {K C : ℝ} (hK : 1 ≤ K) (hC : 0 ≤ C) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ (a b : ℝ) (q γ : ℝ → X),
      IsQuasiGeodesic K C q a b → IsGeodesicSegment γ (q a) (q b) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (γ t) (q s) ≤ H) ∧
        (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (γ t) ≤ H) :=
  let ⟨_, hδ⟩ := (isGromovHyperbolic_iff X).mp ‹IsGromovHyperbolic X›
  hδ.morse_stability_continuous hK hC

end MorseLemma

/-! ### Quasi-Convexity and Quasi-Isometrically Embedded Orbits -/

section QuasiConvexOrbits

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $s \subseteq X$ of a pseudometric space is *$R$-quasi-convex* if $0 \le R$ and every
point on any geodesic segment joining two points of $s$ lies within distance $R$ of $s$. -/
def IsQuasiConvex (R : ℝ) (s : Set X) : Prop :=
  0 ≤ R ∧ ∀ ⦃x y : X⦄, x ∈ s → y ∈ s → ∀ γ : ℝ → X,
    IsGeodesicSegment γ x y → ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ s, dist (γ t) z ≤ R

@[simp, grind =]
theorem isQuasiConvex_iff {R : ℝ} {s : Set X} :
    IsQuasiConvex R s ↔ 0 ≤ R ∧ ∀ ⦃x y : X⦄, x ∈ s → y ∈ s → ∀ γ : ℝ → X,
      IsGeodesicSegment γ x y →
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ z ∈ s, dist (γ t) z ≤ R := Iff.rfl

/-- Monotonicity of `Metric.IsQuasiConvex` in the constant $R$. -/
theorem IsQuasiConvex.mono {R R' : ℝ} {s : Set X} (h : IsQuasiConvex R s) (hR : R ≤ R') :
    IsQuasiConvex R' s :=
  ⟨h.1.trans hR, fun _ _ hx hy γ hγ t ht ↦
    let ⟨z, hz, hd⟩ := h.2 hx hy γ hγ t ht; ⟨z, hz, hd.trans hR⟩⟩

/-- Every quasi-isometrically embedded orbit of a group (with respect to a word metric
`Group.WithWordDist S`) in a $\delta$-hyperbolic pseudometric space is uniformly $R$-quasi-convex
for some $R > 0$, and every pair of orbit points is joined by a bounded-step $(K, C)$-quasi-geodesic
chain in the orbit lying within Hausdorff distance $R$ of any geodesic segment between them. -/
theorem IsGromovHyperbolicWith.morse_orbit_quasiConvex
    {G : Type*} [Group G] [MulAction G X] (S : Set G) [Fact (Subgroup.closure S = ⊤)]
    {δ K C : ℝ} (hX : IsGromovHyperbolicWith δ X) {x₀ : X}
    (hf : IsQuasiIsometricEmbedding K C (fun g : Group.WithWordDist S ↦ g.toGroup • x₀)) :
    ∃ R : ℝ, 0 < R ∧ IsQuasiConvex R (MulAction.orbit G x₀) ∧
      ∀ (g h : G) (γ : ℝ → X), IsGeodesicSegment γ (g • x₀) (h • x₀) →
        ∃ (m : ℕ) (u : ℕ → G), u 0 = g ∧ u m = h ∧
          IsDiscreteQuasiGeodesic K C m (fun i ↦ u i • x₀) ∧
          (∀ i < m, dist (u i • x₀) (u (i + 1) • x₀) ≤ R) ∧
          (∀ i ≤ m, ∃ t ∈ Icc (0 : ℝ) 1, dist (u i • x₀) (γ t) ≤ R) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∃ i ≤ m, dist (γ t) (u i • x₀) ≤ R) := by
  obtain ⟨H, hH, hmorse⟩ := hX.morse_stability_discrete hf.one_le hf.nonneg
  let R : ℝ := max (H + 1) (K + C + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hH_le : H ≤ R := (by linarith : H ≤ H + 1).trans (le_max_left _ _)
  have hKC_le : K + C ≤ R := (by linarith : K + C ≤ K + C + 1).trans (le_max_right _ _)
  suffices hchain : ∀ (g h : G) (γ : ℝ → X), IsGeodesicSegment γ (g • x₀) (h • x₀) →
      ∃ (m : ℕ) (u : ℕ → G), u 0 = g ∧ u m = h ∧
        IsDiscreteQuasiGeodesic K C m (fun i ↦ u i • x₀) ∧
        (∀ i < m, dist (u i • x₀) (u (i + 1) • x₀) ≤ R) ∧
        (∀ i ≤ m, ∃ t ∈ Icc (0 : ℝ) 1, dist (u i • x₀) (γ t) ≤ R) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, ∃ i ≤ m, dist (γ t) (u i • x₀) ≤ R) by
    refine ⟨R, hR_pos, ⟨hR_pos.le, ?_⟩, hchain⟩
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩ γ hγ t ht
    obtain ⟨_, u, -, -, -, -, -, hγ_to_u⟩ := hchain g h γ hγ
    obtain ⟨i, -, hdi⟩ := hγ_to_u t ht; exact ⟨u i • x₀, ⟨u i, rfl⟩, hdi⟩
  intro g h γ hγ
  obtain ⟨w, hw0, hwm, hw_iso⟩ :=
    Group.exists_isometric_geodesic_withWordDist (A := S) (.ofGroup g) (.ofGroup h)
  set m : ℕ := Group.wordLength S (g⁻¹ * h); let u : ℕ → G := fun i ↦ (w i).toGroup
  have hu0 : u 0 = g := by simp [u, hw0]
  have hum : u m = h := by simp [u, hwm]
  have hdqg : IsDiscreteQuasiGeodesic K C m (fun i ↦ u i • x₀) :=
    ⟨hf.one_le, hf.nonneg, fun i hi j hj ↦ by
      have hlo := hf.le_dist (w i) (w j); have hhi := hf.dist_le (w i) (w j)
      rw [hw_iso i hi j hj] at hlo hhi; exact ⟨hlo, hhi⟩⟩
  obtain ⟨hγ_to_u, hu_to_γ⟩ := hmorse m (fun i ↦ u i • x₀) γ hdqg (by rwa [hu0, hum])
  exact ⟨m, u, hu0, hum, hdqg, fun i hi ↦ (hdqg.dist_step_le hi).trans hKC_le,
    fun i hi ↦ let ⟨t, ht, hd⟩ := hu_to_γ i hi; ⟨t, ht, hd.trans hH_le⟩,
    fun t ht ↦ let ⟨i, hi, hd⟩ := hγ_to_u t ht; ⟨i, hi, hd.trans hH_le⟩⟩

/-- Qualitative version of `Metric.IsGromovHyperbolicWith.morse_orbit_quasiConvex` in any Gromov
hyperbolic pseudometric space. -/
theorem IsGromovHyperbolic.morse_orbit_quasiConvex [IsGromovHyperbolic X]
    {G : Type*} [Group G] [MulAction G X] (S : Set G) [Fact (Subgroup.closure S = ⊤)]
    {K C : ℝ} {x₀ : X}
    (hf : IsQuasiIsometricEmbedding K C (fun g : Group.WithWordDist S ↦ g.toGroup • x₀)) :
    ∃ R : ℝ, 0 < R ∧ IsQuasiConvex R (MulAction.orbit G x₀) ∧
      ∀ (g h : G) (γ : ℝ → X), IsGeodesicSegment γ (g • x₀) (h • x₀) →
        ∃ (m : ℕ) (u : ℕ → G), u 0 = g ∧ u m = h ∧
          IsDiscreteQuasiGeodesic K C m (fun i ↦ u i • x₀) ∧
          (∀ i < m, dist (u i • x₀) (u (i + 1) • x₀) ≤ R) ∧
          (∀ i ≤ m, ∃ t ∈ Icc (0 : ℝ) 1, dist (u i • x₀) (γ t) ≤ R) ∧
          (∀ t ∈ Icc (0 : ℝ) 1, ∃ i ≤ m, dist (γ t) (u i • x₀) ≤ R) :=
  let ⟨_, hδ⟩ := (isGromovHyperbolic_iff X).mp ‹IsGromovHyperbolic X›
  hδ.morse_orbit_quasiConvex S hf

end QuasiConvexOrbits

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: the identity map on $\mathbb{R}$ is a $(1, 0)$-quasi-geodesic on $[a, b]$. -/
theorem isQuasiGeodesic_id_real {a b : ℝ} (hab : a ≤ b) : IsQuasiGeodesic 1 0 id a b :=
  ⟨hab, le_rfl, le_rfl, fun _ _ _ _ ↦ by simp [Real.dist_eq]⟩

/-- Negative witness: $x \mapsto x^2$ on $\mathbb{R}$ is not a $(K, C)$-quasi-geodesic. -/
theorem not_isQuasiGeodesic_sq_real (K C : ℝ) :
    ¬ IsQuasiGeodesic K C (fun x : ℝ ↦ x ^ 2) 0 (max 1 K + max 0 C + 1) := fun hq ↦ by
  let b : ℝ := max 1 K + max 0 C + 1
  have hb : b = K + C + 1 := by simp only [b, max_eq_right hq.2.1, max_eq_right hq.2.2.1]
  have hb_pos : 0 < b := by linarith [hq.2.1, hq.2.2.1]
  have hhi := hq.dist_le (right_mem_Icc.mpr hq.1) (left_mem_Icc.mpr hq.1)
  rw [Real.dist_eq, zero_pow two_ne_zero, sub_zero, sub_zero, abs_of_pos (pow_pos hb_pos 2),
    abs_of_pos hb_pos] at hhi; nlinarith [hq.2.1, hq.2.2.1]

/-- Positive witness: $i \mapsto (i : \mathbb{R})$ is a discrete $(1, 0)$-quasi-geodesic. -/
theorem isDiscreteQuasiGeodesic_natCast_real (N : ℕ) :
    IsDiscreteQuasiGeodesic 1 0 N (fun i : ℕ ↦ (i : ℝ)) :=
  ⟨le_rfl, le_rfl, fun _ _ _ _ ↦ by simp [Real.dist_eq]⟩

/-- Negative witness: $i \mapsto (i : \mathbb{R})^2$ is not a discrete $(K, C)$-quasi-geodesic. -/
theorem not_isDiscreteQuasiGeodesic_sq_real (K C : ℝ) :
    ¬ IsDiscreteQuasiGeodesic K C ⌈max 1 K + max 0 C + 1⌉₊ (fun i : ℕ ↦ (i : ℝ) ^ 2) :=
  fun hf ↦ by
    let N : ℕ := ⌈max 1 K + max 0 C + 1⌉₊
    have hN_ge : K + C + 1 ≤ (N : ℝ) := by
      rw [← max_eq_right hf.1, ← max_eq_right hf.2.1]; exact Nat.le_ceil _
    have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith [hf.1, hf.2.1]
    have hhi := hf.dist_le le_rfl (Nat.zero_le N)
    rw [Real.dist_eq, Nat.cast_zero, zero_pow two_ne_zero, sub_zero, sub_zero,
      abs_of_pos (pow_pos hN_pos 2), abs_of_pos hN_pos] at hhi; nlinarith [hf.1, hf.2.1]

/-- Positive witness: $\mathbb{Z} \subseteq \mathbb{R}$ is $(1/2)$-quasi-convex in $\mathbb{R}$. -/
theorem isQuasiConvex_int_range_real : IsQuasiConvex (1 / 2) (range ((↑) : ℤ → ℝ)) :=
  ⟨by norm_num, fun _ _ _ _ γ _ t _ ↦
    ⟨(round (γ t) : ℝ), ⟨round (γ t), rfl⟩, by rw [Real.dist_eq]; exact abs_sub_round (γ t)⟩⟩

/-- Negative witness: $\{0, 2R + 2\} \subseteq \mathbb{R}$ is not $R$-quasi-convex for $R \ge 0$. -/
theorem not_isQuasiConvex_pair_real {R : ℝ} (hR : 0 ≤ R) :
    ¬ IsQuasiConvex R ({0, 2 * R + 2} : Set ℝ) := fun hqc ↦ by
  obtain ⟨z, hz, hd⟩ := hqc.2 (by simp) (by simp) _ (isGeodesicSegment_lineMap 0 (2 * R + 2))
    (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [show AffineMap.lineMap (0 : ℝ) (2 * R + 2) (1 / 2 : ℝ) = R + 1 by
    rw [AffineMap.lineMap_apply_ring']; ring, Real.dist_eq] at hd
  rcases hz with rfl | rfl
  · rw [sub_zero, abs_of_pos (by linarith)] at hd; linarith
  · rw [show R + 1 - (2 * R + 2) = -(R + 1) by ring, abs_neg, abs_of_pos (by linarith)] at hd
    linarith

/-- **Positive explicit Morse witness on $\mathbb{R}$**: in the $0$-hyperbolic space $\mathbb{R}$,
every continuous $(K, C)$-quasi-geodesic $q$ on $[a, b]$ and every geodesic segment $\gamma$ from
$q(a)$ to $q(b)$ lie within explicit two-sided distance $(K^2 + 1) C$. -/
theorem morse_stability_real {K C a b : ℝ} {q γ : ℝ → ℝ}
    (hq : IsQuasiGeodesic K C q a b) (hcont : ContinuousOn q (Icc a b))
    (hγ : IsGeodesicSegment γ (q a) (q b)) :
    (∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc a b, dist (γ t) (q s) ≤ (K ^ 2 + 1) * C) ∧
      (∀ s ∈ Icc a b, ∃ t ∈ Icc (0 : ℝ) 1, dist (q s) (γ t) ≤ (K ^ 2 + 1) * C) := by
  wlog hqa : q a ≤ q b generalizing q γ
  · have hq' : IsQuasiGeodesic K C (-q) a b := ⟨hq.1, hq.2.1, hq.2.2.1, fun s hs t ht ↦ by
      simpa only [Pi.neg_apply, dist_neg_neg] using ⟨hq.le_dist hs ht, hq.dist_le hs ht⟩⟩
    simpa only [Pi.neg_apply, dist_neg_neg] using
      this (γ := -γ) hq' hcont.neg (hγ.comp_isometry isometry_neg) (by simp; linarith)
  have hK_pos : 0 < K := zero_lt_one.trans_le hq.2.1
  have hH_nn : 0 ≤ (K ^ 2 + 1) * C := by have := hq.2.2.1; positivity
  refine ⟨fun t ht ↦ ?_, fun s hs ↦ ?_⟩
  · have hγ_mem : γ t ∈ Icc (q a) (q b) := by
      rw [hγ.eq_lineMap ht, AffineMap.lineMap_apply_ring']
      exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    obtain ⟨s, hs, hqs⟩ := intermediate_value_Icc hq.1 hcont hγ_mem
    exact ⟨s, hs, by rw [hqs, dist_self]; exact hH_nn⟩
  · by_cases hmid : q s ∈ Icc (q a) (q b)
    · rw [← hγ.source, ← hγ.target] at hmid
      obtain ⟨t, ht, hγt⟩ := intermediate_value_Icc zero_le_one hγ.continuousOn hmid
      exact ⟨t, ht, by rw [hγt, dist_self]; exact hH_nn⟩
    rcases (not_and_or.mp hmid) with hlt | hgt
    · refine ⟨0, left_mem_Icc.mpr zero_le_one, ?_⟩
      obtain ⟨w, hw, hqw⟩ := intermediate_value_Icc hs.2
        (hcont.mono (Icc_subset_Icc_left hs.1)) ⟨(not_le.mp hlt).le, hqa⟩
      have hlo := hq.le_dist ⟨hs.1.trans hw.1, hw.2⟩ (left_mem_Icc.mpr hq.1)
      rw [hqw, dist_self, abs_of_nonneg (sub_nonneg.mpr (hs.1.trans hw.1))] at hlo
      have hwa := le_mul_of_inv_mul_le hK_pos (by linarith : K⁻¹ * (w - a) ≤ C)
      have hhi := hq.dist_le hs (left_mem_Icc.mpr hq.1)
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at hhi; rw [hγ.source]; nlinarith [hw.1]
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      obtain ⟨w, hw, hqw⟩ := intermediate_value_Icc hs.1
        (hcont.mono (Icc_subset_Icc_right hs.2)) ⟨hqa, (not_le.mp hgt).le⟩
      have hlo := hq.le_dist ⟨hw.1, hw.2.trans hs.2⟩ (right_mem_Icc.mpr hq.1)
      rw [hqw, dist_self, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hw.2.trans hs.2))] at hlo
      have hbw := le_mul_of_inv_mul_le hK_pos (by linarith : K⁻¹ * (b - w) ≤ C)
      have hhi := hq.dist_le hs (right_mem_Icc.mpr hq.1)
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.2)] at hhi
      rw [hγ.target]; nlinarith [hw.2]

private lemma dist_toLp_fin_two (a₁ b₁ a₂ b₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![a₂, b₂]) =
      √((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.dist_eq, sq_abs]

/-- **Negative Morse witness in $\mathbb{R}^2$**: Morse stability fails in
`EuclideanSpace ℝ (Fin 2)`. For every $H \in \mathbb{R}$, the V-shaped $(2, 0)$-quasi-geodesic
$(0,0) \to (n,n) \to (2n,0)$ deviates by more than $H$ from the straight geodesic. -/
theorem not_morse_stability_euclideanSpace_fin_two (H : ℝ) :
    ∃ (b : ℝ) (q γ : ℝ → EuclideanSpace ℝ (Fin 2)),
      IsQuasiGeodesic 2 0 q 0 b ∧ Continuous q ∧ IsGeodesicSegment γ (q 0) (q b) ∧
      ∃ s ∈ Icc (0 : ℝ) b, ∀ t ∈ Icc (0 : ℝ) 1, H < dist (q s) (γ t) := by
  let n : ℝ := max 1 (H + 1); have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let q : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ WithLp.toLp 2 ![t, n - |t - n|]
  have hq : IsQuasiGeodesic 2 0 q 0 (2 * n) := ⟨by linarith, by norm_num, le_rfl, fun s _ t _ ↦ by
    rw [dist_toLp_fin_two, sub_zero, add_zero]
    have hy : |(n - |s - n|) - (n - |t - n|)| ≤ |s - t| := by
      rw [show (n - |s - n|) - (n - |t - n|) = |t - n| - |s - n| by ring]
      exact (abs_abs_sub_abs_le (t - n) (s - n)).trans_eq
        (by rw [show (t - n) - (s - n) = -(s - t) by ring, abs_neg])
    have hysq : ((n - |s - n|) - (n - |t - n|)) ^ 2 ≤ (s - t) ^ 2 := by
      rw [← sq_abs ((n - |s - n|) - (n - |t - n|)), ← sq_abs (s - t)]
      exact sq_le_sq' (by linarith [abs_nonneg ((n - |s - n|) - (n - |t - n|))]) hy
    refine ⟨?_, ?_⟩
    · have h1 : |s - t| ≤ √((s - t) ^ 2 + ((n - |s - n|) - (n - |t - n|)) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      linarith [abs_nonneg (s - t)]
    · exact (Real.sqrt_le_sqrt (by rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (s - t)])).trans_eq
        (Real.sqrt_sq (by positivity : 0 ≤ 2 * |s - t|))⟩
  have hcont : Continuous q := (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp <|
    continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop
  refine ⟨2 * n, q, AffineMap.lineMap (q 0) (q (2 * n)), hq, hcont, isGeodesicSegment_lineMap _ _,
    n, ⟨hn_pos.le, by linarith⟩, fun t _ ↦ ?_⟩
  have h0 : q 0 = WithLp.toLp 2 ![0, 0] := by ext i; fin_cases i <;> simp [q, abs_of_pos hn_pos]
  have h2n : q (2 * n) = WithLp.toLp 2 ![2 * n, 0] := by
    ext i; fin_cases i <;> simp [q, show 2 * n - n = n by ring, abs_of_pos hn_pos]
  have hn' : q n = WithLp.toLp 2 ![n, n] := by ext i; fin_cases i <;> simp [q]
  have hγt : AffineMap.lineMap (q 0) (q (2 * n)) t = WithLp.toLp 2 ![2 * n * t, 0] := by
    ext i; simp only [AffineMap.lineMap_apply_module, h0, h2n]; fin_cases i <;> simp; ring
  rw [hn', hγt, dist_toLp_fin_two, sub_zero]
  exact ((lt_add_one H).trans_le (le_max_right _ _)).trans_le <|
    (Real.sqrt_sq hn_pos.le).symm.trans_le (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

end Witnesses

end Metric
