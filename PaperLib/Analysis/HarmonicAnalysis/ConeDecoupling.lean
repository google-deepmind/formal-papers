module

public import PaperLib.Analysis.NonlinearKineticDecoupling.DecouplingBound
import PaperLib.Analysis.NonlinearKineticDecoupling.CurveLpInterpolation
import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.FubiniSlicing
import PaperLib.Analysis.HarmonicAnalysis.FourierLocalization
import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket

/-!
# $\ell^2(L^6(\mathbb{R}^3))$ Decoupling for the Truncated Light Cone

This module proves Bourgain–Demeter / Pramanik–Seeger $\ell^2(L^6(\mathbb{R}^3))$ decoupling for
the truncated light cone
$$
  \Gamma = \left\{(\xi_0, \xi_1, \xi_2) \in \mathbb{R}^3 :
    \xi_1 \in \left[\tfrac{1}{4}, 4\right],\
    \left|\tfrac{\xi_0}{\xi_1}\right| \le 1,\
    \xi_2 = \tfrac{\xi_0^2}{2 \xi_1}\right\}
$$
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `PaperLib.MeasureTheory.coneSectorNbhd`: the $A\delta$-neighborhood of a slope-$\sigma$ sector
  around slope $s$ on the truncated light cone in $\mathbb{R}^3$.
* `PaperLib.MeasureTheory.coneSlopeCenter`: the $N$ uniform slope centers
  $s_i = -1 + (2 i + 1) / N$ in $[-1, 1]$.
* `PaperLib.MeasureTheory.bourgainDemeter_cone_l2_decoupling_six`: for every $\varepsilon > 0$ and
  $A \ge 1$, there exists $C > 0$ such that every family of $N \ge 1$ Schwartz functions
  Fourier-supported in the $N$ sectors of aperture $2/N$ and thickness $A N^{-2}$ satisfies
  $\ell^2(L^6(\mathbb{R}^3))$ decoupling with constant $C N^{2\varepsilon}$.
-/

open scoped ENNReal FourierTransform ContDiff SchwartzMap
open MeasureTheory Real

public section

namespace PaperLib.MeasureTheory

/-! ### Section 1: Cone Sector Neighborhoods, Slope Centers, and Base Cases -/

/-- The truncated light-cone sector neighborhood in $\mathbb{R}^3$ centered at slope $s$, with
angular width $\sigma$ and vertical thickness $A \delta$ around the cone $\xi_2 = \xi_0^2 /
(2 \xi_1)$ on the radial band $\xi_1 \in [1/4, 4]$. -/
def coneSectorNbhd (s σ δ A : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {ξ | ξ 1 ∈ Set.Icc (1 / 4 : ℝ) 4 ∧
    |ξ 0 / ξ 1 - s| ≤ σ ∧
    |ξ 2 - (ξ 0) ^ 2 / (2 * ξ 1)| ≤ A * δ}

/-- Definitional formula for `coneSectorNbhd`. -/
theorem coneSectorNbhd_def (s σ δ A : ℝ) :
    coneSectorNbhd s σ δ A =
      {ξ | ξ 1 ∈ Set.Icc (1 / 4 : ℝ) 4 ∧
        |ξ 0 / ξ 1 - s| ≤ σ ∧
        |ξ 2 - (ξ 0) ^ 2 / (2 * ξ 1)| ≤ A * δ} := by
  rfl

/-- Membership characterization for `coneSectorNbhd`. -/
@[grind =]
theorem mem_coneSectorNbhd_iff {s σ δ A : ℝ} {ξ : EuclideanSpace ℝ (Fin 3)} :
    ξ ∈ coneSectorNbhd s σ δ A ↔
      ξ 1 ∈ Set.Icc (1 / 4 : ℝ) 4 ∧
        |ξ 0 / ξ 1 - s| ≤ σ ∧
        |ξ 2 - (ξ 0) ^ 2 / (2 * ξ 1)| ≤ A * δ := by
  rfl

/-- Every cone sector neighborhood with nonnegative width, scale, and aperture is nonempty,
containing the cone point $(s, 1, s^2 / 2)$. -/
theorem coneSectorNbhd_nonempty {s σ δ A : ℝ}
    (hσ : 0 ≤ σ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) :
    (coneSectorNbhd s σ δ A).Nonempty := by
  refine ⟨WithLp.toLp 2 ![s, 1, s ^ 2 / 2], ?_⟩
  rw [mem_coneSectorNbhd_iff]
  exact ⟨⟨by norm_num, by norm_num⟩, by simp [hσ], by simp [mul_nonneg hA hδ]⟩

/-- The $i$-th uniform slope center $-1 + (2 i + 1) / N$ in $[-1, 1]$
for $i \in \mathrm{Fin}\,N$. -/
noncomputable def coneSlopeCenter (N : ℕ) (i : Fin N) : ℝ :=
  -1 + (2 * (i : ℝ) + 1) / (N : ℝ)

/-- Definitional formula for `coneSlopeCenter`. -/
theorem coneSlopeCenter_def (N : ℕ) (i : Fin N) :
    coneSlopeCenter N i = -1 + (2 * (i : ℝ) + 1) / (N : ℝ) := by
  rfl

/-- Every uniform slope center lies in $[-1, 1]$. -/
theorem abs_coneSlopeCenter_le_one {N : ℕ} {i : Fin N} (hN : 1 ≤ N) :
    |coneSlopeCenter N i| ≤ 1 := by
  rw [coneSlopeCenter_def, abs_le]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN)
  have hi_le : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast i.isLt
  have hi_nn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.val
  constructor
  · have : 0 ≤ (2 * (i : ℝ) + 1) / (N : ℝ) := by positivity
    linarith
  · have : (2 * (i : ℝ) + 1) / (N : ℝ) ≤ 2 := (div_le_iff₀ hNpos).mpr (by linarith)
    linarith

/-- Base case $N = 1$ of $\ell^2(L^6(\mathbb{R}^3))$ cone decoupling: a single Schwartz piece
trivially decouples with constant $1$. -/
theorem bourgainDemeter_cone_l2_decoupling_six_one
    (f : Fin 1 → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    HypersurfaceDecouplingBound Finset.univ f 6 2 1 :=
  eLpNorm_sum_single_tile_l2_le Finset.univ (Finset.mem_univ (0 : Fin 1)) f
    (fun c _ hc ↦ (hc (Subsingleton.elim c 0)).elim) le_rfl

/-! ### Section 2: General $\ell^2(L^p)$ Decoupling Algebra -/

private lemma eLpNorm_sum_schwartz_le {ι : Type*} {d : ℕ} (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (∑ i ∈ S, (f i : EuclideanSpace ℝ (Fin d) → ℂ)) (ENNReal.ofReal p) volume ≤
      ∑ i ∈ S, eLpNorm (f i : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume :=
  eLpNorm_sum_le (by simpa using ENNReal.ofReal_le_ofReal hp)

private lemma ennreal_sum_le_sqrt_card_mul_l2 {ι : Type*} (S : Finset ι) (a : ι → ℝ≥0∞)
    (hfin : ∀ i ∈ S, a i ≠ ⊤) :
    ∑ i ∈ S, a i ≤
      ENNReal.ofReal (Real.sqrt (S.card : ℝ)) *
        (∑ i ∈ S, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
  have hsum_fin : ∑ i ∈ S, a i ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦ (hfin i hi).lt_top).ne
  have hsq_fin : ∑ i ∈ S, a i ^ (2 : ℝ) ≠ ⊤ :=
    (ENNReal.sum_lt_top.mpr fun i hi ↦
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (hfin i hi)).lt_top).ne
  have hrhs_fin : (∑ i ∈ S, a i ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hsq_fin
  rw [← ENNReal.ofReal_toReal hsum_fin, ← ENNReal.ofReal_toReal hrhs_fin,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [ENNReal.toReal_sum hfin, ← ENNReal.toReal_rpow,
    ENNReal.toReal_sum (fun i hi ↦ ENNReal.rpow_ne_top_of_nonneg (by positivity) (hfin i hi))]
  have hcongr : ∑ i ∈ S, (a i ^ (2 : ℝ)).toReal = ∑ i ∈ S, (a i).toReal ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [← ENNReal.toReal_rpow, Real.rpow_two]
  rw [hcongr, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Nat.cast_nonneg S.card)]
  refine (Real.le_sqrt (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))).mpr ?_
  simpa [Finset.sum_const, nsmul_eq_mul] using
    Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun i ↦ (a i).toReal)

private theorem decoupling_trivial_l2 {ι : Type*} {d : ℕ} (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p : ℝ} (hp : 1 ≤ p) :
    HypersurfaceDecouplingBound S f p 2 (Real.sqrt (S.card : ℝ)) := by
  rw [hypersurfaceDecouplingBound_iff]
  exact (eLpNorm_sum_schwartz_le S f hp).trans
    (ennreal_sum_le_sqrt_card_mul_l2 S _ fun i _ ↦
      ((f i).memLp _ (ENNReal.ofReal_pos.mpr (by linarith)).ne' volume).eLpNorm_lt_top.ne)

private theorem decoupling_fiber_l2 {α β : Type*} {d : ℕ} [DecidableEq β]
    (S : Finset α) (T : Finset β) (φ : α → β) (hφ : ∀ a ∈ S, φ a ∈ T)
    (f : α → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁)
    (houter : HypersurfaceDecouplingBound T
      (fun b ↦ ∑ a ∈ S.filter (fun a ↦ φ a = b), f a) p 2 C₁)
    (hinner : ∀ b ∈ T,
      HypersurfaceDecouplingBound (S.filter (fun a ↦ φ a = b)) f p 2 C₂) :
    HypersurfaceDecouplingBound S f p 2 (C₁ * C₂) := by
  rw [hypersurfaceDecouplingBound_iff] at houter ⊢
  have hsum_eq : (∑ a ∈ S, (f a : _ → ℂ)) =
      ∑ b ∈ T, ((∑ a ∈ S.filter (fun a ↦ φ a = b), f a : 𝓢(_, ℂ)) : _ → ℂ) := by
    ext x; simp only [Finset.sum_apply, sum_apply]
    exact (Finset.sum_fiberwise_of_maps_to hφ fun a ↦ f a x).symm
  have hfiber_sq : ∀ b ∈ T, eLpNorm ((∑ a ∈ S.filter (fun a ↦ φ a = b), f a : 𝓢(_, ℂ)) : _ → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
      ENNReal.ofReal C₂ ^ (2 : ℝ) * ∑ a ∈ S.filter (fun a ↦ φ a = b),
        eLpNorm (f a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun b hb ↦ by
    rw [show ((∑ a ∈ S.filter (fun a ↦ φ a = b), f a : 𝓢(_, ℂ)) : _ → ℂ) =
      ∑ a ∈ S.filter (fun a ↦ φ a = b), (f a : _ → ℂ) by ext x; simp]
    calc _ ≤ (ENNReal.ofReal C₂ * (∑ a ∈ S.filter (fun a ↦ φ a = b),
              eLpNorm (f a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2)) ^
                (2 : ℝ) :=
          ENNReal.rpow_le_rpow ((hypersurfaceDecouplingBound_iff).mp (hinner b hb)) (by positivity)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one]
  rw [hsum_eq]
  calc _ ≤ ENNReal.ofReal C₁ * (∑ b ∈ T,
          eLpNorm ((∑ a ∈ S.filter (fun a ↦ φ a = b), f a : 𝓢(_, ℂ)) : _ → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := houter
    _ ≤ ENNReal.ofReal C₁ * (∑ b ∈ T, ENNReal.ofReal C₂ ^ (2 : ℝ) *
          ∑ a ∈ S.filter (fun a ↦ φ a = b),
            eLpNorm (f a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
        gcongr with b hb; exact hfiber_sq b hb
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hφ,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one,
          ← mul_assoc, ← ENNReal.ofReal_mul hC₁]

private theorem decoupling_decomp_l2 {ι κ : Type*} {d : ℕ} (S : Finset ι) (J : Finset κ)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (h : κ → ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p C M : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C) (hsum : ∀ i ∈ S, f i = ∑ n ∈ J, h n i)
    (hdec : ∀ n ∈ J, HypersurfaceDecouplingBound S (h n) p 2 C)
    (hnorm : ∀ n ∈ J, ∀ i ∈ S, eLpNorm (h n i : _ → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal M * eLpNorm (f i : _ → ℂ) (ENNReal.ofReal p) volume) :
    HypersurfaceDecouplingBound S f p 2 ((J.card : ℝ) * C * M) := by
  rw [hypersurfaceDecouplingBound_iff]
  have hfun : (∑ i ∈ S, (f i : _ → ℂ)) = ∑ n ∈ J, ((∑ i ∈ S, h n i : 𝓢(_, ℂ)) : _ → ℂ) := by
    ext x; simp only [Finset.sum_apply, sum_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hsum i hi, sum_apply]
  rw [hfun]
  have hterm : ∀ n ∈ J, eLpNorm ((∑ i ∈ S, h n i : 𝓢(_, ℂ)) : _ → ℂ) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (C * M) * (∑ i ∈ S,
        eLpNorm (f i : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := fun n hn ↦ by
    rw [show ((∑ i ∈ S, h n i : 𝓢(_, ℂ)) : _ → ℂ) = ∑ i ∈ S, (h n i : _ → ℂ) by ext x; simp]
    calc _ ≤ ENNReal.ofReal C * (∑ i ∈ S,
              eLpNorm (h n i : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
          (hypersurfaceDecouplingBound_iff).mp (hdec n hn)
      _ ≤ ENNReal.ofReal C * (∑ i ∈ S, (ENNReal.ofReal M *
              eLpNorm (f i : _ → ℂ) (ENNReal.ofReal p) volume) ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) := by
          gcongr with i hi; exact hnorm n hn i hi
      _ = _ := by
          simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2)]
          rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
            show (2 : ℝ) * ((1 : ℝ) / 2) = 1 by norm_num, ENNReal.rpow_one,
            ← mul_assoc, ← ENNReal.ofReal_mul hC]
  calc _ ≤ ∑ n ∈ J, eLpNorm ((∑ i ∈ S, h n i : 𝓢(_, ℂ)) : _ → ℂ) (ENNReal.ofReal p) volume :=
        eLpNorm_sum_schwartz_le J (fun n ↦ ∑ i ∈ S, h n i) hp
    _ ≤ ∑ _n ∈ J, ENNReal.ofReal (C * M) *
          (∑ i ∈ S, eLpNorm (f i : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ ((1 : ℝ) / 2) :=
        Finset.sum_le_sum hterm
    _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
          show (J.card : ℝ≥0∞) = ENNReal.ofReal (J.card : ℝ) by simp,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]

private theorem decoupling_of_bij_l2 {α β : Type*} {d : ℕ}
    {S : Finset α} {T : Finset β} (e : ∀ a ∈ S, β)
    (he_mem : ∀ a ha, e a ha ∈ T)
    (he_inj : ∀ a₁ ha₁ a₂ ha₂, e a₁ ha₁ = e a₂ ha₂ → a₁ = a₂)
    (he_surj : ∀ b ∈ T, ∃ a, ∃ ha : a ∈ S, e a ha = b)
    (f : α → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (g : β → 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (hfg : ∀ a ha, f a = g (e a ha))
    {p C : ℝ} (hb : HypersurfaceDecouplingBound T g p 2 C) :
    HypersurfaceDecouplingBound S f p 2 C := by
  rw [hypersurfaceDecouplingBound_iff] at hb ⊢
  have hsum : (∑ a ∈ S, (f a : EuclideanSpace ℝ (Fin d) → ℂ)) =
      ∑ b ∈ T, (g b : EuclideanSpace ℝ (Fin d) → ℂ) := by
    ext x; simp only [Finset.sum_apply]
    exact Finset.sum_bij e he_mem he_inj he_surj fun a ha ↦ by rw [hfg a ha]
  have hrhs : ∑ a ∈ S, eLpNorm (f a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) =
      ∑ b ∈ T, eLpNorm (g b : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
    Finset.sum_bij e he_mem he_inj he_surj fun a ha ↦ by rw [hfg a ha]
  rw [hsum, hrhs]; exact hb

private lemma tsupport_fourier_sum_subset {ι : Type*} {d : ℕ} (S : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    tsupport (𝓕 ((∑ i ∈ S, f i : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
        EuclideanSpace ℝ (Fin d) → ℂ)) ⊆
      ⋃ i ∈ S, tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin d) → ℂ)) := by
  refine closure_minimal (fun ξ hξ ↦ ?_)
    (isClosed_biUnion_finset fun _ _ ↦ isClosed_tsupport _)
  have hF : 𝓕 ((∑ i ∈ S, f i : 𝓢(_, ℂ)) : _ → ℂ) ξ = ∑ i ∈ S, 𝓕 (f i : _ → ℂ) ξ := by
    rw [← SchwartzMap.fourier_coe]
    change (SchwartzMap.fourierTransformCLM ℂ (∑ i ∈ S, f i)) ξ = _
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun i _ ↦ SchwartzMap.fourier_coe (f i) ▸ rfl
  rw [Function.mem_support, hF] at hξ
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hξ
  exact Set.mem_biUnion hi (subset_tsupport _ (Function.mem_support.mpr hne))

/-! ### Section 3: Conic Shear and Anisotropic Rescaling -/

/-- Invertible conic shear and anisotropic rescaling linear equivalence on $\mathbb{R}^3$. -/
private noncomputable def coneShearRescaleCLE (s₀ σ : ℝ) (hσ : 0 < σ) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ WithLp.toLp 2
        ![σ⁻¹ * (ξ 0 - s₀ * ξ 1), ξ 1,
          (σ ^ 2)⁻¹ * (ξ 2 - s₀ * ξ 0 + (1 / 2 : ℝ) * s₀ ^ 2 * ξ 1)],
      invFun := fun η ↦ WithLp.toLp 2
        ![σ * η 0 + s₀ * η 1, η 1,
          σ ^ 2 * η 2 + s₀ * σ * η 0 + (1 / 2 : ℝ) * s₀ ^ 2 * η 1],
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring,
      left_inv := fun ξ ↦ by
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        ext i; fin_cases i
        · change σ * (σ⁻¹ * (ξ 0 - s₀ * ξ 1)) + s₀ * ξ 1 = ξ 0
          field_simp [hσ.ne']; ring
        · rfl
        · change σ ^ 2 * ((σ ^ 2)⁻¹ * (ξ 2 - s₀ * ξ 0 + (1 / 2 : ℝ) * s₀ ^ 2 * ξ 1)) +
              s₀ * σ * (σ⁻¹ * (ξ 0 - s₀ * ξ 1)) + (1 / 2 : ℝ) * s₀ ^ 2 * ξ 1 = ξ 2
          field_simp [hσ.ne', hσ2]; ring,
      right_inv := fun η ↦ by
        have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
        ext i; fin_cases i
        · change σ⁻¹ * (σ * η 0 + s₀ * η 1 - s₀ * η 1) = η 0
          field_simp [hσ.ne']; ring
        · rfl
        · change (σ ^ 2)⁻¹ * ((σ ^ 2 * η 2 + s₀ * σ * η 0 + (1 / 2 : ℝ) * s₀ ^ 2 * η 1) -
              s₀ * (σ * η 0 + s₀ * η 1) + (1 / 2 : ℝ) * s₀ ^ 2 * η 1) = η 2
          field_simp [hσ.ne', hσ2]; ring }

private lemma coneShearRescaleCLE_symm_mem_coneSectorNbhd_iff
    {s₀ s₁ σ σ₁ δ₁ A : ℝ} (hσ : 0 < σ) {η : EuclideanSpace ℝ (Fin 3)} :
    (coneShearRescaleCLE s₀ σ hσ).symm η ∈
        coneSectorNbhd (s₀ + σ * s₁) (σ * σ₁) (σ ^ 2 * δ₁) A ↔
      η ∈ coneSectorNbhd s₁ σ₁ δ₁ A := by
  simp only [mem_coneSectorNbhd_iff]
  change η 1 ∈ Set.Icc (1 / 4 : ℝ) 4 ∧
      |(σ * η 0 + s₀ * η 1) / η 1 - (s₀ + σ * s₁)| ≤ σ * σ₁ ∧
      |σ ^ 2 * η 2 + s₀ * σ * η 0 + (1 / 2 : ℝ) * s₀ ^ 2 * η 1 -
        (σ * η 0 + s₀ * η 1) ^ 2 / (2 * η 1)| ≤ A * (σ ^ 2 * δ₁) ↔ _
  refine and_congr_right fun hv ↦ ?_
  have hv_ne : η 1 ≠ 0 := by linarith [hv.1]
  have hslope : (σ * η 0 + s₀ * η 1) / η 1 - (s₀ + σ * s₁) = σ * (η 0 / η 1 - s₁) := by
    field_simp [hv_ne]; ring
  have hvert :
      σ ^ 2 * η 2 + s₀ * σ * η 0 + (1 / 2 : ℝ) * s₀ ^ 2 * η 1 -
          (σ * η 0 + s₀ * η 1) ^ 2 / (2 * η 1) =
        σ ^ 2 * (η 2 - (η 0) ^ 2 / (2 * η 1)) := by
    field_simp [hv_ne]; ring
  rw [hslope, hvert, abs_mul, abs_mul, abs_of_pos hσ, abs_of_pos (sq_pos_of_pos hσ)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨le_of_mul_le_mul_left h1 hσ,
      le_of_mul_le_mul_left (by linarith : σ ^ 2 * |η 2 - (η 0) ^ 2 / (2 * η 1)| ≤
        σ ^ 2 * (A * δ₁)) (sq_pos_of_pos hσ)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mul_le_mul_of_nonneg_left h1 hσ.le,
      by nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg σ)]⟩

/-! ### Section 4: Single-Step Parabolic Cylinder Decoupling on a Radial Slab -/

/-- Linear equivalence mapping parabolic-slice coordinates $(u', w', v')$ to cone coordinates
$(16 u', v', (256 / v_0) w')$. -/
private noncomputable def coneSlabParabolaCLE (v₀ : ℝ) (hv₀ : 0 < v₀) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun η ↦ WithLp.toLp 2 ![16 * η 0, η 2, (256 / v₀) * η 1],
      invFun := fun ξ ↦ WithLp.toLp 2 ![ξ 0 / 16, v₀ * ξ 2 / 256, ξ 1],
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring,
      left_inv := fun η ↦ by
        ext i; fin_cases i
        · change 16 * η 0 / 16 = η 0; ring
        · change v₀ * ((256 / v₀) * η 1) / 256 = η 1; field_simp [hv₀.ne']
        · rfl,
      right_inv := fun ξ ↦ by
        ext i; fin_cases i
        · change 16 * (ξ 0 / 16) = ξ 0; ring
        · rfl
        · change (256 / v₀) * (v₀ * ξ 2 / 256) = ξ 2; field_simp [hv₀.ne'] }

private lemma isClosed_hypersurfaceVerticalNbhd_of_continuous {m : ℕ}
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφ : Continuous φ) (δ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin m))} (hΩ : IsClosed Ω) :
    IsClosed (hypersurfaceVerticalNbhd φ δ Ω) := by
  have heq : hypersurfaceVerticalNbhd φ δ Ω =
      (hypersurfaceHorizProj ⁻¹' Ω) ∩
        ((fun ξ : EuclideanSpace ℝ (Fin (m + 1)) ↦
          |ξ (Fin.last m) - φ (hypersurfaceHorizProj ξ)|) ⁻¹' Set.Iic δ) := by
    ext ξ; simp [mem_hypersurfaceVerticalNbhd_iff]
  rw [heq]
  exact (hΩ.preimage hypersurfaceHorizProj.continuous).inter
    (isClosed_Iic.preimage (continuous_abs.comp
      ((PiLp.continuous_apply 2 _ (Fin.last m)).sub (hφ.comp hypersurfaceHorizProj.continuous))))

private lemma cone_slab_single_step_support {K : ℕ} (hK : 100 ≤ K) {A v₀ : ℝ}
    (hA : 1 ≤ A) (hv₀ : v₀ ∈ Set.Icc (1 / 8 : ℝ) 5) (a : Fin K)
    {c : EuclideanSpace ℝ (Fin 1)}
    (hc : |(v₀ / 16) * coneSlopeCenter K a - c 0| ≤ 8 / (K : ℝ))
    {η : EuclideanSpace ℝ (Fin 3)}
    (hη_cone : coneSlabParabolaCLE v₀ (by linarith [hv₀.1]) η ∈
      coneSectorNbhd (coneSlopeCenter K a) (3 / (K : ℝ)) (((K : ℝ) ^ 2)⁻¹) A)
    (hη_slab : |coneSlabParabolaCLE v₀ (by linarith [hv₀.1]) η 1 - v₀| ≤ ((K : ℝ) ^ 2)⁻¹) :
    (splitEuclideanCLE 2 1 η).1 ∈
      hypersurfaceVerticalNbhd (fun x : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * (x 0) ^ 2)
        ((A + 1) * (16 / (K : ℝ)) ^ 2)
        (unitFreqCube 1 ∩ hypersurfaceCube c ((A + 1) * Real.sqrt ((16 / (K : ℝ)) ^ 2))) := by
  have hv₀_pos : 0 < v₀ := by linarith [hv₀.1]
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  rw [mem_coneSectorNbhd_iff] at hη_cone
  change (η 2 ∈ Set.Icc (1 / 4 : ℝ) 4 ∧
      |16 * η 0 / η 2 - coneSlopeCenter K a| ≤ 3 / (K : ℝ) ∧
      |(256 / v₀) * η 1 - (16 * η 0) ^ 2 / (2 * η 2)| ≤ A * ((K : ℝ) ^ 2)⁻¹) at hη_cone
  change |η 2 - v₀| ≤ ((K : ℝ) ^ 2)⁻¹ at hη_slab
  rcases hη_cone with ⟨⟨hv_lo, hv_hi⟩, hslope, hvert⟩
  have hv_pos : 0 < η 2 := by linarith
  have hs_le : |coneSlopeCenter K a| ≤ 1 := abs_coneSlopeCenter_le_one (by omega)
  have hu_le : |16 * η 0| ≤ 8 := by
    have htri : |16 * η 0 / η 2| ≤ |16 * η 0 / η 2 - coneSlopeCenter K a| +
        |coneSlopeCenter K a| := by
      simpa using abs_add_le (16 * η 0 / η 2 - coneSlopeCenter K a) (coneSlopeCenter K a)
    have h3K : 3 / (K : ℝ) ≤ 1 := (div_le_one hKpos).mpr (by linarith)
    have h1 : |16 * η 0| = |16 * η 0 / η 2| * η 2 := by
      rw [abs_div, abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne']
    nlinarith
  rw [mem_hypersurfaceVerticalNbhd_iff, Real.sqrt_sq (by positivity)]
  have hproj0 : hypersurfaceHorizProj (splitEuclideanCLE 2 1 η).1 0 = η 0 := rfl
  have hlast : (splitEuclideanCLE 2 1 η).1 (Fin.last 1) = η 1 := rfl
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · rw [Subsingleton.elim i 0, hproj0]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)] at hu_le
    exact abs_le.mp (by linarith)
  · rw [Subsingleton.elim i 0, hproj0]
    have hdiff : η 0 - (v₀ / 16) * coneSlopeCenter K a =
        (η 2 * (16 * η 0 / η 2 - coneSlopeCenter K a) +
          (η 2 - v₀) * coneSlopeCenter K a) / 16 := by
      field_simp [hv_pos.ne']; ring
    have h1 : |η 0 - (v₀ / 16) * coneSlopeCenter K a| ≤ 1 / (K : ℝ) := by
      rw [hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
      have htri := abs_add_le (η 2 * (16 * η 0 / η 2 - coneSlopeCenter K a))
        ((η 2 - v₀) * coneSlopeCenter K a)
      rw [abs_mul, abs_mul, abs_of_pos hv_pos] at htri
      have hinv_le : ((K : ℝ) ^ 2)⁻¹ ≤ 1 / (K : ℝ) := by
        rw [one_div, inv_le_inv₀ (sq_pos_of_pos hKpos) hKpos]; nlinarith
      have hb1 : η 2 * |16 * η 0 / η 2 - coneSlopeCenter K a| ≤ 12 / (K : ℝ) := by
        have hm := mul_le_mul hv_hi hslope (abs_nonneg _) (by norm_num)
        have h12 : 4 * (3 / (K : ℝ)) = 12 / (K : ℝ) := by ring
        linarith
      have hb2 : |η 2 - v₀| * |coneSlopeCenter K a| ≤ 1 / (K : ℝ) :=
        (mul_le_mul hη_slab hs_le (abs_nonneg _) (by positivity)).trans (by linarith)
      have hsum13 : 12 / (K : ℝ) + 1 / (K : ℝ) ≤ 16 / (K : ℝ) := by
        have : 12 / (K : ℝ) + 1 / (K : ℝ) = 13 / (K : ℝ) := by ring
        rw [this]; exact div_le_div_of_nonneg_right (by norm_num) hKpos.le
      have h16eq : (16 / (K : ℝ)) / 16 = 1 / (K : ℝ) := by ring
      exact (div_le_div_of_nonneg_right htri (by norm_num)).trans (by linarith)
    have htri2 : |η 0 - c 0| ≤ |η 0 - (v₀ / 16) * coneSlopeCenter K a| +
        |(v₀ / 16) * coneSlopeCenter K a - c 0| := by
      simpa using abs_add_le (η 0 - (v₀ / 16) * coneSlopeCenter K a)
        ((v₀ / 16) * coneSlopeCenter K a - c 0)
    have h18 : 1 / (K : ℝ) + 8 / (K : ℝ) = 9 / (K : ℝ) := by ring
    have hpos16 : 0 ≤ 16 / (K : ℝ) := by positivity
    have h9 : 9 / (K : ℝ) ≤ 16 / (K : ℝ) := div_le_div_of_nonneg_right (by norm_num) hKpos.le
    have hA16 : 16 / (K : ℝ) ≤ (A + 1) * (16 / (K : ℝ)) / 2 := by nlinarith
    linarith
  · rw [hlast, hproj0]
    have halg : η 1 - (1 / 2 : ℝ) * (η 0) ^ 2 =
        (v₀ / 256) * ((256 / v₀) * η 1 - (16 * η 0) ^ 2 / (2 * η 2)) +
          ((16 * η 0) ^ 2 * (v₀ - η 2)) / (512 * η 2) := by
      field_simp [hv₀_pos.ne', hv_pos.ne']; ring
    rw [halg]
    have htri := abs_add_le
      ((v₀ / 256) * ((256 / v₀) * η 1 - (16 * η 0) ^ 2 / (2 * η 2)))
      (((16 * η 0) ^ 2 * (v₀ - η 2)) / (512 * η 2))
    have ht1 : |(v₀ / 256) * ((256 / v₀) * η 1 - (16 * η 0) ^ 2 / (2 * η 2))| ≤
        A * ((K : ℝ) ^ 2)⁻¹ := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < v₀ / 256)]
      exact (mul_le_mul (by linarith [hv₀.2] : v₀ / 256 ≤ 1) hvert (abs_nonneg _) zero_le_one).trans
        (by rw [one_mul])
    have ht2 : |((16 * η 0) ^ 2 * (v₀ - η 2)) / (512 * η 2)| ≤ ((K : ℝ) ^ 2)⁻¹ := by
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 512 * η 2), abs_sub_comm]
      have hnum : |16 * η 0| ^ 2 * |η 2 - v₀| ≤ 64 * ((K : ℝ) ^ 2)⁻¹ :=
        mul_le_mul (by nlinarith [abs_nonneg (16 * η 0)]) hη_slab (abs_nonneg _) (by norm_num)
      exact (div_le_div₀ (by positivity) hnum (by norm_num) (by linarith : (128 : ℝ) ≤
        512 * η 2)).trans
        (by linarith [show 0 ≤ ((K : ℝ) ^ 2)⁻¹ by positivity])
    have hrew : (16 / (K : ℝ)) ^ 2 = 256 * ((K : ℝ) ^ 2)⁻¹ := by
      rw [div_pow, div_eq_mul_inv]; norm_num
    rw [hrew]
    nlinarith [show 0 ≤ ((K : ℝ) ^ 2)⁻¹ by positivity]

private theorem decoupling_partitionExtend_l2 {α β : Type*} {d : ℕ}
    {S : Finset α} {P : Finset β} {ι : α → β} (hι : Set.InjOn ι S)
    (hmem : ∀ a ∈ S, ι a ∈ P) (g : α → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {p C : ℝ}
    (hb : HypersurfaceDecouplingBound P (bourgainDemeterPartitionExtend S ι g) p 2 C) :
    HypersurfaceDecouplingBound S g p 2 C := by
  rw [hypersurfaceDecouplingBound_iff] at hb ⊢
  have hsum : (∑ a ∈ S, (g a : EuclideanSpace ℝ (Fin d) → ℂ)) =
      ∑ b ∈ P, (bourgainDemeterPartitionExtend S ι g b : EuclideanSpace ℝ (Fin d) → ℂ) := by
    have h1 := bourgainDemeterPartitionExtend_sum_eq hι hmem g
    ext x
    simpa only [Finset.sum_apply, sum_apply] using
      (congr_arg (fun F : 𝓢(_, ℂ) ↦ F x) h1).symm
  have hrhs : ∑ b ∈ P,
        eLpNorm (bourgainDemeterPartitionExtend S ι g b : _ → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ) =
      ∑ a ∈ S, eLpNorm (g a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
    classical
    calc ∑ b ∈ P, eLpNorm (bourgainDemeterPartitionExtend S ι g b : _ → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)
        = ∑ b ∈ S.image ι, eLpNorm (bourgainDemeterPartitionExtend S ι g b : _ → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
          symm
          refine Finset.sum_subset (Finset.image_subset_iff.mpr hmem) fun b _ hnot ↦ ?_
          rw [bourgainDemeterPartitionExtend_eq_zero_of_forall_ne g
            (fun a ha heq ↦ hnot (Finset.mem_image.mpr ⟨a, ha, heq⟩))]
          change eLpNorm (0 : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) = 0
          rw [eLpNorm_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
      _ = ∑ a ∈ S, eLpNorm (bourgainDemeterPartitionExtend S ι g (ι a) : _ → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
          Finset.sum_image (fun a₁ ha₁ a₂ ha₂ h ↦ hι ha₁ ha₂ h)
      _ = ∑ a ∈ S, eLpNorm (g a : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) :=
          Finset.sum_congr rfl fun a ha ↦ by rw [bourgainDemeterPartitionExtend_apply_mem hι g ha]
  rw [hsum, ← hrhs]; exact hb

private theorem fubini_slice_l2_decoupling_local {ι : Type*} {n₁ n₂ : ℕ} (𝓣 : Finset ι)
    (f : ι → 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ)) {p C : ℝ} (hp2 : 2 ≤ p)
    (hslice : ∀ x₂ : EuclideanSpace ℝ (Fin n₂),
      HypersurfaceDecouplingBound 𝓣 (fun c ↦ sepSchSlice x₂ (f c)) p 2 C) :
    HypersurfaceDecouplingBound 𝓣 f p 2 C := by
  rw [hypersurfaceDecouplingBound_iff]
  have hp : 0 < p := by linarith
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have htoReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hmp : MeasurePreserving (splitEuclideanCLE n₁ n₂).symm (volume.prod volume) volume :=
    (measurePreserving_splitEuclideanCLE n₁ n₂).symm
      (splitEuclideanCLE n₁ n₂).toHomeomorph.toMeasurableEquiv
  have hslice_eq : ∀ (g : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ))
      (x₂ : EuclideanSpace ℝ (Fin n₂)),
      eLpNorm (sepSchSlice x₂ g : EuclideanSpace ℝ (Fin n₁) → ℂ) (ENNReal.ofReal p) volume ^ p =
        ∫⁻ x₁, ‖g ((splitEuclideanCLE n₁ n₂).symm (x₁, x₂))‖ₑ ^ p := fun g x₂ ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        (sepSchSlice x₂ g).continuous.aestronglyMeasurable, htoReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]; rfl
  have hlhs_pow : ∀ g : 𝓢(EuclideanSpace ℝ (Fin (n₁ + n₂)), ℂ),
      eLpNorm (g : EuclideanSpace ℝ (Fin (n₁ + n₂)) → ℂ) (ENNReal.ofReal p) volume ^ p =
        ∫⁻ x₂, eLpNorm (sepSchSlice x₂ g : _ → ℂ) (ENNReal.ofReal p) volume ^ p := fun g ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 ENNReal.ofReal_ne_top
        g.continuous.aestronglyMeasurable, htoReal,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
      ← hmp.lintegral_comp_emb (splitEuclideanCLE n₁ n₂).symm.toHomeomorph.measurableEmbedding,
      lintegral_prod_symm (fun z ↦ ‖g ((splitEuclideanCLE n₁ n₂).symm z)‖ₑ ^ p)
        (((g.continuous.eNorm.measurable.pow_const p).comp
          (splitEuclideanCLE n₁ n₂).symm.continuous.measurable)).aemeasurable]
    exact lintegral_congr fun x₂ ↦ (hslice_eq g x₂).symm
  let G : ι → EuclideanSpace ℝ (Fin n₂) → ℝ := fun c x₂ ↦
    ((eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ) (ENNReal.ofReal p) volume).toReal) ^ 2
  have hG_eNorm : ∀ c x₂, ‖G c x₂‖ₑ =
      eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun c x₂ ↦ by
    dsimp only [G]
    rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (((sepSchSlice x₂ (f c)).memLp _
        (ENNReal.ofReal_pos.mpr (by linarith)).ne' volume).eLpNorm_lt_top.ne),
      ENNReal.rpow_two]
  have hG_meas : ∀ c, Measurable (G c) := fun c ↦ by
    have hp_meas : Measurable fun x₂ ↦
        eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ) (ENNReal.ofReal p) volume ^ p := by
      simp_rw [hslice_eq (f c)]
      exact (((f c).continuous.comp
        (splitEuclideanCLE n₁ n₂).symm.continuous).eNorm.measurable.pow_const
          p).lintegral_prod_left'
    have h1 : (fun x₂ ↦ eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ) (ENNReal.ofReal p) volume) =
        fun x₂ ↦ (eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ) (ENNReal.ofReal p) volume ^ p) ^ (1 / p) :=
      funext fun _ ↦ by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
    exact (ENNReal.measurable_toReal.comp (h1 ▸ hp_meas.pow_const (1 / p))).pow_const 2
  have hp2_pos : 0 < p / 2 := by linarith
  have hp2_ne0 : ENNReal.ofReal (p / 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hp2_pos).ne'
  have hp2_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (p / 2) := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : (1 : ℝ) ≤ p / 2)
  have htoReal2 : (ENNReal.ofReal (p / 2)).toReal = p / 2 := ENNReal.toReal_ofReal hp2_pos.le
  have hG_norm : ∀ c, eLpNorm (G c) (ENNReal.ofReal (p / 2)) volume =
      eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) := fun c ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2_ne0 ENNReal.ofReal_ne_top
        (hG_meas c).aestronglyMeasurable, htoReal2]
    have hint : ∫⁻ x₂, ‖G c x₂‖ₑ ^ (p / 2) =
        eLpNorm (f c : _ → ℂ) (ENNReal.ofReal p) volume ^ p := by
      rw [hlhs_pow (f c)]
      exact lintegral_congr fun x₂ ↦ by
        rw [hG_eNorm, ← ENNReal.rpow_mul, show (2 : ℝ) * (p / 2) = p by ring]
    rw [hint, ← ENNReal.rpow_mul, show p * (1 / (p / 2)) = 2 by field_simp [hp.ne']]
  have hslice_pow : ∀ x₂, eLpNorm (sepSchSlice x₂ (∑ c ∈ 𝓣, f c) : _ → ℂ)
        (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal C ^ p * ‖(∑ c ∈ 𝓣, G c) x₂‖ₑ ^ (p / 2) := fun x₂ ↦ by
    have hsc : (sepSchSlice x₂ (∑ c ∈ 𝓣, f c) : _ → ℂ) =
        ∑ c ∈ 𝓣, (sepSchSlice x₂ (f c) : _ → ℂ) := by ext x₁; simp [sepSchSlice_apply]
    have hsumG : ‖(∑ c ∈ 𝓣, G c) x₂‖ₑ = ∑ c ∈ 𝓣, ‖G c x₂‖ₑ := by
      rw [Finset.sum_apply, Real.eNorm_eq_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      exact Finset.sum_congr rfl fun _ _ ↦ (Real.eNorm_eq_ofReal (sq_nonneg _)).symm
    rw [hsc, hsumG]
    calc _ ≤ (ENNReal.ofReal C * (∑ c ∈ 𝓣, eLpNorm (sepSchSlice x₂ (f c) : _ → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p :=
          ENNReal.rpow_le_rpow ((hypersurfaceDecouplingBound_iff).mp (hslice x₂)) hp.le
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul,
            show (1 / 2 : ℝ) * p = p / 2 by ring]
          congr 2; exact Finset.sum_congr rfl fun c _ ↦ (hG_eNorm c x₂).symm
  have hpow : eLpNorm (∑ c ∈ 𝓣, (f c : _ → ℂ)) (ENNReal.ofReal p) volume ^ p ≤
      ENNReal.ofReal C ^ p * ∫⁻ x₂, ‖(∑ c ∈ 𝓣, G c) x₂‖ₑ ^ (p / 2) := by
    rw [show (∑ c ∈ 𝓣, (f c : _ → ℂ)) = ((∑ c ∈ 𝓣, f c : 𝓢(_, ℂ)) : _ → ℂ) by ext x; simp,
      hlhs_pow]
    exact (lintegral_mono hslice_pow).trans_eq
      (lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top))
  have hroot := ENNReal.rpow_le_rpow hpow (by positivity : (0 : ℝ) ≤ 1 / p)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  have htri := eLpNorm_sum_le (s := 𝓣) (f := G) (μ := volume) hp2_ge1
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2_ne0 ENNReal.ofReal_ne_top
      (Finset.aestronglyMeasurable_sum 𝓣 fun c _ ↦ (hG_meas c).aestronglyMeasurable),
    htoReal2] at htri
  have hhalf := ENNReal.rpow_le_rpow htri (by positivity : (0 : ℝ) ≤ 1 / 2)
  rw [← ENNReal.rpow_mul, show (1 / (p / 2)) * (1 / 2) = 1 / p by field_simp [hp.ne']] at hhalf
  refine hroot.trans (mul_le_mul_right (hhalf.trans_eq ?_) (ENNReal.ofReal C))
  congr 1; exact Finset.sum_congr rfl fun c _ ↦ hG_norm c

private theorem cone_slab_single_step_decoupling {ε' A : ℝ} (hε' : 0 < ε') (hA : 1 ≤ A) :
    ∃ C_step : ℝ, 0 < C_step ∧ ∀ (K : ℕ), 100 ≤ K →
      ∀ v₀ ∈ Set.Icc (1 / 8 : ℝ) 5,
      ∀ g : Fin K → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        (∀ a : Fin K, ∀ ξ ∈ tsupport (𝓕 (g a : EuclideanSpace ℝ (Fin 3) → ℂ)),
          ξ ∈ coneSectorNbhd (coneSlopeCenter K a) (3 / (K : ℝ)) (((K : ℝ) ^ 2)⁻¹) A ∧
            |ξ 1 - v₀| ≤ ((K : ℝ) ^ 2)⁻¹) →
        HypersurfaceDecouplingBound Finset.univ g 6 2 (C_step * (K : ℝ) ^ (2 * ε')) := by
  obtain ⟨C_dec, hC_dec, hpar_raw⟩ :=
    bourgainDemeter_curve_c2_l2_decoupling_aux hε' (by norm_num : (2 : ℝ) ≤ 6) le_rfl
      zero_le_one zero_lt_one (by linarith : 1 ≤ A + 1)
  have hpar : ∀ δ : ℝ, 0 < δ → δ < 1 →
      ∀ 𝓣 : Finset (EuclideanSpace ℝ (Fin 1)), IsHypersurfaceCubeTiling 1 (Real.sqrt δ) 𝓣 →
        ∀ f : EuclideanSpace ℝ (Fin 1) → 𝓢(EuclideanSpace ℝ (Fin 2), ℂ),
          IsHypersurfaceDecouplingSupported (fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2) δ (A + 1) 𝓣 f →
          HypersurfaceDecouplingBound 𝓣 f 6 2 (C_dec * δ ^ (-ε')) :=
    fun δ hδ0 hδ1 𝓣 h𝓣 f hf ↦ (hypersurfaceDecouplingBound_iff).mpr
      (hpar_raw δ hδ0 hδ1 (fun t ↦ (1 / 2 : ℝ) * t ^ 2)
        isNonvanishingC2CurveOnUnitInterval_half_sq 𝓣 h𝓣 f hf)
  refine ⟨Real.sqrt (2048 : ℝ) * C_dec, by positivity, fun K hK v₀ hv₀ g hsupp ↦ ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hv₀_pos : 0 < v₀ := by linarith [hv₀.1]
  set r : ℝ := 16 / (K : ℝ)
  set δ_par : ℝ := r ^ 2
  have hr_pos : 0 < r := by positivity
  have hr_lt1 : r < 1 := (div_lt_one hKpos).mpr (by linarith)
  have hδ_pos : 0 < δ_par := sq_pos_of_pos hr_pos
  have hδ_lt1 : δ_par < 1 := by nlinarith
  have hsqrt_δ : Real.sqrt δ_par = r := Real.sqrt_sq hr_pos.le
  set 𝓣 : Finset (EuclideanSpace ℝ (Fin 1)) := hypersurfaceGridTiling 1 r
  have h𝓣 : IsHypersurfaceCubeTiling 1 (Real.sqrt δ_par) 𝓣 := by
    rw [hsqrt_δ]; exact isHypersurfaceCubeTiling_hypersurfaceGridTiling 1 hr_pos hr_lt1.le
  have hex_tile : ∀ a : Fin K, ∃ c ∈ 𝓣,
      |(v₀ / 16) * coneSlopeCenter K a - c 0| ≤ 8 / (K : ℝ) := fun a ↦ by
    let pt : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (v₀ / 16) * coneSlopeCenter K a
    have hpt : pt ∈ unitFreqCube 1 := fun i ↦ by
      have hs : |coneSlopeCenter K a| ≤ 1 := abs_coneSlopeCenter_le_one (by omega)
      refine abs_le.mp ?_
      change |(v₀ / 16) * coneSlopeCenter K a| ≤ 1
      rw [abs_mul, abs_of_pos (by positivity : 0 < v₀ / 16)]; nlinarith [hv₀.2]
    obtain ⟨c, hc𝓣, hcube⟩ := Set.mem_iUnion₂.mp ((isHypersurfaceCubeTiling_iff.mp h𝓣).2.1 hpt)
    refine ⟨c, hc𝓣, ?_⟩
    have h0 := hcube 0
    rw [hsqrt_δ] at h0
    simpa [pt, r, show (16 / (K : ℝ)) / 2 = 8 / (K : ℝ) by ring] using h0
  choose ι hι_mem hι_dist using hex_tile
  let L := coneSlabParabolaCLE v₀ hv₀_pos
  let remOf : Fin K → Fin 2048 := fun a ↦ ⟨a.val % 2048, Nat.mod_lt _ (by norm_num)⟩
  have hclass : ∀ rem : Fin 2048,
      HypersurfaceDecouplingBound (Finset.univ.filter fun a : Fin K ↦ remOf a = rem)
        g 6 2 (C_dec * δ_par ^ (-ε')) := fun rem ↦ by
    set S_rem : Finset (Fin K) := Finset.univ.filter fun a : Fin K ↦ remOf a = rem
    have hι_inj : Set.InjOn ι S_rem := fun a₁ ha₁ a₂ ha₂ heq ↦ by
      have hm₁ : a₁.val % 2048 = rem.val := congr_arg Fin.val (Finset.mem_filter.mp ha₁).2
      have hm₂ : a₂.val % 2048 = rem.val := congr_arg Fin.val (Finset.mem_filter.mp ha₂).2
      have hd1 := hι_dist a₁; rw [heq] at hd1; have hd2 := hι_dist a₂
      have htri : |(v₀ / 16) * (coneSlopeCenter K a₁ - coneSlopeCenter K a₂)| ≤ 16 / (K : ℝ) := by
        have hsub : (v₀ / 16) * (coneSlopeCenter K a₁ - coneSlopeCenter K a₂) =
            ((v₀ / 16) * coneSlopeCenter K a₁ - ι a₂ 0) -
              ((v₀ / 16) * coneSlopeCenter K a₂ - ι a₂ 0) := by ring
        have h88 : 8 / (K : ℝ) + 8 / (K : ℝ) = 16 / (K : ℝ) := by ring
        rw [hsub]; exact (abs_sub _ _).trans (by linarith)
      have hsc : coneSlopeCenter K a₁ - coneSlopeCenter K a₂ =
          2 * ((a₁.val : ℝ) - (a₂.val : ℝ)) / (K : ℝ) := by simp only [coneSlopeCenter_def]; ring
      rw [hsc, abs_mul, abs_of_pos (by positivity : 0 < v₀ / 16), abs_div, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hKpos] at htri
      have hdiff_real : |(a₁.val : ℝ) - (a₂.val : ℝ)| ≤ 1024 := by
        have hmul := mul_le_mul_of_nonneg_right htri hKpos.le
        rw [div_mul_cancel₀ _ hKpos.ne', mul_div_assoc', div_mul_cancel₀ _ hKpos.ne'] at hmul
        nlinarith [hv₀.1, abs_nonneg ((a₁.val : ℝ) - (a₂.val : ℝ))]
      rw [abs_le] at hdiff_real
      have h1 : (a₁.val : ℤ) - (a₂.val : ℤ) ≤ 1024 := by exact_mod_cast hdiff_real.2
      have h2 : -1024 ≤ (a₁.val : ℤ) - (a₂.val : ℤ) := by exact_mod_cast hdiff_real.1
      exact Fin.ext (by omega)
    let h : Fin K → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) := fun a ↦ sepSchFreqAff L 0 (g a)
    let H : EuclideanSpace ℝ (Fin 1) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
      bourgainDemeterPartitionExtend S_rem ι h
    have hH_dec : HypersurfaceDecouplingBound 𝓣 H 6 2 (C_dec * δ_par ^ (-ε')) := by
      refine fubini_slice_l2_decoupling_local (n₁ := 2) (n₂ := 1) 𝓣 H (by norm_num) fun x₂ ↦ ?_
      refine hpar δ_par hδ_pos hδ_lt1 𝓣 h𝓣 (fun c ↦ sepSchSlice x₂ (H c)) fun c _ ↦ ?_
      dsimp only [H]
      rcases bourgainDemeterPartitionExtend_eq_or_zero S_rem ι h c with ⟨⟨a, rfl⟩, hHc⟩ | hHc
      · rw [hHc]
        refine tsupp_four_sepSchSlice_sub x₂ (h a.val)
          (isClosed_hypersurfaceVerticalNbhd_of_continuous (by fun_prop) _
            ((unitFreqCube_eq_hypersurfaceCube 1 ▸ isClosed_hypersurfaceCube 0 2).inter
              (isClosed_hypersurfaceCube _ _)))
          fun η hη ↦ ?_
        have hsub := tsupport_fourier_schwartzFreqAffine_subset L 0 (g a.val) hη
        simp only [Set.mem_preimage, add_zero] at hsub
        have ⟨hcone, hslab⟩ := hsupp a.val (L η) hsub
        exact cone_slab_single_step_support hK hA hv₀ a.val (hι_dist a.val) hcone hslab
      · rw [hHc]
        have hzero : sepSchSlice x₂ (0 : 𝓢(EuclideanSpace ℝ (Fin (2 + 1)), ℂ)) = 0 := by
          ext x₁; simp [sepSchSlice_apply]
        have hF0 : 𝓕 ((0 : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) : _ → ℂ) = 0 := by
          ext ξ
          rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_zero]
          rfl
        rw [hzero, hF0, tsupport_zero]; exact Set.empty_subset _
    exact hypersurfaceDecouplingBound_freqAffine L 0 g (by norm_num)
      (decoupling_partitionExtend_l2 hι_inj (fun a _ ↦ hι_mem a) h hH_dec)
  have houter : HypersurfaceDecouplingBound (Finset.univ : Finset (Fin 2048))
      (fun rem ↦ ∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ remOf a = rem), g a)
      6 2 (Real.sqrt (2048 : ℝ)) := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      decoupling_trivial_l2 (Finset.univ : Finset (Fin 2048))
        (fun rem ↦ ∑ a ∈ Finset.univ.filter (fun a : Fin K ↦ remOf a = rem), g a)
        (by norm_num : (1 : ℝ) ≤ 6)
  refine (decoupling_fiber_l2 Finset.univ Finset.univ remOf (fun _ _ ↦ Finset.mem_univ _) g
    (Real.sqrt_nonneg _) houter (fun rem _ ↦ hclass rem)).mono_const ?_
  have hδ_pow : δ_par ^ (-ε') ≤ (K : ℝ) ^ (2 * ε') := by
    have hdiv : δ_par = (16 : ℝ) ^ (2 : ℝ) * ((K : ℝ) ^ (2 : ℝ))⁻¹ := by
      simp [δ_par, r, div_pow, div_eq_mul_inv]
    rw [hdiv, Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (by positivity),
      ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hKpos.le, ← Real.rpow_neg hKpos.le]
    have h16 : (16 : ℝ) ^ ((2 : ℝ) * -ε') ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
    have heq : -((2 : ℝ) * -ε') = 2 * ε' := by ring
    rw [heq]; nlinarith [Real.rpow_nonneg hKpos.le (2 * ε')]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ_pow hC_dec.le) (Real.sqrt_nonneg _)

/-! ### Section 5: $m$-Step $K$-Adic Induction on a Fixed Radial Slab -/

private lemma coneSlopeCenter_mul_pow {K j : ℕ} (hK : 1 ≤ K) (a : Fin K) (b : Fin (K ^ j)) :
    coneSlopeCenter K a + (K : ℝ)⁻¹ * coneSlopeCenter (K ^ j) b =
      coneSlopeCenter (K ^ (j + 1))
        ⟨a.val * K ^ j + b.val, by
          calc a.val * K ^ j + b.val < a.val * K ^ j + K ^ j := Nat.add_lt_add_left b.isLt _
            _ = (a.val + 1) * K ^ j := by ring
            _ ≤ K * K ^ j := Nat.mul_le_mul_right _ a.isLt
            _ = K ^ (j + 1) := by ring⟩ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  simp only [coneSlopeCenter_def, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, pow_succ']
  field_simp [hKpos.ne', (pow_ne_zero j hKpos.ne')]; ring

private lemma coneShearRescaleCLE_symm_coord1 (s₀ σ : ℝ) (hσ : 0 < σ)
    (η : EuclideanSpace ℝ (Fin 3)) :
    (coneShearRescaleCLE s₀ σ hσ).symm η 1 = η 1 := rfl

private def kadicEmb {K j : ℕ} (a : Fin K) (b : Fin (K ^ j)) : Fin (K ^ (j + 1)) :=
  ⟨a.val * K ^ j + b.val, by
    calc a.val * K ^ j + b.val < a.val * K ^ j + K ^ j := Nat.add_lt_add_left b.isLt _
      _ = (a.val + 1) * K ^ j := by ring
      _ ≤ K * K ^ j := Nat.mul_le_mul_right _ a.isLt
      _ = K ^ (j + 1) := by ring⟩

private theorem cone_slab_kadic_rescale {A v₀ C : ℝ} {K j : ℕ} (hK : 100 ≤ K)
    (ih : ∀ g : Fin (K ^ j) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (∀ idx : Fin (K ^ j), ∀ ξ ∈ tsupport (𝓕 (g idx : EuclideanSpace ℝ (Fin 3) → ℂ)),
        ξ ∈ coneSectorNbhd (coneSlopeCenter (K ^ j) idx) (3 / ((K ^ j : ℕ) : ℝ))
          ((((K ^ j : ℕ) : ℝ) ^ 2)⁻¹) A ∧
          |ξ 1 - v₀| ≤ ((K : ℝ) ^ 2)⁻¹) →
      HypersurfaceDecouplingBound Finset.univ g 6 2 C)
    (g : Fin (K ^ (j + 1)) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ idx : Fin (K ^ (j + 1)), ∀ ξ ∈ tsupport (𝓕 (g idx : EuclideanSpace ℝ (Fin 3) → ℂ)),
      ξ ∈ coneSectorNbhd (coneSlopeCenter (K ^ (j + 1)) idx) (3 / ((K ^ (j + 1) : ℕ) : ℝ))
        ((((K ^ (j + 1) : ℕ) : ℝ) ^ 2)⁻¹) A ∧
        |ξ 1 - v₀| ≤ ((K : ℝ) ^ 2)⁻¹)
    (a : Fin K) :
    HypersurfaceDecouplingBound Finset.univ (fun b : Fin (K ^ j) ↦ g (kadicEmb a b)) 6 2 C := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1 : 1 ≤ K := by omega
  have hKj_pos : 0 < K ^ j := pow_pos (by omega) j
  have hKj_rpos : (0 : ℝ) < ((K ^ j : ℕ) : ℝ) := by exact_mod_cast hKj_pos
  have hpow : ((K ^ (j + 1) : ℕ) : ℝ) = (K : ℝ) * ((K ^ j : ℕ) : ℝ) := by
    rw [pow_succ', Nat.cast_mul]
  let L_a := (coneShearRescaleCLE (coneSlopeCenter K a) (K : ℝ)⁻¹ (inv_pos.mpr hKpos)).symm
  refine hypersurfaceDecouplingBound_freqAffine L_a 0 _ (by norm_num) ?_
  refine ih (fun b ↦ sepSchFreqAff L_a 0 (g (kadicEmb a b))) fun b η hη ↦ ?_
  have hsub := tsupport_fourier_schwartzFreqAffine_subset L_a 0 (g (kadicEmb a b)) hη
  simp only [Set.mem_preimage, add_zero] at hsub
  obtain ⟨hcone, hslab⟩ := hsupp (kadicEmb a b) (L_a η) hsub
  refine ⟨?_, ?_⟩
  · have hcenter : coneSlopeCenter K a + (K : ℝ)⁻¹ * coneSlopeCenter (K ^ j) b =
        coneSlopeCenter (K ^ (j + 1)) (kadicEmb a b) := coneSlopeCenter_mul_pow hK1 a b
    have hwidth : 3 / ((K ^ (j + 1) : ℕ) : ℝ) = (K : ℝ)⁻¹ * (3 / ((K ^ j : ℕ) : ℝ)) := by
      rw [hpow]; field_simp [hKpos.ne', hKj_rpos.ne']
    have hthick : (((K ^ (j + 1) : ℕ) : ℝ) ^ 2)⁻¹ =
        ((K : ℝ)⁻¹) ^ 2 * (((K ^ j : ℕ) : ℝ) ^ 2)⁻¹ := by
      rw [hpow, mul_pow, inv_pow, mul_inv]
    have hcone' : L_a η ∈ coneSectorNbhd
        (coneSlopeCenter K a + (K : ℝ)⁻¹ * coneSlopeCenter (K ^ j) b)
        ((K : ℝ)⁻¹ * (3 / ((K ^ j : ℕ) : ℝ)))
        (((K : ℝ)⁻¹) ^ 2 * (((K ^ j : ℕ) : ℝ) ^ 2)⁻¹) A := by
      rwa [hcenter, ← hwidth, ← hthick]
    exact (coneShearRescaleCLE_symm_mem_coneSectorNbhd_iff (inv_pos.mpr hKpos)).mp hcone'
  · dsimp only [L_a] at hslab
    rwa [coneShearRescaleCLE_symm_coord1] at hslab

private lemma kadicEmb_val {K j : ℕ} (a : Fin K) (b : Fin (K ^ j)) :
    (kadicEmb a b).val = a.val * K ^ j + b.val := rfl

private theorem cone_slab_kadic_bij {C : ℝ} {K j : ℕ} (hK : 100 ≤ K)
    (g : Fin (K ^ (j + 1)) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (φ : Fin (K ^ (j + 1)) → Fin K)
    (hφ : ∀ idx : Fin (K ^ (j + 1)), (φ idx).val = idx.val / K ^ j)
    (a : Fin K)
    (hga_dec : HypersurfaceDecouplingBound Finset.univ
      (fun b : Fin (K ^ j) ↦ g (kadicEmb a b)) 6 2 C) :
    HypersurfaceDecouplingBound (Finset.univ.filter fun idx : Fin (K ^ (j + 1)) ↦ φ idx = a)
      g 6 2 C := by
  have hKj_pos : 0 < K ^ j := pow_pos (by omega) j
  let e : Fin (K ^ (j + 1)) → Fin (K ^ j) := fun idx ↦ ⟨idx.val % K ^ j, Nat.mod_lt _ hKj_pos⟩
  have he_inj : ∀ idx₁ ∈ Finset.univ.filter (fun idx ↦ φ idx = a),
      ∀ idx₂ ∈ Finset.univ.filter (fun idx ↦ φ idx = a), e idx₁ = e idx₂ → idx₁ = idx₂ := by
    intro idx₁ h₁ idx₂ h₂ hmod
    have hd₁ : idx₁.val / K ^ j = a.val := by
      rw [← hφ idx₁]; exact congrArg Fin.val (Finset.mem_filter.mp h₁).2
    have hd₂ : idx₂.val / K ^ j = a.val := by
      rw [← hφ idx₂]; exact congrArg Fin.val (Finset.mem_filter.mp h₂).2
    have hm : idx₁.val % K ^ j = idx₂.val % K ^ j := congrArg Fin.val hmod
    exact Fin.ext (by rw [← Nat.div_add_mod idx₁.val (K ^ j), ← Nat.div_add_mod idx₂.val (K ^ j),
      hd₁, hd₂, hm])
  have he_surj : ∀ b : Fin (K ^ j),
      ∃ idx ∈ Finset.univ.filter (fun idx ↦ φ idx = a), e idx = b := by
    intro b
    refine ⟨kadicEmb a b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩, Fin.ext ?_⟩
    · rw [hφ (kadicEmb a b), kadicEmb_val, mul_comm, Nat.mul_add_div hKj_pos,
        Nat.div_eq_of_lt b.isLt, add_zero]
    · change (kadicEmb a b).val % K ^ j = b.val
      rw [kadicEmb_val, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
  have hfg : ∀ idx ∈ Finset.univ.filter (fun idx ↦ φ idx = a), g idx = g (kadicEmb a (e idx)) := by
    intro idx hidx
    have hd : idx.val / K ^ j = a.val := by
      rw [← hφ idx]; exact congrArg Fin.val (Finset.mem_filter.mp hidx).2
    refine congrArg g (Fin.ext ?_)
    rw [kadicEmb_val]
    change idx.val = a.val * K ^ j + idx.val % K ^ j
    rw [← hd, mul_comm, Nat.div_add_mod]
  exact decoupling_of_bij_l2 (fun idx _ ↦ e idx) (fun _ _ ↦ Finset.mem_univ _) he_inj
    (fun b _ ↦ by obtain ⟨idx, hidx, heq⟩ := he_surj b; exact ⟨idx, hidx, heq⟩)
    g (fun b ↦ g (kadicEmb a b)) hfg hga_dec

private theorem cone_slab_kadic_decoupling {ε' A C_step : ℝ}
    (hC_step : 0 < C_step) (hA : 1 ≤ A) {K : ℕ} (hK : 100 ≤ K)
    {v₀ : ℝ}
    (hstep : ∀ g : Fin K → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (∀ a : Fin K, ∀ ξ ∈ tsupport (𝓕 (g a : EuclideanSpace ℝ (Fin 3) → ℂ)),
        ξ ∈ coneSectorNbhd (coneSlopeCenter K a) (3 / (K : ℝ)) (((K : ℝ) ^ 2)⁻¹) A ∧
          |ξ 1 - v₀| ≤ ((K : ℝ) ^ 2)⁻¹) →
      HypersurfaceDecouplingBound Finset.univ g 6 2 (C_step * (K : ℝ) ^ (2 * ε'))) :
    ∀ j : ℕ, ∀ g : Fin (K ^ j) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
      (∀ idx : Fin (K ^ j), ∀ ξ ∈ tsupport (𝓕 (g idx : EuclideanSpace ℝ (Fin 3) → ℂ)),
        ξ ∈ coneSectorNbhd (coneSlopeCenter (K ^ j) idx) (3 / ((K ^ j : ℕ) : ℝ))
          ((((K ^ j : ℕ) : ℝ) ^ 2)⁻¹) A ∧
          |ξ 1 - v₀| ≤ ((K : ℝ) ^ 2)⁻¹) →
      HypersurfaceDecouplingBound Finset.univ g 6 2
        ((C_step * (K : ℝ) ^ (2 * ε')) ^ j) := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK1 : 1 ≤ K := by omega
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  intro j
  induction j with
  | zero =>
    intro g _
    have h0 : (C_step * (K : ℝ) ^ (2 * ε')) ^ 0 = 1 := pow_zero _
    rw [h0]
    exact bourgainDemeter_cone_l2_decoupling_six_one g
  | succ j ih =>
    intro g hsupp
    have hKj_pos : 0 < K ^ j := pow_pos (by omega) j
    let φ : Fin (K ^ (j + 1)) → Fin K := fun idx ↦
      ⟨idx.val / K ^ j, Nat.div_lt_of_lt_mul (by
        have hlt : idx.val < K ^ j * K := by simpa [pow_succ] using idx.isLt
        exact hlt)⟩
    have houter : HypersurfaceDecouplingBound Finset.univ
        (fun a ↦ ∑ idx ∈ Finset.univ.filter (fun idx ↦ φ idx = a), g idx) 6 2
        (C_step * (K : ℝ) ^ (2 * ε')) := by
      refine hstep _ fun a ξ hξ ↦ ?_
      obtain ⟨idx, hidx_mem, hξ_idx⟩ :=
        Set.mem_iUnion₂.mp (tsupport_fourier_sum_subset _ g hξ)
      have hdiv : idx.val / K ^ j = a.val := congr_arg Fin.val (Finset.mem_filter.mp hidx_mem).2
      let b : Fin (K ^ j) := ⟨idx.val % K ^ j, Nat.mod_lt _ hKj_pos⟩
      have hidx_eq : idx = ⟨a.val * K ^ j + b.val, by
          have : a.val * K ^ j + b.val = idx.val := by
            dsimp [b]; rw [← hdiv, mul_comm]; exact Nat.div_add_mod idx.val (K ^ j)
          omega⟩ := Fin.ext (by
            dsimp [b]; rw [← hdiv, mul_comm]; exact (Nat.div_add_mod idx.val (K ^ j)).symm)
      have hcenter := coneSlopeCenter_mul_pow hK1 a b; rw [← hidx_eq] at hcenter
      obtain ⟨hcone, hslab⟩ := hsupp idx ξ hξ_idx
      rw [mem_coneSectorNbhd_iff] at hcone
      refine ⟨⟨hcone.1, ?_, ?_⟩, hslab⟩
      · have htri : |ξ 0 / ξ 1 - coneSlopeCenter K a| ≤
            |ξ 0 / ξ 1 - coneSlopeCenter (K ^ (j + 1)) idx| +
              |(K : ℝ)⁻¹ * coneSlopeCenter (K ^ j) b| := by
          have : ξ 0 / ξ 1 - coneSlopeCenter K a =
              (ξ 0 / ξ 1 - coneSlopeCenter (K ^ (j + 1)) idx) +
                (K : ℝ)⁻¹ * coneSlopeCenter (K ^ j) b := by linarith
          rw [this]; exact abs_add_le _ _
        rcases j with _ | j'
        · have hb0 : coneSlopeCenter (K ^ 0) b = 0 := by
            have hb_val : b.val = 0 := Nat.lt_one_iff.mp (by simpa [pow_zero] using b.isLt)
            rw [coneSlopeCenter_def, hb_val]; norm_num
          rw [hb0, mul_zero, abs_zero, add_zero] at htri
          simpa using htri.trans hcone.2.1
        · have hb_le : |coneSlopeCenter (K ^ (j' + 1)) b| ≤ 1 :=
            abs_coneSlopeCenter_le_one (Nat.one_le_pow _ K (by omega))
          have h2 : |(K : ℝ)⁻¹ * coneSlopeCenter (K ^ (j' + 1)) b| ≤ 1 / (K : ℝ) := by
            rw [abs_mul, abs_of_pos (inv_pos.mpr hKpos), one_div]; nlinarith [inv_pos.mpr hKpos]
          have h2le : (2 : ℝ) ≤ (K : ℝ) ^ (j' + 1) :=
            (by linarith : (2 : ℝ) ≤
              (K : ℝ)).trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero _))
          have h1 : 3 / ((K ^ (j' + 1 + 1) : ℕ) : ℝ) ≤ 2 / (K : ℝ) := by
            rw [Nat.cast_pow, pow_succ', div_le_div_iff₀ (by positivity) hKpos]; nlinarith
          have h21 : 2 / (K : ℝ) + 1 / (K : ℝ) = 3 / (K : ℝ) := by ring
          linarith [hcone.2.1]
      · refine hcone.2.2.trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        rw [inv_le_inv₀ (by positivity) (by positivity)]
        have hle : (K : ℝ) ≤ ((K ^ (j + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_pow]; exact le_self_pow₀ (by linarith) (Nat.succ_ne_zero j)
        nlinarith
    have hinner : ∀ a : Fin K,
        HypersurfaceDecouplingBound (Finset.univ.filter fun idx : Fin (K ^ (j + 1)) ↦ φ idx = a)
          g 6 2 ((C_step * (K : ℝ) ^ (2 * ε')) ^ j) := fun a ↦
      cone_slab_kadic_bij hK g φ (fun _ ↦ rfl) a (cone_slab_kadic_rescale hK ih g hsupp a)
    simpa [pow_succ'] using
      decoupling_fiber_l2 Finset.univ Finset.univ φ (fun _ _ ↦ Finset.mem_univ _) g
        (mul_nonneg hC_step.le (Real.rpow_nonneg hKpos.le _))
        houter (fun a _ ↦ hinner a)

/-! ### Section 6: Smooth 1D Partition of Unity in $\xi_1$ and $K^m$-Scale Decoupling -/

/-- Auxiliary 1D smooth bump equal to `1` on `[-3/4, 3/4]` and supported inside `(-7/8, 7/8)`. -/
private noncomputable def aux1DBump : ContDiffBump (0 : ℝ) where
  rIn := 3 / 4
  rOut := 7 / 8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth 1D partition-of-unity generator supported in `[-3/4, 3/4]` whose $\mathbb{Z}$-translates
sum identically to `1`. -/
private noncomputable def smoothUnitPart1D (t : ℝ) : ℝ :=
  std1DBump t / (std1DBump (t + 1) + std1DBump t + std1DBump (t - 1) + (1 - aux1DBump t))

private lemma std1DBump_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) :
    (std1DBump t : ℝ) = 0 := by
  by_contra hne
  have hlt : ‖t‖ < 3 / 4 := by
    simpa [std1DBump, Metric.mem_ball] using
      std1DBump.support_eq.subset (Function.mem_support.mpr hne)
  rw [Real.norm_eq_abs] at hlt; linarith

private lemma std1DBump_eq_one_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) :
    (std1DBump t : ℝ) = 1 :=
  std1DBump.one_of_mem_closedBall
    (by simpa [std1DBump, Metric.mem_closedBall, Real.norm_eq_abs, one_div] using ht)

private lemma smoothUnitPart1D_denom_ge_one (t : ℝ) :
    1 ≤ std1DBump (t + 1) + std1DBump t + std1DBump (t - 1) + (1 - aux1DBump t) := by
  have h0 : 0 ≤ (std1DBump (t + 1) : ℝ) := std1DBump.nonneg
  have h1 : 0 ≤ (std1DBump t : ℝ) := std1DBump.nonneg
  have h2 : 0 ≤ (std1DBump (t - 1) : ℝ) := std1DBump.nonneg
  have h3 : 0 ≤ 1 - (aux1DBump t : ℝ) := sub_nonneg.mpr aux1DBump.le_one
  by_cases ht1 : |t| ≤ 1
  · by_cases hmid : |t| ≤ 1 / 2
    · rw [std1DBump_eq_one_of_abs_le hmid]; linarith
    · push Not at hmid
      rcases le_or_gt 0 t with hpos | hneg
      · rw [abs_of_nonneg hpos] at ht1 hmid
        rw [std1DBump_eq_one_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩ : |t - 1| ≤ 1 / 2)]
        linarith
      · rw [abs_of_neg hneg] at ht1 hmid
        rw [std1DBump_eq_one_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩ : |t + 1| ≤ 1 / 2)]
        linarith
  · push Not at ht1
    have haux0 : (aux1DBump t : ℝ) = 0 := by
      by_contra hne
      have hlt : ‖t‖ < 7 / 8 := by
        simpa [aux1DBump, Metric.mem_ball] using
          aux1DBump.support_eq.subset (Function.mem_support.mpr hne)
      rw [Real.norm_eq_abs] at hlt; linarith
    rw [haux0]; linarith

private lemma smoothUnitPart1D_contDiff : ContDiff ℝ ∞ smoothUnitPart1D := by
  unfold smoothUnitPart1D
  have hstd : ContDiff ℝ ∞ (fun t : ℝ ↦ (std1DBump t : ℝ)) := std1DBump.contDiff
  have haux : ContDiff ℝ ∞ (fun t : ℝ ↦ (aux1DBump t : ℝ)) := aux1DBump.contDiff
  exact hstd.div
    ((((hstd.comp (contDiff_id.add contDiff_const)).add hstd).add
      (hstd.comp (contDiff_id.sub contDiff_const))).add (contDiff_const.sub haux))
    (fun t ↦ (lt_of_lt_of_le zero_lt_one (smoothUnitPart1D_denom_ge_one t)).ne')

private lemma smoothUnitPart1D_eq_zero_of_abs_ge {t : ℝ} (ht : 3 / 4 ≤ |t|) :
    smoothUnitPart1D t = 0 := by
  simp [smoothUnitPart1D, std1DBump_eq_zero_of_abs_ge ht]

private lemma smoothUnitPart1D_sum_eq_one (t : ℝ) (J : Finset ℤ)
    (hJ : ∀ n : ℤ, |t - (n : ℝ)| ≤ 3 / 4 → n ∈ J) :
    ∑ n ∈ J, smoothUnitPart1D (t - (n : ℝ)) = 1 := by
  set S : ℝ := ∑ m ∈ J, (std1DBump (t - (m : ℝ)) : ℝ)
  have hS_ge_one : 1 ≤ S := by
    let k : ℤ := ⌊t + 1 / 2⌋
    have hk_le : (k : ℝ) ≤ t + 1 / 2 := Int.floor_le (t + 1 / 2)
    have hk_gt : t + 1 / 2 - 1 < (k : ℝ) := Int.sub_one_lt_floor (t + 1 / 2)
    have hk_abs : |t - (k : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc (1 : ℝ) = (std1DBump (t - (k : ℝ)) : ℝ) := (std1DBump_eq_one_of_abs_le hk_abs).symm
      _ ≤ S := Finset.single_le_sum (f := fun m : ℤ ↦ (std1DBump (t - (m : ℝ)) : ℝ))
          (fun _ _ ↦ std1DBump.nonneg) (hJ k (by linarith))
  have hterm : ∀ n ∈ J,
      smoothUnitPart1D (t - (n : ℝ)) = (std1DBump (t - (n : ℝ)) : ℝ) / S := fun n _ ↦ by
    by_cases hn : 3 / 4 ≤ |t - (n : ℝ)|
    · rw [smoothUnitPart1D_eq_zero_of_abs_ge hn, std1DBump_eq_zero_of_abs_ge hn, zero_div]
    · push Not at hn
      have haux1 : (aux1DBump (t - (n : ℝ)) : ℝ) = 1 :=
        aux1DBump.one_of_mem_closedBall (by
          simpa [aux1DBump, Metric.mem_closedBall, Real.norm_eq_abs] using hn.le)
      have hden_eq :
          (std1DBump (t - (n : ℝ) + 1) : ℝ) + std1DBump (t - (n : ℝ)) +
              std1DBump (t - (n : ℝ) - 1) + (1 - aux1DBump (t - (n : ℝ))) = S := by
        rw [haux1, sub_self, add_zero]
        have hrew : (std1DBump (t - (n : ℝ) + 1) : ℝ) + std1DBump (t - (n : ℝ)) +
            std1DBump (t - (n : ℝ) - 1) =
            ∑ m ∈ ({n - 1, n, n + 1} : Finset ℤ), (std1DBump (t - (m : ℝ)) : ℝ) := by
          have h1 : n - 1 ≠ n := by omega
          have h2 : n - 1 ≠ n + 1 := by omega
          have h3 : n ≠ n + 1 := by omega
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, h1, h2, h3,
            or_self, not_false_eq_true, Finset.sum_singleton, Int.cast_sub, Int.cast_add,
            Int.cast_one]
          ring_nf
        rw [hrew]
        let U : Finset ℤ := J ∪ {n - 1, n, n + 1}
        have hSJ : S = ∑ m ∈ U, (std1DBump (t - (m : ℝ)) : ℝ) :=
          Finset.sum_subset Finset.subset_union_left fun m _ hmJ ↦
            std1DBump_eq_zero_of_abs_ge (by
              by_contra hlt; push Not at hlt; exact hmJ (hJ m hlt.le))
        have hS3 : ∑ m ∈ ({n - 1, n, n + 1} : Finset ℤ), (std1DBump (t - (m : ℝ)) : ℝ) =
            ∑ m ∈ U, (std1DBump (t - (m : ℝ)) : ℝ) :=
          Finset.sum_subset Finset.subset_union_right fun m _ hm3 ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm3
            have hge2 : (2 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
              have hdist : (2 : ℤ) ≤ |m - n| := by
                rcases le_or_gt 0 (m - n) with h | h
                · rw [abs_of_nonneg h]; omega
                · rw [abs_of_neg h]; omega
              exact_mod_cast hdist
            have htri : |(m : ℝ) - (n : ℝ)| ≤ |t - (n : ℝ)| + |t - (m : ℝ)| := by
              have : (m : ℝ) - (n : ℝ) = (t - (n : ℝ)) - (t - (m : ℝ)) := by ring
              rw [this]; exact abs_sub _ _
            exact std1DBump_eq_zero_of_abs_ge (by linarith)
        rw [hSJ, hS3]
      unfold smoothUnitPart1D; rw [hden_eq]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, div_self (by linarith)]

private lemma slabMotherMult_hasCompactSupport :
    HasCompactSupport (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ((std1DBump (ξ 0) : ℝ) : ℂ) * ((smoothUnitPart1D (ξ 1) : ℝ) : ℂ) *
        ((std1DBump (ξ 2) : ℝ) : ℂ)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt 3)).of_isClosed_subset
      (isClosed_hypersurfaceCube 0 (3 / 2)) fun x hx ↦ ?_) ?_
  · rw [Metric.mem_closedBall, dist_zero_right]
    refine nonneg_le_nonneg_of_sq_le_sq (Real.sqrt_nonneg 3) ?_
    rw [← sq, Real.mul_self_sqrt (by norm_num), EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ ∑ _ : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
            have hi : |x i| ≤ 3 / 4 := by
              simpa [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hx i
            rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (x i)]
      _ = 3 := by simp
  · intro x hx i
    rw [Function.mem_support] at hx
    fin_cases i
    · by_contra hgt; push Not at hgt
      exact hx (by simp [std1DBump_eq_zero_of_abs_ge (by
        simpa [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hgt.le)])
    · by_contra hgt; push Not at hgt
      exact hx (by simp [smoothUnitPart1D_eq_zero_of_abs_ge (by
        simpa [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hgt.le)])
    · by_contra hgt; push Not at hgt
      exact hx (by simp [std1DBump_eq_zero_of_abs_ge (by
        simpa [show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] using hgt.le)])

private lemma slabMotherMult_contDiff :
    ContDiff ℝ ∞ (fun ξ : EuclideanSpace ℝ (Fin 3) ↦
      ((std1DBump (ξ 0) : ℝ) : ℂ) * ((smoothUnitPart1D (ξ 1) : ℝ) : ℂ) *
        ((std1DBump (ξ 2) : ℝ) : ℂ)) :=
  ((Complex.ofRealCLM.contDiff.comp ((std1DBump.contDiff (n := (⊤ : ℕ∞))).comp
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff)).mul
    (Complex.ofRealCLM.contDiff.comp (smoothUnitPart1D_contDiff.comp
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff))).mul
    (Complex.ofRealCLM.contDiff.comp ((std1DBump.contDiff (n := (⊤ : ℕ∞))).comp
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff))

/-- Mother 3D Schwartz multiplier for the radial slab partition of unity. -/
private noncomputable def slabMotherMult : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  slabMotherMult_hasCompactSupport.toSchwartzMap slabMotherMult_contDiff

/-- Invertible diagonal scaling for radial-slab multipliers at scale $K$ and aperture $A$. -/
private noncomputable def slabScaleCLE (A : ℝ) (hA : 1 ≤ A) (K : ℕ) (hK : 100 ≤ K) :
    EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (K : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hKpos.ne'
  have hR : 0 < 2 * (128 + A) := by linarith
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦ WithLp.toLp 2 ![ξ 0 / 32, (K : ℝ) ^ 2 * ξ 1, ξ 2 / (2 * (128 + A))],
      invFun := fun η ↦ WithLp.toLp 2 ![32 * η 0, ((K : ℝ) ^ 2)⁻¹ * η 1, (2 * (128 + A)) * η 2],
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring,
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring,
      left_inv := fun ξ ↦ by
        ext i; fin_cases i
        · change 32 * (ξ 0 / 32) = ξ 0; ring
        · change ((K : ℝ) ^ 2)⁻¹ * ((K : ℝ) ^ 2 * ξ 1) = ξ 1; field_simp [hK2]
        · change 2 * (128 + A) * (ξ 2 / (2 * (128 + A))) = ξ 2; field_simp [hR.ne'],
      right_inv := fun η ↦ by
        ext i; fin_cases i
        · change 32 * η 0 / 32 = η 0; ring
        · change (K : ℝ) ^ 2 * (((K : ℝ) ^ 2)⁻¹ * η 1) = η 1; field_simp [hK2]
        · change 2 * (128 + A) * η 2 / (2 * (128 + A)) = η 2; field_simp [hR.ne'] }

private noncomputable def slabMult (A : ℝ) (hA : 1 ≤ A) (K : ℕ) (hK : 100 ≤ K) (n : ℤ) :
    𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
  schwartzAffine (slabScaleCLE A hA K hK) (WithLp.toLp 2 ![0, -(n : ℝ), 0]) slabMotherMult

private lemma slabMult_apply (A : ℝ) (hA : 1 ≤ A) (K : ℕ) (hK : 100 ≤ K) (n : ℤ)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    slabMult A hA K hK n ξ =
      ((std1DBump (ξ 0 / 32) : ℝ) : ℂ) *
        ((smoothUnitPart1D ((K : ℝ) ^ 2 * ξ 1 - (n : ℝ)) : ℝ) : ℂ) *
        ((std1DBump (ξ 2 / (2 * (128 + A))) : ℝ) : ℂ) := by
  simp only [slabMult, schwartzAffine_apply]
  change ((std1DBump (ξ 0 / 32 + 0) : ℝ) : ℂ) *
      ((smoothUnitPart1D ((K : ℝ) ^ 2 * ξ 1 + -(n : ℝ)) : ℝ) : ℂ) *
      ((std1DBump (ξ 2 / (2 * (128 + A)) + 0) : ℝ) : ℂ) = _
  simp [sub_eq_add_neg]

private lemma tsupport_slabMult_subset_slab (A : ℝ) (hA : 1 ≤ A) (K : ℕ) (hK : 100 ≤ K) (n : ℤ)
    {ξ : EuclideanSpace ℝ (Fin 3)}
    (hξ : ξ ∈ tsupport (slabMult A hA K hK n : EuclideanSpace ℝ (Fin 3) → ℂ)) :
    |ξ 1 - (n : ℝ) / (K : ℝ) ^ 2| ≤ ((K : ℝ) ^ 2)⁻¹ := by
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  have hsub : tsupport (slabMult A hA K hK n : EuclideanSpace ℝ (Fin 3) → ℂ) ⊆
      {x : EuclideanSpace ℝ (Fin 3) | |(K : ℝ) ^ 2 * x 1 - (n : ℝ)| ≤ 3 / 4} := by
    refine closure_minimal (fun x hx ↦ ?_)
      (isClosed_Iic.preimage (continuous_abs.comp
        ((continuous_const.mul (PiLp.continuous_apply 2 _ (1 : Fin 3))).sub continuous_const)))
    rw [Function.mem_support, slabMult_apply] at hx
    change |(K : ℝ) ^ 2 * x 1 - (n : ℝ)| ≤ 3 / 4
    by_contra hgt; push Not at hgt
    exact hx (by simp [smoothUnitPart1D_eq_zero_of_abs_ge hgt.le])
  have h1 : |(K : ℝ) ^ 2 * ξ 1 - (n : ℝ)| ≤ 3 / 4 := hsub hξ
  have heq : ξ 1 - (n : ℝ) / (K : ℝ) ^ 2 = ((K : ℝ) ^ 2 * ξ 1 - (n : ℝ)) / (K : ℝ) ^ 2 := by
    field_simp [hK2.ne']
  rw [heq, abs_div, abs_of_pos hK2, ← one_div]
  exact div_le_div_of_nonneg_right (by linarith) hK2.le

private lemma schwartzFreqMult_sum_left {ι : Type*} {d : ℕ} (J : Finset ι)
    (m : ι → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    schwartzFreqMult (∑ n ∈ J, m n) f = ∑ n ∈ J, schwartzFreqMult (m n) f := by
  have hF : (𝓕 (schwartzFreqMult (∑ n ∈ J, m n) f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) =
      𝓕 (∑ n ∈ J, schwartzFreqMult (m n) f) := by
    ext ξ
    rw [fourier_schwartzFreqMult_apply, sum_apply, Finset.sum_mul]
    change _ = (SchwartzMap.fourierTransformCLM ℂ
      (∑ n ∈ J, schwartzFreqMult (m n) f)) ξ
    rw [map_sum, sum_apply]
    exact Finset.sum_congr rfl fun n _ ↦ (fourier_schwartzFreqMult_apply (m n) f ξ).symm
  simpa only [FourierTransform.fourierInv_fourier_eq] using
    congr_arg (𝓕⁻ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) → 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) hF

private theorem cone_kadic_decoupling {ε' A : ℝ} (hε' : 0 < ε') (hA : 1 ≤ A)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ (K : ℕ), 100 ≤ K →
      ∀ g : Fin (K ^ m) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        (∀ idx : Fin (K ^ m), ∀ ξ ∈ tsupport (𝓕 (g idx : EuclideanSpace ℝ (Fin 3) → ℂ)),
          ξ ∈ coneSectorNbhd (coneSlopeCenter (K ^ m) idx) (3 / ((K ^ m : ℕ) : ℝ))
            ((((K ^ m : ℕ) : ℝ) ^ 2)⁻¹) A) →
        HypersurfaceDecouplingBound Finset.univ g 6 2
          (C₄ * (K : ℝ) ^ (2 + 2 * (m : ℝ) * ε')) := by
  obtain ⟨C_step, hC_step, hstep⟩ := cone_slab_single_step_decoupling hε' hA
  set C_mult : ℝ := max 1 (∫ z, ‖(𝓕⁻ slabMotherMult : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖)
  have hC_mult_pos : 0 < C_mult := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨5 * C_step ^ m * C_mult, by positivity, fun K hK g hsupp ↦ ?_⟩
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hK100 : (100 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK2 : (0 : ℝ) < (K : ℝ) ^ 2 := sq_pos_of_pos hKpos
  let n_lo : ℤ := (K : ℤ) ^ 2 / 4 - 1
  let n_hi : ℤ := 4 * (K : ℤ) ^ 2 + 1
  let J : Finset ℤ := Finset.Icc n_lo n_hi
  have hJ_card : (J.card : ℝ) ≤ 5 * (K : ℝ) ^ 2 := by
    have hnat : J.card ≤ 5 * K ^ 2 := by
      rw [Int.card_Icc]
      have hK_le : (100 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK
      have hdiv : 0 ≤ (K : ℤ) ^ 2 / 4 := Int.ediv_nonneg (sq_nonneg _) (by norm_num)
      have hbound : n_hi + 1 - n_lo ≤ (5 * K ^ 2 : ℕ) := by
        dsimp [n_lo, n_hi]; nlinarith
      omega
    exact_mod_cast hnat
  have hvn_mem : ∀ n ∈ J, (n : ℝ) / (K : ℝ) ^ 2 ∈ Set.Icc (1 / 8 : ℝ) 5 := fun n hn ↦ by
    rcases Finset.mem_Icc.mp hn with ⟨hlo, hhi⟩
    have hlo_r : (K : ℝ) ^ 2 - 7 ≤ 4 * (n : ℝ) := by
      have : (K : ℤ) ^ 2 - 7 ≤ 4 * n := by dsimp [n_lo] at hlo; omega
      exact_mod_cast this
    have hhi_r : (n : ℝ) ≤ 4 * (K : ℝ) ^ 2 + 1 := by exact_mod_cast hhi
    exact ⟨(le_div_iff₀ hK2).mpr (by nlinarith), (div_le_iff₀ hK2).mpr (by nlinarith)⟩
  let h : ℤ → Fin (K ^ m) → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ) :=
    fun n idx ↦ schwartzFreqMult (slabMult A hA K hK n) (g idx)
  have hsum_eq : ∀ idx ∈ (Finset.univ : Finset (Fin (K ^ m))), g idx = ∑ n ∈ J, h n idx :=
    fun idx _ ↦ by
      rw [← schwartzFreqMult_sum_left]; symm
      refine schwartzFreqMult_eq_self_of_eq_one_on_tsupport fun ξ hξ ↦ ?_
      have hcone := hsupp idx ξ hξ
      rw [mem_coneSectorNbhd_iff] at hcone
      rcases hcone with ⟨⟨hv_lo, hv_hi⟩, hslope, hvert⟩
      have hv_pos : 0 < ξ 1 := by linarith
      have hs_le : |coneSlopeCenter (K ^ m) idx| ≤ 1 :=
        abs_coneSlopeCenter_le_one (Nat.one_le_pow m K (by omega))
      have hKm_ge : (100 : ℝ) ≤ ((K ^ m : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        exact hK100.trans (le_self_pow₀ (by linarith) (by omega))
      have hu_le : |ξ 0| ≤ 8 := by
        have h3 : 3 / ((K ^ m : ℕ) : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        have htri : |ξ 0 / ξ 1| ≤ |ξ 0 / ξ 1 - coneSlopeCenter (K ^ m) idx| +
            |coneSlopeCenter (K ^ m) idx| := by
          simpa using abs_add_le (ξ 0 / ξ 1 - coneSlopeCenter (K ^ m) idx)
            (coneSlopeCenter (K ^ m) idx)
        have h1 : |ξ 0| = |ξ 0 / ξ 1| * ξ 1 := by
          rw [abs_div, abs_of_pos hv_pos, div_mul_cancel₀ _ hv_pos.ne']
        nlinarith
      have hw_le : |ξ 2| ≤ 128 + A := by
        have htri : |ξ 2| ≤ |ξ 2 - (ξ 0) ^ 2 / (2 * ξ 1)| + |(ξ 0) ^ 2 / (2 * ξ 1)| := by
          calc |ξ 2| = |(ξ 2 - (ξ 0) ^ 2 / (2 * ξ 1)) + (ξ 0) ^ 2 / (2 * ξ 1)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
        have hinv1 : ((((K ^ m : ℕ) : ℝ) ^ 2)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith)
        have hterm2 : |(ξ 0) ^ 2 / (2 * ξ 1)| ≤ 128 := by
          rw [abs_div, abs_pow, abs_of_pos (by linarith : 0 < 2 * ξ 1), div_le_iff₀ (by linarith)]
          nlinarith [abs_nonneg (ξ 0)]
        nlinarith [hvert]
      have h0_one : (std1DBump (ξ 0 / 32) : ℝ) = 1 := std1DBump_eq_one_of_abs_le
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith)
      have h2_one : (std1DBump (ξ 2 / (2 * (128 + A))) : ℝ) = 1 := std1DBump_eq_one_of_abs_le
        (by rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (128 + A)),
          div_le_iff₀ (by linarith)]; linarith)
      have hterm_eq : ∀ n ∈ J, slabMult A hA K hK n ξ =
          ((smoothUnitPart1D ((K : ℝ) ^ 2 * ξ 1 - (n : ℝ)) : ℝ) : ℂ) := fun n _ ↦ by
        rw [slabMult_apply, h0_one, h2_one]
        simp only [Complex.ofReal_one, one_mul, mul_one]
      rw [sum_apply, Finset.sum_congr rfl hterm_eq, ← Complex.ofReal_sum]
      have hpart : ∑ n ∈ J, smoothUnitPart1D ((K : ℝ) ^ 2 * ξ 1 - (n : ℝ)) = 1 := by
        refine smoothUnitPart1D_sum_eq_one ((K : ℝ) ^ 2 * ξ 1) J fun n hn ↦ ?_
        rw [abs_le] at hn
        refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
        · have h1r : 4 * (((K : ℤ) ^ 2 / 4 : ℤ) : ℝ) ≤ (K : ℝ) ^ 2 := by
            have h1z : 4 * ((K : ℤ) ^ 2 / 4) ≤ (K : ℤ) ^ 2 := by omega
            exact_mod_cast h1z
          have hint : n_lo < n + 1 := by
            exact_mod_cast (by dsimp [n_lo]; push_cast; nlinarith : ((n_lo : ℤ) : ℝ) < (n : ℝ) + 1)
          omega
        · have hint : n < n_hi + 1 := by
            exact_mod_cast (by dsimp [n_hi]; push_cast; nlinarith : (n : ℝ) < ((n_hi : ℤ) : ℝ) + 1)
          omega
      rw [hpart, Complex.ofReal_one]
  have hdec_n : ∀ n ∈ J, HypersurfaceDecouplingBound Finset.univ (h n) 6 2
      ((C_step * (K : ℝ) ^ (2 * ε')) ^ m) := fun n hn ↦
    cone_slab_kadic_decoupling hC_step hA hK (hstep K hK _ (hvn_mem n hn)) m (h n) fun idx ξ hξ ↦ by
      have hsub := tsupport_fourier_schwartzFreqMult_subset (slabMult A hA K hK n) (g idx) hξ
      exact ⟨hsupp idx ξ hsub.2, tsupport_slabMult_subset_slab A hA K hK n hsub.1⟩
  have hnorm_n : ∀ n ∈ J, ∀ idx ∈ (Finset.univ : Finset (Fin (K ^ m))),
      eLpNorm (h n idx : EuclideanSpace ℝ (Fin 3) → ℂ) (ENNReal.ofReal 6) volume ≤
        ENNReal.ofReal C_mult *
          eLpNorm (g idx : EuclideanSpace ℝ (Fin 3) → ℂ) (ENNReal.ofReal 6) volume :=
    fun n _ idx _ ↦ by
      have h1 := eLpNorm_schwartzFreqMult_le (slabMult A hA K hK n) (g idx)
        (p := ENNReal.ofReal 6) (by simp)
      have hker : ∫ z, ‖(𝓕⁻ (slabMult A hA K hK n) : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖ =
          ∫ z, ‖(𝓕⁻ slabMotherMult : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) z‖ :=
        integral_norm_fourierInv_schwartzAffine (slabScaleCLE A hA K hK) _ slabMotherMult
      rw [hker] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (le_max_right _ _))
        zero_le)
  refine (decoupling_decomp_l2 Finset.univ J g h (by norm_num : (1 : ℝ) ≤ 6)
    (pow_nonneg (mul_nonneg hC_step.le (Real.rpow_nonneg hKpos.le _)) m)
    hsum_eq hdec_n hnorm_n).mono_const ?_
  have hpow : (C_step * (K : ℝ) ^ (2 * ε')) ^ m =
      C_step ^ m * (K : ℝ) ^ (2 * (m : ℝ) * ε') := by
    rw [mul_pow, ← Real.rpow_natCast ((K : ℝ) ^ (2 * ε')) m, ← Real.rpow_mul hKpos.le]; ring_nf
  rw [hpow, Real.rpow_add hKpos, Real.rpow_two]
  have hpos_rhs : 0 ≤ C_step ^ m * (K : ℝ) ^ (2 * (m : ℝ) * ε') * C_mult := by positivity
  calc (J.card : ℝ) * (C_step ^ m * (K : ℝ) ^ (2 * (m : ℝ) * ε')) * C_mult
      = (J.card : ℝ) * (C_step ^ m * (K : ℝ) ^ (2 * (m : ℝ) * ε') * C_mult) := by ring
    _ ≤ (5 * (K : ℝ) ^ 2) * (C_step ^ m * (K : ℝ) ^ (2 * (m : ℝ) * ε') * C_mult) :=
        mul_le_mul_of_nonneg_right hJ_card hpos_rhs
    _ = 5 * C_step ^ m * C_mult * ((K : ℝ) ^ 2 * (K : ℝ) ^ (2 * (m : ℝ) * ε')) := by ring

/-! ### Section 7: General $N \ge 1$ Reduction and Main Decoupling Theorem -/

/-- **Bourgain–Demeter / Pramanik–Seeger $\ell^2(L^6(\mathbb{R}^3))$ decoupling for the truncated
light cone**: for every $\varepsilon > 0$ and $A \ge 1$, there exists $C > 0$ such that for all
$N \ge 1$ and every family $f : \mathrm{Fin}\,N \to \mathcal{S}(\mathbb{R}^3; \mathbb{C})$ with
$\mathrm{tsupport}(\widehat{f_i}) \subseteq \mathrm{coneSectorNbhd}(s_i, 2/N, N^{-2}, A)$,
$$
  \left\lVert \sum_{i \in \mathrm{Fin}\,N} f_i \right\rVert_{L^6(\mathbb{R}^3)}
  \le C N^{2\varepsilon}
    \left(\sum_{i \in \mathrm{Fin}\,N} \lVert f_i \rVert_{L^6(\mathbb{R}^3)}^2\right)^{1/2}.
$$ -/
theorem bourgainDemeter_cone_l2_decoupling_six {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N →
      ∀ f : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ),
        (∀ i : Fin N, tsupport (𝓕 (f i : EuclideanSpace ℝ (Fin 3) → ℂ)) ⊆
          coneSectorNbhd (coneSlopeCenter N i) (2 / (N : ℝ)) (((N : ℝ) ^ 2)⁻¹) A) →
        HypersurfaceDecouplingBound Finset.univ f 6 2 (C * (N : ℝ) ^ (2 * ε)) := by
  let ε' : ℝ := ε / 4
  have hε' : 0 < ε' := by positivity
  let m : ℕ := Nat.ceil (4 / ε) + 1
  have hm : 1 ≤ m := Nat.le_add_left 1 _
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hexp_le : 2 / (m : ℝ) + 2 * ε' ≤ 2 * ε := by
    have hm_ge : 4 / ε ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h4 : 4 ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm_ge
    have h2m : 2 / (m : ℝ) ≤ ε / 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
    dsimp [ε']; linarith
  obtain ⟨C₄, hC₄, hkadic⟩ := cone_kadic_decoupling hε' hA hm
  refine ⟨max ((10 : ℝ) ^ m) (C₄ * Real.sqrt ((2 : ℝ) ^ m)), by positivity,
    fun N hN f hsupp ↦ ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  by_cases hsmall : N < 100 ^ m
  · have htriv := decoupling_trivial_l2 Finset.univ f (p := 6) (by norm_num)
    simp only [Finset.card_univ, Fintype.card_fin] at htriv
    refine htriv.mono_const ?_
    have h1 : Real.sqrt (N : ℝ) ≤ (10 : ℝ) ^ m := Real.sqrt_le_iff.mpr ⟨by positivity, by
      have h100 : ((10 : ℝ) ^ m) ^ 2 = ((100 ^ m : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [h100]; exact_mod_cast hsmall.le⟩
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * ε) := Real.one_le_rpow hN1 (by positivity)
    nlinarith [le_max_left ((10 : ℝ) ^ m) (C₄ * Real.sqrt ((2 : ℝ) ^ m)),
      show (0 : ℝ) ≤ (10 : ℝ) ^ m by positivity]
  · push Not at hsmall
    let K : ℕ := Nat.floor ((N : ℝ) ^ (1 / (m : ℝ)))
    have hK_ge100 : 100 ≤ K := Nat.le_floor (by
      have hpow := Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hsmall : ((100 : ℝ) ^ m) ≤ (N : ℝ)) (by positivity : 0 ≤ 1 / (m : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        mul_one_div_cancel hm_pos.ne', Real.rpow_one] at hpow)
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hKm_le : K ^ m ≤ N := by
      have h2 := Real.rpow_le_rpow (Nat.cast_nonneg K)
        (Nat.floor_le (by positivity) : (K : ℝ) ≤ (N : ℝ) ^ (1 / (m : ℝ))) (Nat.cast_nonneg m)
      rw [Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
        one_div_mul_cancel hm_pos.ne', Real.rpow_one] at h2
      exact_mod_cast h2
    have hN_lt_2Km : N < 2 ^ m * K ^ m := by
      have h3 : (N : ℝ) ^ (1 / (m : ℝ)) < 2 * (K : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le
          (by linarith [show (1 : ℝ) ≤ (K : ℝ) by exact_mod_cast (by omega : 1 ≤ K)])
      have h4 := Real.rpow_lt_rpow (by positivity) h3 hm_pos
      rw [← Real.rpow_mul hNpos.le, one_div_mul_cancel hm_pos.ne', Real.rpow_one,
        Real.rpow_natCast, mul_pow] at h4
      exact_mod_cast h4
    set M : ℕ := K ^ m
    have hM_pos : 0 < M := pow_pos (by omega) m
    have hM_rpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    let β : Fin N → Fin M := fun i ↦
      ⟨((2 * i.val + 1) * M) / (2 * N), Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right
        (by omega : 2 * i.val + 1 < 2 * N) hM_pos)⟩
    have houter : HypersurfaceDecouplingBound Finset.univ
        (fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ β i = j), f i) 6 2
        (C₄ * (K : ℝ) ^ (2 + 2 * (m : ℝ) * ε')) := by
      refine hkadic K hK_ge100 _ fun j ξ hξ ↦ ?_
      obtain ⟨i, hi_mem, hξ_i⟩ := Set.mem_iUnion₂.mp (tsupport_fourier_sum_subset _ f hξ)
      have hβ : ((2 * i.val + 1) * M) / (2 * N) = j.val :=
        congr_arg Fin.val (Finset.mem_filter.mp hi_mem).2
      have hlo_r : 2 * (j.val : ℝ) * (N : ℝ) ≤ (2 * (i.val : ℝ) + 1) * (M : ℝ) := by
        have := Nat.div_mul_le_self ((2 * i.val + 1) * M) (2 * N); rw [hβ] at this
        exact_mod_cast (by linarith : 2 * j.val * N ≤ (2 * i.val + 1) * M)
      have hhi_r : (2 * (i.val : ℝ) + 1) * (M : ℝ) ≤ 2 * ((j.val : ℝ) + 1) * (N : ℝ) := by
        have := Nat.lt_mul_div_succ ((2 * i.val + 1) * M) (by omega : 0 < 2 * N); rw [hβ] at this
        exact_mod_cast (by linarith : (2 * i.val + 1) * M ≤ 2 * (j.val + 1) * N)
      have hcenter_diff : |coneSlopeCenter N i - coneSlopeCenter M j| ≤ 1 / (M : ℝ) := by
        rw [coneSlopeCenter_def, coneSlopeCenter_def, abs_le]
        have hNM : 0 < (N : ℝ) * (M : ℝ) := mul_pos hNpos hM_rpos
        constructor
        · have h1 : -(1 / (M : ℝ)) ≤
              (2 * (i.val : ℝ) + 1) / (N : ℝ) - (2 * (j.val : ℝ) + 1) / (M : ℝ) := by
            rw [div_sub_div _ _ hNpos.ne' hM_rpos.ne', ← neg_div, div_le_div_iff₀ hM_rpos hNM]
            nlinarith
          linarith
        · have h1 : (2 * (i.val : ℝ) + 1) / (N : ℝ) - (2 * (j.val : ℝ) + 1) / (M : ℝ) ≤
              1 / (M : ℝ) := by
            rw [div_sub_div _ _ hNpos.ne' hM_rpos.ne', div_le_div_iff₀ hNM hM_rpos]
            nlinarith
          linarith
      have hcone := hsupp i hξ_i
      rw [mem_coneSectorNbhd_iff] at hcone ⊢
      have hM_le_N : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hKm_le
      refine ⟨hcone.1, ?_, ?_⟩
      · have htri : |ξ 0 / ξ 1 - coneSlopeCenter M j| ≤
            |ξ 0 / ξ 1 - coneSlopeCenter N i| + |coneSlopeCenter N i - coneSlopeCenter M j| := by
          simpa using abs_add_le (ξ 0 / ξ 1 - coneSlopeCenter N i)
            (coneSlopeCenter N i - coneSlopeCenter M j)
        have h2NM : 2 / (N : ℝ) ≤ 2 / (M : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) hM_rpos hM_le_N
        have h21M : 2 / (M : ℝ) + 1 / (M : ℝ) = 3 / (M : ℝ) := by ring
        linarith [hcone.2.1]
      · exact hcone.2.2.trans
          (mul_le_mul_of_nonneg_left (inv_anti₀ (sq_pos_of_pos hM_rpos) (by nlinarith))
            (by linarith))
    have hinner : ∀ j : Fin M,
        HypersurfaceDecouplingBound (Finset.univ.filter fun i : Fin N ↦ β i = j)
          f 6 2 (Real.sqrt ((2 : ℝ) ^ m)) := fun j ↦ by
      set B := Finset.univ.filter fun i : Fin N ↦ β i = j
      refine (decoupling_trivial_l2 B f (by norm_num)).mono_const (Real.sqrt_le_sqrt ?_)
      have hcard : B.card ≤ 2 ^ m := by
        by_cases hne : B.Nonempty
        · let i₀ : Fin N := B.min' hne
          have hβ₀ : ((2 * i₀.val + 1) * M) / (2 * N) = j.val :=
            congr_arg Fin.val (Finset.mem_filter.mp (B.min'_mem hne)).2
          have hsub : B.image Fin.val ⊆ Finset.Ico i₀.val (i₀.val + 2 ^ m) := fun k hk ↦ by
            obtain ⟨i, hiB, rfl⟩ := Finset.mem_image.mp hk
            have hge : i₀.val ≤ i.val := B.min'_le i hiB
            have hβi : ((2 * i.val + 1) * M) / (2 * N) = j.val :=
              congr_arg Fin.val (Finset.mem_filter.mp hiB).2
            have hlo0 : 2 * j.val * N ≤ (2 * i₀.val + 1) * M := by
              have := Nat.div_mul_le_self ((2 * i₀.val + 1) * M) (2 * N); rw [hβ₀] at this; linarith
            have hhi1 : (2 * i.val + 1) * M < 2 * (j.val + 1) * N := by
              have := Nat.lt_mul_div_succ ((2 * i.val + 1) * M) (by omega : 0 < 2 * N)
              rw [hβi] at this; linarith
            have h1 : 2 * (i.val - i₀.val) * M < 2 * N := by
              have hadd : (2 * i₀.val + 1) * M + 2 * (i.val - i₀.val) * M =
                (2 * i.val + 1) * M := by
                have hs : i₀.val + (i.val - i₀.val) = i.val := Nat.add_sub_cancel' hge
                nlinarith
              nlinarith
            have hlt : i.val - i₀.val < 2 ^ m := Nat.lt_of_mul_lt_mul_right
              (by calc (i.val - i₀.val) * (2 * M) = 2 * (i.val - i₀.val) * M := by ring
                _ < 2 * N := h1
                _ < 2 * (2 ^ m * M) := Nat.mul_lt_mul_of_pos_left hN_lt_2Km (by norm_num)
                _ = 2 ^ m * (2 * M) := by ring)
            exact Finset.mem_Ico.mpr ⟨hge, by omega⟩
          calc B.card = (B.image Fin.val).card :=
                (Finset.card_image_of_injective B Fin.val_injective).symm
            _ ≤ (Finset.Ico i₀.val (i₀.val + 2 ^ m)).card := Finset.card_le_card hsub
            _ = 2 ^ m := by simp
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
      exact_mod_cast hcard
    refine (decoupling_fiber_l2 Finset.univ Finset.univ β (fun _ _ ↦ Finset.mem_univ _) f
      (mul_nonneg hC₄.le (Real.rpow_nonneg hKpos.le _))
      houter (fun j _ ↦ hinner j)).mono_const ?_
    have hKpow : (K : ℝ) ^ (2 + 2 * (m : ℝ) * ε') ≤ (N : ℝ) ^ (2 * ε) := by
      have h1 : (K : ℝ) ^ (2 + 2 * (m : ℝ) * ε') =
          ((K : ℝ) ^ m) ^ (2 / (m : ℝ) + 2 * ε') := by
        rw [← Real.rpow_natCast (K : ℝ) m, ← Real.rpow_mul hKpos.le]
        congr 1; field_simp [hm_pos.ne']
      rw [h1]
      exact (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hKm_le) (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hN1 hexp_le)
    calc C₄ * (K : ℝ) ^ (2 + 2 * (m : ℝ) * ε') * Real.sqrt ((2 : ℝ) ^ m)
        = (C₄ * Real.sqrt ((2 : ℝ) ^ m)) * (K : ℝ) ^ (2 + 2 * (m : ℝ) * ε') := by ring
      _ ≤ max ((10 : ℝ) ^ m) (C₄ * Real.sqrt ((2 : ℝ) ^ m)) * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul (le_max_right _ _) hKpow (Real.rpow_nonneg hKpos.le _) (by positivity)

end PaperLib.MeasureTheory
