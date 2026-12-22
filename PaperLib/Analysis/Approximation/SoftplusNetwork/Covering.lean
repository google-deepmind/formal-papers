/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Approximation.SoftplusNetwork.Basic
public import Mathlib.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Topology.MetricSpace.UniformConvergence

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Volume-Packing Metric Entropy Tools and Parameter Lipschitz Bounds

Develops the general finite-dimensional metric-entropy machinery and uniform parameter-space
Lipschitz bounds for rescaled Softplus two-layer neural network classes on $[0, 1]^d$:

1. **General metric-entropy tools**:
   Haar-measure volume packing on any finite-dimensional real normed space giving
   $\mathcal{N}(\varepsilon, A) \le \mathcal{P}(\varepsilon, A) \le
   \lfloor (2R/\varepsilon + 1)^{\dim E} \rfloor$ for $A \subseteq \overline{B}(0, R)$, sharp 1D
   midpoint-grid bounds $\mathcal{N}(\varepsilon, [-R, R]) \le \lceil R/\varepsilon \rceil$,
   product and finite-power covering bounds, and Lipschitz image covering-number transfer.
2. **Parameter-metric Lipschitz bounds**:
   explicit coordinatewise and metric Lipschitz bounds for $p \mapsto u_p$, $p \mapsto \nabla u_p$,
   $p \mapsto u_p^2$ (constant $\Lambda_1 = 36B(5 + 8B)$), and
   $p \mapsto \|\nabla u_p\|^2 + V u_p^2$ (constant
   $\Lambda_2 = 64B^2 \tau + 8B + 36 V_{\max} B(5 + 8B)$) uniformly on `unitClosedCube d` into
   `unitClosedCube d →ᵤ ℝ`.

## Main declarations

* `SoftplusNetwork.packingNumber_le_of_subset_closedBall`,
  `SoftplusNetwork.coveringNumber_le_of_subset_closedBall`,
  `SoftplusNetwork.coveringNumber_Icc_neg_self_le`,
  `SoftplusNetwork.coveringNumber_prod_le`, `SoftplusNetwork.coveringNumber_pi_univ_le`,
  `SoftplusNetwork.coveringNumber_image_le_of_lipschitzOnWith`.
* `SoftplusNetwork.abs_eval_rescaledSoftplus_sub_le_coord`,
  `SoftplusNetwork.abs_eval_rescaledSoftplus_sub_le`,
  `SoftplusNetwork.norm_gradient_rescaledSoftplus_sub_le_coord`,
  `SoftplusNetwork.norm_gradient_rescaledSoftplus_sub_le`,
  `SoftplusNetwork.sqLipschitzConst`, `SoftplusNetwork.energyLipschitzConst`,
  `SoftplusNetwork.abs_sq_eval_rescaledSoftplus_sub_le`,
  `SoftplusNetwork.abs_energyDensity_eval_rescaledSoftplus_sub_le`,
  `SoftplusNetwork.uniformRestrict`,
  `SoftplusNetwork.lipschitzOnWith_uniformRestrict_sq`,
  `SoftplusNetwork.lipschitzOnWith_uniformRestrict_energyDensity`.

## References

* Nikola B. Kovachki, Samuel Lanthaler, Hrushikesh Mhaskar, *Data Complexity Estimates for
  Operator Learning*, arXiv:2405.15992 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal UniformConvergence

namespace SoftplusNetwork

open PaperLib.SoftplusNetwork

/-! ### 1. Volume-Packing, 1D Grid, Product, and Lipschitz Covering Bounds -/

section MetricEntropyTools

/-- Haar volume-packing bound on any subset of a closed ball $\overline{B}(0, R)$ in a
finite-dimensional real normed space $E$:
$\mathcal{P}(\varepsilon, A) \le \lfloor (2R/\varepsilon + 1)^{\dim E} \rfloor$. -/
theorem packingNumber_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hA : A ⊆ Metric.closedBall (0 : E) R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.packingNumber ε A ≤
      (Nat.floor ((2 * R / (ε : ℝ) + 1) ^ Module.finrank ℝ E) : ℕ∞) := by
  classical
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let μ : Measure E := Measure.addHaar
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  set N : ℕ := Nat.floor ((2 * R / (ε : ℝ) + 1) ^ Module.finrank ℝ E)
  have hfin_bound : ∀ S : Finset E, (S : Set E) ⊆ A → Metric.IsSeparated ε (S : Set E) →
      S.card ≤ N := by
    intro S hSA hSsep
    have hdisj : Set.PairwiseDisjoint (S : Set E) (fun x ↦ Metric.ball x ((ε : ℝ) / 2)) := by
      intro x hx y hy hxy
      rw [Function.onFun, Set.disjoint_left]
      intro z hzx hzy
      have hdist : dist x y < (ε : ℝ) := by
        calc dist x y ≤ dist x z + dist z y := dist_triangle x z y
          _ = dist z x + dist z y := by rw [dist_comm x z]
          _ < (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_lt_add hzx hzy
          _ = (ε : ℝ) := add_halves _
      have hsep : (ε : ℝ≥0∞) < edist x y := hSsep hx hy hxy
      rw [edist_dist] at hsep
      have hle : ENNReal.ofReal (dist x y) ≤ (ε : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hdist.le
      exact not_lt_of_ge hle hsep
    have hsub : (⋃ x ∈ S, Metric.ball x ((ε : ℝ) / 2)) ⊆ Metric.ball (0 : E) (R + (ε : ℝ) / 2) := by
      intro z hz
      rcases Set.mem_iUnion₂.mp hz with ⟨x, hxS, hzx⟩
      have hxR : dist x 0 ≤ R := Metric.mem_closedBall.mp (hA (hSA hxS))
      rw [Metric.mem_ball] at hzx ⊢
      calc dist z 0 ≤ dist z x + dist x 0 := dist_triangle z x 0
        _ < (ε : ℝ) / 2 + R := add_lt_add_of_lt_of_le hzx hxR
        _ = R + (ε : ℝ) / 2 := add_comm _ _
    have hmeas : (∑ x ∈ S, μ (Metric.ball x ((ε : ℝ) / 2))) ≤
        μ (Metric.ball (0 : E) (R + (ε : ℝ) / 2)) := by
      rw [← measure_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)]
      exact measure_mono hsub
    have hpos1 : (0 : ℝ) < (ε : ℝ) / 2 := half_pos hεR
    have hpos2 : (0 : ℝ) < R + (ε : ℝ) / 2 := by linarith
    simp_rw [Measure.addHaar_ball_of_pos μ _ hpos1] at hmeas
    rw [Measure.addHaar_ball_of_pos μ 0 hpos2, Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hmeas
    have hball_ne0 : μ (Metric.ball (0 : E) 1) ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
    have hball_ne_top : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
    have hcancel := (ENNReal.mul_le_mul_iff_left hball_ne0 hball_ne_top).mp hmeas
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcancel
    have hpow_pos : 0 < ((ε : ℝ) / 2) ^ Module.finrank ℝ E := pow_pos hpos1 _
    have hcard : (S.card : ℝ) ≤ (2 * R / (ε : ℝ) + 1) ^ Module.finrank ℝ E := by
      have hdiv := (le_div_iff₀ hpow_pos).mpr hcancel
      refine hdiv.trans_eq ?_
      rw [← div_pow]
      congr 1
      field_simp [hεR.ne']
    exact Nat.le_floor hcard
  simp only [Metric.packingNumber, iSup_le_iff]
  intro C hCA hCsep
  by_cases hCfin : C.Finite
  · rw [hCfin.encard_eq_coe_toFinset_card]
    exact Nat.cast_le.mpr (hfin_bound hCfin.toFinset (by simpa using hCA) (by simpa using hCsep))
  · exfalso
    obtain ⟨S, hSC, hScard⟩ := Set.Infinite.exists_subset_card_eq hCfin (N + 1)
    have hle := hfin_bound S (hSC.trans hCA) (hCsep.mono hSC)
    omega

/-- Haar volume-packing bound for internal `Metric.coveringNumber` on any subset of
$\overline{B}(0, R)$ in a finite-dimensional real normed space $E$. -/
theorem coveringNumber_le_of_subset_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {A : Set E} {R : ℝ} (hR : 0 ≤ R)
    (hA : A ⊆ Metric.closedBall (0 : E) R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε A ≤
      (Nat.floor ((2 * R / (ε : ℝ) + 1) ^ Module.finrank ℝ E) : ℕ∞) :=
  (Metric.coveringNumber_le_packingNumber ε A).trans
    (packingNumber_le_of_subset_closedBall hR hA hε)

/-- Sharp 1D midpoint-grid internal covering bound on $[-R, R]$:
$\mathcal{N}(\varepsilon, [-R, R]) \le \lceil R / \varepsilon \rceil$ for $R > 0$ and
$\varepsilon > 0$. -/
theorem coveringNumber_Icc_neg_self_le {R : ℝ} (hR : 0 < R) {ε : ℝ≥0} (hε : 0 < ε) :
    Metric.coveringNumber ε (Icc (-R) R) ≤ (Nat.ceil (R / (ε : ℝ)) : ℕ∞) := by
  classical
  have hεR : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
  set N : ℕ := Nat.ceil (R / (ε : ℝ))
  have hNpos : 0 < N := Nat.ceil_pos.mpr (div_pos hR hεR)
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNpos
  let pts : Fin N → ℝ := fun k ↦ -R + (2 * (k : ℝ) + 1) * R / (N : ℝ)
  let C : Finset ℝ := Finset.univ.image pts
  have hCsub : (C : Set ℝ) ⊆ Icc (-R) R := by
    intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k, _, rfl⟩
    have hk_lt : ((k : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have h1 : 0 ≤ (2 * (k : ℝ) + 1) * R / (N : ℝ) := by positivity
    have h2 : (2 * (k : ℝ) + 1) * R / (N : ℝ) ≤ 2 * R := by
      rw [div_le_iff₀ hNR]; nlinarith
    exact ⟨by linarith, by linarith⟩
  have hCcov : Metric.IsCover ε (Icc (-R) R) (C : Set ℝ) := by
    intro x hx
    let kNat : ℕ := min (N - 1) (Nat.floor ((x + R) * (N : ℝ) / (2 * R)))
    have hk_lt : kNat < N := (min_le_left _ _).trans_lt (Nat.sub_lt hNpos zero_lt_one)
    refine ⟨pts ⟨kNat, hk_lt⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem pts (Finset.mem_univ _)),
      ?_⟩
    change edist x (pts ⟨kNat, hk_lt⟩) ≤ (ε : ℝ≥0∞)
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have hRdivN : R / (N : ℝ) ≤ (ε : ℝ) := by
      rw [div_le_iff₀ hNR, mul_comm, ← div_le_iff₀ hεR]
      exact Nat.le_ceil (R / (ε : ℝ))
    have hdist_le : |x - pts ⟨kNat, hk_lt⟩| ≤ R / (N : ℝ) := by
      have h0 : 0 ≤ (x + R) * (N : ℝ) / (2 * R) := by
        have hx1 : 0 ≤ x + R := by linarith [hx.1]
        positivity
      by_cases hcase : Nat.floor ((x + R) * (N : ℝ) / (2 * R)) ≤ N - 1
      · have hk_eq : kNat = Nat.floor ((x + R) * (N : ℝ) / (2 * R)) := min_eq_right hcase
        have hlo : (kNat : ℝ) ≤ (x + R) * (N : ℝ) / (2 * R) := by
          rw [hk_eq]; exact Nat.floor_le h0
        have hhi : (x + R) * (N : ℝ) / (2 * R) < (kNat : ℝ) + 1 := by
          rw [hk_eq]; exact Nat.lt_floor_add_one _
        have hlo' : 2 * (kNat : ℝ) * R / (N : ℝ) ≤ x + R := by
          rw [div_le_iff₀ hNR]
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hlo
          linarith
        have hhi' : x + R ≤ 2 * ((kNat : ℝ) + 1) * R / (N : ℝ) := by
          rw [le_div_iff₀ hNR]
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hhi
          linarith
        have hlo'' : -(R / (N : ℝ)) ≤ x - pts ⟨kNat, hk_lt⟩ := by
          simp only [pts]; linarith [show (2 * (kNat : ℝ) + 1) * R / (N : ℝ) - R / (N : ℝ) =
            2 * (kNat : ℝ) * R / (N : ℝ) by ring]
        have hhi'' : x - pts ⟨kNat, hk_lt⟩ ≤ R / (N : ℝ) := by
          simp only [pts]; linarith [show (2 * (kNat : ℝ) + 1) * R / (N : ℝ) + R / (N : ℝ) =
            2 * ((kNat : ℝ) + 1) * R / (N : ℝ) by ring]
        exact abs_le.mpr ⟨hlo'', hhi''⟩
      · have hge : N ≤ Nat.floor ((x + R) * (N : ℝ) / (2 * R)) := by omega
        have hk_eq : kNat = N - 1 := min_eq_left (by omega)
        have hgeR : (N : ℝ) ≤ (x + R) * (N : ℝ) / (2 * R) :=
          (Nat.cast_le.mpr hge).trans (Nat.floor_le h0)
        have hxR : x = R := by
          have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * R)).mp hgeR
          nlinarith [hx.2]
        have hkR : (kNat : ℝ) = (N : ℝ) - 1 := by
          rw [hk_eq, Nat.cast_sub hNpos, Nat.cast_one]
        have hdiff : x - pts ⟨kNat, hk_lt⟩ = R / (N : ℝ) := by
          simp only [pts, hxR, hkR]
          field_simp [hNR.ne']
          ring
        rw [hdiff, abs_of_pos (div_pos hR hNR)]
    exact hdist_le.trans hRdivN
  calc Metric.coveringNumber ε (Icc (-R) R)
      ≤ (C : Set ℝ).encard := hCcov.coveringNumber_le_encard hCsub
    _ = (C.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard C
    _ ≤ (N : ℕ∞) := by
        exact_mod_cast (Finset.card_image_le.trans (by simp : Finset.univ.card ≤ N))

/-- Product covering-number inequality for the $\max$ product pseudometric:
$\mathcal{N}(\varepsilon, A \times B) \le \mathcal{N}(\varepsilon, A) \cdot
\mathcal{N}(\varepsilon, B)$. -/
theorem coveringNumber_prod_le {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (ε : ℝ≥0) (A : Set X) (B : Set Y) :
    Metric.coveringNumber ε (A ×ˢ B) ≤
      Metric.coveringNumber ε A * Metric.coveringNumber ε B := by
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · by_cases hB0 : Metric.coveringNumber ε B = 0
    · have hBe : B = ∅ := Metric.coveringNumber_eq_zero.mp hB0
      simp [hBe]
    · rw [hA, ENat.top_mul hB0]; exact le_top
  · by_cases hB : Metric.coveringNumber ε B = ⊤
    · by_cases hA0 : Metric.coveringNumber ε A = 0
      · have hAe : A = ∅ := Metric.coveringNumber_eq_zero.mp hA0
        simp [hAe]
      · rw [hB, ENat.mul_top hA0]; exact le_top
    · obtain ⟨CA, hCA_sub, _, hCA_cov, hCA_card⟩ :=
        Metric.exists_set_encard_eq_coveringNumber hA
      obtain ⟨CB, hCB_sub, _, hCB_cov, hCB_card⟩ :=
        Metric.exists_set_encard_eq_coveringNumber hB
      have hcov : Metric.IsCover ε (A ×ˢ B) (CA ×ˢ CB) := by
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        obtain ⟨cx, hcx, hdx⟩ := hCA_cov hx
        obtain ⟨cy, hcy, hdy⟩ := hCB_cov hy
        exact ⟨(cx, cy), ⟨hcx, hcy⟩, show edist (x, y) (cx, cy) ≤ (ε : ℝ≥0∞) from max_le hdx hdy⟩
      calc Metric.coveringNumber ε (A ×ˢ B)
          ≤ (CA ×ˢ CB).encard := hcov.coveringNumber_le_encard (Set.prod_mono hCA_sub hCB_sub)
        _ = CA.encard * CB.encard := Set.encard_prod
        _ = Metric.coveringNumber ε A * Metric.coveringNumber ε B := by rw [hCA_card, hCB_card]

/-- Finite-power covering-number inequality for the $\sup$ product pseudometric on `ι → X`:
$\mathcal{N}(\varepsilon, A^\iota) \le \mathcal{N}(\varepsilon, A)^{|\iota|}$. -/
theorem coveringNumber_pi_univ_le {ι X : Type*} [Fintype ι] [PseudoEMetricSpace X]
    (ε : ℝ≥0) (A : Set X) :
    Metric.coveringNumber ε (Set.pi Set.univ (fun _ : ι ↦ A)) ≤
      (Metric.coveringNumber ε A) ^ Fintype.card ι := by
  classical
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · by_cases hι : Fintype.card ι = 0
    · have _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hι
      rw [hι, pow_zero]
      refine Metric.coveringNumber_le_one_of_ediam_le ?_
      rw [Metric.ediam_le_iff]
      intro x _ y _
      simp [Subsingleton.elim x y]
    · rw [hA, ENat.top_pow hι]; exact le_top
  · obtain ⟨C, hC_sub, hC_fin, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hA
    let P : Set (ι → X) := Set.pi Set.univ (fun _ : ι ↦ C)
    have hP_sub : P ⊆ Set.pi Set.univ (fun _ : ι ↦ A) := fun f hf i _ ↦ hC_sub (hf i trivial)
    have hP_cov : Metric.IsCover ε (Set.pi Set.univ (fun _ : ι ↦ A)) P := by
      intro f hf
      have hex : ∀ i : ι, ∃ c ∈ C, edist (f i) c ≤ ε := fun i ↦ hC_cov (hf i trivial)
      choose g hgC hgd using hex
      refine ⟨g, fun i _ ↦ hgC i, ?_⟩
      change edist f g ≤ (ε : ℝ≥0∞)
      rw [edist_pi_le_iff]
      exact hgd
    have hP_card : P.encard = C.encard ^ Fintype.card ι := by
      let Cf : Finset X := hC_fin.toFinset
      have hCf_eq : (Cf : Set X) = C := hC_fin.coe_toFinset
      have hP_eq : P = ((Fintype.piFinset (fun _ : ι ↦ Cf) : Finset (ι → X)) : Set (ι → X)) := by
        ext f; simp [P, hCf_eq]
      rw [hP_eq, Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const,
        Finset.card_univ, Nat.cast_pow, ← Set.encard_coe_eq_coe_finsetCard, hCf_eq]
    calc Metric.coveringNumber ε (Set.pi Set.univ (fun _ : ι ↦ A))
        ≤ P.encard := hP_cov.coveringNumber_le_encard hP_sub
      _ = C.encard ^ Fintype.card ι := hP_card
      _ = Metric.coveringNumber ε A ^ Fintype.card ι := by rw [hC_card]

/-- Covering-number contraction under a `K`-Lipschitz map on `A`:
$\mathcal{N}(K \varepsilon, f(A)) \le \mathcal{N}(\varepsilon, A)$. -/
theorem coveringNumber_image_le_of_lipschitzOnWith {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {A : Set X} {K : ℝ≥0} (hf : LipschitzOnWith K f A)
    (ε : ℝ≥0) :
    Metric.coveringNumber (K * ε) (f '' A) ≤ Metric.coveringNumber ε A := by
  by_cases hA : Metric.coveringNumber ε A = ⊤
  · rw [hA]; exact le_top
  · obtain ⟨C, hC_sub, _, hC_cov, hC_card⟩ := Metric.exists_set_encard_eq_coveringNumber hA
    have hcov : Metric.IsCover (K * ε) (f '' A) (f '' C) := by
      rintro _ ⟨x, hxA, rfl⟩
      obtain ⟨c, hcC, hdx⟩ := hC_cov hxA
      have hdx' : edist x c ≤ (ε : ℝ≥0∞) := hdx
      refine ⟨f c, ⟨c, hcC, rfl⟩, ?_⟩
      change edist (f x) (f c) ≤ ((K * ε : ℝ≥0) : ℝ≥0∞)
      calc edist (f x) (f c) ≤ (K : ℝ≥0∞) * edist x c := hf hxA (hC_sub hcC)
        _ ≤ (K : ℝ≥0∞) * (ε : ℝ≥0∞) := by gcongr
        _ = ((K * ε : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]
    calc Metric.coveringNumber (K * ε) (f '' A)
        ≤ (f '' C).encard := hcov.coveringNumber_le_encard (Set.image_mono hC_sub)
      _ ≤ C.encard := Set.encard_image_le f C
      _ = Metric.coveringNumber ε A := hC_card

end MetricEntropyTools

/-! ### 2. Parameter-Metric Lipschitz Bounds for Rescaled Softplus Networks -/

section ParameterLipschitz

variable {d m : ℕ}

/-- Coordinatewise parameter perturbation bound for `eval (rescaledSoftplus τ)` on
`unitClosedCube d` ($\tau \ge 1$). -/
theorem abs_eval_rescaledSoftplus_sub_le_coord {τ B : ℝ} (hτ : 1 ≤ τ)
    (p : TwoLayerNetParams d m) {p' : TwoLayerNetParams d m}
    (hp' : p' ∈ admissibleParams d m (2 * B) (4 * B) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitClosedCube d) :
    |eval (Real.rescaledSoftplus τ) p x - eval (Real.rescaledSoftplus τ) p' x| ≤
      |p.bias - p'.bias| + 3 * ∑ i : Fin m, |p.weights i - p'.weights i| +
        ∑ i : Fin m, |p.weights i| *
          (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
            |p.thresholds i - p'.thresholds i|) := by
  have hdiff : eval (Real.rescaledSoftplus τ) p x - eval (Real.rescaledSoftplus τ) p' x =
      (p.bias - p'.bias) +
        ∑ i : Fin m, (p.weights i - p'.weights i) *
          Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i) +
        ∑ i : Fin m, p.weights i *
          (Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) -
            Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)) := by
    simp only [eval_def]
    rw [add_assoc, ← Finset.sum_add_distrib]
    have hsum : ∑ i : Fin m,
        ((p.weights i - p'.weights i) *
            Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i) +
          p.weights i *
            (Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) -
              Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i))) =
        (∑ i : Fin m, p.weights i *
            Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i)) -
          ∑ i : Fin m, p'.weights i *
            Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; ring
  rw [hdiff]
  have hterm1 :
      |∑ i : Fin m, (p.weights i - p'.weights i) *
        Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)| ≤
      3 * ∑ i : Fin m, |p.weights i - p'.weights i| := by
    calc |∑ i : Fin m, (p.weights i - p'.weights i) *
            Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)|
        ≤ ∑ i : Fin m, |(p.weights i - p'.weights i) *
            Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |p.weights i - p'.weights i| *
            |Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)| := by simp [abs_mul]
      _ ≤ ∑ i : Fin m, |p.weights i - p'.weights i| * 3 := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left
            (Real.abs_rescaledSoftplus_le_three hτ
              ((abs_inner_sub_threshold_le hp' hx i).trans_eq (by norm_num)))
            (abs_nonneg _)
      _ = 3 * ∑ i : Fin m, |p.weights i - p'.weights i| := by rw [← Finset.sum_mul, mul_comm]
  have hterm2 :
      |∑ i : Fin m, p.weights i *
        (Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) -
          Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i))| ≤
      ∑ i : Fin m, |p.weights i| *
        (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
          |p.thresholds i - p'.thresholds i|) := by
    calc |∑ i : Fin m, p.weights i *
            (Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) -
              Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i))|
        ≤ ∑ i : Fin m, |p.weights i *
            (Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) -
              Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin m, |p.weights i| *
            |Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) -
              Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)| := by simp [abs_mul]
      _ ≤ ∑ i : Fin m, |p.weights i| *
            (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
              |p.thresholds i - p'.thresholds i|) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hlip := Real.abs_rescaledSoftplus_sub_le τ
            (⟪p.dirs i, x⟫_ℝ - p.thresholds i) (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)
          have harg : (⟪p.dirs i, x⟫_ℝ - p.thresholds i) - (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i) =
              ⟪p.dirs i - p'.dirs i, x⟫_ℝ - (p.thresholds i - p'.thresholds i) := by
            rw [inner_sub_left]; ring
          have hin : |⟪p.dirs i - p'.dirs i, x⟫_ℝ| ≤
              ∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| :=
            abs_inner_le_sum_abs_of_mem_unitClosedCube hx
          rw [harg] at hlip
          linarith [abs_sub (⟪p.dirs i - p'.dirs i, x⟫_ℝ) (p.thresholds i - p'.thresholds i)]
  have htri1 := abs_add_le
    ((p.bias - p'.bias) + ∑ i : Fin m, (p.weights i - p'.weights i) *
      Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i))
    (∑ i : Fin m, p.weights i *
      (Real.rescaledSoftplus τ (⟪p.dirs i, x⟫_ℝ - p.thresholds i) -
        Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)))
  have htri2 := abs_add_le (p.bias - p'.bias)
    (∑ i : Fin m, (p.weights i - p'.weights i) *
      Real.rescaledSoftplus τ (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i))
  linarith

/-- Metric Lipschitz bound for `eval (rescaledSoftplus τ)` on `unitClosedCube d` ($\tau \ge 1$):
$|u_p(x) - u_{p'}(x)| \le (4 + 8B)\, d(p, p')$. -/
theorem abs_eval_rescaledSoftplus_sub_le {τ B : ℝ} (hτ : 1 ≤ τ)
    {p p' : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m (2 * B) (4 * B) 1)
    (hp' : p' ∈ admissibleParams d m (2 * B) (4 * B) 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitClosedCube d) :
    |eval (Real.rescaledSoftplus τ) p x - eval (Real.rescaledSoftplus τ) p' x| ≤
      (4 + 8 * B) * dist p p' := by
  have hcoord := abs_eval_rescaledSoftplus_sub_le_coord hτ p hp' hx
  have h1 := TwoLayerNetParams.abs_bias_sub_le_dist p p'
  have h2 := TwoLayerNetParams.sum_abs_weights_sub_le_dist p p'
  have h3 : ∑ i : Fin m, |p.weights i| *
      (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
        |p.thresholds i - p'.thresholds i|) ≤ (4 * B) * (2 * dist p p') := by
    calc ∑ i, |p.weights i| * _
        ≤ ∑ i, |p.weights i| * (2 * dist p p') := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (by
            linarith [TwoLayerNetParams.sum_abs_dirs_sub_le_dist p p' i,
              TwoLayerNetParams.abs_thresholds_sub_le_dist p p' i]) (abs_nonneg _)
      _ = (∑ i, |p.weights i|) * (2 * dist p p') := (Finset.sum_mul ..).symm
      _ ≤ (4 * B) * (2 * dist p p') :=
          mul_le_mul_of_nonneg_right hp.2.2.2 (by positivity)
  linarith

/-- Coordinatewise parameter perturbation bound for `gradient (eval (rescaledSoftplus τ))` on
`unitClosedCube d` ($\tau > 0$). -/
theorem norm_gradient_rescaledSoftplus_sub_le_coord {τ B : ℝ} (hτ : 0 < τ)
    (p : TwoLayerNetParams d m) {p' : TwoLayerNetParams d m}
    (hp' : p' ∈ admissibleParams d m (2 * B) (4 * B) 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ unitClosedCube d) :
    ‖gradient (eval (Real.rescaledSoftplus τ) p) x -
        gradient (eval (Real.rescaledSoftplus τ) p') x‖ ≤
      ∑ i : Fin m, |p.weights i - p'.weights i| +
        ∑ i : Fin m, |p.weights i| *
          (‖p.dirs i - p'.dirs i‖ +
            (τ / 4) * (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
              |p.thresholds i - p'.thresholds i|)) := by
  rw [gradient_eval (Real.differentiable_rescaledSoftplus τ) p x,
    gradient_eval (Real.differentiable_rescaledSoftplus τ) p' x, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set s := deriv (Real.rescaledSoftplus τ) (⟪p.dirs i, x⟫_ℝ - p.thresholds i)
  set s' := deriv (Real.rescaledSoftplus τ) (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)
  have hsplit : (p.weights i * s) • p.dirs i - (p'.weights i * s') • p'.dirs i =
      ((p.weights i - p'.weights i) * s') • p'.dirs i +
        ((p.weights i * s) • (p.dirs i - p'.dirs i) +
          (p.weights i * (s - s')) • p'.dirs i) := by
    simp only [sub_smul, smul_sub, sub_mul, mul_sub]
    abel
  rw [hsplit]
  have h1 : ‖((p.weights i - p'.weights i) * s') • p'.dirs i‖ ≤ |p.weights i - p'.weights i| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |p.weights i - p'.weights i| * |s'| * ‖p'.dirs i‖
        ≤ |p.weights i - p'.weights i| * 1 * 1 :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (Real.abs_deriv_rescaledSoftplus_le_one τ _) (abs_nonneg _))
            (norm_dirs_le_one_of_mem_admissibleParams hp' i) (norm_nonneg _) (by positivity)
      _ = |p.weights i - p'.weights i| := by ring
  have h2 : ‖(p.weights i * s) • (p.dirs i - p'.dirs i)‖ ≤
      |p.weights i| * ‖p.dirs i - p'.dirs i‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_deriv_rescaledSoftplus_le_one τ _))
      (norm_nonneg _)
  have h3 : ‖(p.weights i * (s - s')) • p'.dirs i‖ ≤
      |p.weights i| * ((τ / 4) *
        (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
          |p.thresholds i - p'.thresholds i|)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    have hlip : |s - s'| ≤ (τ / 4) *
        (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
          |p.thresholds i - p'.thresholds i|) := by
      have hl := Real.abs_deriv_rescaledSoftplus_sub_le hτ
        (⟪p.dirs i, x⟫_ℝ - p.thresholds i) (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i)
      have harg : (⟪p.dirs i, x⟫_ℝ - p.thresholds i) - (⟪p'.dirs i, x⟫_ℝ - p'.thresholds i) =
          ⟪p.dirs i - p'.dirs i, x⟫_ℝ - (p.thresholds i - p'.thresholds i) := by
        rw [inner_sub_left]; ring
      have hin : |⟪p.dirs i - p'.dirs i, x⟫_ℝ| ≤
          ∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| :=
        abs_inner_le_sum_abs_of_mem_unitClosedCube hx
      rw [harg] at hl
      have hsub_le : |⟪p.dirs i - p'.dirs i, x⟫_ℝ - (p.thresholds i - p'.thresholds i)| ≤
          ∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
            |p.thresholds i - p'.thresholds i| := by
        linarith [abs_sub (⟪p.dirs i - p'.dirs i, x⟫_ℝ) (p.thresholds i - p'.thresholds i)]
      exact hl.trans (mul_le_mul_of_nonneg_left hsub_le (by positivity))
    calc |p.weights i| * |s - s'| * ‖p'.dirs i‖
        ≤ |p.weights i| * |s - s'| * 1 :=
          mul_le_mul_of_nonneg_left (norm_dirs_le_one_of_mem_admissibleParams hp' i) (by positivity)
      _ = |p.weights i| * |s - s'| := mul_one _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
  have htri1 := norm_add_le (((p.weights i - p'.weights i) * s') • p'.dirs i)
    ((p.weights i * s) • (p.dirs i - p'.dirs i) + (p.weights i * (s - s')) • p'.dirs i)
  have htri2 := norm_add_le ((p.weights i * s) • (p.dirs i - p'.dirs i))
    ((p.weights i * (s - s')) • p'.dirs i)
  linarith [mul_add |p.weights i| ‖p.dirs i - p'.dirs i‖
    ((τ / 4) * (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
      |p.thresholds i - p'.thresholds i|))]

/-- Metric Lipschitz bound for `gradient (eval (rescaledSoftplus τ))` on `unitClosedCube d`
($\tau > 0$):
$\|\nabla u_p(x) - \nabla u_{p'}(x)\| \le (1 + 4B + 2B\tau)\, d(p, p')$. -/
theorem norm_gradient_rescaledSoftplus_sub_le {τ B : ℝ} (hτ : 0 < τ)
    {p p' : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m (2 * B) (4 * B) 1)
    (hp' : p' ∈ admissibleParams d m (2 * B) (4 * B) 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitClosedCube d) :
    ‖gradient (eval (Real.rescaledSoftplus τ) p) x -
        gradient (eval (Real.rescaledSoftplus τ) p') x‖ ≤
      (1 + 4 * B + 2 * B * τ) * dist p p' := by
  have hcoord := norm_gradient_rescaledSoftplus_sub_le_coord hτ p hp' hx
  have h1 := TwoLayerNetParams.sum_abs_weights_sub_le_dist p p'
  have h2 : ∑ i : Fin m, |p.weights i| *
      (‖p.dirs i - p'.dirs i‖ +
        (τ / 4) * (∑ j : Fin d, |(p.dirs i).ofLp j - (p'.dirs i).ofLp j| +
          |p.thresholds i - p'.thresholds i|)) ≤
      (4 * B) * ((1 + τ / 2) * dist p p') := by
    calc ∑ i, |p.weights i| * _
        ≤ ∑ i, |p.weights i| * ((1 + τ / 2) * dist p p') := Finset.sum_le_sum fun i _ ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hd1 := TwoLayerNetParams.norm_dirs_sub_le_dist p p' i
          have hd2 := TwoLayerNetParams.sum_abs_dirs_sub_le_dist p p' i
          have hd3 := TwoLayerNetParams.abs_thresholds_sub_le_dist p p' i
          nlinarith
      _ = (∑ i, |p.weights i|) * ((1 + τ / 2) * dist p p') := (Finset.sum_mul ..).symm
      _ ≤ (4 * B) * ((1 + τ / 2) * dist p p') :=
          mul_le_mul_of_nonneg_right hp.2.2.2 (by positivity)
  linarith

/-- Explicit parameter-space Lipschitz constant $\Lambda_1(B) = 36 B (5 + 8 B)$ for `sqClass`. -/
def sqLipschitzConst (B : ℝ) : ℝ := 36 * B * (5 + 8 * B)

/-- Definitional expansion of `SoftplusNetwork.sqLipschitzConst`. -/
theorem sqLipschitzConst_def (B : ℝ) : sqLipschitzConst B = 36 * B * (5 + 8 * B) := rfl

/-- Positivity of `sqLipschitzConst B` for $B > 0$. -/
theorem sqLipschitzConst_pos {B : ℝ} (hB : 0 < B) : 0 < sqLipschitzConst B := by
  rw [sqLipschitzConst_def]; positivity

/-- Nonnegativity of `sqLipschitzConst B` for $B \ge 0$. -/
theorem sqLipschitzConst_nonneg {B : ℝ} (hB : 0 ≤ B) : 0 ≤ sqLipschitzConst B := by
  rw [sqLipschitzConst_def]; positivity

/-- Explicit parameter-space Lipschitz constant
$\Lambda_2(B, \tau, V_{\max}) = 64 B^2 \tau + 8 B + 36 V_{\max} B (5 + 8 B)$ for
`energyDensityClass`. -/
def energyLipschitzConst (B τ Vmax : ℝ) : ℝ :=
  64 * B ^ 2 * τ + 8 * B + 36 * Vmax * B * (5 + 8 * B)

/-- Definitional expansion of `SoftplusNetwork.energyLipschitzConst`. -/
theorem energyLipschitzConst_def (B τ Vmax : ℝ) :
    energyLipschitzConst B τ Vmax = 64 * B ^ 2 * τ + 8 * B + 36 * Vmax * B * (5 + 8 * B) := rfl

/-- Positivity of `energyLipschitzConst B τ Vmax` for $B > 0, \tau \ge 0, V_{\max} \ge 0$. -/
theorem energyLipschitzConst_pos {B τ Vmax : ℝ} (hB : 0 < B) (hτ : 0 ≤ τ) (hV : 0 ≤ Vmax) :
    0 < energyLipschitzConst B τ Vmax := by
  rw [energyLipschitzConst_def]; positivity

/-- Nonnegativity of `energyLipschitzConst B τ Vmax` for $B \ge 0, \tau \ge 0, V_{\max} \ge 0$. -/
theorem energyLipschitzConst_nonneg {B τ Vmax : ℝ} (hB : 0 ≤ B) (hτ : 0 ≤ τ) (hV : 0 ≤ Vmax) :
    0 ≤ energyLipschitzConst B τ Vmax := by
  rw [energyLipschitzConst_def]; positivity

/-- Uniform Lipschitz bound on `unitClosedCube d` for $p \mapsto u_p^2$ with constant
`sqLipschitzConst B`. -/
theorem abs_sq_eval_rescaledSoftplus_sub_le {τ B : ℝ} (hτ : 1 ≤ τ)
    {p p' : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m (2 * B) (4 * B) 1)
    (hp' : p' ∈ admissibleParams d m (2 * B) (4 * B) 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitClosedCube d) :
    |(eval (Real.rescaledSoftplus τ) p x) ^ 2 - (eval (Real.rescaledSoftplus τ) p' x) ^ 2| ≤
      sqLipschitzConst B * dist p p' := by
  have hB : 0 ≤ B := by linarith [abs_nonneg p.bias, hp.1]
  have hu : |eval (Real.rescaledSoftplus τ) p x| ≤ 16 * B := by
    linarith [abs_eval_rescaledSoftplus_le_of_one_le hτ zero_le_one hp hx]
  have hu' : |eval (Real.rescaledSoftplus τ) p' x| ≤ 16 * B := by
    linarith [abs_eval_rescaledSoftplus_le_of_one_le hτ zero_le_one hp' hx]
  have hdiff := abs_eval_rescaledSoftplus_sub_le hτ hp hp' hx
  have hfac : (eval (Real.rescaledSoftplus τ) p x) ^ 2 - (eval (Real.rescaledSoftplus τ) p' x) ^ 2 =
      (eval (Real.rescaledSoftplus τ) p x + eval (Real.rescaledSoftplus τ) p' x) *
        (eval (Real.rescaledSoftplus τ) p x - eval (Real.rescaledSoftplus τ) p' x) := by ring
  rw [hfac, abs_mul, sqLipschitzConst_def]
  have htri := abs_add_le (eval (Real.rescaledSoftplus τ) p x) (eval (Real.rescaledSoftplus τ) p' x)
  have hsum : |eval (Real.rescaledSoftplus τ) p x + eval (Real.rescaledSoftplus τ) p' x| ≤
      32 * B := by linarith
  have hmul : |eval (Real.rescaledSoftplus τ) p x + eval (Real.rescaledSoftplus τ) p' x| *
      |eval (Real.rescaledSoftplus τ) p x - eval (Real.rescaledSoftplus τ) p' x| ≤
      (32 * B) * ((4 + 8 * B) * dist p p') :=
    mul_le_mul hsum hdiff (abs_nonneg _) (by positivity)
  have hconst : (32 * B) * (4 + 8 * B) ≤ 36 * B * (5 + 8 * B) := by nlinarith
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  nlinarith

/-- Uniform Lipschitz bound on `unitClosedCube d` for $p \mapsto \|\nabla u_p\|^2 + V u_p^2$ with
constant `energyLipschitzConst B τ Vmax`. -/
theorem abs_energyDensity_eval_rescaledSoftplus_sub_le {τ B Vmax : ℝ} (hτ : 1 ≤ τ)
    {V : EuclideanSpace ℝ (Fin d) → ℝ} (hV : ∀ x ∈ unitClosedCube d, |V x| ≤ Vmax)
    {p p' : TwoLayerNetParams d m} (hp : p ∈ admissibleParams d m (2 * B) (4 * B) 1)
    (hp' : p' ∈ admissibleParams d m (2 * B) (4 * B) 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ unitClosedCube d) :
    |(‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 +
        V x * (eval (Real.rescaledSoftplus τ) p x) ^ 2) -
      (‖gradient (eval (Real.rescaledSoftplus τ) p') x‖ ^ 2 +
        V x * (eval (Real.rescaledSoftplus τ) p' x) ^ 2)| ≤
      energyLipschitzConst B τ Vmax * dist p p' := by
  have hB : 0 ≤ B := by linarith [abs_nonneg p.bias, hp.1]
  have hτ0 : 0 < τ := by linarith
  have hVmax : 0 ≤ Vmax := (abs_nonneg _).trans (hV x hx)
  have hd0 : 0 ≤ dist p p' := dist_nonneg
  have hg : ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ≤ 4 * B :=
    norm_gradient_eval_rescaledSoftplus_le τ hp x
  have hg' : ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖ ≤ 4 * B :=
    norm_gradient_eval_rescaledSoftplus_le τ hp' x
  have hgdiff : |‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ -
      ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖| ≤ (1 + 4 * B + 2 * B * τ) * dist p p' :=
    (abs_norm_sub_norm_le (gradient (eval (Real.rescaledSoftplus τ) p) x)
      (gradient (eval (Real.rescaledSoftplus τ) p') x)).trans
        (norm_gradient_rescaledSoftplus_sub_le hτ0 hp hp' hx)
  have hgrad_sq :
      |‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 -
        ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖ ^ 2| ≤
      (64 * B ^ 2 * τ + 8 * B) * dist p p' := by
    have hfac : ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 -
        ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖ ^ 2 =
        (‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ +
          ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖) *
        (‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ -
          ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hmul := mul_le_mul (add_le_add hg hg') hgdiff (abs_nonneg _) (by positivity)
    have hconst : (4 * B + 4 * B) * (1 + 4 * B + 2 * B * τ) ≤ 64 * B ^ 2 * τ + 8 * B := by
      nlinarith [sq_nonneg B]
    nlinarith
  have hpot :
      |V x * ((eval (Real.rescaledSoftplus τ) p x) ^ 2 -
        (eval (Real.rescaledSoftplus τ) p' x) ^ 2)| ≤
      (36 * Vmax * B * (5 + 8 * B)) * dist p p' := by
    rw [abs_mul]
    have hsq := abs_sq_eval_rescaledSoftplus_sub_le hτ hp hp' hx
    rw [sqLipschitzConst_def] at hsq
    calc |V x| * |_| ≤ Vmax * (36 * B * (5 + 8 * B) * dist p p') :=
          mul_le_mul (hV x hx) hsq (abs_nonneg _) hVmax
      _ = (36 * Vmax * B * (5 + 8 * B)) * dist p p' := by ring
  have hrw :
      (‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 +
          V x * (eval (Real.rescaledSoftplus τ) p x) ^ 2) -
        (‖gradient (eval (Real.rescaledSoftplus τ) p') x‖ ^ 2 +
          V x * (eval (Real.rescaledSoftplus τ) p' x) ^ 2) =
      (‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 -
          ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖ ^ 2) +
        V x * ((eval (Real.rescaledSoftplus τ) p x) ^ 2 -
          (eval (Real.rescaledSoftplus τ) p' x) ^ 2) := by ring
  rw [hrw, energyLipschitzConst_def]
  linarith [abs_add_le
    (‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 -
      ‖gradient (eval (Real.rescaledSoftplus τ) p') x‖ ^ 2)
    (V x * ((eval (Real.rescaledSoftplus τ) p x) ^ 2 -
      (eval (Real.rescaledSoftplus τ) p' x) ^ 2))]

/-- Restriction of a function on `EuclideanSpace ℝ (Fin d)` to `unitClosedCube d` inside the
canonical uniform-metric space `unitClosedCube d →ᵤ ℝ`. -/
def uniformRestrict (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : unitClosedCube d →ᵤ ℝ :=
  UniformFun.ofFun (fun x : unitClosedCube d ↦ f x.val)

/-- Definitional expansion of `SoftplusNetwork.uniformRestrict`. -/
theorem uniformRestrict_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    uniformRestrict d f = UniformFun.ofFun (fun x : unitClosedCube d ↦ f x.val) := rfl

@[simp, grind =] theorem uniformRestrict_toFun (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : unitClosedCube d) : UniformFun.toFun (uniformRestrict d f) x = f x.val := rfl

/-- Lipschitz continuity on `admissibleParams d m (2 * B) (4 * B) 1` of $p \mapsto u_p^2$ into
`unitClosedCube d →ᵤ ℝ` with constant `sqLipschitzConst B`. -/
theorem lipschitzOnWith_uniformRestrict_sq {τ B : ℝ} (hτ : 1 ≤ τ) (hB : 0 ≤ B) :
    LipschitzOnWith (Real.toNNReal (sqLipschitzConst B))
      (fun p : TwoLayerNetParams d m ↦
        uniformRestrict d (fun x ↦ (eval (Real.rescaledSoftplus τ) p x) ^ 2))
      (admissibleParams d m (2 * B) (4 * B) 1) := by
  have heq : (fun p : TwoLayerNetParams d m ↦
        uniformRestrict d (fun x ↦ (eval (Real.rescaledSoftplus τ) p x) ^ 2)) =
      fun p ↦ UniformFun.ofFun (fun x : unitClosedCube d ↦
        (eval (Real.rescaledSoftplus τ) p x.val) ^ 2) := rfl
  rw [heq, UniformFun.lipschitzOnWith_ofFun_iff]
  intro x
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp p' hp' ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (sqLipschitzConst_nonneg hB)]
  exact abs_sq_eval_rescaledSoftplus_sub_le hτ hp hp' x.property

/-- Lipschitz continuity on `admissibleParams d m (2 * B) (4 * B) 1` of
$p \mapsto \|\nabla u_p\|^2 + V u_p^2$ into `unitClosedCube d →ᵤ ℝ` with constant
`energyLipschitzConst B τ Vmax`. -/
theorem lipschitzOnWith_uniformRestrict_energyDensity {τ B Vmax : ℝ} (hτ : 1 ≤ τ) (hB : 0 ≤ B)
    (hVmax : 0 ≤ Vmax) {V : EuclideanSpace ℝ (Fin d) → ℝ}
    (hV : ∀ x ∈ unitClosedCube d, |V x| ≤ Vmax) :
    LipschitzOnWith (Real.toNNReal (energyLipschitzConst B τ Vmax))
      (fun p : TwoLayerNetParams d m ↦
        uniformRestrict d (fun x ↦
          ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 +
            V x * (eval (Real.rescaledSoftplus τ) p x) ^ 2))
      (admissibleParams d m (2 * B) (4 * B) 1) := by
  have heq : (fun p : TwoLayerNetParams d m ↦
        uniformRestrict d (fun x ↦
          ‖gradient (eval (Real.rescaledSoftplus τ) p) x‖ ^ 2 +
            V x * (eval (Real.rescaledSoftplus τ) p x) ^ 2)) =
      fun p ↦ UniformFun.ofFun (fun x : unitClosedCube d ↦
        ‖gradient (eval (Real.rescaledSoftplus τ) p) x.val‖ ^ 2 +
          V x.val * (eval (Real.rescaledSoftplus τ) p x.val) ^ 2) := rfl
  rw [heq, UniformFun.lipschitzOnWith_ofFun_iff]
  intro x
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun p hp p' hp' ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (energyLipschitzConst_nonneg hB (by linarith) hVmax)]
  exact abs_energyDensity_eval_rescaledSoftplus_sub_le hτ hV hp hp' x.property

end ParameterLipschitz

end SoftplusNetwork
