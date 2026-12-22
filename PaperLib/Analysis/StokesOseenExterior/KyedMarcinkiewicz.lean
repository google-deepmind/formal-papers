module

public import PaperLib.Analysis.StokesOseenExterior.EuclideanMultiplier
public import PaperLib.Analysis.StokesOseenExterior.ProductLittlewoodPaley
public import PaperLib.Analysis.StokesOseenExterior.DyadicBoxCalculus
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# $d$-Dimensional Marcinkiewicz Fourier Multiplier Theorem

This module proves the $d$-dimensional Marcinkiewicz Fourier multiplier theorem on
$L^q(\mathbb{R}^d; \mathbb{C})$ for every dimension $d \in \mathbb{N}$ and every exponent
$1 < q < \infty$, as a theorem under standard Lean axioms built on the product homogeneous
Littlewood–Paley theory
of `PaperLib.Analysis.StokesOseenExterior.ProductLittlewoodPaley` and the dyadic box calculus
of `PaperLib.Analysis.StokesOseenExterior.DyadicBoxCalculus`:

1. **Iterated coordinate half-line multiplier families**: iterating
   `exists_eLpNorm_coordHalfLine_family_le` over any subset $S \subseteq \mathrm{Fin}\,d$ yields a
   uniform square-function bound for the product half-line symbols `prodCoordHalfLineLp d S (a i)`.
2. **Dyadic Riemann-sum Bochner integral $L^p$ transfer**: for any continuous map
   $G : (\mathrm{Fin}\,d \to \mathbb{R}) \to L^2(\mathbb{R}^d; E)$ whose values on $[1, 4]^d$
   have $L^p$ norm $\le A$, uniform dyadic step approximations converge in $L^2$ to
   $\int G\,d\mu_d$ by dominated convergence, and Fatou's lemma along an almost-everywhere
   convergent subsequence transfers the $L^p$ bound $\le A$ to the Bochner integral.
3. **Marcinkiewicz Fourier multiplier theorem**: combining the $d$-fold FTC representation on
   positive dyadic boxes, the Bochner integral $L^p$ transfer, product Littlewood–Paley
   inequalities, and the $2^d$ sign-flip orthant decomposition proves
   `exists_eLpNorm_fourierMultiplierCLM_le_of_satisfiesLizorkinSymbolBound` and
   `marcinkiewicz_fourier_multiplier_pure`.

## Main declarations

* `TauCeti.PDE.exists_eLpNorm_fourierMultiplierCLM_le_of_satisfiesLizorkinSymbolBound`:
  $L^p(\mathbb{R}^d)$ bound for `Lp.fourierMultiplierCLM ℂ` with constant $C(d, p) B$.
* `TauCeti.PDE.marcinkiewicz_fourier_multiplier_pure`: proved under standard Lean axioms,
  $d$-dimensional Marcinkiewicz
  Fourier multiplier theorem yielding `IsEuclideanLpMultiplier d q q (C * B) m`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal SchwartzMap Topology ComplexInnerProductSpace

/-! ### Iterated coordinate half-line families and Riemann-sum $L^p$ transfer -/

section RiemannSumLpTransfer

private lemma exists_eLpNorm_prodCoordHalfLine_family_le (d : ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) (S : Finset (Fin d)) :
    ∃ C : ℝ≥0, ∀ {ι : Type*} (s : Finset ι) (a : ι → Fin d → ℝ)
      (f : ι → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (fun x ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (a i)) (f i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤
        C * eLpNorm (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun {ι} s a f ↦ ?_⟩
    rw [ENNReal.coe_one, one_mul]
    have heq : ∀ i : ι, Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d ∅ (a i)) (f i) = f i :=
      fun i ↦ by
        rw [Lp.fourierMultiplierCLM_of_ae_eq_const (prodCoordHalfLineLp_empty d (a i))]
        simp
    simp_rw [heq]
    exact le_rfl
  | @insert k S hk ih =>
    obtain ⟨C1, hC1⟩ := exists_eLpNorm_coordHalfLine_family_le (F := ℂ) d k hp hp_top
    obtain ⟨C2, hC2⟩ := ih
    refine ⟨C1 * C2, fun {ι} s a f ↦ ?_⟩
    have hcomp : ∀ i : ι,
        Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d (insert k S) (a i)) (f i) =
          Lp.fourierMultiplierCLM ℂ (coordHalfLineLp d k (a i k))
            (Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (a i)) (f i)) := fun i ↦ by
      rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply, prodCoordHalfLineLp_insert d hk]
    simp_rw [hcomp]
    calc eLpNorm (fun x ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM ℂ (coordHalfLineLp d k (a i k))
              (Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (a i)) (f i)) x‖ₑ ^ 2) ^
              (2⁻¹ : ℝ)) p volume
        ≤ C1 * eLpNorm (fun x ↦ (∑ i ∈ s,
            ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (a i)) (f i) x‖ₑ ^ 2) ^
              (2⁻¹ : ℝ)) p volume :=
          hC1 s (fun i ↦ a i k) fun i ↦
            Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (a i)) (f i)
      _ ≤ C1 * (C2 * eLpNorm (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) := by
          gcongr; exact hC2 s a f
      _ = ↑(C1 * C2) * eLpNorm (fun x ↦ (∑ i ∈ s, ‖f i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
          push_cast; ring

private lemma eLpNorm_finset_sum_Lp_le {E F : Type*} [MeasurableSpace E] {μ : Measure E}
    [NormedAddCommGroup F] {p : ℝ≥0∞} (hp : 1 ≤ p) {ι : Type*} (s : Finset ι)
    (u : ι → Lp F 2 μ) :
    eLpNorm (∑ i ∈ s, u i : Lp F 2 μ) p μ ≤ ∑ i ∈ s, eLpNorm (u i) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (0 : Lp F 2 μ) =ᵐ[μ] (0 : E → F) := Lp.coeFn_zero F 2 μ
    rw [Finset.sum_empty, Finset.sum_empty, eLpNorm_congr_ae h0, eLpNorm_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hadd : eLpNorm (u a + ∑ i ∈ s, u i : Lp F 2 μ) p μ ≤
        eLpNorm (u a) p μ + eLpNorm (∑ i ∈ s, u i : Lp F 2 μ) p μ := by
      refine (eLpNorm_congr_ae (Lp.coeFn_add (u a) (∑ i ∈ s, u i))).le.trans ?_
      exact eLpNorm_add_le hp
    exact hadd.trans (by gcongr)

private def dyadicCell {d : ℕ} (N : ℕ) (a : Fin d → Fin (2 ^ N)) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun k ↦
    Set.Ico (1 + 3 * (a k : ℝ) / (2 : ℝ) ^ N) (1 + 3 * ((a k : ℝ) + 1) / (2 : ℝ) ^ N)

private def dyadicCellPt {d : ℕ} (N : ℕ) (a : Fin d → Fin (2 ^ N)) : Fin d → ℝ :=
  fun k ↦ 1 + 3 * (a k : ℝ) / (2 : ℝ) ^ N

private lemma dyadicCellPt_mem_cubeSet {d : ℕ} (N : ℕ) (a : Fin d → Fin (2 ^ N)) :
    dyadicCellPt N a ∈ cubeSet d := by
  rw [cubeSet_def]
  intro k _
  have h1 : (0 : ℝ) ≤ (a k : ℝ) := Nat.cast_nonneg _
  have h2 : (a k : ℝ) ≤ (2 : ℝ) ^ N := by
    exact_mod_cast (a k).isLt.le
  have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hdiv0 : (0 : ℝ) ≤ 3 * (a k : ℝ) / (2 : ℝ) ^ N := by positivity
  refine ⟨by rw [dyadicCellPt]; linarith, ?_⟩
  rw [dyadicCellPt]
  have hdiv : 3 * (a k : ℝ) / (2 : ℝ) ^ N ≤ 3 := by
    rw [div_le_iff₀ hpos]; linarith
  linarith

private lemma cubeMeas_dyadicCell {d : ℕ} (N : ℕ) (a : Fin d → Fin (2 ^ N)) :
    cubeMeas d (dyadicCell N a) = (((2 ^ N) ^ d : ℕ) : ℝ≥0∞)⁻¹ := by
  let _ : IsProbabilityMeasure cubeMeas1 := isProbabilityMeasure_cubeMeas1
  rw [cubeMeas_def, dyadicCell, Measure.pi_pi]
  have h1 : ∀ k : Fin d,
      cubeMeas1 (Set.Ico (1 + 3 * (a k : ℝ) / (2 : ℝ) ^ N)
        (1 + 3 * ((a k : ℝ) + 1) / (2 : ℝ) ^ N)) = ((2 ^ N : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦ by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hle : ((a k : ℝ) + 1) ≤ (2 : ℝ) ^ N := by
      exact_mod_cast Nat.succ_le_of_lt (a k).isLt
    have hsub : Set.Ico (1 + 3 * (a k : ℝ) / (2 : ℝ) ^ N)
        (1 + 3 * ((a k : ℝ) + 1) / (2 : ℝ) ^ N) ⊆ Set.Icc (1 : ℝ) 4 := fun x hx ↦ by
      refine ⟨?_, ?_⟩
      · have : (0 : ℝ) ≤ 3 * (a k : ℝ) / (2 : ℝ) ^ N := by positivity
        linarith [hx.1]
      · have : 3 * ((a k : ℝ) + 1) / (2 : ℝ) ^ N ≤ 3 := by
          rw [div_le_iff₀ hpos]; linarith
        linarith [hx.2]
    rw [cubeMeas1_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.2 hsub, Real.volume_Ico]
    have hdiff : (1 + 3 * ((a k : ℝ) + 1) / (2 : ℝ) ^ N) -
        (1 + 3 * (a k : ℝ) / (2 : ℝ) ^ N) = 3 * ((2 : ℝ) ^ N)⁻¹ := by
      field_simp
      ring
    rw [hdiff, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
      ENNReal.ofReal_inv_of_pos hpos]
    norm_cast
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow]
  norm_cast

private lemma eLpNorm_integral_cubeMeas_le {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp_top : p ≠ ⊤)
    {G : (Fin d → ℝ) → Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hG : Continuous G) {A : ℝ≥0∞}
    (hA : ∀ t ∈ cubeSet d, eLpNorm (G t) p volume ≤ A) :
    eLpNorm (∫ t, G t ∂(cubeMeas d) : Lp E 2 volume) p volume ≤ A := by
  let _ : IsProbabilityMeasure cubeMeas1 := isProbabilityMeasure_cubeMeas1
  let _ : IsProbabilityMeasure (cubeMeas d) := isProbabilityMeasure_cubeMeas d
  obtain ⟨M, hM⟩ := (isCompact_cubeSet d).exists_bound_of_continuousOn hG.continuousOn
  set M₀ : ℝ := max M 0
  let stepFun : ℕ → (Fin d → ℝ) → Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun N t ↦ ∑ a : Fin d → Fin (2 ^ N), (dyadicCell N a).indicator (fun _ ↦ G (dyadicCellPt N a)) t
  have hdisj : ∀ (N : ℕ) (a b : Fin d → Fin (2 ^ N)), a ≠ b →
      Disjoint (dyadicCell N a) (dyadicCell N b) := by
    intro N a b hab
    obtain ⟨k, hk⟩ : ∃ k : Fin d, a k ≠ b k := by
      by_contra hall; push Not at hall; exact hab (funext hall)
    rw [Set.disjoint_left]
    intro t hta htb
    have ha := hta k trivial
    have hb := htb k trivial
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hlt | hgt
    · have hle : (a k : ℝ) + 1 ≤ (b k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have : 1 + 3 * ((a k : ℝ) + 1) / (2 : ℝ) ^ N ≤ 1 + 3 * (b k : ℝ) / (2 : ℝ) ^ N := by
        gcongr
      linarith [ha.2, hb.1]
    · have hle : (b k : ℝ) + 1 ≤ (a k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have : 1 + 3 * ((b k : ℝ) + 1) / (2 : ℝ) ^ N ≤ 1 + 3 * (a k : ℝ) / (2 : ℝ) ^ N := by
        gcongr
      linarith [hb.2, ha.1]
  set halfCube : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Ico (1 : ℝ) 4
  have hae_half : ∀ᵐ t ∂(cubeMeas d), t ∈ halfCube := by
    rw [ae_iff]
    have hcompl : {t : Fin d → ℝ | ¬ t ∈ halfCube} = halfCubeᶜ := rfl
    rw [hcompl, prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)]
    rw [cubeMeas_def, Measure.pi_pi]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [cubeMeas1_def, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ico, Set.inter_eq_left.2 Set.Ico_subset_Icc_self,
      Real.volume_Ico]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hcell_exists : ∀ (N : ℕ) {t : Fin d → ℝ}, t ∈ halfCube →
      ∃ a : Fin d → Fin (2 ^ N), t ∈ dyadicCell N a ∧
        ∀ k : Fin d, |t k - dyadicCellPt N a k| ≤ 3 / (2 : ℝ) ^ N := by
    intro N t ht
    have hpos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
    have hk_ex : ∀ k : Fin d, ∃ m : Fin (2 ^ N),
        t k ∈ Set.Ico (1 + 3 * (m : ℝ) / (2 : ℝ) ^ N)
          (1 + 3 * ((m : ℝ) + 1) / (2 : ℝ) ^ N) := fun k ↦ by
      have htk := ht k trivial
      set r : ℝ := (t k - 1) * (2 : ℝ) ^ N / 3
      have hr_eq : 3 * r = (t k - 1) * (2 : ℝ) ^ N := by
        dsimp only [r]; ring
      have hr0 : 0 ≤ r := by
        have : 0 ≤ t k - 1 := sub_nonneg.2 htk.1
        positivity
      have hrlt : r < (2 : ℝ) ^ N := by
        have hr_alt : r = (t k - 1) / 3 * (2 : ℝ) ^ N := by dsimp only [r]; ring
        rw [hr_alt]
        have hlt1 : (t k - 1) / 3 < 1 := by linarith [htk.2]
        nlinarith
      have hnat_lt : ⌊r⌋₊ < 2 ^ N := by
        exact_mod_cast (Nat.floor_le hr0).trans_lt hrlt
      refine ⟨⟨⌊r⌋₊, hnat_lt⟩, ?_, ?_⟩
      · have hle : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le hr0
        have hmul : 3 * (⌊r⌋₊ : ℝ) ≤ (t k - 1) * (2 : ℝ) ^ N := by linarith
        have hdiv : 3 * (⌊r⌋₊ : ℝ) / (2 : ℝ) ^ N ≤ t k - 1 := (div_le_iff₀ hpos).2 hmul
        linarith
      · have hlt : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
        have hmul : (t k - 1) * (2 : ℝ) ^ N < 3 * ((⌊r⌋₊ : ℝ) + 1) := by linarith
        have hdiv : t k - 1 < 3 * ((⌊r⌋₊ : ℝ) + 1) / (2 : ℝ) ^ N := (lt_div_iff₀ hpos).2 hmul
        linarith
    choose a ha using hk_ex
    refine ⟨a, fun k _ ↦ ha k, fun k ↦ ?_⟩
    have h1 := (ha k).1
    have h2 := (ha k).2
    rw [dyadicCellPt, abs_of_nonneg (sub_nonneg.2 h1)]
    have hsub : (1 + 3 * ((a k : ℝ) + 1) / (2 : ℝ) ^ N) -
        (1 + 3 * (a k : ℝ) / (2 : ℝ) ^ N) = 3 / (2 : ℝ) ^ N := by
      field_simp; ring
    linarith
  have hstep_meas : ∀ N, AEStronglyMeasurable (stepFun N) (cubeMeas d) := fun N ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
      aestronglyMeasurable_const.indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico)
  have hstep_bound : ∀ N, ∀ᵐ t ∂(cubeMeas d), ‖stepFun N t‖ ≤ M₀ := fun N ↦ by
    filter_upwards [hae_half] with t ht
    obtain ⟨a, ha, _⟩ := hcell_exists N ht
    have hval : stepFun N t = G (dyadicCellPt N a) := by
      dsimp only [stepFun]
      rw [Finset.sum_eq_single a]
      · exact Set.indicator_of_mem ha _
      · intro b _ hba
        exact Set.indicator_of_notMem (Set.disjoint_left.1 (hdisj N a b hba.symm) ha) _
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [hval]
    exact (hM (dyadicCellPt N a) (dyadicCellPt_mem_cubeSet N a)).trans (le_max_left M 0)
  have hstep_lim : ∀ᵐ t ∂(cubeMeas d), Tendsto (fun N ↦ stepFun N t) atTop (𝓝 (G t)) := by
    filter_upwards [hae_half] with t ht
    choose a ha hdist using fun N ↦ hcell_exists N ht
    have hval : ∀ N, stepFun N t = G (dyadicCellPt N (a N)) := fun N ↦ by
      dsimp only [stepFun]
      rw [Finset.sum_eq_single (a N)]
      · exact Set.indicator_of_mem (ha N) _
      · intro b _ hba
        exact Set.indicator_of_notMem (Set.disjoint_left.1 (hdisj N (a N) b hba.symm) (ha N)) _
      · intro h; exact absurd (Finset.mem_univ (a N)) h
    simp_rw [hval]
    refine (hG.continuousAt.tendsto).comp (tendsto_pi_nhds.2 fun k ↦ ?_)
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim0 : Tendsto (fun N : ℕ ↦ (3 : ℝ) / (2 : ℝ) ^ N) atTop (𝓝 0) := by
      simp_rw [div_eq_mul_inv, ← inv_pow]
      have h1 : Tendsto (fun N : ℕ ↦ (3 : ℝ) * (2⁻¹ : ℝ) ^ N) atTop (𝓝 ((3 : ℝ) * 0)) :=
        tendsto_const_nhds.mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (2⁻¹ : ℝ) < 1))
      simpa using h1
    filter_upwards [(Metric.tendsto_nhds.1 hlim0) ε hε] with N hN
    rw [Real.dist_eq, abs_sub_comm]
    refine (hdist N k).trans_lt ?_
    simpa [Real.dist_eq, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / (2 : ℝ) ^ N)] using hN
  have hlim_int : Tendsto (fun N ↦ ∫ t, stepFun N t ∂(cubeMeas d)) atTop
      (𝓝 (∫ t, G t ∂(cubeMeas d))) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M₀) hstep_meas (integrable_const M₀)
      hstep_bound hstep_lim
  have hstep_int_eq : ∀ N : ℕ,
      ∫ t, stepFun N t ∂(cubeMeas d) =
        (((2 ^ N) ^ d : ℕ) : ℝ)⁻¹ • ∑ a : Fin d → Fin (2 ^ N), G (dyadicCellPt N a) := fun N ↦ by
    have hmeas_cell : ∀ a : Fin d → Fin (2 ^ N), MeasurableSet (dyadicCell N a) :=
      fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
    have hint_a : ∀ a : Fin d → Fin (2 ^ N),
        Integrable ((dyadicCell N a).indicator fun _ ↦ G (dyadicCellPt N a)) (cubeMeas d) :=
      fun a ↦ (integrable_const _).indicator (hmeas_cell a)
    dsimp only [stepFun]
    rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_indicator_const _ (hmeas_cell a),
      measureReal_def, cubeMeas_dyadicCell N a, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hstep_lp : ∀ N : ℕ,
      eLpNorm (∫ t, stepFun N t ∂(cubeMeas d) : Lp E 2 volume) p volume ≤ A := fun N ↦ by
    rw [hstep_int_eq N]
    set c : ℝ := (((2 ^ N) ^ d : ℕ) : ℝ)⁻¹
    have hc_pos : (0 : ℝ) < c := by positivity
    have hsmul : eLpNorm (c • ∑ a : Fin d → Fin (2 ^ N), G (dyadicCellPt N a) :
          Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) p volume =
        ‖c‖ₑ * eLpNorm (∑ a : Fin d → Fin (2 ^ N), G (dyadicCellPt N a) :
          Lp E 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) p volume := by
      rw [eLpNorm_congr_ae (Lp.coeFn_smul c _), eLpNorm_const_smul]
    rw [hsmul]
    calc ‖c‖ₑ * eLpNorm (∑ a : Fin d → Fin (2 ^ N), G (dyadicCellPt N a) : Lp E 2 volume) p volume
        ≤ ‖c‖ₑ * ∑ a : Fin d → Fin (2 ^ N), eLpNorm (G (dyadicCellPt N a)) p volume := by
          gcongr; exact eLpNorm_finset_sum_Lp_le hp1 Finset.univ _
      _ ≤ ‖c‖ₑ * ∑ _a : Fin d → Fin (2 ^ N), A := by
          gcongr with a _
          exact hA (dyadicCellPt N a) (dyadicCellPt_mem_cubeSet N a)
      _ = ‖c‖ₑ * ((((2 ^ N) ^ d : ℕ) : ℝ≥0∞) * A) := by
          simp [Finset.sum_const, Fintype.card_fin]
      _ = A := by
          rw [← mul_assoc]
          have hcn : ‖c‖ₑ = (((2 ^ N) ^ d : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [Real.eNorm_eq_ofReal hc_pos.le, ENNReal.ofReal_inv_of_pos (by positivity)]
            norm_cast
          have hne0 : (((2 ^ N) ^ d : ℕ) : ℝ≥0∞) ≠ 0 := by positivity
          have hnet : (((2 ^ N) ^ d : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
          rw [hcn, ENNReal.inv_mul_cancel hne0 hnet, one_mul]
  obtain ⟨ns, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim_int).exists_seq_tendsto_ae
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  rw [eLpNorm_eq_eLpNorm' hp0 hp_top (Lp.aestronglyMeasurable _), eLpNorm'_eq_lintegral_eNorm]
  have hliminf_eq : (∫⁻ x, ‖(∫ t, G t ∂(cubeMeas d) : Lp E 2 volume) x‖ₑ ^ p.toReal) =
      ∫⁻ x, liminf (fun n ↦ ‖(∫ t, stepFun (ns n) t ∂(cubeMeas d) : Lp E 2 volume) x‖ₑ ^
        p.toReal) atTop := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    exact (((ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _).comp hx.eNorm).liminf_eq.symm
  rw [hliminf_eq]
  have hfatou : (∫⁻ x, liminf (fun n ↦
        ‖(∫ t, stepFun (ns n) t ∂(cubeMeas d) : Lp E 2 volume) x‖ₑ ^ p.toReal) atTop) ≤
      liminf (fun n ↦ ∫⁻ x,
        ‖(∫ t, stepFun (ns n) t ∂(cubeMeas d) : Lp E 2 volume) x‖ₑ ^ p.toReal) atTop :=
    lintegral_liminf_le' fun n ↦ (Lp.aestronglyMeasurable _).eNorm.pow_const p.toReal
  have hpow_le : ∀ n, (∫⁻ x,
        ‖(∫ t, stepFun (ns n) t ∂(cubeMeas d) : Lp E 2 volume) x‖ₑ ^ p.toReal) ≤
      A ^ p.toReal := fun n ↦ by
    have hle := hstep_lp (ns n)
    rw [eLpNorm_eq_eLpNorm' hp0 hp_top (Lp.aestronglyMeasurable _),
      eLpNorm'_eq_lintegral_eNorm] at hle
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have := ENNReal.rpow_le_rpow hle hp_pos.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at this
  have hlim_le : liminf (fun n ↦ ∫⁻ x,
        ‖(∫ t, stepFun (ns n) t ∂(cubeMeas d) : Lp E 2 volume) x‖ₑ ^ p.toReal) atTop ≤
      A ^ p.toReal :=
    liminf_le_of_le (by isBoundedDefault) fun b hb ↦
      (hb.exists).elim fun n hn ↦ hn.trans (hpow_le n)
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  calc (∫⁻ x, liminf (fun n ↦
          ‖(∫ t, stepFun (ns n) t ∂(cubeMeas d) : Lp E 2 volume) x‖ₑ ^ p.toReal) atTop) ^
          (1 / p.toReal)
      ≤ (A ^ p.toReal) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (hfatou.trans hlim_le) (by positivity)
    _ = A := by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]

end RiemannSumLpTransfer

/-! ### Marcinkiewicz Fourier multiplier theorem -/

section MarcinkiewiczTheorem

private lemma tendsto_finset_prod_complex {α ι : Type*} {l : Filter α}
    (s : Finset ι) {f : ι → α → ℂ} {c : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (c i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, c i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_prodCoordHalfLine_apply (d : ℕ) (j : Fin d → ℤ) (S : Finset (Fin d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous fun t : Fin d → ℝ ↦
      Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t)) g := by
  refine continuous_iff_seqContinuous.2 fun u t₀ hu ↦ ?_
  have hbound : ∀ n : ℕ, ‖prodCoordHalfLineLp d S (cutPt j (u n))‖ ≤ 1 := fun n ↦
    norm_prodCoordHalfLineLp_le_one d S (cutPt j (u n))
  refine Lp.tendsto_fourierMultiplierCLM_apply (C := 1) (Eventually.of_forall hbound) ?_ g
  have hcut_lim : ∀ k : Fin d, Tendsto (fun n ↦ cutPt j (u n) k) atTop (𝓝 (cutPt j t₀ k)) :=
    fun k ↦ by
      simp_rw [cutPt_apply]
      exact (continuous_const.mul
        ((continuous_apply k).comp (continuous_clamp14 d))).continuousAt.tendsto.comp hu
  filter_upwards [ae_all_iff.2 fun n ↦ coeFn_prodCoordHalfLineLp d S (cutPt j (u n)),
    coeFn_prodCoordHalfLineLp d S (cutPt j t₀),
    ae_all_iff.2 fun k : Fin d ↦ ae_coord_ne d k (cutPt j t₀ k)] with ξ hn h0 hne
  simp_rw [hn, h0, prodCoordHalfLineInd_apply]
  refine tendsto_finset_prod_complex S fun k _ ↦ ?_
  rcases lt_or_gt_of_ne (hne k) with hlt | hgt
  · have hev : ∀ᶠ n in atTop, ¬ cutPt j (u n) k < ξ k := by
      filter_upwards [(hcut_lim k).eventually (lt_mem_nhds hlt)] with n hn'
      exact not_lt.2 hn'.le
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn'
    simp [halfLineIndicator_apply, hn', not_lt.2 hlt.le]
  · have hev : ∀ᶠ n in atTop, cutPt j (u n) k < ξ k :=
      (hcut_lim k).eventually (gt_mem_nhds hgt)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn'
    simp [halfLineIndicator_apply, hn', hgt]

private def blockIntegrand {d : ℕ} (m : EuclideanSpace ℝ (Fin d) → ℂ)
    (j : Fin d → ℤ) (S : Finset (Fin d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (t : Fin d → ℝ) : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  blockWeight m j S t •
    Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
      (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g)

private lemma continuous_blockIntegrand {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) (j : Fin d → ℤ) (S : Finset (Fin d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Continuous (blockIntegrand m j S g) :=
  (continuous_blockWeight hm j S).smul
    (continuous_prodCoordHalfLine_apply d j S (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g))

private lemma integrable_blockIntegrand {d : ℕ} {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
    (hm : SatisfiesLizorkinSymbolBound d 0 B m) (j : Fin d → ℤ) (S : Finset (Fin d))
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    Integrable (blockIntegrand m j S g) (cubeMeas d) := by
  let _ : IsProbabilityMeasure (cubeMeas d) := isProbabilityMeasure_cubeMeas d
  obtain ⟨_, _, hB0, _, _, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  refine Integrable.of_bound (continuous_blockIntegrand hm j S g).aestronglyMeasurable
    ((3 : ℝ) ^ d * B * ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g‖)
    (Eventually.of_forall fun t ↦ ?_)
  rw [blockIntegrand, norm_smul]
  have h1 : ‖blockWeight m j S t‖ ≤ (3 : ℝ) ^ d * B := norm_blockWeight_le hm j S t
  have h2 : ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
      (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g)‖ ≤
      ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g‖ := by
    calc _ ≤ ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))‖ *
            ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖prodCoordHalfLineLp d S (cutPt j t)‖ *
            ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g‖ := by
          gcongr; exact Lp.norm_fourierMultiplierCLM_le _
      _ ≤ 1 * ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g‖ := by
          gcongr; exact norm_prodCoordHalfLineLp_le_one d S (cutPt j t)
      _ = ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g‖ := one_mul _
  exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg (by positivity) hB0)

private lemma delta_posOrthant_eq_sum_integral {d : ℕ} {B : ℝ}
    {m : EuclideanSpace ℝ (Fin d) → ℂ} (hm : SatisfiesLizorkinSymbolBound d 0 B m)
    (j : Fin d → ℤ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    let mLp := (memLp_top_of_satisfiesLizorkinSymbolBound hm).toLp m
    let g := Lp.fourierMultiplierCLM ℂ (posOrthantLp d) f
    Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) =
      ∑ S : Finset (Fin d), ∫ t, blockIntegrand m j S g t ∂(cubeMeas d) := by
  intro mLp g
  let _ : IsProbabilityMeasure (cubeMeas d) := isProbabilityMeasure_cubeMeas d
  refine ext_inner_left ℂ fun h ↦ ?_
  rw [inner_sum]
  set ψ : EuclideanSpace ℝ (Fin d) → ℂ := fun ξ ↦
    inner ℂ ((𝓕 h : Lp ℂ 2 volume) ξ)
      ((𝓕 (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) : Lp ℂ 2 volume) ξ)
  have hψ_int : Integrable ψ volume :=
    L2.integrable_inner (𝓕 h : Lp ℂ 2 volume)
      (𝓕 (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) : Lp ℂ 2 volume)
  have hB0 : 0 ≤ B := (satisfiesLizorkinSymbolBound_iff.1 hm).2.2.1
  have hjoint_int : ∀ S : Finset (Fin d), Integrable
      (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
        blockWeight m j S p.1 * prodCoordHalfLineInd d S (cutPt j p.1) p.2 * ψ p.2)
      ((cubeMeas d).prod volume) := fun S ↦ by
    have hm1 : AEStronglyMeasurable
        (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ blockWeight m j S p.1)
        ((cubeMeas d).prod volume) :=
      ((continuous_blockWeight hm j S).comp continuous_fst).aestronglyMeasurable
    have hm2 : Measurable
        (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
          prodCoordHalfLineInd d S (cutPt j p.1) p.2) := by
      simp_rw [prodCoordHalfLineInd_apply]
      refine Finset.measurable_prod S fun k _ ↦ ?_
      have hcut_meas : Measurable
          (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦ cutPt j p.1 k) := by
        simp_rw [cutPt_apply]
        exact (continuous_const.mul
          ((continuous_apply k).comp ((continuous_clamp14 d).comp continuous_fst))).measurable
      have hset : MeasurableSet
          {p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) | cutPt j p.1 k < p.2 k} :=
        measurableSet_lt hcut_meas ((PiLp.continuous_apply 2 _ k).comp continuous_snd).measurable
      have heq : (fun p : (Fin d → ℝ) × EuclideanSpace ℝ (Fin d) ↦
            halfLineIndicator (cutPt j p.1 k) (p.2 k)) =
          fun p ↦ if cutPt j p.1 k < p.2 k then (1 : ℂ) else 0 :=
        funext fun p ↦ halfLineIndicator_apply _ _
      rw [heq]
      exact Measurable.ite hset measurable_const measurable_const
    refine ((integrable_const ((3 : ℝ) ^ d * B)).mul_prod hψ_int.norm).mono'
      ((hm1.mul hm2.aestronglyMeasurable).mul hψ_int.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul]
    calc ‖blockWeight m j S p.1‖ * ‖prodCoordHalfLineInd d S (cutPt j p.1) p.2‖ * ‖ψ p.2‖
        ≤ ((3 : ℝ) ^ d * B) * 1 * ‖ψ p.2‖ := by
          gcongr
          · exact norm_blockWeight_le hm j S p.1
          · exact norm_prodCoordHalfLineInd_le_one d S (cutPt j p.1) p.2
      _ = ((3 : ℝ) ^ d * B) * ‖ψ p.2‖ := by ring
  have hterm : ∀ S : Finset (Fin d),
      inner ℂ h (∫ t, blockIntegrand m j S g t ∂(cubeMeas d)) =
        ∫ ξ, (∫ t, blockWeight m j S t * prodCoordHalfLineInd d S (cutPt j t) ξ ∂(cubeMeas d)) *
          ψ ξ := by
    intro S
    rw [← innerSL_apply_apply (𝕜 := ℂ) h,
      ← (innerSL ℂ h).integral_comp_comm (integrable_blockIntegrand hm j S g)]
    have hinner_t : ∀ t : Fin d → ℝ,
        innerSL ℂ h (blockIntegrand m j S g t) =
          ∫ ξ, blockWeight m j S t * prodCoordHalfLineInd d S (cutPt j t) ξ * ψ ξ := by
      intro t
      rw [innerSL_apply_apply, blockIntegrand, inner_smul_right,
        Lp.inner_fourierMultiplierCLM_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_prodCoordHalfLineLp d S (cutPt j t)] with ξ hξ
      rw [hξ, mul_assoc]
    simp_rw [hinner_t]
    rw [← integral_prod _ (hjoint_int S), integral_prod_symm _ (hjoint_int S)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    exact integral_mul_const _ _
  simp_rw [hterm]
  have hint_S : ∀ S : Finset (Fin d), Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (∫ t, blockWeight m j S t * prodCoordHalfLineInd d S (cutPt j t) ξ ∂(cubeMeas d)) *
        ψ ξ) volume := fun S ↦ by
    simpa [integral_mul_const] using (hjoint_int S).integral_prod_right
  rw [← integral_finsetSum Finset.univ fun S _ ↦ hint_S S]
  have hcomm_aux : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp u) =
        Lp.fourierMultiplierCLM ℂ mLp (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) u) := by
    intro u
    rw [Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply,
      Lp.fourierMultiplierCLM_fourierMultiplierCLM_apply]
    refine congrArg (fun w ↦ Lp.fourierMultiplierCLM ℂ w u) ?_
    apply Lp.ext
    filter_upwards [Lp.coeFn_lpSMul (r := ∞) (prodHomLPLp d j) mLp,
      Lp.coeFn_lpSMul (r := ∞) mLp (prodHomLPLp d j)] with ξ h1 h2
    rw [h1, h2, Pi.smul_apply', Pi.smul_apply', smul_eq_mul, smul_eq_mul, mul_comm]
  have hcomm := hcomm_aux g
  rw [hcomm, Lp.inner_fourierMultiplierCLM_apply]
  refine integral_congr_ae ?_
  have hFg : ⇑(𝓕 (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) : Lp ℂ 2 volume) =ᵐ[volume]
      fun ξ ↦ (∏ k : Fin d, homLPSymbol1D (j k) (ξ k)) *
        (∏ k : Fin d, halfLineIndicator 0 (ξ k)) * ⇑(𝓕 f : Lp ℂ 2 volume) ξ := by
    have hFg0 : ⇑(𝓕 g : Lp ℂ 2 volume) =ᵐ[volume]
        fun ξ ↦ (∏ k : Fin d, halfLineIndicator 0 (ξ k)) * ⇑(𝓕 f : Lp ℂ 2 volume) ξ := by
      rw [Lp.fourier_fourierMultiplierCLM]
      filter_upwards [Lp.coeFn_lpSMul (r := 2) (posOrthantLp d) (𝓕 f),
        coeFn_posOrthantLp d] with ξ h1 h2
      rw [h1, Pi.smul_apply', h2, smul_eq_mul]
    rw [Lp.fourier_fourierMultiplierCLM]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (prodHomLPLp d j) (𝓕 g),
      coeFn_prodHomLPLp d j, hFg0] with ξ h1 h2 h3
    rw [h1, Pi.smul_apply', h2, h3, smul_eq_mul, mul_assoc]
    simp_rw [homLPSymbol1D_apply]
  filter_upwards [(memLp_top_of_satisfiesLizorkinSymbolBound hm).coeFn_toLp, hFg] with ξ hmξ hFξ
  rw [← Finset.sum_mul, hmξ]
  by_cases hbox : ∀ i : Fin d, (2 : ℝ) ^ (j i - 1) < ξ i ∧ ξ i ≤ (2 : ℝ) ^ (j i + 1)
  · rw [complex_ftc_dyadic_box hm j hbox]
  · have hzero : ⇑(𝓕 (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) : Lp ℂ 2 volume) ξ = 0 := by
      rw [hFξ]
      push Not at hbox
      obtain ⟨k, hk⟩ := hbox
      by_cases hpos : 0 < ξ k
      · have hlp0 : homLPSymbol1D (j k) (ξ k) = 0 := by
          rw [homLPSymbol1D_apply]
          by_cases h1 : (2 : ℝ) ^ (j k - 1) < ξ k
          · have hgt : (2 : ℝ) ^ (j k + 1) < ξ k := hk h1
            have hnot : ξ k ∉ tsupport (stdBump1D.littlewoodPaley (j k)) := fun hmem ↦ by
              have hle := (stdBump1D.tsupport_littlewoodPaley_subset (j k) hmem).2
              rw [Real.norm_eq_abs, abs_of_pos hpos, stdBump1D_rOut,
                ← zpow_add_one₀ two_ne_zero] at hle
              exact not_lt.2 hle hgt
            exact_mod_cast image_eq_zero_of_notMem_tsupport hnot
          · have hle : ‖ξ k‖ ≤ (2 : ℝ) ^ (j k - 1) * stdBump1D.rIn := by
              rw [Real.norm_eq_abs, abs_of_pos hpos, stdBump1D_rIn, mul_one]
              exact not_lt.1 h1
            exact_mod_cast stdBump1D.littlewoodPaley_eq_zero_of_norm_le hle
        rw [Finset.prod_eq_zero (Finset.mem_univ k) hlp0, zero_mul, zero_mul]
      · have h0 : halfLineIndicator 0 (ξ k) = 0 := by
          simp [halfLineIndicator_apply, hpos]
        rw [Finset.prod_eq_zero (f := fun i ↦ halfLineIndicator 0 (ξ i)) (Finset.mem_univ k) h0,
          mul_zero, zero_mul]
    simp only [ψ, hzero, inner_zero_right, mul_zero]

private def boxFinsetM (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma boxFinsetM_mono (d : ℕ) {a b : ℕ} (hab : a ≤ b) :
    boxFinsetM d a ⊆ boxFinsetM d b := by
  intro j hj
  simp only [boxFinsetM, Fintype.mem_piFinset, Finset.mem_Icc] at hj ⊢
  intro k
  have hjk := hj k
  exact ⟨by omega, by omega⟩

private lemma exists_subset_boxFinsetM (d : ℕ) (s : Finset (Fin d → ℤ)) :
    ∃ N : ℕ, s ⊆ boxFinsetM d N := by
  refine ⟨s.sup fun j ↦ Finset.univ.sup fun k : Fin d ↦ (j k).natAbs, fun j hj ↦ ?_⟩
  simp only [boxFinsetM, Fintype.mem_piFinset, Finset.mem_Icc]
  intro k
  have h1 : (j k).natAbs ≤ Finset.univ.sup fun k' : Fin d ↦ (j k').natAbs :=
    Finset.le_sup (f := fun k' : Fin d ↦ (j k').natAbs) (Finset.mem_univ k)
  have h2 : (Finset.univ.sup fun k' : Fin d ↦ (j k').natAbs) ≤
      s.sup fun j' ↦ Finset.univ.sup fun k' : Fin d ↦ (j' k').natAbs :=
    Finset.le_sup (f := fun j' ↦ Finset.univ.sup fun k' : Fin d ↦ (j' k').natAbs) hj
  have h3 := h1.trans h2
  omega

private lemma coeFn_sum_singleCompLpL_M {E ι : Type*} [MeasurableSpace E] {μ : Measure E}
    [DecidableEq ι] (s : Finset ι) (u : ι → Lp ℂ 2 μ) :
    (fun x ↦ ‖(∑ i ∈ s,
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).compLpL 2 μ (u i)) x‖ₑ) =ᵐ[μ]
      fun x ↦ (∑ i ∈ s, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
  filter_upwards [Lp.coeFn_fun_finsetSum s fun i ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).compLpL 2 μ (u i),
    (ae_ball_iff s.countable_toSet).2 fun i _ ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).coeFn_compLpL (u i)] with x h1 h2
  rw [h1]
  have hsum : ∑ i ∈ s,
      ((lp.singleContinuousLinearMap ℂ (fun _ : ι ↦ ℂ) 2 i).compLpL 2 μ (u i)) x =
      ∑ i ∈ s, lp.single 2 i (u i x) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [h2 i hi]; rfl
  rw [hsum, ← ofReal_norm, lp.norm_eq_tsum_rpow (by simp : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hcoord : ∀ j : ι,
      ‖(∑ i ∈ s, lp.single (E := fun _ : ι ↦ ℂ) 2 i (u i x)) j‖ ^ (2 : ℝ) =
        if j ∈ s then ‖u j x‖ ^ (2 : ℝ) else 0 := fun j ↦ by
    have hval : (∑ i ∈ s, lp.single (E := fun _ : ι ↦ ℂ) 2 i (u i x)) j =
        if j ∈ s then u j x else 0 := by
      have happ : ∀ t : Finset ι,
          (∑ i ∈ t, lp.single (E := fun _ : ι ↦ ℂ) 2 i (u i x)) j =
            ∑ i ∈ t, (lp.single (E := fun _ : ι ↦ ℂ) 2 i (u i x)) j := fun t ↦ by
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a s' ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, FunLike.coe_add, Pi.add_apply, ih]
      rw [happ s]
      by_cases hj : j ∈ s
      · simp only [hj, ite_true]
        rw [Finset.sum_eq_single j]
        · simp [lp.single_apply]
        · intro i _ hij; simp [lp.single_apply, hij.symm]
        · intro h; exact absurd hj h
      · simp only [hj, ite_false]
        exact Finset.sum_eq_zero fun i hi ↦ by
          have hij : j ≠ i := fun h ↦ hj (h ▸ hi)
          simp [lp.single_apply, hij]
    rw [hval]
    split_ifs <;> simp
  simp_rw [hcoord]
  have htsum : (∑' i : ι, if i ∈ s then ‖u i x‖ ^ (2 : ℝ) else 0) =
      ∑ i ∈ s, ‖u i x‖ ^ (2 : ℝ) := by
    rw [tsum_eq_sum (s := s) (fun i hi ↦ by simp only [hi, ite_false])]
    exact Finset.sum_congr rfl fun i hi ↦ by simp only [hi, ite_true]
  rw [htsum, ← ENNReal.ofReal_rpow_of_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by norm_num),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.rpow_two, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma exists_eLpNorm_posOrthant_le_of_satisfiesLizorkinSymbolBound (d : ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
      (hm : SatisfiesLizorkinSymbolBound d 0 B m)
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ ((memLp_top_of_satisfiesLizorkinSymbolBound hm).toLp m)
        (Lp.fourierMultiplierCLM ℂ (posOrthantLp d) f)) p volume ≤
        C * ENNReal.ofReal B * eLpNorm f p volume := by
  obtain ⟨C_rev, hC_rev⟩ := exists_eLpNorm_le_prodHomLP (F := ℂ) d hp hp_top
  obtain ⟨C_fwd, hC_fwd⟩ := exists_eLpNorm_prodHomLP_le (F := ℂ) d hp hp_top
  have hC_half_all : ∀ S : Finset (Fin d), ∃ C : ℝ≥0, ∀ (s : Finset (Fin d → ℤ))
      (a : (Fin d → ℤ) → Fin d → ℝ)
      (u : (Fin d → ℤ) → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (fun x ↦ (∑ i ∈ s,
          ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (a i)) (u i) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
        p volume ≤
        C * eLpNorm (fun x ↦ (∑ i ∈ s, ‖u i x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
    fun S ↦ by
      obtain ⟨C, hC⟩ := exists_eLpNorm_prodCoordHalfLine_family_le d hp hp_top S
      exact ⟨C, fun s a u ↦ hC s a u⟩
  choose C_half hC_half using hC_half_all
  obtain ⟨C_orth, hC_orth⟩ := exists_eLpNorm_prodCoordHalfLine_family_le d hp hp_top Finset.univ
  let C_sum : ℝ≥0 := ∑ S : Finset (Fin d), C_half S
  refine ⟨C_rev * C_sum * (3 : ℝ≥0) ^ d * C_fwd * C_orth, fun {B} {m} hm f ↦ ?_⟩
  set mLp := (memLp_top_of_satisfiesLizorkinSymbolBound hm).toLp m
  set g := Lp.fourierMultiplierCLM ℂ (posOrthantLp d) f
  let F := lp (fun _ : Fin d → ℤ ↦ ℂ) 2
  have hbox_bound : ∀ N : ℕ,
      eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
          ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) x‖ₑ ^
            2) ^ (2⁻¹ : ℝ)) p volume ≤
        ↑(C_sum * (3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
          eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
            ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
    intro N
    let μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))
    let ιj : (Fin d → ℤ) → Lp ℂ 2 μ →L[ℂ] Lp F 2 μ := fun j ↦
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin d → ℤ ↦ ℂ) 2 j).compLpL 2 μ
    let vBox : Lp F 2 μ := ∑ j ∈ boxFinsetM d N,
      ιj j (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g))
    have hv_norm : eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
          ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) x‖ₑ ^
            2) ^ (2⁻¹ : ℝ)) p volume = eLpNorm vBox p volume := by
      rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable vBox)]
      exact (eLpNorm_congr_ae (coeFn_sum_singleCompLpL_M (boxFinsetM d N) _)).symm
    have hv_eq : vBox = ∑ S : Finset (Fin d),
        ∫ t, (∑ j ∈ boxFinsetM d N, ιj j (blockIntegrand m j S g t)) ∂(cubeMeas d) := by
      have hstep : ∀ j : Fin d → ℤ,
          Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) =
            ∑ S : Finset (Fin d), ∫ t, blockIntegrand m j S g t ∂(cubeMeas d) :=
        fun j ↦ delta_posOrthant_eq_sum_integral hm j f
      dsimp only [vBox]
      simp_rw [hstep, map_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hcomm_j : ∀ j ∈ boxFinsetM d N,
          ιj j (∫ t, blockIntegrand m j S g t ∂(cubeMeas d)) =
            ∫ t, ιj j (blockIntegrand m j S g t) ∂(cubeMeas d) := fun j _ ↦
        ((ιj j).integral_comp_comm (integrable_blockIntegrand hm j S g)).symm
      rw [Finset.sum_congr rfl hcomm_j, ← integral_finsetSum]
      intro j _
      exact (ιj j).integrable_comp (integrable_blockIntegrand hm j S g)
    rw [hv_norm, hv_eq]
    have hS_bound : ∀ S : Finset (Fin d),
        eLpNorm (∫ t, (∑ j ∈ boxFinsetM d N, ιj j (blockIntegrand m j S g t)) ∂(cubeMeas d) :
            Lp F 2 μ) p volume ≤
        ↑(C_half S) * ↑((3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
          eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
            ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
      intro S
      refine eLpNorm_integral_cubeMeas_le hp.le hp_top
        (continuous_finsetSum _ fun j _ ↦
          (ιj j).continuous.comp (continuous_blockIntegrand hm j S g)) fun t _ ↦ ?_
      rw [← eLpNorm_eNorm _ (Lp.aestronglyMeasurable _)]
      dsimp only [Function.comp_apply, ιj]
      rw [eLpNorm_congr_ae (coeFn_sum_singleCompLpL_M (boxFinsetM d N) _)]
      have hpw : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
          (∑ j ∈ boxFinsetM d N, ‖blockIntegrand m j S g t x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) ≤
            ENNReal.ofReal ((3 : ℝ) ^ d * B) *
              (∑ j ∈ boxFinsetM d N,
                ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                  (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
        filter_upwards [(ae_ball_iff (boxFinsetM d N).countable_toSet).2 fun j _ ↦
            Lp.coeFn_smul (blockWeight m j S t)
              (Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g))] with x hx
        have hsum_le : ∑ j ∈ boxFinsetM d N, ‖blockIntegrand m j S g t x‖ₑ ^ 2 ≤
            ENNReal.ofReal ((3 : ℝ) ^ d * B) ^ 2 *
              ∑ j ∈ boxFinsetM d N,
                ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                  (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [blockIntegrand, hx j hj, Pi.smul_apply, eNorm_smul, mul_pow]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (norm_blockWeight_le hm j S t)
        calc (∑ j ∈ boxFinsetM d N, ‖blockIntegrand m j S g t x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)
            ≤ (ENNReal.ofReal ((3 : ℝ) ^ d * B) ^ 2 *
                ∑ j ∈ boxFinsetM d N,
                  ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                    (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) :=
              ENNReal.rpow_le_rpow hsum_le (by norm_num)
          _ = ENNReal.ofReal ((3 : ℝ) ^ d * B) *
                (∑ j ∈ boxFinsetM d N,
                  ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                    (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ) := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
                ← ENNReal.rpow_mul]
              norm_num
      have hmeas_lhs : AEStronglyMeasurable (fun x ↦ (∑ j ∈ boxFinsetM d N,
            ‖blockIntegrand m j S g t x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
        ((Finset.aemeasurable_fun_sum _ fun j _ ↦
          (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
      have hmeas_rhs : AEStronglyMeasurable (fun x ↦ (∑ j ∈ boxFinsetM d N,
            ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
              (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) volume :=
        ((Finset.aemeasurable_fun_sum _ fun j _ ↦
          (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable
      calc eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
              ‖blockIntegrand m j S g t x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume
          ≤ eLpNorm (fun x ↦ ENNReal.ofReal ((3 : ℝ) ^ d * B) *
              (∑ j ∈ boxFinsetM d N,
                ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                  (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
              p volume :=
            eLpNorm_mono_eNorm_ae hmeas_lhs (hpw.mono fun x hx ↦ by simpa [eNorm_eq_self] using hx)
        _ = ENNReal.ofReal ((3 : ℝ) ^ d * B) *
              eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
                ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                  (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
                p volume := by
            have hfin : ENNReal.ofReal ((3 : ℝ) ^ d * B) ≠ ⊤ := ENNReal.ofReal_ne_top
            have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
            have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
            have hmeas_mul : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal ((3 : ℝ) ^ d * B) *
                (∑ j ∈ boxFinsetM d N,
                  ‖Lp.fourierMultiplierCLM ℂ (prodCoordHalfLineLp d S (cutPt j t))
                    (Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g) x‖ₑ ^ 2) ^ (2⁻¹ : ℝ))
                volume := (hmeas_rhs.aemeasurable.const_mul _).aestronglyMeasurable
            rw [eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_mul,
              eLpNorm_eq_eLpNorm' hp0 hp_top hmeas_rhs,
              eLpNorm'_eq_lintegral_eNorm, eLpNorm'_eq_lintegral_eNorm]
            simp only [eNorm_eq_self, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
            rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp_pos.le hfin),
              ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
              ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ d * B) *
              (↑(C_half S) * eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
                ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) := by
            gcongr
            exact hC_half S (boxFinsetM d N) (fun j ↦ cutPt j t)
              (fun j ↦ Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g)
        _ = ↑(C_half S) * ↑((3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
              eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
                ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
              ENNReal.ofReal_ofNat]
            push_cast; ring
    calc eLpNorm (∑ S : Finset (Fin d),
            ∫ t, (∑ j ∈ boxFinsetM d N, ιj j (blockIntegrand m j S g t)) ∂(cubeMeas d) :
              Lp F 2 μ) p volume
        ≤ ∑ S : Finset (Fin d), eLpNorm
            (∫ t, (∑ j ∈ boxFinsetM d N, ιj j (blockIntegrand m j S g t)) ∂(cubeMeas d) :
              Lp F 2 μ) p volume :=
          eLpNorm_finset_sum_Lp_le hp.le Finset.univ _
      _ ≤ ∑ S : Finset (Fin d), ↑(C_half S) * ↑((3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
            eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
              ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume :=
          Finset.sum_le_sum fun S _ ↦ hS_bound S
      _ = ↑(C_sum * (3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
            eLpNorm (fun x ↦ (∑ j ∈ boxFinsetM d N,
              ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
          simp_rw [← Finset.sum_mul, C_sum]
          push_cast; ring
  have htsum_box : ∀ (a : (Fin d → ℤ) → ℝ≥0∞),
      (∑' j : Fin d → ℤ, a j) = ⨆ N : ℕ, ∑ j ∈ boxFinsetM d N, a j := fun a ↦ by
    rw [tsum_eq_iSup_sum]
    refine le_antisymm (iSup_le fun s ↦ ?_)
      (iSup_le fun N ↦ le_iSup (fun s : Finset (Fin d → ℤ) ↦ ∑ j ∈ s, a j) (boxFinsetM d N))
    obtain ⟨N, hN⟩ := exists_subset_boxFinsetM d s
    exact (Finset.sum_le_sum_of_subset hN).trans
      (le_iSup (fun n : ℕ ↦ ∑ j ∈ boxFinsetM d n, a j) N)
  have hsq_le : eLpNorm (fun x ↦ (∑' j : Fin d → ℤ,
        ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) x‖ₑ ^
          2) ^ (2⁻¹ : ℝ)) p volume ≤
      ↑(C_sum * (3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
        eLpNorm (fun x ↦ (∑' j : Fin d → ℤ,
          ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume := by
    let H : ℕ → EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun N x ↦
      (∑ j ∈ boxFinsetM d N,
        ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) x‖ₑ ^
          2) ^ (2⁻¹ : ℝ)
    have hsup : ∀ x, (∑' j : Fin d → ℤ,
          ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) x‖ₑ ^
            2) ^ (2⁻¹ : ℝ) = ⨆ N, H N x := fun x ↦ by
      rw [← ENNReal.iSup_rpow_of_pos (by norm_num), htsum_box]
    have hmeasH : ∀ N, AEMeasurable (H N) volume := fun N ↦
      (Finset.aemeasurable_fun_sum _ fun j _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _
    have hmonoH : ∀ x, Monotone fun N ↦ H N x := fun x a b hab ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (boxFinsetM_mono d hab)) (by norm_num)
    simp_rw [hsup]
    rw [eLpNorm_iSup_eq_iSup_eLpNorm hmeasH (.of_forall hmonoH)]
    refine iSup_le fun N ↦ (hbox_bound N).trans ?_
    gcongr
    refine eLpNorm_mono_eNorm
      ((Finset.aemeasurable_fun_sum _ fun j _ ↦
        (Lp.aestronglyMeasurable _).eNorm.pow_const 2).pow_const _).aestronglyMeasurable fun x ↦ ?_
    simpa [eNorm_eq_self] using ENNReal.rpow_le_rpow (sum_le_tsum _) (by norm_num)
  have hg_le : eLpNorm g p volume ≤ ↑C_orth * eLpNorm f p volume := by
    have h := hC_orth ({()} : Finset Unit) (fun _ _ ↦ 0) (fun _ ↦ f)
    have hsq : ∀ a : ℝ≥0∞, (a ^ 2) ^ (2⁻¹ : ℝ) = a := fun a ↦ by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    simpa only [Finset.sum_singleton, hsq, eLpNorm_eNorm _ (Lp.aestronglyMeasurable _), g,
      posOrthantLp_def] using h
  calc eLpNorm (Lp.fourierMultiplierCLM ℂ mLp g) p volume
      ≤ ↑C_rev * eLpNorm (fun x ↦ (∑' j : Fin d → ℤ,
          ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) (Lp.fourierMultiplierCLM ℂ mLp g) x‖ₑ ^
            2) ^ (2⁻¹ : ℝ)) p volume := hC_rev _
    _ ≤ ↑C_rev * (↑(C_sum * (3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
          eLpNorm (fun x ↦ (∑' j : Fin d → ℤ,
            ‖Lp.fourierMultiplierCLM ℂ (prodHomLPLp d j) g x‖ₑ ^ 2) ^ (2⁻¹ : ℝ)) p volume) := by
        gcongr
    _ ≤ ↑C_rev * (↑(C_sum * (3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
          (↑C_fwd * eLpNorm g p volume)) := by
        gcongr; exact hC_fwd g
    _ ≤ ↑C_rev * (↑(C_sum * (3 : ℝ≥0) ^ d) * ENNReal.ofReal B *
          (↑C_fwd * (↑C_orth * eLpNorm f p volume))) := by
        gcongr
    _ = ↑(C_rev * C_sum * (3 : ℝ≥0) ^ d * C_fwd * C_orth) * ENNReal.ofReal B *
          eLpNorm f p volume := by
        push_cast; ring

/-- **$L^p$ Marcinkiewicz bound for `Lp.fourierMultiplierCLM`**: for every dimension
$d \in \mathbb{N}$ and every exponent $1 < p < \infty$, there exists $C = C(d, p) \ge 0$
such that for every symbol $m : \mathbb{R}^d \to \mathbb{C}$ satisfying
`SatisfiesLizorkinSymbolBound d 0 B m`, the $L^2$ Fourier multiplier with symbol $m$ obeys
$\|T_m f\|_p \le C B \|f\|_p$ for all $f \in L^2(\mathbb{R}^d; \mathbb{C})$. -/
theorem exists_eLpNorm_fourierMultiplierCLM_le_of_satisfiesLizorkinSymbolBound (d : ℕ)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ⊤) :
    ∃ C : ℝ≥0, ∀ {B : ℝ} {m : EuclideanSpace ℝ (Fin d) → ℂ}
      (hm : SatisfiesLizorkinSymbolBound d 0 B m)
      (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      eLpNorm (Lp.fourierMultiplierCLM ℂ ((memLp_top_of_satisfiesLizorkinSymbolBound hm).toLp m) f)
          p volume ≤
        C * ENNReal.ofReal B * eLpNorm f p volume := by
  obtain ⟨C_pos, hC_pos⟩ :=
    exists_eLpNorm_posOrthant_le_of_satisfiesLizorkinSymbolBound d hp hp_top
  refine ⟨(2 : ℝ≥0) ^ d * C_pos, fun {B} {m} hm f ↦ ?_⟩
  set mLp := (memLp_top_of_satisfiesLizorkinSymbolBound hm).toLp m
  rw [sum_orthant_compMeasurePreserving_fourierMultiplierCLM mLp f]
  have hσ_le : ∀ σ : Fin d → Bool,
      eLpNorm (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
        (Lp.fourierMultiplierCLM ℂ
          (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp)
          (Lp.fourierMultiplierCLM ℂ (posOrthantLp d)
            (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f))))
        p volume ≤
      ↑C_pos * ENNReal.ofReal B * eLpNorm f p volume := by
    intro σ
    have hmσ : SatisfiesLizorkinSymbolBound d 0 B (m ∘ signFlip d σ) :=
      satisfiesLizorkinSymbolBound_comp_signFlip hm σ
    have hmLp_eq : Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp =
        (memLp_top_of_satisfiesLizorkinSymbolBound hmσ).toLp (m ∘ signFlip d σ) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_compMeasurePreserving mLp (signFlip d σ).measurePreserving,
        (signFlip d σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (memLp_top_of_satisfiesLizorkinSymbolBound hm).coeFn_toLp,
        (memLp_top_of_satisfiesLizorkinSymbolBound hmσ).coeFn_toLp] with ξ h1 h2 h3
      rw [h1]
      dsimp only [mLp]
      rw [h2, h3]
    have heLp_iso : ∀ u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        eLpNorm (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving u)
          p volume = eLpNorm u p volume := fun u ↦ by
      rw [eLpNorm_congr_ae (Lp.coeFn_compMeasurePreserving u (signFlip d σ).measurePreserving)]
      exact MeasureTheory.eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u)
        (signFlip d σ).measurePreserving
    rw [heLp_iso, hmLp_eq]
    calc eLpNorm (Lp.fourierMultiplierCLM ℂ
            ((memLp_top_of_satisfiesLizorkinSymbolBound hmσ).toLp (m ∘ signFlip d σ))
            (Lp.fourierMultiplierCLM ℂ (posOrthantLp d)
              (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f)))
            p volume
        ≤ ↑C_pos * ENNReal.ofReal B *
            eLpNorm (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f)
              p volume := hC_pos hmσ _
      _ = ↑C_pos * ENNReal.ofReal B * eLpNorm f p volume := by rw [heLp_iso]
  calc eLpNorm (∑ σ : Fin d → Bool,
          Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
            (Lp.fourierMultiplierCLM ℂ
              (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp)
              (Lp.fourierMultiplierCLM ℂ (posOrthantLp d)
                (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f))) :
            Lp ℂ 2 volume) p volume
      ≤ ∑ σ : Fin d → Bool, eLpNorm
          (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving
            (Lp.fourierMultiplierCLM ℂ
              (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving mLp)
              (Lp.fourierMultiplierCLM ℂ (posOrthantLp d)
                (Lp.compMeasurePreserving (signFlip d σ) (signFlip d σ).measurePreserving f))))
          p volume := eLpNorm_finset_sum_Lp_le hp.le Finset.univ _
    _ ≤ ∑ _σ : Fin d → Bool, ↑C_pos * ENNReal.ofReal B * eLpNorm f p volume :=
        Finset.sum_le_sum fun σ _ ↦ hσ_le σ
    _ = ↑((2 : ℝ≥0) ^ d * C_pos) * ENNReal.ofReal B * eLpNorm f p volume := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        push_cast; ring

/-- **standard Lean axioms $d$-dimensional Marcinkiewicz Fourier multiplier theorem**: for
every dimension
$d \in \mathbb{N}$ and every exponent $1 < q < \infty$, there exists a strictly positive constant
$C = C(d, q) > 0$ such that every symbol $m : \mathbb{R}^d \to \mathbb{C}$ satisfying the
Marcinkiewicz condition `SatisfiesLizorkinSymbolBound d 0 B m` is an $L^q(\mathbb{R}^d; \mathbb{C})$
Fourier multiplier with operator norm bound $C B$. -/
theorem marcinkiewicz_fourier_multiplier_pure (d : ℕ) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : ℝ) (m : EuclideanSpace ℝ (Fin d) → ℂ),
        SatisfiesLizorkinSymbolBound d 0 B m →
        IsEuclideanLpMultiplier d q q (C * B) m := by
  have hp : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hq)).2 hq
  have hp_top : ENNReal.ofReal q ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨C₀, hC₀⟩ :=
    exists_eLpNorm_fourierMultiplierCLM_le_of_satisfiesLizorkinSymbolBound d hp hp_top
  refine ⟨(C₀ : ℝ) + 1, by positivity, fun B m hm ↦ ?_⟩
  obtain ⟨_, _, hB0, hint_m, _, _⟩ := satisfiesLizorkinSymbolBound_iff.1 hm
  refine isEuclideanLpMultiplier_iff.2 ⟨mul_nonneg (by positivity) hB0, fun φ ↦ ?_⟩
  have hmem := memLp_top_of_satisfiesLizorkinSymbolBound hm
  have hae := coeFn_fourierMultiplierCLM_schwartz_eq_euclidean hmem φ
  have hbound := hC₀ hm (φ.toLp 2 volume)
  have hφ_eq : eLpNorm (φ.toLp 2 volume) (ENNReal.ofReal q) volume =
      eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume :=
    eLpNorm_congr_ae (φ.coeFn_toLp two_ne_zero volume)
  have hT_eq : eLpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal q) volume =
      eLpNorm (Lp.fourierMultiplierCLM ℂ (hmem.toLp m) (φ.toLp 2 volume))
        (ENNReal.ofReal q) volume :=
    eLpNorm_congr_ae hae.symm
  have hφ_mem : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume :=
    φ.memLp (ENNReal.ofReal q) (zero_le_one.trans_lt hp).ne' volume
  have hT_lt : eLpNorm (euclideanFourierMultiplierOp m φ) (ENNReal.ofReal q) volume < ⊤ := by
    rw [hT_eq]
    refine hbound.trans_lt ?_
    rw [hφ_eq]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)
      hφ_mem.eLpNorm_lt_top
  refine ⟨hint_m φ, (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans hp)).2 hT_lt, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, hT_eq]
  calc (eLpNorm (Lp.fourierMultiplierCLM ℂ (hmem.toLp m) (φ.toLp 2 volume))
          (ENNReal.ofReal q) volume).toReal
      ≤ (↑C₀ * ENNReal.ofReal B *
          eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume).toReal := by
        rw [← hφ_eq]
        exact ENNReal.toReal_mono
          (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top)
            (hφ_eq ▸ hφ_mem.eLpNorm_lt_top.ne))
          hbound
    _ = (C₀ : ℝ) * B *
          (eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
          ENNReal.toReal_ofReal hB0]
    _ ≤ ((C₀ : ℝ) + 1) * B *
          (eLpNorm (φ : EuclideanSpace ℝ (Fin d) → ℂ) (ENNReal.ofReal q) volume).toReal := by
        gcongr
        · linarith

end MarcinkiewiczTheorem

end TauCeti.PDE
