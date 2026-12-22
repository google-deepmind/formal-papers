/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.SymplecticFloer.ManifoldNeck
import PaperLib.Geometry.SymplecticFloer.CurveRegularity
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Rat.Denumerable
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Calculus.Equicontinuity
import TauCeti.Analysis.Calculus.FDeriv.LipschitzLimit
import TauCeti.Geometry.Symplectic.Floer.WeakLimit
import TauCeti.MeasureTheory.Integral.EnergyConcentration
import TauCeti.Topology.ContinuousMap.Ascoli
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Local Darboux compactness, `L¹` energy convergence, and bubbling finsets

Building on `PaperLib.Geometry.SymplecticFloer.ManifoldNeck`, this module establishes local
Gromov compactness on open subsets `Ω ⊆ ℂ` for smooth `J`-holomorphic curves into a symplectic
manifold equipped with a `DarbouxAtlas`:

1. **Cantor diagonal extraction** (`exists_diagonal_subseq`): extracts a single strictly increasing
   subsequence satisfying a countable family of tail-invariant hereditary properties.
2. **Single-disc chart compactness** (`DarbouxAtlas.exists_subseq_disc_compactness`): given a
   uniform energy density bound on a small disc, traps a subsequence in a single Darboux chart,
   applies Arzelà–Ascoli, weak Floer limits, and elliptic regularity to obtain a smooth
   `J`-holomorphic limit.
3. **`L¹` energy density convergence**
   (`DarbouxAtlas.tendsto_setIntegral_abs_sub_complexAreaDensity_zero`): locally uniform
   convergence in a Darboux chart implies `L¹(K)` convergence of `complexAreaDensity`.
4. **Compact-open and `L¹_loc` convergence under local energy bounds**
   (`DarbouxAtlas.exists_subseq_tendsto_of_locally_bounded`): rational-disc diagonalization and
   gluing across charts yield a smooth `J`-holomorphic limit with compact-open convergence on
   `C(Ω, M)` and `L¹(K)` energy convergence on every compact `K ⊆ Ω`.
5. **Bubbling finsets with removable singularities**
   (`DarbouxAtlas.exists_subseq_bubbling_finset_of_mean_value`): extracts a finite bubbling set
   `Z ⊆ Ω`, a smoothly extended `J`-holomorphic limit on all of `Ω`, compact-open and `L¹_loc`
   convergence on `Ω \ Z`, and the energy defect bound `∫_Ω e(u_∞) + |Z| · δ_M ≤ E`.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Section 4.6.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff EuclideanSpace Manifold Real RealInnerProductSpace

namespace TauCeti

/-! ### Cantor diagonal extraction and `L¹` set-integral convergence -/

/-- **Cantor diagonal subsequence extraction.**
Given predicates `P : ℕ → (ℕ → ℕ) → Prop` that are hereditary under strictly increasing
subsequences, invariant under tail-shifts, and achievable step-by-step from any strictly increasing
subsequence, there exists a single strictly increasing subsequence `φ : ℕ → ℕ` satisfying
`∀ n, P n φ`. -/
theorem exists_diagonal_subseq (P : ℕ → (ℕ → ℕ) → Prop)
    (hstep : ∀ (n : ℕ) (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ P n (φ ∘ ψ))
    (hsub : ∀ (n : ℕ) (φ ψ : ℕ → ℕ), StrictMono ψ → P n φ → P n (φ ∘ ψ))
    (hshift : ∀ (n m : ℕ) (φ : ℕ → ℕ), P n (fun j ↦ φ (m + j)) → P n φ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, P n φ := by
  classical
  let next : ℕ → {f : ℕ → ℕ // StrictMono f} → {f : ℕ → ℕ // StrictMono f} :=
    fun n ⟨f, hf⟩ ↦
      let ψ := Classical.choose (hstep n f hf)
      ⟨f ∘ ψ, hf.comp (Classical.choose_spec (hstep n f hf)).1⟩
  let seq : ℕ → {f : ℕ → ℕ // StrictMono f} := Nat.rec ⟨id, strictMono_id⟩ next
  let F : ℕ → ℕ → ℕ := fun n ↦ (seq n).val
  have hF_mono : ∀ n, StrictMono (F n) := fun n ↦ (seq n).property
  have hF_step : ∀ n, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ F (n + 1) = F n ∘ ψ ∧ P n (F (n + 1)) := by
    intro n
    let spec := Classical.choose_spec (hstep n (F n) (hF_mono n))
    exact ⟨Classical.choose (hstep n (F n) (hF_mono n)), spec.1, rfl, spec.2⟩
  choose ψ hψ_mono hψ_eq hF_P using hF_step
  let G : ℕ → ℕ → ℕ → ℕ := fun n ↦ Nat.rec id fun k g ↦ g ∘ ψ (n + k)
  have hG_mono : ∀ n k, StrictMono (G n k) := by
    intro n k
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hψ_mono (n + k))
  have hG_eq : ∀ n k, F (n + k) = F n ∘ G n k := by
    intro n k
    induction k with
    | zero => rfl
    | succ k ih =>
      change F ((n + k) + 1) = F n ∘ (G n k ∘ ψ (n + k))
      rw [hψ_eq (n + k), ih]
      rfl
  let φ : ℕ → ℕ := fun n ↦ F (n + 1) n
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun n ↦ ?_
    change F (n + 1) n < F (n + 2) (n + 1)
    rw [hψ_eq (n + 1), Function.comp_apply]
    have hge : n + 1 ≤ ψ (n + 1) (n + 1) := (hψ_mono (n + 1)).id_le (n + 1)
    exact hF_mono (n + 1) (Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hge)
  refine ⟨φ, hφ_mono, fun n ↦ ?_⟩
  refine hshift n n φ ?_
  let θ : ℕ → ℕ := fun j ↦ G (n + 1) j (n + j)
  have hθ_mono : StrictMono θ := by
    refine strictMono_nat_of_lt_succ fun j ↦ ?_
    change G (n + 1) j (n + j) < G (n + 1) (j + 1) (n + (j + 1))
    change G (n + 1) j (n + j) < G (n + 1) j (ψ (n + 1 + j) (n + j + 1))
    have hge : n + j + 1 ≤ ψ (n + 1 + j) (n + j + 1) :=
      (hψ_mono (n + 1 + j)).id_le (n + j + 1)
    exact hG_mono (n + 1) j (Nat.lt_of_lt_of_le (Nat.lt_succ_self (n + j)) hge)
  have htail_eq : (fun j ↦ φ (n + j)) = F (n + 1) ∘ θ := by
    funext j
    have heq := congrArg (fun f : ℕ → ℕ ↦ f (n + j)) (hG_eq (n + 1) j)
    have hidx : n + j + 1 = n + 1 + j := by omega
    change F (n + j + 1) (n + j) = F (n + 1) (G (n + 1) j (n + j))
    rw [hidx]
    exact heq
  rw [htail_eq]
  exact hsub n (F (n + 1)) θ hθ_mono (hF_P n)

/-- `L¹(K)` convergence of real-valued functions implies convergence of set integrals on every
subset `S ⊆ K`. -/
theorem tendsto_setIntegral_of_tendsto_abs_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {K S : Set X} {f : ℕ → X → ℝ} {g : X → ℝ} (hSK : S ⊆ K)
    (hf : ∀ k, IntegrableOn (f k) K μ) (hg : IntegrableOn g K μ)
    (hlim : Tendsto (fun k ↦ ∫ x in K, |f k x - g x| ∂μ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ x in S, f k x ∂μ) atTop (𝓝 (∫ x in S, g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hlim
  rw [← integral_sub ((hf k).mono_set hSK) (hg.mono_set hSK)]
  have h1 : ‖∫ x in S, (f k x - g x) ∂μ‖ ≤ ∫ x in S, |f k x - g x| ∂μ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x ↦ f k x - g x)
  have h2 : ∫ x in S, |f k x - g x| ∂μ ≤ ∫ x in K, |f k x - g x| ∂μ :=
    setIntegral_mono_set (((hf k).sub hg).abs)
      (Eventually.of_forall fun _ ↦ abs_nonneg _) hSK.eventuallySubset
  exact h1.trans h2

/-- Finite-cover subadditivity for set integrals of nonnegative functions. -/
theorem setIntegral_le_sum_of_subset_biUnion {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Finset ι} {K : Set X} {B : ι → Set X} {f : X → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hB_meas : ∀ i ∈ s, MeasurableSet (B i))
    (hB_int : ∀ i ∈ s, IntegrableOn f (B i) μ) (hK_sub : K ⊆ ⋃ i ∈ s, B i) :
    ∫ x in K, f x ∂μ ≤ ∑ i ∈ s, ∫ x in B i, f x ∂μ := by
  classical
  have haux : ∀ t : Finset ι, (∀ i ∈ t, MeasurableSet (B i)) →
      (∀ i ∈ t, IntegrableOn f (B i) μ) →
      IntegrableOn f (⋃ i ∈ t, B i) μ ∧
        ∫ x in ⋃ i ∈ t, B i, f x ∂μ ≤ ∑ i ∈ t, ∫ x in B i, f x ∂μ := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _ _
      simp
    | @insert a t ha ih =>
      intro htm hti
      obtain ⟨hU_int, hU_le⟩ := ih (fun i hi ↦ htm i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hti i (Finset.mem_insert_of_mem hi))
      have hU_meas : MeasurableSet (⋃ i ∈ t, B i) :=
        Finset.measurableSet_biUnion t fun i hi ↦ htm i (Finset.mem_insert_of_mem hi)
      have ha_m : MeasurableSet (B a) := htm a (Finset.mem_insert_self a t)
      have ha_i : IntegrableOn f (B a) μ := hti a (Finset.mem_insert_self a t)
      have hunion_eq : (⋃ i ∈ insert a t, B i) = B a ∪ ((⋃ i ∈ t, B i) \ B a) := by
        rw [Finset.set_biUnion_insert, Set.union_sdiff_self]
      rw [hunion_eq, Finset.sum_insert ha]
      refine ⟨ha_i.union (hU_int.mono_set sdiff_subset), ?_⟩
      rw [setIntegral_union disjoint_sdiff_self_right (hU_meas.diff ha_m) ha_i
        (hU_int.mono_set sdiff_subset)]
      have hdiff_le : ∫ x in (⋃ i ∈ t, B i) \ B a, f x ∂μ ≤ ∫ x in ⋃ i ∈ t, B i, f x ∂μ :=
        setIntegral_mono_set hU_int (Eventually.of_forall hf_nn) sdiff_subset.eventuallySubset
      linarith
  obtain ⟨hU_int, hU_le⟩ := haux s hB_meas hB_int
  have hK_le : ∫ x in K, f x ∂μ ≤ ∫ x in ⋃ i ∈ s, B i, f x ∂μ :=
    setIntegral_mono_set hU_int (Eventually.of_forall hf_nn) hK_sub.eventuallySubset
  exact hK_le.trans hU_le

/-- **Integrability and integral bound from compact subsets of an open set in `ℂ`.**
If `f : ℂ → ℝ` is continuous and nonnegative on an open set `D ⊆ ℂ` and satisfies
`∫ z in K, f z ≤ C` on every compact `K ⊆ D` (`0 ≤ C`), then `f` is integrable on `D` with
`∫ z in D, f z ≤ C`. -/
theorem integrableOn_and_setIntegral_le_of_compact_exhaustion {D : Set ℂ} (hD : IsOpen D)
    {f : ℂ → ℝ} (hf_cont : ContinuousOn f D) (hf_nn : ∀ z ∈ D, 0 ≤ f z) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ K, IsCompact K → K ⊆ D → ∫ z in K, f z ≤ C) :
    IntegrableOn f D ∧ ∫ z in D, f z ≤ C := by
  classical
  let K : ℕ → Set ℂ := fun n ↦
    if Dᶜ.Nonempty then
      closedBall (0 : ℂ) ((n : ℝ) + 1) ∩ {z | (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist z Dᶜ}
    else closedBall (0 : ℂ) ((n : ℝ) + 1)
  have hK_closed : ∀ n, IsClosed (K n) := by
    intro n
    dsimp only [K]
    split_ifs
    · exact isClosed_closedBall.inter
        (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    · exact isClosed_closedBall
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦ by
    refine (isCompact_closedBall (0 : ℂ) ((n : ℝ) + 1)).of_isClosed_subset (hK_closed n) ?_
    dsimp only [K]; split_ifs <;> [exact inter_subset_left; exact subset_rfl]
  have hK_sub : ∀ n, K n ⊆ D := by
    intro n z hz
    dsimp only [K] at hz
    split_ifs at hz with hne
    · by_contra hzD
      have h0 : Metric.infDist z Dᶜ = 0 := Metric.infDist_zero_of_mem hzD
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have hz2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ Metric.infDist z Dᶜ := hz.2
      linarith
    · by_contra hzD
      exact hne ⟨z, hzD⟩
  have hK_mono : Monotone K := by
    intro m n hmn z hz
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    dsimp only [K] at hz ⊢
    split_ifs at hz ⊢
    · refine ⟨closedBall_subset_closedBall hle hz.1, ?_⟩
      have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      exact hdiv.trans hz.2
    · exact closedBall_subset_closedBall hle hz
  have hK_union : (⋃ n, K n) = D := by
    refine Subset.antisymm (iUnion_subset hK_sub) fun z hz ↦ ?_
    obtain ⟨r, hr, hrD⟩ := Metric.isOpen_iff.mp hD z hz
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖z‖ r⁻¹)
    have hn1 : ‖z‖ ≤ (n : ℝ) + 1 := by linarith [le_max_left ‖z‖ r⁻¹]
    have hn2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : r⁻¹ < (n : ℝ) + 1 := by linarith [le_max_right ‖z‖ r⁻¹]
      have h2 := mul_lt_mul_of_pos_left h1 hr
      rw [mul_inv_cancel₀ hr.ne'] at h2
      exact h2.le
    refine mem_iUnion.mpr ⟨n, ?_⟩
    dsimp only [K]
    split_ifs with hne
    · refine ⟨by simpa [mem_closedBall, dist_zero_right] using hn1, hn2.trans ?_⟩
      exact (Metric.le_infDist hne).mpr fun w hw ↦ le_of_not_gt fun hlt ↦ hw (hrD (by
        simpa [mem_ball, dist_comm] using hlt))
    · simpa [mem_closedBall, dist_zero_right] using hn1
  let μ : Measure ℂ := volume.restrict D
  let g : ℕ → ℂ → ENNReal := fun n ↦ (K n).indicator fun z ↦ ENNReal.ofReal (f z)
  have hf_meas : AEStronglyMeasurable f μ := hf_cont.aestronglyMeasurable hD.measurableSet
  have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n ↦
    (hf_meas.aemeasurable.ennreal_ofReal).indicator (hK_closed n).measurableSet
  have hg_mono : Monotone g := fun m n hmn z ↦ by
    dsimp only [g]
    by_cases hm : z ∈ K m
    · rw [indicator_of_mem hm, indicator_of_mem (hK_mono hmn hm)]
    · rw [indicator_of_notMem hm]; exact zero_le
  have hsup_eq : ∀ᵐ z ∂μ, (⨆ n, g n z) = ENNReal.ofReal (f z) := by
    refine (ae_restrict_mem hD.measurableSet).mono fun z hz ↦ ?_
    obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hK_union.symm ▸ hz)
    refine le_antisymm (iSup_le fun n ↦ ?_) ?_
    · dsimp only [g]; by_cases h : z ∈ K n <;> simp [h]
    · exact le_iSup_of_le n₀ (by simp [g, hn₀])
  have hlint_le : ∫⁻ z, ENNReal.ofReal (f z) ∂μ ≤ ENNReal.ofReal C := by
    rw [← lintegral_congr_ae hsup_eq,
      lintegral_iSup' hg_meas (Eventually.of_forall fun z m n hmn ↦ hg_mono hmn z)]
    refine iSup_le fun n ↦ ?_
    have hint_n : IntegrableOn f (K n) := (hf_cont.mono (hK_sub n)).integrableOn_compact (hK_comp n)
    have hnn_n : 0 ≤ᵐ[volume.restrict (K n)] f :=
      (ae_restrict_mem (hK_closed n).measurableSet).mono fun z hz ↦ hf_nn z (hK_sub n hz)
    have h1 : ∫⁻ z, g n z ∂μ = ∫⁻ z in K n, ENNReal.ofReal (f z) := by
      dsimp only [g, μ]
      rw [lintegral_indicator (hK_closed n).measurableSet,
        Measure.restrict_restrict (hK_closed n).measurableSet,
        inter_eq_self_of_subset_left (hK_sub n)]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint_n hnn_n]
    exact ENNReal.ofReal_le_ofReal (hbd (K n) (hK_comp n) (hK_sub n))
  have hnn_D : 0 ≤ᵐ[μ] f := (ae_restrict_mem hD.measurableSet).mono hf_nn
  have hfin : HasFiniteIntegral f μ := by
    rw [HasFiniteIntegral]
    have hcongr : (fun z ↦ ‖f z‖ₑ) =ᵐ[μ] fun z ↦ ENNReal.ofReal (f z) :=
      hnn_D.mono fun z hz ↦ by dsimp only; rw [Real.eNorm_eq_ofReal hz]
    rw [lintegral_congr_ae hcongr]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hf_meas, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn_D hf_meas]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint_le).trans
    (by rw [ENNReal.toReal_ofReal hC])

/-! ### Local Darboux chart compactness and `L¹` energy convergence -/

section LocalCompactness

variable {E' H' M : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold I' ∞ M] [T2Space M]
  {σ : SmoothTwoForm I' M} {J : SmoothAlmostComplexStructure I' M}

/-- **Single-disc chart compactness.**
If smooth `J`-holomorphic curves `u k` on `ball z₀ R` satisfy a uniform energy density bound `B` on
`closedBall z₀ ρ` (`0 < ρ < R`) small enough that `ρ * (1 + A.boundJ) * √(B / A.cTame) < A.rMin`,
then there exist a Darboux chart `i`, a subsequence `φ`, and a smooth `J`-holomorphic chart map
`g : ℂ → SymplSpace A.n` on `ball z₀ ρ` such that every `u (φ k)` maps `closedBall z₀ ρ` into
`ball 0 (2 * A.r i)` in chart `A.ψ i` and `A.ψ i ∘ u (φ k) → g` locally uniformly on `ball z₀ ρ`. -/
theorem DarbouxAtlas.exists_subseq_disc_compactness [BoundarylessManifold I' M]
    (A : DarbouxAtlas σ J) {u : ℕ → ℂ → M} {z₀ : ℂ} {R ρ B : ℝ}
    (hρ : 0 < ρ) (hρR : ρ < R)
    (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) (ball z₀ R))
    (hu_hol : ∀ k, ∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
    (hbd : ∀ k, ∀ z ∈ closedBall z₀ ρ, complexAreaDensity σ (u k) z ≤ B)
    (hsmall : ρ * (1 + A.boundJ) * √(B / A.cTame) < A.rMin) :
    ∃ (i : Fin A.N) (φ : ℕ → ℕ) (g : ℂ → SymplSpace A.n),
      StrictMono φ ∧
      (∀ k, ∀ z ∈ closedBall z₀ ρ,
        u (φ k) z ∈ (A.ψ i).source ∧ ‖A.ψ i (u (φ k) z)‖ < 2 * A.r i) ∧
      ContDiffOn ℝ ∞ g (ball z₀ ρ) ∧
      (∀ z ∈ ball z₀ ρ, ‖g z‖ ≤ 2 * A.r i) ∧
      (∀ z ∈ ball z₀ ρ, fderiv ℝ g z I =
        J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g z) (fderiv ℝ g z 1)) ∧
      TendstoLocallyUniformlyOn (fun k ↦ A.ψ i ∘ u (φ k)) g atTop (ball z₀ ρ) := by
  classical
  -- Step 1: Pigeonhole on the finite atlas covering `u k z₀`.
  choose idx hidx_src hidx_nrm using fun k ↦ A.hcov (u k z₀)
  obtain ⟨i, hi_inf⟩ := Finite.exists_infinite_fiber idx
  let ψ₁ : ℕ → ℕ := Nat.nth (fun k ↦ idx k = i)
  have hpred_inf : {k | idx k = i}.Infinite := Set.infinite_coe_iff.mp hi_inf
  have hψ₁_mono : StrictMono ψ₁ := Nat.nth_strictMono hpred_inf
  have hψ₁_mem : ∀ k, idx (ψ₁ k) = i := fun k ↦ Nat.nth_mem_of_infinite hpred_inf k
  -- Step 2: Uniform radial chart capture on `closedBall z₀ ρ`.
  have hcap : ∀ k, ∀ z ∈ closedBall z₀ ρ,
      u (ψ₁ k) z ∈ (A.ψ i).source ∧ ‖A.ψ i (u (ψ₁ k) z)‖ < 2 * A.r i := fun k ↦
    A.mapsTo_closedBall_of_complexAreaDensity_le i hρ.le hρR (hu_sm (ψ₁ k)) (hu_hol (ψ₁ k))
      (hψ₁_mem k ▸ hidx_src (ψ₁ k)) (hψ₁_mem k ▸ hidx_nrm (ψ₁ k)) (hbd (ψ₁ k))
      (hsmall.trans_le (A.rMin_le i))
  let D : Set ℂ := ball z₀ ρ
  let K : Set (SymplSpace A.n) := closedBall (0 : SymplSpace A.n) (2 * A.r i)
  let W : Set (SymplSpace A.n) := ball (0 : SymplSpace A.n) (4 * A.r i)
  let Ji := J.chartPushforward (A.ψ i).toOpenPartialHomeomorph
  have hK_comp : IsCompact K := isCompact_closedBall _ _
  have hW_open : IsOpen W := isOpen_ball
  have hW_sub : W ⊆ (A.ψ i).target := ball_subset_closedBall.trans (A.hclosed i)
  have hKW : K ⊆ W := closedBall_subset_ball (by linarith [A.hr i])
  let seq : ℕ → ℂ → SymplSpace A.n := fun k ↦ A.ψ i ∘ u (ψ₁ k)
  have hseq_sm : ∀ k, ContDiffOn ℝ ∞ (seq k) D := fun k ↦
    contMDiffOn_iff_contDiffOn.mp ((A.ψ i).contMDiffOn_toFun.comp
      ((hu_sm (ψ₁ k)).mono (ball_subset_ball hρR.le))
      fun z hz ↦ (hcap k z (ball_subset_closedBall hz)).1)
  have hseq_K : ∀ k, MapsTo (seq k) D K := fun k z hz ↦ by
    simpa [seq, K, mem_closedBall, dist_zero_right] using
      (hcap k z (ball_subset_closedBall hz)).2.le
  have hseq_3r : ∀ k, ∀ z ∈ D, seq k z ∈ closedBall (0 : SymplSpace A.n) (3 * A.r i) :=
    fun k z hz ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hcap k z (ball_subset_closedBall hz)).2.le.trans (by linarith [A.hr i])
  have hseq_CR : ∀ k, ∀ z ∈ D, fderiv ℝ (seq k) z I = Ji (seq k z) (fderiv ℝ (seq k) z 1) :=
    fun k z hz ↦ A.fderiv_comp_I_eq i (hu_hol (ψ₁ k) z (ball_subset_ball hρR.le hz))
      (hcap k z (ball_subset_closedBall hz)).1
  have hseq_df : ∀ k, ∀ z ∈ D,
      ‖fderiv ℝ (seq k) z‖ ≤ (1 + A.boundJ) * √(B / A.cTame) := by
    intro k z hz
    have h1 := A.norm_fderiv_comp_le_sqrt i (hu_hol (ψ₁ k) z (ball_subset_ball hρR.le hz))
      (hcap k z (ball_subset_closedBall hz)).1 (hseq_3r k z hz)
    have h2 : √(complexAreaDensity σ (u (ψ₁ k)) z / A.cTame) ≤ √(B / A.cTame) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
        (hbd (ψ₁ k) z (ball_subset_closedBall hz)) A.hc_tame.le)
    have hM0 : 0 ≤ 1 + A.boundJ := by linarith [A.hM_J]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hM0)
  -- Step 3: Arzelà–Ascoli on `D = ball z₀ ρ`.
  let : LocallyCompactSpace D := isOpen_ball.locallyCompactSpace
  have hequi : EquicontinuousOn seq D :=
    equicontinuousOn_of_forall_isCompact_norm_fderiv_le isOpen_ball
      (fun k ↦ (hseq_sm k).differentiableOn (by simp))
      (fun _ _ hCD ↦ ⟨(1 + A.boundJ) * √(B / A.cTame), fun k z hz ↦ hseq_df k z (hCD hz)⟩)
  let U : ℕ → C(D, SymplSpace A.n) := fun k ↦
    ⟨D.domRestrict (seq k), (hequi.continuousOn k).domRestrict⟩
  have hcompact : IsCompact (closure (range U)) :=
    ArzelaAscoli.isCompact_closure_range_of_equicontinuous
      ((equicontinuous_restrict_iff _).mpr hequi) fun x ↦ ⟨K, hK_comp, fun k ↦ hseq_K k x.property⟩
  obtain ⟨a, -, ψ₂, hψ₂_mono, hlim⟩ := hcompact.tendsto_subseq (x := U)
    (fun k ↦ subset_closure (mem_range_self k))
  let g : ℂ → SymplSpace A.n := fun z ↦ if hz : z ∈ D then a ⟨z, hz⟩ else 0
  have hg_coe : g ∘ (Subtype.val : D → ℂ) = fun x : D ↦ a x := by
    funext x; simp [g, x.property]
  have hconv : TendstoLocallyUniformlyOn (fun k ↦ seq (ψ₂ k)) g atTop D := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe, hg_coe]
    exact ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hlim
  have hg_K : MapsTo g D K := fun z hz ↦
    hK_comp.isClosed.mem_of_tendsto (hconv.tendsto_at hz)
      (Eventually.of_forall fun k ↦ hseq_K (ψ₂ k) hz)
  -- Step 4: Locally Lipschitz + weak CR equation + elliptic regularity to `C^∞`.
  have hg_lip : LocallyLipschitzOn D g :=
    locallyLipschitzOn_of_tendsto isOpen_ball
      (Eventually.of_forall fun k ↦ (hseq_sm (ψ₂ k)).differentiableOn (by simp))
      (fun _ _ hCD ↦ ⟨(1 + A.boundJ) * √(B / A.cTame),
        Eventually.of_forall fun k z hz ↦ hseq_df (ψ₂ k) z (hCD hz)⟩)
      (fun z hz ↦ hconv.tendsto_at hz)
  have hJ_sm : ContDiffOn ℝ ∞ Ji W := (contDiffOn_chartPushforward J (A.ψ i)).mono hW_sub
  have hJ_sq : ∀ x ∈ W, ∀ v, Ji x (Ji x v) = -v := fun x hx ↦
    chartPushforward_apply_apply J (A.ψ i) (hW_sub hx)
  have hJ_cont : ContinuousOn (fun p : ℂ × SymplSpace A.n ↦ Ji p.2) (D ×ˢ K) :=
    (hJ_sm.continuousOn.mono hKW).comp continuousOn_snd fun _ hp ↦ hp.2
  have hae := Floer.ae_differentiableAt_and_fderiv_I_sub_eq_of_tendstoLocallyUniformlyOn
    (J := fun p : ℂ × SymplSpace A.n ↦ Ji p.2) (X := fun _ ↦ 0)
    isOpen_ball hK_comp hJ_cont continuousOn_const
    (fun k ↦ (hseq_sm (ψ₂ k)).of_le (by simp))
    (fun k z hz ↦ by simpa using hseq_CR (ψ₂ k) z hz)
    (fun k ↦ hseq_K (ψ₂ k))
    (fun _ _ hCD ↦ ⟨(1 + A.boundJ) * √(B / A.cTame),
      Eventually.of_forall fun k z hz ↦ hseq_df (ψ₂ k) z (hCD hz)⟩)
    hconv
  have hCR_ae : ∀ᵐ z ∂(volume.restrict D), fderiv ℝ g z I = Ji (g z) (fderiv ℝ g z 1) := by
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    exact hae.mono fun z hz hzD ↦ by simpa using (hz hzD).2
  obtain ⟨hg_sm, hg_CR⟩ := contDiffOn_and_fderiv_I_eq_of_locallyLipschitzOn_ae
    isOpen_ball hW_open hJ_sm hJ_sq hg_lip (hg_K.mono_right hKW) hCR_ae
  refine ⟨i, ψ₁ ∘ ψ₂, g, hψ₁_mono.comp hψ₂_mono, fun k ↦ hcap (ψ₂ k), hg_sm, ?_, hg_CR, hconv⟩
  intro z hz
  simpa [K, mem_closedBall, dist_zero_right] using hg_K hz

omit [T2Space M] in
/-- **`L¹(K)` convergence of `complexAreaDensity` inside a Darboux chart.**
If smooth `J`-holomorphic curves `u k` eventually map an open set `D ⊆ ℂ` into a Darboux chart
`A.ψ i` with `A.ψ i ∘ u k → A.ψ i ∘ v` locally uniformly on `D` to a smooth `J`-holomorphic `v`
lying inside `ball 0 (4 * A.r i)`, then `complexAreaDensity σ (u k) → complexAreaDensity σ v` in
`L¹(K)` on every compact `K ⊆ D`. -/
theorem DarbouxAtlas.tendsto_setIntegral_abs_sub_complexAreaDensity_zero
    [BoundarylessManifold I' M] (A : DarbouxAtlas σ J) (i : Fin A.N)
    {D : Set ℂ} (hD : IsOpen D) {u : ℕ → ℂ → M} {v : ℂ → M}
    (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) D)
    (hu_hol : ∀ k, ∀ z ∈ D, IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
    (hv_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ v D)
    (hv_hol : ∀ z ∈ D, IsPseudoholomorphicAt complexAlmostComplexStructure J v z)
    (hu_src : ∀ᶠ k in atTop, ∀ z ∈ D, u k z ∈ (A.ψ i).source)
    (hv_src : ∀ z ∈ D, v z ∈ (A.ψ i).source ∧ ‖A.ψ i (v z)‖ < 4 * A.r i)
    (hlim : TendstoLocallyUniformlyOn (fun k ↦ A.ψ i ∘ u k) (A.ψ i ∘ v) atTop D)
    {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ D) :
    Tendsto (fun k ↦ ∫ z in K,
      |complexAreaDensity σ (u k) z - complexAreaDensity σ v z|) atTop (𝓝 0) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu_src
  rw [← tendsto_add_atTop_iff_nat N₀]
  let g_k : ℕ → ℂ → SymplSpace A.n := fun k ↦ A.ψ i ∘ u (k + N₀)
  let g : ℂ → SymplSpace A.n := A.ψ i ∘ v
  let W : Set (SymplSpace A.n) := ball (0 : SymplSpace A.n) (4 * A.r i)
  let Ji := J.chartPushforward (A.ψ i).toOpenPartialHomeomorph
  have hW_sub : W ⊆ (A.ψ i).target := ball_subset_closedBall.trans (A.hclosed i)
  have hg_k_sm : ∀ k, ContDiffOn ℝ 2 (g_k k) D := fun k ↦
    ((contMDiffOn_iff_contDiffOn.mp ((A.ψ i).contMDiffOn_toFun.comp (hu_sm (k + N₀))
      fun z hz ↦ hN₀ (k + N₀) (Nat.le_add_left N₀ k) z hz)).of_le (by simp))
  have hg_sm : ContDiffOn ℝ 2 g D :=
    ((contMDiffOn_iff_contDiffOn.mp ((A.ψ i).contMDiffOn_toFun.comp hv_sm
      fun z hz ↦ (hv_src z hz).1)).of_le (by simp))
  have hL2 := tendsto_setIntegral_norm_fderiv_sub_sq_zero_of_tendstoLocallyUniformlyOn
    hD isOpen_ball ((contDiffOn_chartPushforward J (A.ψ i)).continuousOn.mono hW_sub)
    (fun x hx ↦ chartPushforward_apply_apply J (A.ψ i) (hW_sub hx))
    hg_k_sm hg_sm
    (fun z hz ↦ by simpa [g, W, mem_ball, dist_zero_right] using (hv_src z hz).2)
    (fun k z hz ↦ A.fderiv_comp_I_eq i (hu_hol (k + N₀) z hz)
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k) z hz))
    (fun z hz ↦ A.fderiv_comp_I_eq i (hv_hol z hz) (hv_src z hz).1)
    (fun u hu x hx ↦ let ⟨t, ht, H⟩ := hlim u hu x hx;
      ⟨t, ht, (tendsto_add_atTop_nat N₀).eventually H⟩) hK hKD
  let E_L2 : ℕ → ℝ := fun k ↦ ∫ z in K, ‖fderiv ℝ (g_k k) z - fderiv ℝ g z‖ ^ 2
  have hE_nn (k : ℕ) : 0 ≤ E_L2 k := setIntegral_nonneg hK.measurableSet fun _ _ ↦ sq_nonneg _
  obtain ⟨Mv, hMv⟩ := hK.exists_bound_of_continuousOn
    ((hg_sm.continuousOn_fderiv_of_isOpen hD (by norm_num)).mono hKD)
  let M : ℝ := max Mv 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let VK : ℝ := (volume K).toReal
  have hVK_nn : 0 ≤ VK := ENNReal.toReal_nonneg
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * (M ^ 2 * VK + 1))
  have hδ : 0 < δ := by positivity
  have hη : 0 < ε / (2 * (1 + δ⁻¹)) := by positivity
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hL2 _ hη
  refine ⟨N₁, fun k hk ↦ ?_⟩
  have hEk : E_L2 k < ε / (2 * (1 + δ⁻¹)) := by
    have h1 := hN₁ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn k)] at h1
  have hpt : ∀ z ∈ K, |complexAreaDensity σ (u (k + N₀)) z - complexAreaDensity σ v z| ≤
      (1 + δ⁻¹) * ‖fderiv ℝ (g_k k) z - fderiv ℝ g z‖ ^ 2 + δ * M ^ 2 := by
    intro z hz
    have hzD : z ∈ D := hKD hz
    have hu_eq := A.complexAreaDensity_eq_stdSympL2 i
      ((hu_hol (k + N₀) z hzD).mdifferentiableAt)
      (hN₀ (k + N₀) (Nat.le_add_left N₀ k) z hzD)
    have hv_eq := A.complexAreaDensity_eq_stdSympL2 i
      ((hv_hol z hzD).mdifferentiableAt) (hv_src z hzD).1
    rw [hu_eq, hv_eq]
    set a_k := fderiv ℝ (g_k k) z 1
    set b_k := fderiv ℝ (g_k k) z I
    set a := fderiv ℝ g z 1
    set b := fderiv ℝ g z I
    set d := ‖fderiv ℝ (g_k k) z - fderiv ℝ g z‖
    have hda : ‖a_k - a‖ ≤ d := by
      simpa [a_k, a, d] using (fderiv ℝ (g_k k) z - fderiv ℝ g z).le_opNorm 1
    have hdb : ‖b_k - b‖ ≤ d := by
      simpa [b_k, b, d] using (fderiv ℝ (g_k k) z - fderiv ℝ g z).le_opNorm I
    have ha : ‖a‖ ≤ M := by
      have h1 := (fderiv ℝ g z).le_opNorm 1
      simp only [norm_one, mul_one] at h1
      exact h1.trans ((hMv z hz).trans (le_max_left _ _))
    have hb : ‖b‖ ≤ M := by
      have h1 := (fderiv ℝ g z).le_opNorm I
      simp only [Complex.norm_I, mul_one] at h1
      exact h1.trans ((hMv z hz).trans (le_max_left _ _))
    have hsplit : stdSympL2 A.n a_k b_k - stdSympL2 A.n a b =
        stdSympL2 A.n (a_k - a) (b_k - b) + stdSympL2 A.n (a_k - a) b +
          stdSympL2 A.n a (b_k - b) := by
      simp only [map_sub, LinearMap.sub_apply]
      ring
    have htri : |stdSympL2 A.n a_k b_k - stdSympL2 A.n a b| ≤ d ^ 2 + 2 * M * d := by
      rw [hsplit]
      have t1 : |stdSympL2 A.n (a_k - a) (b_k - b)| ≤ d * d :=
        (stdSympL2_abs_le A.n _ _).trans (mul_le_mul hda hdb (norm_nonneg _) (norm_nonneg _))
      have t2 : |stdSympL2 A.n (a_k - a) b| ≤ d * M :=
        (stdSympL2_abs_le A.n _ _).trans (mul_le_mul hda hb (norm_nonneg _) (norm_nonneg _))
      have t3 : |stdSympL2 A.n a (b_k - b)| ≤ M * d :=
        (stdSympL2_abs_le A.n _ _).trans (mul_le_mul ha hdb (norm_nonneg _) hM_nn)
      have habs : |stdSympL2 A.n (a_k - a) (b_k - b) + stdSympL2 A.n (a_k - a) b +
          stdSympL2 A.n a (b_k - b)| ≤
          |stdSympL2 A.n (a_k - a) (b_k - b)| + |stdSympL2 A.n (a_k - a) b| +
            |stdSympL2 A.n a (b_k - b)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      linarith
    have ham : 2 * M * d ≤ δ⁻¹ * d ^ 2 + δ * M ^ 2 := by
      have hsq : 0 ≤ (√δ * M - (√δ)⁻¹ * d) ^ 2 := sq_nonneg _
      have hs : √δ ^ 2 = δ := Real.sq_sqrt hδ.le
      have hsi : (√δ)⁻¹ ^ 2 = δ⁻¹ := by rw [inv_pow, hs]
      have hprod : √δ * (√δ)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_pos.mpr hδ).ne'
      have hexp : (√δ * M - (√δ)⁻¹ * d) ^ 2 = δ * M ^ 2 - 2 * M * d + δ⁻¹ * d ^ 2 := by
        calc (√δ * M - (√δ)⁻¹ * d) ^ 2
            = √δ ^ 2 * M ^ 2 - 2 * (√δ * (√δ)⁻¹) * M * d + (√δ)⁻¹ ^ 2 * d ^ 2 := by ring
          _ = δ * M ^ 2 - 2 * M * d + δ⁻¹ * d ^ 2 := by rw [hs, hsi, hprod]; ring
      linarith
    linarith
  have hint_lhs : IntegrableOn
      (fun z ↦ |complexAreaDensity σ (u (k + N₀)) z - complexAreaDensity σ v z|) K :=
    (((continuousOn_complexAreaDensity hD (hu_sm (k + N₀))).sub
      (continuousOn_complexAreaDensity hD hv_sm)).abs.mono hKD).integrableOn_compact hK
  have hint_diff : IntegrableOn (fun z ↦ ‖fderiv ℝ (g_k k) z - fderiv ℝ g z‖ ^ 2) K :=
    ((((hg_k_sm k).continuousOn_fderiv_of_isOpen hD (by norm_num)).sub
      (hg_sm.continuousOn_fderiv_of_isOpen hD (by norm_num))).norm.pow 2).mono hKD
      |>.integrableOn_compact hK
  have hint_rhs : IntegrableOn
      (fun z ↦ (1 + δ⁻¹) * ‖fderiv ℝ (g_k k) z - fderiv ℝ g z‖ ^ 2 + δ * M ^ 2) K :=
    (hint_diff.const_mul (1 + δ⁻¹)).add (integrableOn_const hK.measure_lt_top.ne)
  have hle : ∫ z in K, |complexAreaDensity σ (u (k + N₀)) z - complexAreaDensity σ v z| ≤
      (1 + δ⁻¹) * E_L2 k + δ * M ^ 2 * VK := by
    have h1 := setIntegral_mono_on hint_lhs hint_rhs hK.measurableSet hpt
    have h2 : ∫ z in K, ((1 + δ⁻¹) * ‖fderiv ℝ (g_k k) z - fderiv ℝ g z‖ ^ 2 + δ * M ^ 2) =
        (1 + δ⁻¹) * E_L2 k + δ * M ^ 2 * VK := by
      rw [integral_add (hint_diff.const_mul _) (integrableOn_const hK.measure_lt_top.ne),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
      ring
    linarith
  have hterm1 : (1 + δ⁻¹) * E_L2 k < ε / 2 := by
    have hpos : 0 < 1 + δ⁻¹ := by positivity
    calc (1 + δ⁻¹) * E_L2 k < (1 + δ⁻¹) * (ε / (2 * (1 + δ⁻¹))) :=
          mul_lt_mul_of_pos_left hEk hpos
      _ = ε / 2 := by field_simp
  have hterm2 : δ * M ^ 2 * VK < ε / 2 := by
    have h1 : δ * M ^ 2 * VK < δ * (M ^ 2 * VK + 1) := by nlinarith [hδ]
    have h2 : δ * (M ^ 2 * VK + 1) = ε / 2 := by dsimp [δ]; field_simp
    linarith
  have hnn_int : 0 ≤ ∫ z in K,
      |complexAreaDensity σ (u (k + N₀)) z - complexAreaDensity σ v z| :=
    setIntegral_nonneg hK.measurableSet fun _ _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int]
  linarith

/-- **Compact-open and `L¹_loc` convergence from local energy density bounds.**
If smooth `J`-holomorphic curves `u k` on an open set `Ω ⊆ ℂ` have uniformly bounded
`complexAreaDensity` on every compact subset of `Ω`, then a subsequence converges in the
compact-open topology on `C(Ω, M)` (and in `L¹(K)` energy density on every compact `K ⊆ Ω`) to a
smooth `J`-holomorphic curve `u_inf` on `Ω`. -/
theorem DarbouxAtlas.exists_subseq_tendsto_of_locally_bounded [BoundarylessManifold I' M]
    (A : DarbouxAtlas σ J) {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℕ → ℂ → M}
    (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) Ω)
    (hu_hol : ∀ k, ∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
    (hbd : ∀ K, IsCompact K → K ⊆ Ω → ∃ B, ∀ k, ∀ z ∈ K, complexAreaDensity σ (u k) z ≤ B) :
    ∃ (φ : ℕ → ℕ) (u_inf : ℂ → M) (hu_inf : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf Ω),
      StrictMono φ ∧
      (∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z) ∧
      Tendsto
        (fun k ↦ (⟨fun p : Ω ↦ u (φ k) p.val,
          (hu_sm (φ k)).continuousOn.comp_continuous continuous_subtypeVal fun p ↦ p.property⟩ :
            C(Ω, M)))
        atTop
        (𝓝 ⟨fun p : Ω ↦ u_inf p.val,
          hu_inf.continuousOn.comp_continuous continuous_subtypeVal fun p ↦ p.property⟩) ∧
      (∀ K, IsCompact K → K ⊆ Ω →
        Tendsto (fun k ↦ ∫ z in K,
          |complexAreaDensity σ (u (φ k)) z - complexAreaDensity σ u_inf z|)
          atTop (𝓝 0)) := by
  classical
  -- Step 1: Enumerate all rational discs `(q₁ + q₂ * I, 1 / (m + 1))`.
  obtain ⟨enum, henum⟩ := exists_surjective_nat ((ℚ × ℚ) × ℕ)
  let c : ℕ → ℂ := fun n ↦ ((enum n).1.1 : ℂ) + ((enum n).1.2 : ℂ) * I
  let rad : ℕ → ℝ := fun n ↦ 1 / (((enum n).2 : ℝ) + 1)
  have hrad_pos (n : ℕ) : 0 < rad n := by positivity
  let adm : ℕ → Prop := fun n ↦
    closedBall (c n) (2 * rad n) ⊆ Ω ∧
    ∃ B : ℝ, (∀ k, ∀ z ∈ closedBall (c n) (rad n), complexAreaDensity σ (u k) z ≤ B) ∧
      rad n * (1 + A.boundJ) * √(B / A.cTame) < A.rMin
  -- Every point of `Ω` lies in some admissible rational disc.
  have hcov_Ω : ∀ z ∈ Ω, ∃ n : ℕ, adm n ∧ z ∈ ball (c n) (rad n) := by
    intro z hz
    obtain ⟨R, hR, hRΩ⟩ := Metric.isOpen_iff.mp hΩ z hz
    obtain ⟨B, hB⟩ := hbd (closedBall z (R / 2)) (isCompact_closedBall _ _)
      (closedBall_subset_ball (by linarith) |>.trans hRΩ)
    have hM0 : 0 < 1 + A.boundJ := by linarith [A.hM_J]
    let C0 : ℝ := (1 + A.boundJ) * √(B / A.cTame) + 1
    have hC0 : 0 < C0 := by positivity
    let r_lim : ℝ := min (R / 6) (A.rMin / C0)
    have hr_lim : 0 < r_lim := lt_min (by positivity) (div_pos A.rMin_pos hC0)
    obtain ⟨m, hm⟩ := exists_nat_gt (r_lim⁻¹)
    have hrm_pos : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have hrm_lt : 1 / ((m : ℝ) + 1) < r_lim := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 / r_lim < (m : ℝ) + 1 := by rw [one_div]; linarith
      linarith [(div_lt_iff₀ hr_lim).mp h1]
    let r : ℝ := 1 / ((m : ℝ) + 1)
    obtain ⟨q₁, hq₁⟩ := exists_rat_btwn (show z.re - r / 2 < z.re + r / 2 by linarith)
    obtain ⟨q₂, hq₂⟩ := exists_rat_btwn (show z.im - r / 2 < z.im + r / 2 by linarith)
    obtain ⟨n, hn⟩ := henum ((q₁, q₂), m)
    have hcn : c n = (q₁ : ℂ) + (q₂ : ℂ) * I := by simp [c, hn]
    have hrn : rad n = r := by simp [rad, r, hn]
    have hdist : ‖z - c n‖ < r := by
      have hre : |(z - c n).re| < r / 2 := by
        rw [hcn]; simp only [sub_re, add_re, mul_re, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, sub_zero, add_zero, Complex.ratCast_re, Complex.ratCast_im]
        rw [abs_lt]; constructor <;> linarith
      have him : |(z - c n).im| < r / 2 := by
        rw [hcn]; simp only [sub_im, add_im, mul_im, Complex.I_re, mul_zero,
          Complex.I_im, mul_one, zero_add, Complex.ratCast_re, Complex.ratCast_im]
        rw [abs_lt]; constructor <;> linarith
      have htri : ‖z - c n‖ ≤ |(z - c n).re| + |(z - c n).im| := Complex.norm_le_abs_re_add_abs_im _
      linarith
    have hsub_half : closedBall (c n) (2 * rad n) ⊆ closedBall z (R / 2) := by
      intro w hw
      rw [mem_closedBall, dist_eq_norm] at hw ⊢
      have htri : ‖w - z‖ ≤ ‖w - c n‖ + ‖z - c n‖ := by
        rw [norm_sub_rev z (c n)]
        simpa [sub_add_sub_cancel] using norm_add_le (w - c n) (c n - z)
      have hr6 : r < R / 6 := hrm_lt.trans_le (min_le_left _ _)
      rw [hrn] at hw
      linarith
    refine ⟨n, ⟨hsub_half.trans (closedBall_subset_ball (by linarith) |>.trans hRΩ),
      B, fun k w hw ↦ hB k w
        (hsub_half (closedBall_subset_closedBall (by linarith [hrad_pos n]) hw)),
      ?_⟩, ?_⟩
    · rw [hrn]
      have hrC : r < A.rMin / C0 := hrm_lt.trans_le (min_le_right _ _)
      have h1 : r * C0 < A.rMin := (lt_div_iff₀ hC0).mp hrC
      have h2 : (1 + A.boundJ) * √(B / A.cTame) ≤ C0 := by dsimp [C0]; linarith
      have h3 : r * ((1 + A.boundJ) * √(B / A.cTame)) ≤ r * C0 :=
        mul_le_mul_of_nonneg_left h2 hrm_pos.le
      linarith
    · rw [mem_ball, dist_eq_norm, hrn]; exact hdist
  -- Step 2: Cantor diagonalization over admissible rational discs.
  let P : ℕ → (ℕ → ℕ) → Prop := fun n ψ ↦
    adm n → ∃ (i : Fin A.N) (g : ℂ → SymplSpace A.n),
      (∀ᶠ k in atTop, ∀ w ∈ ball (c n) (rad n),
        u (ψ k) w ∈ (A.ψ i).source ∧ ‖A.ψ i (u (ψ k) w)‖ < 2 * A.r i) ∧
      ContDiffOn ℝ ∞ g (ball (c n) (rad n)) ∧
      (∀ w ∈ ball (c n) (rad n), ‖g w‖ ≤ 2 * A.r i) ∧
      (∀ w ∈ ball (c n) (rad n), fderiv ℝ g w I =
        J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g w) (fderiv ℝ g w 1)) ∧
      TendstoLocallyUniformlyOn (fun k ↦ A.ψ i ∘ u (ψ k)) g atTop (ball (c n) (rad n))
  obtain ⟨φ, hφ_mono, hφ_P⟩ := exists_diagonal_subseq P
    (fun n ψ hψ ↦ by
      by_cases hadm : adm n
      · obtain ⟨hsub, B, hB, hsm⟩ := hadm
        have hball2 : ball (c n) (2 * rad n) ⊆ Ω := ball_subset_closedBall.trans hsub
        obtain ⟨i, χ, g, hχ_mono, hcap, hg_sm, hg_bd, hg_CR, hg_lim⟩ :=
          A.exists_subseq_disc_compactness (u := fun k ↦ u (ψ k)) (hrad_pos n)
            (by linarith [hrad_pos n])
            (fun k ↦ (hu_sm (ψ k)).mono hball2)
            (fun k w hw ↦ hu_hol (ψ k) w (hball2 hw))
            (fun k w hw ↦ hB (ψ k) w hw) hsm
        exact ⟨χ, hχ_mono, fun _ ↦ ⟨i, g,
          Eventually.of_forall fun k w hw ↦ hcap k w (ball_subset_closedBall hw),
          hg_sm, hg_bd, hg_CR, hg_lim⟩⟩
      · exact ⟨id, strictMono_id, fun h ↦ (hadm h).elim⟩)
    (fun n ψ χ hχ hP hadm ↦ by
      obtain ⟨i, g, hcap, hg_sm, hg_bd, hg_CR, hg_lim⟩ := hP hadm
      exact ⟨i, g, hχ.tendsto_atTop.eventually hcap, hg_sm, hg_bd, hg_CR,
        fun v hv x hx ↦ let ⟨t, ht, H⟩ := hg_lim v hv x hx;
          ⟨t, ht, hχ.tendsto_atTop.eventually H⟩⟩)
    (fun n m ψ hP hadm ↦ by
      obtain ⟨i, g, hcap, hg_sm, hg_bd, hg_CR, hg_lim⟩ := hP hadm
      refine ⟨i, g, ?_, hg_sm, hg_bd, hg_CR, ?_⟩
      · obtain ⟨N, hN⟩ := eventually_atTop.mp hcap
        exact eventually_atTop.mpr ⟨m + N, fun k hk ↦ by
          have hk' : k = m + (k - m) := by omega
          rw [hk']
          exact hN (k - m) (by omega)⟩
      · intro v hv x hx
        obtain ⟨t, ht, H⟩ := hg_lim v hv x hx
        obtain ⟨N, hN⟩ := eventually_atTop.mp H
        refine ⟨t, ht, eventually_atTop.mpr ⟨m + N, fun k hk y hy ↦ ?_⟩⟩
        have hk' : k = m + (k - m) := by omega
        rw [hk']
        exact hN (k - m) (by omega) y hy)
  -- Step 3: Glue the local limits into a single `u_inf : ℂ → M`.
  have hchart_lim : ∀ n, adm n → ∃ (i : Fin A.N) (g : ℂ → SymplSpace A.n),
      (∀ᶠ k in atTop, ∀ w ∈ ball (c n) (rad n),
        u (φ k) w ∈ (A.ψ i).source ∧ ‖A.ψ i (u (φ k) w)‖ < 2 * A.r i) ∧
      ContDiffOn ℝ ∞ g (ball (c n) (rad n)) ∧
      (∀ w ∈ ball (c n) (rad n), ‖g w‖ ≤ 2 * A.r i) ∧
      (∀ w ∈ ball (c n) (rad n), fderiv ℝ g w I =
        J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g w) (fderiv ℝ g w 1)) ∧
      TendstoLocallyUniformlyOn (fun k ↦ A.ψ i ∘ u (φ k)) g atTop (ball (c n) (rad n)) :=
    fun n hadm ↦ hφ_P n hadm
  -- Pointwise limit exists at every `z ∈ Ω`.
  have hpt_lim : ∀ z ∈ Ω, ∃ p : M, Tendsto (fun k ↦ u (φ k) z) atTop (𝓝 p) := by
    intro z hz
    obtain ⟨n, hadm, hzn⟩ := hcov_Ω z hz
    obtain ⟨i, g, hcap, -, hg_bd, -, hg_lim⟩ := hchart_lim n hadm
    have hgt : g z ∈ (A.ψ i).target :=
      A.hclosed i (by rw [mem_closedBall, dist_zero_right]; linarith [hg_bd z hzn, A.hr i])
    refine ⟨(A.ψ i).symm (g z), ?_⟩
    have hcs : ContinuousAt (A.ψ i).symm (g z) :=
      (A.ψ i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        ((A.ψ i).open_target.mem_nhds hgt)
    refine (hcs.tendsto.comp (hg_lim.tendsto_at hzn)).congr' ?_
    filter_upwards [hcap] with k hk
    exact (A.ψ i).left_inv (hk z hzn).1
  let u_inf : ℂ → M := fun z ↦
    if hz : z ∈ Ω then Classical.choose (hpt_lim z hz) else u (φ 0) z
  have hu_inf_tendsto : ∀ z ∈ Ω, Tendsto (fun k ↦ u (φ k) z) atTop (𝓝 (u_inf z)) := by
    intro z hz
    simpa only [u_inf, dite_eq_left hz] using Classical.choose_spec (hpt_lim z hz)
  -- On every admissible rational disc, `u_inf = (A.ψ i).symm ∘ g`.
  have hdisc_eq : ∀ n (hadm : adm n),
      ∃ (i : Fin A.N) (g : ℂ → SymplSpace A.n),
        (∀ᶠ k in atTop, ∀ w ∈ ball (c n) (rad n),
          u (φ k) w ∈ (A.ψ i).source ∧ ‖A.ψ i (u (φ k) w)‖ < 2 * A.r i) ∧
        ContDiffOn ℝ ∞ g (ball (c n) (rad n)) ∧
        (∀ w ∈ ball (c n) (rad n), ‖g w‖ ≤ 2 * A.r i) ∧
        (∀ w ∈ ball (c n) (rad n), fderiv ℝ g w I =
          J.chartPushforward (A.ψ i).toOpenPartialHomeomorph (g w) (fderiv ℝ g w 1)) ∧
        TendstoLocallyUniformlyOn (fun k ↦ A.ψ i ∘ u (φ k)) g atTop (ball (c n) (rad n)) ∧
        EqOn u_inf ((A.ψ i).symm ∘ g) (ball (c n) (rad n)) := by
    intro n hadm
    obtain ⟨i, g, hcap, hg_sm, hg_bd, hg_CR, hg_lim⟩ := hchart_lim n hadm
    refine ⟨i, g, hcap, hg_sm, hg_bd, hg_CR, hg_lim, fun w hw ↦ ?_⟩
    have hwΩ : w ∈ Ω :=
      hadm.1 (ball_subset_closedBall (ball_subset_ball (by linarith [hrad_pos n]) hw))
    have hgt : g w ∈ (A.ψ i).target :=
      A.hclosed i (by rw [mem_closedBall, dist_zero_right]; linarith [hg_bd w hw, A.hr i])
    have hcs : ContinuousAt (A.ψ i).symm (g w) :=
      (A.ψ i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
        ((A.ψ i).open_target.mem_nhds hgt)
    have hlim2 : Tendsto (fun k ↦ u (φ k) w) atTop (𝓝 ((A.ψ i).symm (g w))) := by
      refine (hcs.tendsto.comp (hg_lim.tendsto_at hw)).congr' ?_
      filter_upwards [hcap] with k hk
      exact (A.ψ i).left_inv (hk w hw).1
    exact tendsto_nhds_unique (hu_inf_tendsto w hwΩ) hlim2
  -- Smoothness and `J`-holomorphicity of `u_inf` on `Ω`.
  have hu_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf Ω := by
    intro z hz
    obtain ⟨n, hadm, hzn⟩ := hcov_Ω z hz
    obtain ⟨i, g, -, hg_sm, hg_bd, -, -, heq⟩ := hdisc_eq n hadm
    have hgt : g z ∈ (A.ψ i).target :=
      A.hclosed i (by rw [mem_closedBall, dist_zero_right]; linarith [hg_bd z hzn, A.hr i])
    have hcomp : ContMDiffAt 𝓘(ℝ, ℂ) I' ∞ ((A.ψ i).symm ∘ g) z :=
      ((A.ψ i).symm.contMDiffOn_toFun.contMDiffAt ((A.ψ i).open_target.mem_nhds hgt)).comp z
        (contMDiffAt_iff_contDiffAt.mpr (hg_sm.contDiffAt (isOpen_ball.mem_nhds hzn)))
    have hev : u_inf =ᶠ[𝓝 z] (A.ψ i).symm ∘ g :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzn) heq
    exact (hcomp.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hu_inf_hol : ∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z := by
    intro z hz
    obtain ⟨n, hadm, hzn⟩ := hcov_Ω z hz
    obtain ⟨i, g, -, hg_sm, hg_bd, hg_CR, -, heq⟩ := hdisc_eq n hadm
    have hgt : g z ∈ (A.ψ i).target :=
      A.hclosed i (by rw [mem_closedBall, dist_zero_right]; linarith [hg_bd z hzn, A.hr i])
    have h1 := A.isPseudoholomorphicAt_symm_comp i
      ((hg_sm.contDiffAt (isOpen_ball.mem_nhds hzn)).differentiableAt (by simp))
      hgt (hg_CR z hzn)
    have hev : u_inf =ᶠ[𝓝 z] (A.ψ i).symm ∘ g :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hzn) heq
    exact isPseudoholomorphicAt_of_hasMFDerivAt
      (h1.mdifferentiableAt.hasMFDerivAt.congr_of_eventuallyEq hev)
      (by
        rw [hev.self_of_nhds]
        intro v
        exact h1.mfderiv_apply_commute v)
  refine ⟨φ, u_inf, hu_inf_sm, hφ_mono, hu_inf_hol, ?_, ?_⟩
  -- Step 4: Compact-open convergence on `C(Ω, M)`.
  · rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK V hV hmaps
    let K₀ : Set ℂ := Subtype.val '' K
    have hK₀_comp : IsCompact K₀ := hK.image continuous_subtypeVal
    have hK₀_sub : K₀ ⊆ Ω := by rintro _ ⟨p, -, rfl⟩; exact p.property
    have hK₀_maps : MapsTo u_inf K₀ V := by
      rintro _ ⟨p, hp, rfl⟩; exact hmaps hp
    have hloc : ∀ z : ℂ, ∃ δ > 0, z ∈ K₀ →
        ∀ᶠ k in atTop, ∀ w ∈ closedBall z δ, u (φ k) w ∈ V := by
      intro z
      by_cases hz : z ∈ K₀
      · obtain ⟨n, hadm, hzn⟩ := hcov_Ω z (hK₀_sub hz)
        obtain ⟨i, g, hcap, hg_sm, hg_bd, -, hg_lim, heq⟩ := hdisc_eq n hadm
        have hgt : g z ∈ (A.ψ i).target :=
          A.hclosed i (by rw [mem_closedBall, dist_zero_right]; linarith [hg_bd z hzn, A.hr i])
        have hV_mem : (A.ψ i).symm (g z) ∈ V := by
          have heqz : u_inf z = (A.ψ i).symm (g z) := heq hzn
          rw [← heqz]; exact hK₀_maps hz
        have hcs : ContinuousAt (A.ψ i).symm (g z) :=
          (A.ψ i).toOpenPartialHomeomorph.continuousOn_invFun.continuousAt
            ((A.ψ i).open_target.mem_nhds hgt)
        obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem ((A.ψ i).open_target.mem_nhds hgt)
            (hcs.preimage_mem_nhds (hV.mem_nhds hV_mem)))
        have hg_cont : ContinuousAt g z :=
          (hg_sm.contDiffAt (isOpen_ball.mem_nhds hzn)).continuousAt
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp
          (Filter.inter_mem (isOpen_ball.mem_nhds hzn)
            (hg_cont.preimage_mem_nhds (ball_mem_nhds (g z) (half_pos hε))))
        have hcb_sub : closedBall z (δ / 2) ⊆ ball (c n) (rad n) := fun w hw ↦
          (hδ_sub (closedBall_subset_ball (by linarith) hw)).1
        have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hg_lim
          (closedBall z (δ / 2)) hcb_sub (isCompact_closedBall _ _)
        refine ⟨δ / 2, half_pos hδ, fun _ ↦ ?_⟩
        filter_upwards [hcap, Metric.tendstoUniformlyOn_iff.1 hunif (ε / 2) (half_pos hε)] with
          k hck huk w hw
        have hdist1 : dist (A.ψ i (u (φ k) w)) (g w) < ε / 2 := by
          rw [dist_comm]; exact huk w hw
        have hdist2 : dist (g w) (g z) < ε / 2 :=
          (hδ_sub (closedBall_subset_ball (by linarith) hw)).2
        have hmem_ε : A.ψ i (u (φ k) w) ∈ ball (g z) ε := by
          rw [mem_ball]
          exact (dist_triangle _ _ _).trans_lt (by linarith)
        have hmem_V : (A.ψ i).symm (A.ψ i (u (φ k) w)) ∈ V := (hε_sub hmem_ε).2
        have hli : (A.ψ i).symm (A.ψ i (u (φ k) w)) = u (φ k) w :=
          (A.ψ i).left_inv (hck w (hcb_sub hw)).1
        exact hli ▸ hmem_V
      · exact ⟨1, one_pos, fun h ↦ (hz h).elim⟩
    choose δ hδ hδ_ev using hloc
    obtain ⟨t, htK, htfin, htcov⟩ := hK₀_comp.elim_finite_subcover_image
      (fun z _ ↦ isOpen_ball (x := z) (ε := δ z))
      (fun z hz ↦ mem_biUnion hz (mem_ball_self (hδ z)))
    let s : Finset ℂ := htfin.toFinset
    have hev_all : ∀ᶠ k in atTop, ∀ z ∈ s, ∀ w ∈ closedBall z (δ z), u (φ k) w ∈ V :=
      (eventually_all_finset s).2 fun z hz ↦ hδ_ev z (htK (htfin.mem_toFinset.1 hz))
    filter_upwards [hev_all] with k hk p hp
    have hp0 : p.val ∈ K₀ := ⟨p, hp, rfl⟩
    obtain ⟨z, hzt, hpz⟩ := mem_iUnion₂.1 (htcov hp0)
    exact hk z (htfin.mem_toFinset.2 hzt) p.val (ball_subset_closedBall hpz)
  -- Step 5: `L¹(K)` convergence of `complexAreaDensity` on every compact `K ⊆ Ω`.
  · intro K hK hKΩ
    have hloc : ∀ z : ℂ, ∃ δ > 0, (z ∈ K → closedBall z δ ⊆ Ω) ∧ (z ∈ K →
        Tendsto (fun k ↦ ∫ w in closedBall z δ,
          |complexAreaDensity σ (u (φ k)) w - complexAreaDensity σ u_inf w|) atTop (𝓝 0)) := by
      intro z
      by_cases hz : z ∈ K
      · obtain ⟨n, hadm, hzn⟩ := hcov_Ω z (hKΩ hz)
        obtain ⟨i, g, hcap, -, hg_bd, -, hg_lim, heq⟩ := hdisc_eq n hadm
        obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z hzn
        have hcb_sub : closedBall z (δ / 2) ⊆ ball (c n) (rad n) :=
          (closedBall_subset_ball (by linarith)).trans hδ_sub
        have hball_Ω : ball (c n) (rad n) ⊆ Ω :=
          (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (by linarith [hrad_pos n]))).trans hadm.1
        have hv_src : ∀ w ∈ ball (c n) (rad n),
            u_inf w ∈ (A.ψ i).source ∧ ‖A.ψ i (u_inf w)‖ < 4 * A.r i := by
          intro w hw
          have hgt : g w ∈ (A.ψ i).target :=
            A.hclosed i (by rw [mem_closedBall, dist_zero_right]; linarith [hg_bd w hw, A.hr i])
          have hri : A.ψ i ((A.ψ i).symm (g w)) = g w := (A.ψ i).right_inv hgt
          rw [heq hw, Function.comp_apply]
          refine ⟨(A.ψ i).map_target hgt, ?_⟩
          rw [show (A.ψ i) ((A.ψ i).symm (g w)) = g w from hri]
          linarith [hg_bd w hw, A.hr i]
        have hlim_ψ : TendstoLocallyUniformlyOn (fun k ↦ A.ψ i ∘ u (φ k)) (A.ψ i ∘ u_inf)
            atTop (ball (c n) (rad n)) := by
          refine hg_lim.congr_right fun w hw ↦ ?_
          have hgt : g w ∈ (A.ψ i).target :=
            A.hclosed i (by rw [mem_closedBall, dist_zero_right]; linarith [hg_bd w hw, A.hr i])
          have hri : A.ψ i ((A.ψ i).symm (g w)) = g w := (A.ψ i).right_inv hgt
          simp only [Function.comp_apply, heq hw]
          exact hri.symm
        refine ⟨δ / 2, half_pos hδ, fun _ ↦ hcb_sub.trans hball_Ω, fun _ ↦
          A.tendsto_setIntegral_abs_sub_complexAreaDensity_zero i isOpen_ball
            (fun k ↦ (hu_sm (φ k)).mono hball_Ω)
            (fun k w hw ↦ hu_hol (φ k) w (hball_Ω hw))
            (hu_inf_sm.mono hball_Ω)
            (fun w hw ↦ hu_inf_hol w (hball_Ω hw))
            (hcap.mono fun k hk w hw ↦ (hk w hw).1)
            hv_src hlim_ψ (isCompact_closedBall _ _) hcb_sub⟩
      · exact ⟨1, one_pos, fun h ↦ (hz h).elim, fun h ↦ (hz h).elim⟩
    choose δ hδ hδ_sub hδ_lim using hloc
    obtain ⟨t, htK, htfin, htcov⟩ := hK.elim_finite_subcover_image
      (fun z _ ↦ isOpen_ball (x := z) (ε := δ z))
      (fun z hz ↦ mem_biUnion hz (mem_ball_self (hδ z)))
    let s : Finset ℂ := htfin.toFinset
    have hK_sub_u : K ⊆ ⋃ z ∈ s, closedBall z (δ z) := fun w hw ↦ by
      obtain ⟨z, hzt, hwz⟩ := mem_iUnion₂.1 (htcov hw)
      exact mem_biUnion (htfin.mem_toFinset.2 hzt) (ball_subset_closedBall hwz)
    have hsum_lim : Tendsto (fun k ↦ ∑ z ∈ s, ∫ w in closedBall z (δ z),
        |complexAreaDensity σ (u (φ k)) w - complexAreaDensity σ u_inf w|) atTop (𝓝 0) := by
      have haux : ∀ r : Finset ℂ, (∀ z ∈ r, z ∈ K) →
          Tendsto (fun k ↦ ∑ z ∈ r, ∫ w in closedBall z (δ z),
            |complexAreaDensity σ (u (φ k)) w - complexAreaDensity σ u_inf w|) atTop (𝓝 0) := by
        intro r
        induction r using Finset.induction_on with
        | empty => intro _; simp
        | @insert a r ha ih =>
          intro hrK
          have h1 := hδ_lim a (hrK a (Finset.mem_insert_self a r))
          have h2 := ih fun z hz ↦ hrK z (Finset.mem_insert_of_mem hz)
          simpa [Finset.sum_insert ha] using h1.add h2
      exact haux s fun z hz ↦ htK (htfin.mem_toFinset.1 hz)
    refine squeeze_zero (fun k ↦ setIntegral_nonneg hK.measurableSet fun _ _ ↦ abs_nonneg _)
      (fun k ↦ ?_) hsum_lim
    refine setIntegral_le_sum_of_subset_biUnion (fun _ ↦ abs_nonneg _)
      (fun _ _ ↦ measurableSet_closedBall) (fun z hz ↦ ?_) hK_sub_u
    exact (((continuousOn_complexAreaDensity hΩ (hu_sm (φ k))).sub
      (continuousOn_complexAreaDensity hΩ hu_inf_sm)).abs.mono
      (hδ_sub z (htK (htfin.mem_toFinset.1 hz)))).integrableOn_compact (isCompact_closedBall _ _)

/-- **Local Gromov bubbling compactness on open sets in `ℂ`.**
Given a mean-value threshold `(δ_M, C_M)` and a sequence `u k` of smooth `J`-holomorphic curves on
an open set `Ω ⊆ ℂ` with energy `∫_Ω complexAreaDensity σ (u k) ≤ E`, there exist a subsequence
`φ`, a finite bubbling set `Z ⊆ Ω`, and a smooth `J`-holomorphic limit `u_inf` on all of `Ω`
(already extended across the punctures `Z`) such that:
1. Energy at least `δ_M` concentrates at every `z ∈ Z`.
2. `∫_Ω complexAreaDensity σ u_inf + |Z| · δ_M ≤ E`.
3. `u (φ k) → u_inf` in the compact-open topology on `C(↑(Ω \ Z), M)`.
4. `complexAreaDensity σ (u (φ k)) → complexAreaDensity σ u_inf` in `L¹(K)` on every compact
   `K ⊆ Ω \ Z`. -/
theorem DarbouxAtlas.exists_subseq_bubbling_finset_of_mean_value [BoundarylessManifold I' M]
    (A : DarbouxAtlas σ J) (htame : σ.Tames J) {δ_M C_M : ℝ} (hδ_M : 0 < δ_M) (hC_M : 0 < C_M)
    (hmean : ∀ {u : ℂ → M} {z₀ : ℂ} {R : ℝ}, 0 < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u (ball z₀ R) →
      (∀ z ∈ ball z₀ R, IsPseudoholomorphicAt complexAlmostComplexStructure J u z) →
      IntegrableOn (complexAreaDensity σ u) (ball z₀ R) →
      (∫ z in ball z₀ R, complexAreaDensity σ u z) < δ_M →
      R ^ 2 * complexAreaDensity σ u z₀ ≤ C_M * ∫ z in ball z₀ R, complexAreaDensity σ u z)
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {u : ℕ → ℂ → M} {E : ℝ}
    (hu_sm : ∀ k, ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ (u k) Ω)
    (hu_hol : ∀ k, ∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J (u k) z)
    (hu_int : ∀ k, IntegrableOn (complexAreaDensity σ (u k)) Ω)
    (hE_bd : ∀ k, ∫ z in Ω, complexAreaDensity σ (u k) z ≤ E) :
    ∃ (φ : ℕ → ℕ) (Z : Finset ℂ) (u_inf : ℂ → M) (hu_inf : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf Ω),
      StrictMono φ ∧
      (Z : Set ℂ) ⊆ Ω ∧
      (∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop,
        δ_M ≤ ∫ w in ball z ε ∩ Ω, complexAreaDensity σ (u (φ k)) w) ∧
      (∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z) ∧
      IntegrableOn (complexAreaDensity σ u_inf) Ω ∧
      (∫ z in Ω, complexAreaDensity σ u_inf z) + (Z.card : ℝ) * δ_M ≤ E ∧
      Tendsto
        (fun k ↦ (⟨fun p : ↑(Ω \ (Z : Set ℂ)) ↦ u (φ k) p.val,
          ((hu_sm (φ k)).continuousOn.mono sdiff_subset).comp_continuous continuous_subtypeVal
            fun p ↦ p.property⟩ : C(↑(Ω \ (Z : Set ℂ)), M)))
        atTop
        (𝓝 ⟨fun p : ↑(Ω \ (Z : Set ℂ)) ↦ u_inf p.val,
          (hu_inf.continuousOn.mono sdiff_subset).comp_continuous continuous_subtypeVal
            fun p ↦ p.property⟩) ∧
      (∀ K, IsCompact K → K ⊆ Ω \ (Z : Set ℂ) →
        Tendsto (fun k ↦ ∫ z in K,
          |complexAreaDensity σ (u (φ k)) z - complexAreaDensity σ u_inf z|)
          atTop (𝓝 0)) := by
  classical
  have hnn : ∀ k, ∀ z ∈ Ω, 0 ≤ complexAreaDensity σ (u k) z := fun k z hz ↦
    complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu_hol k z hz)
  -- Step 1: Extract bubbling finset `Z` via energy concentration and the mean-value inequality.
  have hconc_blowup : ∀ ⦃ψ : ℕ → ℕ⦄, StrictMono ψ → ∀ ⦃z : ℕ → ℂ⦄ ⦃z₀ : ℂ⦄,
      (∀ n, z n ∈ Ω) → z₀ ∈ Ω → Tendsto z atTop (𝓝 z₀) →
      Tendsto (fun n ↦ complexAreaDensity σ (u (ψ n)) (z n)) atTop atTop →
      ∀ ε > 0, ∀ᶠ n in atTop, δ_M ≤ ∫ w in ball z₀ ε ∩ Ω, complexAreaDensity σ (u (ψ n)) w := by
    intro ψ _ z z₀ _ hz₀ hz_lim hblow ε hε
    obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.isOpen_iff.mp hΩ z₀ hz₀
    let r : ℝ := min (ε / 2) (r₀ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hr₀)
    have hball_2r : ball z₀ (2 * r) ⊆ ball z₀ ε ∩ Ω := fun w hw ↦ by
      rw [mem_ball] at hw
      refine ⟨?_, hr₀Ω ?_⟩
      · rw [mem_ball]; linarith [min_le_left (ε / 2) (r₀ / 2)]
      · rw [mem_ball]; linarith [min_le_right (ε / 2) (r₀ / 2)]
    have hzn_near : ∀ᶠ n in atTop, z n ∈ ball z₀ r := hz_lim.eventually (ball_mem_nhds z₀ hr_pos)
    have hbig : ∀ᶠ n in atTop, C_M * δ_M / r ^ 2 < complexAreaDensity σ (u (ψ n)) (z n) :=
      hblow.eventually (eventually_gt_atTop _)
    filter_upwards [hzn_near, hbig] with n hzn hbn
    have hsub : ball (z n) r ⊆ ball z₀ ε ∩ Ω := fun w hw ↦ hball_2r (by
      rw [mem_ball] at hw hzn ⊢
      exact (dist_triangle w (z n) z₀).trans_lt (by linarith))
    have hsubΩ : ball (z n) r ⊆ Ω := hsub.trans inter_subset_right
    by_contra hlt
    push Not at hlt
    have hEb_lt : ∫ w in ball (z n) r, complexAreaDensity σ (u (ψ n)) w < δ_M :=
      (setIntegral_mono_set ((hu_int (ψ n)).mono_set inter_subset_right)
        (ae_restrict_of_forall_mem (measurableSet_ball.inter hΩ.measurableSet) fun w hw ↦
          hnn (ψ n) w hw.2) hsub.eventuallySubset).trans_lt hlt
    have hmv := hmean hr_pos ((hu_sm (ψ n)).mono hsubΩ)
      (fun w hw ↦ hu_hol (ψ n) w (hsubΩ hw)) ((hu_int (ψ n)).mono_set hsubΩ) hEb_lt
    have h1 : r ^ 2 * complexAreaDensity σ (u (ψ n)) (z n) ≤ C_M * δ_M :=
      hmv.trans (mul_le_mul_of_nonneg_left hEb_lt.le hC_M.le)
    have h2 : complexAreaDensity σ (u (ψ n)) (z n) ≤ C_M * δ_M / r ^ 2 :=
      (le_div_iff₀' (sq_pos_of_pos hr_pos)).mpr h1
    linarith
  obtain ⟨φ₁, hφ₁_mono, Z, hZΩ, hcard, hconc, hbd_loc⟩ :=
    exists_strictMono_finset_forall_le_of_concentration (μ := volume) hΩ.measurableSet hδ_M
      (fun k ↦ continuousOn_complexAreaDensity hΩ (hu_sm k)) hnn hu_int hE_bd hconc_blowup
  -- Step 2: Compact-open and `L¹_loc` convergence on `D := Ω \ ↑Z`.
  let D : Set ℂ := Ω \ (Z : Set ℂ)
  have hD_open : IsOpen D := hΩ.sdiff Z.finite_toSet.isClosed
  obtain ⟨φ₂, u₀, hu₀_sm, hφ₂_mono, hu₀_hol, hco_lim, hL1_lim⟩ :=
    A.exists_subseq_tendsto_of_locally_bounded hD_open
      (fun k ↦ (hu_sm (φ₁ k)).mono sdiff_subset)
      (fun k z hz ↦ hu_hol (φ₁ k) z hz.1) hbd_loc
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hconc' : ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ k in atTop,
      δ_M ≤ ∫ w in ball z ε ∩ Ω, complexAreaDensity σ (u (φ k)) w := fun z hz ε hε ↦
    hφ₂_mono.tendsto_atTop.eventually (hconc z hz ε hε)
  -- Step 3: Energy inequality on every compact `K ⊆ D`, then exhaustion to all of `D`.
  have hK_energy : ∀ K, IsCompact K → K ⊆ D →
      ∫ z in K, complexAreaDensity σ u₀ z ≤ E - (Z.card : ℝ) * δ_M := by
    intro K hK hKD
    have hΩK_open : IsOpen (Ω \ K) := hΩ.sdiff hK.isClosed
    have hZ_nhds : ∀ z ∈ Z, Ω \ K ∈ 𝓝 z := fun z hz ↦
      hΩK_open.mem_nhds ⟨hZΩ hz, fun hzK ↦ (hKD hzK).2 hz⟩
    obtain ⟨r, hr, hr_sub, hr_sep⟩ := exists_pos_closedBall_subset_and_lt_dist hZ_nhds
    have hball_eq : ∀ z ∈ Z, ball z r ∩ Ω = ball z r := fun z hz ↦
      inter_eq_left.mpr (ball_subset_closedBall.trans ((hr_sub z hz).trans sdiff_subset))
    have hdisj_Z : (Z : Set ℂ).Pairwise (Function.onFun Disjoint fun z ↦ ball z r) :=
      fun z hz z' hz' hne ↦ ball_disjoint_ball (by linarith [hr_sep z hz z' hz' hne])
    have hdisj_K : Disjoint K (⋃ z ∈ Z, ball z r) := by
      rw [disjoint_left]
      intro w hwK hwU
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 hwU
      exact (hr_sub z hz (ball_subset_closedBall hwz)).2 hwK
    have hU_sub : K ∪ (⋃ z ∈ Z, ball z r) ⊆ Ω :=
      union_subset (hKD.trans sdiff_subset)
        (iUnion₂_subset fun z hz ↦ ball_subset_closedBall.trans ((hr_sub z hz).trans sdiff_subset))
    have hU_meas : MeasurableSet (⋃ z ∈ Z, ball z r) :=
      Finset.measurableSet_biUnion Z fun _ _ ↦ measurableSet_ball
    have hev_balls : ∀ᶠ k in atTop, ∀ z ∈ Z,
        δ_M ≤ ∫ w in ball z r, complexAreaDensity σ (u (φ k)) w := by
      refine (eventually_all_finset Z).2 fun z hz ↦ ?_
      simpa only [hball_eq z hz] using hconc' z hz r hr
    have hev_K : ∀ᶠ k in atTop,
        ∫ w in K, complexAreaDensity σ (u (φ k)) w ≤ E - (Z.card : ℝ) * δ_M := by
      filter_upwards [hev_balls] with k hk
      have hint_K : IntegrableOn (complexAreaDensity σ (u (φ k))) K :=
        (hu_int (φ k)).mono_set (hKD.trans sdiff_subset)
      have hint_U : IntegrableOn (complexAreaDensity σ (u (φ k))) (⋃ z ∈ Z, ball z r) :=
        (hu_int (φ k)).mono_set
          (iUnion₂_subset fun z hz ↦
            ball_subset_closedBall.trans ((hr_sub z hz).trans sdiff_subset))
      have hsum_eq : ∑ z ∈ Z, ∫ w in ball z r, complexAreaDensity σ (u (φ k)) w =
          ∫ w in ⋃ z ∈ Z, ball z r, complexAreaDensity σ (u (φ k)) w :=
        (integral_biUnion_finset Z (fun _ _ ↦ measurableSet_ball) hdisj_Z fun z hz ↦
          (hu_int (φ k)).mono_set
            (ball_subset_closedBall.trans ((hr_sub z hz).trans sdiff_subset))).symm
      have hadd_le : (∫ w in K, complexAreaDensity σ (u (φ k)) w) +
          ∫ w in ⋃ z ∈ Z, ball z r, complexAreaDensity σ (u (φ k)) w ≤ E := by
        rw [← setIntegral_union hdisj_K hU_meas hint_K hint_U]
        exact (setIntegral_mono_set (hu_int (φ k))
          (ae_restrict_of_forall_mem hΩ.measurableSet (hnn (φ k))) hU_sub.eventuallySubset).trans
          (hE_bd (φ k))
      have hcard_le : (Z.card : ℝ) * δ_M ≤
          ∑ z ∈ Z, ∫ w in ball z r, complexAreaDensity σ (u (φ k)) w := by
        simpa using Finset.sum_le_sum hk
      linarith
    have hlim_K : Tendsto (fun k ↦ ∫ w in K, complexAreaDensity σ (u (φ k)) w) atTop
        (𝓝 (∫ w in K, complexAreaDensity σ u₀ w)) :=
      tendsto_setIntegral_of_tendsto_abs_zero Subset.rfl
        (fun k ↦ (hu_int (φ k)).mono_set (hKD.trans sdiff_subset))
        ((continuousOn_complexAreaDensity hD_open hu₀_sm).mono hKD |>.integrableOn_compact hK)
        (hL1_lim K hK hKD)
    exact le_of_tendsto hlim_K hev_K
  obtain ⟨hu₀_int, hu₀_E_le⟩ := integrableOn_and_setIntegral_le_of_compact_exhaustion hD_open
    (continuousOn_complexAreaDensity hD_open hu₀_sm)
    (fun z hz ↦ complexAreaDensity_nonneg_of_isPseudoholomorphicAt htame (hu₀_hol z hz))
    (by linarith : 0 ≤ E - (Z.card : ℝ) * δ_M) hK_energy
  -- Step 4: Smoothly extend `u₀` across each puncture `z ∈ Z`.
  obtain ⟨ρ, hρ, hρ_sub, hρ_sep⟩ :=
    exists_pos_closedBall_subset_and_lt_dist (T := Z) (U := fun _ ↦ Ω) fun z hz ↦
      hΩ.mem_nhds (hZΩ hz)
  have hball_punct : ∀ z ∈ Z, ball z ρ \ {z} ⊆ D := by
    intro z hz w hw
    refine ⟨hρ_sub z hz (ball_subset_closedBall hw.1), fun hwZ ↦ hw.2 ?_⟩
    exact (eq_of_dist_lt_of_dist_lt (fun hne ↦ hρ_sep z hz w hwZ hne)
      (by simpa [mem_ball, dist_comm] using hw.1) (by simpa [mem_ball] using hρ)).symm
  have hex_ext : ∀ z : ℂ, ∃ ext_z : ℂ → M, z ∈ Z →
      EqOn ext_z u₀ (ball z ρ \ {z}) ∧ ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ ext_z (ball z ρ) ∧
      ∀ w ∈ ball z ρ, IsPseudoholomorphicAt complexAlmostComplexStructure J ext_z w := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨u', heq, hsm, hhol⟩ := A.exists_contMDiffOn_extend_puncture htame hρ
        (hu₀_sm.mono (hball_punct z hz))
        (fun w hw ↦ hu₀_hol w (hball_punct z hz hw))
        (hu₀_int.mono_set (hball_punct z hz))
      exact ⟨u', fun _ ↦ ⟨heq, hsm, hhol⟩⟩
    · exact ⟨u₀, fun h ↦ (hz h).elim⟩
  choose ext hext using hex_ext
  let u_inf : ℂ → M := fun w ↦ if w ∈ Z then ext w w else u₀ w
  have heq_D : EqOn u_inf u₀ D := fun w hw ↦ ite_eq_right_iff.mpr fun h ↦ (hw.2 h).elim
  have heq_ball : ∀ z ∈ Z, EqOn u_inf (ext z) (ball z ρ) := by
    intro z hz w hw
    by_cases hwz : w = z
    · subst hwz; simp [u_inf, hz]
    · have hwD : w ∈ D := hball_punct z hz ⟨hw, hwz⟩
      rw [heq_D hwD, (hext z hz).1 ⟨hw, hwz⟩]
  have hu_inf_sm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ u_inf Ω := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · have h1 := ((hext z hzZ).2.1.contMDiffAt (ball_mem_nhds z hρ)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (ball_mem_nhds z hρ) (heq_ball z hzZ))
      exact h1.contMDiffWithinAt
    · have hzD : z ∈ D := ⟨hz, hzZ⟩
      have h1 := (hu₀_sm.contMDiffAt (hD_open.mem_nhds hzD)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hD_open.mem_nhds hzD) heq_D)
      exact h1.contMDiffWithinAt
  have hu_inf_hol : ∀ z ∈ Ω, IsPseudoholomorphicAt complexAlmostComplexStructure J u_inf z := by
    intro z hz
    by_cases hzZ : z ∈ Z
    · have h1 := (hext z hzZ).2.2 z (mem_ball_self hρ)
      have hev : u_inf =ᶠ[𝓝 z] ext z :=
        Filter.eventuallyEq_of_mem (ball_mem_nhds z hρ) (heq_ball z hzZ)
      exact isPseudoholomorphicAt_of_hasMFDerivAt
        (h1.mdifferentiableAt.hasMFDerivAt.congr_of_eventuallyEq hev)
        (by rw [hev.self_of_nhds]; exact h1.mfderiv_apply_commute)
    · have hzD : z ∈ D := ⟨hz, hzZ⟩
      have h1 := hu₀_hol z hzD
      have hev : u_inf =ᶠ[𝓝 z] u₀ := Filter.eventuallyEq_of_mem (hD_open.mem_nhds hzD) heq_D
      exact isPseudoholomorphicAt_of_hasMFDerivAt
        (h1.mdifferentiableAt.hasMFDerivAt.congr_of_eventuallyEq hev)
        (by rw [hev.self_of_nhds]; exact h1.mfderiv_apply_commute)
  have hdens_D : EqOn (complexAreaDensity σ u_inf) (complexAreaDensity σ u₀) D := by
    intro w hw
    have hev : u_inf =ᶠ[𝓝 w] u₀ := Filter.eventuallyEq_of_mem (hD_open.mem_nhds hw) heq_D
    obtain ⟨i, hi_src, _⟩ := A.hcov (u₀ w)
    have hu_inf_src : u_inf w ∈ (A.ψ i).source := by rwa [heq_D hw]
    rw [A.complexAreaDensity_eq_stdSympL2 i (hu_inf_hol w hw.1).mdifferentiableAt hu_inf_src,
      A.complexAreaDensity_eq_stdSympL2 i (hu₀_hol w hw).mdifferentiableAt hi_src,
      (hev.fun_comp (A.ψ i)).fderiv_eq]
  have hae_D : (D : Set ℂ) =ᵐ[volume] Ω :=
    sdiff_null_ae_eq_self (Z.finite_toSet.measure_zero volume)
  have hu_inf_int : IntegrableOn (complexAreaDensity σ u_inf) Ω := by
    rw [IntegrableOn, ← Measure.restrict_congr_set hae_D]
    exact hu₀_int.congr_fun (fun w hw ↦ (hdens_D hw).symm) hD_open.measurableSet
  have hu_inf_E : (∫ z in Ω, complexAreaDensity σ u_inf z) + (Z.card : ℝ) * δ_M ≤ E := by
    rw [← setIntegral_congr_set hae_D, setIntegral_congr_fun hD_open.measurableSet hdens_D]
    linarith
  refine ⟨φ, Z, u_inf, hu_inf_sm, hφ_mono, hZΩ, hconc', hu_inf_hol, hu_inf_int, hu_inf_E, ?_, ?_⟩
  · have hfn_eq : (⟨fun p : D ↦ u_inf p.val,
        (hu_inf_sm.continuousOn.mono sdiff_subset).comp_continuous continuous_subtypeVal
          fun p ↦ p.property⟩ : C(D, M)) =
      ⟨fun p : D ↦ u₀ p.val,
        hu₀_sm.continuousOn.comp_continuous continuous_subtypeVal fun p ↦ p.property⟩ := by
      ext p; exact heq_D p.property
    rw [hfn_eq]
    exact hco_lim
  · intro K hK hKD
    have hcongr : ∀ k, ∫ z in K,
        |complexAreaDensity σ (u (φ k)) z - complexAreaDensity σ u_inf z| =
        ∫ z in K, |complexAreaDensity σ (u (φ k)) z - complexAreaDensity σ u₀ z| := fun k ↦
      setIntegral_congr_fun hK.measurableSet fun z hz ↦ by rw [hdens_D (hKD hz)]
    simp_rw [hcongr]
    exact hL1_lim K hK hKD

end LocalCompactness

end TauCeti

end
