module

public import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence

import TauCeti.Analysis.BoundedVariation.Compactness
import TauCeti.Analysis.BoundedVariation.SmoothApproximation
import TauCeti.MeasureTheory.Integral.Lebesgue.Radial
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.InterBall
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Ball
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Moment
import TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Perimeter
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff
import TauCeti.Order.Monotone.Splice

/-!
# Simultaneous Convergence of Successive Steiner Symmetrizations for Finite Families

This module generalizes `TauCeti.MeasureTheory.Measure.Lebesgue.Steiner.Convergence` from a single
set to any finite family `s : Fin m → Set E` of finite-volume null-measurable subsets of a
nontrivial finite-dimensional real inner product space `E`: there exist radii `r : Fin m → ℝ`
with `volume (Metric.ball (0 : E) (r i)) = volume (s i)` and a **single** sequence of unit
directions `e : ℕ → E` such that, simultaneously for every `i : Fin m`, the successive Steiner
symmetrals `TauCeti.iterateSteinerSymmetrization e he (s i) n` converge in `L¹` (symmetric
difference volume) to `Metric.ball (0 : E) (r i)`.

This simultaneous convergence theorem is the key geometric ingredient for the unconditional
$n$-dimensional Riesz rearrangement inequality for three sets (and general finite families).

## Main declarations

* `MeasureTheory.exists_subseq_tendsto_measure_symmDiff_fin`: simultaneous BV compactness for a
  sequence of `Fin m`-indexed families of null-measurable sets with uniform perimeter bounds.
* `MeasureTheory.exists_tendsto_volume_iterateSteinerSymmetrization_fin`: simultaneous convergence
  of successive Steiner symmetrizations for any finite family of finite-volume null-measurable
  sets to centered balls of the same volumes.
* `MeasureTheory.exists_tendsto_volume_iterateSteinerSymmetrization_triple`: convenient triple
  specialization for three finite-volume null-measurable sets `A, B, C : Set E`.
-/

noncomputable section

namespace MeasureTheory

open Filter Metric Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology symmDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-! ### Joint BV subsequence extraction for finite families -/

/-- **Simultaneous BV compactness for finite families**: given a sequence of `Fin m`-indexed
families `t : ℕ → Fin m → Set E` of null-measurable sets with uniform perimeter bounds on `Ω = ⊤`,
there exist a single strictly increasing subsequence `φ : ℕ → ℕ` and measurable limit sets
`F : Fin m → Set E` such that `volume ((t (φ j) i ∆ F i) ∩ K) → 0` for every `i : Fin m` and
every compact `K ⊆ E`. -/
public theorem exists_subseq_tendsto_measure_symmDiff_fin {m : ℕ} {t : ℕ → Fin m → Set E}
    (ht : ∀ k i, NullMeasurableSet (t k i) volume) {C : Fin m → ℝ≥0}
    (hP : ∀ k i, perimeter volume ⊤ (t k i) ≤ C i) :
    ∃ (F : Fin m → Set E), (∀ i, MeasurableSet (F i)) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i K, IsCompact K →
        Tendsto (fun j ↦ volume ((t (φ j) i ∆ F i) ∩ K)) atTop (𝓝 0) := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ i.elim0, id, strictMono_id, fun i ↦ i.elim0⟩
  | succ m ih =>
    obtain ⟨F_init, hF_init, φ₁, hφ₁, hconv_init⟩ :=
      ih (t := fun k i ↦ t k i.castSucc) (fun k i ↦ ht k i.castSucc)
        (C := fun i ↦ C i.castSucc) (fun k i ↦ hP k i.castSucc)
    obtain ⟨F_last, hF_last, φ₂, hφ₂, hconv_last⟩ :=
      exists_subseq_tendsto_measure_symmDiff_inter_of_perimeter_le
        (μ := volume) (Ω := ⊤) (s := fun j ↦ t (φ₁ j) (Fin.last m))
        (fun j ↦ ht (φ₁ j) (Fin.last m))
        (fun K _ _ ↦ ⟨⊤, le_top, le_rfl, C (Fin.last m), fun j ↦ hP (φ₁ j) (Fin.last m)⟩)
    refine ⟨Fin.snoc F_init F_last, ?_, φ₁ ∘ φ₂, hφ₁.comp hφ₂, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hF_last
      · simpa using hF_init j
    · intro i K hK
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hconv_last K hK (subset_univ K)
      · simp only [Fin.snoc_castSucc]
        exact (hconv_init j K hK).comp hφ₂.tendsto_atTop

/-! ### Joint second-moment limit identification for bounded finite-perimeter families -/

private lemma sum_lintegral_norm_sq_le_steinerSymmetrization_of_tendsto {m : ℕ}
    {O : Set (Fin m → Set E)} {R : ℝ}
    (hOm : ∀ u ∈ O, ∀ i, NullMeasurableSet (u i) volume)
    (hOR : ∀ u ∈ O, ∀ i, u i ⊆ ball 0 R)
    (e : E) (he : ‖e‖ = 1)
    (hOS : ∀ u ∈ O, (fun i ↦ steinerSymmetrization e he (u i)) ∈ O)
    {t : ℕ → Fin m → Set E} (htO : ∀ j, t j ∈ O)
    (htM : Tendsto (fun j ↦ ∑ i, ∫⁻ x in t j i, ENNReal.ofReal (‖x‖ ^ 2)) atTop
      (𝓝 (sInf ((fun u ↦ ∑ i, ∫⁻ x in u i, ENNReal.ofReal (‖x‖ ^ 2)) '' O))))
    {F : Fin m → Set E} (hFm : ∀ i, NullMeasurableSet (F i) volume)
    (hFR : ∀ i, F i ⊆ ball 0 R)
    (hlim : ∀ i, Tendsto (fun j ↦ volume (t j i ∆ F i)) atTop (𝓝 0)) :
    ∑ i, ∫⁻ x in F i, ENNReal.ofReal (‖x‖ ^ 2) ≤
      ∑ i, ∫⁻ x in steinerSymmetrization e he (F i), ENNReal.ofReal (‖x‖ ^ 2) := by
  let M : Set E → ℝ≥0∞ := fun s ↦ ∫⁻ x in s, ENNReal.ofReal (‖x‖ ^ 2)
  let MS : (Fin m → Set E) → ℝ≥0∞ := fun u ↦ ∑ i, M (u i)
  have hclim : Tendsto (fun j ↦ ∑ i, ENNReal.ofReal (R ^ 2) * volume (t j i ∆ F i))
      atTop (𝓝 0) := by
    have hsum_zero : ∀ S : Finset (Fin m),
        Tendsto (fun j ↦ ∑ i ∈ S, ENNReal.ofReal (R ^ 2) * volume (t j i ∆ F i))
          atTop (𝓝 0) := fun S ↦ by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        have ha_t : Tendsto (fun j ↦ ENNReal.ofReal (R ^ 2) * volume (t j a ∆ F a))
            atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.const_mul (hlim a) (Or.inr ENNReal.ofReal_ne_top)
        simpa using ha_t.add ih
    exact hsum_zero Finset.univ
  have hMF : MS F ≤ sInf (MS '' O) := by
    have h := htM.add hclim
    rw [add_zero] at h
    refine ge_of_tendsto' h fun j ↦ ?_
    dsimp only [MS]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact (lintegral_norm_pow_le_add_of_sdiff_subset_closedBall (t j i)
      (sdiff_subset.trans ((hFR i).trans ball_subset_closedBall))).trans
      (add_le_add_right (mul_le_mul_right (measure_mono subset_union_right) _) _)
  have h := hclim.const_add (MS fun i ↦ steinerSymmetrization e he (F i))
  rw [add_zero] at h
  refine hMF.trans (ge_of_tendsto' h fun j ↦ ?_)
  calc sInf (MS '' O)
      ≤ MS (fun i ↦ steinerSymmetrization e he (t j i)) :=
        sInf_le (mem_image_of_mem MS (hOS _ (htO j)))
    _ ≤ ∑ i, (M (steinerSymmetrization e he (F i)) + ENNReal.ofReal (R ^ 2) *
          volume (steinerSymmetrization e he (t j i) \ steinerSymmetrization e he (F i))) :=
        Finset.sum_le_sum fun i _ ↦ lintegral_norm_pow_le_add_of_sdiff_subset_closedBall _
          (sdiff_subset.trans ((hOR _ (hOS _ (htO j)) i).trans ball_subset_closedBall))
    _ ≤ ∑ i, (M (steinerSymmetrization e he (F i)) +
          ENNReal.ofReal (R ^ 2) * volume (t j i ∆ F i)) :=
        Finset.sum_le_sum fun i _ ↦ add_le_add_right (mul_le_mul_right
          ((volume_steinerSymmetrization_sdiff_le e he (hOm _ (htO j) i) (hFm i)).trans
            (measure_mono subset_union_left)) _) _
    _ = MS (fun i ↦ steinerSymmetrization e he (F i)) +
          ∑ i, ENNReal.ofReal (R ^ 2) * volume (t j i ∆ F i) := Finset.sum_add_distrib

private lemma finset_sum_eq_of_le_of_sum_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ≥0∞}
    (hle : ∀ i ∈ s, f i ≤ g i) (hfin : ∀ i ∈ s, g i ≠ ∞) (hsum : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i)
    {i : ι} (hi : i ∈ s) : f i = g i := by
  classical
  by_contra hne
  have hlt : f i < g i := lt_of_le_of_ne (hle i hi) hne
  have hsum_lt : ∑ j ∈ s, f j < ∑ j ∈ s, g j := by
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi]
    have herase_le : ∑ j ∈ s.erase i, f j ≤ ∑ j ∈ s.erase i, g j :=
      Finset.sum_le_sum fun j hj ↦ hle j (Finset.mem_of_mem_erase hj)
    have herase_fin : ∑ j ∈ s.erase i, f j ≠ ∞ :=
      ne_top_of_le_ne_top
        (ENNReal.sum_ne_top.mpr fun j hj ↦ hfin j (Finset.mem_of_mem_erase hj)) herase_le
    exact ENNReal.add_lt_add_of_lt_of_le herase_fin hlt herase_le
  exact not_lt_of_ge hsum hsum_lt

variable [Nontrivial E]

private lemma exists_volume_ball_eq_and_forall_exists_lt_fin {m : ℕ} {R : ℝ} {C : Fin m → ℝ≥0}
    {s : Fin m → Set E} (hs : ∀ i, NullMeasurableSet (s i) volume) (hR : ∀ i, s i ⊆ ball 0 R)
    (hP : ∀ i, perimeter volume ⊤ (s i) ≤ C i) :
    ∃ r : Fin m → ℝ, (∀ i, volume (ball (0 : E) (r i)) = volume (s i)) ∧
      ∀ ε > 0, ∃ (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1) (n : ℕ),
        ∀ i, volume (iterateSteinerSymmetrization e he (s i) n ∆ ball 0 (r i)) < ε := by
  let M : Set E → ℝ≥0∞ := fun t ↦ ∫⁻ x in t, ENNReal.ofReal (‖x‖ ^ 2)
  let MS : (Fin m → Set E) → ℝ≥0∞ := fun u ↦ ∑ i, M (u i)
  let O : Set (Fin m → Set E) :=
    {u | ∃ (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1) (n : ℕ),
      ∀ i, iterateSteinerSymmetrization e he (s i) n = u i}
  have hOm {u : Fin m → Set E} (hu : u ∈ O) (i : Fin m) : NullMeasurableSet (u i) volume := by
    obtain ⟨e, he, n, h⟩ := hu
    rw [← h i]
    exact nullMeasurableSet_iterateSteinerSymmetrization e he (hs i) n
  have hOR {u : Fin m → Set E} (hu : u ∈ O) (i : Fin m) : u i ⊆ ball 0 R := by
    obtain ⟨e, he, n, h⟩ := hu
    rw [← h i, ← iterateSteinerSymmetrization_ball_zero e he R n]
    exact iterateSteinerSymmetrization_mono e he n (hR i)
  have hOP {u : Fin m → Set E} (hu : u ∈ O) (i : Fin m) :
      perimeter volume ⊤ (u i) ≤ C i := by
    obtain ⟨e, he, n, h⟩ := hu
    rw [← h i]
    have hstep : ∀ k, perimeter volume ⊤ (iterateSteinerSymmetrization e he (s i) k) ≤
        perimeter volume ⊤ (s i) := fun k ↦ by
      induction k with
      | zero => rw [iterateSteinerSymmetrization_zero]
      | succ k ih =>
        rw [iterateSteinerSymmetrization_succ]
        have hsub : iterateSteinerSymmetrization e he (s i) k ⊆ ball 0 R := by
          rw [← iterateSteinerSymmetrization_ball_zero e he R k]
          exact iterateSteinerSymmetrization_mono e he k (hR i)
        exact (perimeter_steinerSymmetrization_le (e k) (he k)
          (nullMeasurableSet_iterateSteinerSymmetrization e he (hs i) k)
          (ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono hsub))).trans ih
    exact (hstep n).trans (hP i)
  have hOS {u : Fin m → Set E} (hu : u ∈ O) (e : E) (he : ‖e‖ = 1) :
      (fun i ↦ steinerSymmetrization e he (u i)) ∈ O := by
    obtain ⟨e', he', n, h⟩ := hu
    obtain ⟨e'', he'', -, hadd⟩ :=
      exists_iterateSteinerSymmetrization_add_eq e' he' n (fun _ ↦ e) (fun _ ↦ he)
    exact ⟨e'', he'', n + 1, fun i ↦ by
      rw [hadd (s i) 1, h i, iterateSteinerSymmetrization_succ, iterateSteinerSymmetrization_zero]⟩
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  have hsO : s ∈ O := ⟨fun _ ↦ e₀, fun _ ↦ he₀, 0, fun i ↦ iterateSteinerSymmetrization_zero _ _ _⟩
  obtain ⟨v, -, hv, hvO⟩ := exists_seq_tendsto_sInf (S := MS '' O) ⟨MS s, s, hsO, rfl⟩
    (OrderBot.bddBelow _)
  choose t htO htM using hvO
  obtain ⟨F₀, hF₀m, φ, hφ, hconv⟩ := exists_subseq_tendsto_measure_symmDiff_fin
    (fun k i ↦ hOm (htO k) i) (fun k i ↦ hOP (htO k) i)
  let F : Fin m → Set E := fun i ↦ F₀ i ∩ ball 0 R
  have hFm (i : Fin m) : NullMeasurableSet (F i) volume :=
    ((hF₀m i).inter measurableSet_ball).nullMeasurableSet
  have hFR (i : Fin m) : F i ⊆ ball 0 R := inter_subset_right
  have hlim (i : Fin m) : Tendsto (fun j ↦ volume (t (φ j) i ∆ F i)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hconv i (closedBall 0 R) (isCompact_closedBall 0 R)) (fun _ ↦ zero_le) fun j ↦
      measure_mono ?_
    calc t (φ j) i ∆ F i = (t (φ j) i ∆ F₀ i) ∩ ball 0 R := by
          rw [inter_symmDiff_distrib_right, inter_eq_left.2 (hOR (htO (φ j)) i)]
      _ ⊆ (t (φ j) i ∆ F₀ i) ∩ closedBall 0 R := inter_subset_inter_right _ ball_subset_closedBall
  have hvol (k : ℕ) (i : Fin m) : volume (t k i) = volume (s i) := by
    obtain ⟨e, he, n, h⟩ := htO k
    rw [← h i, volume_iterateSteinerSymmetrization e he (hs i)]
  have hFvol (i : Fin m) : volume (F i) = volume (s i) :=
    TauCeti.MeasureTheory.measure_eq_of_tendsto_measure_symmDiff
      (Eventually.of_forall fun j ↦ hvol (φ j) i) (hlim i)
  have hFfin (i : Fin m) : volume (F i) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono (hFR i))
  have hMfin (i : Fin m) : M (F i) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hFfin i))
      (lintegral_norm_pow_le_mul_of_subset_closedBall ((hFR i).trans ball_subset_closedBall))
  have hfix (i : Fin m) (e : E) (he : ‖e‖ = 1) :
      steinerSymmetrization e he (F i) =ᵐ[volume] F i := by
    have hsum_le := sum_lintegral_norm_sq_le_steinerSymmetrization_of_tendsto
      (fun u hu i ↦ hOm hu i) (fun u hu i ↦ hOR hu i) e he (fun u hu ↦ hOS hu e he)
      (fun j ↦ htO (φ j)) ((hv.comp hφ.tendsto_atTop).congr fun j ↦ (htM (φ j)).symm)
      hFm hFR hlim
    have heq_i : M (steinerSymmetrization e he (F i)) = M (F i) :=
      finset_sum_eq_of_le_of_sum_le
        (fun j _ ↦ lintegral_norm_sq_steinerSymmetrization_le e he (hFm j))
        (fun j _ ↦ hMfin j) hsum_le (Finset.mem_univ i)
    exact ((lintegral_norm_sq_steinerSymmetrization_eq_iff e he (hFm i) (hMfin i)).1 heq_i).symm
  have hball_exists : ∀ i, ∃ r : ℝ, F i =ᵐ[volume] ball (0 : E) r := fun i ↦ by
    obtain ⟨r, -, hr⟩ :=
      exists_ae_eq_ball_of_forall_steinerSymmetrization_ae_eq (hFm i) (hFfin i) (hfix i)
    exact ⟨r, hr⟩
  choose r hr using hball_exists
  refine ⟨r, fun i ↦ by rw [← measure_congr (hr i), hFvol i], fun ε hε ↦ ?_⟩
  have hev : ∀ᶠ j in atTop, ∀ i : Fin m, volume (t (φ j) i ∆ F i) < ε :=
    eventually_all.mpr fun i ↦ (hlim i).eventually (gt_mem_nhds hε)
  obtain ⟨j, hj⟩ := hev.exists
  obtain ⟨e, he, n, hn⟩ := htO (φ j)
  refine ⟨e, he, n, fun i ↦ ?_⟩
  rw [hn i, ← measure_congr (EventuallyEqSet.rfl.symmDiff (hr i))]
  exact hj i

/-! ### Concatenation and smooth perimeter approximation for finite families -/

private lemma exists_tendsto_volume_iterateSteinerSymmetrization_fin_of_approx {m : ℕ}
    {s : Fin m → Set E} (hs : ∀ i, NullMeasurableSet (s i) volume) {r : Fin m → ℝ}
    (h : ∀ (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1) (n : ℕ), ∀ ε > 0,
      ∃ (e' : ℕ → E) (he' : ∀ k, ‖e' k‖ = 1) (p : ℕ),
        ∀ i, volume (iterateSteinerSymmetrization e' he'
          (iterateSteinerSymmetrization e he (s i) n) p ∆ ball 0 (r i)) < ε) :
    ∃ (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1), ∀ i,
      Tendsto (fun n ↦ volume (iterateSteinerSymmetrization e he (s i) n ∆ ball (0 : E) (r i)))
        atTop (𝓝 0) := by
  let D := {e : ℕ → E // ∀ k, ‖e k‖ = 1}
  let d : D → ℕ → Fin m → ℝ≥0∞ := fun e n i ↦
    volume (iterateSteinerSymmetrization e.val e.property (s i) n ∆ ball (0 : E) (r i))
  have h' (e : D) (n j : ℕ) : ∃ (e' : D) (p : ℕ), ∀ i,
      volume (iterateSteinerSymmetrization e'.val e'.property
        (iterateSteinerSymmetrization e.val e.property (s i) n) p ∆ ball 0 (r i)) <
        ((j : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨e', he', p, hp⟩ := h e.val e.property n ((j : ℝ≥0∞) + 1)⁻¹ (ENNReal.inv_pos.2 (by simp))
    exact ⟨⟨e', he'⟩, p, hp⟩
  choose f p hf using h'
  have h'' (e : D) (N : ℕ) (e' : D) : ∃ e'' : D, (∀ k < N, e''.val k = e.val k) ∧
      ∀ (i : Fin m) (q : ℕ), iterateSteinerSymmetrization e''.val e''.property (s i) (N + q) =
        iterateSteinerSymmetrization e'.val e'.property
          (iterateSteinerSymmetrization e.val e.property (s i) N) q := by
    obtain ⟨e'', he'', h₁, h₂⟩ :=
      exists_iterateSteinerSymmetrization_add_eq e.val e.property N e'.val e'.property
    exact ⟨⟨e'', he''⟩, h₁, fun i ↦ h₂ (s i)⟩
  choose splice hsplice_lt hsplice_add using h''
  obtain ⟨e₀, he₀⟩ := exists_norm_eq E zero_le_one
  let step : ℕ → D × ℕ → D × ℕ := fun j q ↦
    (splice q.1 q.2 (f q.1 q.2 j), q.2 + p q.1 q.2 j + 1)
  let σ : ℕ → D × ℕ := fun j ↦ Nat.rec (motive := fun _ ↦ D × ℕ) (⟨fun _ ↦ e₀, fun _ ↦ he₀⟩, 0)
    (fun j q ↦ step j q) j
  have hσ (j : ℕ) : σ (j + 1) = step j (σ j) := rfl
  have hN : StrictMono fun j ↦ (σ j).2 := strictMono_nat_of_lt_succ fun j ↦ by
    rw [hσ]
    simp only [step]
    omega
  obtain ⟨e', he_eq⟩ := exists_forall_lt_eq_of_strictMono (fun j ↦ (σ j).1.val) hN
    fun j k hk ↦ by rw [hσ]; exact hsplice_lt _ _ _ k hk
  let e : D := ⟨e', fun k ↦ by
    rw [he_eq (k + 1) k ((Nat.lt_succ_self k).trans_le (hN.id_le (k + 1)))]
    exact (σ (k + 1)).1.property k⟩
  have hstep (j : ℕ) (q : D × ℕ) (q' : D) (hq : ∀ k < (step j q).2, q'.val k = (step j q).1.val k)
      (i : Fin m) : d q' (step j q).2 i < ((j : ℝ≥0∞) + 1)⁻¹ := by
    obtain ⟨e₁, N⟩ := q
    dsimp only [d, step] at hq ⊢
    rw [iterateSteinerSymmetrization_congr q'.val q'.property (splice e₁ N (f e₁ N j)).property
      (s i) hq,
      add_assoc, hsplice_add]
    exact (antitone_volume_iterateSteinerSymmetrization_symmDiff_ball _ _
      (nullMeasurableSet_iterateSteinerSymmetrization _ _ (hs i) _) (r i) (Nat.le_succ _)).trans_lt
        (hf e₁ N j i)
  have hd_stage (j : ℕ) (i : Fin m) : d e (σ (j + 1)).2 i < ((j : ℝ≥0∞) + 1)⁻¹ := by
    have := hstep j (σ j) e (fun k hk ↦ he_eq (j + 1) k (by rwa [hσ])) i
    rwa [← hσ] at this
  refine ⟨e.val, e.property, fun i ↦ ENNReal.tendsto_atTop_zero.2 fun ε hε ↦ ?_⟩
  obtain ⟨j, hj⟩ := ENNReal.exists_inv_nat_lt hε.ne'
  refine ⟨(σ (j + 1)).2, fun n hn ↦ ?_⟩
  calc d e n i ≤ d e (σ (j + 1)).2 i :=
        antitone_volume_iterateSteinerSymmetrization_symmDiff_ball _ _ (hs i) (r i) hn
    _ ≤ ((j : ℝ≥0∞) + 1)⁻¹ := (hd_stage j i).le
    _ ≤ (j : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    _ ≤ ε := hj.le

private lemma exists_volume_iterateSteinerSymmetrization_symmDiff_ball_lt_fin {m : ℕ}
    {s : Fin m → Set E} (hs : ∀ i, NullMeasurableSet (s i) volume) (hfin : ∀ i, volume (s i) ≠ ∞)
    {r : Fin m → ℝ} (hr : ∀ i, volume (ball (0 : E) (r i)) = volume (s i))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1) (n : ℕ),
      ∀ i, volume (iterateSteinerSymmetrization e he (s i) n ∆ ball 0 (r i)) < ε := by
  have hε₂ : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  have hε₄ : 0 < ε / 2 / 2 := ENNReal.half_pos hε₂.ne'
  have happrox : ∀ i, ∃ (t : Set E) (R : ℝ) (C : ℝ≥0),
      NullMeasurableSet t volume ∧ t ⊆ ball 0 R ∧ perimeter volume ⊤ t ≤ C ∧
        volume (t ∆ s i) < ε / 2 / 2 := fun i ↦ by
    obtain ⟨u, c, hu, hconv, -⟩ := (hs i).exists_smooth_perimeter_approximation (hfin i)
    obtain ⟨k, hk⟩ := (hconv.eventually (gt_mem_nhds hε₄)).exists
    obtain ⟨huc, -, -, -, htb, -, htP⟩ := hu k
    set t := {x | c k < u k x}
    obtain ⟨R, hR⟩ := (htb.isBounded.subset subset_closure).subset_ball 0
    refine ⟨t, R, (perimeter volume ⊤ t).toNNReal,
      (isOpen_lt continuous_const huc.continuous).measurableSet.nullMeasurableSet, hR, ?_, hk⟩
    rw [ENNReal.coe_toNNReal htP.ne]
  choose t Ri C ht_meas ht_R ht_P ht_close using happrox
  let R : ℝ := ∑ i : Fin m, max (Ri i) 0
  have hR_le (i : Fin m) : Ri i ≤ R :=
    (le_max_left (Ri i) 0).trans (Finset.single_le_sum (f := fun j ↦ max (Ri j) 0)
      (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i))
  have ht_R' (i : Fin m) : t i ⊆ ball 0 R :=
    (ht_R i).trans (ball_subset_ball (hR_le i))
  obtain ⟨r', hr', hfin_step⟩ :=
    exists_volume_ball_eq_and_forall_exists_lt_fin ht_meas ht_R' ht_P
  obtain ⟨e, he, n, hn⟩ := hfin_step (ε / 2) hε₂
  refine ⟨e, he, n, fun i ↦ ?_⟩
  calc volume (iterateSteinerSymmetrization e he (s i) n ∆ ball 0 (r i))
      ≤ volume (iterateSteinerSymmetrization e he (s i) n ∆
            iterateSteinerSymmetrization e he (t i) n) +
          volume (iterateSteinerSymmetrization e he (t i) n ∆ ball 0 (r' i)) +
          volume (ball (0 : E) (r' i) ∆ ball 0 (r i)) :=
        (measure_symmDiff_le _ (ball 0 (r' i)) _).trans
          (by gcongr; exact measure_symmDiff_le _ _ _)
    _ ≤ volume (t i ∆ s i) +
          volume (iterateSteinerSymmetrization e he (t i) n ∆ ball 0 (r' i)) +
          volume (t i ∆ s i) := by
        refine add_le_add (add_le_add ?_ le_rfl) (measure_ball_symmDiff_ball_le (hr' i) (hr i))
        rw [symmDiff_comm (t i)]
        exact volume_iterateSteinerSymmetrization_symmDiff_le e he (hs i) (ht_meas i) n
    _ < ε / 2 / 2 + ε / 2 + ε / 2 / 2 :=
        ENNReal.add_lt_add (ENNReal.add_lt_add (ht_close i) (hn i)) (ht_close i)
    _ = ε := by rw [add_right_comm, ENNReal.add_halves, ENNReal.add_halves]

/-- **Simultaneous convergence of successive Steiner symmetrizations for finite families**:
for any finite family `s : Fin m → Set E` of finite-volume null-measurable sets in a nontrivial
finite-dimensional real inner product space `E`, there exist radii `r : Fin m → ℝ` with
`volume (Metric.ball (0 : E) (r i)) = volume (s i)` and a single sequence of unit vectors
`e : ℕ → E` such that, simultaneously for every `i : Fin m`, the successive Steiner symmetrals
`TauCeti.iterateSteinerSymmetrization e he (s i) n` converge in `L¹` (symmetric difference volume)
to `Metric.ball (0 : E) (r i)`. -/
public theorem exists_tendsto_volume_iterateSteinerSymmetrization_fin
    {m : ℕ} {s : Fin m → Set E}
    (hs : ∀ i, NullMeasurableSet (s i) volume) (hfin : ∀ i, volume (s i) ≠ ∞) :
    ∃ (r : Fin m → ℝ), (∀ i, volume (Metric.ball (0 : E) (r i)) = volume (s i)) ∧
      ∃ (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1), ∀ i,
        Tendsto (fun n ↦ volume (TauCeti.iterateSteinerSymmetrization e he (s i) n ∆
          Metric.ball (0 : E) (r i))) atTop (𝓝 0) := by
  have hrad : ∀ i, ∃ r : ℝ, volume (ball (0 : E) r) = volume (s i) := fun i ↦ by
    obtain ⟨r, -, hr⟩ := (volume : Measure E).exists_nonneg_addHaar_ball_eq (hfin i)
    exact ⟨r, hr⟩
  choose r hr using hrad
  refine ⟨r, hr, exists_tendsto_volume_iterateSteinerSymmetrization_fin_of_approx hs
    fun e he n ε hε ↦ ?_⟩
  have hvol (i : Fin m) := volume_iterateSteinerSymmetrization e he (hs i) n
  exact exists_volume_iterateSteinerSymmetrization_symmDiff_ball_lt_fin
    (fun i ↦ nullMeasurableSet_iterateSteinerSymmetrization e he (hs i) n)
    (fun i ↦ hvol i ▸ hfin i) (fun i ↦ hvol i ▸ hr i) hε

/-- **Simultaneous convergence of successive Steiner symmetrizations for a triple of sets**:
for any three finite-volume null-measurable sets `A, B, C : Set E`, there exist radii
`rA, rB, rC : ℝ` matching their volumes and a single sequence of unit vectors `e : ℕ → E`
along which the successive Steiner symmetrals of `A`, `B`, and `C` converge simultaneously in
symmetric-difference volume to `Metric.ball 0 rA`, `Metric.ball 0 rB`, and `Metric.ball 0 rC`. -/
public theorem exists_tendsto_volume_iterateSteinerSymmetrization_triple
    {A B C : Set E}
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    (hC : NullMeasurableSet C volume)
    (hAfin : volume A ≠ ∞) (hBfin : volume B ≠ ∞) (hCfin : volume C ≠ ∞) :
    ∃ (rA rB rC : ℝ),
      volume (Metric.ball (0 : E) rA) = volume A ∧
      volume (Metric.ball (0 : E) rB) = volume B ∧
      volume (Metric.ball (0 : E) rC) = volume C ∧
      ∃ (e : ℕ → E) (he : ∀ k, ‖e k‖ = 1),
        Tendsto (fun n ↦ volume (TauCeti.iterateSteinerSymmetrization e he A n ∆
          Metric.ball (0 : E) rA)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ volume (TauCeti.iterateSteinerSymmetrization e he B n ∆
          Metric.ball (0 : E) rB)) atTop (𝓝 0) ∧
        Tendsto (fun n ↦ volume (TauCeti.iterateSteinerSymmetrization e he C n ∆
          Metric.ball (0 : E) rC)) atTop (𝓝 0) := by
  let s : Fin 3 → Set E := ![A, B, C]
  have hs : ∀ i, NullMeasurableSet (s i) volume := fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact hA
    | ⟨1, _⟩ => exact hB
    | ⟨2, _⟩ => exact hC
  have hfin : ∀ i, volume (s i) ≠ ∞ := fun i ↦ by
    match i with
    | ⟨0, _⟩ => exact hAfin
    | ⟨1, _⟩ => exact hBfin
    | ⟨2, _⟩ => exact hCfin
  obtain ⟨r, hr, e, he, hlim⟩ := exists_tendsto_volume_iterateSteinerSymmetrization_fin hs hfin
  exact ⟨r 0, r 1, r 2, hr 0, hr 1, hr 2, e, he, hlim 0, hlim 1, hlim 2⟩

end MeasureTheory
