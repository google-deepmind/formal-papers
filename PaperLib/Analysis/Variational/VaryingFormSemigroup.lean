module

public import PaperLib.Analysis.Variational.ClosedFormSemigroup
public import PaperLib.Analysis.Variational.VaryingMosco

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Semigroups.Generation.Yosida.Basic

/-!
# Equivalence of Mosco, Strong Resolvent, and Strong Semigroup Convergence

This module establishes the Kuwae–Shioya equivalence theorem for closed nonnegative symmetric
quadratic forms on varying real Hilbert spaces (`Variational.HilbertConvergence`): Mosco convergence
of closed quadratic forms, strong resolvent convergence at every `α > 0`, strong resolvent
convergence at a single `α₀ > 0`, and (when form domains are dense) strong convergence of the
associated symmetric contraction semigroups at every `t > 0` are all equivalent, under standard Lean
axioms.

## Main declarations

* `Variational.HilbertConvergence.tendstoStrong_of_tendstoWeak_of_tendsto_norm`,
  `Variational.HilbertConvergence.tendstoStrong_iff_tendstoWeak_and_tendsto_norm`: weak
  convergence plus norm convergence characterizes strong convergence along `HilbertConvergence`,
  without separability assumptions.
* `Variational.HilbertConvergence.TendstoOpStrong.comp`,
  `Variational.HilbertConvergence.TendstoOpStrong.pow`,
  `Variational.HilbertConvergence.TendstoOpStrong.add`,
  `Variational.HilbertConvergence.TendstoOpStrong.smul`,
  `Variational.HilbertConvergence.tendstoOpStrong_of_dense`,
  `Variational.HilbertConvergence.TendstoOpStrong.exp_smul`: algebraic, dense-extension, and
  operator-exponential closure properties of strong operator convergence across varying Hilbert
  spaces.
* `Variational.ClosedQuadraticForm.eval_le_of_forall_yosidaForm_le`: closedness reconstruction
  from uniform bounds on the Yosida approximating forms.
* `Variational.tendstoResolventStrong_of_point`,
  `Variational.tendstoResolventStrong_of_mosco`,
  `Variational.tendstoMoscoForm_of_tendstoResolventStrong`,
  `Variational.tendstoMoscoForm_resolvent_tfae`,
  `Variational.tendstoMoscoForm_iff_tendstoResolventStrong`,
  `Variational.tendstoMoscoForm_iff_exists_tendstoResolventStrong`: equivalence of Mosco
  convergence of closed forms and strong resolvent convergence (all `α > 0` or one `α₀ > 0`)
  under separability of the limit Hilbert space.
* `Variational.tendstoSemigroupStrong_of_tendstoResolventStrong`,
  `Variational.tendstoResolventStrong_of_tendstoSemigroupStrong`,
  `Variational.tendstoResolventStrong_iff_tendstoSemigroupStrong`: varying-space Trotter–Kato
  equivalence between strong resolvent convergence and strong convergence of symmetric contraction
  semigroups via Yosida approximations and Laplace-transform dominated convergence.
* `Variational.tendstoMoscoForm_semigroup_tfae`,
  `Variational.tendstoMoscoForm_iff_tendstoSemigroupStrong`: full four-way Kuwae–Shioya
  equivalence combining Mosco convergence, strong resolvent convergence, and strong semigroup
  convergence.

## References

* Mario Ayala, Nicolas Dirr, Grigorios A. Pavliotis, Johannes Zimmer, *Reversibility, covariance
  and coarse-graining for Langevin dynamics: On the choice of multiplicative noise*,
  arXiv:2511.03347 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace RealInnerProductSpace

universe u v

namespace Variational

/-! ### Strong-weak-norm and strong operator convergence toolkit -/

section HilbertConvergenceToolkit

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]

private theorem exists_core_seq_tendsto (C : HilbertConvergence H Hseq) (x : H) :
    ∃ v : ℕ → C.core, Tendsto (fun k ↦ (v k : H)) atTop (𝓝 x) := by
  have hv_ex : ∀ k : ℕ, ∃ w : C.core, ‖(w : H) - x‖ < 1 / (k + 1 : ℝ) := fun k ↦
    let ⟨y, hy_mem, hy_dist⟩ :=
      Metric.mem_closure_iff.mp (C.dense_core x) (1 / (k + 1 : ℝ)) (by positivity)
    ⟨⟨y, hy_mem⟩, by simpa [dist_eq_norm, norm_sub_rev] using hy_dist⟩
  choose v hv_dist using hv_ex
  refine ⟨v, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
    (Iio_mem_nhds hε)] with k hk
  simpa [dist_eq_norm] using (hv_dist k).trans hk

private theorem tendstoStrong_of_approx {C : HilbertConvergence H Hseq}
    {b : ∀ n, Hseq n} {b₀ : H}
    (hb : ∀ ε : ℝ, 0 < ε → ∃ (a : ∀ n, Hseq n) (a₀ : H),
      C.TendstoStrong a a₀ ∧ ‖a₀ - b₀‖ < ε ∧ ∀ᶠ n in atTop, ‖a n - b n‖ < ε) :
    C.TendstoStrong b b₀ := by
  obtain ⟨v, hv⟩ := exists_core_seq_tendsto C b₀
  rw [C.tendstoStrong_iff_eventually]
  refine ⟨v, hv, fun ε hε ↦ ?_⟩
  have hε6 : 0 < ε / 6 := by positivity
  have hv_ev : ∀ᶠ K in atTop, ‖(v K : H) - b₀‖ < ε / 6 := by
    simpa [dist_eq_norm] using hv.eventually (Metric.ball_mem_nhds b₀ hε6)
  filter_upwards [hv_ev] with K hK
  obtain ⟨a, a₀, ha, ha₀, han⟩ := hb (ε / 6) hε6
  rw [C.tendstoStrong_iff_eventually] at ha
  obtain ⟨z, hz, hza⟩ := ha
  have hz_ev : ∀ᶠ M in atTop, ‖(z M : H) - a₀‖ < ε / 6 := by
    simpa [dist_eq_norm] using hz.eventually (Metric.ball_mem_nhds a₀ hε6)
  obtain ⟨M, hM₁, hM₂⟩ := (hz_ev.and (hza (ε / 6) hε6)).exists
  have hdiff : ∀ᶠ n in atTop, ‖C.embed n (v K - z M)‖ < ‖(v K : H) - (z M : H)‖ + ε / 6 :=
    (C.tendsto_norm_embed (v K - z M)).eventually (Iio_mem_nhds (lt_add_of_pos_right _ hε6))
  filter_upwards [hdiff, hM₂, han] with n hn₁ hn₂ hn₃
  have htri : ‖(v K : H) - (z M : H)‖ ≤
      ‖(v K : H) - b₀‖ + ‖b₀ - a₀‖ + ‖a₀ - (z M : H)‖ := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (v K : H) b₀ (z M : H)
    have h2 := norm_sub_le_norm_sub_add_norm_sub b₀ a₀ (z M : H)
    linarith
  have h1 : ‖(v K : H) - (z M : H)‖ < ε / 2 := by
    rw [norm_sub_rev b₀ a₀, norm_sub_rev a₀ (z M : H)] at htri
    linarith
  have hsplit : C.embed n (v K) - b n =
      C.embed n (v K - z M) + (C.embed n (z M) - a n) + (a n - b n) := by
    rw [map_sub]; abel
  calc
    ‖C.embed n (v K) - b n‖
        ≤ ‖C.embed n (v K - z M)‖ + ‖C.embed n (z M) - a n‖ + ‖a n - b n‖ := by
          rw [hsplit]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ < (‖(v K : H) - (z M : H)‖ + ε / 6) + ε / 6 + ε / 6 :=
        add_lt_add (add_lt_add hn₁ hn₂) hn₃
    _ < (ε / 2 + ε / 6) + ε / 6 + ε / 6 := by linarith
    _ = ε := by ring

/-- Weak convergence together with convergence of norms implies strong convergence along `C`,
without requiring separability of `H`. -/
theorem HilbertConvergence.tendstoStrong_of_tendstoWeak_of_tendsto_norm
    {C : HilbertConvergence H Hseq} {u : ∀ n, Hseq n} {u₀ : H}
    (hu_weak : C.TendstoWeak u u₀)
    (hu_norm : Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖u₀‖)) :
    C.TendstoStrong u u₀ := by
  obtain ⟨v, hv⟩ := exists_core_seq_tendsto C u₀
  rw [C.tendstoStrong_iff_eventually]
  refine ⟨v, hv, fun ε hε ↦ ?_⟩
  have hv_ev : ∀ᶠ M in atTop, ‖(v M : H) - u₀‖ < ε := by
    simpa [dist_eq_norm] using hv.eventually (Metric.ball_mem_nhds u₀ hε)
  filter_upwards [hv_ev] with M hM
  have hsq_lim : Tendsto (fun n ↦ ‖C.embed n (v M) - u n‖ ^ 2) atTop
      (𝓝 (‖(v M : H) - u₀‖ ^ 2)) := by
    have h1 : (fun n ↦ ‖C.embed n (v M) - u n‖ ^ 2) =
        fun n ↦ ‖C.embed n (v M)‖ ^ 2 - 2 * ⟪u n, C.embed n (v M)⟫_ℝ + ‖u n‖ ^ 2 := by
      ext n
      rw [norm_sub_sq_real, real_inner_comm]
    rw [h1, norm_sub_sq_real, real_inner_comm]
    exact (((C.tendsto_norm_embed (v M)).pow 2).sub
      ((hu_weak.tendsto_inner_embed (v M)).const_mul 2)).add (hu_norm.pow 2)
  have hlt : ‖(v M : H) - u₀‖ ^ 2 < ε ^ 2 :=
    sq_lt_sq' (by linarith [norm_nonneg ((v M : H) - u₀), hε]) hM
  filter_upwards [hsq_lim.eventually (Iio_mem_nhds hlt)] with n hn
  exact lt_of_pow_lt_pow_left₀ (2 : ℕ) hε.le hn

/-- Strong convergence along `C` is equivalent to weak convergence together with norm
convergence. -/
theorem HilbertConvergence.tendstoStrong_iff_tendstoWeak_and_tendsto_norm
    (C : HilbertConvergence H Hseq) (u : ∀ n, Hseq n) (u₀ : H) :
    C.TendstoStrong u u₀ ↔
      C.TendstoWeak u u₀ ∧ Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖u₀‖) :=
  ⟨fun hu ↦ ⟨hu.tendstoWeak, hu.tendsto_norm⟩,
   fun ⟨hw, hn⟩ ↦ C.tendstoStrong_of_tendstoWeak_of_tendsto_norm hw hn⟩

/-- Strong operator convergence is closed under operator composition. -/
theorem HilbertConvergence.TendstoOpStrong.comp
    {C : HilbertConvergence H Hseq}
    {A : ∀ n, Hseq n →L[ℝ] Hseq n} {A₀ : H →L[ℝ] H}
    {B : ∀ n, Hseq n →L[ℝ] Hseq n} {B₀ : H →L[ℝ] H}
    (hA : C.TendstoOpStrong A A₀) (hB : C.TendstoOpStrong B B₀) :
    C.TendstoOpStrong (fun n ↦ (A n).comp (B n)) (A₀.comp B₀) := by
  rw [C.tendstoOpStrong_def] at hA hB ⊢
  intro u u₀ hu
  exact hA _ _ (hB u u₀ hu)

/-- Strong operator convergence is closed under natural-number powers. -/
theorem HilbertConvergence.TendstoOpStrong.pow
    {C : HilbertConvergence H Hseq}
    {B : ∀ n, Hseq n →L[ℝ] Hseq n} {B₀ : H →L[ℝ] H}
    (hB : C.TendstoOpStrong B B₀) (k : ℕ) :
    C.TendstoOpStrong (fun n ↦ (B n) ^ k) (B₀ ^ k) := by
  induction k with
  | zero =>
    rw [C.tendstoOpStrong_def]
    intro u u₀ hu
    simpa only [pow_zero, one_apply_eq_self] using hu
  | succ k ih =>
    simpa only [pow_succ', ContinuousLinearMap.mul_def] using hB.comp ih

/-- Strong operator convergence is closed under operator addition. -/
theorem HilbertConvergence.TendstoOpStrong.add
    {C : HilbertConvergence H Hseq}
    {A : ∀ n, Hseq n →L[ℝ] Hseq n} {A₀ : H →L[ℝ] H}
    {B : ∀ n, Hseq n →L[ℝ] Hseq n} {B₀ : H →L[ℝ] H}
    (hA : C.TendstoOpStrong A A₀) (hB : C.TendstoOpStrong B B₀) :
    C.TendstoOpStrong (fun n ↦ A n + B n) (A₀ + B₀) := by
  rw [C.tendstoOpStrong_def] at hA hB ⊢
  intro u u₀ hu
  simpa only [add_apply] using (hA u u₀ hu).add (hB u u₀ hu)

/-- Strong operator convergence is closed under scalar multiplication. -/
theorem HilbertConvergence.TendstoOpStrong.smul
    {C : HilbertConvergence H Hseq}
    {B : ∀ n, Hseq n →L[ℝ] Hseq n} {B₀ : H →L[ℝ] H}
    (c : ℝ) (hB : C.TendstoOpStrong B B₀) :
    C.TendstoOpStrong (fun n ↦ c • B n) (c • B₀) := by
  rw [C.tendstoOpStrong_def] at hB ⊢
  intro u u₀ hu
  simpa only [smul_apply] using (hB u u₀ hu).smul c

private theorem tendstoOpStrong_finset_sum
    {C : HilbertConvergence H Hseq} {ι : Type*} (s : Finset ι)
    {B : ι → ∀ n, Hseq n →L[ℝ] Hseq n} {B₀ : ι → H →L[ℝ] H}
    (hB : ∀ i ∈ s, C.TendstoOpStrong (B i) (B₀ i)) :
    C.TendstoOpStrong (fun n ↦ ∑ i ∈ s, B i n) (∑ i ∈ s, B₀ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [C.tendstoOpStrong_def]
    intro u u₀ _
    simpa only [Finset.sum_empty, zero_apply] using C.tendstoStrong_zero
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hB i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hB j (Finset.mem_insert_of_mem hj))

/-- Uniformly norm-bounded sequences of operators converge strongly everywhere once they map at
least one strongly approximating sequence to `B₀ d` for every `d` in a dense subset `D ⊆ H`. -/
theorem HilbertConvergence.tendstoOpStrong_of_dense
    {C : HilbertConvergence H Hseq}
    {B : ∀ n, Hseq n →L[ℝ] Hseq n} {B₀ : H →L[ℝ] H}
    {M : ℝ} (hB_norm : ∀ n, ‖B n‖ ≤ M)
    {D : Set H} (hD : Dense D)
    (hB_dense : ∀ d ∈ D, ∃ w : ∀ n, Hseq n,
      C.TendstoStrong w d ∧ C.TendstoStrong (fun n ↦ B n (w n)) (B₀ d)) :
    C.TendstoOpStrong B B₀ := by
  rw [C.tendstoOpStrong_def]
  intro u u₀ hu
  have hM₀ : 0 ≤ M := (norm_nonneg (B 0)).trans (hB_norm 0)
  refine tendstoStrong_of_approx fun ε hε ↦ ?_
  let K : ℝ := max ‖B₀‖ M + 1
  have hK_pos : 0 < K := by positivity
  obtain ⟨d, hd_mem, hd_dist⟩ := Metric.mem_closure_iff.mp (hD u₀) (ε / (2 * K)) (by positivity)
  rw [dist_eq_norm, norm_sub_rev] at hd_dist
  obtain ⟨w, hw, hBw⟩ := hB_dense d hd_mem
  refine ⟨fun n ↦ B n (w n), B₀ d, hBw, ?_, ?_⟩
  · calc
      ‖B₀ d - B₀ u₀‖ = ‖B₀ (d - u₀)‖ := by rw [map_sub]
      _ ≤ ‖B₀‖ * ‖d - u₀‖ := B₀.le_opNorm _
      _ ≤ K * ‖d - u₀‖ := by gcongr; dsimp only [K]; linarith [le_max_left ‖B₀‖ M]
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hd_dist hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε
  · have hnorm_diff : Tendsto (fun n ↦ ‖w n - u n‖) atTop (𝓝 ‖d - u₀‖) :=
      (hw.sub hu).tendsto_norm
    filter_upwards [hnorm_diff.eventually (Iio_mem_nhds hd_dist)] with n hn
    calc
      ‖B n (w n) - B n (u n)‖ = ‖B n (w n - u n)‖ := by rw [map_sub]
      _ ≤ ‖B n‖ * ‖w n - u n‖ := (B n).le_opNorm _
      _ ≤ M * ‖w n - u n‖ := mul_le_mul_of_nonneg_right (hB_norm n) (norm_nonneg _)
      _ ≤ K * ‖w n - u n‖ := by gcongr; dsimp only [K]; linarith [le_max_right ‖B₀‖ M]
      _ < K * (ε / (2 * K)) := mul_lt_mul_of_pos_left hn hK_pos
      _ = ε / 2 := by field_simp [hK_pos.ne']
      _ < ε := half_lt_self hε

private theorem norm_pow_le_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] E) {c : ℝ} (hc : 0 ≤ c) (hB : ‖B‖ ≤ c) (k : ℕ) :
    ‖B ^ k‖ ≤ c ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih hB (norm_nonneg _) (pow_nonneg hc _))

private theorem exp_sub_partialSum_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (T : E →L[ℝ] E) {R : ℝ} (hR : 0 ≤ R) (hT : ‖T‖ ≤ R) (K : ℕ) :
    ‖NormedSpace.exp T - ∑ k ∈ Finset.range K, (k.factorial : ℝ)⁻¹ • (T ^ k)‖ ≤
      NormedSpace.exp R - ∑ k ∈ Finset.range K, (k.factorial : ℝ)⁻¹ • R ^ k := by
  let f : ℕ → E →L[ℝ] E := fun k ↦ (k.factorial : ℝ)⁻¹ • (T ^ k)
  let g : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ • R ^ k
  have hf_sum : HasSum f (NormedSpace.exp T) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) T
  have hg_sum : HasSum g (NormedSpace.exp R) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R
  have hle_N : ∀ N : ℕ, K ≤ N →
      ‖∑ k ∈ Finset.range N, f k - ∑ k ∈ Finset.range K, f k‖ ≤
        ∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range K, g k := fun N hKN ↦ by
    rw [← Finset.sum_Ico_eq_sub _ hKN, ← Finset.sum_Ico_eq_sub g hKN]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    dsimp only [f, g]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le_of_norm_le T hR hT k)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have hlimL : Tendsto (fun N ↦ ‖∑ k ∈ Finset.range N, f k - ∑ k ∈ Finset.range K, f k‖)
      atTop (𝓝 ‖NormedSpace.exp T - ∑ k ∈ Finset.range K, f k‖) :=
    (hf_sum.tendsto_sum_nat.sub tendsto_const_nhds).norm
  have hlimR : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, g k - ∑ k ∈ Finset.range K, g k)
      atTop (𝓝 (NormedSpace.exp R - ∑ k ∈ Finset.range K, g k)) :=
    hg_sum.tendsto_sum_nat.sub tendsto_const_nhds
  exact le_of_tendsto_of_tendsto hlimL hlimR (eventually_ge_atTop K |>.mono hle_N)

/-- Strong operator convergence of uniformly norm-bounded operators implies strong operator
convergence of `NormedSpace.exp (s • B n)` for every `s : ℝ`. -/
theorem HilbertConvergence.TendstoOpStrong.exp_smul
    {C : HilbertConvergence H Hseq}
    {B : ∀ n, Hseq n →L[ℝ] Hseq n} {B₀ : H →L[ℝ] H}
    {M : ℝ} (hB_norm : ∀ n, ‖B n‖ ≤ M)
    (hB : C.TendstoOpStrong B B₀) (s : ℝ) :
    C.TendstoOpStrong (fun n ↦ NormedSpace.exp (s • B n)) (NormedSpace.exp (s • B₀)) := by
  rw [C.tendstoOpStrong_def]
  intro u u₀ hu
  obtain ⟨Mu, hMu₀, hMu⟩ := hu.bddAbove_norm
  let R : ℝ := |s| * max M ‖B₀‖
  have hR_nn : 0 ≤ R := by positivity
  have hM_nn : 0 ≤ M := (norm_nonneg (B 0)).trans (hB_norm 0)
  have hsBn_norm : ∀ n, ‖s • B n‖ ≤ R := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hB_norm n).trans (le_max_left M ‖B₀‖)) (abs_nonneg s)
  have hsB₀_norm : ‖s • B₀‖ ≤ R := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_max_right M ‖B₀‖) (abs_nonneg s)
  let g : ℕ → ℝ := fun k ↦ (k.factorial : ℝ)⁻¹ • R ^ k
  have hg_sum : HasSum g (NormedSpace.exp R) := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) R
  have htail_tendsto : Tendsto (fun K ↦ (NormedSpace.exp R - ∑ k ∈ Finset.range K, g k) *
      max Mu ‖u₀‖) atTop (𝓝 0) := by
    have h0 : Tendsto (fun K ↦ NormedSpace.exp R - ∑ k ∈ Finset.range K, g k) atTop (𝓝 0) := by
      simpa only [sub_self] using
        (tendsto_const_nhds (x := NormedSpace.exp R)).sub hg_sum.tendsto_sum_nat
    simpa only [zero_mul] using h0.mul_const (max Mu ‖u₀‖)
  refine tendstoStrong_of_approx fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := (htail_tendsto.eventually (Iio_mem_nhds hε)).exists
  let Pn : ∀ n, Hseq n →L[ℝ] Hseq n :=
    fun n ↦ ∑ k ∈ Finset.range K, (k.factorial : ℝ)⁻¹ • ((s • B n) ^ k)
  let P₀ : H →L[ℝ] H :=
    ∑ k ∈ Finset.range K, (k.factorial : ℝ)⁻¹ • ((s • B₀) ^ k)
  have hP : C.TendstoOpStrong Pn P₀ :=
    tendstoOpStrong_finset_sum (Finset.range K) fun k _ ↦ ((hB.smul s).pow k).smul _
  have hrem₀ := exp_sub_partialSum_norm_le (s • B₀) hR_nn hsB₀_norm K
  have hrem₀_nn : 0 ≤ NormedSpace.exp R - ∑ k ∈ Finset.range K, g k :=
    (norm_nonneg _).trans hrem₀
  refine ⟨fun n ↦ Pn n (u n), P₀ u₀, (C.tendstoOpStrong_def Pn P₀).mp hP u u₀ hu, ?_,
    Filter.Eventually.of_forall fun n ↦ ?_⟩
  · calc
      ‖P₀ u₀ - NormedSpace.exp (s • B₀) u₀‖
          = ‖(NormedSpace.exp (s • B₀) - P₀) u₀‖ := by
            rw [norm_sub_rev, sub_apply]
      _ ≤ ‖NormedSpace.exp (s • B₀) - P₀‖ * ‖u₀‖ := (NormedSpace.exp (s • B₀) - P₀).le_opNorm _
      _ ≤ (NormedSpace.exp R - ∑ k ∈ Finset.range K, g k) * max Mu ‖u₀‖ :=
          mul_le_mul hrem₀ (le_max_right Mu ‖u₀‖) (norm_nonneg _) hrem₀_nn
      _ < ε := hK
  · have hrem_n := exp_sub_partialSum_norm_le (s • B n) hR_nn (hsBn_norm n) K
    calc
      ‖Pn n (u n) - NormedSpace.exp (s • B n) (u n)‖
          = ‖(NormedSpace.exp (s • B n) - Pn n) (u n)‖ := by
            rw [norm_sub_rev, sub_apply]
      _ ≤ ‖NormedSpace.exp (s • B n) - Pn n‖ * ‖u n‖ :=
          (NormedSpace.exp (s • B n) - Pn n).le_opNorm _
      _ ≤ (NormedSpace.exp R - ∑ k ∈ Finset.range K, g k) * max Mu ‖u₀‖ :=
          mul_le_mul hrem_n ((hMu n).trans (le_max_left Mu ‖u₀‖)) (norm_nonneg _) hrem₀_nn
      _ < ε := hK

end HilbertConvergenceToolkit

/-! ### Closed form reconstruction from Yosida approximating forms -/

section YosidaReconstruction

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If the Yosida approximating forms `Q.yosidaForm β hβ u` are uniformly bounded above by `r` for
all `β > 0`, then `u ∈ Q.domain` and `Q.eval u ≤ r`. -/
theorem ClosedQuadraticForm.eval_le_of_forall_yosidaForm_le
    (Q : ClosedQuadraticForm H) {u : H} {r : ℝ}
    (hle : ∀ (β : ℝ) (hβ : 0 < β), Q.yosidaForm β hβ u ≤ r) :
    u ∈ Q.domain ∧ Q.eval u ≤ (r : EReal) := by
  have hyos_add : ∀ (β : ℝ) (hβ : 0 < β), β * ‖u - β • Q.resolvent β hβ u‖ ^ 2 ≤ r := fun β hβ ↦ by
    have heq := Q.yosidaForm_eq_bilinear_add hβ u
    have hnn := Q.nonneg ⟨β • Q.resolvent β hβ u,
      Q.domain.smul_mem β (Q.resolvent_mem_domain hβ u)⟩
    linarith [hle β hβ]
  have hnorm_lim : Tendsto
      (fun n : ℕ ↦ (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u) atTop (𝓝 u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle_n : ∀ n : ℕ, ‖(n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u - u‖ ≤
        Real.sqrt (r * (1 / (n + 1 : ℝ))) := fun n ↦ by
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hsq := hyos_add (n + 1 : ℝ) hn_pos
      exact Real.le_sqrt_of_sq_le <| by
        rw [norm_sub_rev, ← div_eq_mul_one_div, le_div_iff₀ hn_pos, mul_comm]
        exact hsq
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hle_n <| by
      simpa only [mul_zero, Real.sqrt_zero] using
        (tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat).sqrt
  let un : ℕ → Q.domain := fun n ↦
    ⟨(n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u,
      Q.domain.smul_mem _ (Q.resolvent_mem_domain (by positivity) u)⟩
  let yn : ℕ → ℝ := fun n ↦ Q.yosidaForm (n + 1 : ℝ) (by positivity) u
  have hyn_mono : Monotone yn := fun m n hmn ↦
    Q.yosidaForm_mono (by positivity) (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 1) u
  have hyn_bdd : BddAbove (Set.range yn) := ⟨r, by
    rintro _ ⟨n, rfl⟩
    exact hle (n + 1 : ℝ) (by positivity)⟩
  have hcauchy : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      ‖(un m : H) - (un n : H)‖ ^ 2 + Q.bilinear (un m - un n) (un m - un n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ :=
      Metric.cauchySeq_iff.mp (tendsto_atTop_ciSup hyn_mono hyn_bdd).cauchySeq ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hsym_bnd : ∀ {i j : ℕ}, i ≤ j → N ≤ i →
        ‖(un j : H) - (un i : H)‖ ^ 2 + Q.bilinear (un j - un i) (un j - un i) < ε := by
      intro i j hij hiN
      have hi_pos : (0 : ℝ) < i + 1 := by positivity
      have hj_pos : (0 : ℝ) < j + 1 := by positivity
      have hid := Q.yosidaForm_sub_yosidaForm hi_pos hj_pos u
      have hdiff_nn := mul_nonneg
        (sub_nonneg.mpr (by exact_mod_cast Nat.add_le_add_right hij 1 : (i + 1 : ℝ) ≤ j + 1))
        (sq_nonneg ‖u - (j + 1 : ℝ) • Q.resolvent (j + 1 : ℝ) hj_pos u‖)
      have hnorm_le : ‖(un j : H) - (un i : H)‖ ^ 2 ≤
          (i + 1 : ℝ) * ‖(un j : H) - (un i : H)‖ ^ 2 := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)] : (1 : ℝ) ≤ i + 1) (sq_nonneg _)
      have hle_diff : ‖(un j : H) - (un i : H)‖ ^ 2 + Q.bilinear (un j - un i) (un j - un i) ≤
          yn j - yn i := by
        change ‖(un j : H) - (un i : H)‖ ^ 2 + Q.bilinear (un j - un i) (un j - un i) ≤
          Q.yosidaForm (j + 1 : ℝ) hj_pos u - Q.yosidaForm (i + 1 : ℝ) hi_pos u
        linarith
      have hdist : yn j - yn i < ε :=
        (le_abs_self _).trans_lt (by simpa only [Real.dist_eq] using hN j (hiN.trans hij) i hiN)
      exact hle_diff.trans_lt hdist
    rcases le_total n m with hnm | hmn
    · exact hsym_bnd hnm hn
    · rw [norm_sub_rev, show un m - un n = -(un n - un m) by abel]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      exact hsym_bnd hmn hm
  obtain ⟨u₀, hu₀_lim, _⟩ := Q.complete un hcauchy
  have hu_mem : u ∈ Q.domain := (tendsto_nhds_unique hu₀_lim hnorm_lim) ▸ u₀.property
  refine ⟨hu_mem, ?_⟩
  have hterm : ∀ n : ℕ, Q.eval (un n : H) ≤ (r : EReal) := fun n ↦ by
    rw [Q.eval_coe, EReal.coe_le_coe_iff]
    have heq := Q.yosidaForm_eq_bilinear_add (by positivity : (0 : ℝ) < n + 1) u
    have h1 := hle (n + 1 : ℝ) (by positivity)
    have h2 := mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1)
      (sq_nonneg ‖u - (n + 1 : ℝ) • Q.resolvent (n + 1 : ℝ) (by positivity) u‖)
    linarith
  exact (Q.eval_le_liminf hnorm_lim).trans
    ((liminf_le_liminf (Eventually.of_forall hterm)).trans_eq (liminf_const _))

end YosidaReconstruction

/-! ### Equivalence of Mosco convergence and strong resolvent convergence -/

section MoscoResolvent

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]

private theorem resolvent_neumann_identity {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q : ClosedQuadraticForm E)
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (K : ℕ) (x : E) :
    Q.resolvent β hβ x =
      (∑ k ∈ Finset.range K, (γ - β) ^ k • ((Q.resolvent γ hγ) ^ (k + 1))) x +
        (γ - β) ^ K • (((Q.resolvent γ hγ) ^ K) (Q.resolvent β hβ x)) := by
  induction K with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_apply, pow_zero,
      one_smul, one_apply_eq_self, zero_add]
  | succ K ih =>
    have hres_id : Q.resolvent β hβ x =
        Q.resolvent γ hγ x + (γ - β) • Q.resolvent γ hγ (Q.resolvent β hβ x) := by
      have h1 := Q.resolvent_sub_resolvent_apply hβ hγ x
      have hcomm := DFunLike.congr_fun (Q.resolvent_comm hβ hγ) x
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply] at hcomm
      rw [hcomm] at h1
      exact sub_eq_iff_eq_add'.mp h1
    have hsplit : ((Q.resolvent γ hγ) ^ K) (Q.resolvent β hβ x) =
        ((Q.resolvent γ hγ) ^ (K + 1)) x +
          (γ - β) • ((Q.resolvent γ hγ) ^ (K + 1)) (Q.resolvent β hβ x) := by
      conv_lhs => rw [hres_id]
      rw [map_add, map_smul]
      have h1 : ((Q.resolvent γ hγ) ^ K) (Q.resolvent γ hγ x) =
          ((Q.resolvent γ hγ) ^ (K + 1)) x := by
        rw [pow_succ, mul_apply_eq_comp]
      have h2 : ((Q.resolvent γ hγ) ^ K) (Q.resolvent γ hγ (Q.resolvent β hβ x)) =
          ((Q.resolvent γ hγ) ^ (K + 1)) (Q.resolvent β hβ x) := by
        rw [pow_succ, mul_apply_eq_comp]
      rw [h1, h2]
    conv_lhs => rw [ih, hsplit]
    rw [smul_add, smul_smul, ← pow_succ, Finset.sum_range_succ, add_apply, smul_apply]
    abel

private theorem resolvent_neumann_rem_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Q' : ClosedQuadraticForm E)
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (K : ℕ) (x : E) :
    ‖(∑ k ∈ Finset.range K, (γ - β) ^ k • ((Q'.resolvent γ hγ) ^ (k + 1))) x -
        Q'.resolvent β hβ x‖ ≤
      (|γ - β| / γ) ^ K * (β⁻¹ * ‖x‖) := by
  have hid := resolvent_neumann_identity Q' hγ hβ K x
  have hdiff : (∑ k ∈ Finset.range K, (γ - β) ^ k • ((Q'.resolvent γ hγ) ^ (k + 1))) x -
      Q'.resolvent β hβ x =
      -((γ - β) ^ K • (((Q'.resolvent γ hγ) ^ K) (Q'.resolvent β hβ x))) := by
    conv_lhs => rw [hid]
    abel
  rw [hdiff, norm_neg, norm_smul, norm_pow, Real.norm_eq_abs]
  have hpow_norm : ‖(Q'.resolvent γ hγ) ^ K‖ ≤ (γ⁻¹) ^ K :=
    norm_pow_le_of_norm_le (Q'.resolvent γ hγ) (inv_nonneg.mpr hγ.le)
      (Q'.norm_resolvent_le hγ) K
  calc
    |γ - β| ^ K * ‖((Q'.resolvent γ hγ) ^ K) (Q'.resolvent β hβ x)‖
        ≤ |γ - β| ^ K * (‖(Q'.resolvent γ hγ) ^ K‖ * ‖Q'.resolvent β hβ x‖) := by
          gcongr; exact ((Q'.resolvent γ hγ) ^ K).le_opNorm _
    _ ≤ |γ - β| ^ K * ((γ⁻¹) ^ K * (β⁻¹ * ‖x‖)) := by
          gcongr; exact Q'.norm_resolvent_apply_le hβ x
    _ = (|γ - β| / γ) ^ K * (β⁻¹ * ‖x‖) := by
          rw [div_pow, inv_pow]; ring

private theorem tendstoResolventStrong_step
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)} {Q : ClosedQuadraticForm H}
    {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β) (hβγ : β < 2 * γ)
    (hRγ : C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent γ hγ) (Q.resolvent γ hγ)) :
    C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent β hβ) (Q.resolvent β hβ) := by
  rw [C.tendstoOpStrong_def]
  intro u u₀ hu
  obtain ⟨M, hM₀, hM⟩ := hu.bddAbove_norm
  let q : ℝ := |γ - β| / γ
  have hq_nn : 0 ≤ q := div_nonneg (abs_nonneg _) hγ.le
  have hq_lt : q < 1 := (div_lt_one hγ).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hpow_lim : Tendsto (fun K : ℕ ↦ q ^ K * (β⁻¹ * max M ‖u₀‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const (β⁻¹ * max M ‖u₀‖)
  refine tendstoStrong_of_approx fun ε hε ↦ ?_
  obtain ⟨K, hK⟩ := (hpow_lim.eventually (Iio_mem_nhds hε)).exists
  let Sn : ∀ n, Hseq n →L[ℝ] Hseq n := fun n ↦
    ∑ k ∈ Finset.range K, (γ - β) ^ k • (((Qseq n).resolvent γ hγ) ^ (k + 1))
  let S₀ : H →L[ℝ] H :=
    ∑ k ∈ Finset.range K, (γ - β) ^ k • ((Q.resolvent γ hγ) ^ (k + 1))
  have hS : C.TendstoOpStrong Sn S₀ :=
    tendstoOpStrong_finset_sum (Finset.range K) fun k _ ↦ (hRγ.pow (k + 1)).smul _
  refine ⟨fun n ↦ Sn n (u n), S₀ u₀, (C.tendstoOpStrong_def Sn S₀).mp hS u u₀ hu, ?_,
    Filter.Eventually.of_forall fun n ↦ ?_⟩
  · refine (resolvent_neumann_rem_norm_le Q hγ hβ K u₀).trans_lt ?_
    calc
      q ^ K * (β⁻¹ * ‖u₀‖) ≤ q ^ K * (β⁻¹ * max M ‖u₀‖) := by
        gcongr; exact le_max_right M ‖u₀‖
      _ < ε := hK
  · refine (resolvent_neumann_rem_norm_le (Qseq n) hγ hβ K (u n)).trans_lt ?_
    calc
      q ^ K * (β⁻¹ * ‖u n‖) ≤ q ^ K * (β⁻¹ * max M ‖u₀‖) := by
        gcongr; exact (hM n).trans (le_max_left M ‖u₀‖)
      _ < ε := hK

/-- Single-point strong resolvent convergence at any `α₀ > 0` propagates to strong resolvent
convergence at every `α > 0` via iterative resolvent Neumann expansion. -/
theorem tendstoResolventStrong_of_point
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)} {Q : ClosedQuadraticForm H}
    {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hR₀ : C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α₀ hα₀) (Q.resolvent α₀ hα₀))
    (α : ℝ) (hα : 0 < α) :
    C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα) := by
  have hstep : ∀ m : ℕ, ∃ hγ : 0 < ((3 / 2 : ℝ) ^ m * α₀),
      C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent ((3 / 2 : ℝ) ^ m * α₀) hγ)
        (Q.resolvent ((3 / 2 : ℝ) ^ m * α₀) hγ) := by
    intro m
    induction m with
    | zero => simpa only [pow_zero, one_mul] using ⟨hα₀, hR₀⟩
    | succ m ih =>
      obtain ⟨hγ, hRγ⟩ := ih
      have hpos : 0 < (3 / 2 : ℝ) ^ (m + 1) * α₀ := by positivity
      have hmul : (3 / 2 : ℝ) ^ (m + 1) * α₀ < 2 * ((3 / 2 : ℝ) ^ m * α₀) := by
        rw [pow_succ]; linarith
      exact ⟨hpos, tendstoResolventStrong_step hγ hpos hmul hRγ⟩
  have hgt : ∃ m : ℕ, α / 2 < (3 / 2 : ℝ) ^ m * α₀ := by
    have ht : Tendsto (fun m : ℕ ↦ (3 / 2 : ℝ) ^ m * α₀) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).atTop_mul_const hα₀
    exact (ht.eventually (eventually_gt_atTop (α / 2))).exists
  obtain ⟨m, hm⟩ := hgt
  obtain ⟨hγ, hRγ⟩ := hstep m
  exact tendstoResolventStrong_step hγ hα (by linarith) hRγ

private theorem resolvent_mosco_subseq_limit
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)} {Q : ClosedQuadraticForm H}
    (hM : C.TendstoMoscoForm Qseq Q)
    {α : ℝ} (hα : 0 < α) {u : ∀ n, Hseq n} {u₀ w₀ : H}
    (hu : C.TendstoStrong u u₀)
    (hw_weak : C.TendstoWeak (fun n ↦ (Qseq n).resolvent α hα (u n)) w₀) :
    w₀ = Q.resolvent α hα u₀ ∧
      Tendsto (fun n ↦ ‖(Qseq n).resolvent α hα (u n)‖) atTop (𝓝 ‖Q.resolvent α hα u₀‖) := by
  classical
  rw [C.tendstoMoscoForm_def] at hM
  let w : ∀ n, Hseq n := fun n ↦ (Qseq n).resolvent α hα (u n)
  let a : ℕ → ℝ := fun n ↦
    (Qseq n).bilinear ⟨w n, (Qseq n).resolvent_mem_domain hα (u n)⟩
      ⟨w n, (Qseq n).resolvent_mem_domain hα (u n)⟩
  have ha_eval : ∀ n, (Qseq n).eval (w n) = (a n : EReal) := fun n ↦
    (Qseq n).eval_of_mem ((Qseq n).resolvent_mem_domain hα (u n))
  have hvar_data : ∀ (z₀ : H) (hz₀ : z₀ ∈ Q.domain),
      ∃ rhs : ℕ → ℝ,
        Tendsto rhs atTop
          (𝓝 (Q.bilinear ⟨z₀, hz₀⟩ ⟨z₀, hz₀⟩ + α * ‖z₀‖ ^ 2 - 2 * ⟪u₀, z₀⟫_ℝ +
            2 * ⟪u₀, w₀⟫_ℝ)) ∧
        ∀ᶠ n in atTop, a n + α * ‖w n‖ ^ 2 ≤ rhs n := by
    intro z₀ hz₀
    obtain ⟨z, hz, hz_eval⟩ := hM.2 z₀
    have hz_ev : ∀ᶠ n in atTop, z n ∈ (Qseq n).domain := by
      have htop := hz_eval.eventually
        (Iio_mem_nhds (by rw [Q.eval_of_mem hz₀]; exact EReal.coe_lt_top _))
      filter_upwards [htop] with n hn
      exact ((Qseq n).eval_ne_top_iff (z n)).mp hn.ne
    let qz : ℕ → ℝ := fun n ↦
      if hn : z n ∈ (Qseq n).domain then (Qseq n).bilinear ⟨z n, hn⟩ ⟨z n, hn⟩ else 0
    have hbil_lim : Tendsto qz atTop (𝓝 (Q.bilinear ⟨z₀, hz₀⟩ ⟨z₀, hz₀⟩)) := by
      have hev_eq : ∀ᶠ n in atTop, (qz n : EReal) = (Qseq n).eval (z n) := by
        filter_upwards [hz_ev] with n hn
        dsimp only [qz]
        rw [dite_eq_left hn, (Qseq n).eval_of_mem hn]
      have hE : Tendsto (fun n ↦ (qz n : EReal)) atTop
          (𝓝 ((Q.bilinear ⟨z₀, hz₀⟩ ⟨z₀, hz₀⟩ : ℝ) : EReal)) := by
        rw [← Q.eval_of_mem hz₀]
        exact hz_eval.congr' (hev_eq.mono fun _ h ↦ h.symm)
      exact EReal.tendsto_coe.mp hE
    let rhs : ℕ → ℝ := fun n ↦
      qz n + α * ‖z n‖ ^ 2 - 2 * ⟪u n, z n⟫_ℝ + 2 * ⟪u n, w n⟫_ℝ
    refine ⟨rhs, ?_, ?_⟩
    · have huw : Tendsto (fun n ↦ ⟪u n, w n⟫_ℝ) atTop (𝓝 ⟪u₀, w₀⟫_ℝ) := by
        simpa only [real_inner_comm] using (C.tendstoWeak_def _ _).mp hw_weak u u₀ hu
      exact ((hbil_lim.add ((hz.tendsto_norm.pow 2).const_mul α)).sub
        ((hu.tendsto_inner hz).const_mul 2)).add (huw.const_mul 2)
    · filter_upwards [hz_ev] with n hn
      let wn : (Qseq n).domain := ⟨w n, (Qseq n).resolvent_mem_domain hα (u n)⟩
      let zn : (Qseq n).domain := ⟨z n, hn⟩
      have hbil_diff : (Qseq n).bilinear (zn - wn) (zn - wn) =
          (Qseq n).bilinear zn zn - (Qseq n).bilinear wn wn -
            2 * (Qseq n).bilinear wn (zn - wn) := by
        simp only [map_sub, LinearMap.sub_apply]
        rw [(Qseq n).symm zn wn]
        ring
      have hnorm_diff : ‖z n - w n‖ ^ 2 =
          ‖z n‖ ^ 2 - ‖w n‖ ^ 2 - 2 * (⟪w n, z n⟫_ℝ - ‖w n‖ ^ 2) := by
        rw [norm_sub_sq_real, real_inner_comm (z n) (w n)]
        ring
      have hres_eq : (Qseq n).bilinear wn (zn - wn) + α * (⟪w n, z n⟫_ℝ - ‖w n‖ ^ 2) =
          ⟪u n, z n⟫_ℝ - ⟪u n, w n⟫_ℝ := by
        have h0 := (Qseq n).bilinear_resolvent hα (u n) (zn - wn)
        change (Qseq n).bilinear wn (zn - wn) + α * ⟪w n, z n - w n⟫_ℝ = ⟪u n, z n - w n⟫_ℝ at h0
        rwa [inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq] at h0
      have hα_exp : α * (‖z n‖ ^ 2 - ‖w n‖ ^ 2 - 2 * (⟪w n, z n⟫_ℝ - ‖w n‖ ^ 2)) =
          α * ‖z n‖ ^ 2 - α * ‖w n‖ ^ 2 - 2 * (α * (⟪w n, z n⟫_ℝ - ‖w n‖ ^ 2)) := by
        ring
      have hnn : 0 ≤ (Qseq n).bilinear (zn - wn) (zn - wn) + α * ‖z n - w n‖ ^ 2 :=
        add_nonneg ((Qseq n).nonneg _) (mul_nonneg hα.le (sq_nonneg _))
      rw [hbil_diff, hnorm_diff, hα_exp] at hnn
      dsimp only [rhs, qz, a]
      rw [dite_eq_left hn]
      change (Qseq n).bilinear wn wn + α * ‖w n‖ ^ 2 ≤
        (Qseq n).bilinear zn zn + α * ‖z n‖ ^ 2 - 2 * ⟪u n, z n⟫_ℝ + 2 * ⟪u n, w n⟫_ℝ
      linarith
  have hQ_liminf : Q.eval w₀ ≤ liminf (fun n ↦ (a n : EReal)) atTop := by
    simpa only [ha_eval] using hM.1 w w₀ hw_weak
  have hw₀_dom : w₀ ∈ Q.domain := by
    rw [← Q.eval_ne_top_iff]
    intro htop
    obtain ⟨rhs, hrhs_lim, hineq⟩ := hvar_data 0 Q.domain.zero_mem
    let R0 : ℝ := Q.bilinear 0 0 + α * ‖(0 : H)‖ ^ 2 - 2 * ⟪u₀, 0⟫_ℝ + 2 * ⟪u₀, w₀⟫_ℝ
    have hev : ∀ᶠ n in atTop, (a n : EReal) ≤ ((R0 + 1 : ℝ) : EReal) := by
      filter_upwards [hineq, hrhs_lim.eventually (Iio_mem_nhds (lt_add_one R0))] with n hn1 hn2
      rw [EReal.coe_le_coe_iff]
      have hwn_nn : 0 ≤ α * ‖w n‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
      linarith
    have hle_R : liminf (fun n ↦ (a n : EReal)) atTop ≤ ((R0 + 1 : ℝ) : EReal) :=
      (liminf_le_liminf hev).trans_eq (liminf_const _)
    have hbad := (htop ▸ hQ_liminf).trans hle_R
    exact (EReal.coe_lt_top (R0 + 1)).not_ge hbad
  let q₀ : ℝ := Q.bilinear ⟨w₀, hw₀_dom⟩ ⟨w₀, hw₀_dom⟩
  have hnorm_lower : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, α * ‖w₀‖ ^ 2 - δ < α * ‖w n‖ ^ 2 := by
    intro δ hδ
    rcases eq_or_ne w₀ 0 with rfl | hw₀_ne
    · filter_upwards with n
      rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      linarith [mul_nonneg hα.le (sq_nonneg ‖w n‖)]
    · have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
      let η : ℝ := min (‖w₀‖ / 2) (δ / (2 * α * ‖w₀‖ + 1))
      have hη_pos : 0 < η := by positivity
      have hη_lt : η < ‖w₀‖ := (min_le_left _ _).trans_lt (half_lt_self hw₀_pos)
      have hη_mul : 2 * α * ‖w₀‖ * η < δ := by
        calc
          2 * α * ‖w₀‖ * η ≤ 2 * α * ‖w₀‖ * (δ / (2 * α * ‖w₀‖ + 1)) := by
            gcongr; exact min_le_right _ _
          _ < δ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith [mul_pos hδ (by positivity : 0 < (1 : ℝ))]
      have hlim_norm : ((‖w₀‖ - η : ℝ) : EReal) < liminf (fun n ↦ ((‖w n‖ : ℝ) : EReal)) atTop :=
        (EReal.coe_lt_coe_iff.mpr (sub_lt_self ‖w₀‖ hη_pos)).trans_le hw_weak.norm_le_liminf
      filter_upwards [eventually_lt_of_lt_liminf hlim_norm] with n hn
      have hn' : ‖w₀‖ - η < ‖w n‖ := EReal.coe_lt_coe_iff.mp hn
      have hsq : (‖w₀‖ - η) ^ 2 < ‖w n‖ ^ 2 := sq_lt_sq' (by linarith) hn'
      have hlower : α * ‖w₀‖ ^ 2 - δ < α * (‖w₀‖ - η) ^ 2 := by
        nlinarith [sq_nonneg η]
      exact hlower.trans (mul_lt_mul_of_pos_left hsq hα)
  have hvar_ineq : ∀ (z₀ : H) (hz₀ : z₀ ∈ Q.domain),
      q₀ + α * ‖w₀‖ ^ 2 - 2 * ⟪u₀, w₀⟫_ℝ ≤
        Q.bilinear ⟨z₀, hz₀⟩ ⟨z₀, hz₀⟩ + α * ‖z₀‖ ^ 2 - 2 * ⟪u₀, z₀⟫_ℝ := by
    intro z₀ hz₀
    obtain ⟨rhs, hrhs_lim, hineq⟩ := hvar_data z₀ hz₀
    let R : ℝ := Q.bilinear ⟨z₀, hz₀⟩ ⟨z₀, hz₀⟩ + α * ‖z₀‖ ^ 2 - 2 * ⟪u₀, z₀⟫_ℝ + 2 * ⟪u₀, w₀⟫_ℝ
    suffices hle : q₀ + α * ‖w₀‖ ^ 2 ≤ R by linarith
    by_contra! hlt
    let δ : ℝ := (q₀ + α * ‖w₀‖ ^ 2 - R) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    have ha_ev : ∀ᶠ n in atTop, q₀ - δ < a n := by
      have hlt_lim : ((q₀ - δ : ℝ) : EReal) < liminf (fun n ↦ (a n : EReal)) atTop := by
        refine (EReal.coe_lt_coe_iff.mpr (sub_lt_self q₀ hδ)).trans_le ?_
        simpa only [Q.eval_of_mem hw₀_dom] using hQ_liminf
      filter_upwards [eventually_lt_of_lt_liminf hlt_lim] with n hn
      exact EReal.coe_lt_coe_iff.mp hn
    have hrhs_ev : ∀ᶠ n in atTop, rhs n < R + δ :=
      hrhs_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right R hδ))
    obtain ⟨n, hn₁, hn₂, hn₃, hn₄⟩ :=
      (hineq.and (ha_ev.and ((hnorm_lower δ hδ).and hrhs_ev))).exists
    dsimp only [δ] at hn₂ hn₃ hn₄
    linarith
  have hw₀_eq : w₀ = Q.resolvent α hα u₀ := by
    refine (Q.eq_resolvent_of_forall hα hw₀_dom fun v ↦ ?_).symm
    let A : ℝ := Q.bilinear v v + α * ‖(v : H)‖ ^ 2
    let B : ℝ := Q.bilinear ⟨w₀, hw₀_dom⟩ v + α * ⟪w₀, (v : H)⟫_ℝ - ⟪u₀, (v : H)⟫_ℝ
    have hA_nn : 0 ≤ A := add_nonneg (Q.nonneg v) (mul_nonneg hα.le (sq_nonneg _))
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B := fun t ↦ by
      have hz_mem : w₀ + t • (v : H) ∈ Q.domain :=
        Q.domain.add_mem hw₀_dom (Q.domain.smul_mem t v.property)
      have hv_ineq := hvar_ineq (w₀ + t • (v : H)) hz_mem
      have hsub_eq : (⟨w₀ + t • (v : H), hz_mem⟩ : Q.domain) = ⟨w₀, hw₀_dom⟩ + t • v :=
        Subtype.ext rfl
      rw [hsub_eq] at hv_ineq
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        inner_add_right] at hv_ineq
      rw [Q.symm v ⟨w₀, hw₀_dom⟩] at hv_ineq
      dsimp only [q₀, A, B] at hv_ineq ⊢
      linarith
    have hB0 : B = 0 := by
      by_contra hBne
      have hbad := hquad (-B / (A + 1))
      have hcalc : (-B / (A + 1)) ^ 2 * A + 2 * (-B / (A + 1)) * B =
          -(B ^ 2 * (A + 2)) / (A + 1) ^ 2 := by
        field_simp [show A + 1 ≠ 0 by linarith]
        ring
      rw [hcalc] at hbad
      have hneg : -(B ^ 2 * (A + 2)) / (A + 1) ^ 2 < 0 :=
        div_neg_of_neg_of_pos (neg_lt_zero.mpr (mul_pos (sq_pos_of_ne_zero hBne) (by linarith)))
          (sq_pos_of_pos (by linarith))
      linarith
    dsimp only [B] at hB0
    linarith
  refine ⟨hw₀_eq, ?_⟩
  rw [← hw₀_eq]
  obtain ⟨rhs, hrhs_lim, hineq⟩ := hvar_data w₀ hw₀_dom
  have hlim_rhs_eq : Q.bilinear ⟨w₀, hw₀_dom⟩ ⟨w₀, hw₀_dom⟩ + α * ‖w₀‖ ^ 2 -
      2 * ⟪u₀, w₀⟫_ℝ + 2 * ⟪u₀, w₀⟫_ℝ = q₀ + α * ‖w₀‖ ^ 2 := by
    dsimp only [q₀]; ring
  rw [hlim_rhs_eq] at hrhs_lim
  have hnorm_sq_lim : Tendsto (fun n ↦ ‖w n‖ ^ 2) atTop (𝓝 (‖w₀‖ ^ 2)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := (α * ε) / 3
    have hδ : 0 < δ := by positivity
    have ha_ev : ∀ᶠ n in atTop, q₀ - δ < a n := by
      have hlt_lim : ((q₀ - δ : ℝ) : EReal) < liminf (fun n ↦ (a n : EReal)) atTop := by
        refine (EReal.coe_lt_coe_iff.mpr (sub_lt_self q₀ hδ)).trans_le ?_
        simpa only [Q.eval_of_mem hw₀_dom] using hQ_liminf
      filter_upwards [eventually_lt_of_lt_liminf hlt_lim] with n hn
      exact EReal.coe_lt_coe_iff.mp hn
    have hrhs_ev : ∀ᶠ n in atTop, rhs n < q₀ + α * ‖w₀‖ ^ 2 + δ :=
      hrhs_lim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ))
    filter_upwards [hineq, ha_ev, hrhs_ev, hnorm_lower (α * ε) (mul_pos hα hε)] with
        n hn₁ hn₂ hn₃ hn₄
    have hupper : α * ‖w n‖ ^ 2 < α * ‖w₀‖ ^ 2 + α * ε := by
      dsimp only [δ] at hn₂ hn₃
      linarith
    have hlt_up : ‖w n‖ ^ 2 < ‖w₀‖ ^ 2 + ε := by
      nlinarith
    have hlt_dn : ‖w₀‖ ^ 2 - ε < ‖w n‖ ^ 2 := by
      nlinarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  simpa only [Real.sqrt_sq (norm_nonneg _)] using hnorm_sq_lim.sqrt

/-- Under separability of `H`, Mosco convergence of closed quadratic forms implies strong
resolvent convergence at every `α > 0`. -/
theorem tendstoResolventStrong_of_mosco
    [TopologicalSpace.SeparableSpace H]
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)} {Q : ClosedQuadraticForm H}
    (hM : C.TendstoMoscoForm Qseq Q)
    (α : ℝ) (hα : 0 < α) :
    C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα) := by
  rw [C.tendstoOpStrong_def]
  intro u u₀ hu
  obtain ⟨M, -, hM_u⟩ := hu.bddAbove_norm
  let w : ∀ n, Hseq n := fun n ↦ (Qseq n).resolvent α hα (u n)
  let w₀ : H := Q.resolvent α hα u₀
  obtain ⟨v, hv⟩ := exists_core_seq_tendsto C w₀
  rw [C.tendstoStrong_iff_eventually]
  refine ⟨v, hv, fun ε hε ↦ ?_⟩
  have hv_ev : ∀ᶠ K in atTop, ‖(v K : H) - w₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using hv.eventually (Metric.ball_mem_nhds w₀ (half_pos hε))
  filter_upwards [hv_ev] with K hK
  have hK_lim : Tendsto (fun n ↦ ‖C.embed n (v K) - w n‖) atTop (𝓝 ‖(v K : H) - w₀‖) := by
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨ψ, hψ, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
    let χ : ℕ → ℕ := ns ∘ ψ
    have hχ : StrictMono χ := hnsψ
    have hbdd_sub : ∃ B : ℝ, ∀ k, ‖w (χ k)‖ ≤ B :=
      ⟨α⁻¹ * M, fun k ↦ ((Qseq (χ k)).norm_resolvent_apply_le hα (u (χ k))).trans
        (mul_le_mul_of_nonneg_left (hM_u (χ k)) (inv_nonneg.mpr hα.le))⟩
    obtain ⟨φ, hφ, w_lim, hw_weak⟩ := (C.subseq hχ).exists_subseq_tendstoWeak hbdd_sub
    let C' := (C.subseq hχ).subseq hφ
    let Q' : ∀ j, ClosedQuadraticForm (Hseq (χ (φ j))) := fun j ↦ Qseq (χ (φ j))
    let u' : ∀ j, Hseq (χ (φ j)) := fun j ↦ u (χ (φ j))
    have hM' : C'.TendstoMoscoForm Q' Q := (hM.subseq hχ).subseq hφ
    have hu' : C'.TendstoStrong u' u₀ := (hu.subseq hχ).subseq hφ
    obtain ⟨hw_eq, hw_norm⟩ := resolvent_mosco_subseq_limit hM' hα hu' hw_weak
    rw [hw_eq] at hw_weak
    have hw'_strong : C'.TendstoStrong (fun j ↦ w (χ (φ j))) w₀ :=
      C'.tendstoStrong_of_tendstoWeak_of_tendsto_norm hw_weak hw_norm
    have hsub_strong : C'.TendstoStrong (fun j ↦ C'.embed j (v K) - w (χ (φ j)))
        ((v K : H) - w₀) := (C'.tendstoStrong_embed (v K)).sub hw'_strong
    refine ⟨fun j ↦ ψ (φ j), ?_⟩
    have hnorm := hsub_strong.tendsto_norm
    simp only [C', χ, Function.comp_apply] at hnorm
    exact hnorm
  filter_upwards [hK_lim.eventually (Iio_mem_nhds (hK.trans (half_lt_self hε)))] with n hn
  exact hn

/-- Strong resolvent convergence at every `α > 0` implies Mosco convergence of closed quadratic
forms. -/
theorem tendstoMoscoForm_of_tendstoResolventStrong
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)} {Q : ClosedQuadraticForm H}
    (hR : ∀ (α : ℝ) (hα : 0 < α),
      C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα)) :
    C.TendstoMoscoForm Qseq Q := by
  rw [C.tendstoMoscoForm_def]
  have hMoscoI : ∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoWeak u u₀ →
      Q.eval u₀ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop := by
    intro u u₀ hu
    have hnonneg : (0 : EReal) ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop :=
      le_liminf_of_le (h := Filter.Eventually.of_forall fun n ↦ (Qseq n).eval_nonneg (u n))
    cases hL : liminf (fun n ↦ (Qseq n).eval (u n)) atTop with
    | bot =>
      rw [hL] at hnonneg
      exact absurd hnonneg (not_le_of_gt EReal.bot_lt_zero)
    | top => exact le_top
    | coe r =>
      suffices hforall : ∀ (β : ℝ) (hβ : 0 < β), Q.yosidaForm β hβ u₀ ≤ r by
        exact (Q.eval_le_of_forall_yosidaForm_le hforall).2
      intro β hβ
      obtain ⟨v, hv⟩ := C.exists_tendstoStrong u₀
      have hRv : C.TendstoStrong (fun n ↦ (Qseq n).resolvent β hβ (v n)) (Q.resolvent β hβ u₀) :=
        (C.tendstoOpStrong_def _ _).mp (hR β hβ) v u₀ hv
      have hdiff : C.TendstoStrong (fun n ↦ v n - β • (Qseq n).resolvent β hβ (v n))
          (u₀ - β • Q.resolvent β hβ u₀) := hv.sub (hRv.smul β)
      let b1 : ℕ → ℝ := fun n ↦
        β * ⟪u n, v n - β • (Qseq n).resolvent β hβ (v n)⟫_ℝ
      let b2 : ℕ → ℝ := fun n ↦ (Qseq n).yosidaForm β hβ (v n)
      have hb1_lim : Tendsto b1 atTop (𝓝 (Q.yosidaForm β hβ u₀)) := by
        rw [Q.yosidaForm_def, real_inner_comm]
        exact ((C.tendstoWeak_def _ _).mp hu _ _ hdiff).const_mul β
      have hb2_lim : Tendsto b2 atTop (𝓝 (Q.yosidaForm β hβ u₀)) := by
        simp only [b2, ClosedQuadraticForm.yosidaForm_def]
        exact (hdiff.tendsto_inner hv).const_mul β
      have hlower : ∀ n, ((2 * b1 n - b2 n : ℝ) : EReal) ≤ (Qseq n).eval (u n) := by
        intro n
        let Rn := (Qseq n).resolvent β hβ
        have hsym : ⟪Rn (u n), v n⟫_ℝ = ⟪u n, Rn (v n)⟫_ℝ := (Qseq n).inner_resolvent hβ (u n) (v n)
        have hbil : (Qseq n).yosidaForm β hβ (u n - v n) =
            (Qseq n).yosidaForm β hβ (u n) - 2 * b1 n + b2 n := by
          dsimp only [b1, b2]
          simp only [ClosedQuadraticForm.yosidaForm_def, map_sub, smul_sub]
          rw [show (u n - v n) - (β • Rn (u n) - β • Rn (v n)) =
            (u n - β • Rn (u n)) - (v n - β • Rn (v n)) by abel]
          simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
          dsimp only [Rn] at hsym
          rw [hsym, real_inner_comm (v n) (u n), real_inner_comm (Rn (v n)) (u n)]
          ring
        have hle_yos : 2 * b1 n - b2 n ≤ (Qseq n).yosidaForm β hβ (u n) := by
          linarith [(Qseq n).yosidaForm_nonneg hβ (u n - v n)]
        by_cases hun : u n ∈ (Qseq n).domain
        · rw [(Qseq n).eval_of_mem hun, EReal.coe_le_coe_iff]
          exact hle_yos.trans ((Qseq n).yosidaForm_le_bilinear_of_mem hβ hun)
        · rw [(Qseq n).eval_of_not_mem hun]; exact le_top
      have hlim_lhs : Tendsto (fun n ↦ ((2 * b1 n - b2 n : ℝ) : EReal)) atTop
          (𝓝 ((Q.yosidaForm β hβ u₀ : ℝ) : EReal)) := by
        rw [EReal.tendsto_coe]
        simpa only [two_mul, add_sub_cancel_right] using (hb1_lim.const_mul 2).sub hb2_lim
      have hle_E : ((Q.yosidaForm β hβ u₀ : ℝ) : EReal) ≤ (r : EReal) := by
        rw [← hL, ← hlim_lhs.liminf_eq]
        exact liminf_le_liminf (Eventually.of_forall hlower)
      exact EReal.coe_le_coe_iff.mp hle_E
  refine ⟨hMoscoI, fun u₀ ↦ ?_⟩
  by_cases hu₀ : u₀ ∈ Q.domain
  · obtain ⟨v, hv⟩ := C.exists_tendstoStrong u₀
    let β : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)
    have hβ : ∀ k, 0 < β k := fun k ↦ by positivity
    let z : ∀ n, ℕ → Hseq n := fun n k ↦ β k • (Qseq n).resolvent (β k) (hβ k) (v n)
    let z₀ : ℕ → H := fun k ↦ β k • Q.resolvent (β k) (hβ k) u₀
    have hz₀_tendsto : Tendsto z₀ atTop (𝓝 u₀) := Q.tendsto_smul_resolvent_of_mem hu₀
    have hz_strong : ∀ k, C.TendstoStrong (fun n ↦ z n k) (z₀ k) := fun k ↦
      ((C.tendstoOpStrong_def _ _).mp (hR (β k) (hβ k)) v u₀ hv).smul (β k)
    let q : ℕ → ℕ → ℝ := fun n k ↦ β k * ⟪v n - z n k, z n k⟫_ℝ
    let q₀ : ℕ → ℝ := fun k ↦ β k * ⟪u₀ - z₀ k, z₀ k⟫_ℝ
    have hq_val : ∀ n k,
        (Qseq n).eval (z n k) = (q n k : EReal) := fun n k ↦ by
      have hmem : z n k ∈ (Qseq n).domain :=
        (Qseq n).domain.smul_mem (β k) ((Qseq n).resolvent_mem_domain (hβ k) (v n))
      rw [(Qseq n).eval_of_mem hmem]
      congr 1
      have heq1 := (Qseq n).yosidaForm_eq_bilinear_add (hβ k) (v n)
      have heq2 : (Qseq n).yosidaForm (β k) (hβ k) (v n) = β k * ⟪v n - z n k, v n⟫_ℝ :=
        (Qseq n).yosidaForm_def (β k) (hβ k) (v n)
      have hinner : β k * ⟪v n - z n k, v n⟫_ℝ - β k * ‖v n - z n k‖ ^ 2 = q n k := by
        dsimp only [q]
        rw [← real_inner_self_eq_norm_sq, ← mul_sub, ← inner_sub_right, sub_sub_cancel]
      change (Qseq n).bilinear ⟨z n k, hmem⟩ ⟨z n k, hmem⟩ = q n k
      linarith
    have hq₀_val : ∀ k, Q.eval (z₀ k) = (q₀ k : EReal) := fun k ↦ by
      have hmem : z₀ k ∈ Q.domain :=
        Q.domain.smul_mem (β k) (Q.resolvent_mem_domain (hβ k) u₀)
      rw [Q.eval_of_mem hmem]
      congr 1
      have heq1 := Q.yosidaForm_eq_bilinear_add (hβ k) u₀
      have heq2 : Q.yosidaForm (β k) (hβ k) u₀ = β k * ⟪u₀ - z₀ k, u₀⟫_ℝ :=
        Q.yosidaForm_def (β k) (hβ k) u₀
      have hinner : β k * ⟪u₀ - z₀ k, u₀⟫_ℝ - β k * ‖u₀ - z₀ k‖ ^ 2 = q₀ k := by
        dsimp only [q₀]
        rw [← real_inner_self_eq_norm_sq, ← mul_sub, ← inner_sub_right, sub_sub_cancel]
      change Q.bilinear ⟨z₀ k, hmem⟩ ⟨z₀ k, hmem⟩ = q₀ k
      linarith
    have hq_lim : ∀ k, Tendsto (fun n ↦ q n k) atTop (𝓝 (q₀ k)) := fun k ↦
      ((hv.sub (hz_strong k)).tendsto_inner (hz_strong k)).const_mul (β k)
    have hq₀_le : ∀ k, q₀ k ≤ Q.bilinear ⟨u₀, hu₀⟩ ⟨u₀, hu₀⟩ := fun k ↦ by
      have h1 : q₀ k ≤ Q.yosidaForm (β k) (hβ k) u₀ := by
        have heq1 := Q.yosidaForm_eq_bilinear_add (hβ k) u₀
        have heq2 : Q.yosidaForm (β k) (hβ k) u₀ = β k * ⟪u₀ - z₀ k, u₀⟫_ℝ :=
          Q.yosidaForm_def (β k) (hβ k) u₀
        have hinner : β k * ⟪u₀ - z₀ k, u₀⟫_ℝ - β k * ‖u₀ - z₀ k‖ ^ 2 = q₀ k := by
          dsimp only [q₀]
          rw [← real_inner_self_eq_norm_sq, ← mul_sub, ← inner_sub_right, sub_sub_cancel]
        linarith [mul_nonneg (hβ k).le (sq_nonneg ‖u₀ - z₀ k‖)]
      exact h1.trans (Q.yosidaForm_le_bilinear_of_mem (hβ k) hu₀)
    have hq₀_lim : Tendsto q₀ atTop (𝓝 (Q.bilinear ⟨u₀, hu₀⟩ ⟨u₀, hu₀⟩)) := by
      rw [← EReal.tendsto_coe]
      have hlow : ((Q.bilinear ⟨u₀, hu₀⟩ ⟨u₀, hu₀⟩ : ℝ) : EReal) ≤
          liminf (fun k ↦ (q₀ k : EReal)) atTop := by
        simpa only [Q.eval_of_mem hu₀, hq₀_val] using Q.eval_le_liminf hz₀_tendsto
      have hup : limsup (fun k ↦ (q₀ k : EReal)) atTop ≤
          ((Q.bilinear ⟨u₀, hu₀⟩ ⟨u₀, hu₀⟩ : ℝ) : EReal) :=
        (limsup_le_limsup (Eventually.of_forall fun k ↦
          EReal.coe_le_coe_iff.mpr (hq₀_le k))).trans_eq (limsup_const _)
      exact tendsto_of_le_liminf_of_limsup_le hlow hup
    obtain ⟨w, hw⟩ := C.exists_tendstoStrong u₀
    have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
        ‖z n k - w n‖ ≤ ‖z₀ k - u₀‖ + 1 / (k + 1 : ℝ) ∧ |q n k - q₀ k| ≤ 1 / (k + 1 : ℝ) := by
      intro k
      have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have h1 : ∀ᶠ n in atTop, ‖z n k - w n‖ ≤ ‖z₀ k - u₀‖ + 1 / (k + 1 : ℝ) := by
        filter_upwards [((hz_strong k).sub hw).tendsto_norm.eventually
          (Iio_mem_nhds (lt_add_of_pos_right _ hpos))] with n hn
        exact hn.le
      have h2 : ∀ᶠ n in atTop, |q n k - q₀ k| ≤ 1 / (k + 1 : ℝ) := by
        filter_upwards [(hq_lim k).eventually (Metric.ball_mem_nhds (q₀ k) hpos)] with n hn
        simpa [Real.dist_eq] using hn.le
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and h2)
      exact ⟨N, fun n hn ↦ hN n hn⟩
    choose N₀ hN₀ using hstep
    let N : ℕ → ℕ := Nat.rec 0 fun k prev ↦ max (prev + 1) (N₀ (k + 1))
    have hN_zero : N 0 = 0 := rfl
    have hN_strict : StrictMono N :=
      strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
    have hN_ge : ∀ k, 1 ≤ k → N₀ k ≤ N k := by
      rintro (_ | k) hk
      · omega
      · exact le_max_right _ _
    have hex : ∀ n : ℕ, ∃ k : ℕ, n < N (k + 1) := fun n ↦ ⟨n, hN_strict.id_le (n + 1)⟩
    let m : ℕ → ℕ := fun n ↦ Nat.find (hex n)
    have hm_lt : ∀ n, n < N (m n + 1) := fun n ↦ Nat.find_spec (hex n)
    have hm_le : ∀ n, N (m n) ≤ n := by
      intro n
      rcases eq_or_ne (m n) 0 with h0 | hne
      · simp [h0, hN_zero]
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hlt : k < m n := hk ▸ Nat.lt_succ_self k
        exact hk ▸ Nat.le_of_not_lt (Nat.find_min (hex n) hlt)
    have hm_tendsto : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro K
      refine ⟨N K, fun n hn ↦ ?_⟩
      by_contra hlt
      exact absurd (hm_lt n) (not_lt.mpr ((hN_strict.monotone (Nat.succ_le_of_lt
        (Nat.lt_of_not_ge hlt))).trans hn))
    have hdiff_zero : Tendsto (fun n ↦ ‖z n (m n) - w n‖) atTop (𝓝 0) := by
      have hbound : ∀ᶠ n in atTop, ‖z n (m n) - w n‖ ≤
          ‖z₀ (m n) - u₀‖ + 1 / (m n + 1 : ℝ) := by
        filter_upwards [hm_tendsto.eventually (eventually_ge_atTop 1)] with n hm1
        exact (hN₀ (m n) n ((hN_ge (m n) hm1).trans (hm_le n))).1
      have hrhs_zero : Tendsto (fun n ↦ ‖z₀ (m n) - u₀‖ + 1 / (m n + 1 : ℝ)) atTop (𝓝 0) := by
        have ha := (tendsto_iff_norm_sub_tendsto_zero.mp hz₀_tendsto).comp hm_tendsto
        have hb := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hm_tendsto
        simpa only [add_zero, Function.comp_apply] using ha.add hb
      exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hrhs_zero
    have hdiag_strong : C.TendstoStrong (fun n ↦ z n (m n)) u₀ :=
      tendstoStrong_of_approx fun ε hε ↦
        ⟨w, u₀, hw, by simpa using hε, by
          filter_upwards [hdiff_zero.eventually (Iio_mem_nhds hε)] with n hn
          rwa [norm_sub_rev]⟩
    have hdiag_eval : Tendsto (fun n ↦ (Qseq n).eval (z n (m n))) atTop (𝓝 (Q.eval u₀)) := by
      simp_rw [hq_val, Q.eval_of_mem hu₀, EReal.tendsto_coe]
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hq₀_ev : ∀ᶠ k in atTop, |q₀ k - Q.bilinear ⟨u₀, hu₀⟩ ⟨u₀, hu₀⟩| < ε / 2 := by
        simpa [Real.dist_eq] using
          hq₀_lim.eventually (Metric.ball_mem_nhds _ (half_pos hε))
      have hinv_ev : ∀ᶠ k : ℕ in atTop, 1 / (k + 1 : ℝ) < ε / 2 :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds (half_pos hε))
      filter_upwards [hm_tendsto.eventually ((eventually_ge_atTop 1).and
        (hq₀_ev.and hinv_ev))] with n ⟨hm1, hq₀_n, hinv_n⟩
      have hq_n := (hN₀ (m n) n ((hN_ge (m n) hm1).trans (hm_le n))).2
      rw [Real.dist_eq]
      have htri := abs_sub_le (q n (m n)) (q₀ (m n)) (Q.bilinear ⟨u₀, hu₀⟩ ⟨u₀, hu₀⟩)
      linarith
    exact ⟨fun n ↦ z n (m n), hdiag_strong, hdiag_eval⟩
  · obtain ⟨u, hu⟩ := C.exists_tendstoStrong u₀
    have hliminf : ⊤ ≤ liminf (fun n ↦ (Qseq n).eval (u n)) atTop := by
      simpa only [Q.eval_of_not_mem hu₀] using hMoscoI u u₀ hu.tendstoWeak
    exact ⟨u, hu, by
      rw [Q.eval_of_not_mem hu₀]
      exact tendsto_of_le_liminf_of_limsup_le hliminf le_top⟩

/-- **Three-way equivalence of Mosco convergence and strong resolvent convergence**
(Kuwae–Shioya): for closed forms on varying Hilbert spaces with `H` separable, Mosco convergence,
strong resolvent convergence at every `α > 0`, and strong resolvent convergence at a single
`α₀ > 0` are equivalent. -/
theorem tendstoMoscoForm_resolvent_tfae
    [TopologicalSpace.SeparableSpace H]
    (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n)) (Q : ClosedQuadraticForm H) :
    List.TFAE
      [C.TendstoMoscoForm Qseq Q,
       ∀ (α : ℝ) (hα : 0 < α),
         C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα),
       ∃ (α₀ : ℝ) (hα₀ : 0 < α₀),
         C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α₀ hα₀) (Q.resolvent α₀ hα₀)] := by
  tfae_have 1 → 2 := fun hM α hα ↦ tendstoResolventStrong_of_mosco hM α hα
  tfae_have 2 → 3 := fun hR ↦ ⟨1, zero_lt_one, hR 1 zero_lt_one⟩
  tfae_have 3 → 2 := by
    rintro ⟨α₀, hα₀, hR₀⟩ α hα
    exact tendstoResolventStrong_of_point hα₀ hR₀ α hα
  tfae_have 2 → 1 := fun hR ↦ tendstoMoscoForm_of_tendstoResolventStrong hR
  tfae_finish

/-- Mosco convergence of closed quadratic forms is equivalent to strong resolvent convergence for
all `α > 0`. -/
theorem tendstoMoscoForm_iff_tendstoResolventStrong
    [TopologicalSpace.SeparableSpace H]
    (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n)) (Q : ClosedQuadraticForm H) :
    C.TendstoMoscoForm Qseq Q ↔
      ∀ (α : ℝ) (hα : 0 < α),
        C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα) :=
  (tendstoMoscoForm_resolvent_tfae C Qseq Q).out 1 2

/-- Mosco convergence of closed quadratic forms is equivalent to strong resolvent convergence at a
single `α₀ > 0`. -/
theorem tendstoMoscoForm_iff_exists_tendstoResolventStrong
    [TopologicalSpace.SeparableSpace H]
    (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n)) (Q : ClosedQuadraticForm H) :
    C.TendstoMoscoForm Qseq Q ↔
      ∃ (α₀ : ℝ) (hα₀ : 0 < α₀),
        C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α₀ hα₀) (Q.resolvent α₀ hα₀) :=
  (tendstoMoscoForm_resolvent_tfae C Qseq Q).out 1 3

end MoscoResolvent

/-! ### Equivalence of strong resolvent and strong semigroup convergence -/

section ResolventSemigroup

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]

private theorem exp_yosidaApproximation_eq_smul_exp_resolvent
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Q : ClosedQuadraticForm E) (hdense : Dense (Q.domain : Set E))
    {μ : ℝ} (hμ : 0 < μ) (t : ℝ) :
    NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ) =
      Real.exp (-(t * μ)) • NormedSpace.exp ((t * μ ^ 2) • Q.resolvent μ hμ) := by
  rw [TauCeti.Semigroups.exp_yosidaApproximation, NormedSpace.exp_real_smul_one,
    Q.generator_resolvent_eq hdense hμ, smul_mul_assoc, one_mul]

/-- Strong resolvent convergence for all `α > 0` implies strong convergence of the associated
symmetric contraction semigroups for every `t ≥ 0`, without separability assumptions. -/
theorem tendstoSemigroupStrong_of_tendstoResolventStrong
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)}
    (hdense_seq : ∀ n, Dense ((Qseq n).domain : Set (Hseq n)))
    {Q : ClosedQuadraticForm H} (hdense : Dense (Q.domain : Set H))
    (hR : ∀ (α : ℝ) (hα : 0 < α),
      C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα))
    (t : ℝ) (ht : 0 ≤ t) :
    C.TendstoOpStrong
      (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op t)
      ((Q.semigroup hdense).op t) := by
  refine C.tendstoOpStrong_of_dense
    (M := 1) (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).opNorm_le_one ht)
    (Q.denseRange_resolvent_sq hdense) ?_
  rintro _ ⟨y, rfl⟩
  obtain ⟨yn, hyn⟩ := C.exists_tendstoStrong y
  obtain ⟨My, hMy₀, hMy⟩ := hyn.bddAbove_norm
  let w : ∀ n, Hseq n := fun n ↦
    (Qseq n).resolvent 1 zero_lt_one ((Qseq n).resolvent 1 zero_lt_one (yn n))
  let d : H := ((Q.resolvent 1 zero_lt_one).comp (Q.resolvent 1 zero_lt_one)) y
  have hw_strong : C.TendstoStrong w d := by
    have hR1 := hR 1 zero_lt_one
    exact (C.tendstoOpStrong_def _ _).mp (hR1.comp hR1) yn y hyn
  refine ⟨w, hw_strong, tendstoStrong_of_approx fun ε hε ↦ ?_⟩
  let M_tot : ℝ := max My ‖y‖
  let μ : ℝ := (4 * t * M_tot + 1) / ε
  have hμ : 0 < μ := by positivity
  have hμ_err : (4 * t / μ) * M_tot < ε := by
    have hmul : (4 * t / μ) * M_tot = (4 * t * M_tot) / (4 * t * M_tot + 1) * ε := by
      dsimp only [μ]
      field_simp [hε.ne', show (4 * t * M_tot + 1) ≠ 0 by positivity]
    rw [hmul]
    have hlt1 : (4 * t * M_tot) / (4 * t * M_tot + 1) < 1 :=
      (div_lt_one (by positivity)).mpr (lt_add_one _)
    nlinarith
  have hExp : C.TendstoOpStrong
      (fun n ↦ NormedSpace.exp (t • LinearPMap.yosidaApproximation
        ((Qseq n).generator (hdense_seq n)) μ))
      (NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ)) := by
    simp_rw [exp_yosidaApproximation_eq_smul_exp_resolvent _ _ hμ t]
    exact ((hR μ hμ).exp_smul (M := μ⁻¹)
      (fun n ↦ (Qseq n).norm_resolvent_le hμ) (t * μ ^ 2)).smul (Real.exp (-(t * μ)))
  refine ⟨fun n ↦ NormedSpace.exp (t • LinearPMap.yosidaApproximation
        ((Qseq n).generator (hdense_seq n)) μ) (w n),
      NormedSpace.exp (t • LinearPMap.yosidaApproximation (Q.generator hdense) μ) d,
      (C.tendstoOpStrong_def _ _).mp hExp w d hw_strong, ?_, Filter.Eventually.of_forall fun n ↦ ?_⟩
  · refine (Q.norm_exp_yosidaApproximation_sub_semigroup_le hdense hμ ht y).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left (le_max_right My ‖y‖) (by positivity)).trans_lt hμ_err
  · refine ((Qseq n).norm_exp_yosidaApproximation_sub_semigroup_le
      (hdense_seq n) hμ ht (yn n)).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left ((hMy n).trans (le_max_left My ‖y‖))
      (by positivity)).trans_lt hμ_err

private theorem tendsto_inner_resolvent_of_tendstoWeak
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)}
    (hdense_seq : ∀ n, Dense ((Qseq n).domain : Set (Hseq n)))
    {Q : ClosedQuadraticForm H} (hdense : Dense (Q.domain : Set H))
    (hT : ∀ (t : ℝ), 0 < t →
      C.TendstoOpStrong
        (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op t)
        ((Q.semigroup hdense).op t))
    {α : ℝ} (hα : 0 < α)
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoStrong u u₀)
    {z : ∀ n, Hseq n} {z₀ : H} (hz : C.TendstoWeak z z₀) :
    Tendsto (fun n ↦ ⟪z n, (Qseq n).resolvent α hα (u n)⟫_ℝ) atTop
      (𝓝 ⟪z₀, Q.resolvent α hα u₀⟫_ℝ) := by
  obtain ⟨Mu, hMu₀, hMu⟩ := hu.bddAbove_norm
  obtain ⟨Mz, hMz₀, hMz⟩ := hz.bddAbove_norm
  have heq_n : ∀ n, ⟪z n, (Qseq n).resolvent α hα (u n)⟫_ℝ =
      ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) *
        ⟪z n, ((Qseq n).semigroup (hdense_seq n)).op s (u n)⟫_ℝ := fun n ↦ by
    let Tn := (Qseq n).semigroup (hdense_seq n)
    rw [← (Qseq n).semigroup_resolvent_eq (hdense_seq n) hα (u n), Tn.resolvent_def]
    have hcomm := (innerSL ℝ (z n)).integral_comp_comm
      ((Tn.integrableOn_exp_smul_op hα (u n)).integrable)
    change (innerSL ℝ (z n)) (∫ s in Ioi (0 : ℝ), Real.exp (-α * s) • Tn.op s (u n)) = _
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [Tn]
    simp only [innerSL_apply_apply, real_inner_smul_right]
  have heq_0 : ⟪z₀, Q.resolvent α hα u₀⟫_ℝ =
      ∫ s in Ioi (0 : ℝ), Real.exp (-α * s) *
        ⟪z₀, (Q.semigroup hdense).op s u₀⟫_ℝ := by
    let T := Q.semigroup hdense
    rw [← Q.semigroup_resolvent_eq hdense hα u₀, T.resolvent_def]
    have hcomm := (innerSL ℝ z₀).integral_comp_comm ((T.integrableOn_exp_smul_op hα u₀).integrable)
    change (innerSL ℝ z₀) (∫ s in Ioi (0 : ℝ), Real.exp (-α * s) • T.op s u₀) = _
    rw [← hcomm]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    dsimp only [T]
    simp only [innerSL_apply_apply, real_inner_smul_right]
  simp_rw [heq_n, heq_0]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun s : ℝ ↦ (Mz * Mu) * Real.exp (-α * s)) ?_ ?_ ?_ ?_
  · intro n
    let Tn := (Qseq n).semigroup (hdense_seq n)
    have hmeas : AEStronglyMeasurable
        (fun s ↦ (innerSL ℝ (z n)) (Real.exp (-α * s) • Tn.op s (u n)))
        (volume.restrict (Ioi 0)) :=
      (innerSL ℝ (z n)).continuous.comp_aestronglyMeasurable
        (Tn.integrableOn_exp_smul_op hα (u n)).aestronglyMeasurable
    simpa only [innerSL_apply_apply, real_inner_smul_right] using hmeas
  · exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hα) 0).integrable.const_mul (Mz * Mu)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_of_lt hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      Real.exp (-α * s) * |⟪z n, ((Qseq n).semigroup (hdense_seq n)).op s (u n)⟫_ℝ|
          ≤ Real.exp (-α * s) * (‖z n‖ * ‖((Qseq n).semigroup (hdense_seq n)).op s (u n)‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ Real.exp (-α * s) * (Mz * Mu) := by
          gcongr
          · exact hMz n
          · exact (((Qseq n).semigroup (hdense_seq n)).norm_op_le hs0 (u n)).trans (hMu n)
      _ = (Mz * Mu) * Real.exp (-α * s) := mul_comm _ _
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hTs : C.TendstoStrong (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op s (u n))
        ((Q.semigroup hdense).op s u₀) :=
      (C.tendstoOpStrong_def _ _).mp (hT s hs) u u₀ hu
    exact ((C.tendstoWeak_def _ _).mp hz _ _ hTs).const_mul (Real.exp (-α * s))

/-- Strong convergence of symmetric contraction semigroups at all `t > 0` implies strong
resolvent convergence for every `α > 0`, without separability assumptions. -/
theorem tendstoResolventStrong_of_tendstoSemigroupStrong
    {C : HilbertConvergence H Hseq}
    {Qseq : ∀ n, ClosedQuadraticForm (Hseq n)}
    (hdense_seq : ∀ n, Dense ((Qseq n).domain : Set (Hseq n)))
    {Q : ClosedQuadraticForm H} (hdense : Dense (Q.domain : Set H))
    (hT : ∀ (t : ℝ), 0 < t →
      C.TendstoOpStrong
        (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op t)
        ((Q.semigroup hdense).op t))
    (α : ℝ) (hα : 0 < α) :
    C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα) := by
  rw [C.tendstoOpStrong_def]
  intro u u₀ hu
  have hweak : C.TendstoWeak (fun n ↦ (Qseq n).resolvent α hα (u n)) (Q.resolvent α hα u₀) := by
    rw [C.tendstoWeak_def]
    intro w w₀ hw
    simpa only [real_inner_comm] using
      tendsto_inner_resolvent_of_tendstoWeak hdense_seq hdense hT hα hu hw.tendstoWeak
  have hnorm_sq : Tendsto (fun n ↦ ‖(Qseq n).resolvent α hα (u n)‖ ^ 2) atTop
      (𝓝 (‖Q.resolvent α hα u₀‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using
      tendsto_inner_resolvent_of_tendstoWeak hdense_seq hdense hT hα hu hweak
  have hnorm : Tendsto (fun n ↦ ‖(Qseq n).resolvent α hα (u n)‖) atTop
      (𝓝 ‖Q.resolvent α hα u₀‖) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using hnorm_sq.sqrt
  exact C.tendstoStrong_of_tendstoWeak_of_tendsto_norm hweak hnorm

/-- **Varying-space Trotter–Kato equivalence** (Kuwae–Shioya): for densely defined closed
quadratic forms, strong resolvent convergence for all `α > 0` is equivalent to strong convergence
of the associated symmetric contraction semigroups for all `t > 0`. -/
theorem tendstoResolventStrong_iff_tendstoSemigroupStrong
    (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n))
    (hdense_seq : ∀ n, Dense ((Qseq n).domain : Set (Hseq n)))
    (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) :
    (∀ (α : ℝ) (hα : 0 < α),
      C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα)) ↔
    (∀ (t : ℝ), 0 < t →
      C.TendstoOpStrong
        (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op t)
        ((Q.semigroup hdense).op t)) :=
  ⟨fun hR t ht ↦ tendstoSemigroupStrong_of_tendstoResolventStrong hdense_seq hdense hR t ht.le,
   fun hT α hα ↦ tendstoResolventStrong_of_tendstoSemigroupStrong hdense_seq hdense hT α hα⟩

/-- **Kuwae–Shioya Equivalence Theorem (`List.TFAE`)**: under separability of `H` and density of
the form domains, Mosco convergence of closed quadratic forms, strong resolvent convergence for all
`α > 0`, strong resolvent convergence at a single `α₀ > 0`, and strong convergence of the
associated symmetric contraction semigroups for all `t > 0` are equivalent. -/
theorem tendstoMoscoForm_semigroup_tfae
    [TopologicalSpace.SeparableSpace H]
    (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n))
    (hdense_seq : ∀ n, Dense ((Qseq n).domain : Set (Hseq n)))
    (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) :
    List.TFAE
      [C.TendstoMoscoForm Qseq Q,
       ∀ (α : ℝ) (hα : 0 < α),
         C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α hα) (Q.resolvent α hα),
       ∃ (α₀ : ℝ) (hα₀ : 0 < α₀),
         C.TendstoOpStrong (fun n ↦ (Qseq n).resolvent α₀ hα₀) (Q.resolvent α₀ hα₀),
       ∀ (t : ℝ), 0 < t →
         C.TendstoOpStrong
           (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op t)
           ((Q.semigroup hdense).op t)] := by
  tfae_have 1 → 2 := fun hM α hα ↦ tendstoResolventStrong_of_mosco hM α hα
  tfae_have 2 → 1 := fun hR ↦ tendstoMoscoForm_of_tendstoResolventStrong hR
  tfae_have 2 → 3 := fun hR ↦ ⟨1, zero_lt_one, hR 1 zero_lt_one⟩
  tfae_have 3 → 2 := by
    rintro ⟨α₀, hα₀, hR₀⟩ α hα
    exact tendstoResolventStrong_of_point hα₀ hR₀ α hα
  tfae_have 2 → 4 := fun hR t ht ↦
    tendstoSemigroupStrong_of_tendstoResolventStrong hdense_seq hdense hR t ht.le
  tfae_have 4 → 2 := fun hT α hα ↦
    tendstoResolventStrong_of_tendstoSemigroupStrong hdense_seq hdense hT α hα
  tfae_finish

/-- Mosco convergence of densely defined closed quadratic forms on varying Hilbert spaces (with
separable limit space) is equivalent to strong convergence of the associated symmetric contraction
semigroups for all `t > 0`. -/
theorem tendstoMoscoForm_iff_tendstoSemigroupStrong
    [TopologicalSpace.SeparableSpace H]
    (C : HilbertConvergence H Hseq)
    (Qseq : ∀ n, ClosedQuadraticForm (Hseq n))
    (hdense_seq : ∀ n, Dense ((Qseq n).domain : Set (Hseq n)))
    (Q : ClosedQuadraticForm H)
    (hdense : Dense (Q.domain : Set H)) :
    C.TendstoMoscoForm Qseq Q ↔
      ∀ (t : ℝ), 0 < t →
        C.TendstoOpStrong
          (fun n ↦ ((Qseq n).semigroup (hdense_seq n)).op t)
          ((Q.semigroup hdense).op t) :=
  (tendstoMoscoForm_semigroup_tfae C Qseq hdense_seq Q hdense).out 1 4

end ResolventSemigroup

end Variational
