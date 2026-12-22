module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.PiNat

/-!
# Kuwae–Shioya Convergence of Varying Real Hilbert Spaces

This module develops Kuwae–Shioya convergence of sequences of real Hilbert spaces, strong and
weak vector convergence, strong operator convergence across varying Hilbert spaces, uniform norm
boundedness and lower semicontinuity of weak limits, and weak sequential precompactness when the
limit Hilbert space is separable, under standard Lean axioms.

## Main declarations

* `Variational.HilbertConvergence`, `Variational.HilbertConvergence.subseq`,
  `Variational.HilbertConvergence.ofLinearIsometry`,
  `Variational.HilbertConvergence.tendsto_inner_embed`: Kuwae–Shioya convergence of real Hilbert
  spaces via a dense core and asymptotically norm-preserving linear embeddings.
* `Variational.HilbertConvergence.TendstoStrong`,
  `Variational.HilbertConvergence.tendstoStrong_iff_eventually`,
  `Variational.HilbertConvergence.ofLinearIsometry_tendstoStrong_iff`,
  `Variational.HilbertConvergence.tendstoStrong_embed`,
  `Variational.HilbertConvergence.exists_tendstoStrong`: strong convergence of vector sequences
  along varying Hilbert spaces, eventual neighborhood characterization, isometric specialization,
  and diagonal existence of recovery sequences.
* `Variational.HilbertConvergence.TendstoWeak`,
  `Variational.HilbertConvergence.TendstoOpStrong`,
  `Variational.HilbertConvergence.TendstoWeak.bddAbove_norm`,
  `Variational.HilbertConvergence.tendstoWeak_iff_bounded_and_embed`,
  `Variational.HilbertConvergence.TendstoWeak.norm_le_liminf`,
  `Variational.HilbertConvergence.exists_subseq_tendstoWeak`: weak vector convergence, strong
  operator convergence, uniform norm boundedness, core characterization, norm lower
  semicontinuity, and weak sequential precompactness when the limit space is separable.

## References

* Mario Ayala, Nicolas Dirr, Grigorios A. Pavliotis, Johannes Zimmer, *Reversibility, covariance
  and coarse-graining for Langevin dynamics: On the choice of multiplicative noise*,
  arXiv:2511.03347 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

universe u v

namespace Variational

private theorem real_inner_eq_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    ⟪x, y⟫_ℝ = (‖x + y‖ ^ 2 - ‖x‖ ^ 2 - ‖y‖ ^ 2) / 2 := by
  linarith [norm_add_sq_real x y]

/-! ### Kuwae–Shioya convergence of varying real Hilbert spaces -/

/-- Kuwae–Shioya convergence data witnessing convergence of a sequence of real Hilbert spaces
`Hseq n` to a limit real Hilbert space `H` along a dense linear subspace `core ⊆ H` and linear
approximating maps `embed n : core →ₗ[ℝ] Hseq n` satisfying `‖embed n u‖ → ‖u‖`. -/
structure HilbertConvergence (H : Type u) (Hseq : ℕ → Type v)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
    [∀ n, CompleteSpace (Hseq n)] where
  /-- Dense linear subspace serving as the convergence core in `H`. -/
  core : Submodule ℝ H
  /-- Density of `core` in `H`. -/
  dense_core : Dense (core : Set H)
  /-- Linear approximating maps from `core` into `Hseq n`. -/
  embed : ∀ n : ℕ, core →ₗ[ℝ] Hseq n
  /-- Asymptotic norm preservation on `core`. -/
  tendsto_norm_embed :
    ∀ u : core, Tendsto (fun n ↦ ‖embed n u‖) atTop (𝓝 ‖(u : H)‖)

section HilbertConvergenceAPI

variable {H : Type u} {Hseq : ℕ → Type v}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [∀ n, NormedAddCommGroup (Hseq n)] [∀ n, InnerProductSpace ℝ (Hseq n)]
  [∀ n, CompleteSpace (Hseq n)]

/-- Restriction of a `HilbertConvergence` witness along a strictly increasing index map. -/
@[expose]
def HilbertConvergence.subseq (C : HilbertConvergence H Hseq) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : HilbertConvergence H (fun k ↦ Hseq (φ k)) where
  core := C.core
  dense_core := C.dense_core
  embed k := C.embed (φ k)
  tendsto_norm_embed u := (C.tendsto_norm_embed u).comp hφ.tendsto_atTop

theorem HilbertConvergence.subseq_core (C : HilbertConvergence H Hseq) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : (C.subseq hφ).core = C.core :=
  rfl

@[simp]
theorem HilbertConvergence.subseq_embed_apply (C : HilbertConvergence H Hseq) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (k : ℕ) (u : C.core) :
    (C.subseq hφ).embed k u = C.embed (φ k) u :=
  rfl

/-- Canonical `HilbertConvergence` witness induced by linear isometries `Φ n : H →ₗᵢ[ℝ] Hseq n`
with full core `⊤`. -/
@[expose]
def HilbertConvergence.ofLinearIsometry (Φ : ∀ n : ℕ, H →ₗᵢ[ℝ] Hseq n) :
    HilbertConvergence H Hseq where
  core := ⊤
  dense_core := by simp [dense_univ]
  embed n := (Φ n).toLinearMap.comp (Submodule.subtype ⊤)
  tendsto_norm_embed u := by
    simp only [LinearMap.coe_comp, Submodule.coe_subtype, Function.comp_apply,
      LinearIsometry.coe_toLinearMap, LinearIsometry.norm_map]
    exact tendsto_const_nhds

theorem HilbertConvergence.ofLinearIsometry_core (Φ : ∀ n : ℕ, H →ₗᵢ[ℝ] Hseq n) :
    (HilbertConvergence.ofLinearIsometry Φ).core = ⊤ :=
  rfl

@[simp]
theorem HilbertConvergence.ofLinearIsometry_embed_apply (Φ : ∀ n : ℕ, H →ₗᵢ[ℝ] Hseq n)
    (n : ℕ) (u : (HilbertConvergence.ofLinearIsometry Φ).core) :
    (HilbertConvergence.ofLinearIsometry Φ).embed n u = Φ n (u : H) :=
  rfl

/-- Polarization implies asymptotic preservation of inner products on `C.core`. -/
theorem HilbertConvergence.tendsto_inner_embed (C : HilbertConvergence H Hseq)
    (u v : C.core) :
    Tendsto (fun n ↦ ⟪C.embed n u, C.embed n v⟫_ℝ) atTop (𝓝 ⟪(u : H), (v : H)⟫_ℝ) := by
  simp_rw [real_inner_eq_norm_sq]
  have huv : Tendsto (fun n ↦ ‖C.embed n u + C.embed n v‖) atTop (𝓝 ‖(u : H) + (v : H)‖) := by
    simpa [← map_add] using C.tendsto_norm_embed (u + v)
  exact (((huv.pow 2).sub ((C.tendsto_norm_embed u).pow 2)).sub
    ((C.tendsto_norm_embed v).pow 2)).div_const 2

/-! ### Strong vector convergence across varying Hilbert spaces -/

/-- A sequence `u : ∀ n, Hseq n` converges strongly to `u₀ : H` along `C` if there exists a core
approximating sequence `v : ℕ → C.core` with `(v M : H) → u₀` and
`lim_{M → ∞} limsup_{n → ∞} ‖C.embed n (v M) - u n‖ = 0` in `EReal`. -/
def HilbertConvergence.TendstoStrong (C : HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) : Prop :=
  ∃ v : ℕ → C.core,
    Tendsto (fun M ↦ (v M : H)) atTop (𝓝 u₀) ∧
    Tendsto
      (fun M ↦ limsup (fun n ↦ ((‖C.embed n (v M) - u n‖ : ℝ) : EReal)) atTop)
      atTop (𝓝 (0 : EReal))

theorem HilbertConvergence.tendstoStrong_def (C : HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) :
    C.TendstoStrong u u₀ ↔
      ∃ v : ℕ → C.core,
        Tendsto (fun M ↦ (v M : H)) atTop (𝓝 u₀) ∧
        Tendsto
          (fun M ↦ limsup (fun n ↦ ((‖C.embed n (v M) - u n‖ : ℝ) : EReal)) atTop)
          atTop (𝓝 (0 : EReal)) := by
  rfl

/-- Eventual metric characterization of Kuwae–Shioya strong convergence, avoiding `EReal`
arithmetic in downstream arguments. -/
theorem HilbertConvergence.tendstoStrong_iff_eventually (C : HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) :
    C.TendstoStrong u u₀ ↔
      ∃ v : ℕ → C.core,
        Tendsto (fun M ↦ (v M : H)) atTop (𝓝 u₀) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ M in atTop, ∀ᶠ n in atTop,
          ‖C.embed n (v M) - u n‖ < ε := by
  rw [HilbertConvergence.tendstoStrong_def]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ⟨fun hL ε hε ↦ ?_, fun hev ↦ ?_⟩
  · have hlt : ∀ᶠ M in atTop,
        limsup (fun n ↦ ((‖C.embed n (v M) - u n‖ : ℝ) : EReal)) atTop < (ε : EReal) :=
      hL.eventually (Iio_mem_nhds (EReal.coe_pos.mpr hε))
    filter_upwards [hlt] with M hM
    filter_upwards [eventually_lt_of_limsup_lt hM] with n hn
    exact EReal.coe_lt_coe_iff.mp hn
  · refine tendsto_order.mpr ⟨fun b hb ↦ Filter.Eventually.of_forall fun M ↦ ?_, fun b hb ↦ ?_⟩
    · refine hb.trans_le (le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ ?_))
      exact EReal.coe_nonneg.mpr (norm_nonneg _)
    · obtain ⟨ε, hε₀, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) ≤ b := by
        cases b with
        | bot => exact absurd hb not_lt_bot
        | top => exact ⟨1, one_pos, le_top⟩
        | coe r => exact ⟨r, EReal.coe_pos.mp hb, le_rfl⟩
      filter_upwards [hev (ε / 2) (half_pos hε₀)] with M hM
      have hle : limsup (fun n ↦ ((‖C.embed n (v M) - u n‖ : ℝ) : EReal)) atTop ≤
          ((ε / 2 : ℝ) : EReal) := by
        refine limsup_le_of_le (h := ?_)
        filter_upwards [hM] with n hn
        exact EReal.coe_le_coe_iff.mpr hn.le
      exact hle.trans_lt ((EReal.coe_lt_coe_iff.mpr (half_lt_self hε₀)).trans_le hεb)

/-- For linear isometries `Φ n : H →ₗᵢ[ℝ] Hseq n`, strong convergence `u → u₀` is equivalent to
`‖u n - Φ n u₀‖ → 0`. -/
@[simp, grind =]
theorem HilbertConvergence.ofLinearIsometry_tendstoStrong_iff
    (Φ : ∀ n : ℕ, H →ₗᵢ[ℝ] Hseq n) (u : ∀ n, Hseq n) (u₀ : H) :
    (HilbertConvergence.ofLinearIsometry Φ).TendstoStrong u u₀ ↔
      Tendsto (fun n ↦ ‖u n - Φ n u₀‖) atTop (𝓝 0) := by
  rw [HilbertConvergence.tendstoStrong_iff_eventually]
  constructor
  · rintro ⟨v, hv, hev⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hv' : ∀ᶠ M in atTop, ‖(v M : H) - u₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using hv.eventually (Metric.ball_mem_nhds u₀ (half_pos hε))
    obtain ⟨M, hM₁, hM₂⟩ := (hv'.and (hev (ε / 2) (half_pos hε))).exists
    filter_upwards [hM₂] with n hn
    simp only [Real.dist_eq, sub_zero, abs_norm, ofLinearIsometry_embed_apply] at hn ⊢
    calc
      ‖u n - Φ n u₀‖ ≤ ‖Φ n (v M : H) - u n‖ + ‖Φ n (v M : H) - Φ n u₀‖ := by
        rw [norm_sub_rev (Φ n (v M : H)) (u n)]
        exact norm_sub_le_norm_sub_add_norm_sub (u n) (Φ n (v M : H)) (Φ n u₀)
      _ = ‖Φ n (v M : H) - u n‖ + ‖(v M : H) - u₀‖ := by
        rw [← map_sub, LinearIsometry.norm_map]
      _ < ε / 2 + ε / 2 := add_lt_add hn hM₁
      _ = ε := add_halves ε
  · intro hu
    refine ⟨fun _ ↦ ⟨u₀, trivial⟩, tendsto_const_nhds, fun ε hε ↦
      Filter.Eventually.of_forall fun _ ↦ ?_⟩
    have hu' := hu.eventually (Metric.ball_mem_nhds (0 : ℝ) hε)
    filter_upwards [hu'] with n hn
    rw [ofLinearIsometry_embed_apply, norm_sub_rev]
    simpa [Real.dist_eq, abs_norm] using hn

/-- Every embedded core element `n ↦ C.embed n u` converges strongly to `(u : H)`. -/
theorem HilbertConvergence.tendstoStrong_embed (C : HilbertConvergence H Hseq) (u : C.core) :
    C.TendstoStrong (fun n ↦ C.embed n u) (u : H) := by
  rw [C.tendstoStrong_iff_eventually]
  refine ⟨fun _ ↦ u, tendsto_const_nhds, fun ε hε ↦
    Filter.Eventually.of_forall fun _ ↦ Filter.Eventually.of_forall fun n ↦ ?_⟩
  simpa using hε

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

private theorem exists_diagonal_tendstoStrong (C : HilbertConvergence H Hseq)
    {v : ℕ → C.core} {u₀ : H} (hv : Tendsto (fun k ↦ (v k : H)) atTop (𝓝 u₀))
    {q : ℕ → ℕ → ℝ} {q₀ : ℕ → ℝ} {L : ℝ}
    (hq : ∀ k, Tendsto (fun n ↦ q n k) atTop (𝓝 (q₀ k)))
    (hq₀ : Tendsto q₀ atTop (𝓝 L)) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      C.TendstoStrong (fun n ↦ C.embed n (v (m n))) u₀ ∧
      Tendsto (fun n ↦ q n (m n)) atTop (𝓝 L) := by
  classical
  have hstep : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      (∀ j ≤ k, ‖C.embed n (v j) - C.embed n (v k)‖ ≤
        ‖(v j : H) - (v k : H)‖ + 1 / (k + 1 : ℝ)) ∧
      |q n k - q₀ k| ≤ 1 / (k + 1 : ℝ) := by
    intro k
    have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    have h₁ : ∀ᶠ n in atTop, ∀ j ∈ Finset.range (k + 1),
        ‖C.embed n (v j) - C.embed n (v k)‖ ≤
          ‖(v j : H) - (v k : H)‖ + 1 / (k + 1 : ℝ) := by
      refine (eventually_all_finset (Finset.range (k + 1))).mpr fun j _ ↦ ?_
      have hconv := C.tendsto_norm_embed (v j - v k)
      have hev := hconv.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hpos))
      filter_upwards [hev] with n hn
      simpa [map_sub] using hn.le
    have h₂ : ∀ᶠ n in atTop, |q n k - q₀ k| ≤ 1 / (k + 1 : ℝ) := by
      filter_upwards [(hq k).eventually (Metric.ball_mem_nhds (q₀ k) hpos)] with n hn
      simpa [Real.dist_eq] using hn.le
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h₁.and h₂)
    exact ⟨N, fun n hn ↦
      ⟨fun j hj ↦ (hN n hn).1 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)), (hN n hn).2⟩⟩
  choose N₀ hN₀ using hstep
  let N : ℕ → ℕ := Nat.rec 0 fun k prev ↦ max (prev + 1) (N₀ (k + 1))
  have hN_zero : N 0 = 0 := rfl
  have hN_strict : StrictMono N :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (le_max_left _ _)
  have hN_ge : ∀ k, k ≥ 1 → N₀ k ≤ N k := by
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
      have hmin := Nat.find_min (hex n) (hk ▸ Nat.lt_succ_self k)
      exact hk ▸ Nat.le_of_not_lt hmin
  have hm_tendsto : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    refine ⟨N K, fun n hn ↦ ?_⟩
    by_contra hlt
    have hle : m n + 1 ≤ K := Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt)
    exact absurd (hm_lt n) (not_lt.mpr ((hN_strict.monotone hle).trans hn))
  refine ⟨m, hm_tendsto, ?_, ?_⟩
  · rw [C.tendstoStrong_iff_eventually]
    refine ⟨v, hv, fun ε hε ↦ ?_⟩
    have hv_close : ∀ᶠ k in atTop, ‖(v k : H) - u₀‖ < ε / 3 := by
      simpa [dist_eq_norm] using hv.eventually (Metric.ball_mem_nhds u₀ (by positivity))
    have hinv_small : ∀ᶠ k : ℕ in atTop, 1 / (k + 1 : ℝ) < ε / 3 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds (by positivity))
    filter_upwards [hv_close, eventually_ge_atTop 1] with M hM hM₁
    have hm_good : ∀ᶠ n in atTop, M ≤ m n ∧ ‖(v (m n) : H) - u₀‖ < ε / 3 ∧
        1 / (m n + 1 : ℝ) < ε / 3 :=
      hm_tendsto.eventually ((eventually_ge_atTop M).and (hv_close.and hinv_small))
    filter_upwards [hm_good] with n ⟨hMm, hvm, hminv⟩
    have hm₁ : 1 ≤ m n := hM₁.trans hMm
    have hnN₀ : N₀ (m n) ≤ n := (hN_ge (m n) hm₁).trans (hm_le n)
    have hbound := (hN₀ (m n) n hnN₀).1 M hMm
    calc
      ‖C.embed n (v M) - C.embed n (v (m n))‖ ≤
          ‖(v M : H) - (v (m n) : H)‖ + 1 / (m n + 1 : ℝ) := hbound
      _ ≤ ‖(v M : H) - u₀‖ + ‖(v (m n) : H) - u₀‖ + 1 / (m n + 1 : ℝ) := by
        gcongr
        rw [norm_sub_rev (v (m n) : H) u₀]
        exact norm_sub_le_norm_sub_add_norm_sub (v M : H) u₀ (v (m n) : H)
      _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hM hvm) hminv
      _ = ε := by ring
  · rw [Metric.tendsto_nhds]
    intro ε hε
    have hq₀_close : ∀ᶠ k in atTop, |q₀ k - L| < ε / 2 := by
      simpa [Real.dist_eq] using hq₀.eventually (Metric.ball_mem_nhds L (half_pos hε))
    have hinv_small : ∀ᶠ k : ℕ in atTop, 1 / (k + 1 : ℝ) < ε / 2 :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (Iio_mem_nhds (half_pos hε))
    filter_upwards [hm_tendsto.eventually ((eventually_ge_atTop 1).and
      (hq₀_close.and hinv_small))] with n ⟨hm₁, hq_lim, hminv⟩
    have hnN₀ : N₀ (m n) ≤ n := (hN_ge (m n) hm₁).trans (hm_le n)
    have hstep_q := (hN₀ (m n) n hnN₀).2
    rw [Real.dist_eq]
    have htri := abs_sub_le (q n (m n)) (q₀ (m n)) L
    linarith

/-- Every vector `u₀ : H` admits a strongly convergent approximating sequence in `∀ n, Hseq n`. -/
theorem HilbertConvergence.exists_tendstoStrong (C : HilbertConvergence H Hseq) (u₀ : H) :
    ∃ u : ∀ n, Hseq n, C.TendstoStrong u u₀ := by
  obtain ⟨v, hv⟩ := exists_core_seq_tendsto C u₀
  obtain ⟨m, -, hstrong, -⟩ :=
    exists_diagonal_tendstoStrong C hv (fun _ ↦ tendsto_const_nhds (x := (0 : ℝ)))
      tendsto_const_nhds
  exact ⟨fun n ↦ C.embed n (v (m n)), hstrong⟩

@[simp]
theorem HilbertConvergence.tendstoStrong_zero (C : HilbertConvergence H Hseq) :
    C.TendstoStrong (fun _ ↦ 0) 0 := by
  simpa using C.tendstoStrong_embed 0

theorem HilbertConvergence.TendstoStrong.add {C : HilbertConvergence H Hseq}
    {u w : ∀ n, Hseq n} {u₀ w₀ : H}
    (hu : C.TendstoStrong u u₀) (hw : C.TendstoStrong w w₀) :
    C.TendstoStrong (fun n ↦ u n + w n) (u₀ + w₀) := by
  rw [C.tendstoStrong_iff_eventually] at hu hw ⊢
  obtain ⟨v₁, hv₁, hev₁⟩ := hu
  obtain ⟨v₂, hv₂, hev₂⟩ := hw
  refine ⟨fun M ↦ v₁ M + v₂ M, hv₁.add hv₂, fun ε hε ↦ ?_⟩
  filter_upwards [hev₁ (ε / 2) (half_pos hε), hev₂ (ε / 2) (half_pos hε)] with M hM₁ hM₂
  filter_upwards [hM₁, hM₂] with n hn₁ hn₂
  calc
    ‖C.embed n (v₁ M + v₂ M) - (u n + w n)‖ =
        ‖(C.embed n (v₁ M) - u n) + (C.embed n (v₂ M) - w n)‖ := by
      rw [map_add, add_sub_add_comm]
    _ ≤ ‖C.embed n (v₁ M) - u n‖ + ‖C.embed n (v₂ M) - w n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn₁ hn₂
    _ = ε := add_halves ε

theorem HilbertConvergence.TendstoStrong.smul {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (c : ℝ) (hu : C.TendstoStrong u u₀) :
    C.TendstoStrong (fun n ↦ c • u n) (c • u₀) := by
  rw [C.tendstoStrong_iff_eventually] at hu ⊢
  obtain ⟨v, hv, hev⟩ := hu
  refine ⟨fun M ↦ c • v M, hv.const_smul c, fun ε hε ↦ ?_⟩
  have hcpos : 0 < |c| + 1 := by positivity
  filter_upwards [hev (ε / (|c| + 1)) (div_pos hε hcpos)] with M hM
  filter_upwards [hM] with n hn
  calc
    ‖C.embed n (c • v M) - c • u n‖ = |c| * ‖C.embed n (v M) - u n‖ := by
      rw [map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
    _ ≤ (|c| + 1) * ‖C.embed n (v M) - u n‖ := by
      gcongr
      linarith
    _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_left hn hcpos
    _ = ε := mul_div_cancel₀ ε hcpos.ne'

theorem HilbertConvergence.TendstoStrong.sub {C : HilbertConvergence H Hseq}
    {u w : ∀ n, Hseq n} {u₀ w₀ : H}
    (hu : C.TendstoStrong u u₀) (hw : C.TendstoStrong w w₀) :
    C.TendstoStrong (fun n ↦ u n - w n) (u₀ - w₀) := by
  simpa [sub_eq_add_neg] using hu.add (hw.smul (-1))

theorem HilbertConvergence.TendstoStrong.subseq {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoStrong u u₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (C.subseq hφ).TendstoStrong (fun k ↦ u (φ k)) u₀ := by
  rw [HilbertConvergence.tendstoStrong_iff_eventually] at hu ⊢
  obtain ⟨v, hv, hev⟩ := hu
  refine ⟨v, hv, fun ε hε ↦ ?_⟩
  filter_upwards [hev ε hε] with M hM
  exact hφ.tendsto_atTop.eventually hM

/-- Strong convergence preserves norms: `‖u n‖ → ‖u₀‖`. -/
theorem HilbertConvergence.TendstoStrong.tendsto_norm {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoStrong u u₀) :
    Tendsto (fun n ↦ ‖u n‖) atTop (𝓝 ‖u₀‖) := by
  rw [C.tendstoStrong_iff_eventually] at hu
  obtain ⟨v, hv, hev⟩ := hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hv' : ∀ᶠ M in atTop, ‖(v M : H) - u₀‖ < ε / 3 := by
    simpa [dist_eq_norm] using hv.eventually (Metric.ball_mem_nhds u₀ (by positivity))
  obtain ⟨M, hM₁, hM₂⟩ := (hv'.and (hev (ε / 3) (by positivity))).exists
  have hM₃ : ∀ᶠ n in atTop, |‖C.embed n (v M)‖ - ‖(v M : H)‖| < ε / 3 := by
    simpa [Real.dist_eq] using
      (C.tendsto_norm_embed (v M)).eventually (Metric.ball_mem_nhds ‖(v M : H)‖ (by positivity))
  filter_upwards [hM₂, hM₃] with n hn₂ hn₃
  rw [Real.dist_eq]
  have h₁ : |‖u n‖ - ‖C.embed n (v M)‖| ≤ ‖C.embed n (v M) - u n‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le _ _
  have h₂ : |‖(v M : H)‖ - ‖u₀‖| ≤ ‖(v M : H) - u₀‖ := abs_norm_sub_norm_le _ _
  have h₃ := abs_sub_le ‖u n‖ ‖C.embed n (v M)‖ ‖u₀‖
  have h₄ := abs_sub_le ‖C.embed n (v M)‖ ‖(v M : H)‖ ‖u₀‖
  linarith

/-- Strongly convergent sequences are uniformly norm-bounded. -/
theorem HilbertConvergence.TendstoStrong.bddAbove_norm {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoStrong u u₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖u n‖ ≤ M := by
  obtain ⟨B, hB⟩ := hu.tendsto_norm.bddAbove_range
  exact ⟨max B 0, le_max_right B 0, fun n ↦ (hB ⟨n, rfl⟩).trans (le_max_left B 0)⟩

/-- Strong convergence of both factors implies convergence of inner products. -/
theorem HilbertConvergence.TendstoStrong.tendsto_inner {C : HilbertConvergence H Hseq}
    {u w : ∀ n, Hseq n} {u₀ w₀ : H}
    (hu : C.TendstoStrong u u₀) (hw : C.TendstoStrong w w₀) :
    Tendsto (fun n ↦ ⟪u n, w n⟫_ℝ) atTop (𝓝 ⟪u₀, w₀⟫_ℝ) := by
  simp_rw [real_inner_eq_norm_sq]
  exact (((((hu.add hw).tendsto_norm).pow 2).sub (hu.tendsto_norm.pow 2)).sub
    (hw.tendsto_norm.pow 2)).div_const 2

/-! ### Weak vector convergence and strong operator convergence -/

/-- A sequence `u : ∀ n, Hseq n` converges weakly to `u₀ : H` along `C` if
`⟪u n, w n⟫ → ⟪u₀, w₀⟫` for every strongly convergent sequence `w → w₀`. -/
def HilbertConvergence.TendstoWeak (C : HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) : Prop :=
  ∀ (w : ∀ n, Hseq n) (w₀ : H), C.TendstoStrong w w₀ →
    Tendsto (fun n ↦ ⟪u n, w n⟫_ℝ) atTop (𝓝 ⟪u₀, w₀⟫_ℝ)

theorem HilbertConvergence.tendstoWeak_def (C : HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) :
    C.TendstoWeak u u₀ ↔
      ∀ (w : ∀ n, Hseq n) (w₀ : H), C.TendstoStrong w w₀ →
        Tendsto (fun n ↦ ⟪u n, w n⟫_ℝ) atTop (𝓝 ⟪u₀, w₀⟫_ℝ) := by
  rfl

/-- Strong convergence of bounded linear operators `B n : Hseq n →L[ℝ] Hseq n` to `B₀ : H →L[ℝ] H`
along `C`, mapping strongly convergent vector sequences to strongly convergent vector sequences. -/
def HilbertConvergence.TendstoOpStrong (C : HilbertConvergence H Hseq)
    (B : ∀ n, Hseq n →L[ℝ] Hseq n) (B₀ : H →L[ℝ] H) : Prop :=
  ∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoStrong u u₀ →
    C.TendstoStrong (fun n ↦ B n (u n)) (B₀ u₀)

theorem HilbertConvergence.tendstoOpStrong_def (C : HilbertConvergence H Hseq)
    (B : ∀ n, Hseq n →L[ℝ] Hseq n) (B₀ : H →L[ℝ] H) :
    C.TendstoOpStrong B B₀ ↔
      ∀ (u : ∀ n, Hseq n) (u₀ : H), C.TendstoStrong u u₀ →
        C.TendstoStrong (fun n ↦ B n (u n)) (B₀ u₀) := by
  rfl

/-- Strong convergence implies weak convergence. -/
theorem HilbertConvergence.TendstoStrong.tendstoWeak {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoStrong u u₀) :
    C.TendstoWeak u u₀ :=
  fun _ _ hw ↦ hu.tendsto_inner hw

theorem HilbertConvergence.TendstoWeak.tendsto_inner_embed {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoWeak u u₀) (v : C.core) :
    Tendsto (fun n ↦ ⟪u n, C.embed n v⟫_ℝ) atTop (𝓝 ⟪u₀, (v : H)⟫_ℝ) :=
  hu _ _ (C.tendstoStrong_embed v)

/-- Uniqueness of weak limits along `C`. -/
theorem HilbertConvergence.TendstoWeak.unique {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₁ u₂ : H}
    (hu₁ : C.TendstoWeak u u₁) (hu₂ : C.TendstoWeak u u₂) : u₁ = u₂ := by
  have hcore : ∀ x ∈ (C.core : Set H), ⟪u₁ - u₂, x⟫_ℝ = 0 := by
    intro x hx
    rw [inner_sub_left, sub_eq_zero]
    exact tendsto_nhds_unique (hu₁.tendsto_inner_embed ⟨x, hx⟩) (hu₂.tendsto_inner_embed ⟨x, hx⟩)
  have hcont : Continuous (fun x : H ↦ ⟪u₁ - u₂, x⟫_ℝ) := continuous_const.inner continuous_id
  have hcl : closure (C.core : Set H) ⊆ {y : H | ⟪u₁ - u₂, y⟫_ℝ = 0} :=
    closure_minimal hcore (isClosed_eq hcont continuous_const)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hcl (C.dense_core (u₁ - u₂))))

/-- Uniqueness of strong limits along `C`. -/
theorem HilbertConvergence.TendstoStrong.unique {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₁ u₂ : H}
    (hu₁ : C.TendstoStrong u u₁) (hu₂ : C.TendstoStrong u u₂) : u₁ = u₂ :=
  hu₁.tendstoWeak.unique hu₂.tendstoWeak

/-- Every weakly convergent sequence along `C` is uniformly bounded in norm. -/
theorem HilbertConvergence.TendstoWeak.bddAbove_norm {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoWeak u u₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ‖u n‖ ≤ M := by
  by_contra hnot
  push Not at hnot
  classical
  have hstep : ∀ (k N : ℕ), ∃ n > N, ((k + 1 : ℝ) ^ 2) < ‖u n‖ := by
    intro k N
    let B : ℝ := (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ ‖u i‖)
    let M : ℝ := max (max B 0) ((k + 1 : ℝ) ^ 2)
    obtain ⟨n, hn⟩ := hnot M (le_max_of_le_left (le_max_right B 0))
    refine ⟨n, ?_, (le_max_right _ _).trans_lt hn⟩
    by_contra hle
    have hmem : n ∈ Finset.range (N + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (not_lt.mp hle))
    have hnB : ‖u n‖ ≤ M :=
      (Finset.le_sup' (fun i ↦ ‖u i‖) hmem).trans
        ((le_max_left B 0).trans (le_max_left _ _))
    exact hn.not_ge hnB
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    fun k prev ↦ Classical.choose (hstep (k + 1) prev)
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    (Classical.choose_spec (hstep (k + 1) (φ k))).1
  have hφ_norm : ∀ k : ℕ, (k + 1 : ℝ) ^ 2 < ‖u (φ k)‖ := by
    rintro (_ | k)
    · exact (Classical.choose_spec (hstep 0 0)).2
    · exact (Classical.choose_spec (hstep (k + 1) (φ k))).2
  let w : ∀ n, Hseq n := fun n ↦
    @ite (Hseq n) (∃ k, φ k = n) (Classical.propDecidable _)
      (((Real.sqrt ‖u n‖ * ‖u n‖)⁻¹) • u n) 0
  have hw_of_pos : ∀ {n : ℕ}, (∃ k, φ k = n) →
      w n = ((Real.sqrt ‖u n‖ * ‖u n‖)⁻¹) • u n := fun hn ↦ by
    dsimp only [w]; split_ifs; rfl
  have hw_of_neg : ∀ {n : ℕ}, ¬ (∃ k, φ k = n) → w n = 0 := fun hn ↦ by
    dsimp only [w]; split_ifs; rfl
  have hw_norm_tendsto : Tendsto (fun n ↦ ‖w n‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine Filter.eventually_atTop.mpr ⟨φ K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_norm]
    rcases Classical.em (∃ k, φ k = n) with hex | hex
    · rw [hw_of_pos hex]
      obtain ⟨k, rfl⟩ := hex
      have hKk : K ≤ k := hφ_strict.le_iff_le.mp hn
      have hun_gt : (k + 1 : ℝ) ^ 2 < ‖u (φ k)‖ := hφ_norm k
      have hun_pos : 0 < ‖u (φ k)‖ := (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2).trans hun_gt
      have hsqrt_gt : (k + 1 : ℝ) < Real.sqrt ‖u (φ k)‖ := by
        rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ k + 1)]
        exact Real.sqrt_lt_sqrt (by positivity) hun_gt
      have hsqrt_pos : 0 < Real.sqrt ‖u (φ k)‖ := Real.sqrt_pos.mpr hun_pos
      have hwn : ‖((Real.sqrt ‖u (φ k)‖ * ‖u (φ k)‖)⁻¹) • u (φ k)‖ =
          1 / Real.sqrt ‖u (φ k)‖ := by
        rw [norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (mul_pos hsqrt_pos hun_pos))]
        field_simp [hun_pos.ne', hsqrt_pos.ne']
      rw [hwn]
      have hK_pos : (0 : ℝ) < K := (div_pos one_pos hε).trans hK
      calc
        1 / Real.sqrt ‖u (φ k)‖ < 1 / (k + 1 : ℝ) :=
          one_div_lt_one_div_of_lt (by positivity) hsqrt_gt
        _ ≤ 1 / (K : ℝ) := by
          refine one_div_le_one_div_of_le hK_pos ?_
          exact_mod_cast Nat.le_succ_of_le hKk
        _ < ε := (div_lt_iff₀ hK_pos).mpr ((div_lt_iff₀ hε).mp hK |>.trans_eq (mul_comm _ _))
    · rw [hw_of_neg hex, norm_zero]
      exact hε
  have hw_strong : C.TendstoStrong w 0 := by
    rw [C.tendstoStrong_iff_eventually]
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun ε hε ↦ Filter.Eventually.of_forall fun _ ↦ ?_⟩
    filter_upwards [hw_norm_tendsto.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
    simpa [Real.dist_eq, abs_norm] using hn
  have hinner_zero : Tendsto (fun k ↦ ⟪u (φ k), w (φ k)⟫_ℝ) atTop (𝓝 0) := by
    have h0 := (hu w 0 hw_strong).comp hφ_strict.tendsto_atTop
    simpa [Function.comp_def] using h0
  have hinner_ge : ∀ k : ℕ, (k + 1 : ℝ) ≤ ⟪u (φ k), w (φ k)⟫_ℝ := by
    intro k
    have hex : ∃ j, φ j = φ k := ⟨k, rfl⟩
    have hun_gt : (k + 1 : ℝ) ^ 2 < ‖u (φ k)‖ := hφ_norm k
    have hun_pos : 0 < ‖u (φ k)‖ := (by positivity : (0 : ℝ) < (k + 1 : ℝ) ^ 2).trans hun_gt
    have hsqrt_pos : 0 < Real.sqrt ‖u (φ k)‖ := Real.sqrt_pos.mpr hun_pos
    rw [hw_of_pos hex, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hcalc : (Real.sqrt ‖u (φ k)‖ * ‖u (φ k)‖)⁻¹ * ‖u (φ k)‖ ^ 2 = Real.sqrt ‖u (φ k)‖ := by
      have hsq : ‖u (φ k)‖ ^ 2 = (Real.sqrt ‖u (φ k)‖) ^ 2 * ‖u (φ k)‖ := by
        rw [Real.sq_sqrt hun_pos.le, sq]
      rw [hsq]
      field_simp [hun_pos.ne', hsqrt_pos.ne']
    rw [hcalc, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ k + 1)]
    exact Real.sqrt_le_sqrt hun_gt.le
  obtain ⟨K, hK⟩ := (hinner_zero.eventually (Iio_mem_nhds one_pos)).exists
  linarith [hinner_ge K]

/-- Characterization of weak convergence via uniform norm boundedness and convergence of inner
products against core embeddings. -/
theorem HilbertConvergence.tendstoWeak_iff_bounded_and_embed (C : HilbertConvergence H Hseq)
    (u : ∀ n, Hseq n) (u₀ : H) :
    C.TendstoWeak u u₀ ↔
      (∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) ∧
      ∀ v : C.core, Tendsto (fun n ↦ ⟪u n, C.embed n v⟫_ℝ) atTop (𝓝 ⟪u₀, (v : H)⟫_ℝ) := by
  constructor
  · intro hu
    obtain ⟨M, -, hM⟩ := hu.bddAbove_norm
    exact ⟨⟨M, hM⟩, hu.tendsto_inner_embed⟩
  · rintro ⟨⟨M, hM⟩, hcore⟩ w w₀ hw
    let B : ℝ := max M 1
    have hB_pos : 0 < B := lt_of_lt_of_le one_pos (le_max_right M 1)
    have hB : ∀ n, ‖u n‖ ≤ B := fun n ↦ (hM n).trans (le_max_left M 1)
    rw [C.tendstoStrong_iff_eventually] at hw
    obtain ⟨v, hv, hev⟩ := hw
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hv' : ∀ᶠ K in atTop, ‖u₀‖ * ‖(v K : H) - w₀‖ < ε / 3 := by
      have hpos : 0 < ε / (3 * (‖u₀‖ + 1)) := div_pos hε (by positivity)
      filter_upwards [hv.eventually (Metric.ball_mem_nhds w₀ hpos)] with K hK
      rw [dist_eq_norm] at hK
      calc
        ‖u₀‖ * ‖(v K : H) - w₀‖ ≤ (‖u₀‖ + 1) * ‖(v K : H) - w₀‖ := by gcongr; linarith
        _ < (‖u₀‖ + 1) * (ε / (3 * (‖u₀‖ + 1))) := mul_lt_mul_of_pos_left hK (by positivity)
        _ = ε / 3 := by field_simp
    obtain ⟨K, hK₁, hK₂⟩ := (hv'.and (hev (ε / (3 * B)) (div_pos hε (by positivity)))).exists
    have hK₃ : ∀ᶠ n in atTop, |⟪u n, C.embed n (v K)⟫_ℝ - ⟪u₀, (v K : H)⟫_ℝ| < ε / 3 := by
      simpa [Real.dist_eq] using
        (hcore (v K)).eventually (Metric.ball_mem_nhds ⟪u₀, (v K : H)⟫_ℝ (by positivity))
    filter_upwards [hK₂, hK₃] with n hn₂ hn₃
    rw [Real.dist_eq]
    have hsplit : ⟪u n, w n⟫_ℝ - ⟪u₀, w₀⟫_ℝ =
        ⟪u n, w n - C.embed n (v K)⟫_ℝ +
        (⟪u n, C.embed n (v K)⟫_ℝ - ⟪u₀, (v K : H)⟫_ℝ) +
        ⟪u₀, (v K : H) - w₀⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right]
      ring
    have h₁ : |⟪u n, w n - C.embed n (v K)⟫_ℝ| < ε / 3 := by
      calc
        |⟪u n, w n - C.embed n (v K)⟫_ℝ| ≤ ‖u n‖ * ‖w n - C.embed n (v K)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ B * ‖C.embed n (v K) - w n‖ := by
          rw [norm_sub_rev]
          gcongr
          exact hB n
        _ < B * (ε / (3 * B)) := mul_lt_mul_of_pos_left hn₂ hB_pos
        _ = ε / 3 := by field_simp [hB_pos.ne']
    have h₂ : |⟪u₀, (v K : H) - w₀⟫_ℝ| < ε / 3 :=
      (abs_real_inner_le_norm _ _).trans_lt hK₁
    have htri₁ := abs_add_le
      (⟪u n, w n - C.embed n (v K)⟫_ℝ + (⟪u n, C.embed n (v K)⟫_ℝ - ⟪u₀, (v K : H)⟫_ℝ))
      ⟪u₀, (v K : H) - w₀⟫_ℝ
    have htri₂ := abs_add_le ⟪u n, w n - C.embed n (v K)⟫_ℝ
      (⟪u n, C.embed n (v K)⟫_ℝ - ⟪u₀, (v K : H)⟫_ℝ)
    rw [hsplit]
    linarith

theorem HilbertConvergence.TendstoWeak.subseq {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoWeak u u₀) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (C.subseq hφ).TendstoWeak (fun k ↦ u (φ k)) u₀ := by
  rw [HilbertConvergence.tendstoWeak_iff_bounded_and_embed] at hu ⊢
  exact ⟨let ⟨M, hM⟩ := hu.1; ⟨M, fun k ↦ hM (φ k)⟩,
    fun v ↦ (hu.2 v).comp hφ.tendsto_atTop⟩

/-- Weak lower semicontinuity of norms: `‖u₀‖ ≤ liminf_{n → ∞} ‖u n‖` in `EReal`. -/
theorem HilbertConvergence.TendstoWeak.norm_le_liminf {C : HilbertConvergence H Hseq}
    {u : ∀ n, Hseq n} {u₀ : H} (hu : C.TendstoWeak u u₀) :
    ((‖u₀‖ : ℝ) : EReal) ≤ liminf (fun n ↦ ((‖u n‖ : ℝ) : EReal)) atTop := by
  by_contra! hlt
  have hnonneg : (0 : EReal) ≤ liminf (fun n ↦ ((‖u n‖ : ℝ) : EReal)) atTop :=
    le_liminf_of_le (h := Filter.Eventually.of_forall fun n ↦ EReal.coe_nonneg.mpr (norm_nonneg _))
  cases hL : liminf (fun n ↦ ((‖u n‖ : ℝ) : EReal)) atTop with
  | bot =>
    rw [hL] at hnonneg
    exact not_le_of_gt EReal.bot_lt_zero hnonneg
  | top =>
    rw [hL] at hlt
    exact not_top_lt hlt
  | coe r =>
    have hr₀ : 0 ≤ r := EReal.coe_nonneg.mp (hL ▸ hnonneg)
    have hru : r < ‖u₀‖ := EReal.coe_lt_coe_iff.mp (hL ▸ hlt)
    obtain ⟨w, hw⟩ := C.exists_tendstoStrong u₀
    have hlim : Tendsto (fun n ↦ 2 * ⟪u n, w n⟫_ℝ - ‖w n‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2)) := by
      have h := ((hu w u₀ hw).const_mul 2).sub (hw.tendsto_norm.pow 2)
      simpa [real_inner_self_eq_norm_sq, two_mul] using h
    let mid : ℝ := (r + ‖u₀‖) / 2
    have hrmid : r < mid := by dsimp [mid]; linarith
    have hmidu : mid < ‖u₀‖ := by dsimp [mid]; linarith
    have hmid_sq : mid ^ 2 < ‖u₀‖ ^ 2 := sq_lt_sq' (by dsimp [mid]; linarith) hmidu
    have hev := hlim.eventually (Ioi_mem_nhds hmid_sq)
    have hle : ((mid : ℝ) : EReal) ≤ liminf (fun n ↦ ((‖u n‖ : ℝ) : EReal)) atTop := by
      refine le_liminf_of_le (h := ?_)
      filter_upwards [hev] with n hn
      have hsq : mid * mid ≤ ‖u n‖ * ‖u n‖ := by
        linarith [norm_sub_sq_real (u n) (w n), sq_nonneg ‖u n - w n‖, sq mid, sq ‖u n‖]
      exact EReal.coe_le_coe_iff.mpr (nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) hsq)
    rw [hL] at hle
    exact hrmid.not_ge (EReal.coe_le_coe_iff.mp hle)

/-- Weak sequential precompactness: if `H` is separable, every uniformly norm-bounded sequence
`u : ∀ n, Hseq n` admits a subsequence converging weakly along `C.subseq hφ`. -/
theorem HilbertConvergence.exists_subseq_tendstoWeak [TopologicalSpace.SeparableSpace H]
    (C : HilbertConvergence H Hseq) {u : ∀ n, Hseq n} (hbdd : ∃ M : ℝ, ∀ n, ‖u n‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (u₀ : H),
      (C.subseq hφ).TendstoWeak (fun k ↦ u (φ k)) u₀ := by
  obtain ⟨M₀, hM₀⟩ := hbdd
  let B : ℝ := max M₀ 0
  have hB₀ : 0 ≤ B := le_max_right M₀ 0
  have hB : ∀ n, ‖u n‖ ≤ B := fun n ↦ (hM₀ n).trans (le_max_left M₀ 0)
  let d₀ : ℕ → H := TopologicalSpace.denseSeq H
  have hd₀_dense : DenseRange d₀ := TopologicalSpace.denseRange_denseSeq H
  have hd_ex : ∀ k : ℕ, ∃ w : C.core,
      ‖(w : H) - d₀ k.unpair.1‖ < 1 / (k.unpair.2 + 1 : ℝ) := by
    intro k
    obtain ⟨y, hy_mem, hy_dist⟩ :=
      Metric.mem_closure_iff.mp (C.dense_core (d₀ k.unpair.1))
        (1 / (k.unpair.2 + 1 : ℝ)) (by positivity)
    exact ⟨⟨y, hy_mem⟩, by simpa [dist_eq_norm, norm_sub_rev] using hy_dist⟩
  choose d hd_dist using hd_ex
  have hd_approx : ∀ (v : C.core) {δ : ℝ}, 0 < δ → ∃ k : ℕ, ‖(v : H) - (d k : H)‖ < δ := by
    intro v δ hδ
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (δ / 2))
    have hm_bound : 1 / (m + 1 : ℝ) < δ / 2 := by
      have hm_pos : (0 : ℝ) < m := (div_pos one_pos (half_pos hδ)).trans hm
      calc
        1 / (m + 1 : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos (by linarith)
        _ < δ / 2 := (div_lt_iff₀ hm_pos).mpr
          ((div_lt_iff₀ (half_pos hδ)).mp hm |>.trans_eq (mul_comm _ _))
    obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp (hd₀_dense (v : H)) (δ / 2) (half_pos hδ)
    rw [dist_eq_norm] at hj
    refine ⟨Nat.pair j m, ?_⟩
    have hdk : ‖(d (Nat.pair j m) : H) - d₀ j‖ < δ / 2 := by
      have h0 := hd_dist (Nat.pair j m)
      rw [Nat.unpair_pair] at h0
      exact h0.trans hm_bound
    calc
      ‖(v : H) - (d (Nat.pair j m) : H)‖ ≤ ‖(v : H) - d₀ j‖ + ‖d₀ j - (d (Nat.pair j m) : H)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ / 2 + δ / 2 := by rw [norm_sub_rev (d₀ j)]; exact add_lt_add hj hdk
      _ = δ := add_halves δ
  have hR_ex : ∀ k : ℕ, ∃ R : ℝ, ∀ n, |⟪u n, C.embed n (d k)⟫_ℝ| ≤ R := by
    intro k
    obtain ⟨S, hS⟩ := (C.tendsto_norm_embed (d k)).bddAbove_range
    refine ⟨B * max S 0, fun n ↦ ?_⟩
    calc
      |⟪u n, C.embed n (d k)⟫_ℝ| ≤ ‖u n‖ * ‖C.embed n (d k)‖ := abs_real_inner_le_norm _ _
      _ ≤ B * max S 0 :=
        mul_le_mul (hB n) ((hS ⟨n, rfl⟩).trans (le_max_left S 0)) (norm_nonneg _) hB₀
  choose R hR using hR_ex
  let I : ℕ → Type := fun k ↦ Set.Icc (-R k) (R k)
  let seq : ℕ → ∀ k, I k := fun n k ↦
    ⟨⟪u n, C.embed n (d k)⟫_ℝ, neg_le_of_abs_le (hR k n), le_of_abs_le (hR k n)⟩
  obtain ⟨α, -, φ, hφ, hα_tendsto⟩ :=
    isCompact_univ.isSeqCompact (x := seq) (fun _ ↦ Set.mem_univ _)
  have hd_conv : ∀ k, Tendsto (fun m ↦ ⟪u (φ m), C.embed (φ m) (d k)⟫_ℝ) atTop
      (𝓝 ((α k : I k) : ℝ)) := by
    intro k
    have hproj : Continuous (fun p : ∀ j, I j ↦ ((p k : I k) : ℝ)) :=
      continuous_subtypeVal.comp (continuous_apply k)
    exact hproj.continuousAt.tendsto.comp hα_tendsto
  have hv_conv : ∀ v : C.core, ∃ lv : ℝ,
      Tendsto (fun m ↦ ⟪u (φ m), C.embed (φ m) v⟫_ℝ) atTop (𝓝 lv) := by
    intro v
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    have hδ : 0 < ε / (4 * (B + 1)) := div_pos hε (by positivity)
    obtain ⟨k, hk⟩ := hd_approx v hδ
    have hnorm_ev : ∀ᶠ m in atTop,
        ‖C.embed (φ m) (v - d k)‖ < ε / (4 * (B + 1)) :=
      ((C.tendsto_norm_embed (v - d k)).comp hφ.tendsto_atTop).eventually (Iio_mem_nhds hk)
    have hdk_cauchy := Metric.cauchySeq_iff.mp (hd_conv k).cauchySeq (ε / 2) (half_pos hε)
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hnorm_ev
    obtain ⟨N₂, hN₂⟩ := hdk_cauchy
    refine ⟨max N₁ N₂, fun m hm m' hm' ↦ ?_⟩
    have hm₁ := hN₁ m ((le_max_left _ _).trans hm)
    have hm'₁ := hN₁ m' ((le_max_left _ _).trans hm')
    have hmm' := hN₂ m ((le_max_right _ _).trans hm) m' ((le_max_right _ _).trans hm')
    rw [Real.dist_eq] at hmm' ⊢
    have herr : ∀ j, ‖C.embed (φ j) (v - d k)‖ < ε / (4 * (B + 1)) →
        |⟪u (φ j), C.embed (φ j) v⟫_ℝ - ⟪u (φ j), C.embed (φ j) (d k)⟫_ℝ| < ε / 4 := by
      intro j hj
      rw [← inner_sub_right, ← map_sub]
      calc
        |⟪u (φ j), C.embed (φ j) (v - d k)⟫_ℝ| ≤ ‖u (φ j)‖ * ‖C.embed (φ j) (v - d k)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ (B + 1) * ‖C.embed (φ j) (v - d k)‖ :=
          mul_le_mul_of_nonneg_right ((hB (φ j)).trans (by linarith)) (norm_nonneg _)
        _ < (B + 1) * (ε / (4 * (B + 1))) := mul_lt_mul_of_pos_left hj (by positivity)
        _ = ε / 4 := by field_simp
    have h₁ := herr m hm₁
    have h₂ := herr m' hm'₁
    have htri₁ := abs_sub_le ⟪u (φ m), C.embed (φ m) v⟫_ℝ ⟪u (φ m), C.embed (φ m) (d k)⟫_ℝ
      ⟪u (φ m'), C.embed (φ m') v⟫_ℝ
    have htri₂ := abs_sub_le ⟪u (φ m), C.embed (φ m) (d k)⟫_ℝ
      ⟪u (φ m'), C.embed (φ m') (d k)⟫_ℝ ⟪u (φ m'), C.embed (φ m') v⟫_ℝ
    rw [abs_sub_comm ⟪u (φ m'), C.embed (φ m') (d k)⟫_ℝ] at htri₂
    linarith
  choose L₀ hL₀ using hv_conv
  have hL₀_add : ∀ v w : C.core, L₀ (v + w) = L₀ v + L₀ w := fun v w ↦
    tendsto_nhds_unique (hL₀ (v + w)) <| by
      simpa [map_add, inner_add_right] using (hL₀ v).add (hL₀ w)
  have hL₀_smul : ∀ (c : ℝ) (v : C.core), L₀ (c • v) = c * L₀ v := fun c v ↦
    tendsto_nhds_unique (hL₀ (c • v)) <| by
      simpa [map_smul, real_inner_smul_right] using (hL₀ v).const_mul c
  have hL₀_sub : ∀ v w : C.core, L₀ (v - w) = L₀ v - L₀ w := fun v w ↦ by
    have h := hL₀_add (v - w) w
    rw [sub_add_cancel] at h
    linarith
  have hLbdd : ∀ v : C.core, |L₀ v| ≤ B * ‖(v : H)‖ := by
    intro v
    have hlim_abs : Tendsto (fun m ↦ |⟪u (φ m), C.embed (φ m) v⟫_ℝ|) atTop (𝓝 |L₀ v|) :=
      (hL₀ v).abs
    have hlim_rhs : Tendsto (fun m ↦ B * ‖C.embed (φ m) v‖) atTop (𝓝 (B * ‖(v : H)‖)) :=
      ((C.tendsto_norm_embed v).comp hφ.tendsto_atTop).const_mul B
    exact le_of_tendsto_of_tendsto hlim_abs hlim_rhs (Filter.Eventually.of_forall fun m ↦
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (hB (φ m)) (norm_nonneg _)))
  have hLext_ex : ∀ x : H, ∃ lx : ℝ, ∀ w : ℕ → C.core,
      Tendsto (fun n ↦ (w n : H)) atTop (𝓝 x) → Tendsto (fun n ↦ L₀ (w n)) atTop (𝓝 lx) := by
    intro x
    obtain ⟨w₀, hw₀_conv⟩ := exists_core_seq_tendsto C x
    have hw₀_cauchy : CauchySeq (fun n ↦ L₀ (w₀ n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hw₀_conv.cauchySeq (ε / (B + 1))
        (div_pos hε (by positivity))
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hmn := hN m hm n hn
      rw [dist_eq_norm] at hmn
      rw [Real.dist_eq, ← hL₀_sub]
      calc
        |L₀ (w₀ m - w₀ n)| ≤ B * ‖(w₀ m : H) - (w₀ n : H)‖ := hLbdd (w₀ m - w₀ n)
        _ ≤ (B + 1) * ‖(w₀ m : H) - (w₀ n : H)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hmn (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    obtain ⟨lx, hlx⟩ := cauchySeq_tendsto_of_complete hw₀_cauchy
    refine ⟨lx, fun w hw ↦ ?_⟩
    have hdiff : Tendsto (fun n ↦ L₀ (w n) - L₀ (w₀ n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hw_diff : Tendsto (fun n ↦ (w n : H) - (w₀ n : H)) atTop (𝓝 0) := by
        simpa using hw.sub hw₀_conv
      filter_upwards [hw_diff.eventually
        (Metric.ball_mem_nhds 0 (div_pos hε (by positivity : 0 < B + 1)))] with n hn
      rw [dist_eq_norm, sub_zero] at hn
      rw [Real.dist_eq, sub_zero, ← hL₀_sub]
      calc
        |L₀ (w n - w₀ n)| ≤ B * ‖(w n : H) - (w₀ n : H)‖ := hLbdd (w n - w₀ n)
        _ ≤ (B + 1) * ‖(w n : H) - (w₀ n : H)‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (B + 1) * (ε / (B + 1)) := mul_lt_mul_of_pos_left hn (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    simpa using hdiff.add hlx
  choose Lfun hLfun using hLext_ex
  have hLfun_core : ∀ v : C.core, Lfun (v : H) = L₀ v := fun v ↦
    tendsto_nhds_unique (hLfun (v : H) (fun _ ↦ v) tendsto_const_nhds) tendsto_const_nhds
  let LextLin : H →ₗ[ℝ] ℝ :=
    { toFun := Lfun
      map_add' := fun x y ↦ by
        obtain ⟨wx, hwx⟩ := exists_core_seq_tendsto C x
        obtain ⟨wy, hwy⟩ := exists_core_seq_tendsto C y
        exact tendsto_nhds_unique (hLfun (x + y) (fun n ↦ wx n + wy n) (hwx.add hwy))
          (by simpa [hL₀_add] using (hLfun x wx hwx).add (hLfun y wy hwy))
      map_smul' := fun c x ↦ by
        obtain ⟨wx, hwx⟩ := exists_core_seq_tendsto C x
        exact tendsto_nhds_unique (hLfun (c • x) (fun n ↦ c • wx n) (hwx.const_smul c))
          (by simpa [hL₀_smul] using (hLfun x wx hwx).const_mul c) }
  let Lext : StrongDual ℝ H := LextLin.mkContinuous B fun x ↦ by
    obtain ⟨wx, hwx⟩ := exists_core_seq_tendsto C x
    exact le_of_tendsto_of_tendsto (hLfun x wx hwx).abs
      (hwx.norm.const_mul B) (Filter.Eventually.of_forall fun n ↦ hLbdd (wx n))
  let u₀ : H := (InnerProductSpace.toDual ℝ H).symm Lext
  refine ⟨φ, hφ, u₀, (C.subseq hφ).tendstoWeak_iff_bounded_and_embed _ _ |>.mpr
    ⟨⟨B, fun m ↦ hB (φ m)⟩, fun v ↦ ?_⟩⟩
  have heq : ⟪u₀, (v : H)⟫_ℝ = L₀ v := by
    calc
      ⟪u₀, (v : H)⟫_ℝ = Lext (v : H) := InnerProductSpace.toDual_symm_apply
      _ = Lfun (v : H) := rfl
      _ = L₀ v := hLfun_core v
  exact heq ▸ hL₀ v

end HilbertConvergenceAPI

end Variational
