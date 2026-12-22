module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# Local-to-Global Convexity and Tietze's Theorem

This module formalizes Tietze's 1928 local-to-global convexity theorem
(*Über Konvexität im Kleinen und im Großen*, Math. Z. 28 (1928), 697–707, Satz 1)
in an arbitrary real normed vector space `E`, without any finite-dimensionality assumption:
every closed, connected, locally convex subset of `E` is globally convex.

The proof proceeds through two clean, elementary stages:

1. **Two-segment shortening (`Convex.segment_subset_of_two_segments`)**: if `K ⊆ E` is closed and
   locally convex and contains both `[a, b]` and `[b, c]`, then `K` contains `[a, c]`. Applying
   the Lebesgue number lemma to the compact segment `[a, p(t*)]` at the supremum parameter `t*`
   and constructing a dyadic polygonal ladder inside uniform convexity balls produces a strictly
   larger parameter `t₂ > t*` whose segment `[a, p(t₂)]` remains in `K`, forcing `t* = 1`.
2. **Polygonal connectivity and global convexity
   (`Convex.convex_of_isClosed_isConnected_isLocallyConvexSet`)**: for any fixed basepoint `x₀ ∈ K`,
   the set of points reachable from `x₀` by a finite polygonal chain of line segments contained in
   `K` is nonempty and clopen in `K` by local convexity, hence equals `K` by connectedness.
   Induction on the chain length via `Convex.segment_subset_of_two_segments` yields global
   convexity.

We also supply non-vacuity and hypothesis-sharpness witnesses showing that closed balls satisfy
local convexity, while neither connectedness nor closedness can be dropped from Tietze's theorem.

## Main declarations

- `Convex.IsLocallyConvexSet`: local convexity predicate for subsets of a real normed space.
- `Convex.isLocallyConvexSet_def`, `Convex.isLocallyConvexSet_iff`: definitional and simp/grind
  characterizations of `Convex.IsLocallyConvexSet`.
- `Convex.isLocallyConvexSet`: every globally convex set is locally convex.
- `Convex.segment_subset_of_two_segments`: two-segment shortening lemma for closed locally convex
  sets.
- `Convex.convex_of_isClosed_isConnected_isLocallyConvexSet`: Tietze's local-to-global convexity
  theorem in real normed spaces.
- `Convex.convex_iff_isLocallyConvexSet_of_isClosed_isConnected`: equivalence between global and
  local convexity for closed connected subsets of a real normed space.
- `Convex.isLocallyConvexSet_closedBall`: non-vacuity witness showing that every closed ball is
  locally convex.
- `Convex.not_convex_of_not_isConnected_isLocallyConvexSet`: sharpness witness showing that
  connectedness cannot be dropped (`[0, 1] ∪ [2, 3] ⊆ ℝ`).
- `Convex.not_convex_of_not_isClosed_isLocallyConvexSet`: sharpness witness showing that
  closedness cannot be dropped (`{0}ᶜ ⊆ ℝ²`).

## References

* J. Haddad, *Planar radial mean bodies are convex*, arXiv:2412.01475 (2024) (source licensed
  under CC BY 4.0).
-/

public section

namespace Convex

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A subset `K` of a real normed space is *locally convex* if every point `x ∈ K` admits an open
metric ball `Metric.ball x ε` (`ε > 0`) whose intersection with `K` is convex. -/
def IsLocallyConvexSet (K : Set E) : Prop :=
  ∀ x ∈ K, ∃ ε > 0, Convex ℝ (Metric.ball x ε ∩ K)

/-- Unfolding lemma for `Convex.IsLocallyConvexSet`. -/
theorem isLocallyConvexSet_def {K : Set E} :
    IsLocallyConvexSet K ↔ ∀ x ∈ K, ∃ ε > 0, Convex ℝ (Metric.ball x ε ∩ K) :=
  Iff.rfl

/-- Characterization of local convexity of a subset of a real normed space. -/
@[simp, grind =]
theorem isLocallyConvexSet_iff {K : Set E} :
    IsLocallyConvexSet K ↔ ∀ x ∈ K, ∃ ε > 0, Convex ℝ (Metric.ball x ε ∩ K) :=
  Iff.rfl

/-- Every globally convex subset of a real normed space is locally convex. -/
theorem isLocallyConvexSet {K : Set E} (hK : Convex ℝ K) : IsLocallyConvexSet K :=
  fun x _ ↦ ⟨1, one_pos, (convex_ball x 1).inter hK⟩

/-- Every closed ball in a real normed space is locally convex. -/
theorem isLocallyConvexSet_closedBall (x : E) (r : ℝ) :
    IsLocallyConvexSet (Metric.closedBall x r) :=
  (convex_closedBall x r).isLocallyConvexSet

/-- Convex combination of three points in a convex set. -/
private lemma mem_of_convex_combo_three {S : Set E} (hS : Convex ℝ S)
    {p q r : E} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hsum : a + b + c = 1) :
    a • p + b • q + c • r ∈ S := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hc1 : c = 1 := by linarith
    simpa [ha0, hb0, hc1] using hr
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm hab)
    have hmid : (a / (a + b)) • p + (b / (a + b)) • q ∈ S := by
      refine hS hp hq (div_nonneg ha hab_pos.le) (div_nonneg hb hab_pos.le) ?_
      field_simp [hab_pos.ne']
    have hres := hS hmid hr hab_pos.le hc hsum
    have heq : (a + b) • ((a / (a + b)) • p + (b / (a + b)) • q) + c • r =
        a • p + b • q + c • r := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hab_pos.ne',
        mul_div_cancel₀ _ hab_pos.ne']
    rwa [heq] at hres

/-- A uniform convexity radius along a compact subset of a locally convex set, obtained from the
Lebesgue number lemma. -/
private lemma exists_uniform_convex_ball_radius {K S : Set E}
    (hloc : IsLocallyConvexSet K) (hS_compact : IsCompact S) (hSK : S ⊆ K) :
    ∃ r > 0, ∀ z ∈ S, Convex ℝ (Metric.ball z r ∩ K) := by
  classical
  have hε : ∀ x : S, ∃ ε > 0, Convex ℝ (Metric.ball x.val ε ∩ K) :=
    fun x ↦ hloc x.val (hSK x.property)
  choose ε hε_pos hε_conv using hε
  have hopen : ∀ x : S, IsOpen (Metric.ball x.val (ε x)) := fun _ ↦ Metric.isOpen_ball
  have hcover : S ⊆ ⋃ x : S, Metric.ball x.val (ε x) := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hε_pos ⟨z, hz⟩)⟩
  obtain ⟨r, hr_pos, hr⟩ := lebesgue_number_lemma_of_metric hS_compact hopen hcover
  refine ⟨r, hr_pos, fun z hz ↦ ?_⟩
  obtain ⟨x, hx⟩ := hr z hz
  have hinter : Metric.ball z r ∩ K = Metric.ball z r ∩ (Metric.ball x.val (ε x) ∩ K) := by
    ext y
    constructor
    · intro ⟨hy1, hy2⟩
      exact ⟨hy1, hx hy1, hy2⟩
    · intro ⟨hy1, _, hy2⟩
      exact ⟨hy1, hy2⟩
  rw [hinter]
  exact (convex_ball z r).inter (hε_conv x)

/-- The set of parameters `t ∈ [0, 1]` for which the segment `[a, (1 - t) • b + t • c]` lies in a
closed set `K` is closed in `ℝ`. -/
private lemma isClosed_segment_param_set {K : Set E} (hclosed : IsClosed K) (a b c : E) :
    IsClosed {t ∈ Set.Icc (0 : ℝ) 1 | segment ℝ a ((1 - t) • b + t • c) ⊆ K} := by
  have hT_eq : {t ∈ Set.Icc (0 : ℝ) 1 | segment ℝ a ((1 - t) • b + t • c) ⊆ K} =
      Set.Icc (0 : ℝ) 1 ∩
        ⋂ s ∈ Set.Icc (0 : ℝ) 1,
          (fun t : ℝ ↦ (1 - s) • a + s • ((1 - t) • b + t • c)) ⁻¹' K := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro ⟨ht, hseg⟩
      refine ⟨ht, fun s hs ↦ hseg ?_⟩
      rw [segment_eq_image]
      exact ⟨s, hs, rfl⟩
    · intro ⟨ht, hmem⟩
      refine ⟨ht, ?_⟩
      rw [segment_eq_image]
      rintro _ ⟨s, hs, rfl⟩
      exact hmem s hs
  rw [hT_eq]
  refine isClosed_Icc.inter (isClosed_biInter fun s _ ↦ hclosed.preimage ?_)
  fun_prop

/-- Downward dyadic ladder step: inside uniform convexity balls of radius `r` along `[a, a + e1]`,
if `a + e1 + e2 ∈ K`, `‖e1‖ / N < r / 3`, and `‖e2‖ < r / 2`, then every dyadic ladder point
`a + (k / N) • e1 + (1 / 2) ^ (N - k) • e2` (`1 ≤ k ≤ N`) belongs to `K`. -/
private lemma dyadic_ladder_mem {K : Set E} {a e1 e2 : E} {r : ℝ} {N : ℕ}
    (hr_pos : 0 < r) (hN_ge : 2 ≤ N)
    (he1_bound : ‖e1‖ / (N : ℝ) < r / 3) (he2_bound : ‖e2‖ < r / 2)
    (hseg : segment ℝ a (a + e1) ⊆ K)
    (hr_conv : ∀ z ∈ segment ℝ a (a + e1), Convex ℝ (Metric.ball z r ∩ K))
    (htip : a + e1 + e2 ∈ K) :
    ∀ (k : ℕ), 1 ≤ k → k ≤ N →
      a + ((k : ℝ) / (N : ℝ)) • e1 + ((1 / 2 : ℝ) ^ (N - k)) • e2 ∈ K := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith
  let v : ℕ → E := fun k ↦ a + ((k : ℝ) / (N : ℝ)) • e1
  let w : ℕ → E := fun k ↦ a + ((k : ℝ) / (N : ℝ)) • e1 + ((1 / 2 : ℝ) ^ (N - k)) • e2
  have hv_mem_seg : ∀ {k : ℕ}, k ≤ N → v k ∈ segment ℝ a (a + e1) := by
    intro k hk
    rw [segment_eq_image]
    refine ⟨(k : ℝ) / (N : ℝ), ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩, ?_⟩
    dsimp [v]
    module
  have hw_dist : ∀ {k : ℕ}, w k ∈ Metric.ball (v k) r := by
    intro k
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w k - v k = ((1 / 2 : ℝ) ^ (N - k)) • e2 := by
      dsimp [w, v]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ (N - k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      (1 / 2 : ℝ) ^ (N - k) * ‖e2‖ ≤ 1 * ‖e2‖ := by gcongr
      _ = ‖e2‖ := one_mul _
      _ < r / 2 := he2_bound
      _ < r := by linarith
  have hv_prev2_dist : ∀ {k : ℕ}, 2 ≤ k → v (k - 2) ∈ Metric.ball (v k) r := by
    intro k hk
    rw [Metric.mem_ball, dist_eq_norm]
    have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk]
      norm_num
    have hsub : v (k - 2) - v k = (-(2 / (N : ℝ))) • e1 := by
      dsimp [v]
      rw [hk_cast]
      have hcoef : ((k : ℝ) - 2) / (N : ℝ) - (k : ℝ) / (N : ℝ) = -(2 / (N : ℝ)) := by ring
      calc
        a + (((k : ℝ) - 2) / (N : ℝ)) • e1 - (a + ((k : ℝ) / (N : ℝ)) • e1)
            = (((k : ℝ) - 2) / (N : ℝ) - (k : ℝ) / (N : ℝ)) • e1 := by module
        _ = (-(2 / (N : ℝ))) • e1 := by rw [hcoef]
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc
      2 / (N : ℝ) * ‖e1‖ = 2 * (‖e1‖ / (N : ℝ)) := by ring
      _ < 2 * (r / 3) := by gcongr
      _ < r := by linarith
  have hw_down : ∀ d : ℕ, d ≤ N - 1 → w (N - d) ∈ K := by
    intro d
    induction d with
    | zero =>
      intro _
      have hwN : w N = a + e1 + e2 := by
        dsimp [w]
        rw [div_self hN_pos.ne', Nat.sub_self, pow_zero]
        module
      simpa [hwN] using htip
    | succ d ih =>
      intro hd
      have hwk : w (N - d) ∈ K := ih (Nat.le_of_succ_le hd)
      set k : ℕ := N - d
      have hk_le : k ≤ N := Nat.sub_le N d
      have hk_ge2 : 2 ≤ k := by omega
      have hk_pred : N - (d + 1) = k - 1 := by omega
      rw [hk_pred]
      have hvk_conv : Convex ℝ (Metric.ball (v k) r ∩ K) := hr_conv (v k) (hv_mem_seg hk_le)
      have hv_k2_in : v (k - 2) ∈ Metric.ball (v k) r ∩ K :=
        ⟨hv_prev2_dist hk_ge2, hseg (hv_mem_seg (by omega))⟩
      have hwk_in : w k ∈ Metric.ball (v k) r ∩ K := ⟨hw_dist, hwk⟩
      have hmid_in : (1 / 2 : ℝ) • v (k - 2) + (1 / 2 : ℝ) • w k ∈ Metric.ball (v k) r ∩ K :=
        hvk_conv hv_k2_in hwk_in (by norm_num) (by norm_num) (by norm_num)
      have hmid_eq : (1 / 2 : ℝ) • v (k - 2) + (1 / 2 : ℝ) • w k = w (k - 1) := by
        have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
          rw [Nat.cast_sub hk_ge2]
          norm_num
        have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k)]
          norm_num
        have hpow_step : N - (k - 1) = (N - k) + 1 := by omega
        dsimp [v, w]
        rw [hk2_cast, hk1_cast, hpow_step, pow_succ]
        have hc1 : (1 / 2 : ℝ) * (((k : ℝ) - 2) / (N : ℝ)) +
            (1 / 2 : ℝ) * ((k : ℝ) / (N : ℝ)) = ((k : ℝ) - 1) / (N : ℝ) := by ring
        have hc2 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N - k) = (1 / 2 : ℝ) ^ (N - k) * (1 / 2 : ℝ) := by
          ring
        calc
          (1 / 2 : ℝ) • (a + (((k : ℝ) - 2) / (N : ℝ)) • e1) +
              (1 / 2 : ℝ) • (a + ((k : ℝ) / (N : ℝ)) • e1 + ((1 / 2 : ℝ) ^ (N - k)) • e2)
              = ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • a +
                ((1 / 2 : ℝ) * (((k : ℝ) - 2) / (N : ℝ)) +
                  (1 / 2 : ℝ) * ((k : ℝ) / (N : ℝ))) • e1 +
                ((1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N - k)) • e2 := by module
          _ = a + (((k : ℝ) - 1) / (N : ℝ)) • e1 +
                ((1 / 2 : ℝ) ^ (N - k) * (1 / 2 : ℝ)) • e2 := by
            rw [hc1, hc2]
            module
      exact (hmid_eq ▸ hmid_in).2
  intro k hk1 hkN
  have hsub : N - (N - k) = k := Nat.sub_sub_self hkN
  have hle : N - k ≤ N - 1 := by omega
  simpa [w, hsub] using hw_down (N - k) hle

/-- Given a dyadic ladder inside `K`, the perturbed segment `[a, a + e1 + (1 / 2) ^ N • e2]` is
contained in `K`. -/
private lemma segment_extension_of_dyadic_ladder {K : Set E} {a e1 e2 : E} {r : ℝ} {N : ℕ}
    (hr_pos : 0 < r) (hN_ge : 2 ≤ N)
    (he1_bound : ‖e1‖ / (N : ℝ) < r / 3) (he2_bound : ‖e2‖ < r / 2)
    (hseg : segment ℝ a (a + e1) ⊆ K)
    (hr_conv : ∀ z ∈ segment ℝ a (a + e1), Convex ℝ (Metric.ball z r ∩ K))
    (hladder : ∀ (k : ℕ), 1 ≤ k → k ≤ N →
      a + ((k : ℝ) / (N : ℝ)) • e1 + ((1 / 2 : ℝ) ^ (N - k)) • e2 ∈ K) :
    segment ℝ a (a + e1 + ((1 / 2 : ℝ) ^ N) • e2) ⊆ K := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith
  let lam : ℝ := (1 / 2 : ℝ) ^ N
  let v : ℕ → E := fun k ↦ a + ((k : ℝ) / (N : ℝ)) • e1
  let w : ℕ → E := fun k ↦ a + ((k : ℝ) / (N : ℝ)) • e1 + ((1 / 2 : ℝ) ^ (N - k)) • e2
  have hv_mem_seg : ∀ {k : ℕ}, k ≤ N → v k ∈ segment ℝ a (a + e1) := by
    intro k hk
    rw [segment_eq_image]
    refine ⟨(k : ℝ) / (N : ℝ), ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le,
      (div_le_one hN_pos).mpr (by exact_mod_cast hk)⟩, ?_⟩
    dsimp [v]
    module
  have hw_dist : ∀ {k : ℕ}, w k ∈ Metric.ball (v k) r := by
    intro k
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w k - v k = ((1 / 2 : ℝ) ^ (N - k)) • e2 := by
      dsimp [w, v]
      module
    rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ (N - k) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc
      (1 / 2 : ℝ) ^ (N - k) * ‖e2‖ ≤ 1 * ‖e2‖ := by gcongr
      _ = ‖e2‖ := one_mul _
      _ < r / 2 := he2_bound
      _ < r := by linarith
  have hv_prev2_dist : ∀ {k : ℕ}, 2 ≤ k → v (k - 2) ∈ Metric.ball (v k) r := by
    intro k hk
    rw [Metric.mem_ball, dist_eq_norm]
    have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk]
      norm_num
    have hsub : v (k - 2) - v k = (-(2 / (N : ℝ))) • e1 := by
      dsimp [v]
      rw [hk_cast]
      have hcoef : ((k : ℝ) - 2) / (N : ℝ) - (k : ℝ) / (N : ℝ) = -(2 / (N : ℝ)) := by ring
      calc
        a + (((k : ℝ) - 2) / (N : ℝ)) • e1 - (a + ((k : ℝ) / (N : ℝ)) • e1)
            = (((k : ℝ) - 2) / (N : ℝ) - (k : ℝ) / (N : ℝ)) • e1 := by module
        _ = (-(2 / (N : ℝ))) • e1 := by rw [hcoef]
    rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
    calc
      2 / (N : ℝ) * ‖e1‖ = 2 * (‖e1‖ / (N : ℝ)) := by ring
      _ < 2 * (r / 3) := by gcongr
      _ < r := by linarith
  rw [segment_eq_image]
  rintro _ ⟨x, ⟨hx0, hx1⟩, rfl⟩
  dsimp only
  have hpt : (1 - x) • a + x • (a + e1 + lam • e2) = a + x • e1 + (lam * x) • e2 := by
    module
  rw [hpt]
  by_cases hx_small : x ≤ 1 / (N : ℝ)
  · have hv1_conv : Convex ℝ (Metric.ball (v 1) r ∩ K) :=
      hr_conv (v 1) (hv_mem_seg (by omega))
    have hv0_dist : v 0 ∈ Metric.ball (v 1) r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : v 0 - v 1 = (-(1 / (N : ℝ))) • e1 := by
        dsimp [v]
        simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_smul, add_zero]
        module
      rw [hsub, norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      calc
        1 / (N : ℝ) * ‖e1‖ = ‖e1‖ / (N : ℝ) := by ring
        _ < r / 3 := he1_bound
        _ < r := by linarith
    have hv0_in : v 0 ∈ Metric.ball (v 1) r ∩ K := ⟨hv0_dist, hseg (hv_mem_seg (Nat.zero_le N))⟩
    have hv1_in : v 1 ∈ Metric.ball (v 1) r ∩ K :=
      ⟨Metric.mem_ball_self hr_pos, hseg (hv_mem_seg (by omega))⟩
    have hw1_in : w 1 ∈ Metric.ball (v 1) r ∩ K := ⟨hw_dist, hladder 1 le_rfl (by omega)⟩
    let a1 : ℝ := 1 - (N : ℝ) * x
    let a2 : ℝ := (N : ℝ) * x - x / 2
    let a3 : ℝ := x / 2
    have ha1 : 0 ≤ a1 := by
      dsimp [a1]
      have : (N : ℝ) * x ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hx_small hN_pos.le
        rwa [mul_one_div_cancel hN_pos.ne'] at this
      linarith
    have ha2 : 0 ≤ a2 := by
      dsimp [a2]
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
      nlinarith
    have ha3 : 0 ≤ a3 := by dsimp [a3]; linarith
    have hsum : a1 + a2 + a3 = 1 := by dsimp [a1, a2, a3]; ring
    have hcomb := mem_of_convex_combo_three hv1_conv hv0_in hv1_in hw1_in ha1 ha2 ha3 hsum
    have hpow1 : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (N - 1) = lam := by
      dsimp [lam]
      have hN1 : N = (N - 1) + 1 := by omega
      conv_rhs => rw [hN1, pow_succ]
      ring
    have hcomb_eq : a1 • v 0 + a2 • v 1 + a3 • w 1 = a + x • e1 + (lam * x) • e2 := by
      dsimp [a1, a2, a3, v, w]
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_smul, add_zero]
      have hc1 : ((N : ℝ) * x - x / 2) * (1 / (N : ℝ)) + (x / 2) * (1 / (N : ℝ)) = x := by
        field_simp [hN_pos.ne']
        ring
      have hc2 : (x / 2) * (1 / 2 : ℝ) ^ (N - 1) = lam * x := by
        rw [← hpow1]
        ring
      calc
        (1 - (N : ℝ) * x) • a + ((N : ℝ) * x - x / 2) • (a + (1 / (N : ℝ)) • e1) +
            (x / 2) • (a + (1 / (N : ℝ)) • e1 + ((1 / 2 : ℝ) ^ (N - 1)) • e2)
            = (1 - (N : ℝ) * x + ((N : ℝ) * x - x / 2) + x / 2) • a +
              (((N : ℝ) * x - x / 2) * (1 / (N : ℝ)) + (x / 2) * (1 / (N : ℝ))) • e1 +
              ((x / 2) * (1 / 2 : ℝ) ^ (N - 1)) • e2 := by module
        _ = a + x • e1 + (lam * x) • e2 := by
          rw [hc1, hc2]
          module
    exact (hcomb_eq ▸ hcomb).2
  · push Not at hx_small
    have hNx_gt1 : 1 < (N : ℝ) * x := by
      have := mul_lt_mul_of_pos_left hx_small hN_pos
      rwa [mul_one_div_cancel hN_pos.ne'] at this
    have hNx_leN : (N : ℝ) * x ≤ (N : ℝ) := by nlinarith
    let k : ℕ := min N (Nat.floor ((N : ℝ) * x) + 1)
    have hfl_ge1 : 1 ≤ Nat.floor ((N : ℝ) * x) := Nat.le_floor (by norm_num; exact hNx_gt1.le)
    have hk_ge2 : 2 ≤ k := by
      dsimp [k]
      exact le_min hN_ge (by omega)
    have hk_leN : k ≤ N := min_le_left _ _
    have hNx_ge_k1 : (k : ℝ) - 1 ≤ (N : ℝ) * x := by
      by_cases hle : Nat.floor ((N : ℝ) * x) + 1 ≤ N
      · have hk_eq : k = Nat.floor ((N : ℝ) * x) + 1 := min_eq_right hle
        rw [hk_eq]
        push_cast
        have := Nat.floor_le (by positivity : (0 : ℝ) ≤ (N : ℝ) * x)
        linarith
      · have hk_eq : k = N := min_eq_left (by omega)
        have hfl_geN : N ≤ Nat.floor ((N : ℝ) * x) := by omega
        have hN_le_Nx : (N : ℝ) ≤ (N : ℝ) * x :=
          (Nat.cast_le.mpr hfl_geN).trans (Nat.floor_le (by positivity))
        rw [hk_eq]
        linarith
    have hNx_le_k : (N : ℝ) * x ≤ (k : ℝ) := by
      by_cases hle : Nat.floor ((N : ℝ) * x) + 1 ≤ N
      · have hk_eq : k = Nat.floor ((N : ℝ) * x) + 1 := min_eq_right hle
        rw [hk_eq]
        push_cast
        exact (Nat.lt_floor_add_one ((N : ℝ) * x)).le
      · have hk_eq : k = N := min_eq_left (by omega)
        rw [hk_eq]
        exact hNx_leN
    have hvk_conv : Convex ℝ (Metric.ball (v k) r ∩ K) := hr_conv (v k) (hv_mem_seg hk_leN)
    have hv_k2_in : v (k - 2) ∈ Metric.ball (v k) r ∩ K :=
      ⟨hv_prev2_dist hk_ge2, hseg (hv_mem_seg (by omega))⟩
    have hvk_in : v k ∈ Metric.ball (v k) r ∩ K :=
      ⟨Metric.mem_ball_self hr_pos, hseg (hv_mem_seg hk_leN)⟩
    have hwk_in : w k ∈ Metric.ball (v k) r ∩ K := ⟨hw_dist, hladder k (by omega) hk_leN⟩
    let a1 : ℝ := ((k : ℝ) - (N : ℝ) * x) / 2
    let a3 : ℝ := x * (1 / 2 : ℝ) ^ k
    let a2 : ℝ := 1 - a1 - a3
    have ha1 : 0 ≤ a1 := by dsimp [a1]; linarith
    have ha1_le : a1 ≤ 1 / 2 := by dsimp [a1]; linarith
    have ha3 : 0 ≤ a3 := by dsimp [a3]; positivity
    have ha3_le : a3 ≤ 1 / 4 := by
      dsimp [a3]
      have hpow_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk_ge2
      calc
        x * (1 / 2 : ℝ) ^ k ≤ 1 * (1 / 2 : ℝ) ^ 2 := by gcongr
        _ = 1 / 4 := by norm_num
    have ha2 : 0 ≤ a2 := by dsimp [a2]; linarith
    have hsum : a1 + a2 + a3 = 1 := by dsimp [a2]; ring
    have hcomb := mem_of_convex_combo_three hvk_conv hv_k2_in hvk_in hwk_in ha1 ha2 ha3 hsum
    have hpow_k : (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ (N - k) = lam := by
      dsimp [lam]
      rw [← pow_add, Nat.add_sub_of_le hk_leN]
    have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by
      rw [Nat.cast_sub hk_ge2]
      norm_num
    have hcomb_eq : a1 • v (k - 2) + a2 • v k + a3 • w k = a + x • e1 + (lam * x) • e2 := by
      dsimp [v, w]
      rw [hk2_cast]
      have hc0 : a1 + a2 + a3 = 1 := hsum
      have hc1 : a1 * (((k : ℝ) - 2) / (N : ℝ)) + a2 * ((k : ℝ) / (N : ℝ)) +
          a3 * ((k : ℝ) / (N : ℝ)) = x := by
        have h23 : a2 + a3 = 1 - a1 := by dsimp [a2]; ring
        calc
          a1 * (((k : ℝ) - 2) / (N : ℝ)) + a2 * ((k : ℝ) / (N : ℝ)) +
              a3 * ((k : ℝ) / (N : ℝ))
              = a1 * (((k : ℝ) - 2) / (N : ℝ)) + (a2 + a3) * ((k : ℝ) / (N : ℝ)) := by ring
          _ = a1 * (((k : ℝ) - 2) / (N : ℝ)) + (1 - a1) * ((k : ℝ) / (N : ℝ)) := by rw [h23]
          _ = ((k : ℝ) - 2 * a1) / (N : ℝ) := by ring
          _ = ((N : ℝ) * x) / (N : ℝ) := by dsimp [a1]; ring
          _ = x := mul_div_cancel_left₀ x hN_pos.ne'
      have hc2 : a3 * (1 / 2 : ℝ) ^ (N - k) = lam * x := by
        dsimp [a3]
        rw [mul_assoc, hpow_k, mul_comm]
      calc
        a1 • (a + (((k : ℝ) - 2) / (N : ℝ)) • e1) +
            a2 • (a + ((k : ℝ) / (N : ℝ)) • e1) +
            a3 • (a + ((k : ℝ) / (N : ℝ)) • e1 + ((1 / 2 : ℝ) ^ (N - k)) • e2)
            = (a1 + a2 + a3) • a +
              (a1 * (((k : ℝ) - 2) / (N : ℝ)) + a2 * ((k : ℝ) / (N : ℝ)) +
                a3 * ((k : ℝ) / (N : ℝ))) • e1 +
              (a3 * (1 / 2 : ℝ) ^ (N - k)) • e2 := by module
        _ = a + x • e1 + (lam * x) • e2 := by
          rw [hc0, hc1, hc2, one_smul]
    exact (hcomb_eq ▸ hcomb).2

/-- Two-segment shortening lemma: if `K` is a closed locally convex subset of a real normed space
containing both line segments `[a, b]` and `[b, c]`, then `K` contains the segment `[a, c]`. -/
theorem segment_subset_of_two_segments {K : Set E}
    (hclosed : IsClosed K) (hloc : IsLocallyConvexSet K)
    {a b c : E} (hab : segment ℝ a b ⊆ K) (hbc : segment ℝ b c ⊆ K) :
    segment ℝ a c ⊆ K := by
  let p : ℝ → E := fun t ↦ (1 - t) • b + t • c
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | segment ℝ a (p t) ⊆ K}
  have hp_mem : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → p t ∈ K := by
    intro t ht
    exact hbc (by rw [segment_eq_image]; exact ⟨t, ht, rfl⟩)
  have h0_mem : (0 : ℝ) ∈ T := ⟨⟨le_refl 0, zero_le_one⟩, by simpa [p] using hab⟩
  have hT_nonempty : T.Nonempty := ⟨0, h0_mem⟩
  have hT_bdd : BddAbove T := ⟨1, fun t ht ↦ ht.1.2⟩
  have hT_closed : IsClosed T := isClosed_segment_param_set hclosed a b c
  set tstar : ℝ := sSup T
  have htstar_mem : tstar ∈ T := hT_closed.csSup_mem hT_nonempty hT_bdd
  have htstar_ge : 0 ≤ tstar := htstar_mem.1.1
  have htstar_le : tstar ≤ 1 := htstar_mem.1.2
  suffices h1 : tstar = 1 by
    have hseg := htstar_mem.2
    simpa [p, h1] using hseg
  by_contra hne
  have htstar_lt : tstar < 1 := lt_of_le_of_ne htstar_le hne
  have hS_compact : IsCompact (segment ℝ a (p tstar)) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨r, hr_pos, hr_conv⟩ :=
    exists_uniform_convex_ball_radius hloc hS_compact htstar_mem.2
  let e1 : E := p tstar - a
  have hae1 : a + e1 = p tstar := by dsimp [e1]; abel
  obtain ⟨N0, hN0⟩ := exists_nat_gt (3 * ‖e1‖ / r)
  let N : ℕ := max 2 N0
  have hN_ge : 2 ≤ N := le_max_left 2 N0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    linarith
  have he1_bound : ‖e1‖ / (N : ℝ) < r / 3 := by
    have hN_gt : 3 * ‖e1‖ / r < (N : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast le_max_right 2 N0)
    have h1 : 3 * ‖e1‖ < (N : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN_gt
    rw [div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  let δ : ℝ := min (1 - tstar) (r / (2 * (‖c - b‖ + 1)))
  have hδ_pos : 0 < δ := by
    refine lt_min (by linarith) ?_
    have hden : 0 < 2 * (‖c - b‖ + 1) := by positivity
    exact div_pos hr_pos hden
  let t1 : ℝ := tstar + δ
  have ht1_gt : tstar < t1 := by dsimp [t1]; linarith
  have ht1_le : t1 ≤ 1 := by
    dsimp [t1, δ]
    have := min_le_left (1 - tstar) (r / (2 * (‖c - b‖ + 1)))
    linarith
  let e2 : E := p t1 - p tstar
  have he2_eq : e2 = δ • (c - b) := by
    dsimp [e2, p, t1]
    module
  have he2_bound : ‖e2‖ < r / 2 := by
    rw [he2_eq, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hδ_le : δ ≤ r / (2 * (‖c - b‖ + 1)) := min_le_right _ _
    have hcb_lt : ‖c - b‖ < ‖c - b‖ + 1 := by linarith
    calc
      δ * ‖c - b‖ ≤ (r / (2 * (‖c - b‖ + 1))) * ‖c - b‖ := by gcongr
      _ < (r / (2 * (‖c - b‖ + 1))) * (‖c - b‖ + 1) := by gcongr
      _ = r / 2 := by
        have hpos : (‖c - b‖ + 1) ≠ 0 := by positivity
        field_simp [hpos]
  have htip : a + e1 + e2 ∈ K := by
    have htip_eq : a + e1 + e2 = p t1 := by dsimp [e1, e2]; abel
    rw [htip_eq]
    exact hp_mem ⟨by linarith, ht1_le⟩
  have hladder := dyadic_ladder_mem hr_pos hN_ge he1_bound he2_bound
    (hae1.symm ▸ htstar_mem.2) (hae1.symm ▸ hr_conv) htip
  let lam : ℝ := (1 / 2 : ℝ) ^ N
  have hlam_pos : 0 < lam := by positivity
  have hlam_le : lam ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let t2 : ℝ := (1 - lam) * tstar + lam * t1
  have ht2_gt : tstar < t2 := by dsimp [t2]; nlinarith
  have ht2_Icc : t2 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> dsimp [t2] <;> nlinarith
  have hp_t2 : p t2 = a + e1 + lam • e2 := by
    dsimp [p, t2, e1, e2]
    module
  have ht2_seg : segment ℝ a (p t2) ⊆ K := by
    rw [hp_t2]
    exact segment_extension_of_dyadic_ladder hr_pos hN_ge he1_bound he2_bound
      (hae1.symm ▸ htstar_mem.2) (hae1.symm ▸ hr_conv) hladder
  have ht2_le_sSup : t2 ≤ tstar := le_csSup hT_bdd ⟨ht2_Icc, ht2_seg⟩
  linarith

/-- Reachability inside `K` by a finite polygonal chain of line segments contained in `K`. -/
private inductive PolygonalReachable (K : Set E) : E → E → Prop
  | refl {x : E} (hx : x ∈ K) : PolygonalReachable K x x
  | step {x y z : E} (hxy : PolygonalReachable K x y) (hyz : segment ℝ y z ⊆ K) :
      PolygonalReachable K x z

private lemma polygonalReachable_segment_subset {K : Set E}
    (hclosed : IsClosed K) (hloc : IsLocallyConvexSet K)
    {x y : E} (h : PolygonalReachable K x y) : segment ℝ x y ⊆ K := by
  induction h with
  | refl hx =>
    simpa [segment_same] using hx
  | step _ hyz ih =>
    exact segment_subset_of_two_segments hclosed hloc ih hyz

/-- **Tietze's Local-to-Global Convexity Theorem**: every closed, connected, locally convex subset
of a real normed vector space is globally convex. -/
theorem convex_of_isClosed_isConnected_isLocallyConvexSet {K : Set E}
    (hclosed : IsClosed K) (hconn : IsConnected K) (hloc : IsLocallyConvexSet K) :
    Convex ℝ K := by
  rw [convex_iff_segment_subset]
  intro x hx y hy
  let U : Set E := {z ∈ K | PolygonalReachable K x z}
  let V : Set E := {z ∈ K | ¬ PolygonalReachable K x z}
  have hU_open : ∃ U' : Set E, IsOpen U' ∧ U = K ∩ U' := by
    let U' : Set E := ⋃ z ∈ U, ⋃ (ε : ℝ) (_ : 0 < ε) (_ : Convex ℝ (Metric.ball z ε ∩ K)),
      Metric.ball z ε
    refine ⟨U', isOpen_biUnion fun z _ ↦ isOpen_iUnion fun ε ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball, ?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨ε, hε, hconv⟩ := hloc w hw.1
      refine ⟨hw.1, ?_⟩
      simp only [U', Set.mem_iUnion]
      exact ⟨w, hw, ε, hε, hconv, Metric.mem_ball_self hε⟩
    · intro ⟨hwK, hwU'⟩
      simp only [U', Set.mem_iUnion] at hwU'
      obtain ⟨z, hzU, ε, hε, hconv, hwball⟩ := hwU'
      have hseg : segment ℝ z w ⊆ K := by
        have hsub : segment ℝ z w ⊆ Metric.ball z ε ∩ K :=
          hconv.segment_subset ⟨Metric.mem_ball_self hε, hzU.1⟩ ⟨hwball, hwK⟩
        exact hsub.trans Set.inter_subset_right
      exact ⟨hwK, PolygonalReachable.step hzU.2 hseg⟩
  have hV_open : ∃ V' : Set E, IsOpen V' ∧ V = K ∩ V' := by
    let V' : Set E := ⋃ z ∈ V, ⋃ (ε : ℝ) (_ : 0 < ε) (_ : Convex ℝ (Metric.ball z ε ∩ K)),
      Metric.ball z ε
    refine ⟨V', isOpen_biUnion fun z _ ↦ isOpen_iUnion fun ε ↦
      isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_ball, ?_⟩
    ext w
    constructor
    · intro hw
      obtain ⟨ε, hε, hconv⟩ := hloc w hw.1
      refine ⟨hw.1, ?_⟩
      simp only [V', Set.mem_iUnion]
      exact ⟨w, hw, ε, hε, hconv, Metric.mem_ball_self hε⟩
    · intro ⟨hwK, hwV'⟩
      simp only [V', Set.mem_iUnion] at hwV'
      obtain ⟨z, hzV, ε, hε, hconv, hwball⟩ := hwV'
      refine ⟨hwK, fun hreach ↦ hzV.2 ?_⟩
      have hseg : segment ℝ w z ⊆ K := by
        have hsub : segment ℝ w z ⊆ Metric.ball z ε ∩ K :=
          hconv.segment_subset ⟨hwball, hwK⟩ ⟨Metric.mem_ball_self hε, hzV.1⟩
        exact hsub.trans Set.inter_subset_right
      exact PolygonalReachable.step hreach hseg
  obtain ⟨U', hU'open, hU_eq⟩ := hU_open
  obtain ⟨V', hV'open, hV_eq⟩ := hV_open
  have hK_sub : K ⊆ U' ∪ V' := by
    intro w hw
    by_cases hreach : PolygonalReachable K x w
    · left
      have : w ∈ U := ⟨hw, hreach⟩
      rw [hU_eq] at this
      exact this.2
    · right
      have : w ∈ V := ⟨hw, hreach⟩
      rw [hV_eq] at this
      exact this.2
  have hdisj : K ∩ (U' ∩ V') = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hwK hwU' hwV'
    have hwU : w ∈ U := hU_eq.symm ▸ ⟨hwK, hwU'⟩
    have hwV : w ∈ V := hV_eq.symm ▸ ⟨hwK, hwV'⟩
    exact hwV.2 hwU.2
  have hxU' : x ∈ K ∩ U' := hU_eq.symm ▸ ⟨hx, PolygonalReachable.refl hx⟩
  have hK_sub_U' : K ⊆ U' := by
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected U' V' hU'open hV'open
        hK_sub hdisj with hU' | hV'
    · exact hU'
    · exfalso
      have hxV' : x ∈ V' := hV' hx
      have : x ∈ K ∩ (U' ∩ V') := ⟨hx, hxU'.2, hxV'⟩
      rw [hdisj] at this
      exact this
  have hyU : y ∈ U := hU_eq.symm ▸ ⟨hy, hK_sub_U' hy⟩
  exact polygonalReachable_segment_subset hclosed hloc hyU.2

/-- A closed connected subset of a real normed vector space is globally convex if and only if it is
locally convex. -/
theorem convex_iff_isLocallyConvexSet_of_isClosed_isConnected {K : Set E}
    (hclosed : IsClosed K) (hconn : IsConnected K) :
    Convex ℝ K ↔ IsLocallyConvexSet K :=
  ⟨fun h ↦ h.isLocallyConvexSet,
    fun hloc ↦ convex_of_isClosed_isConnected_isLocallyConvexSet hclosed hconn hloc⟩

end NormedSpace

section SharpnessWitnesses

/-- Hypothesis sharpness (connectedness cannot be dropped from Tietze's theorem): the set
`[0, 1] ∪ [2, 3] ⊆ ℝ` is closed and locally convex, yet neither connected nor convex. -/
theorem not_convex_of_not_isConnected_isLocallyConvexSet :
    let K : Set ℝ := Set.Icc (0 : ℝ) 1 ∪ Set.Icc (2 : ℝ) 3
    IsClosed K ∧ IsLocallyConvexSet K ∧ ¬ IsConnected K ∧ ¬ Convex ℝ K := by
  intro K
  have hclosed : IsClosed K := isClosed_Icc.union isClosed_Icc
  have hloc : IsLocallyConvexSet K := by
    intro x hx
    refine ⟨1 / 2, by norm_num, ?_⟩
    rcases hx with hx1 | hx2
    · have hinter : Metric.ball x (1 / 2) ∩ K = Metric.ball x (1 / 2) ∩ Set.Icc (0 : ℝ) 1 := by
        ext y
        simp only [K, Set.mem_inter_iff, Set.mem_union, Metric.mem_ball, Real.dist_eq, Set.mem_Icc]
        constructor
        · rintro ⟨hy, hy1 | hy2⟩
          · exact ⟨hy, hy1⟩
          · rw [abs_lt] at hy
            linarith [hx1.2, hy2.1]
        · rintro ⟨hy, hy1⟩
          exact ⟨hy, Or.inl hy1⟩
      rw [hinter]
      exact (convex_ball x (1 / 2)).inter (convex_Icc 0 1)
    · have hinter : Metric.ball x (1 / 2) ∩ K = Metric.ball x (1 / 2) ∩ Set.Icc (2 : ℝ) 3 := by
        ext y
        simp only [K, Set.mem_inter_iff, Set.mem_union, Metric.mem_ball, Real.dist_eq, Set.mem_Icc]
        constructor
        · rintro ⟨hy, hy1 | hy2⟩
          · rw [abs_lt] at hy
            linarith [hx2.1, hy1.2]
          · exact ⟨hy, hy2⟩
        · rintro ⟨hy, hy2⟩
          exact ⟨hy, Or.inr hy2⟩
      rw [hinter]
      exact (convex_ball x (1 / 2)).inter (convex_Icc 2 3)
  have hnot_convex : ¬ Convex ℝ K := by
    intro hconv
    have h0 : (0 : ℝ) ∈ K := Or.inl ⟨le_refl 0, zero_le_one⟩
    have h3 : (3 : ℝ) ∈ K := Or.inr ⟨by norm_num, le_refl 3⟩
    have hmid : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (3 : ℝ) ∈ K :=
      hconv h0 h3 (by norm_num) (by norm_num) (by norm_num)
    simp only [K, smul_eq_mul, Set.mem_union, Set.mem_Icc] at hmid
    rcases hmid with ⟨_, hle⟩ | ⟨hge, _⟩ <;> linarith
  have hnot_conn : ¬ IsConnected K := fun hconn ↦
    hnot_convex (convex_of_isClosed_isConnected_isLocallyConvexSet hclosed hconn hloc)
  exact ⟨hclosed, hloc, hnot_conn, hnot_convex⟩

/-- Hypothesis sharpness (closedness cannot be dropped from Tietze's theorem): the punctured plane
`{0}ᶜ ⊆ EuclideanSpace ℝ (Fin 2)` is connected and locally convex, yet neither closed nor
convex. -/
theorem not_convex_of_not_isClosed_isLocallyConvexSet :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2)))
    IsConnected K ∧ IsLocallyConvexSet K ∧ ¬ IsClosed K ∧ ¬ Convex ℝ K := by
  intro K
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hconn : IsConnected K := isConnected_compl_singleton_of_one_lt_rank hrank 0
  have hloc : IsLocallyConvexSet K := by
    intro x hx
    have hx_ne : x ≠ 0 := hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
    refine ⟨‖x‖, hnx, ?_⟩
    have hinter : Metric.ball x ‖x‖ ∩ K = Metric.ball x ‖x‖ := by
      refine Set.inter_eq_left.mpr fun y hy ↦ ?_
      intro hy0
      rw [Set.mem_singleton_iff] at hy0
      rw [Metric.mem_ball, hy0, dist_zero_left] at hy
      exact lt_irrefl _ hy
    rw [hinter]
    exact convex_ball x ‖x‖
  have hnot_convex : ¬ Convex ℝ K := by
    intro hconv
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    have he_ne : e ≠ 0 := by
      intro h0
      have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h0
      simp [e] at hcoord
    have he_mem : e ∈ K := he_ne
    have hne_mem : -e ∈ K := neg_ne_zero.mpr he_ne
    have hmid : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) ∈ K :=
      hconv he_mem hne_mem (by norm_num) (by norm_num) (by norm_num)
    have hzero : (1 / 2 : ℝ) • e + (1 / 2 : ℝ) • (-e) = 0 := by module
    rw [hzero] at hmid
    exact hmid rfl
  have hnot_closed : ¬ IsClosed K := fun hclosed ↦
    hnot_convex (convex_of_isClosed_isConnected_isLocallyConvexSet hclosed hconn hloc)
  exact ⟨hconn, hloc, hnot_closed, hnot_convex⟩

end SharpnessWitnesses

end Convex
