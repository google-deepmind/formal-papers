module

public import PaperLib.Dynamics.Amenable.MeanDimension
public import PaperLib.Dynamics.Amenable.Widim
public import PaperLib.Dynamics.Topological.Embedding

import PaperLib.Topology.Dimension.NobelingPontryagin
import Mathlib.Analysis.Subadditive
import TauCeti.GroupTheory.Amenable.Int

/-!
# Gromov Mean Dimension, Følner Equivalence, and Full Shifts

This module develops Gromov's metric formulation of mean topological dimension via Bowen–Dinaburg
dynamical metrics $\rho_n$ and $\rho_F$, proves subadditivity and Fekete convergence of
$\mathrm{widim}_\varepsilon(X, \rho_n) / n$, establishes metric independence, shifted-interval
Følner convergence, and equivalence with `MulAction.meanDim` for self-homeomorphisms of compact
metrizable spaces, and proves iterate/power scaling, dynamical embedding monotonicity, and exact
mean-dimension formulas for full shifts over $[0, 1]^D$ and $[0, 1]^\mathbb{N}$.

## Main declarations

- `Dynamics.dynDist`, `Dynamics.dynDistFinset`, `TopologicalSpace.IsCompatibleMetric.dynDist`,
  `TopologicalSpace.IsCompatibleMetric.dynDistFinset`,
  `Dynamics.widimWith_dynDistFinset_image_add_left`, `Dynamics.widimWith_dynDistFinset_union_le`:
  dynamical metrics $\rho_n$ and $\rho_F$, topological compatibility, shift invariance, and union
  subadditivity.
- `Dynamics.meanWidimWith`, `Metric.meanWidim`, `Dynamics.widimWith_dynDist_add_le`,
  `Dynamics.tendsto_widimWith_dynDist_div_atTop`, `Dynamics.le_meanWidimWith_of_subseq`:
  scale-$\varepsilon$ mean width dimension, subadditivity, and Fekete convergence.
- `Dynamics.meanDim`, `Dynamics.meanDim_eq_sSup_meanWidimWith`,
  `Dynamics.tendsto_meanWidimWith_nhdsGT_zero`,
  `Dynamics.tendsto_widimWith_dynDistFinset_Ico_div_atTop`,
  `Homeomorph.mulActionMultiplicativeInt`, `Dynamics.meanDim_homeomorph_eq_mulAction_meanDim`:
  Gromov mean dimension, metric independence, shifted-interval Følner convergence, and equivalence
  with `MulAction.meanDim`.
- `Dynamics.meanDim_of_isEmpty`, `Dynamics.meanDim_id`,
  `Dynamics.meanDim_eq_zero_of_coveringDim_lt_top`, `Dynamics.meanDim_le_of_semiconj_injective`,
  `Dynamics.DynamicalEmbedsIn.meanDim_le`, `Dynamics.IsTopologicallyConjugate.meanDim_eq`,
  `Dynamics.meanDim_iterate`, `Dynamics.meanDim_homeomorph_symm`,
  `Dynamics.meanDim_homeomorph_zpow`, `Dynamics.meanDim_twoSidedShift_le_coveringDim`,
  `Dynamics.meanDim_twoSidedShift_pi_unitInterval`, `Dynamics.meanDim_twoSidedShift_unitInterval`,
  `Dynamics.meanDim_twoSidedShift_nat_unitInterval`,
  `Dynamics.not_dynamicalEmbedsIn_twoSidedShift_pi_unitInterval_of_lt_meanDim`,
  `Dynamics.not_dynamicalEmbedsIn_twoSidedShift_unitInterval_of_one_lt_meanDim`.

## References

* Lei Jin, Yixiao Qiao, *The Hilbert cube contains a minimal subshift of full mean dimension*,
  arXiv:2102.10339 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set Topology
open scoped BigOperators ENNReal Pointwise

/-! ### Dynamical Bowen–Dinaburg metrics $\rho_n$ and $\rho_F$ -/

namespace Dynamics

section DynDist

variable {X : Type*}

/-- The forward $n$-step Bowen–Dinaburg dynamical distance
$\rho_n(x, x') = \max_{0 \le i < n} \rho(T^i x, T^i x')$ for $n > 0$, and $0$ for $n = 0$. -/
noncomputable def dynDist (T : X → X) (ρ : X → X → ℝ) (n : ℕ) (x x' : X) : ℝ :=
  if h : 0 < n then
    (Finset.range n).sup' (Finset.nonempty_range_iff.mpr h.ne') fun i ↦ ρ (T^[i] x) (T^[i] x')
  else 0

/-- Definitional formula for `Dynamics.dynDist`. -/
theorem dynDist_def (T : X → X) (ρ : X → X → ℝ) (n : ℕ) (x x' : X) :
    dynDist T ρ n x x' =
      if h : 0 < n then
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr h.ne') fun i ↦ ρ (T^[i] x) (T^[i] x')
      else 0 := rfl

/-- At $n = 0$, `Dynamics.dynDist` vanishes identically. -/
@[simp, grind =]
theorem dynDist_zero (T : X → X) (ρ : X → X → ℝ) (x x' : X) : dynDist T ρ 0 x x' = 0 := by
  simp [dynDist_def]

/-- At $n = 1$, `Dynamics.dynDist T ρ 1` recovers the base distance $\rho$. -/
@[simp, grind =]
theorem dynDist_one (T : X → X) (ρ : X → X → ℝ) (x x' : X) : dynDist T ρ 1 x x' = ρ x x' := by
  simp [dynDist_def]

/-- Explicit `Finset.sup'` formula for `Dynamics.dynDist` when $0 < n$. -/
theorem dynDist_eq_sup' (T : X → X) (ρ : X → X → ℝ) {n : ℕ} (hn : 0 < n) (x x' : X) :
    dynDist T ρ n x x' =
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne')
        fun i ↦ ρ (T^[i] x) (T^[i] x') :=
  dite_eq_left_of_eq_true (eq_true hn)

/-- Each iterate distance $\rho(T^i x, T^i x')$ with $i < n$ is bounded by `dynDist T ρ n x x'`. -/
theorem le_dynDist_of_lt (T : X → X) (ρ : X → X → ℝ) {i n : ℕ} (hi : i < n) (x x' : X) :
    ρ (T^[i] x) (T^[i] x') ≤ dynDist T ρ n x x' := by
  rw [dynDist_eq_sup' T ρ (Nat.zero_lt_of_lt hi)]
  exact Finset.le_sup' (fun j ↦ ρ (T^[j] x) (T^[j] x')) (Finset.mem_range.mpr hi)

/-- Upper-bound characterization of `Dynamics.dynDist` for $0 < n$. -/
theorem dynDist_le_iff {T : X → X} {ρ : X → X → ℝ} {n : ℕ} (hn : 0 < n) {x x' : X} {c : ℝ} :
    dynDist T ρ n x x' ≤ c ↔ ∀ i < n, ρ (T^[i] x) (T^[i] x') ≤ c := by
  rw [dynDist_eq_sup' T ρ hn, Finset.sup'_le_iff]
  simp only [Finset.mem_range]

/-- Strict upper-bound characterization of `Dynamics.dynDist` for $0 < n$. -/
theorem dynDist_lt_iff {T : X → X} {ρ : X → X → ℝ} {n : ℕ} (hn : 0 < n) {x x' : X} {c : ℝ} :
    dynDist T ρ n x x' < c ↔ ∀ i < n, ρ (T^[i] x) (T^[i] x') < c := by
  rw [dynDist_eq_sup' T ρ hn, Finset.sup'_lt_iff]
  simp only [Finset.mem_range]

/-- Monotonicity of `Dynamics.dynDist` in the window length $n$ for $0 < m \le n$. -/
theorem dynDist_mono (T : X → X) (ρ : X → X → ℝ) {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (x x' : X) : dynDist T ρ m x x' ≤ dynDist T ρ n x x' :=
  (dynDist_le_iff hm).mpr fun _ hi ↦ le_dynDist_of_lt T ρ (hi.trans_le hmn) x x'

/-- Decomposition of `dynDist T ρ (m + n)` into the initial $m$-window and the $T^m$-shifted
$n$-window when $0 < m$ and $0 < n$. -/
theorem dynDist_add_eq_max (T : X → X) (ρ : X → X → ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (x x' : X) :
    dynDist T ρ (m + n) x x' =
      max (dynDist T ρ m x x') (dynDist T ρ n (T^[m] x) (T^[m] x')) := by
  refine le_antisymm ((dynDist_le_iff (Nat.add_pos_left hm n)).mpr fun i hi ↦ ?_)
    (max_le (dynDist_mono T ρ hm (Nat.le_add_right m n) x x')
      ((dynDist_le_iff hn).mpr fun j hj ↦ ?_))
  · by_cases him : i < m
    · exact (le_dynDist_of_lt T ρ him x x').trans (le_max_left _ _)
    · rw [show i = i - m + m by omega, Function.iterate_add_apply, Function.iterate_add_apply]
      exact (le_dynDist_of_lt T ρ (by omega) (T^[m] x) (T^[m] x')).trans (le_max_right _ _)
  · rw [← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact le_dynDist_of_lt T ρ (by omega) x x'

/-- Block-iterate identity $(\rho_k)_n(T^k) = \rho_{n k}(T)$ for $0 < k$ and $0 < n$. -/
theorem dynDist_iterate (T : X → X) (ρ : X → X → ℝ) {k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    dynDist (T^[k]) (dynDist T ρ k) n = dynDist T ρ (n * k) := by
  ext x x'
  refine le_antisymm ((dynDist_le_iff hn).mpr fun i hi ↦ (dynDist_le_iff hk).mpr fun j hj ↦ ?_)
    ((dynDist_le_iff (Nat.mul_pos hn hk)).mpr fun m hm ↦ ?_)
  · rw [← Function.iterate_mul, ← Function.iterate_add_apply, ← Function.iterate_add_apply]
    exact le_dynDist_of_lt T ρ (by nlinarith) x x'
  · have hdiv : m / k < n := Nat.div_lt_of_lt_mul (by linarith [mul_comm n k])
    conv_lhs => rw [(Nat.mod_add_div m k).symm]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_mul]
    exact (le_dynDist_of_lt T ρ (Nat.mod_lt m hk) _ _).trans
      (le_dynDist_of_lt (T^[k]) (dynDist T ρ k) hdiv x x')

end DynDist

section DynDistFinset

variable {X : Type*} [TopologicalSpace X]

/-- Two-sided dynamical distance $\rho_F(x, x') = \max_{k \in F} \rho(T^k x, T^k x')$ along a
nonempty finite $F \subseteq \mathbb{Z}$ for $T : X \simeq_t X$, and $0$ when $F = \emptyset$. -/
noncomputable def dynDistFinset (T : X ≃ₜ X) (ρ : X → X → ℝ) (F : Finset ℤ) (x x' : X) : ℝ :=
  if hF : F.Nonempty then F.sup' hF fun k ↦ ρ ((T ^ k) x) ((T ^ k) x') else 0

/-- Definitional formula for `Dynamics.dynDistFinset`. -/
theorem dynDistFinset_def (T : X ≃ₜ X) (ρ : X → X → ℝ) (F : Finset ℤ) (x x' : X) :
    dynDistFinset T ρ F x x' =
      if hF : F.Nonempty then F.sup' hF fun k ↦ ρ ((T ^ k) x) ((T ^ k) x') else 0 := rfl

/-- Along $\emptyset \subseteq \mathbb{Z}$, `Dynamics.dynDistFinset` vanishes. -/
@[simp, grind =]
theorem dynDistFinset_empty (T : X ≃ₜ X) (ρ : X → X → ℝ) (x x' : X) :
    dynDistFinset T ρ ∅ x x' = 0 := by simp [dynDistFinset_def]

/-- Explicit `Finset.sup'` formula for `Dynamics.dynDistFinset` on a nonempty `F : Finset ℤ`. -/
theorem dynDistFinset_eq_sup' (T : X ≃ₜ X) (ρ : X → X → ℝ) {F : Finset ℤ} (hF : F.Nonempty)
    (x x' : X) :
    dynDistFinset T ρ F x x' = F.sup' hF fun k ↦ ρ ((T ^ k) x) ((T ^ k) x') :=
  dite_eq_left_of_eq_true (eq_true hF)

/-- Pointwise lower bound $\rho(T^k x, T^k x') \le \rho_F(x, x')$ for $k \in F$. -/
theorem le_dynDistFinset_of_mem (T : X ≃ₜ X) (ρ : X → X → ℝ) {F : Finset ℤ} {k : ℤ} (hk : k ∈ F)
    (x x' : X) : ρ ((T ^ k) x) ((T ^ k) x') ≤ dynDistFinset T ρ F x x' := by
  rw [dynDistFinset_eq_sup' T ρ ⟨k, hk⟩]
  exact Finset.le_sup' (fun m ↦ ρ ((T ^ m) x) ((T ^ m) x')) hk

/-- Upper-bound characterization of `Dynamics.dynDistFinset` on a nonempty `F : Finset ℤ`. -/
theorem dynDistFinset_le_iff {T : X ≃ₜ X} {ρ : X → X → ℝ} {F : Finset ℤ} (hF : F.Nonempty)
    {x x' : X} {c : ℝ} : dynDistFinset T ρ F x x' ≤ c ↔ ∀ k ∈ F, ρ ((T ^ k) x) ((T ^ k) x') ≤ c :=
  by rw [dynDistFinset_eq_sup' T ρ hF, Finset.sup'_le_iff]

/-- Strict upper-bound characterization of `Dynamics.dynDistFinset` on a nonempty `F : Finset ℤ`. -/
theorem dynDistFinset_lt_iff {T : X ≃ₜ X} {ρ : X → X → ℝ} {F : Finset ℤ} (hF : F.Nonempty)
    {x x' : X} {c : ℝ} : dynDistFinset T ρ F x x' < c ↔ ∀ k ∈ F, ρ ((T ^ k) x) ((T ^ k) x') < c :=
  by rw [dynDistFinset_eq_sup' T ρ hF, Finset.sup'_lt_iff]

/-- On $\mathrm{Ico}(0, n) \subseteq \mathbb{Z}$ with $0 < n$, `dynDistFinset` agrees with
`dynDist`. -/
theorem dynDistFinset_Ico_zero_eq_dynDist (T : X ≃ₜ X) (ρ : X → X → ℝ) {n : ℕ} (hn : 0 < n) :
    dynDistFinset T ρ (Finset.Ico 0 (n : ℤ)) = dynDist (⇑T) ρ n := by
  ext x x'
  have hne : (Finset.Ico 0 (n : ℤ)).Nonempty := Finset.nonempty_Ico.mpr (Nat.cast_pos.mpr hn)
  refine le_antisymm ((dynDistFinset_le_iff hne).mpr fun k hk ↦ ?_)
    ((dynDist_le_iff hn).mpr fun i hi ↦ ?_)
  · rw [Finset.mem_Ico] at hk
    rw [(Int.toNat_of_nonneg hk.1).symm, homeomorph_zpow_natCast_eq_iterate,
      homeomorph_zpow_natCast_eq_iterate]
    exact le_dynDist_of_lt (⇑T) ρ (by omega) x x'
  · rw [← homeomorph_zpow_natCast_eq_iterate, ← homeomorph_zpow_natCast_eq_iterate]
    exact le_dynDistFinset_of_mem T ρ (Finset.mem_Ico.mpr ⟨Nat.cast_nonneg i, Nat.cast_lt.mpr hi⟩)
      x x'

/-- Left translation of $F \subseteq \mathbb{Z}$ by $k \in \mathbb{Z}$ pulls `dynDistFinset` back
along $T^k$. -/
theorem dynDistFinset_image_add_left (T : X ≃ₜ X) (ρ : X → X → ℝ) (k : ℤ) (F : Finset ℤ)
    (x x' : X) :
    dynDistFinset T ρ (F.image (k + ·)) x x' = dynDistFinset T ρ F ((T ^ k) x) ((T ^ k) x') := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · simp
  · rw [dynDistFinset_eq_sup' T ρ (hF.image _), dynDistFinset_eq_sup' T ρ hF, Finset.sup'_image]
    refine Finset.sup'_congr hF rfl fun m _ ↦ ?_
    rw [Function.comp_apply, add_comm k m, homeomorph_zpow_add_apply, homeomorph_zpow_add_apply]

end DynDistFinset

end Dynamics

namespace TopologicalSpace

section DynDistCompatible

variable {X : Type*} [TopologicalSpace X]

private lemma isCompatibleMetric_sup' {ι : Type*} {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ)
    {s : Finset ι} (hs : s.Nonempty) {g : ι → X → X} (hg : ∀ i ∈ s, Continuous (g i))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hemb : Topology.IsEmbedding (g i₀)) :
    IsCompatibleMetric (fun x y ↦ s.sup' hs fun i ↦ ρ (g i x) (g i y)) := by
  have hρ₀ := hρ.comap hemb
  have hle₀ : ∀ x y, ρ (g i₀ x) (g i₀ y) ≤ s.sup' hs fun i ↦ ρ (g i x) (g i y) :=
    fun x y ↦ Finset.le_sup' (fun i ↦ ρ (g i x) (g i y)) hi₀
  have hself : ∀ x, (s.sup' hs fun i ↦ ρ (g i x) (g i x)) = 0 := fun x ↦ le_antisymm
    (Finset.sup'_le hs _ fun i _ ↦ (hρ.dist_self _).le) ((hρ₀.nonneg x x).trans (hle₀ x x))
  refine ⟨fun x y ↦ (hρ₀.nonneg x y).trans (hle₀ x y), hself,
    fun x y ↦ Finset.sup'_congr hs rfl fun _ _ ↦ hρ.dist_comm _ _,
    fun x y z ↦ Finset.sup'_le hs _ fun i hi ↦ (hρ.dist_triangle _ (g i y) _).trans
      (add_le_add (Finset.le_sup' (fun j ↦ ρ (g j x) (g j y)) hi)
        (Finset.le_sup' (fun j ↦ ρ (g j y) (g j z)) hi)),
    fun {x y} h ↦ hρ₀.eq_of_dist_eq_zero (le_antisymm ((hle₀ x y).trans_eq h) (hρ₀.nonneg x y)),
    fun U ↦ ⟨fun hU x hx ↦ ?_, fun hU ↦ ?_⟩⟩
  · obtain ⟨r, hr, hsub⟩ := (hρ₀.isOpen_iff U).mp hU x hx
    exact ⟨r, hr, fun y hy ↦ hsub y ((hle₀ y x).trans_lt hy)⟩
  · have hU_eq : U = ⋃ (x : X) (hx : x ∈ U),
        ⋂ i ∈ s, {y : X | ρ (g i y) (g i x) < (hU x hx).choose} := by
      ext y; simp only [mem_iUnion, mem_iInter, mem_ofPred_eq, ← Finset.sup'_lt_iff hs]
      exact ⟨fun hy ↦ ⟨y, hy, (hself y).trans_lt (hU y hy).choose_spec.1⟩,
        fun ⟨x, hx, hr⟩ ↦ (hU x hx).choose_spec.2 y hr⟩
    rw [hU_eq]
    exact isOpen_iUnion fun x ↦ isOpen_iUnion fun _ ↦ isOpen_biInter_finset fun i hi ↦
      isOpen_lt (hρ.continuous.comp ((hg i hi).prodMk continuous_const)) continuous_const

/-- If $\rho$ is a compatible metric on $X$, $T : X \to X$ is continuous, and $0 < n$, then
`Dynamics.dynDist T ρ n` is a compatible metric on $X$. -/
theorem IsCompatibleMetric.dynDist {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) {T : X → X}
    (hT : Continuous T) {n : ℕ} (hn : 0 < n) : IsCompatibleMetric (Dynamics.dynDist T ρ n) := by
  have heq : Dynamics.dynDist T ρ n = fun x y ↦
      (Finset.range n).sup' (Finset.nonempty_range_iff.mpr hn.ne')
        fun i ↦ ρ (T^[i] x) (T^[i] y) :=
    funext₂ (Dynamics.dynDist_eq_sup' T ρ hn)
  rw [heq]
  exact isCompatibleMetric_sup' hρ _ (fun i _ ↦ hT.iterate i) (Finset.mem_range.mpr hn) .id

/-- If $\rho$ is a compatible metric on $X$, $T : X \simeq_t X$ is a homeomorphism, and
$F \subseteq \mathbb{Z}$ is finite and nonempty, then `Dynamics.dynDistFinset T ρ F` is a
compatible metric on $X$. -/
theorem IsCompatibleMetric.dynDistFinset {ρ : X → X → ℝ} (hρ : IsCompatibleMetric ρ) (T : X ≃ₜ X)
    {F : Finset ℤ} (hF : F.Nonempty) : IsCompatibleMetric (Dynamics.dynDistFinset T ρ F) := by
  have heq : Dynamics.dynDistFinset T ρ F = fun x y ↦ F.sup' hF fun k ↦ ρ ((T ^ k) x) ((T ^ k) y) :=
    funext₂ (Dynamics.dynDistFinset_eq_sup' T ρ hF)
  rw [heq]
  exact isCompatibleMetric_sup' hρ hF (fun k _ ↦ (T ^ k).continuous) hF.choose_spec
    (T ^ hF.choose).isEmbedding

end DynDistCompatible

end TopologicalSpace

/-! ### Shift invariance, union subadditivity, and Fekete convergence of mean width dimension -/

namespace Dynamics

section WidimDynDistFinset

variable {X : Type*} [TopologicalSpace X]

private lemma widimWith_le_of_imp_lt {Y : Type*} [TopologicalSpace Y] {dX : X → X → ℝ}
    {dY : Y → Y → ℝ} {ε δ : ℝ} {g : X → Y} (hg_cont : Continuous g)
    (himp : ∀ x x' : X, dY (g x) (g x') < δ → dX x x' < ε) :
    widimWith dX ε ≤ widimWith dY δ :=
  sInf_le_sInf fun _ ⟨P, tP, cP, mP, neP, f, ⟨hf_cont, hf_sep⟩, hdim⟩ ↦
    ⟨P, tP, cP, mP, neP, f ∘ g,
      ⟨hf_cont.comp hg_cont, fun x x' h ↦ himp x x' (hf_sep (g x) (g x') h)⟩, hdim⟩

/-- Shift invariance of Gromov width dimension for `dynDistFinset`. -/
theorem widimWith_dynDistFinset_image_add_left (T : X ≃ₜ X) (ρ : X → X → ℝ) (k : ℤ) (F : Finset ℤ)
    (ε : ℝ) :
    widimWith (dynDistFinset T ρ (F.image (k + ·))) ε = widimWith (dynDistFinset T ρ F) ε := by
  refine le_antisymm
    (widimWith_le_of_distanceIncreasing (T ^ k).continuous fun x x' ↦
      (dynDistFinset_image_add_left T ρ k F x x').le)
    (widimWith_le_of_distanceIncreasing (T ^ k).symm.continuous fun x x' ↦ ?_)
  rw [dynDistFinset_image_add_left, (T ^ k).apply_symm_apply, (T ^ k).apply_symm_apply]

/-- Union subadditivity of Gromov width dimension for `dynDistFinset` on a compact space. -/
theorem widimWith_dynDistFinset_union_le [CompactSpace X] (T : X ≃ₜ X) {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) (F₁ F₂ : Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    widimWith (dynDistFinset T ρ (F₁ ∪ F₂)) ε ≤
      widimWith (dynDistFinset T ρ F₁) ε + widimWith (dynDistFinset T ρ F₂) ε := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · rcases F₁.eq_empty_or_nonempty with rfl | hF₁
    · simp
    · rcases F₂.eq_empty_or_nonempty with rfl | hF₂
      · simp
      · refine (widimWith_le_of_distanceIncreasing (continuous_id.prodMk continuous_id)
          fun x x' ↦ ?_).trans (widimWith_prod_le (hρ.dynDistFinset T hF₁)
          (hρ.dynDistFinset T hF₂) hε)
        dsimp only [id_eq]
        rw [dynDistFinset_eq_sup' T ρ (hF₁.mono Finset.subset_union_left),
          dynDistFinset_eq_sup' T ρ hF₁, dynDistFinset_eq_sup' T ρ hF₂, Finset.sup'_union hF₁ hF₂]

/-- Finite `biUnion` subadditivity of Gromov width dimension for `dynDistFinset` on a compact
space. -/
theorem widimWith_dynDistFinset_biUnion_le [CompactSpace X] {ι : Type*}
    (T : X ≃ₜ X) {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) (s : Finset ι)
    (F : ι → Finset ℤ) {ε : ℝ} (hε : 0 < ε) :
    widimWith (dynDistFinset T ρ (s.biUnion F)) ε ≤
      ∑ i ∈ s, widimWith (dynDistFinset T ρ (F i)) ε := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty, Finset.sum_empty]
    rcases isEmpty_or_nonempty X with _ | _
    · simp
    · refine sInf_le (a := (0 : ℕ∞)) ?_
      exact ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
        fun _ ↦ PUnit.unit, ⟨continuous_const, fun _ _ _ ↦ by simp [hε]⟩,
        coveringDim_le_iff.mpr (hasCoveringDimLE_zero_of_subsingleton PUnit)⟩
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (widimWith_dynDistFinset_union_le T hρ (F a) (s.biUnion F) hε).trans
      (add_le_add le_rfl ih)

end WidimDynDistFinset

section MeanWidimWith

variable {X : Type*} [TopologicalSpace X]

/-- Scale-$\varepsilon$ mean width dimension
$\inf_{n \ge 1} \mathrm{widim}_\varepsilon(X, \rho_n) / n \in [0, \infty]$. -/
noncomputable def meanWidimWith (T : X → X) (ρ : X → X → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  sInf ((fun n : ℕ ↦ (widimWith (dynDist T ρ n) ε).toENNReal / (n : ℝ≥0∞)) '' {n : ℕ | 0 < n})

/-- Definitional formula for `Dynamics.meanWidimWith`. -/
theorem meanWidimWith_def (T : X → X) (ρ : X → X → ℝ) (ε : ℝ) :
    meanWidimWith T ρ ε = sInf
      ((fun n : ℕ ↦ (widimWith (dynDist T ρ n) ε).toENNReal / (n : ℝ≥0∞)) '' {n : ℕ | 0 < n}) := rfl

/-- Subadditivity $\mathrm{widim}_\varepsilon(X, \rho_{m + n}) \le
\mathrm{widim}_\varepsilon(X, \rho_m) + \mathrm{widim}_\varepsilon(X, \rho_n)$ for $0 < m, n$. -/
theorem widimWith_dynDist_add_le [CompactSpace X] {T : X → X} {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) (hT : Continuous T) {ε : ℝ} (hε : 0 < ε)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    widimWith (dynDist T ρ (m + n)) ε ≤
      widimWith (dynDist T ρ m) ε + widimWith (dynDist T ρ n) ε := by
  rcases isEmpty_or_nonempty X with _ | _
  · simp
  · exact (widimWith_le_of_distanceIncreasing (continuous_id.prodMk (hT.iterate m))
      fun x x' ↦ (dynDist_add_eq_max T ρ hm hn x x').le).trans
      (widimWith_prod_le (hρ.dynDist hT hm) (hρ.dynDist hT hn) hε)

/-- For every $0 < n$, `meanWidimWith T ρ ε` is at most
$\mathrm{widim}_\varepsilon(X, \rho_n) / n$. -/
theorem meanWidimWith_le_div (T : X → X) (ρ : X → X → ℝ) (ε : ℝ) {n : ℕ} (hn : 0 < n) :
    meanWidimWith T ρ ε ≤ (widimWith (dynDist T ρ n) ε).toENNReal / (n : ℝ≥0∞) :=
  sInf_le ⟨n, hn, rfl⟩

/-- Finiteness of `meanWidimWith T ρ ε` on a compact space for $\varepsilon > 0$. -/
theorem meanWidimWith_lt_top [CompactSpace X] (T : X → X) {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    meanWidimWith T ρ ε < ⊤ := by
  refine (meanWidimWith_le_div T ρ ε zero_lt_one).trans_lt ?_
  rw [show dynDist T ρ 1 = ρ from funext₂ (dynDist_one T ρ), Nat.cast_one, div_one]
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (widimWith_lt_top hρ hε).ne
  rw [← hd, ENat.toENNReal_coe]
  exact ENNReal.natCast_lt_top d

/-- Scale antitonicity of `Dynamics.meanWidimWith` in $\varepsilon$. -/
theorem meanWidimWith_anti {T : X → X} {ρ : X → X → ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    meanWidimWith T ρ ε₂ ≤ meanWidimWith T ρ ε₁ := by
  apply le_sInf
  rintro _ ⟨n, hn, rfl⟩
  exact (meanWidimWith_le_div T ρ ε₂ hn).trans
    (ENNReal.div_le_div_right (ENat.toENNReal_mono (widimWith_anti hε)) _)

/-- Bundled `Antitone` form of `Dynamics.meanWidimWith_anti`. -/
theorem antitone_meanWidimWith (T : X → X) (ρ : X → X → ℝ) : Antitone (meanWidimWith T ρ) :=
  fun _ _ hε ↦ meanWidimWith_anti hε

private lemma meanWidimWith_le_of_linear_bound {T : X → X} {ρ : X → X → ℝ} {ε : ℝ} {d C : ℕ}
    (hbound : ∀ {n : ℕ}, 0 < n → widimWith (dynDist T ρ n) ε ≤ ((n * d + C : ℕ) : ℕ∞)) :
    meanWidimWith T ρ ε ≤ (d : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_pos_le_add fun η hη _ ↦ ?_
  have hη_pos : (0 : ℝ) < η := NNReal.coe_pos.mpr hη
  obtain ⟨n, hn⟩ := exists_nat_gt ((C : ℝ) / (η : ℝ))
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, Nat.cast_zero] at hn; exact hn.not_ge (div_nonneg (Nat.cast_nonneg C) hη_pos.le)
  calc meanWidimWith T ρ ε
      ≤ (widimWith (dynDist T ρ n) ε).toENNReal / (n : ℝ≥0∞) := meanWidimWith_le_div T ρ ε hn_pos
    _ ≤ ((n * d + C : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by simpa using ENat.toENNReal_mono (hbound hn_pos)) _
    _ = ENNReal.ofReal (((n * d + C : ℕ) : ℝ) / (n : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn_pos), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ (d : ℝ≥0∞) + (η : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast d, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_add (Nat.cast_nonneg d) hη_pos.le]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
        rw [div_lt_iff₀ hη_pos] at hn; push_cast; linarith

/-- **Fekete convergence of dynamical width dimension**: on a compact space $X$ with compatible
metric $\rho$, continuous $T : X \to X$, and $\varepsilon > 0$,
$\mathrm{widim}_\varepsilon(X, \rho_n) / n \to \mathrm{meanWidimWith}(T, \rho, \varepsilon)$. -/
theorem tendsto_widimWith_dynDist_div_atTop [CompactSpace X] {T : X → X} {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) (hT : Continuous T) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (widimWith (dynDist T ρ n) ε).toENNReal / (n : ℝ≥0∞)) atTop
      (𝓝 (meanWidimWith T ρ ε)) := by
  let u : ℕ → ℕ := fun n ↦ if 0 < n then (widimWith (dynDist T ρ n) ε).toNat else 0
  have hu_coe : ∀ {n : ℕ}, 0 < n → ((u n : ℕ) : ℕ∞) = widimWith (dynDist T ρ n) ε := fun {n} hn ↦ by
    simp only [u, hn, ↓reduceIte]
    exact ENat.natCast_toNat (widimWith_lt_top (hρ.dynDist hT hn) hε).ne
  have hu_sub : Subadditive (fun n : ℕ ↦ (u n : ℝ)) := fun m n ↦ by
    rcases Nat.eq_zero_or_pos m with rfl | hm; · simp [u]
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [u]
    dsimp only
    have hle_enat : ((u (m + n) : ℕ) : ℕ∞) ≤ ((u m + u n : ℕ) : ℕ∞) := by
      rw [Nat.cast_add, hu_coe (Nat.add_pos_left hm n), hu_coe hm, hu_coe hn]
      exact widimWith_dynDist_add_le hρ hT hε hm hn
    exact_mod_cast Nat.cast_le.mp hle_enat
  have hbdd : BddBelow (Set.range fun n : ℕ ↦ (u n : ℝ) / (n : ℝ)) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hcast : ∀ {n : ℕ}, 0 < n → ENNReal.ofReal ((u n : ℝ) / (n : ℝ)) =
      (widimWith (dynDist T ρ n) ε).toENNReal / (n : ℝ≥0∞) := fun {n} hn ↦ by
    rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast, ← ENat.toENNReal_coe, hu_coe hn]
  have htend : Tendsto (fun n : ℕ ↦ (widimWith (dynDist T ρ n) ε).toENNReal / (n : ℝ≥0∞)) atTop
      (𝓝 (ENNReal.ofReal hu_sub.lim)) :=
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hu_sub.tendsto_lim hbdd)).congr'
      ((eventually_gt_atTop 0).mono fun _ hn ↦ hcast hn)
  have hlim_le : ENNReal.ofReal hu_sub.lim ≤ meanWidimWith T ρ ε := by
    apply le_sInf
    rintro _ ⟨n, hn, rfl⟩
    exact (ENNReal.ofReal_le_ofReal (hu_sub.lim_le_div hbdd hn.ne')).trans_eq (hcast hn)
  have hlim_eq : ENNReal.ofReal hu_sub.lim = meanWidimWith T ρ ε := le_antisymm hlim_le
    (ge_of_tendsto htend ((eventually_gt_atTop 0).mono fun n hn ↦ meanWidimWith_le_div T ρ ε hn))
  rwa [← hlim_eq]

/-- Subsequence lower-bound criterion for `Dynamics.meanWidimWith`. -/
theorem le_meanWidimWith_of_subseq [CompactSpace X] {T : X → X} {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) (hT : Continuous T) {ε : ℝ} (hε : 0 < ε)
    {b : ℕ → ℕ} (hb : Tendsto b atTop atTop) {c : ℝ≥0∞}
    (hc : ∀ᶠ k in atTop, c ≤ (widimWith (dynDist T ρ (b k)) ε).toENNReal / (b k : ℝ≥0∞)) :
    c ≤ meanWidimWith T ρ ε :=
  ge_of_tendsto ((tendsto_widimWith_dynDist_div_atTop hρ hT hε).comp hb) hc

end MeanWidimWith

end Dynamics

namespace Metric

/-- Metric scale-$\varepsilon$ mean width dimension of $T : X \to X$ on a pseudometric space. -/
noncomputable abbrev meanWidim {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) : ℝ≥0∞ :=
  Dynamics.meanWidimWith T dist ε

/-- Definitional formula for `Metric.meanWidim`. -/
theorem meanWidim_def {X : Type*} [PseudoMetricSpace X] (T : X → X) (ε : ℝ) :
    meanWidim T ε = Dynamics.meanWidimWith T dist ε := rfl

end Metric

/-! ### Gromov mean dimension, metric independence, and Følner / `MulAction.meanDim` equivalence -/

namespace Dynamics

section MeanDimAndMetricIndependence

variable {X : Type*} [TopologicalSpace X]

/-- Gromov's mean topological dimension $\mathrm{mdim}(X, T) \in [0, \infty]$ across all
topology-compatible metrics $\rho$ on $X$ and scales $\varepsilon > 0$. -/
noncomputable def meanDim (T : X → X) : ℝ≥0∞ :=
  sSup {v : ℝ≥0∞ | ∃ ρ : X → X → ℝ, TopologicalSpace.IsCompatibleMetric ρ ∧
    ∃ ε : ℝ, 0 < ε ∧ v = meanWidimWith T ρ ε}

/-- Definitional formula for `Dynamics.meanDim`. -/
theorem meanDim_def (T : X → X) :
    meanDim T = sSup {v : ℝ≥0∞ | ∃ ρ : X → X → ℝ, TopologicalSpace.IsCompatibleMetric ρ ∧
      ∃ ε : ℝ, 0 < ε ∧ v = meanWidimWith T ρ ε} := rfl

/-- Upper bound $\mathrm{meanWidimWith}(T, \rho, \varepsilon) \le \mathrm{meanDim}(T)$ for any
compatible metric $\rho$ and $\varepsilon > 0$. -/
theorem le_meanDim_of_isCompatibleMetric {T : X → X} {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε) :
    meanWidimWith T ρ ε ≤ meanDim T :=
  le_sSup ⟨ρ, hρ, ε, hε, rfl⟩

private lemma meanWidimWith_le_of_forall_lt {T : X → X} {ρ₁ ρ₂ : X → X → ℝ} {ε δ : ℝ}
    (himp : ∀ x x' : X, ρ₂ x x' < δ → ρ₁ x x' < ε) :
    meanWidimWith T ρ₁ ε ≤ meanWidimWith T ρ₂ δ := by
  apply le_sInf
  rintro _ ⟨n, hn, rfl⟩
  exact (meanWidimWith_le_div T ρ₁ ε hn).trans <|
    ENNReal.div_le_div_right (ENat.toENNReal_mono <| widimWith_le_of_imp_lt continuous_id
      fun _ _ hlt ↦ (dynDist_lt_iff hn).mpr fun i hi ↦ himp _ _ ((dynDist_lt_iff hn).mp hlt i hi)) _

/-- **Metric independence of Gromov mean dimension**: on a compact space $X$, for any compatible
metric $\rho$, $\mathrm{mdim}(X, T) = \sup_{\varepsilon > 0}
\mathrm{meanWidimWith}(T, \rho, \varepsilon)$. -/
theorem meanDim_eq_sSup_meanWidimWith [CompactSpace X] (T : X → X) {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    meanDim T = sSup (meanWidimWith T ρ '' Set.Ioi 0) := by
  refine le_antisymm (sSup_le ?_) (sSup_le ?_)
  · rintro _ ⟨ρ', hρ', ε, hε, rfl⟩
    obtain ⟨δ, hδ, himp⟩ := hρ'.exists_pos_forall_lt_of_compact hρ hε
    exact (meanWidimWith_le_of_forall_lt himp).trans (le_sSup ⟨δ, hδ, rfl⟩)
  · rintro _ ⟨ε, hε, rfl⟩
    exact le_meanDim_of_isCompatibleMetric hρ hε

/-- **Small-scale convergence to Gromov mean dimension**: as $\varepsilon \to 0^+$,
$\mathrm{meanWidimWith}(T, \rho, \varepsilon) \to \mathrm{mdim}(X, T)$. -/
theorem tendsto_meanWidimWith_nhdsGT_zero [CompactSpace X] (T : X → X) {ρ : X → X → ℝ}
    (hρ : TopologicalSpace.IsCompatibleMetric ρ) :
    Tendsto (meanWidimWith T ρ) (𝓝[>] 0) (𝓝 (meanDim T)) := by
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [meanDim_eq_sSup_meanWidimWith T hρ, lt_sSup_iff] at ha
    obtain ⟨_, ⟨ε₀, hε₀, rfl⟩, ha₀⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε using ha₀.trans_le (meanWidimWith_anti hε.2.le)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
      using (le_meanDim_of_isCompatibleMetric hρ hε).trans_lt hb

/-- **Shifted-interval Følner convergence**: for $T : X \simeq_t X$ on compact $X$ with compatible
metric $\rho$, $\varepsilon > 0$, and $b_k - a_k \to \infty$,
$\mathrm{widim}_\varepsilon(X, \rho_{[a_k, b_k)}) / \lvert [a_k, b_k) \rvert \to
\mathrm{meanWidimWith}(T, \rho, \varepsilon)$. -/
theorem tendsto_widimWith_dynDistFinset_Ico_div_atTop [CompactSpace X] (T : X ≃ₜ X)
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) {ε : ℝ} (hε : 0 < ε)
    {a b : ℕ → ℤ} (hab : Tendsto (fun k ↦ b k - a k) atTop atTop) :
    Tendsto (fun k : ℕ ↦
      (widimWith (dynDistFinset T ρ (Finset.Ico (a k) (b k))) ε).toENNReal /
        ((Finset.Ico (a k) (b k)).card : ℝ≥0∞)) atTop (𝓝 (meanWidimWith (⇑T) ρ ε)) := by
  let n : ℕ → ℕ := fun k ↦ (b k - a k).toNat
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop.mpr fun N ↦ (tendsto_atTop.mp hab (N : ℤ)).mono fun k _ ↦ by dsimp [n]; omega
  refine ((tendsto_widimWith_dynDist_div_atTop hρ T.continuous hε).comp hn_top).congr' ?_
  filter_upwards [tendsto_atTop.mp hab 1] with k hk
  have hn_pos : 0 < n k := by dsimp [n]; omega
  have himg : (Finset.Ico 0 (n k : ℤ)).image (a k + ·) = Finset.Ico (a k) (b k) := by
    ext m; simp only [Finset.mem_image, Finset.mem_Ico]
    exact ⟨fun ⟨j, hj, _⟩ ↦ by dsimp [n] at hj; omega,
      fun _ ↦ ⟨m - a k, by dsimp [n]; omega, by omega⟩⟩
  dsimp only [Function.comp_apply]
  rw [Int.card_Ico, ← himg, widimWith_dynDistFinset_image_add_left,
    dynDistFinset_Ico_zero_eq_dynDist T ρ hn_pos]

end MeanDimAndMetricIndependence

end Dynamics

namespace Homeomorph

/-- Left group action of `Multiplicative ℤ` on $X$ induced by integer powers of $T : X \simeq_t X$
via $m \cdot x = T^{\mathrm{toAdd}(m)}(x)$. -/
@[instance_reducible]
def mulActionMultiplicativeInt {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    MulAction (Multiplicative ℤ) X where
  smul m x := (T ^ m.toAdd) x
  one_smul x := by change (T ^ (0 : ℤ)) x = x; simp
  mul_smul m₁ m₂ x := Dynamics.homeomorph_zpow_add_apply T m₁.toAdd m₂.toAdd x

/-- Pointwise evaluation of `Homeomorph.mulActionMultiplicativeInt`. -/
@[simp]
theorem mulActionMultiplicativeInt_smul {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)
    (m : Multiplicative ℤ) (x : X) :
    (mulActionMultiplicativeInt T).smul m x = (T ^ m.toAdd) x := rfl

/-- Continuity of the `Multiplicative ℤ`-action induced by $T : X \simeq_t X$. -/
theorem continuousConstSMul_mulActionMultiplicativeInt {X : Type*} [TopologicalSpace X]
    (T : X ≃ₜ X) :
    @ContinuousConstSMul (Multiplicative ℤ) X _ (mulActionMultiplicativeInt T).toSMul :=
  @ContinuousConstSMul.mk (Multiplicative ℤ) X _ (mulActionMultiplicativeInt T).toSMul
    fun m ↦ (T ^ m.toAdd).continuous

end Homeomorph

namespace Dynamics

section MulActionMeanDimBridge

private lemma exists_lebesgue_number_of_isCompatibleMetric {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U) (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) :
    ∃ ε > 0, ∀ z : X, ∃ U ∈ 𝒰, ∀ y : X, ρ y z < ε → y ∈ U := by
  have hmem : ∀ x : X, ∃ U, U ∈ 𝒰 ∧ ∃ r > 0, ∀ y : X, ρ y x < r → y ∈ U := fun x ↦ by
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (h𝒰_cov ▸ Set.mem_univ x)
    exact ⟨U, hU, (hρ.isOpen_iff U).mp (h𝒰_open U hU) x hxU⟩
  choose U_of hU_mem r_of hr_pos hr_sub using hmem
  let B : X → Set X := fun x ↦ {y : X | ρ y x < r_of x / 2}
  have hB_open : ∀ x, IsOpen (B x) := fun _ ↦
    isOpen_lt (hρ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover B hB_open fun x _ ↦
    Set.mem_iUnion.mpr ⟨x, by change ρ x x < _; rw [hρ.dist_self]; exact half_pos (hr_pos x)⟩
  have ht_ne : t.Nonempty := by
    obtain ⟨z, hzt, _⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ ‹Nonempty X›.some))
    exact ⟨z, hzt⟩
  refine ⟨t.inf' ht_ne fun x ↦ r_of x / 2,
    (Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ half_pos (hr_pos x), fun z ↦ ?_⟩
  obtain ⟨x₀, hx₀t, hzx₀⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ z))
  refine ⟨U_of x₀, hU_mem x₀, fun y hyz ↦ hr_sub x₀ y ?_⟩
  have hε_le := Finset.inf'_le (fun x ↦ r_of x / 2) hx₀t
  change ρ z x₀ < r_of x₀ / 2 at hzx₀
  linarith [hρ.dist_triangle y z x₀]

private lemma gromov_meanDim_le_mulAction_meanDim {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    (T : X ≃ₜ X) :
    meanDim (⇑T) ≤
      @MulAction.meanDim (Multiplicative ℤ) X _ _ (Homeomorph.mulActionMultiplicativeInt T) := by
  classical
  let _ : MulAction (Multiplicative ℤ) X := Homeomorph.mulActionMultiplicativeInt T
  have : ContinuousConstSMul (Multiplicative ℤ) X :=
    T.continuousConstSMul_mulActionMultiplicativeInt
  rw [meanDim_eq_sSup_meanWidimWith (⇑T) hρ, MulAction.meanDim_def]
  apply sSup_le
  rintro _ ⟨ε, hε, rfl⟩
  apply le_sInf
  rintro _ ⟨M, _, rfl, _, γ, hγ, hspec⟩
  let B : X → Set X := fun z ↦ {y : X | ρ y z < ε / 2}
  have hB_open : ∀ z, IsOpen (B z) := fun _ ↦
    isOpen_lt (hρ.continuous.comp (continuous_id.prodMk continuous_const)) continuous_const
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover B hB_open fun z _ ↦
    Set.mem_iUnion.mpr ⟨z, by change ρ z z < _; rw [hρ.dist_self]; exact half_pos hε⟩
  let 𝒰 : Finset (Set X) := t.image B
  have h𝒰_open : ∀ U ∈ 𝒰, IsOpen U := fun _ hU ↦ by
    rcases Finset.mem_image.mp hU with ⟨z, _, rfl⟩; exact hB_open z
  have h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
    exact Set.mem_iUnion₂.mpr ⟨B z, Finset.mem_image_of_mem B hzt, hxz⟩
  have h𝒰_mesh : ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, ρ x y < ε := fun _ hU x hx y hy ↦ by
    rcases Finset.mem_image.mp hU with ⟨z, _, rfl⟩
    change ρ x z < ε / 2 at hx; change ρ y z < ε / 2 at hy
    have htri := hρ.dist_triangle x z y; rw [hρ.dist_comm z y] at htri; linarith
  obtain ⟨F, δ, hδ, hF⟩ := hspec 𝒰 h𝒰_open h𝒰_cov
  let K : ℕ := F.sup fun g ↦ g.toAdd.natAbs
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * (K : ℝ) + 1) / δ)
  let n : ℕ := max (2 * K + 1) (N₀ + 1)
  have hn_pos : 0 < n := by omega
  let S : Finset (Multiplicative ℤ) := (Finset.Ico 0 (n : ℤ)).image Multiplicative.ofAdd
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico, sub_zero,
      Int.toNat_natCast]
  have hS_ne : S.Nonempty := Finset.card_pos.mp (hS_card.symm ▸ hn_pos)
  have hS_inv : F.Nonempty →
      (1 - δ) * (S.card : ℝ) < (((⋂ g ∈ F, g • (S : Set (Multiplicative ℤ))).ncard : ℕ) : ℝ) := by
    intro hFne
    let I₀ : Finset (Multiplicative ℤ) :=
      (Finset.Ico (K : ℤ) ((n : ℤ) - (K : ℤ))).image Multiplicative.ofAdd
    have hI₀_sub : (I₀ : Set (Multiplicative ℤ)) ⊆ ⋂ g ∈ F, g • (S : Set (Multiplicative ℤ)) := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩; rw [Finset.mem_Ico] at hm
      refine Set.mem_iInter₂.mpr fun g hg ↦ ?_
      have hgK : g.toAdd.natAbs ≤ K :=
        Finset.le_sup (f := fun g : Multiplicative ℤ ↦ g.toAdd.natAbs) hg
      rw [Set.mem_smul_set_iff_inv_smul_mem]
      exact Finset.mem_coe.mpr <| Finset.mem_image.mpr
        ⟨m - g.toAdd, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; simp [sub_eq_neg_add]⟩
    have hfin : (⋂ g ∈ F, g • (S : Set (Multiplicative ℤ))).Finite :=
      ((hFne.choose • S : Finset (Multiplicative ℤ)).finite_toSet).subset fun x hx ↦ by
        simpa [Finset.coe_smul_finset] using Set.mem_iInter₂.mp hx hFne.choose hFne.choose_spec
    have hI₀_card : I₀.card = n - 2 * K := by
      rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]; omega
    have hncard_ge : n - 2 * K ≤ (⋂ g ∈ F, g • (S : Set (Multiplicative ℤ))).ncard := by
      rw [← hI₀_card, ← Set.ncard_coe_finset I₀]; exact Set.ncard_le_ncard hI₀_sub hfin
    have hncard_real : (n : ℝ) - 2 * (K : ℝ) ≤
        (((⋂ g ∈ F, g • (S : Set (Multiplicative ℤ))).ncard : ℕ) : ℝ) := by
      calc (n : ℝ) - 2 * (K : ℝ) = ((n - 2 * K : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega : 2 * K ≤ n), Nat.cast_mul, Nat.cast_ofNat]
        _ ≤ _ := Nat.cast_le.mpr hncard_ge
    rw [div_lt_iff₀ hδ] at hN₀
    have : δ * (N₀ : ℝ) < δ * (n : ℝ) :=
      mul_lt_mul_of_pos_left (by exact_mod_cast (by omega : N₀ < n)) hδ
    rw [hS_card]; linarith
  have hcov_lt := hF S hS_ne hS_inv
  let 𝒥 := finsetCoverJoin (Multiplicative ℤ) S 𝒰
  obtain ⟨𝒱, h𝒱_open, h𝒱_cov, h𝒱_ref, h𝒱_ord⟩ := exists_refinement_coverOrder_eq_coverDim
    (fun _ hW ↦ isOpen_mem_finsetCoverJoin (G := Multiplicative ℤ) h𝒰_open hW)
    (iUnion_finsetCoverJoin_eq_univ h𝒰_cov)
  let d : ℕ := coverDim 𝒥
  have hwidim_le : widimWith (dynDist (⇑T) ρ n) ε ≤ (d : ℕ∞) := by
    let eqv := 𝒱.equivFin
    let V : Fin 𝒱.card → Set X := fun i ↦ (eqv.symm i).val
    refine (widimWith_le_nat_iff_exists_isOpen_cover (hρ.dynDist T.continuous hn_pos)).mpr
      ⟨𝒱.card, V, fun i ↦ h𝒱_open _
          (eqv.symm i).property, Set.eq_univ_of_forall fun x ↦ ?_, fun x ↦ ?_,
        fun i x hx y hy ↦ ?_⟩
    · obtain ⟨W, hW, hxW⟩ := Set.mem_iUnion₂.mp (h𝒱_cov ▸ Set.mem_univ x)
      exact Set.mem_iUnion.mpr ⟨eqv ⟨W, hW⟩, by simpa [V] using hxW⟩
    · have heq_set : {i : Fin 𝒱.card | x ∈ V i}.ncard = {W : Set X | W ∈ 𝒱 ∧ x ∈ W}.ncard := by
        rw [← Set.ncard_image_of_injective _ fun i j hij ↦ eqv.symm.injective (Subtype.ext hij)]
        congr 1; ext W; simp only [Set.mem_image, Set.mem_ofPred_eq, V]
        exact ⟨fun ⟨i, hxi, hiW⟩ ↦ ⟨hiW ▸ (eqv.symm i).property, hiW ▸ hxi⟩,
          fun ⟨hW, hxW⟩ ↦ ⟨eqv ⟨W, hW⟩, by simpa using hxW, by simp⟩⟩
      exact heq_set ▸ ((coverOrder_le_iff.mp h𝒱_ord.le) x).trans (Nat.le_succ d)
    · obtain ⟨Z, hZ, hVZ⟩ := h𝒱_ref (V i) (eqv.symm i).property
      obtain ⟨f, hf, rfl⟩ := mem_finsetCoverJoin_iff.mp hZ
      refine (dynDist_lt_iff hn_pos).mpr fun j hj ↦ ?_
      let g : Multiplicative ℤ := Multiplicative.ofAdd (j : ℤ)
      have hgS : g ∈ S := Finset.mem_image.mpr
        ⟨(j : ℤ), Finset.mem_Ico.mpr ⟨Nat.cast_nonneg j, Nat.cast_lt.mpr hj⟩, rfl⟩
      have hmem_of : ∀ {z : X}, z ∈ V i → (⇑T)^[j] z ∈ f ⟨g, hgS⟩ := fun {z} hz ↦ by
        have hmem := Set.mem_iInter.mp (hVZ hz) ⟨g, hgS⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem, inv_inv] at hmem
        change (T ^ (j : ℤ)) z ∈ f ⟨g, hgS⟩ at hmem
        rwa [homeomorph_zpow_natCast_eq_iterate] at hmem
      exact h𝒰_mesh _ (hf ⟨g, hgS⟩) _ (hmem_of hx) _ (hmem_of hy)
  have hd_lt : (d : ℝ) / (n : ℝ) ≤ M := by
    rw [hS_card] at hcov_lt; rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]; nlinarith
  calc meanWidimWith (⇑T) ρ ε
      ≤ (widimWith (dynDist (⇑T) ρ n) ε).toENNReal / (n : ℝ≥0∞) :=
        meanWidimWith_le_div (⇑T) ρ ε hn_pos
    _ ≤ (d : ℝ≥0∞) / (n : ℝ≥0∞) :=
        ENNReal.div_le_div_right (by simpa using ENat.toENNReal_mono hwidim_le) _
    _ = ENNReal.ofReal ((d : ℝ) / (n : ℝ)) := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hn_pos), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal hd_lt

private lemma coverDim_finsetCoverJoin_le_widimWith_add_one {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    (T : X ≃ₜ X) {𝒰 : Finset (Set X)} (h𝒰_open : ∀ U ∈ 𝒰, IsOpen U)
    (h𝒰_cov : (⋃ U ∈ 𝒰, U) = Set.univ) {ε : ℝ} (hε : 0 < ε)
    (hleb : ∀ x : X, ∃ U ∈ 𝒰, ∀ y, ρ y x < ε → y ∈ U)
    {S : Finset (Multiplicative ℤ)} (hS_ne : S.Nonempty) :
    let _ : MulAction (Multiplicative ℤ) X := Homeomorph.mulActionMultiplicativeInt T
    coverDim (finsetCoverJoin (Multiplicative ℤ) S 𝒰) ≤
      (widimWith (dynDistFinset T ρ (S.image Multiplicative.toAdd)) ε).toNat + 1 := by
  classical
  let _ : MulAction (Multiplicative ℤ) X := Homeomorph.mulActionMultiplicativeInt T
  have : ContinuousConstSMul (Multiplicative ℤ) X :=
    T.continuousConstSMul_mulActionMultiplicativeInt
  let S' : Finset ℤ := S.image Multiplicative.toAdd
  have hS'_ne : S'.Nonempty := hS_ne.image _
  let dS : ℕ := (widimWith (dynDistFinset T ρ S') ε).toNat
  have hdS : widimWith (dynDistFinset T ρ S') ε ≤ (dS : ℕ∞) :=
    (ENat.natCast_toNat (widimWith_lt_top (hρ.dynDistFinset T hS'_ne) hε).ne).symm.le
  obtain ⟨r, V, hVo, hVc, hVmult, hVmesh⟩ :=
    (widimWith_le_nat_iff_exists_isOpen_cover (hρ.dynDistFinset T hS'_ne)).mp hdS
  let 𝒥 := finsetCoverJoin (Multiplicative ℤ) S 𝒰
  have h𝒥_cov : (⋃ W ∈ 𝒥, W) = Set.univ := iUnion_finsetCoverJoin_eq_univ h𝒰_cov
  let 𝒱 : Finset (Set X) := Finset.univ.image V
  refine (coverDim_le_iff (fun _ hW ↦ isOpen_mem_finsetCoverJoin h𝒰_open hW) h𝒥_cov).mpr
    ⟨𝒱, fun _ hW ↦ by rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩; exact hVo i,
      Set.eq_univ_of_forall fun x ↦ ?_, fun W hW ↦ ?_, coverOrder_le_of_forall 𝒱 fun x ↦ ?_⟩
  · obtain ⟨i, hxi⟩ := Set.mem_iUnion.mp (hVc ▸ Set.mem_univ x)
    exact Set.mem_iUnion₂.mpr ⟨V i, Finset.mem_image_of_mem V (Finset.mem_univ i), hxi⟩
  · rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩
    rcases (V i).eq_empty_or_nonempty with hVi_emp | ⟨x₀, hx₀⟩
    · obtain ⟨Z, hZ, _⟩ := Set.mem_iUnion₂.mp (h𝒥_cov ▸ Set.mem_univ ‹Nonempty X›.some)
      exact ⟨Z, hZ, hVi_emp ▸ Set.empty_subset Z⟩
    · choose f hfU hfb using fun g : S ↦ hleb (g.val • x₀)
      refine ⟨⋂ g : S, g.val⁻¹ • f g, mem_finsetCoverJoin_iff.mpr ⟨f, hfU, rfl⟩, fun x hx ↦ ?_⟩
      refine Set.mem_iInter.mpr fun g ↦ Set.mem_smul_set_iff_inv_smul_mem.mpr ?_
      rw [inv_inv]
      exact hfb g (g.val • x) ((le_dynDistFinset_of_mem T ρ
        (Finset.mem_image_of_mem _ g.property) x x₀).trans_lt (hVmesh i x hx x₀ hx₀))
  · have himg : {W : Set X | W ∈ 𝒱 ∧ x ∈ W} ⊆ V '' {i : Fin r | x ∈ V i} := fun W ⟨hW, hxW⟩ ↦ by
      rcases Finset.mem_image.mp hW with ⟨i, _, rfl⟩; exact ⟨i, hxW, rfl⟩
    exact (Set.ncard_le_ncard himg ((Set.toFinite _).image V)).trans
      ((Set.ncard_image_le (Set.toFinite _)).trans (hVmult x))

private lemma widimWith_dynDistFinset_block_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ) (T : X ≃ₜ X)
    {ε : ℝ} (hε : 0 < ε) {m : ℕ} (hm : 0 < m) {S' Q : Finset ℤ}
    (hBQ_sub : (Q.biUnion fun q ↦ Finset.Ico (q * (m : ℤ)) (q * (m : ℤ) + (m : ℤ))) ⊆ S') :
    widimWith (dynDistFinset T ρ S') ε ≤
      ((Q.card * (widimWith (dynDist (⇑T) ρ m) ε).toNat +
        (S' \ Q.biUnion fun q ↦ Finset.Ico (q * (m : ℤ)) (q * (m : ℤ) + (m : ℤ))).card *
          (widimWith ρ ε).toNat : ℕ) : ℕ∞) := by
  let B : ℤ → Finset ℤ := fun q ↦ Finset.Ico (q * (m : ℤ)) (q * (m : ℤ) + (m : ℤ))
  let R : Finset ℤ := S' \ Q.biUnion B
  let dm : ℕ := (widimWith (dynDist (⇑T) ρ m) ε).toNat
  let d₁ : ℕ := (widimWith ρ ε).toNat
  have hdm_coe : widimWith (dynDist (⇑T) ρ m) ε = (dm : ℕ∞) :=
    (ENat.natCast_toNat (widimWith_lt_top (hρ.dynDist T.continuous hm) hε).ne).symm
  have hd₁_coe : widimWith ρ ε = (d₁ : ℕ∞) :=
    (ENat.natCast_toNat (widimWith_lt_top hρ hε).ne).symm
  have hB_widim : ∀ q ∈ Q, widimWith (dynDistFinset T ρ (B q)) ε = (dm : ℕ∞) := fun q _ ↦ by
    have hBq_img : B q = (Finset.Ico 0 (m : ℤ)).image (q * (m : ℤ) + ·) := by
      ext w; simp only [B, Finset.mem_Ico, Finset.mem_image]
      exact ⟨fun _ ↦ ⟨w - q * (m : ℤ), by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [hBq_img, widimWith_dynDistFinset_image_add_left,
      dynDistFinset_Ico_zero_eq_dynDist T ρ hm, hdm_coe]
  have hR_widim : ∀ r ∈ R, widimWith (dynDistFinset T ρ {r}) ε = (d₁ : ℕ∞) := fun r _ ↦ by
    have hr_img : ({r} : Finset ℤ) = (Finset.Ico 0 ((1 : ℕ) : ℤ)).image (r + ·) := by
      ext w; simp only [Finset.mem_singleton, Finset.mem_image, Finset.mem_Ico, Nat.cast_one]
      exact ⟨fun _ ↦ ⟨0, by omega, by omega⟩, fun ⟨_, _, _⟩ ↦ by omega⟩
    rw [hr_img, widimWith_dynDistFinset_image_add_left,
      dynDistFinset_Ico_zero_eq_dynDist T ρ zero_lt_one,
      show dynDist (⇑T) ρ 1 = ρ from funext₂ (dynDist_one (⇑T) ρ), hd₁_coe]
  calc widimWith (dynDistFinset T ρ S') ε
      = widimWith (dynDistFinset T ρ (Q.biUnion B ∪ R)) ε := by
        rw [Finset.union_sdiff_of_subset hBQ_sub]
    _ ≤ widimWith (dynDistFinset T ρ (Q.biUnion B)) ε +
          widimWith (dynDistFinset T ρ (R.biUnion fun r ↦ {r})) ε := by
        rw [show (R.biUnion fun r ↦ ({r} : Finset ℤ)) = R by ext; simp]
        exact widimWith_dynDistFinset_union_le T hρ _ _ hε
    _ ≤ (∑ q ∈ Q, widimWith (dynDistFinset T ρ (B q)) ε) +
          ∑ r ∈ R, widimWith (dynDistFinset T ρ {r}) ε :=
        add_le_add (widimWith_dynDistFinset_biUnion_le T hρ Q B hε)
          (widimWith_dynDistFinset_biUnion_le T hρ R (fun r ↦ {r}) hε)
    _ = ((Q.card * dm + R.card * d₁ : ℕ) : ℕ∞) := by
        rw [Finset.sum_congr rfl hB_widim, Finset.sum_congr rfl hR_widim, Finset.sum_const,
          Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; norm_cast

private lemma mulAction_meanDim_le_gromov_meanDim {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {ρ : X → X → ℝ} (hρ : TopologicalSpace.IsCompatibleMetric ρ)
    (T : X ≃ₜ X) :
    @MulAction.meanDim (Multiplicative ℤ) X _ _ (Homeomorph.mulActionMultiplicativeInt T) ≤
      meanDim (⇑T) := by
  classical
  let _ : MulAction (Multiplicative ℤ) X := Homeomorph.mulActionMultiplicativeInt T
  have : ContinuousConstSMul (Multiplicative ℤ) X :=
    T.continuousConstSMul_mulActionMultiplicativeInt
  by_cases htop : meanDim (⇑T) = ⊤
  · rw [htop]; exact le_top
  let μ : ℝ := (meanDim (⇑T)).toReal
  have hμ_nonneg : 0 ≤ μ := ENNReal.toReal_nonneg
  have hμ_eq : ENNReal.ofReal μ = meanDim (⇑T) := ENNReal.ofReal_toReal htop
  rw [← hμ_eq]
  refine ENNReal.le_of_forall_pos_le_add fun η_nn hη_nn _ ↦ ?_
  let η : ℝ := η_nn
  have hη : 0 < η := NNReal.coe_pos.mpr hη_nn
  rw [show ENNReal.ofReal μ + (η_nn : ℝ≥0∞) = ENNReal.ofReal (μ + η) by
    rw [ENNReal.ofReal_add hμ_nonneg hη.le, ENNReal.ofReal_coe_nnreal]]
  refine ((MulAction.meanDim_lt_ofReal_iff_of_pos (by linarith : 0 < μ + η)).mpr ?_).le
  refine ⟨by linarith, η / 2, half_pos hη, fun 𝒰 h𝒰_open h𝒰_cov ↦ ?_⟩
  obtain ⟨ε, hε, hleb⟩ := exists_lebesgue_number_of_isCompatibleMetric hρ h𝒰_open h𝒰_cov
  have hm_exists : ∃ m : ℕ, 0 < m ∧
      ((widimWith (dynDist (⇑T) ρ m) ε).toNat : ℝ) / (m : ℝ) < μ + η / 6 := by
    have hlt : meanWidimWith (⇑T) ρ ε < ENNReal.ofReal (μ + η / 6) :=
      ((le_meanDim_of_isCompatibleMetric hρ hε).trans_eq hμ_eq.symm).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    rcases (meanWidimWith_def (⇑T) ρ ε ▸ sInf_lt_iff).mp hlt with ⟨_, ⟨m, hm, rfl⟩, hm_lt⟩
    dsimp only at hm_lt
    have hm_fin := widimWith_lt_top (hρ.dynDist T.continuous hm) hε
    rw [show (widimWith (dynDist (⇑T) ρ m) ε).toENNReal =
        ((widimWith (dynDist (⇑T) ρ m) ε).toNat : ℝ≥0∞) by
      rw [← ENat.toENNReal_coe, ENat.natCast_toNat hm_fin.ne],
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast m,
      ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hm)] at hm_lt
    exact ⟨m, hm, (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hm_lt⟩
  obtain ⟨m, hm, hdm_lt⟩ := hm_exists
  let dm : ℕ := (widimWith (dynDist (⇑T) ρ m) ε).toNat
  let d₁ : ℕ := (widimWith ρ ε).toNat
  let δ : ℝ := min (1 / 4) ((η / 6) / ((d₁ : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (6 / η)
  let L : ℕ := max m N₀
  let F : Finset (Multiplicative ℤ) :=
    (Finset.Ico (-(L : ℤ)) ((L : ℤ) + 1)).image Multiplicative.ofAdd
  have h1_mem_F : (1 : Multiplicative ℤ) ∈ F :=
    Finset.mem_image.mpr ⟨0, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
  have hF_card : F.card = 2 * L + 1 := by
    rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Ico]; omega
  refine ⟨F, δ, hδ_pos, fun S hS_ne hS_inv ↦ ?_⟩
  let S' : Finset ℤ := S.image Multiplicative.toAdd
  have hS'_card : S'.card = S.card :=
    Finset.card_image_of_injective _ Multiplicative.toAdd.injective
  have hS'_ne : S'.Nonempty := hS_ne.image _
  have hcov_le : coverDim (finsetCoverJoin (Multiplicative ℤ) S 𝒰) ≤
      (widimWith (dynDistFinset T ρ S') ε).toNat + 1 :=
    coverDim_finsetCoverJoin_le_widimWith_add_one hρ T h𝒰_open h𝒰_cov hε hleb hS_ne
  let B : ℤ → Finset ℤ := fun q ↦ Finset.Ico (q * (m : ℤ)) (q * (m : ℤ) + (m : ℤ))
  let Q : Finset ℤ := (S'.image fun z ↦ z / (m : ℤ)).filter fun q ↦ B q ⊆ S'
  let R : Finset ℤ := S' \ Q.biUnion B
  have hBQ_sub : Q.biUnion B ⊆ S' :=
    Finset.biUnion_subset.mpr fun _ hq ↦ (Finset.mem_filter.mp hq).2
  have hB_disj : (Q : Set ℤ).PairwiseDisjoint B := fun _ _ _ _ hne ↦
    Finset.disjoint_left.mpr fun z hz₁ hz₂ ↦ hne <| by
      rw [Finset.mem_Ico] at hz₁ hz₂; have : (0 : ℤ) < m := Nat.cast_pos.mpr hm; nlinarith
  have hQ_card_mul : Q.card * m ≤ S.card := by
    have hB_card : ∀ q ∈ Q, (B q).card = m := fun q _ ↦ by dsimp [B]; rw [Int.card_Ico]; omega
    have hcard_bi : (Q.biUnion B).card = Q.card * m := by
      rw [Finset.card_biUnion hB_disj, Finset.sum_congr rfl hB_card, Finset.sum_const, smul_eq_mul]
    exact hS'_card ▸ hcard_bi ▸ Finset.card_le_card hBQ_sub
  let I_int : Set (Multiplicative ℤ) := ⋂ g ∈ F, g • (S : Set (Multiplicative ℤ))
  have hI_sub_S : I_int ⊆ (S : Set (Multiplicative ℤ)) := fun x hx ↦ by
    simpa using Set.mem_iInter₂.mp hx 1 h1_mem_F
  have hinv_ineq := hS_inv ⟨1, h1_mem_F⟩
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hI_ncard_pos : 0 < I_int.ncard := by
    by_contra h0; rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hinv_ineq; nlinarith
  have hF_le_S : F.card ≤ S.card := by
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_of_ncard_ne_zero hI_ncard_pos.ne'
    exact Finset.card_le_card_of_injOn (fun g ↦ g⁻¹ * x₀)
      (fun g hg ↦ by
        have hxg := Set.mem_iInter₂.mp hx₀ g hg
        rw [Set.mem_smul_set_iff_inv_smul_mem] at hxg; simpa using hxg)
      (fun _ _ _ _ heq ↦ inv_injective (mul_right_cancel heq))
  have hR_card_lt : (R.card : ℝ) < δ * (S.card : ℝ) := by
    have hR_inj : Multiplicative.ofAdd '' (R : Set ℤ) ⊆ (S : Set (Multiplicative ℤ)) \ I_int := by
      rintro _ ⟨z, hzR, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sdiff] at hzR
      rcases Finset.mem_image.mp hzR.1 with ⟨s₀, hs₀, hs₀_eq⟩
      refine ⟨by rw [← hs₀_eq, ofAdd_toAdd]; exact hs₀, fun hxI ↦ ?_⟩
      let q : ℤ := z / (m : ℤ)
      have hm_pos : (0 : ℤ) < m := Nat.cast_pos.mpr hm
      have hz_Bq : z ∈ B q := Finset.mem_Ico.mpr <| by
        have := Int.emod_nonneg z hm_pos.ne'; have := Int.emod_lt_of_pos z hm_pos
        have := Int.emod_add_ediv_mul z (m : ℤ); dsimp [q]; constructor <;> nlinarith
      have hnot_sub : ¬ B q ⊆ S' := fun hsub ↦
        hzR.2 (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr
          ⟨Finset.mem_image_of_mem _ hzR.1, hsub⟩, hz_Bq⟩)
      obtain ⟨y, hyB, hy_not_S'⟩ := Finset.not_subset.mp hnot_sub
      have hk_F : Multiplicative.ofAdd (z - y) ∈ F := Finset.mem_image.mpr ⟨z - y,
        Finset.mem_Ico.mpr <| by
          rw [Finset.mem_Ico] at hz_Bq hyB
          have : (m : ℤ) ≤ (L : ℤ) := Nat.cast_le.mpr (le_max_left m N₀); omega, rfl⟩
      have hmem_k := Set.mem_iInter₂.mp hxI _ hk_F
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hmem_k
      have hy_mem : Multiplicative.ofAdd y ∈ S := by
        rwa [← show (Multiplicative.ofAdd (z - y))⁻¹ • Multiplicative.ofAdd z =
          Multiplicative.ofAdd y by ext; simp]
      exact hy_not_S' (Finset.mem_image.mpr ⟨Multiplicative.ofAdd y, hy_mem, rfl⟩)
    have hR_le_diff : R.card ≤ ((S : Set (Multiplicative ℤ)) \ I_int).ncard := by
      rw [← Set.ncard_coe_finset R,
        ← Set.ncard_image_of_injective (R : Set ℤ) Multiplicative.ofAdd.injective]
      exact Set.ncard_le_ncard hR_inj S.finite_toSet.sdiff
    have hadd_ncard : ((S : Set (Multiplicative ℤ)) \ I_int).ncard + I_int.ncard = S.card := by
      rw [← Set.ncard_coe_finset S]
      exact Set.ncard_sdiff_add_ncard_of_subset hI_sub_S S.finite_toSet
    have : (R.card : ℝ) + ((I_int.ncard : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast (Nat.add_le_add_right hR_le_diff I_int.ncard).trans_eq hadd_ncard
    linarith
  have hdS_nat : (widimWith (dynDistFinset T ρ S') ε).toNat ≤ Q.card * dm + R.card * d₁ :=
    Nat.cast_le.mp ((ENat.natCast_toNat (widimWith_lt_top (hρ.dynDistFinset T hS'_ne) hε).ne).symm ▸
      widimWith_dynDistFinset_block_le hρ T hε hm hBQ_sub)
  have hcov_real : (coverDim (finsetCoverJoin (Multiplicative ℤ) S 𝒰) : ℝ) ≤
      (Q.card : ℝ) * (dm : ℝ) + (R.card : ℝ) * (d₁ : ℝ) + 1 := by
    exact_mod_cast hcov_le.trans (Nat.add_le_add_right hdS_nat 1)
  have hterm1 : (Q.card : ℝ) * (dm : ℝ) ≤ (μ + η / 6) * (S.card : ℝ) := by
    have hdm_mul : (dm : ℝ) ≤ (μ + η / 6) * (m : ℝ) :=
      ((div_lt_iff₀ (Nat.cast_pos.mpr hm)).mp hdm_lt).le
    have hQ_real : (Q.card : ℝ) * (m : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hQ_card_mul
    nlinarith [Nat.cast_nonneg (α := ℝ) Q.card]
  have hterm2 : (R.card : ℝ) * (d₁ : ℝ) ≤ (η / 6) * (S.card : ℝ) := by
    have hδ_d1 : δ * ((d₁ : ℝ) + 1) ≤ η / 6 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith [Nat.cast_nonneg (α := ℝ) d₁]
  have hterm3 : (1 : ℝ) < (η / 6) * (S.card : ℝ) := by
    have : N₀ ≤ L := le_max_right m N₀
    have hN₀_lt_S : (N₀ : ℝ) < (S.card : ℝ) := by exact_mod_cast (by omega : N₀ < S.card)
    rw [div_lt_iff₀ hη] at hN₀; nlinarith
  linarith

/-- **Equivalence of Gromov metric mean dimension and Følner open-cover mean dimension**: for any
self-homeomorphism $T : X \simeq_t X$ of a compact metrizable space $X$,
`Dynamics.meanDim ⇑T` equals `MulAction.meanDim` for `Homeomorph.mulActionMultiplicativeInt T`. -/
theorem meanDim_homeomorph_eq_mulAction_meanDim {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [TopologicalSpace.MetrizableSpace X] (T : X ≃ₜ X) :
    meanDim (⇑T) =
      @MulAction.meanDim (Multiplicative ℤ) X _ _ (Homeomorph.mulActionMultiplicativeInt T) := by
  rcases isEmpty_or_nonempty X with _ | _
  · have hmul0 : @MulAction.meanDim (Multiplicative ℤ) X _ _
        (Homeomorph.mulActionMultiplicativeInt T) = 0 :=
      @MulAction.meanDim_eq_zero_of_hasCoveringDimLE (Multiplicative ℤ) X _ _ _
        (Homeomorph.mulActionMultiplicativeInt T) T.continuousConstSMul_mulActionMultiplicativeInt 0
        (hasCoveringDimLT_of_isEmpty X 1)
    rw [hmul0]
    exact nonpos_iff_eq_zero.mp (sSup_le <| by
      rintro _ ⟨ρ, _, ε, _, rfl⟩
      exact (meanWidimWith_le_div (⇑T) ρ ε zero_lt_one).trans (by simp))
  · obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric X
    exact le_antisymm (gromov_meanDim_le_mulAction_meanDim hρ T)
      (mulAction_meanDim_le_gromov_meanDim hρ T)

end MulActionMeanDimBridge

/-! ### Functoriality, iterate scaling, and full Hilbert cube shifts -/

section FunctorialityAndScaling

/-- On an empty topological space, `Dynamics.meanDim T = 0`. -/
@[simp, grind =]
theorem meanDim_of_isEmpty {X : Type*} [TopologicalSpace X] [IsEmpty X] (T : X → X) :
    meanDim T = 0 :=
  nonpos_iff_eq_zero.mp (sSup_le <| by
    rintro _ ⟨ρ, _, ε, _, rfl⟩
    exact (meanWidimWith_le_div T ρ ε zero_lt_one).trans (by simp))

/-- On any compact space $X$, the identity map has Gromov mean dimension $0$. -/
@[simp, grind =]
theorem meanDim_id {X : Type*} [TopologicalSpace X] [CompactSpace X] :
    meanDim (id : X → X) = 0 := by
  apply nonpos_iff_eq_zero.mp
  apply sSup_le
  rintro _ ⟨ρ, hρ, ε, hε, rfl⟩
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp (widimWith_lt_top hρ hε).ne
  simpa using meanWidimWith_le_of_linear_bound (d := 0) (C := d) fun {n} hn ↦ by
    have hid : dynDist (id : X → X) ρ n = ρ := funext₂ fun x x' ↦ le_antisymm
      ((dynDist_le_iff hn).mpr fun _ _ ↦ by simp)
      (by simpa using le_dynDist_of_lt (id : X → X) ρ hn x x')
    simp [hid, ← hd]

/-- Every map $T : X \to X$ on a compact space with `coveringDim X < ⊤` has `meanDim T = 0`. -/
theorem meanDim_eq_zero_of_coveringDim_lt_top {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : X → X} (h : coveringDim X < ⊤) : meanDim T = 0 := by
  rcases isEmpty_or_nonempty X with _ | _
  · exact meanDim_of_isEmpty T
  · induction hdim : coveringDim X with
    | bot => exact False.elim (coveringDim_eq_bot_iff.mp hdim |>.false ‹Nonempty X›.some)
    | coe d_top =>
      rw [hdim] at h
      obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp (WithBot.coe_lt_coe.mp h).ne
      have hX_dim : HasCoveringDimLE X d := coveringDim_le_iff.mp hdim.le
      apply nonpos_iff_eq_zero.mp
      apply sSup_le
      rintro _ ⟨ρ, hρ, ε, hε, rfl⟩
      have : TopologicalSpace.MetrizableSpace X := hρ.metrizableSpace
      obtain ⟨j, hj⟩ := hX_dim.exists_isClosedEmbedding_euclideanSpace
      let P : Type := Set.range j
      have : CompactSpace P := isCompact_iff_compactSpace.mp (isCompact_range hj.continuous)
      have hneP : Nonempty P := Nonempty.map (fun x ↦ ⟨j x, Set.mem_range_self x⟩) ‹Nonempty X›
      have hP_dim : coveringDim P ≤ (d : WithBot ℕ∞) :=
        hj.isEmbedding.toHomeomorph.coveringDim_congr ▸ hdim.le
      simpa using meanWidimWith_le_of_linear_bound (d := 0) (C := d) fun {n} hn ↦ by
        have hle_d : widimWith (dynDist T ρ n) ε ≤ (d : ℕ∞) :=
          sInf_le (a := (d : ℕ∞)) ⟨P, inferInstance, inferInstance, inferInstance, hneP,
            hj.isEmbedding.toHomeomorph,
            IsEpsEmbeddingWith.of_injective hj.isEmbedding.toHomeomorph.continuous
              hj.isEmbedding.toHomeomorph.injective hε fun x ↦ le_antisymm
                ((dynDist_le_iff hn).mpr fun i _ ↦ (hρ.dist_self (T^[i] x)).le)
                ((hρ.nonneg x x).trans (le_dynDist_of_lt T ρ hn x x)), hP_dim⟩
        simpa using hle_d

/-- Monotonicity of Gromov mean dimension under continuous injective equivariant maps into compact
metrizable spaces. -/
theorem meanDim_le_of_semiconj_injective {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {T : X → X} {S : Y → Y} {f : X → Y}
    (hf : Continuous f) (hinj : Injective f) (hconj : Semiconj f T S) : meanDim T ≤ meanDim S := by
  obtain ⟨ρY, hρY⟩ := TopologicalSpace.exists_isCompatibleMetric Y
  have hρX := hρY.comap (hf.isClosedEmbedding hinj).isEmbedding
  rw [meanDim_eq_sSup_meanWidimWith T hρX, meanDim_eq_sSup_meanWidimWith S hρY]
  apply sSup_le
  rintro _ ⟨ε, hε, rfl⟩
  refine le_trans ?_ (le_sSup ⟨ε, hε, rfl⟩)
  apply le_sInf
  rintro _ ⟨n, hn, rfl⟩
  refine (meanWidimWith_le_div T _ ε hn).trans <|
    ENNReal.div_le_div_right (ENat.toENNReal_mono <| widimWith_le_of_distanceIncreasing hf
      fun x x' ↦ (dynDist_le_iff hn).mpr fun i hi ↦ ?_) _
  rw [hconj.iterate_right i x, hconj.iterate_right i x']
  exact le_dynDist_of_lt S ρY hi (f x) (f x')

/-- Dynamical embeddings into compact metrizable systems do not increase Gromov mean dimension. -/
theorem DynamicalEmbedsIn.meanDim_le {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y]
    {T : X → X} {S : Y → Y} (h : DynamicalEmbedsIn T S) : meanDim T ≤ meanDim S := by
  obtain ⟨φ, hφ, hsemi⟩ := dynamicalEmbedsIn_iff_exists_isClosedEmbedding.mp h
  exact meanDim_le_of_semiconj_injective hφ.continuous hφ.injective hsemi

private lemma meanDim_le_of_homeomorph_semiconj {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {T : X → X} {S : Y → Y} (e : X ≃ₜ Y) (hconj : Semiconj e T S) :
    meanDim T ≤ meanDim S := by
  apply sSup_le
  rintro _ ⟨ρX, hρX, ε, hε, rfl⟩
  let ρY : Y → Y → ℝ := fun y y' ↦ ρX (e.symm y) (e.symm y')
  refine le_trans ?_ (le_meanDim_of_isCompatibleMetric (hρX.comap e.symm.isEmbedding) hε)
  apply le_sInf
  rintro _ ⟨n, hn, rfl⟩
  refine (meanWidimWith_le_div T ρX ε hn).trans <|
    ENNReal.div_le_div_right (ENat.toENNReal_mono <| widimWith_le_of_distanceIncreasing e.continuous
      fun x x' ↦ (dynDist_le_iff hn).mpr fun i hi ↦ ?_) _
  have hsymm : ∀ z, e.symm (S^[i] (e z)) = T^[i] z := fun z ↦
    e.injective (by rw [e.apply_symm_apply, hconj.iterate_right i z])
  rw [← hsymm x, ← hsymm x']; exact le_dynDist_of_lt S ρY hi (e x) (e x')

/-- Topological conjugacy invariance of Gromov mean dimension. -/
theorem IsTopologicallyConjugate.meanDim_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {T : X → X} {S : Y → Y} (h : IsTopologicallyConjugate T S) : meanDim T = meanDim S := by
  obtain ⟨e, he⟩ := isTopologicallyConjugate_iff.mp h
  obtain ⟨e', he'⟩ := isTopologicallyConjugate_iff.mp h.symm
  exact le_antisymm (meanDim_le_of_homeomorph_semiconj e he)
    (meanDim_le_of_homeomorph_semiconj e' he')

/-- **Iterate scaling formula**: on a compact metrizable space $X$, for continuous $T : X \to X$
and $k \in \mathbb{N}$, $\mathrm{mdim}(X, T^k) = k \cdot \mathrm{mdim}(X, T)$. -/
theorem meanDim_iterate {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] {T : X → X} (hT : Continuous T) (k : ℕ) :
    meanDim (T^[k]) = (k : ℝ≥0∞) * meanDim T := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · obtain ⟨ρ, hρ⟩ := TopologicalSpace.exists_isCompatibleMetric X
    have hρk := hρ.dynDist hT hk
    have hscale : ∀ {ε : ℝ}, 0 < ε →
        meanWidimWith (T^[k]) (dynDist T ρ k) ε = (k : ℝ≥0∞) * meanWidimWith T ρ ε :=
      fun {ε} hε ↦ by
        have hnk_top : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
          tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N, fun _ hn ↦ by nlinarith⟩
        refine tendsto_nhds_unique (tendsto_widimWith_dynDist_div_atTop hρk (hT.iterate k) hε)
          ((ENNReal.Tendsto.const_mul
            ((tendsto_widimWith_dynDist_div_atTop hρ hT hε).comp hnk_top)
            (Or.inr (ENNReal.natCast_ne_top k))).congr' ?_)
        filter_upwards [eventually_gt_atTop 0] with n hn
        dsimp only [Function.comp_apply]
        rw [dynDist_iterate T ρ hk hn, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv,
          ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))
            (Or.inl (ENNReal.natCast_ne_top n)), ← mul_assoc, mul_comm (k : ℝ≥0∞), mul_assoc]
        congr 1
        rw [← mul_assoc, mul_right_comm,
          ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk.ne') (ENNReal.natCast_ne_top k), one_mul]
    rw [meanDim_eq_sSup_meanWidimWith (T^[k]) hρk, meanDim_eq_sSup_meanWidimWith T hρ,
      ENNReal.mul_sSup]
    refine le_antisymm (sSup_le ?_) (iSup₂_le ?_)
    · rintro _ ⟨ε, hε, rfl⟩
      rw [hscale hε]
      exact le_iSup₂ (f := fun x (_ : x ∈ meanWidimWith T ρ '' Set.Ioi 0) ↦ (k : ℝ≥0∞) * x)
        (meanWidimWith T ρ ε) ⟨ε, hε, rfl⟩
    · rintro _ ⟨ε, hε, rfl⟩
      exact hscale hε ▸ le_sSup ⟨ε, hε, rfl⟩

/-- Inversion invariance $\mathrm{mdim}(X, T^{-1}) = \mathrm{mdim}(X, T)$ for homeomorphisms. -/
@[simp]
theorem meanDim_homeomorph_symm {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) :
    meanDim (⇑T.symm) = meanDim (⇑T) := by
  have hwidim : ∀ (ρ : X → X → ℝ) (n : ℕ) (ε : ℝ),
      widimWith (dynDist (⇑T.symm) ρ n) ε = widimWith (dynDist (⇑T) ρ n) ε := fun ρ n ε ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [show dynDist (⇑T.symm) ρ 0 = dynDist (⇑T) ρ 0 by ext; simp]
    · let e : X ≃ₜ X := T ^ ((n - 1 : ℕ) : ℤ)
      have hdist : ∀ x x' : X, dynDist (⇑T.symm) ρ n (e x) (e x') = dynDist (⇑T) ρ n x x' :=
        fun x x' ↦ by
          have step : ∀ {z : X} {i : ℕ}, i < n → (⇑T.symm)^[i] (e z) = (⇑T)^[n - 1 - i] z :=
            fun {z i} hi ↦ by
              rw [← homeomorph_zpow_natCast_eq_iterate, homeomorph_symm_zpow_apply,
                ← homeomorph_zpow_add_apply,
                show -(i : ℤ) + ((n - 1 : ℕ) : ℤ) = ((n - 1 - i : ℕ) : ℤ) by omega,
                homeomorph_zpow_natCast_eq_iterate]
          refine le_antisymm ((dynDist_le_iff hn).mpr fun i hi ↦ ?_)
            ((dynDist_le_iff hn).mpr fun j hj ↦ ?_)
          · rw [step hi, step hi]; exact le_dynDist_of_lt (⇑T) ρ (by omega) x x'
          · have hjn : n - 1 - j < n := by omega
            have h1 := step (z := x) hjn; have h2 := step (z := x') hjn
            rw [show n - 1 - (n - 1 - j) = j by omega] at h1 h2
            rw [← h1, ← h2]; exact le_dynDist_of_lt (⇑T.symm) ρ hjn (e x) (e x')
      have hle₁ : widimWith (dynDist (⇑T.symm) ρ n) ε ≤ widimWith (dynDist (⇑T) ρ n) ε :=
        widimWith_le_of_distanceIncreasing e.symm.continuous fun x x' ↦ by
          have h := hdist (e.symm x) (e.symm x')
          rw [e.apply_symm_apply, e.apply_symm_apply] at h
          exact h.le
      have hle₂ : widimWith (dynDist (⇑T) ρ n) ε ≤ widimWith (dynDist (⇑T.symm) ρ n) ε :=
        widimWith_le_of_distanceIncreasing e.continuous fun x x' ↦ (hdist x x').symm.le
      exact le_antisymm hle₁ hle₂
  simp only [meanDim_def, meanWidimWith_def, hwidim]

/-- **Integer-power scaling formula**: for $T : X \simeq_t X$ on compact metrizable $X$ and
$m \in \mathbb{Z}$, $\mathrm{mdim}(X, T^m) = \lvert m \rvert \cdot \mathrm{mdim}(X, T)$. -/
theorem meanDim_homeomorph_zpow {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] (T : X ≃ₜ X) (m : ℤ) :
    meanDim ⇑(T ^ m) = (m.natAbs : ℝ≥0∞) * meanDim (⇑T) := by
  cases m with
  | ofNat k =>
    simp only [Int.ofNat_eq_natCast, funext (homeomorph_zpow_natCast_eq_iterate T k),
      Int.natAbs_natCast]
    exact meanDim_iterate T.continuous k
  | negSucc k =>
    have heq : ⇑(T ^ Int.negSucc k) = (⇑T.symm)^[k + 1] := funext fun x ↦ by
      change ((T ^ (-((k + 1 : ℕ) : ℤ))) x) = (⇑T.symm)^[k + 1] x
      rw [← homeomorph_symm_zpow_apply, homeomorph_zpow_natCast_eq_iterate]
    rw [heq, meanDim_iterate T.symm.continuous (k + 1), meanDim_homeomorph_symm]; rfl

end FunctorialityAndScaling

section FullShifts

private lemma exists_window_bound_of_compact_pi {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {ρA : A → A → ℝ} (hρA : TopologicalSpace.IsCompatibleMetric ρA)
    {ρZ : (ℤ → A) → (ℤ → A) → ℝ} (hρZ : TopologicalSpace.IsCompatibleMetric ρZ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (M : ℕ) (δ : ℝ), 0 < δ ∧ ∀ x x' : ℤ → A,
      (∀ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ρA (x k) (x' k) < δ) → ρZ x x' < ε := by
  let C : Set ((ℤ → A) × (ℤ → A)) := {q | ε ≤ ρZ q.1 q.2}
  have hC_comp : IsCompact C := (isClosed_le continuous_const hρZ.continuous).isCompact
  let O : ℕ → Set ((ℤ → A) × (ℤ → A)) := fun M ↦
    ⋃ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), {q | 1 / ((M : ℝ) + 1) < ρA (q.1 k) (q.2 k)}
  have hO_open : ∀ M, IsOpen (O M) := fun _ ↦ isOpen_biUnion fun k _ ↦ by
    have hp : Continuous (fun q : (ℤ → A) × (ℤ → A) ↦ (q.1 k, q.2 k)) :=
      ((continuous_apply k).comp continuous_fst).prodMk ((continuous_apply k).comp continuous_snd)
    exact isOpen_lt continuous_const (hρA.continuous.comp hp)
  have hO_mono : Monotone O := fun M₁ M₂ hle q hq ↦ by
    rcases Set.mem_iUnion₂.mp hq with ⟨k, hk, hkq⟩; rw [Finset.mem_Icc] at hk
    have hm1_pos : (0 : ℝ) < (M₁ : ℝ) + 1 := by positivity
    have hm_le : (M₁ : ℝ) + 1 ≤ (M₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hle 1
    exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      (one_div_le_one_div_of_le hm1_pos hm_le).trans_lt hkq⟩
  have hC_sub : C ⊆ ⋃ M : ℕ, O M := fun q hq ↦ by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp (hρZ.dist_pos.mp (hε.trans_le hq))
    have hpos : 0 < ρA (q.1 k₀) (q.2 k₀) := hρA.dist_pos.mpr hk₀
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ρA (q.1 k₀) (q.2 k₀))
    let M : ℕ := max k₀.natAbs N
    have hk_mem : k₀ ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
      have : k₀.natAbs ≤ M := le_max_left _ _
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hNM : (N : ℝ) < (M : ℝ) + 1 := by
      exact_mod_cast Nat.lt_succ_of_le (le_max_right k₀.natAbs N)
    rw [div_lt_iff₀ hpos] at hN
    have hM_pos : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    exact Set.mem_iUnion.mpr ⟨M, Set.mem_iUnion₂.mpr ⟨k₀, hk_mem,
      (div_lt_iff₀ hM_pos).mpr (by nlinarith)⟩⟩
  obtain ⟨s, hs⟩ := hC_comp.elim_finite_subcover O hO_open hC_sub
  let M : ℕ := s.sup id
  refine ⟨M, 1 / ((M : ℝ) + 1), by positivity, fun x x' hsmall ↦ ?_⟩
  by_contra hge
  have hmemC : (x, x') ∈ C := not_lt.mp hge
  obtain ⟨m, hms, hxm⟩ := Set.mem_iUnion₂.mp (hs hmemC)
  rcases Set.mem_iUnion₂.mp (hO_mono (Finset.le_sup (f := id) hms) hxm) with ⟨k, hk, hgt⟩
  exact (hsmall k hk).not_gt hgt

/-- **Alphabet covering-dimension upper bound for full shifts**: for any compact metrizable
alphabet $A$, $\mathrm{mdim}(A^\mathbb{Z}, \sigma) \le \dim(A)$. -/
theorem meanDim_twoSidedShift_le_coveringDim {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [TopologicalSpace.MetrizableSpace A] :
    meanDim ⇑(twoSidedShift A) ≤ ((coveringDim A).unbotD 0).toENNReal := by
  rcases isEmpty_or_nonempty A with hA | hA
  · have : IsEmpty (ℤ → A) := ⟨fun x ↦ hA.false (x 0)⟩; simp
  · induction hdim : coveringDim A with
    | bot => exact False.elim (coveringDim_eq_bot_iff.mp hdim |>.false hA.some)
    | coe d_enat =>
      rw [WithBot.unbotD_coe]
      rcases eq_or_ne d_enat ⊤ with rfl | hd_top
      · simp
      · obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hd_top
        rw [ENat.toENNReal_coe]
        have : TopologicalSpace.MetrizableSpace (ℤ → A) :=
          let _ : MetricSpace A := TopologicalSpace.metrizableSpaceMetric A
          inferInstance
        obtain ⟨ρA, hρA⟩ := TopologicalSpace.exists_isCompatibleMetric A
        obtain ⟨ρZ, hρZ⟩ := TopologicalSpace.exists_isCompatibleMetric (ℤ → A)
        rw [meanDim_eq_sSup_meanWidimWith _ hρZ]
        apply sSup_le
        rintro _ ⟨ε, hε, rfl⟩
        obtain ⟨M, δ, hδ, hwin⟩ := exists_window_bound_of_compact_pi hρA hρZ hε
        refine meanWidimWith_le_of_linear_bound (d := d) (C := 2 * M * d) fun {n} hn ↦ ?_
        have : Nonempty (Fin (n + 2 * M)) := ⟨⟨0, by omega⟩⟩
        let ρπ : (Fin (n + 2 * M) → A) → (Fin (n + 2 * M) → A) → ℝ :=
          fun u v ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ ρA (u j) (v j)
        let π : (ℤ → A) → (Fin (n + 2 * M) → A) := fun x j ↦ x ((j.val : ℤ) - (M : ℤ))
        have hstep : widimWith (dynDist ⇑(twoSidedShift A) ρZ n) ε ≤ widimWith ρπ δ :=
          widimWith_le_of_imp_lt (continuous_pi fun _ ↦ continuous_apply _) fun x x' hlt ↦
            (dynDist_lt_iff hn).mpr fun i hi ↦ hwin _ _ fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply]
              let idx : Fin (n + 2 * M) := ⟨(k + (i : ℤ) + (M : ℤ)).toNat, by omega⟩
              have hidx : (idx.val : ℤ) - (M : ℤ) = k + (i : ℤ) := by dsimp [idx]; omega
              simpa only [π, hidx] using (Finset.le_sup'
                (fun j : Fin (n + 2 * M) ↦ ρA (π x j) (π x' j)) (Finset.mem_univ idx)).trans_lt hlt
        have hwidim_A : widimWith ρA δ ≤ (d : ℕ∞) :=
          WithBot.coe_le_coe.mp ((widimWith_le_coveringDim hρA hδ).trans hdim.le)
        calc widimWith (dynDist ⇑(twoSidedShift A) ρZ n) ε
            ≤ widimWith ρπ δ := hstep
          _ ≤ ∑ _j : Fin (n + 2 * M), widimWith ρA δ := widimWith_pi_le (fun _ ↦ hρA) hδ
          _ ≤ ∑ _j : Fin (n + 2 * M), (d : ℕ∞) := Finset.sum_le_sum fun _ _ ↦ hwidim_A
          _ = ((n * d + 2 * M * d : ℕ) : ℕ∞) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← add_mul]
              norm_cast

private lemma exists_pos_forall_eval_lt {Z A : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [TopologicalSpace A] {ev : Z → A} (hev : Continuous ev) {ρA : A → A → ℝ}
    (hρA : TopologicalSpace.IsCompatibleMetric ρA) {ρZ : Z → Z → ℝ}
    (hρZ : TopologicalSpace.IsCompatibleMetric ρZ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε₀ > 0, ∀ x x' : Z, ρZ x x' < ε₀ → ρA (ev x) (ev x') < δ := by
  have hcont : Continuous (fun q : Z × Z ↦ ρA (ev q.1) (ev q.2)) :=
    hρA.continuous.comp ((hev.comp continuous_fst).prodMk (hev.comp continuous_snd))
  let K : Set (Z × Z) := {q | δ ≤ ρA (ev q.1) (ev q.2)}
  have hK_comp : IsCompact K := (isClosed_le continuous_const hcont).isCompact
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · refine ⟨1, zero_lt_one, fun x x' _ ↦ lt_of_not_ge fun hge ↦ ?_⟩
    have hmem : (x, x') ∈ K := hge
    rw [hK_emp] at hmem
    exact hmem.elim
  · obtain ⟨q₀, hq₀K, hmin⟩ := hK_comp.exists_isMinOn hK_ne hρZ.continuous.continuousOn
    have hq₀_ne : q₀.1 ≠ q₀.2 := fun heq ↦ by
      change δ ≤ ρA (ev q₀.1) (ev q₀.2) at hq₀K; rw [heq, hρA.dist_self] at hq₀K; linarith
    exact ⟨ρZ q₀.1 q₀.2, hρZ.dist_pos.mpr hq₀_ne, fun x x' hlt ↦
      lt_of_not_ge fun hge ↦ hlt.not_ge (isMinOn_iff.mp hmin (x, x') hge)⟩

/-- **Exact Gromov mean dimension of the full shift over $[0, 1]^D$**:
$\mathrm{mdim}(([0, 1]^D)^\mathbb{Z}, \sigma) = D$. -/
theorem meanDim_twoSidedShift_pi_unitInterval (D : ℕ) :
    meanDim ⇑(twoSidedShift (Fin D → unitInterval)) = (D : ℝ≥0∞) := by
  have hcov_le : coveringDim (Fin D → unitInterval) ≤ (D : WithBot ℕ∞) := by
    rw [← Metric.iSup_widim_eq_coveringDim]
    refine iSup₂_le fun δ hδ ↦ WithBot.coe_le_coe.mpr ?_
    by_cases hδ1 : δ < 1
    · exact (Metric.widim_pi_Icc_const hδ hδ1 D).le
    · exact (Metric.widim_anti (by linarith : (1 / 2 : ℝ) ≤ δ)).trans_eq
        (Metric.widim_pi_Icc_const (by norm_num) (by norm_num) D)
  have hle : meanDim ⇑(twoSidedShift (Fin D → unitInterval)) ≤ (D : ℝ≥0∞) := by
    refine meanDim_twoSidedShift_le_coveringDim.trans ?_
    induction hdim : coveringDim (Fin D → unitInterval) with
    | bot => exact False.elim (coveringDim_eq_bot_iff.mp hdim |>.false
        (fun _ ↦ ⟨0, unitInterval.zero_mem⟩))
    | coe d_enat =>
      rw [WithBot.unbotD_coe]; rw [hdim] at hcov_le
      simpa using ENat.toENNReal_mono (WithBot.coe_le_coe.mp hcov_le)
  refine le_antisymm hle ?_
  let A := Fin D → unitInterval
  obtain ⟨ρZ, hρZ⟩ := TopologicalSpace.exists_isCompatibleMetric (ℤ → A)
  obtain ⟨ε₀, hε₀, hsep₀⟩ := exists_pos_forall_eval_lt (continuous_apply (0 : ℤ))
    (TopologicalSpace.isCompatibleMetric_dist (X := A)) hρZ (by norm_num : (0 : ℝ) < 1 / 2)
  refine le_trans ?_ (le_meanDim_of_isCompatibleMetric hρZ hε₀)
  apply le_sInf
  rintro _ ⟨n, hn, rfl⟩
  let z₀ : unitInterval := ⟨0, unitInterval.zero_mem⟩
  let p₀ : A := fun _ ↦ z₀
  let ι : (Fin (n * D) → unitInterval) → (ℤ → A) := fun w k ↦
    if hk : 0 ≤ k ∧ k < (n : ℤ) then fun j ↦ w (finProdFinEquiv (⟨k.toNat, by omega⟩, j)) else p₀
  have hι_cont : Continuous ι := continuous_pi fun k ↦ by
    by_cases hk : 0 ≤ k ∧ k < (n : ℤ)
    · refine (continuous_pi fun j ↦
        continuous_apply (finProdFinEquiv (⟨k.toNat, by omega⟩, j))).congr fun _ ↦ ?_
      simp [ι, hk]
    · exact (continuous_const (y := p₀)).congr fun _ ↦ by simp [ι, hk]
  have hwidim_ge : ((n * D : ℕ) : ℕ∞) ≤ widimWith (dynDist ⇑(twoSidedShift A) ρZ n) ε₀ := by
    rw [← Metric.widim_pi_Icc_const (δ := 1 / 2) (τ := 1) (by norm_num) (by norm_num) (n * D)]
    refine widimWith_le_of_imp_lt hι_cont fun w w' hlt ↦
      (dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2)).mpr fun idx ↦ ?_
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective idx
    have h0 := hsep₀ _ _ ((dynDist_lt_iff hn).mp hlt i.val i.isLt)
    rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, zero_add] at h0
    have hi_b : 0 ≤ (i.val : ℤ) ∧ (i.val : ℤ) < (n : ℤ) :=
        ⟨Nat.cast_nonneg i.val, Nat.cast_lt.mpr i.isLt⟩
    have h1 : ι w (i.val : ℤ) = fun r ↦ w (finProdFinEquiv (i, r)) := by simp [ι, hi_b]
    have h2 : ι w' (i.val : ℤ) = fun r ↦ w' (finProdFinEquiv (i, r)) := by simp [ι, hi_b]
    rw [h1, h2] at h0
    exact (dist_le_pi_dist (fun r ↦ w (finProdFinEquiv (i, r)))
      (fun r ↦ w' (finProdFinEquiv (i, r))) j).trans_lt h0
  rw [show (D : ℝ≥0∞) = ((n * D : ℕ) : ℝ≥0∞) / (n : ℝ≥0∞) by
    rw [Nat.cast_mul, mul_comm (n : ℝ≥0∞), ENNReal.mul_div_cancel_right
      (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]]
  exact ENNReal.div_le_div_right (by simpa using ENat.toENNReal_mono hwidim_ge) _

/-- **Exact Gromov mean dimension of the Hilbert cube shift**:
$\mathrm{mdim}([0, 1]^\mathbb{Z}, \sigma) = 1$. -/
@[simp]
theorem meanDim_twoSidedShift_unitInterval : meanDim ⇑(twoSidedShift unitInterval) = 1 := by
  let e : (ℤ → (Fin 1 → unitInterval)) ≃ₜ (ℤ → unitInterval) :=
    Homeomorph.piCongrRight fun _ ↦ Homeomorph.funUnique (Fin 1) unitInterval
  have hconj : IsTopologicallyConjugate ⇑(twoSidedShift (Fin 1 → unitInterval))
      ⇑(twoSidedShift unitInterval) := isTopologicallyConjugate_iff.mpr ⟨e, fun _ ↦ by ext; rfl⟩
  rw [← hconj.meanDim_eq, meanDim_twoSidedShift_pi_unitInterval 1, Nat.cast_one]

/-- **Infinite Gromov mean dimension of the shift over $[0, 1]^\mathbb{N}$**:
$\mathrm{mdim}(([0, 1]^\mathbb{N})^\mathbb{Z}, \sigma) = \infty$. -/
@[simp]
theorem meanDim_twoSidedShift_nat_unitInterval :
    meanDim ⇑(twoSidedShift (ℕ → unitInterval)) = ⊤ := by
  by_contra hne
  let r : ℝ := (meanDim ⇑(twoSidedShift (ℕ → unitInterval))).toReal
  obtain ⟨D, hD⟩ := exists_nat_gt r
  let z₀ : unitInterval := ⟨0, unitInterval.zero_mem⟩
  let j : (Fin D → unitInterval) → (ℕ → unitInterval) := fun u m ↦
    if hm : m < D then u ⟨m, hm⟩ else z₀
  have hj_cont : Continuous j := continuous_pi fun m ↦ by
    by_cases hm : m < D
    · exact (continuous_apply ⟨m, hm⟩).congr fun _ ↦ by simp [j, hm]
    · exact (continuous_const (y := z₀)).congr fun _ ↦ by simp [j, hm]
  have hj_inj : Injective j :=
      fun _ _ h ↦ funext fun i ↦ by simpa [j, i.isLt] using congr_fun h i.val
  have hle : (D : ℝ≥0∞) ≤ meanDim ⇑(twoSidedShift (ℕ → unitInterval)) :=
    meanDim_twoSidedShift_pi_unitInterval D ▸ meanDim_le_of_semiconj_injective
      (continuous_pi fun k ↦ hj_cont.comp (continuous_apply k))
      (fun _ _ h ↦ funext fun k ↦ hj_inj (congr_fun h k)) (fun _ ↦ funext fun _ ↦ rfl)
  have hD_pos : (0 : ℝ) < D := ENNReal.toReal_nonneg.trans_lt hD
  have hlt : meanDim ⇑(twoSidedShift (ℕ → unitInterval)) < (D : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hne, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hD
  exact hlt.not_ge hle

/-- **Non-embeddability in $(([0, 1]^D)^\mathbb{Z}, \sigma)$ above mean dimension $D$**. -/
theorem not_dynamicalEmbedsIn_twoSidedShift_pi_unitInterval_of_lt_meanDim
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : X → X} {D : ℕ}
    (h : (D : ℝ≥0∞) < meanDim T) :
    ¬ DynamicalEmbedsIn T ⇑(twoSidedShift (Fin D → unitInterval)) :=
  fun hemb ↦ h.not_ge (hemb.meanDim_le.trans_eq (meanDim_twoSidedShift_pi_unitInterval D))

/-- **Non-embeddability in $([0, 1]^\mathbb{Z}, \sigma)$ above mean dimension $1$**. -/
theorem not_dynamicalEmbedsIn_twoSidedShift_unitInterval_of_one_lt_meanDim
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {T : X → X} (h : 1 < meanDim T) :
    ¬ DynamicalEmbedsIn T ⇑(twoSidedShift unitInterval) :=
  fun hemb ↦ h.not_ge (hemb.meanDim_le.trans_eq meanDim_twoSidedShift_unitInterval)

end FullShifts

end Dynamics
