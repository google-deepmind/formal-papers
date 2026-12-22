module

public import PaperLib.Dynamics.Semigroup.BoxDimension
public import PaperLib.Dynamics.Semigroup.Defs

/-!
# Discrete-Time Exponential Attractors and Banach Smoothing-Contraction Construction

This module develops discrete-time exponential attractors (inertial sets) for maps $V : H \to H$ on
pseudometric spaces, real seminormed spaces, and real normed spaces, culminating in the
Efendiev--Miranville--Zelik / Chueshov--Lasiecka Banach two-point smoothing-plus-contraction
existence theorem ($0 \le \vartheta < 1 / 2$):
1. Discrete exponential attractors (`Dynamics.Semigroup.IsDiscreteExponentialAttractorOn`) on
   $B \subseteq H$, packaging inclusion $\mathfrak{E}_{\mathrm{d}} \subseteq B$, compactness,
   nonemptiness, finite upper box-counting dimension (`Metric.HasFiniteUpperBoxDim`), forward
   invariance $V(\mathfrak{E}_{\mathrm{d}}) \subseteq \mathfrak{E}_{\mathrm{d}}$, and exponential
   attraction of iterates $V^{[n]}(B)$ in `Metric.hausdorffESemidist`.
2. Single-scale relative ball-covering contractions (`Dynamics.Semigroup.HasBallContractionCover`),
   recursive $N_0^n$-point $\gamma^n (\mathrm{diam}(B) + 1)$-nets (`Dynamics.Semigroup.emzNetSeq`),
   and the explicit discrete exponential attractor
   `Dynamics.Semigroup.discreteExponentialAttractor` with upper box-counting dimension bound
   $\frac{\log N_0}{-\log \gamma}$ and real Hausdorff semidistance decay
   $(\mathrm{diam}(B) + 1) \gamma^n$.
3. Operator seminorm bounds from bounded unit-ball images
   (`Dynamics.Semigroup.norm_linearMap_le_of_isBounded_image_closedBall`), Lipschitz continuity and
   ball-covering contraction from two-point smoothing-plus-contraction estimates
   (`Dynamics.Semigroup.hasBallContractionCover_of_smoothing_contraction`), the Banach discrete
   exponential attractor theorems
   (`Dynamics.Semigroup.exists_isDiscreteExponentialAttractorOn_of_decomposition`,
   `Dynamics.Semigroup.exists_isDiscreteExponentialAttractorOn_of_pure_smoothing`), and positive and
   `[Nontrivial]` negative witnesses on real normed spaces.

## Main declarations

- `Dynamics.Semigroup.IsDiscreteExponentialAttractorOn`: discrete exponential attractor predicate
  $\mathfrak{E}_{\mathrm{d}} \subseteq B$ for iterates $V^{[n]}$ on $B \subseteq H$.
- `Dynamics.Semigroup.HasBallContractionCover`, `Dynamics.Semigroup.emzNetSeq`,
  `Dynamics.Semigroup.discreteExponentialAttractor`,
  `Dynamics.Semigroup.upperBoxDim_discreteExponentialAttractor_le`,
  `Dynamics.Semigroup.hausdorffSemidist_iterate_discreteExponentialAttractor_le`,
  `Dynamics.Semigroup.isDiscreteExponentialAttractorOn_discreteExponentialAttractor`: metric
  ball-covering contraction construction of an explicit discrete exponential attractor with explicit
  upper box-counting dimension and Hausdorff semidistance attraction bounds.
- `Dynamics.Semigroup.norm_linearMap_le_of_isBounded_image_closedBall`,
  `Dynamics.Semigroup.lipschitzOnWith_of_smoothing_contraction`,
  `Dynamics.Semigroup.hasBallContractionCover_of_smoothing_contraction`,
  `Dynamics.Semigroup.exists_isDiscreteExponentialAttractorOn_of_decomposition`,
  `Dynamics.Semigroup.exists_isDiscreteExponentialAttractorOn_of_pure_smoothing`: Banach two-point
  smoothing-plus-contraction regularity, ball-covering contraction at factor
  $(1 + 2 \vartheta) / 2$, and discrete exponential attractor existence.
- `Dynamics.Semigroup.hasBallContractionCover_expContractionFlow`,
  `Dynamics.Semigroup.isDiscreteExponentialAttractorOn_singleton_zero_expContractionFlow`,
  `Dynamics.Semigroup.not_isDiscreteExponentialAttractorOn_singleton_zero_id`,
  `Dynamics.Semigroup.not_hasBallContractionCover_id_closedBall`: positive and `[Nontrivial]`
  negative witnesses on real normed spaces.

## References

* Radoslaw Czaja, Stefanie Sonner, *A panoramic view of exponential attractors*,
  arXiv:2506.10388 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics.Semigroup

open PaperLib.Dynamics.Semigroup

/-! ### Discrete exponential attractors and metric ball-covering contractions -/

section PseudoMetricDiscrete

open Set Bornology

variable {H : Type*} [PseudoMetricSpace H]

/-- A subset $\mathfrak{E}_{\mathrm{d}} \subseteq H$ of a pseudometric space $H$ is a discrete
exponential attractor for a map $V : H \to H$ on $B \subseteq H$ if
$\mathfrak{E}_{\mathrm{d}} \subseteq B$ is compact, nonempty, of finite upper box-counting
dimension, mapped into itself by $V$, and exponentially attracts $B$ under iterates $V^{[n]}$ in
`Metric.hausdorffESemidist`. -/
def IsDiscreteExponentialAttractorOn (V : H → H) (B E : Set H) : Prop :=
  E ⊆ B ∧ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ MapsTo V E E ∧
    ∃ ω > 0, ∃ C ≥ 0, ∀ n : ℕ,
      Metric.hausdorffESemidist (V^[n] '' B) E ≤
        ENNReal.ofReal (C * Real.exp (-ω * (n : ℝ)))

/-- Function-level definitional equality for
`Dynamics.Semigroup.IsDiscreteExponentialAttractorOn`. -/
lemma isDiscreteExponentialAttractorOn_def :
    IsDiscreteExponentialAttractorOn (H := H) =
      fun V B E ↦
        E ⊆ B ∧ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ MapsTo V E E ∧
          ∃ ω > 0, ∃ C ≥ 0, ∀ n : ℕ,
            Metric.hausdorffESemidist (V^[n] '' B) E ≤
              ENNReal.ofReal (C * Real.exp (-ω * (n : ℝ))) :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.IsDiscreteExponentialAttractorOn`. -/
@[simp, grind =]
lemma isDiscreteExponentialAttractorOn_iff {V : H → H} {B E : Set H} :
    IsDiscreteExponentialAttractorOn V B E ↔
      E ⊆ B ∧ IsCompact E ∧ E.Nonempty ∧ Metric.HasFiniteUpperBoxDim E ∧ MapsTo V E E ∧
        ∃ ω > 0, ∃ C ≥ 0, ∀ n : ℕ,
          Metric.hausdorffESemidist (V^[n] '' B) E ≤
            ENNReal.ofReal (C * Real.exp (-ω * (n : ℝ))) :=
  Iff.rfl

/-- Inclusion $\mathfrak{E}_{\mathrm{d}} \subseteq B$ for a discrete exponential attractor on
$B$. -/
lemma IsDiscreteExponentialAttractorOn.subset {V : H → H} {B E : Set H}
    (hE : IsDiscreteExponentialAttractorOn V B E) : E ⊆ B :=
  hE.1

/-- Compactness of a discrete exponential attractor. -/
lemma IsDiscreteExponentialAttractorOn.isCompact {V : H → H} {B E : Set H}
    (hE : IsDiscreteExponentialAttractorOn V B E) : IsCompact E :=
  hE.2.1

/-- Nonemptiness of a discrete exponential attractor. -/
lemma IsDiscreteExponentialAttractorOn.nonempty {V : H → H} {B E : Set H}
    (hE : IsDiscreteExponentialAttractorOn V B E) : E.Nonempty :=
  hE.2.2.1

/-- Finite upper box-counting dimension of a discrete exponential attractor. -/
lemma IsDiscreteExponentialAttractorOn.hasFiniteUpperBoxDim {V : H → H} {B E : Set H}
    (hE : IsDiscreteExponentialAttractorOn V B E) : Metric.HasFiniteUpperBoxDim E :=
  hE.2.2.2.1

/-- Forward invariance $V(\mathfrak{E}_{\mathrm{d}}) \subseteq \mathfrak{E}_{\mathrm{d}}$ of a
discrete exponential attractor. -/
lemma IsDiscreteExponentialAttractorOn.mapsTo {V : H → H} {B E : Set H}
    (hE : IsDiscreteExponentialAttractorOn V B E) : MapsTo V E E :=
  hE.2.2.2.2.1

/-- Exponential attraction rate witness for a discrete exponential attractor on $B$. -/
lemma IsDiscreteExponentialAttractorOn.exists_rate {V : H → H} {B E : Set H}
    (hE : IsDiscreteExponentialAttractorOn V B E) :
    ∃ ω > 0, ∃ C ≥ 0, ∀ n : ℕ,
      Metric.hausdorffESemidist (V^[n] '' B) E ≤
        ENNReal.ofReal (C * Real.exp (-ω * (n : ℝ))) :=
  hE.2.2.2.2.2

/-- Single-scale relative ball-covering contraction property for $V : H \to H$ on $B \subseteq H$
with multiplicity $N_0 \in \mathbb{N}$ and contraction factor $\gamma \in \mathbb{R}$: $N_0 \ge 1$,
and for every $A \subseteq B$, $z_0 \in A$, and $r > 0$, $V(A \cap \overline{B}_H(z_0, r))$ is
covered by $N_0$ closed balls of radius $\gamma r$ centered in
$V(A \cap \overline{B}_H(z_0, r))$. -/
def HasBallContractionCover (V : H → H) (B : Set H) (N₀ : ℕ) (γ : ℝ) : Prop :=
  0 < N₀ ∧ ∀ ⦃A : Set H⦄, A ⊆ B → ∀ z₀ ∈ A, ∀ ⦃r : ℝ⦄, 0 < r →
    ∃ f : Fin N₀ → H, (∀ i, f i ∈ V '' (A ∩ Metric.closedBall z₀ r)) ∧
      V '' (A ∩ Metric.closedBall z₀ r) ⊆ ⋃ i, Metric.closedBall (f i) (γ * r)

/-- Function-level definitional equality for `Dynamics.Semigroup.HasBallContractionCover`. -/
lemma hasBallContractionCover_def :
    HasBallContractionCover (H := H) =
      fun V B N₀ γ ↦
        0 < N₀ ∧ ∀ ⦃A : Set H⦄, A ⊆ B → ∀ z₀ ∈ A, ∀ ⦃r : ℝ⦄, 0 < r →
          ∃ f : Fin N₀ → H, (∀ i, f i ∈ V '' (A ∩ Metric.closedBall z₀ r)) ∧
            V '' (A ∩ Metric.closedBall z₀ r) ⊆ ⋃ i, Metric.closedBall (f i) (γ * r) :=
  rfl

/-- Unfolding characterization of `Dynamics.Semigroup.HasBallContractionCover`. -/
@[simp, grind =]
lemma hasBallContractionCover_iff {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ} :
    HasBallContractionCover V B N₀ γ ↔
      0 < N₀ ∧ ∀ ⦃A : Set H⦄, A ⊆ B → ∀ z₀ ∈ A, ∀ ⦃r : ℝ⦄, 0 < r →
        ∃ f : Fin N₀ → H, (∀ i, f i ∈ V '' (A ∩ Metric.closedBall z₀ r)) ∧
          V '' (A ∩ Metric.closedBall z₀ r) ⊆ ⋃ i, Metric.closedBall (f i) (γ * r) :=
  Iff.rfl

/-- Strict positivity $N_0 > 0$ of the covering multiplicity in
`Dynamics.Semigroup.HasBallContractionCover`. -/
lemma HasBallContractionCover.pos {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (h : HasBallContractionCover V B N₀ γ) : 0 < N₀ :=
  h.1

/-- Extraction of $N_0$ centers in $V(A \cap \overline{B}_H(z_0, r))$ whose closed balls of radius
$\gamma r$ cover $V(A \cap \overline{B}_H(z_0, r))$. -/
lemma HasBallContractionCover.exists_cover {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (h : HasBallContractionCover V B N₀ γ) {A : Set H} (hAB : A ⊆ B) {z₀ : H} (hz₀ : z₀ ∈ A)
    {r : ℝ} (hr : 0 < r) :
    ∃ f : Fin N₀ → H, (∀ i, f i ∈ V '' (A ∩ Metric.closedBall z₀ r)) ∧
      V '' (A ∩ Metric.closedBall z₀ r) ⊆ ⋃ i, Metric.closedBall (f i) (γ * r) :=
  h.2 hAB z₀ hz₀ hr

/-- Recursive $N_0^n$-point $\gamma^n (\mathrm{diam}(B) + 1)$-nets inside $V^{[n]}(B)$ extracted
from `Dynamics.Semigroup.HasBallContractionCover` on a bounded nonempty $V$-invariant set $B$ for
$\gamma > 0$. -/
noncomputable def emzNetSeq {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) :
    ∀ n : ℕ, {f : Fin (N₀ ^ n) → H //
      (∀ i, f i ∈ V^[n] '' B) ∧
        V^[n] '' B ⊆ ⋃ i, Metric.closedBall (f i) (γ ^ n * (Metric.diam B + 1))}
  | 0 =>
    ⟨fun _ ↦ hB_ne.some, fun _ ↦ ⟨hB_ne.some, hB_ne.some_mem, rfl⟩, fun y hy ↦ by
      rw [Function.iterate_zero, image_id] at hy
      refine mem_iUnion.mpr ⟨⟨0, Nat.zero_lt_one⟩, ?_⟩
      dsimp only
      rw [Metric.mem_closedBall, pow_zero, one_mul]
      linarith [Metric.dist_le_diam_of_mem hB_bdd hy hB_ne.some_mem]⟩
  | n + 1 => by
    obtain ⟨fn, hfn_mem, hfn_cov⟩ := emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n
    let Rn : ℝ := γ ^ n * (Metric.diam B + 1)
    have hRn : 0 < Rn := mul_pos (pow_pos hγ0 n) (by linarith [Metric.diam_nonneg (s := B)])
    have hex : ∀ i : Fin (N₀ ^ n), ∃ g : Fin N₀ → H,
        (∀ j, g j ∈ V '' (V^[n] '' B ∩ Metric.closedBall (fn i) Rn)) ∧
          V '' (V^[n] '' B ∩ Metric.closedBall (fn i) Rn) ⊆
            ⋃ j, Metric.closedBall (g j) (γ * Rn) :=
      fun i ↦ hcov.exists_cover (hVB.iterate n).image_subset (hfn_mem i) hRn
    choose g hg_mem hg_cov using hex
    let eqv : Fin (N₀ ^ n) × Fin N₀ ≃ Fin (N₀ ^ (n + 1)) :=
      finProdFinEquiv.trans (finCongr (pow_succ N₀ n).symm)
    refine ⟨fun k ↦ g (eqv.symm k).1 (eqv.symm k).2, fun k ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Function.iterate_succ', image_comp]
      exact image_mono inter_subset_left (hg_mem (eqv.symm k).1 (eqv.symm k).2)
    · rw [Function.iterate_succ', image_comp] at hy
      rcases hy with ⟨z, hz, rfl⟩
      rcases mem_iUnion.mp (hfn_cov hz) with ⟨i, hzi⟩
      rcases mem_iUnion.mp (hg_cov i ⟨z, ⟨hz, hzi⟩, rfl⟩) with ⟨j, hij⟩
      refine mem_iUnion.mpr ⟨eqv (i, j), ?_⟩
      dsimp only
      rw [Equiv.symm_apply_apply]
      rwa [show γ ^ (n + 1) * (Metric.diam B + 1) = γ * Rn by dsimp [Rn]; ring]

/-- At step $n = 0$, every center of `Dynamics.Semigroup.emzNetSeq` equals the chosen point of
$B$. -/
@[simp, grind =]
lemma emzNetSeq_zero_val {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) (i : Fin (N₀ ^ 0)) :
    (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov 0).val i = hB_ne.some :=
  rfl

/-- Every level-$n$ center of `Dynamics.Semigroup.emzNetSeq` belongs to $V^{[n]}(B)$. -/
lemma emzNetSeq_mem {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) (n : ℕ) (i : Fin (N₀ ^ n)) :
    (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n).val i ∈ V^[n] '' B :=
  (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n).property.1 i

/-- The closed balls of radius $\gamma^n (\mathrm{diam}(B) + 1)$ around the level-$n$ centers of
`Dynamics.Semigroup.emzNetSeq` cover $V^{[n]}(B)$. -/
lemma subset_iUnion_closedBall_emzNetSeq {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) (n : ℕ) :
    V^[n] '' B ⊆
      ⋃ i, Metric.closedBall ((emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n).val i)
        (γ ^ n * (Metric.diam B + 1)) :=
  (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n).property.2

/-- Explicit discrete exponential attractor
$\mathfrak{E}_{\mathrm{d}} = \overline{\bigcup_{j, k \in \mathbb{N}}
V^{[j]}(\mathrm{range}(e_k))}$ constructed from `Dynamics.Semigroup.HasBallContractionCover`. -/
noncomputable def discreteExponentialAttractor {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) : Set H :=
  closure (⋃ (j : ℕ) (k : ℕ), V^[j] '' range (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov k).val)

/-- Definitional equality for `Dynamics.Semigroup.discreteExponentialAttractor`. -/
lemma discreteExponentialAttractor_def {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) :
    discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov =
      closure (⋃ (j : ℕ) (k : ℕ), V^[j] '' range (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov k).val) :=
  rfl

/-- Diameter-$2 \gamma^n (\mathrm{diam}(B) + 1)$ covering of
`Dynamics.Semigroup.discreteExponentialAttractor` by $(n^2 + 1) N_0^n$ bounded subsets of $H$. -/
lemma hasDiamCover_discreteExponentialAttractor {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) (n : ℕ) :
    Metric.HasDiamCover (2 * (γ ^ n * (Metric.diam B + 1)))
      (discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov) ((n * n + 1) * N₀ ^ n) := by
  rw [discreteExponentialAttractor_def, Metric.hasDiamCover_closure_iff]
  let e := fun k ↦ (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov k).val
  let Rn : ℝ := γ ^ n * (Metric.diam B + 1)
  have hRn_pos : 0 < Rn := mul_pos (pow_pos hγ0 n) (by linarith [Metric.diam_nonneg (s := B)])
  let U : Fin ((n * n + 1) * N₀ ^ n) → Set H := fun p ↦
    let ab := finProdFinEquiv.symm p
    if ab.1.val < n * n then
      if hk : ab.2.val < N₀ ^ (ab.1.val % n) then
        {V^[ab.1.val / n] (e (ab.1.val % n) ⟨ab.2.val, hk⟩)}
      else ∅
    else Metric.closedBall (e n ab.2) Rn
  refine Metric.hasDiamCover_iff.mpr ⟨U, fun y hy ↦ ?_, fun p ↦ ?_⟩
  · rcases mem_iUnion₂.mp hy with ⟨j, k, ⟨_, ⟨idx, rfl⟩, rfl⟩⟩
    rcases lt_or_ge (j + k) n with hlt | hge
    · have hn_pos : 0 < n := by omega
      have hk_lt : k < n := by omega
      have ha_lt : j * n + k < n * n := by nlinarith
      have hdiv : (j * n + k) / n = j := by
        rw [mul_comm j n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hk_lt, add_zero]
      have hmod : (j * n + k) % n = k := by
        rw [mul_comm j n, Nat.mul_add_mod, Nat.mod_eq_of_lt hk_lt]
      have hb_lt : idx.val < N₀ ^ n := idx.isLt.trans_le (Nat.pow_le_pow_right hcov.pos hk_lt.le)
      have hk_mod : idx.val < N₀ ^ ((j * n + k) % n) := hmod.symm ▸ idx.isLt
      have he_eq : ∀ (m : ℕ) (hm : m = k) (hm_lt : idx.val < N₀ ^ m),
          e m ⟨idx.val, hm_lt⟩ = e k idx := by
        rintro _ rfl _; rfl
      refine mem_iUnion.mpr ⟨finProdFinEquiv (⟨j * n + k, by omega⟩, ⟨idx.val, hb_lt⟩), ?_⟩
      dsimp only [U]
      rw [Equiv.symm_apply_apply]
      split_ifs with h1
      · dsimp only
        rw [mem_singleton_iff, hdiv, he_eq _ hmod hk_mod]
      · exact False.elim (h1 ha_lt)
    · have hmem_B : V^[j] (e k idx) ∈ V^[n] '' B := by
        have hjk : V^[j] (e k idx) ∈ V^[j + k] '' B := by
          rw [Function.iterate_add, image_comp]
          exact ⟨e k idx, emzNetSeq_mem hB_bdd hB_ne hVB hγ0 hcov k idx, rfl⟩
        have hsub : V^[j + k] '' B ⊆ V^[n] '' B := by
          rw [show j + k = n + (j + k - n) by omega, Function.iterate_add, image_comp]
          exact image_mono (hVB.iterate (j + k - n)).image_subset
        exact hsub hjk
      rcases mem_iUnion.mp
        (subset_iUnion_closedBall_emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n hmem_B) with ⟨b, hb⟩
      refine mem_iUnion.mpr ⟨finProdFinEquiv (⟨n * n, by omega⟩, b), ?_⟩
      dsimp only [U]
      rw [Equiv.symm_apply_apply]
      split_ifs with h1
      · exact False.elim ((lt_irrefl (n * n)) h1)
      · exact False.elim ((lt_irrefl (n * n)) h1)
      · exact hb
  · dsimp only [U]
    split_ifs
    · exact ⟨isBounded_singleton,
        Metric.diam_singleton.trans_le (mul_nonneg zero_le_two hRn_pos.le)⟩
    · exact ⟨isBounded_empty, Metric.diam_empty.trans_le (mul_nonneg zero_le_two hRn_pos.le)⟩
    · exact ⟨Metric.isBounded_closedBall, Metric.diam_closedBall hRn_pos.le⟩

/-- Nonemptiness of `Dynamics.Semigroup.discreteExponentialAttractor`. -/
lemma nonempty_discreteExponentialAttractor {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hcov : HasBallContractionCover V B N₀ γ) :
    (discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov).Nonempty :=
  ⟨_, subset_closure (mem_iUnion₂.mpr
    ⟨0, 0, ⟨(emzNetSeq hB_bdd hB_ne hVB hγ0 hcov 0).val ⟨0, Nat.zero_lt_one⟩,
      mem_range_self _, rfl⟩⟩)⟩

/-- Power-law diameter-covering growth bound for
`Dynamics.Semigroup.discreteExponentialAttractor` at exponent
$\frac{\log N_0}{-\log \gamma} + \varepsilon$ whenever $0 < \gamma < 1$ and $\varepsilon > 0$. -/
lemma exists_hasDiamCover_discreteExponentialAttractor_rpow_le {V : H → H} {B : Set H} {N₀ : ℕ}
    {γ : ℝ} (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hcov : HasBallContractionCover V B N₀ γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r, 0 < r → r < r₀ →
      ∃ m : ℕ,
        Metric.HasDiamCover r (discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov) m ∧
          (m : ℝ) ≤ C * r ^ (-(Real.log N₀ / -Real.log γ + ε)) := by
  have hlog_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hnlog_pos : 0 < -Real.log γ := neg_pos.mpr hlog_neg
  let R₀ : ℝ := Metric.diam B + 1
  have hR₀_pos : 0 < R₀ := by dsimp [R₀]; linarith [Metric.diam_nonneg (s := B)]
  let s₀ : ℝ := Real.log N₀ / -Real.log γ
  let μ : ℝ := ε * (-Real.log γ)
  have hμ_pos : 0 < μ := mul_pos hε hnlog_pos
  have hmin_pos : 0 < min 1 ((μ / 2) ^ 2) := lt_min zero_lt_one (sq_pos_of_pos (half_pos hμ_pos))
  let A : ℝ := 2 * (min 1 ((μ / 2) ^ 2))⁻¹
  have hA_pos : 0 < A := mul_pos two_pos (inv_pos.mpr hmin_pos)
  let Bbase : ℝ := N₀ * Real.exp μ
  have hBbase1 : 1 ≤ Bbase := by
    have hN1 : (1 : ℝ) ≤ N₀ := by exact_mod_cast hcov.pos
    nlinarith [Real.one_le_exp hμ_pos.le]
  have hB_pos : 0 < Bbase := zero_lt_one.trans_le hBbase1
  have hs_eq : Real.log Bbase = (s₀ + ε) * (-Real.log γ) := by
    dsimp [Bbase, s₀, μ]
    rw [Real.log_mul (by exact_mod_cast hcov.pos.ne') (Real.exp_pos _).ne', Real.log_exp]
    field_simp [hlog_neg.ne]
    ring
  let r₀ : ℝ := 2 * R₀
  have hr₀_pos : 0 < r₀ := mul_pos two_pos hR₀_pos
  refine ⟨A * Bbase * r₀ ^ (s₀ + ε),
    mul_pos (mul_pos hA_pos hB_pos) (Real.rpow_pos_of_pos hr₀_pos _),
    r₀, hr₀_pos, fun r hr0 hrr₀ ↦ ?_⟩
  have hrat_pos : 0 < r / r₀ := div_pos hr0 hr₀_pos
  let u : ℝ := -Real.log (r / r₀) / -Real.log γ
  have hu_pos : 0 < u :=
    div_pos (neg_pos.mpr (Real.log_neg hrat_pos ((div_lt_one hr₀_pos).mpr hrr₀))) hnlog_pos
  let k : ℕ := ⌊u⌋₊ + 1
  have hu_lt_k : u < (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one u
  have hk_le_u : (k : ℝ) ≤ u + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [Nat.floor_le hu_pos.le]
  have hscale_le : 2 * (γ ^ k * R₀) ≤ r := by
    have h1 : -Real.log (r / r₀) < (k : ℝ) * -Real.log γ := (div_lt_iff₀ hnlog_pos).mp hu_lt_k
    have hlog_lt : Real.log (γ ^ k) < Real.log (r / r₀) := by
      rw [Real.log_pow]
      linarith
    have hpow_lt : γ ^ k < r / r₀ := by
      rw [← Real.exp_log (pow_pos hγ0 k), ← Real.exp_log hrat_pos]
      exact Real.exp_lt_exp.mpr hlog_lt
    have h2 : γ ^ k * r₀ ≤ r := ((lt_div_iff₀ hr₀_pos).mp hpow_lt).le
    dsimp [r₀, R₀] at h2 ⊢
    linarith
  refine ⟨(k * k + 1) * N₀ ^ k,
    (hasDiamCover_discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov k).mono_scale hscale_le,
    ?_⟩
  have hquad_le : ((k * k + 1 : ℕ) : ℝ) ≤ A * Real.exp ((k : ℝ) * μ) := by
    have hlin : 1 + (k : ℝ) * (μ / 2) ≤ Real.exp ((k : ℝ) * (μ / 2)) := by
      linarith [Real.add_one_le_exp ((k : ℝ) * (μ / 2))]
    have hsq : (1 + (k : ℝ) * (μ / 2)) ^ 2 ≤ Real.exp ((k : ℝ) * μ) :=
      (pow_le_pow_left₀ (by positivity) hlin 2).trans_eq
        (by rw [← Real.exp_natCast_mul]; ring_nf)
    have hmin_le : min 1 ((μ / 2) ^ 2) * ((k : ℝ) ^ 2 + 1) ≤ (1 + (k : ℝ) * (μ / 2)) ^ 2 := by
      nlinarith [min_le_left 1 ((μ / 2) ^ 2), min_le_right 1 ((μ / 2) ^ 2),
        (by positivity : 0 ≤ (k : ℝ) * (μ / 2)), sq_nonneg (k : ℝ)]
    have hdiv := (le_inv_mul_iff₀ hmin_pos).mpr (hmin_le.trans hsq)
    push_cast
    dsimp [A]
    nlinarith [Real.exp_pos ((k : ℝ) * μ), inv_pos.mpr hmin_pos]
  calc
    (((k * k + 1) * N₀ ^ k : ℕ) : ℝ) = ((k * k + 1 : ℕ) : ℝ) * (N₀ : ℝ) ^ k := by
      push_cast; ring
    _ ≤ A * Real.exp ((k : ℝ) * μ) * (N₀ : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hquad_le (by positivity)
    _ = A * Real.exp ((k : ℝ) * Real.log Bbase) := by
      have hb_eq : Real.exp ((k : ℝ) * μ) * (N₀ : ℝ) ^ k = Bbase ^ k := by
        dsimp [Bbase]; rw [mul_pow, ← Real.exp_natCast_mul]; ring
      rw [mul_assoc, hb_eq, ← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos,
        mul_comm (Real.log Bbase)]
    _ ≤ A * Real.exp ((u + 1) * Real.log Bbase) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk_le_u (Real.log_nonneg hBbase1)))
        hA_pos.le
    _ = A * Bbase * r₀ ^ (s₀ + ε) * r ^ (-(s₀ + ε)) := by
      have hexp : (u + 1) * Real.log Bbase =
          Real.log Bbase + Real.log r₀ * (s₀ + ε) + Real.log r * -(s₀ + ε) := by
        dsimp [u]
        rw [hs_eq, Real.log_div hr0.ne' hr₀_pos.ne']
        field_simp [hlog_neg.ne]
        ring
      rw [hexp, Real.exp_add, Real.exp_add, Real.exp_log hB_pos,
        ← Real.rpow_def_of_pos hr₀_pos, ← Real.rpow_def_of_pos hr0]
      ring

/-- Finite upper box-counting dimension of `Dynamics.Semigroup.discreteExponentialAttractor` when
$0 < \gamma < 1$. -/
theorem hasFiniteUpperBoxDim_discreteExponentialAttractor {V : H → H} {B : Set H} {N₀ : ℕ}
    {γ : ℝ} (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hcov : HasBallContractionCover V B N₀ γ) :
    Metric.HasFiniteUpperBoxDim (discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov) := by
  have hnlog_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hs₀_nonneg : 0 ≤ Real.log N₀ / -Real.log γ :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hcov.pos)) hnlog_pos.le
  rcases exists_hasDiamCover_discreteExponentialAttractor_rpow_le hB_bdd hB_ne hVB hγ0 hγ1 hcov
    zero_lt_one with ⟨C, hC, r₀, hr₀, h_cov⟩
  exact Metric.hasFiniteUpperBoxDim_of_hasDiamCover_rpow hC (by linarith) hr₀ h_cov

/-- Explicit upper box-counting dimension bound
$\overline{\dim}_{\mathrm{B}}(\mathfrak{E}_{\mathrm{d}}) \le \frac{\log N_0}{-\log \gamma}$ for
`Dynamics.Semigroup.discreteExponentialAttractor` when $0 < \gamma < 1$. -/
theorem upperBoxDim_discreteExponentialAttractor_le {V : H → H} {B : Set H} {N₀ : ℕ} {γ : ℝ}
    (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hcov : HasBallContractionCover V B N₀ γ) :
    Metric.realUpperBoxDim (discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov) ≤
      Real.log N₀ / -Real.log γ := by
  have hnlog_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hs₀_nonneg : 0 ≤ Real.log N₀ / -Real.log γ :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hcov.pos)) hnlog_pos.le
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases exists_hasDiamCover_discreteExponentialAttractor_rpow_le hB_bdd hB_ne hVB hγ0 hγ1 hcov
    hε with ⟨C, hC, r₀, hr₀, h_cov⟩
  exact Metric.realUpperBoxDim_le_of_hasDiamCover_rpow hC (by linarith) hr₀ h_cov

/-- Real Hausdorff semidistance attraction bound
$d_H(V^{[n]}(B), \mathfrak{E}_{\mathrm{d}}) \le (\mathrm{diam}(B) + 1) \gamma^n$ for
`Dynamics.Semigroup.discreteExponentialAttractor`. -/
theorem hausdorffSemidist_iterate_discreteExponentialAttractor_le {V : H → H} {B : Set H}
    {N₀ : ℕ} {γ : ℝ} (hB_bdd : IsBounded B) (hB_ne : B.Nonempty) (hVB : MapsTo V B B)
    (hγ0 : 0 < γ) (hcov : HasBallContractionCover V B N₀ γ) (n : ℕ) :
    Metric.hausdorffSemidist (V^[n] '' B)
      (discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov) ≤
      (Metric.diam B + 1) * γ ^ n := by
  have hR₀_pos : 0 < Metric.diam B + 1 := by linarith [Metric.diam_nonneg (s := B)]
  refine Metric.hausdorffSemidist_le_of_forall_le (mul_nonneg hR₀_pos.le (pow_nonneg hγ0.le n))
    fun y hy ↦ ?_
  rcases mem_iUnion.mp
    (subset_iUnion_closedBall_emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n hy) with ⟨idx, hidx⟩
  have hmem_Ed : (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov n).val idx ∈
      discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov :=
    subset_closure (mem_iUnion₂.mpr ⟨0, n, ⟨_, mem_range_self idx, rfl⟩⟩)
  exact (Metric.infDist_le_dist_of_mem hmem_Ed).trans
    ((Metric.mem_closedBall.mp hidx).trans_eq (mul_comm _ _))

/-- **Metric discrete exponential attractor theorem**: if $B \subseteq H$ is closed, complete,
bounded, and nonempty, $V(B) \subseteq B$, $V$ is continuous on $B$, $0 < \gamma < 1$, and $V$
satisfies `Dynamics.Semigroup.HasBallContractionCover` on $B$ with parameters $(N_0, \gamma)$, then
`Dynamics.Semigroup.discreteExponentialAttractor` is a discrete exponential attractor for $V$ on
$B$. -/
theorem isDiscreteExponentialAttractorOn_discreteExponentialAttractor {V : H → H} {B : Set H}
    {N₀ : ℕ} {γ : ℝ} (hB_closed : IsClosed B) (hB_comp : IsComplete B) (hB_bdd : IsBounded B)
    (hB_ne : B.Nonempty) (hVB : MapsTo V B B) (hV_cont : ContinuousOn V B)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hcov : HasBallContractionCover V B N₀ γ) :
    IsDiscreteExponentialAttractorOn V B
      (discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov) := by
  let Ed := discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov
  let U₀ : Set H := ⋃ (j : ℕ) (k : ℕ), V^[j] '' range (emzNetSeq hB_bdd hB_ne hVB hγ0 hcov k).val
  have hU₀_sub : U₀ ⊆ B := by
    rintro y hy
    rcases mem_iUnion₂.mp hy with ⟨j, k, ⟨_, ⟨idx, rfl⟩, rfl⟩⟩
    exact (hVB.iterate j)
      ((hVB.iterate k).image_subset (emzNetSeq_mem hB_bdd hB_ne hVB hγ0 hcov k idx))
  have hEd_sub : Ed ⊆ B := closure_minimal hU₀_sub hB_closed
  have hEd_ne : Ed.Nonempty := nonempty_discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hcov
  have hEd_maps : MapsTo V Ed Ed := by
    have hVU₀ : V '' U₀ ⊆ U₀ := by
      rintro _ ⟨y, hy, rfl⟩
      rcases mem_iUnion₂.mp hy with ⟨j, k, ⟨z, hz, rfl⟩⟩
      exact mem_iUnion₂.mpr ⟨j + 1, k, ⟨z, hz, Function.iterate_succ_apply' V j z⟩⟩
    exact fun x hx ↦ closure_mono hVU₀ ((hV_cont.mono hEd_sub).image_closure ⟨x, hx, rfl⟩)
  have hEd_fin_dim : Metric.HasFiniteUpperBoxDim Ed :=
    hasFiniteUpperBoxDim_discreteExponentialAttractor hB_bdd hB_ne hVB hγ0 hγ1 hcov
  have hEd_isComp : IsComplete Ed := fun f hf hle ↦ by
    rcases hB_comp f hf (hle.trans (Filter.principal_mono.mpr hEd_sub)) with ⟨x, -, hx⟩
    exact ⟨x, isClosed_closure.mem_of_nhdsWithin_neBot (hf.1.mono (le_inf hx hle)), hx⟩
  have hnlog_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ0 hγ1)
  have hR₀_pos : 0 < Metric.diam B + 1 := by linarith [Metric.diam_nonneg (s := B)]
  refine ⟨hEd_sub, isCompact_iff_totallyBounded_isComplete.mpr ⟨hEd_fin_dim.totallyBounded,
    hEd_isComp⟩, hEd_ne, hEd_fin_dim, hEd_maps, -Real.log γ, hnlog_pos, Metric.diam B + 1,
    hR₀_pos.le, fun n ↦ ?_⟩
  rw [← Metric.ofReal_hausdorffSemidist (hB_bdd.subset (hVB.iterate n).image_subset) hEd_ne]
  refine ENNReal.ofReal_le_ofReal
    ((hausdorffSemidist_iterate_discreteExponentialAttractor_le hB_bdd hB_ne hVB hγ0 hcov
      n).trans_eq ?_)
  rw [neg_neg, mul_comm (Real.log γ), Real.exp_natCast_mul, Real.exp_log hγ0]

end PseudoMetricDiscrete

/-! ### Banach two-point smoothing-plus-contraction theorem -/

section NormedSmoothingContraction

open Set Bornology

variable {H W : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Any $\mathbb{R}$-linear map $\iota : W \toₗ[\mathbb{R}] H$ between real seminormed spaces whose
closed-unit-ball image $\iota(\overline{B}_W(0, 1))$ is bounded in $H$ satisfies
$\|\iota(w)\|_H \le \mathrm{diam}(\iota(\overline{B}_W(0, 1))) \|w\|_W$ for all $w \in W$. -/
lemma norm_linearMap_le_of_isBounded_image_closedBall {ι : W →ₗ[ℝ] H}
    (hbdd : IsBounded (ι '' Metric.closedBall 0 1)) (w : W) :
    ‖ι w‖ ≤ Metric.diam (ι '' Metric.closedBall 0 1) * ‖w‖ := by
  let Cι : ℝ := Metric.diam (ι '' Metric.closedBall 0 1)
  have hCι : 0 ≤ Cι := Metric.diam_nonneg
  have h0_mem : (0 : H) ∈ ι '' Metric.closedBall 0 1 :=
    ⟨0, Metric.mem_closedBall_self zero_le_one, ι.map_zero⟩
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  let s : ℝ := ‖w‖ + η / (Cι + 1)
  have hs_pos : 0 < s := add_pos_of_nonneg_of_pos (norm_nonneg w) (by positivity)
  have hmem : s⁻¹ • w ∈ Metric.closedBall (0 : W) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)]
    exact (inv_mul_le_iff₀ hs_pos).mpr
      (by dsimp [s]; linarith [div_pos hη (by linarith : (0 : ℝ) < Cι + 1)])
  have hd : ‖s⁻¹ • ι w‖ ≤ Cι := by
    rw [← dist_zero_right]
    exact Metric.dist_le_diam_of_mem hbdd ⟨s⁻¹ • w, hmem, ι.map_smul s⁻¹ w⟩ h0_mem
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le)] at hd
  have hmul : ‖ι w‖ ≤ Cι * s := by linarith [(inv_mul_le_iff₀ hs_pos).mp hd, mul_comm s Cι]
  have hrem : Cι * (η / (Cι + 1)) ≤ η := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  dsimp [s] at hmul
  linarith

/-- Pointwise Lipschitz seminorm estimate
$\|V(z_1) - V(z_2)\|_H \le (\vartheta + \mathrm{diam}(\iota(\overline{B}_W(0, 1))) M)
\|z_1 - z_2\|_H$ from a Banach two-point smoothing-plus-contraction bound on $B$. -/
theorem norm_sub_le_of_smoothing_contraction {V : H → H} {B : Set H} {ι : W →ₗ[ℝ] H}
    (hι_bdd : IsBounded (ι '' Metric.closedBall 0 1)) {K₁ : H → H → W} {ϑ M : ℝ}
    (hK₀ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖(V z₁ - V z₂) - ι (K₁ z₁ z₂)‖ ≤ ϑ * ‖z₁ - z₂‖)
    (hK₁ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₁ z₁ z₂‖ ≤ M * ‖z₁ - z₂‖)
    {z₁ : H} (hz₁ : z₁ ∈ B) {z₂ : H} (hz₂ : z₂ ∈ B) :
    ‖V z₁ - V z₂‖ ≤ (ϑ + Metric.diam (ι '' Metric.closedBall 0 1) * M) * ‖z₁ - z₂‖ := by
  let Cι : ℝ := Metric.diam (ι '' Metric.closedBall 0 1)
  have hCι : 0 ≤ Cι := Metric.diam_nonneg
  have h2 : ‖V z₁ - V z₂‖ ≤ ‖(V z₁ - V z₂) - ι (K₁ z₁ z₂)‖ + ‖ι (K₁ z₁ z₂)‖ := by
    simpa using norm_add_le ((V z₁ - V z₂) - ι (K₁ z₁ z₂)) (ι (K₁ z₁ z₂))
  have h3 : ‖ι (K₁ z₁ z₂)‖ ≤ Cι * (M * ‖z₁ - z₂‖) :=
    (norm_linearMap_le_of_isBounded_image_closedBall hι_bdd _).trans
      (mul_le_mul_of_nonneg_left (hK₁ z₁ hz₁ z₂ hz₂) hCι)
  linarith [hK₀ z₁ hz₁ z₂ hz₂]

/-- `LipschitzOnWith` regularity of $V$ on $B$ with nonnegative constant
$\max(\vartheta + \mathrm{diam}(\iota(\overline{B}_W(0, 1))) M, 0)$ from a Banach two-point
smoothing-plus-contraction bound with bounded unit-ball image $\iota(\overline{B}_W(0, 1))$. -/
theorem lipschitzOnWith_of_smoothing_contraction {V : H → H} {B : Set H} {ι : W →ₗ[ℝ] H}
    (hι_bdd : IsBounded (ι '' Metric.closedBall 0 1)) {K₁ : H → H → W} {ϑ M : ℝ}
    (hK₀ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖(V z₁ - V z₂) - ι (K₁ z₁ z₂)‖ ≤ ϑ * ‖z₁ - z₂‖)
    (hK₁ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₁ z₁ z₂‖ ≤ M * ‖z₁ - z₂‖) :
    LipschitzOnWith
      (Real.toNNReal (ϑ + Metric.diam (ι '' Metric.closedBall 0 1) * M)) V B := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  exact (norm_sub_le_of_smoothing_contraction hι_bdd hK₀ hK₁ hz₁ hz₂).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

/-- Continuity of $V$ on $B$ from a Banach two-point smoothing-plus-contraction bound with bounded
unit-ball image $\iota(\overline{B}_W(0, 1))$. -/
theorem continuousOn_of_smoothing_contraction {V : H → H} {B : Set H} {ι : W →ₗ[ℝ] H}
    (hι_bdd : IsBounded (ι '' Metric.closedBall 0 1)) {K₁ : H → H → W} {ϑ M : ℝ}
    (hK₀ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖(V z₁ - V z₂) - ι (K₁ z₁ z₂)‖ ≤ ϑ * ‖z₁ - z₂‖)
    (hK₁ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₁ z₁ z₂‖ ≤ M * ‖z₁ - z₂‖) :
    ContinuousOn V B :=
  (lipschitzOnWith_of_smoothing_contraction hι_bdd hK₀ hK₁).continuousOn

/-- **Single-scale ball-covering contraction from Banach two-point smoothing-plus-contraction**:
if $\iota(\overline{B}_W(0, 1))$ is totally bounded in $H$, $0 \le \vartheta < 1 / 2$, $M \ge 0$,
and on $B$ we have $\|(V(z_1) - V(z_2)) - \iota(K_1(z_1, z_2))\|_H \le \vartheta \|z_1 - z_2\|_H$
and $\|K_1(z_1, z_2)\|_W \le M \|z_1 - z_2\|_H$, then $V$ satisfies
`Dynamics.Semigroup.HasBallContractionCover` on $B$ with multiplicity
$\max(N_H(\iota(\overline{B}_W(0, 1)), \varepsilon_0), 1)$ (where
$\varepsilon_0 = \frac{1 - 2\vartheta}{2(M + 1)}$) and contraction factor
$(1 + 2\vartheta) / 2 < 1$. -/
theorem hasBallContractionCover_of_smoothing_contraction {V : H → H} {B : Set H}
    {ι : W →ₗ[ℝ] H} (hι_tb : TotallyBounded (ι '' Metric.closedBall 0 1))
    {K₁ : H → H → W} {ϑ M : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1 / 2) (hM : 0 ≤ M)
    (hK₀ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖(V z₁ - V z₂) - ι (K₁ z₁ z₂)‖ ≤ ϑ * ‖z₁ - z₂‖)
    (hK₁ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₁ z₁ z₂‖ ≤ M * ‖z₁ - z₂‖) :
    HasBallContractionCover V B
      (max (Metric.diamCoveringNumber ((1 - 2 * ϑ) / (2 * (M + 1)))
        (ι '' Metric.closedBall 0 1)) 1)
      ((1 + 2 * ϑ) / 2) := by
  let ε₀ : ℝ := (1 - 2 * ϑ) / (2 * (M + 1))
  let m₀ : ℕ := Metric.diamCoveringNumber ε₀ (ι '' Metric.closedBall 0 1)
  let N₀ : ℕ := max m₀ 1
  have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by positivity)
  rcases Metric.hasDiamCover_iff.mp
    (Metric.hasDiamCover_diamCoveringNumber_of_totallyBounded hι_tb hε₀_pos) with
    ⟨C, hC_cov, hC_diam⟩
  refine ⟨Nat.lt_of_lt_of_le zero_lt_one (le_max_right m₀ 1), fun A hAB z₀ hz₀A r hr ↦ ?_⟩
  let U : Set H := A ∩ Metric.closedBall z₀ r
  have hz₀U : z₀ ∈ U := ⟨hz₀A, Metric.mem_closedBall_self hr.le⟩
  have hz₀B : z₀ ∈ B := hAB hz₀A
  let μ : ℝ := (M + 1) * r
  have hμ_pos : 0 < μ := mul_pos (by linarith) hr
  let piece : Fin N₀ → Set H := fun i ↦
    if hi : i.val < m₀ then {z ∈ U | μ⁻¹ • ι (K₁ z z₀) ∈ C ⟨i.val, hi⟩} else ∅
  have hex_f : ∀ i : Fin N₀, ∃ w ∈ V '' U,
      ∀ z ∈ piece i, V z ∈ Metric.closedBall w (((1 + 2 * ϑ) / 2) * r) := fun i ↦ by
    by_cases hi : i.val < m₀
    · rcases (piece i).eq_empty_or_nonempty with hemp | ⟨zi, hzi_p⟩
      · exact ⟨V z₀, ⟨z₀, hz₀U, rfl⟩, by simp [hemp]⟩
      · have hzi_p' : zi ∈ U ∧ μ⁻¹ • ι (K₁ zi z₀) ∈ C ⟨i.val, hi⟩ := by
          simpa [piece, hi] using hzi_p
        refine ⟨V zi, ⟨zi, hzi_p'.1, rfl⟩, fun z hz_p ↦ ?_⟩
        have hz_p' : z ∈ U ∧ μ⁻¹ • ι (K₁ z z₀) ∈ C ⟨i.val, hi⟩ := by
          simpa [piece, hi] using hz_p
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hdz : ‖z - z₀‖ ≤ r := by
          rw [← dist_eq_norm, ← Metric.mem_closedBall]; exact hz_p'.1.2
        have hdzi : ‖zi - z₀‖ ≤ r := by
          rw [← dist_eq_norm, ← Metric.mem_closedBall]; exact hzi_p'.1.2
        have hdiff_id : V z - V zi =
            ((V z - V z₀) - ι (K₁ z z₀)) - ((V zi - V z₀) - ι (K₁ zi z₀)) +
              μ • (μ⁻¹ • ι (K₁ z z₀) - μ⁻¹ • ι (K₁ zi z₀)) := by
          rw [smul_sub, smul_inv_smul₀ hμ_pos.ne', smul_inv_smul₀ hμ_pos.ne']
          abel
        have hd_C : ‖μ⁻¹ • ι (K₁ z z₀) - μ⁻¹ • ι (K₁ zi z₀)‖ ≤ ε₀ := by
          rw [← dist_eq_norm]
          exact (Metric.dist_le_diam_of_mem (hC_diam ⟨i.val, hi⟩).1 hz_p'.2 hzi_p'.2).trans
            (hC_diam ⟨i.val, hi⟩).2
        have hnorm_smul : ‖μ • (μ⁻¹ • ι (K₁ z z₀) - μ⁻¹ • ι (K₁ zi z₀))‖ ≤ μ * ε₀ := by
          rw [norm_smul, Real.norm_of_nonneg hμ_pos.le]
          exact mul_le_mul_of_nonneg_left hd_C hμ_pos.le
        have htri1 := norm_add_le
          (((V z - V z₀) - ι (K₁ z z₀)) - ((V zi - V z₀) - ι (K₁ zi z₀)))
          (μ • (μ⁻¹ • ι (K₁ z z₀) - μ⁻¹ • ι (K₁ zi z₀)))
        have htri2 := norm_sub_le ((V z - V z₀) - ι (K₁ z z₀)) ((V zi - V z₀) - ι (K₁ zi z₀))
        have hb1 := (hK₀ z (hAB hz_p'.1.1) z₀ hz₀B).trans (mul_le_mul_of_nonneg_left hdz hϑ0)
        have hb2 := (hK₀ zi (hAB hzi_p'.1.1) z₀ hz₀B).trans (mul_le_mul_of_nonneg_left hdzi hϑ0)
        have hμ_ε₀ : μ * ε₀ = (1 - 2 * ϑ) / 2 * r := by
          dsimp [μ, ε₀]
          field_simp [(by positivity : (0 : ℝ) < M + 1).ne']
        rw [hdiff_id]
        linarith
    · exact ⟨V z₀, ⟨z₀, hz₀U, rfl⟩, by simp [piece, hi]⟩
  choose f hf_mem hf_ball using hex_f
  refine ⟨f, hf_mem, ?_⟩
  rintro _ ⟨z, hzU, rfl⟩
  have hdz : ‖z - z₀‖ ≤ r := by rw [← dist_eq_norm, ← Metric.mem_closedBall]; exact hzU.2
  have hK₁_mem : μ⁻¹ • ι (K₁ z z₀) ∈ ι '' Metric.closedBall 0 1 := by
    refine ⟨μ⁻¹ • K₁ z z₀, ?_, ι.map_smul μ⁻¹ _⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hμ_pos.le)]
    have hle : ‖K₁ z z₀‖ ≤ μ :=
      (hK₁ z (hAB hzU.1) z₀ hz₀B).trans
        ((mul_le_mul_of_nonneg_left hdz hM).trans (by dsimp [μ]; linarith))
    exact (inv_mul_le_iff₀ hμ_pos).mpr (by linarith)
  rcases mem_iUnion.mp (hC_cov hK₁_mem) with ⟨j, hjC⟩
  let idx : Fin N₀ := ⟨j.val, j.isLt.trans_le (le_max_left m₀ 1)⟩
  refine mem_iUnion.mpr ⟨idx, hf_ball idx z ?_⟩
  dsimp only [piece, idx]
  split_ifs with hi
  · exact ⟨hzU, hjC⟩
  · exact False.elim (hi j.isLt)

/-- **Efendiev--Miranville--Zelik / Chueshov--Lasiecka discrete exponential attractor theorem**:
on a nonempty bounded closed complete subset $B \subseteq H$ with $V(B) \subseteq B$, if
$V(z_1) - V(z_2) = K_0(z_1, z_2) + \iota(K_1(z_1, z_2))$ on $B$ with
$\|K_0(z_1, z_2)\|_H \le \vartheta \|z_1 - z_2\|_H$ ($0 \le \vartheta < 1 / 2$),
$\|K_1(z_1, z_2)\|_W \le M \|z_1 - z_2\|_H$ ($M \ge 0$), and $\iota(\overline{B}_W(0, 1))$ totally
bounded in $H$, then $V$ possesses a discrete exponential attractor on $B$. -/
theorem exists_isDiscreteExponentialAttractorOn_of_decomposition {V : H → H} {B : Set H}
    (hB_closed : IsClosed B) (hB_comp : IsComplete B) (hB_bdd : IsBounded B) (hB_ne : B.Nonempty)
    (hVB : MapsTo V B B) {ι : W →ₗ[ℝ] H} (hι_tb : TotallyBounded (ι '' Metric.closedBall 0 1))
    {K₀ : H → H → H} {K₁ : H → H → W} {ϑ M : ℝ} (hϑ0 : 0 ≤ ϑ) (hϑ : ϑ < 1 / 2) (hM : 0 ≤ M)
    (hdecomp : ∀ z₁ ∈ B, ∀ z₂ ∈ B, V z₁ - V z₂ = K₀ z₁ z₂ + ι (K₁ z₁ z₂))
    (hK₀ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₀ z₁ z₂‖ ≤ ϑ * ‖z₁ - z₂‖)
    (hK₁ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₁ z₁ z₂‖ ≤ M * ‖z₁ - z₂‖) :
    ∃ Ed : Set H, IsDiscreteExponentialAttractorOn V B Ed := by
  have hK₀' : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖(V z₁ - V z₂) - ι (K₁ z₁ z₂)‖ ≤ ϑ * ‖z₁ - z₂‖ :=
    fun z₁ hz₁ z₂ hz₂ ↦ by
      rw [hdecomp z₁ hz₁ z₂ hz₂, add_sub_cancel_right]
      exact hK₀ z₁ hz₁ z₂ hz₂
  have hV_cont : ContinuousOn V B :=
    continuousOn_of_smoothing_contraction hι_tb.isBounded hK₀' hK₁
  have hcov := hasBallContractionCover_of_smoothing_contraction hι_tb hϑ0 hϑ hM hK₀' hK₁
  exact ⟨discreteExponentialAttractor hB_bdd hB_ne hVB (by linarith) hcov,
    isDiscreteExponentialAttractorOn_discreteExponentialAttractor hB_closed hB_comp hB_bdd
      hB_ne hVB hV_cont (by linarith) (by linarith) hcov⟩

/-- Pure-smoothing ($\vartheta = 0$) specialization of
`Dynamics.Semigroup.exists_isDiscreteExponentialAttractorOn_of_decomposition`: if
$V(z_1) - V(z_2) = \iota(K_1(z_1, z_2))$ and $\|K_1(z_1, z_2)\|_W \le M \|z_1 - z_2\|_H$ on a
nonempty bounded closed complete $V$-invariant subset $B \subseteq H$ ($M \ge 0$, with
$\iota(\overline{B}_W(0, 1))$ totally bounded in $H$), then $V$ possesses a discrete exponential
attractor on $B$. -/
theorem exists_isDiscreteExponentialAttractorOn_of_pure_smoothing {V : H → H} {B : Set H}
    (hB_closed : IsClosed B) (hB_comp : IsComplete B) (hB_bdd : IsBounded B) (hB_ne : B.Nonempty)
    (hVB : MapsTo V B B) {ι : W →ₗ[ℝ] H} (hι_tb : TotallyBounded (ι '' Metric.closedBall 0 1))
    {K₁ : H → H → W} {M : ℝ} (hM : 0 ≤ M)
    (hsmooth : ∀ z₁ ∈ B, ∀ z₂ ∈ B, V z₁ - V z₂ = ι (K₁ z₁ z₂))
    (hK₁ : ∀ z₁ ∈ B, ∀ z₂ ∈ B, ‖K₁ z₁ z₂‖ ≤ M * ‖z₁ - z₂‖) :
    ∃ Ed : Set H, IsDiscreteExponentialAttractorOn V B Ed :=
  exists_isDiscreteExponentialAttractorOn_of_decomposition hB_closed hB_comp hB_bdd hB_ne hVB
    hι_tb (K₀ := fun _ _ ↦ 0) le_rfl (by norm_num) hM
    (fun z₁ hz₁ z₂ hz₂ ↦ by rw [zero_add]; exact hsmooth z₁ hz₁ z₂ hz₂)
    (fun _ _ _ _ ↦ by simp) hK₁

end NormedSmoothingContraction

/-! ### Concrete positive and negative witnesses on real normed spaces -/

section DiscreteWitnesses

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unit-norm vector extraction on any nontrivial real normed space. -/
private lemma exists_norm_eq_one [Nontrivial E] : ∃ x : E, ‖x‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨‖v‖⁻¹ • v, ?_⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Positive witness for `Dynamics.Semigroup.HasBallContractionCover`: on any real normed space $E$
and subset $B \subseteq E$, the time-$1$ map of
`PaperLib.Dynamics.Semigroup.expContractionFlow` $\gamma$ satisfies the ball-covering contraction
property with multiplicity $N_0 = 1$ and contraction factor $e^{-\gamma}$. -/
theorem hasBallContractionCover_expContractionFlow (γ : ℝ) (B : Set E) :
    HasBallContractionCover (expContractionFlow (E := E) γ 1) B 1 (Real.exp (-γ)) := by
  refine ⟨zero_lt_one, fun A _ z₀ hz₀ r hr ↦
    ⟨fun _ ↦ expContractionFlow γ 1 z₀,
      fun _ ↦ ⟨z₀, ⟨hz₀, Metric.mem_closedBall_self hr.le⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨z, ⟨-, hz_ball⟩, rfl⟩
  refine mem_iUnion.mpr ⟨0, Metric.mem_closedBall.mpr ?_⟩
  rw [dist_expContractionFlow, mul_one]
  exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz_ball) (Real.exp_pos _).le

/-- Positive witness for `Dynamics.Semigroup.IsDiscreteExponentialAttractorOn`: on any real normed
space $E$, for $\gamma > 0$ and $R \ge 0$, the singleton $\{0\}$ is a discrete exponential
attractor for the time-$1$ map of `PaperLib.Dynamics.Semigroup.expContractionFlow` $\gamma$ on
$\overline{B}_E(0, R)$. -/
theorem isDiscreteExponentialAttractorOn_singleton_zero_expContractionFlow {γ R : ℝ} (hγ : 0 < γ)
    (hR : 0 ≤ R) :
    IsDiscreteExponentialAttractorOn (expContractionFlow (E := E) γ 1)
      (Metric.closedBall 0 R) {0} := by
  have hiter : ∀ (n : ℕ) (x : E),
      (expContractionFlow (E := E) γ 1)^[n] x = expContractionFlow γ (n : ℝ) x := fun n x ↦ by
    induction n generalizing x with
    | zero => rw [Function.iterate_zero_apply, Nat.cast_zero, expContractionFlow_zero]
    | succ n ih =>
      rw [Function.iterate_succ_apply, ih, ← expContractionFlow_add γ (n : ℝ) 1 x]
      push_cast
      rfl
  refine ⟨singleton_subset_iff.mpr (Metric.mem_closedBall_self hR), isCompact_singleton,
    singleton_nonempty 0, Metric.hasFiniteUpperBoxDim_singleton 0,
    fun _ hx ↦ by rw [mem_singleton_iff.mp hx, mem_singleton_iff, expContractionFlow_map_zero],
    γ, hγ, R, hR, fun n ↦ Metric.hausdorffESemidist_le_iff.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [hiter n x]
  refine (Metric.infEDist_le_edist_of_mem (mem_singleton 0)).trans ?_
  rw [edist_dist, dist_zero_right, norm_expContractionFlow, mul_comm]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp hx) (Real.exp_pos _).le)

/-- Negative witness on any nontrivial real normed space: $\{0\}$ is not a discrete exponential
attractor on $\overline{B}_E(0, 1)$ for the identity map `id`. -/
theorem not_isDiscreteExponentialAttractorOn_singleton_zero_id [Nontrivial E] :
    ¬ IsDiscreteExponentialAttractorOn (id : E → E) (Metric.closedBall 0 1) {0} := by
  intro h
  rcases h.exists_rate with ⟨ω, hω, C, hC, hattr⟩
  obtain ⟨x₁, hx₁_norm⟩ := exists_norm_eq_one (E := E)
  have hx₁_mem : x₁ ∈ Metric.closedBall (0 : E) 1 := by rw [mem_closedBall_zero_iff, hx₁_norm]
  have hle : ∀ n : ℕ, (1 : ℝ) ≤ C * Real.exp (-ω * (n : ℝ)) := fun n ↦ by
    have hn := hattr n
    rw [Function.iterate_id, image_id] at hn
    have hinf := (Metric.infEDist_le_hausdorffESemidist hx₁_mem).trans hn
    rw [Metric.infEDist_singleton, edist_dist, dist_zero_right, hx₁_norm] at hinf
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.exp_pos _).le)).mp hinf
  have htend : Filter.Tendsto (fun n : ℕ ↦ C * Real.exp (-ω * (n : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_const_mul_exp_neg_mul_atTop_nhds_zero hω C).comp tendsto_natCast_atTop_atTop
  linarith [ge_of_tendsto htend (Filter.Eventually.of_forall hle)]

/-- Negative witness on any nontrivial real normed space: the identity map on
$\overline{B}_E(0, 1)$ does not satisfy `Dynamics.Semigroup.HasBallContractionCover` with
multiplicity $N_0 = 1$ and contraction factor $\gamma = 1 / 4$. -/
theorem not_hasBallContractionCover_id_closedBall [Nontrivial E] :
    ¬ HasBallContractionCover (id : E → E) (Metric.closedBall 0 1) 1 (1 / 4) := by
  intro hcov
  obtain ⟨x₁, hx₁_norm⟩ := exists_norm_eq_one (E := E)
  rcases hcov.exists_cover Subset.rfl (Metric.mem_closedBall_self zero_le_one) zero_lt_one with
    ⟨f, -, hsub⟩
  have hpos_mem : x₁ ∈ (id : E → E) '' (Metric.closedBall 0 1 ∩ Metric.closedBall 0 1) :=
    ⟨x₁, ⟨by rw [mem_closedBall_zero_iff, hx₁_norm],
      by rw [mem_closedBall_zero_iff, hx₁_norm]⟩, rfl⟩
  have hneg_mem : -x₁ ∈ (id : E → E) '' (Metric.closedBall 0 1 ∩ Metric.closedBall 0 1) :=
    ⟨-x₁, ⟨by rw [mem_closedBall_zero_iff, norm_neg, hx₁_norm],
      by rw [mem_closedBall_zero_iff, norm_neg, hx₁_norm]⟩, rfl⟩
  rcases mem_iUnion.mp (hsub hpos_mem) with ⟨i, hi⟩
  rcases mem_iUnion.mp (hsub hneg_mem) with ⟨j, hj⟩
  have hij : i = j := Subsingleton.elim i j
  subst hij
  have hd2 : dist x₁ (-x₁) = 2 := by
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x₁, norm_smul, Real.norm_of_nonneg zero_le_two,
      hx₁_norm, mul_one]
  linarith [dist_triangle_right x₁ (-x₁) (f i), Metric.mem_closedBall.mp hi,
    Metric.mem_closedBall.mp hj, hd2]

end DiscreteWitnesses

end Dynamics.Semigroup
