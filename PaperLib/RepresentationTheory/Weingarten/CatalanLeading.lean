module

public import PaperLib.RepresentationTheory.Weingarten.SeriesInvariance
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate

/-!
# Genus Parity, the Stanley--Biane--Matsumoto--Novak Catalan Formula, and Small-$x$ Asymptotics

This module establishes parity vanishing and genus reparameterization for Stanley--Biane monotone
transposition walks on $\Gamma_d$, proves the pure-combinatorial Stanley--Biane--Matsumoto--Novak
Catalan product formula for geodesic monotone walks, and derives small-$x$ ratio limits:
1. **Parity and genus series**: geodesic-threshold and parity vanishing of `monotoneWalkCount`,
   `Nat.Partition.monotoneWalkGenusCount` ($m_k(\alpha)$), `Nat.Partition.monotoneWalkGenusSeries`
   ($G_\alpha(x)$), formal `PowerSeries` and analytic factorizations, and M-test continuity.
2. **Catalan leading formula**: geodesic cycle-merging confinement, multiplicativity
   over `Equiv.Perm.finSumPerm` and `Equiv.Perm.contiguousBlockCycles`, the Segner recurrence on
   `finRotate (n + 1)`, and $m_0(\alpha) = \prod_{i=1}^{\ell(\alpha)} \mathrm{Cat}_{\alpha_i - 1}$.
3. **Small-$x$ limits**: $1 \le G_\alpha(x)$, $M_\alpha(x) \ne 0$, and $x \to 0$ ratio limits.

## Main declarations

- `Equiv.Perm.monotoneWalkCount_eq_zero_of_not`, `Nat.Partition.monotoneWalkCount_eq_zero_of_not`,
  `Nat.Partition.monotoneWalkGenusCount`, `Nat.Partition.monotoneWalkGenusSeries`,
  `Nat.Partition.monotoneWalkPowerSeries_eq_X_pow_mul`,
  `Nat.Partition.monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries`,
  `Nat.Partition.continuousOn_monotoneWalkGenusSeries`.
- `Equiv.Perm.sameCycle_of_swap_mem_of_length_eq_sub_orbitCount`,
  `Equiv.Perm.monotoneWalkCount_finSumPerm`, `Equiv.Perm.contiguousBlockCycles`,
  `Equiv.Perm.monotoneWalkCount_contiguousBlockCycles`,
  `Equiv.Perm.monotoneWalkCount_finRotate_succ_rec`,
  `Equiv.Perm.monotoneWalkCount_finRotate_eq_catalan`,
  `Nat.Partition.monotoneWalkGenusCount_zero`, `Nat.Partition.monotoneWalkGenusCount_zero_pos`.
- `Nat.Partition.one_le_monotoneWalkGenusSeries`, `Nat.Partition.monotoneWalkSeries_ne_zero`,
  `Nat.Partition.tendsto_monotoneWalkSeries_div_eq_zero`,
  `Nat.Partition.tendsto_monotoneWalkSeries_div_eq_div`.

## References

* Maciej Dołęga, Jonathan Novak, *Procesi's Conjecture on the Formanek-Weingarten Function is
  False*, arXiv:2203.08714 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Topology

private lemma catalan_pos (n : ℕ) : 0 < catalan n := by
  induction n with
  | zero => simp
  | succ _ ih =>
    rw [catalan_succ]
    exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨0, Finset.mem_univ _, by simpa using ih⟩

/-! ### Minimal walk length, parity vanishing, and genus reparameterization -/

namespace Equiv.Perm

private lemma length_add_orbitCount_mod_two_of_walk {d : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (w : (transpositionCayleyGraph d).Walk ρ σ) :
    (w.length + TauCeti.orbitCount σ) % 2 = TauCeti.orbitCount ρ % 2 := by
  induction w with
  | nil => simp
  | @cons _ _ _ hadj _ _ =>
    have := orbitCount_eq_of_transpositionCayleyGraph_adj hadj
    rw [SimpleGraph.Walk.length_cons]; omega

/-- Geodesic-threshold and parity vanishing on `transpositionCayleyGraph d`:
`monotoneWalkCount r ρ σ = 0` unless `d - orbitCount (ρ⁻¹ * σ) ≤ r` and even excess. -/
theorem monotoneWalkCount_eq_zero_of_not {d r : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (hr : ¬ (d - TauCeti.orbitCount (ρ⁻¹ * σ) ≤ r ∧
      (r - (d - TauCeti.orbitCount (ρ⁻¹ * σ))) % 2 = 0)) : monotoneWalkCount r ρ σ = 0 := by
  rw [monotoneWalkCount_eq_card_walk, Fintype.card_eq_zero_iff]; refine ⟨fun ⟨w, hlen, _⟩ ↦ hr ?_⟩
  have hdist : d - TauCeti.orbitCount (ρ⁻¹ * σ) ≤ w.length := by
    rw [← transpositionCayleyGraph_dist]; exact SimpleGraph.dist_le w
  let w₁ := (cayleyWalkStepsEquiv 1 (ρ⁻¹ * σ)).symm
    ⟨cayleyWalkSteps w, isSwap_mem_cayleyWalkSteps w,
      by rw [one_mul]; exact eq_inv_mul_of_mul_eq (mul_prod_cayleyWalkSteps w)⟩
  have hmod := length_add_orbitCount_mod_two_of_walk w₁
  rw [(length_cayleyWalkStepsEquiv_symm _).trans (length_cayleyWalkSteps w),
    TauCeti.orbitCount_one, Nat.card_fin] at hmod
  have hle : TauCeti.orbitCount (ρ⁻¹ * σ) ≤ d := by
    simpa [Nat.card_fin] using (ρ⁻¹ * σ).orbitCount_le_card
  exact ⟨hlen ▸ hdist, by omega⟩

/-- Vanishing of `monotoneWalkCount r ρ σ` below geodesic distance `d - orbitCount (ρ⁻¹ * σ)`. -/
theorem monotoneWalkCount_eq_zero_of_lt {d r : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (hr : r < d - TauCeti.orbitCount (ρ⁻¹ * σ)) : monotoneWalkCount r ρ σ = 0 :=
  monotoneWalkCount_eq_zero_of_not (by omega)

/-- Parity vanishing of `monotoneWalkCount r ρ σ` when `r % 2 ≠ (d - orbitCount (ρ⁻¹ * σ)) % 2`. -/
theorem monotoneWalkCount_eq_zero_of_mod_two_ne {d r : ℕ} {ρ σ : Equiv.Perm (Fin d)}
    (hr : r % 2 ≠ (d - TauCeti.orbitCount (ρ⁻¹ * σ)) % 2) : monotoneWalkCount r ρ σ = 0 :=
  monotoneWalkCount_eq_zero_of_not (by omega)

end Equiv.Perm

namespace Nat.Partition

/-- Combined minimal-length and parity vanishing: `α.monotoneWalkCount r = 0` unless
`d - α.parts.card ≤ r` and `(r - (d - α.parts.card)) % 2 = 0`. -/
theorem monotoneWalkCount_eq_zero_of_not {d r : ℕ} (α : d.Partition)
    (hr : ¬ (d - α.parts.card ≤ r ∧ (r - (d - α.parts.card)) % 2 = 0)) :
    α.monotoneWalkCount r = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_partition_eq α; rw [monotoneWalkCount_eq_of_parts_eq hσ]
  exact Equiv.Perm.monotoneWalkCount_eq_zero_of_not
    (by rwa [inv_one, one_mul, Equiv.Perm.orbitCount_eq_card_parts_partition, hσ])

/-- Minimal-length vanishing: `α.monotoneWalkCount r = 0` when `r < d - α.parts.card`. -/
theorem monotoneWalkCount_eq_zero_of_lt {d r : ℕ} (α : d.Partition) (hr : r < d - α.parts.card) :
    α.monotoneWalkCount r = 0 := α.monotoneWalkCount_eq_zero_of_not (by omega)

/-- Parity vanishing: `α.monotoneWalkCount r = 0` when `r % 2 ≠ (d - α.parts.card) % 2`. -/
theorem monotoneWalkCount_eq_zero_of_mod_two_ne {d r : ℕ} (α : d.Partition)
    (hr : r % 2 ≠ (d - α.parts.card) % 2) : α.monotoneWalkCount r = 0 :=
  α.monotoneWalkCount_eq_zero_of_not (by omega)

/-- Nonvanishing of `α.monotoneWalkCount r` forces `d - α.parts.card ≤ r` and even excess. -/
theorem le_and_sub_mod_two_eq_zero_of_monotoneWalkCount_ne_zero {d r : ℕ} {α : d.Partition}
    (h : α.monotoneWalkCount r ≠ 0) : d - α.parts.card ≤ r ∧ (r - (d - α.parts.card)) % 2 = 0 :=
  by_contra fun hn ↦ h (α.monotoneWalkCount_eq_zero_of_not hn)

/-- **Genus-reparameterized monotone walk count** $m_k(\alpha) := m^{d - \ell(\alpha) + 2k}(\alpha)$
for `α : d.Partition`. -/
noncomputable def monotoneWalkGenusCount {d : ℕ} (α : d.Partition) (k : ℕ) : ℕ :=
  α.monotoneWalkCount (d - α.parts.card + 2 * k)

/-- Explicit formula for `Nat.Partition.monotoneWalkGenusCount`. -/
theorem monotoneWalkGenusCount_def {d : ℕ} (α : d.Partition) (k : ℕ) :
    α.monotoneWalkGenusCount k = α.monotoneWalkCount (d - α.parts.card + 2 * k) := (rfl)

@[simp, grind =]
theorem monotoneWalkGenusCount_partition {d : ℕ} (σ : Equiv.Perm (Fin d)) (k : ℕ) :
    σ.partition.monotoneWalkGenusCount k =
      Equiv.Perm.monotoneWalkCount (d - TauCeti.orbitCount σ + 2 * k) 1 σ := by
  have hd := (congrArg (· - σ.partition.parts.card) (Fintype.card_fin d)).trans
    (congrArg (d - ·) (Equiv.Perm.orbitCount_eq_card_parts_partition σ).symm)
  rw [monotoneWalkGenusCount_def, monotoneWalkCount_partition, hd]

/-- **Even-power genus generating series** $G_\alpha(x) := \sum_{k=0}^\infty m_k(\alpha)\, x^{2k}$
for `α : d.Partition`. -/
noncomputable def monotoneWalkGenusSeries {d : ℕ} (α : d.Partition) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (α.monotoneWalkGenusCount k : ℝ) * x ^ (2 * k)

/-- Explicit `tsum` formula for `Nat.Partition.monotoneWalkGenusSeries`. -/
theorem monotoneWalkGenusSeries_def {d : ℕ} (α : d.Partition) (x : ℝ) :
    α.monotoneWalkGenusSeries x = ∑' k : ℕ, (α.monotoneWalkGenusCount k : ℝ) * x ^ (2 * k) := (rfl)

/-- At `x = 0`, `α.monotoneWalkGenusSeries 0` equals `α.monotoneWalkGenusCount 0`. -/
@[simp, grind =]
theorem monotoneWalkGenusSeries_zero {d : ℕ} (α : d.Partition) :
    α.monotoneWalkGenusSeries 0 = (α.monotoneWalkGenusCount 0 : ℝ) := by
  rw [monotoneWalkGenusSeries_def, tsum_eq_single 0]; · simp
  intro k hk; simp [zero_pow (show 2 * k ≠ 0 by omega)]

/-- **Formal power-series genus factorization:** over any semiring `R`,
$M_\alpha(X) = X^{d - \ell(\alpha)} \sum_{k=0}^\infty m_k(\alpha)\, X^{2k} \in R[[X]]$. -/
theorem monotoneWalkPowerSeries_eq_X_pow_mul (R : Type*) [Semiring R] {d : ℕ} (α : d.Partition) :
    α.monotoneWalkPowerSeries R = PowerSeries.X ^ (d - α.parts.card) *
      PowerSeries.mk (fun k ↦ if Even k then (α.monotoneWalkGenusCount (k / 2) : R) else 0) := by
  ext r; rw [coeff_monotoneWalkPowerSeries, PowerSeries.coeff_X_pow_mul']; split_ifs with hle
  · rw [PowerSeries.coeff_mk]; split_ifs with heven
    · obtain ⟨k, hk⟩ := heven
      rw [monotoneWalkGenusCount_def,
        show d - α.parts.card + 2 * ((r - (d - α.parts.card)) / 2) = r by omega]
    · rw [α.monotoneWalkCount_eq_zero_of_not, Nat.cast_zero]
      exact fun ⟨_, hmod⟩ ↦ heven (Nat.even_iff.mpr hmod)
  · rw [α.monotoneWalkCount_eq_zero_of_lt (lt_of_not_ge hle), Nat.cast_zero]

/-- Absolute summability of $\sum_{k=0}^\infty m_k(\alpha)\, |x|^{2k}$ on `|x| * (d - 1) < 1`. -/
theorem summable_monotoneWalkGenusCount_mul_abs_pow {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    Summable (fun k : ℕ ↦ (α.monotoneWalkGenusCount k : ℝ) * |x| ^ (2 * k)) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
      simp [zero_pow (show 2 * k ≠ 0 by simp at hk; omega)]
  · have hinj : Function.Injective (fun k : ℕ ↦ d - α.parts.card + 2 * k) :=
      fun a b (hab : d - α.parts.card + 2 * a = d - α.parts.card + 2 * b) ↦ by omega
    have hpow : |x| ^ (d - α.parts.card) ≠ 0 := pow_ne_zero _ (abs_ne_zero.mpr hx0)
    refine (((α.summable_monotoneWalkCount_mul_abs_pow hx).comp_injective hinj).mul_left
      (|x| ^ (d - α.parts.card))⁻¹).congr fun k ↦ ?_
    dsimp only [Function.comp_def]; rw [← monotoneWalkGenusCount_def, pow_add]
    calc (|x| ^ (d - α.parts.card))⁻¹ * ((α.monotoneWalkGenusCount k : ℝ) *
          (|x| ^ (d - α.parts.card) * |x| ^ (2 * k)))
      _ = ((|x| ^ (d - α.parts.card))⁻¹ * |x| ^ (d - α.parts.card)) *
          ((α.monotoneWalkGenusCount k : ℝ) * |x| ^ (2 * k)) := by ring
      _ = (α.monotoneWalkGenusCount k : ℝ) * |x| ^ (2 * k) := by rw [inv_mul_cancel₀ hpow, one_mul]

/-- Summability of $\sum_{k=0}^\infty m_k(\alpha)\, x^{2k}$ on `|x| * (d - 1) < 1`. -/
theorem summable_monotoneWalkGenusCount_mul_pow {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    Summable (fun k : ℕ ↦ (α.monotoneWalkGenusCount k : ℝ) * x ^ (2 * k)) :=
  (α.summable_monotoneWalkGenusCount_mul_abs_pow hx).congr fun _ ↦ by rw [pow_mul, pow_mul, sq_abs]

/-- **Real analytic genus factorization:** $M_\alpha(x) = x^{d - \ell(\alpha)} G_\alpha(x)$. -/
theorem monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) :
    α.monotoneWalkSeries x = x ^ (d - α.parts.card) * α.monotoneWalkGenusSeries x := by
  have hsum := α.summable_monotoneWalkGenusCount_mul_pow hx
  let idx : ℕ → ℕ := fun k ↦ d - α.parts.card + 2 * k
  have hidx : Function.Injective idx :=
    fun a b (hab : d - α.parts.card + 2 * a = d - α.parts.card + 2 * b) ↦ by omega
  have htsum : (∑' r : ℕ, (α.monotoneWalkCount r : ℝ) * x ^ r) =
      ∑' k : ℕ, (α.monotoneWalkCount (idx k) : ℝ) * x ^ (idx k) := by
    refine (Function.Injective.tsum_eq hidx fun r hr ↦ ?_).symm
    have hcnt : α.monotoneWalkCount r ≠ 0 := fun hc ↦ hr (by simp [hc])
    obtain ⟨hle, hmod⟩ := le_and_sub_mod_two_eq_zero_of_monotoneWalkCount_ne_zero hcnt
    exact ⟨(r - (d - α.parts.card)) / 2, by dsimp [idx]; omega⟩
  rw [monotoneWalkSeries_def, htsum, monotoneWalkGenusSeries_def, ← hsum.tsum_mul_left]
  exact tsum_congr fun k ↦ by dsimp only [idx]; rw [← monotoneWalkGenusCount_def, pow_add]; ring

/-- Uniform M-test continuity of `α.monotoneWalkGenusSeries` on `[-ρ, ρ]` (`ρ * (d - 1) < 1`). -/
theorem continuousOn_monotoneWalkGenusSeries_Icc {d : ℕ} (α : d.Partition) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ * ((d : ℝ) - 1) < 1) :
    ContinuousOn α.monotoneWalkGenusSeries (Set.Icc (-ρ) ρ) := by
  have hsum := α.summable_monotoneWalkGenusCount_mul_pow (by rwa [abs_of_nonneg hρ0])
  rw [funext α.monotoneWalkGenusSeries_def]
  refine continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow (2 * k))).continuousOn)
    hsum fun k x hx ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) (2 * k)) (Nat.cast_nonneg _)

/-- Continuity of `α.monotoneWalkGenusSeries` at every `x : ℝ` with `|x| * (d - 1) < 1`. -/
theorem continuousAt_monotoneWalkGenusSeries {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) : ContinuousAt α.monotoneWalkGenusSeries x := by
  obtain ⟨ρ, hlt, hρ⟩ : ∃ ρ : ℝ, |x| < ρ ∧ ρ * ((d : ℝ) - 1) < 1 := by
    by_cases hd : d ≤ 1
    · refine ⟨|x| + 1, by linarith, ?_⟩
      have : (d : ℝ) ≤ 1 := by exact_mod_cast hd
      have : 0 < |x| + 1 := by positivity
      nlinarith
    · have hd1 : 0 < (d : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.lt_of_not_ge hd
        linarith
      refine ⟨(|x| + 1 / ((d : ℝ) - 1)) / 2, by have := (lt_div_iff₀ hd1).mpr hx; linarith, ?_⟩
      have : ((|x| + 1 / ((d : ℝ) - 1)) / 2) * ((d : ℝ) - 1) =
          (|x| * ((d : ℝ) - 1) + 1) / 2 := by field_simp
      linarith
  have hlo : -ρ < x := by linarith [neg_abs_le x]
  exact (α.continuousOn_monotoneWalkGenusSeries_Icc (le_trans (abs_nonneg x) hlt.le)
    hρ).continuousAt (Icc_mem_nhds hlo (lt_of_le_of_lt (le_abs_self x) hlt))

/-- Continuity of `α.monotoneWalkGenusSeries` on `{x : ℝ | |x| * (d - 1) < 1}`. -/
theorem continuousOn_monotoneWalkGenusSeries {d : ℕ} (α : d.Partition) :
    ContinuousOn α.monotoneWalkGenusSeries {x : ℝ | |x| * ((d : ℝ) - 1) < 1} :=
  fun _ hx ↦ (α.continuousAt_monotoneWalkGenusSeries hx).continuousWithinAt

end Nat.Partition

/-! ### Cycle confinement, block multiplicativity, and the Catalan leading coefficient -/

namespace Equiv.Perm

private lemma orbitCount_le_add_length_of_isSwap {N : ℕ} :
    ∀ (L : List (Equiv.Perm (Fin N))) (ρ : Equiv.Perm (Fin N)), (∀ τ ∈ L, τ.IsSwap) →
      TauCeti.orbitCount ρ ≤ TauCeti.orbitCount (ρ * L.prod) + L.length
  | [], _, _ => by simp
  | τ :: L, ρ, hL => by
    have hadj : (transpositionCayleyGraph N).Adj ρ (ρ * τ) := by
      rw [transpositionCayleyGraph_adj, inv_mul_cancel_left]; exact hL τ List.mem_cons_self
    have := orbitCount_eq_of_transpositionCayleyGraph_adj hadj
    have := orbitCount_le_add_length_of_isSwap L (ρ * τ)
      (fun g hg ↦ hL g (List.mem_cons_of_mem _ hg))
    rw [List.prod_cons, ← mul_assoc, List.length_cons]; omega

private lemma geodesic_step_merge_and_preserve {N : ℕ} :
    ∀ (L : List (Equiv.Perm (Fin N))) (ρ σ : Equiv.Perm (Fin N)),
      (∀ τ ∈ L, τ.IsSwap) → ρ * L.prod = σ →
      L.length + TauCeti.orbitCount σ = TauCeti.orbitCount ρ →
      (∀ x y : Fin N, ρ.SameCycle x y → σ.SameCycle x y) ∧
        ∀ a b : Fin N, Equiv.swap a b ∈ L → σ.SameCycle a b
  | [], ρ, σ, _, hprod, _ => by
    have hρσ : ρ = σ := by simpa using hprod
    subst hρσ; exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ by simp at h⟩
  | τ :: L, ρ, σ, hL, hprod, hlen => by
    have hτ : τ.IsSwap := hL τ List.mem_cons_self
    have hL' : ∀ g ∈ L, g.IsSwap := fun g hg ↦ hL g (List.mem_cons_of_mem _ hg)
    have hprod' : (ρ * τ) * L.prod = σ := by rwa [List.prod_cons, ← mul_assoc] at hprod
    have hbound := orbitCount_le_add_length_of_isSwap L (ρ * τ) hL'
    have hadj : (transpositionCayleyGraph N).Adj ρ (ρ * τ) := by
      rw [transpositionCayleyGraph_adj, inv_mul_cancel_left]; exact hτ
    have horb := orbitCount_eq_of_transpositionCayleyGraph_adj hadj
    rw [hprod'] at hbound; rw [List.length_cons] at hlen
    obtain ⟨ih_pres, ih_mem⟩ := geodesic_step_merge_and_preserve L (ρ * τ) σ hL' hprod' (by omega)
    rcases hτ with ⟨u, v, huv, rfl⟩
    have hnsc : ¬ ρ.SameCycle u v := fun hsc ↦ by
      have := TauCeti.orbitCount_mul_swap_of_sameCycle huv hsc; omega
    refine ⟨fun x y hxy ↦ ih_pres x y
      ((sameCycle_mul_swap_iff_of_not_sameCycle hnsc).mpr (Or.inl hxy)), fun a b hab ↦
      (List.mem_cons.mp hab).elim (fun hhead ↦ ?_) (ih_mem a b)⟩
    rcases eq_or_ne a b with rfl | hne
    · exact SameCycle.refl σ a
    · have hnsc_ab : ¬ ρ.SameCycle a b := fun hsc ↦ by
        have hcut := TauCeti.orbitCount_mul_swap_of_sameCycle hne hsc; rw [hhead] at hcut; omega
      exact ih_pres a b (hhead ▸ sameCycle_mul_swap_self_of_not_sameCycle hnsc_ab)

/-- **Prefix cycle-merging in geodesic factorizations:** along any minimal-length transposition
factorization `L₁ ++ Equiv.swap a b :: L₂` of `σ : Equiv.Perm (Fin N)`, `Equiv.swap a b` merges
two distinct cycles of `L₁.prod` (`¬ L₁.prod.SameCycle a b`). -/
theorem not_sameCycle_prod_of_append_cons_eq_sub_orbitCount {N : ℕ}
    {L₁ L₂ : List (Equiv.Perm (Fin N))} {σ : Equiv.Perm (Fin N)} {a b : Fin N}
    (hL : ∀ τ ∈ L₁ ++ Equiv.swap a b :: L₂, τ.IsSwap)
    (hprod : (L₁ ++ Equiv.swap a b :: L₂).prod = σ)
    (hlen : (L₁ ++ Equiv.swap a b :: L₂).length = N - TauCeti.orbitCount σ) :
    ¬ L₁.prod.SameCycle a b := by
  have horb_le : TauCeti.orbitCount σ ≤ N := by simpa [Nat.card_fin] using σ.orbitCount_le_card
  have hab := Equiv.Perm.swap_isSwap_iff.mp (hL _ (List.mem_append_right _ List.mem_cons_self))
  have hb₁ := orbitCount_le_add_length_of_isSwap L₁ 1 (fun τ hτ ↦ hL τ (List.mem_append_left _ hτ))
  have hb₂ := orbitCount_le_add_length_of_isSwap L₂ (L₁.prod * Equiv.swap a b)
    (fun τ hτ ↦ hL τ (List.mem_append_right _ (List.mem_cons_of_mem _ hτ)))
  rw [one_mul, TauCeti.orbitCount_one, Nat.card_fin] at hb₁
  rw [show L₁.prod * Equiv.swap a b * L₂.prod = σ by
    simpa [List.prod_append, List.prod_cons, mul_assoc] using hprod] at hb₂
  rw [List.length_append, List.length_cons] at hlen
  exact fun hsc ↦ by have := TauCeti.orbitCount_mul_swap_of_sameCycle hab hsc; omega

/-- **Cycle confinement of geodesic walks:** if `L` is a transposition list on `Fin N` with
`L.prod = σ` and `L.length = N - TauCeti.orbitCount σ`, every `Equiv.swap a b ∈ L` satisfies
`σ.SameCycle a b`. -/
theorem sameCycle_of_swap_mem_of_length_eq_sub_orbitCount {N : ℕ}
    {L : List (Equiv.Perm (Fin N))} {σ : Equiv.Perm (Fin N)} {a b : Fin N}
    (hL : ∀ τ ∈ L, τ.IsSwap) (hprod : L.prod = σ) (hlen : L.length = N - TauCeti.orbitCount σ)
    (hmem : Equiv.swap a b ∈ L) : σ.SameCycle a b := by
  have horb_le : TauCeti.orbitCount σ ≤ N := by simpa [Nat.card_fin] using σ.orbitCount_le_card
  have hlen1 : L.length + TauCeti.orbitCount σ = TauCeti.orbitCount (1 : Equiv.Perm (Fin N)) := by
    rw [TauCeti.orbitCount_one, Nat.card_fin]; omega
  exact (geodesic_step_merge_and_preserve L 1 σ hL (by simpa using hprod) hlen1).2 a b hmem

private lemma finSumPerm_inj {m n : ℕ} {a₁ a₂ : Equiv.Perm (Fin m)} {b₁ b₂ : Equiv.Perm (Fin n)}
    (h : finSumPerm a₁ b₁ = finSumPerm a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨Equiv.ext fun i ↦ Fin.ext <| by
      simpa [finSumPerm_apply_castAdd] using congrArg (fun π ↦ (π (Fin.castAdd n i)).val) h,
    Equiv.ext fun j ↦ Fin.ext <| by
      simpa [finSumPerm_apply_natAdd] using congrArg (fun π ↦ (π (Fin.natAdd m j)).val) h⟩

private lemma finSumPerm_swap_one {m n : ℕ} (i j : Fin m) :
    finSumPerm (Equiv.swap i j) (1 : Equiv.Perm (Fin n)) =
      Equiv.swap (Fin.castAdd n i) (Fin.castAdd n j) :=
  Equiv.ext <| Fin.addCases
    (fun _ ↦ by
      rw [finSumPerm_apply_castAdd, Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all)
    (fun _ ↦ by
      rw [finSumPerm_apply_natAdd, Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)]; rfl)

private lemma finSumPerm_one_swap {m n : ℕ} (i j : Fin n) :
    finSumPerm (1 : Equiv.Perm (Fin m)) (Equiv.swap i j) =
      Equiv.swap (Fin.natAdd m i) (Fin.natAdd m j) :=
  Equiv.ext <| Fin.addCases
    (fun _ ↦ by
      rw [finSumPerm_apply_castAdd, Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
        (by intro h; have := congrArg Fin.val h; simp at this; omega)]; rfl)
    (fun _ ↦ by
      rw [finSumPerm_apply_natAdd, Equiv.swap_apply_def, Equiv.swap_apply_def]
      split_ifs <;> simp_all)

private lemma isSwap_and_label_finSumPerm_left {m : ℕ} (n : ℕ) {g : Equiv.Perm (Fin m)}
    (hg : g.IsSwap) : (finSumPerm g (1 : Equiv.Perm (Fin n))).IsSwap ∧
      stanleyBianeLabel (finSumPerm g (1 : Equiv.Perm (Fin n))) = stanleyBianeLabel g ∧
      stanleyBianeLabel (finSumPerm g (1 : Equiv.Perm (Fin n))) < m := by
  obtain ⟨⟨i, j⟩, ⟨hij, hgj, _⟩, -⟩ := existsUnique_lt_swap_eq_of_isSwap hg
  dsimp only at hij hgj; subst hgj
  have hij' : Fin.castAdd n i < Fin.castAdd n j := Fin.lt_def.mpr (Fin.lt_def.mp hij)
  rw [finSumPerm_swap_one]
  exact ⟨Equiv.Perm.swap_isSwap_iff.mpr hij'.ne,
    by rw [stanleyBianeLabel_swap_of_lt hij', stanleyBianeLabel_swap_of_lt hij]; rfl,
    by rw [stanleyBianeLabel_swap_of_lt hij']; exact j.isLt⟩

private lemma isSwap_and_label_finSumPerm_right (m : ℕ) {n : ℕ} {g : Equiv.Perm (Fin n)}
    (hg : g.IsSwap) : (finSumPerm (1 : Equiv.Perm (Fin m)) g).IsSwap ∧
      stanleyBianeLabel (finSumPerm (1 : Equiv.Perm (Fin m)) g) = m + stanleyBianeLabel g ∧
      m ≤ stanleyBianeLabel (finSumPerm (1 : Equiv.Perm (Fin m)) g) := by
  obtain ⟨⟨i, j⟩, ⟨hij, hgj, _⟩, -⟩ := existsUnique_lt_swap_eq_of_isSwap hg
  dsimp only at hij hgj; subst hgj
  have hij' : Fin.natAdd m i < Fin.natAdd m j :=
    Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hij) m)
  rw [finSumPerm_one_swap]
  exact ⟨Equiv.Perm.swap_isSwap_iff.mpr hij'.ne,
    by rw [stanleyBianeLabel_swap_of_lt hij', stanleyBianeLabel_swap_of_lt hij, Fin.val_natAdd],
    by rw [stanleyBianeLabel_swap_of_lt hij', Fin.val_natAdd]; omega⟩

private lemma append_inj_of_pred {α : Type*} (p : α → Prop) :
    ∀ {A₁ B₁ A₂ B₂ : List α}, (∀ a ∈ A₁, p a) → (∀ b ∈ B₁, ¬ p b) →
      (∀ a ∈ A₂, p a) → (∀ b ∈ B₂, ¬ p b) → A₁ ++ B₁ = A₂ ++ B₂ → A₁ = A₂ ∧ B₁ = B₂
  | [], _, [], _, _, _, _, _, h => ⟨rfl, h⟩
  | a :: _, _, [], b :: _, hA₁, _, _, hB₂, h =>
    absurd ((List.cons.inj h).1 ▸ hA₁ a List.mem_cons_self) (hB₂ b List.mem_cons_self)
  | [], b :: _, a :: _, _, _, hB₁, hA₂, _, h =>
    absurd ((List.cons.inj h).1 ▸ hA₂ a List.mem_cons_self) (hB₁ b List.mem_cons_self)
  | _ :: _, _, _ :: _, _, hA₁, hB₁, hA₂, hB₂, h =>
    let ⟨ha, htl⟩ := List.cons.inj h
    let ⟨e₁, e₂⟩ := append_inj_of_pred p (fun x hx ↦ hA₁ x (List.mem_cons_of_mem _ hx)) hB₁
      (fun x hx ↦ hA₂ x (List.mem_cons_of_mem _ hx)) hB₂ htl
    ⟨ha ▸ e₁ ▸ rfl, e₂⟩

private lemma exists_append_lt_ge {d : ℕ} (m : ℕ) :
    ∀ (L : List (Equiv.Perm (Fin d))), (L.map stanleyBianeLabel).Pairwise (· ≤ ·) →
      ∃ A B, A ++ B = L ∧ (∀ g ∈ A, stanleyBianeLabel g < m) ∧ (∀ g ∈ B, m ≤ stanleyBianeLabel g)
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | g :: L, hp => by
    rw [List.map_cons, List.pairwise_cons] at hp
    by_cases hlt : stanleyBianeLabel g < m
    · obtain ⟨A, B, rfl, hA, hB⟩ := exists_append_lt_ge m L hp.2
      exact ⟨g :: A, B, rfl, fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hlt) (hA x), hB⟩
    · exact ⟨[], g :: L, rfl, by simp, fun x hx ↦ (List.mem_cons.mp hx).elim
        (fun h ↦ by subst h; omega) fun htl ↦ by have := hp.1 _ (List.mem_map_of_mem htl); omega⟩

private lemma exists_map_eq_of_forall {α β : Type*} (P : α → Prop) (f : α → β) :
    ∀ (M : List β), (∀ y ∈ M, ∃ x, P x ∧ f x = y) → ∃ L : List α, (∀ x ∈ L, P x) ∧ L.map f = M
  | [], _ => ⟨[], by simp, rfl⟩
  | y :: M, h => by
    obtain ⟨x, hx, rfl⟩ := h y List.mem_cons_self
    obtain ⟨L, hL, rfl⟩ := exists_map_eq_of_forall P f M fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
    exact ⟨x :: L, fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ hx) (hL z), rfl⟩

/-- **Two-block geodesic multiplicativity:** minimal-length monotone walk counts multiply across
`finSumPerm σ τ` for all `σ : Equiv.Perm (Fin m)` and `τ : Equiv.Perm (Fin n)`. -/
theorem monotoneWalkCount_finSumPerm {m n : ℕ} (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    monotoneWalkCount ((m + n) - TauCeti.orbitCount (finSumPerm σ τ)) 1 (finSumPerm σ τ) =
      monotoneWalkCount (m - TauCeti.orbitCount σ) 1 σ *
        monotoneWalkCount (n - TauCeti.orbitCount τ) 1 τ := by
  have hσ_le : TauCeti.orbitCount σ ≤ m := by simpa [Nat.card_fin] using σ.orbitCount_le_card
  have hτ_le : TauCeti.orbitCount τ ≤ n := by simpa [Nat.card_fin] using τ.orbitCount_le_card
  have hlen_sum : (m + n) - TauCeti.orbitCount (finSumPerm σ τ) =
      (m - TauCeti.orbitCount σ) + (n - TauCeti.orbitCount τ) := by
    rw [orbitCount_finSumPerm]; omega
  rw [hlen_sum, monotoneWalkCount_one_eq_natCard_swapSteps,
    monotoneWalkCount_one_eq_natCard_swapSteps, monotoneWalkCount_one_eq_natCard_swapSteps,
    ← Nat.card_prod]
  set r₁ := m - TauCeti.orbitCount σ; set r₂ := n - TauCeti.orbitCount τ
  let ι₁ : Equiv.Perm (Fin m) → Equiv.Perm (Fin (m + n)) := fun g ↦ finSumPerm g 1
  let ι₂ : Equiv.Perm (Fin n) → Equiv.Perm (Fin (m + n)) := fun g ↦ finSumPerm 1 g
  have hι₁_prod : ∀ M : List (Equiv.Perm (Fin m)), (M.map ι₁).prod = finSumPerm M.prod 1 :=
    fun M ↦ by rw [show ι₁ = ⇑((finSumPermHom m n).comp (MonoidHom.inl _ _)) from
      funext fun _ ↦ by simp [ι₁], ← map_list_prod]; simp
  have hι₂_prod : ∀ M : List (Equiv.Perm (Fin n)), (M.map ι₂).prod = finSumPerm 1 M.prod :=
    fun M ↦ by rw [show ι₂ = ⇑((finSumPermHom m n).comp (MonoidHom.inr _ _)) from
      funext fun _ ↦ by simp [ι₂], ← map_list_prod]; simp
  have hmap₁ : ∀ L : List (Equiv.Perm (Fin m)), (∀ g ∈ L, g.IsSwap) →
      (L.map ι₁).map stanleyBianeLabel = L.map stanleyBianeLabel := fun L hL ↦ by
    rw [List.map_map]
    exact List.map_congr_left fun g hg ↦ (isSwap_and_label_finSumPerm_left n (hL g hg)).2.1
  have hmap₂ : ∀ L : List (Equiv.Perm (Fin n)), (∀ g ∈ L, g.IsSwap) →
      (L.map ι₂).map stanleyBianeLabel = (L.map stanleyBianeLabel).map (m + ·) := fun L hL ↦ by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun g hg ↦ (isSwap_and_label_finSumPerm_right m (hL g hg)).2.1
  let combine : {L // L.length = r₁ ∧ IsMonotoneSwapSteps L ∧ L.prod = σ} ×
      {L // L.length = r₂ ∧ IsMonotoneSwapSteps L ∧ L.prod = τ} →
      {L // L.length = r₁ + r₂ ∧ IsMonotoneSwapSteps L ∧ L.prod = finSumPerm σ τ} :=
    fun ⟨⟨L₁, hlen₁, hmono₁, hprod₁⟩, ⟨L₂, hlen₂, hmono₂, hprod₂⟩⟩ ↦
      ⟨L₁.map ι₁ ++ L₂.map ι₂, by simp [hlen₁, hlen₂], by
        rw [isMonotoneSwapSteps_append]; rw [isMonotoneSwapSteps_iff] at hmono₁ hmono₂
        refine ⟨isMonotoneSwapSteps_iff.mpr ⟨List.forall_mem_map.mpr fun g hg ↦
            (isSwap_and_label_finSumPerm_left n (hmono₁.1 g hg)).1,
            by rw [hmap₁ L₁ hmono₁.1]; exact hmono₁.2⟩,
          isMonotoneSwapSteps_iff.mpr ⟨List.forall_mem_map.mpr fun g hg ↦
            (isSwap_and_label_finSumPerm_right m (hmono₂.1 g hg)).1,
            by rw [hmap₂ L₂ hmono₂.1]; exact hmono₂.2.map _ fun _ _ h ↦ Nat.add_le_add_left h m⟩,
          fun x hx y hy ↦ ?_⟩
        obtain ⟨g₁, hg₁, rfl⟩ := List.mem_map.mp hx; obtain ⟨g₂, hg₂, rfl⟩ := List.mem_map.mp hy
        exact (isSwap_and_label_finSumPerm_left n (hmono₁.1 g₁ hg₁)).2.2.le.trans
          (isSwap_and_label_finSumPerm_right m (hmono₂.1 g₂ hg₂)).2.2,
        by rw [List.prod_append, hι₁_prod, hι₂_prod, finSumPerm_mul, hprod₁, hprod₂, mul_one,
             one_mul]⟩
  refine (Nat.card_congr <| Equiv.ofBijective combine ⟨?_, ?_⟩).symm
  · intro ⟨⟨L₁, _, hmono₁, _⟩, ⟨L₂, _, hmono₂, _⟩⟩ ⟨⟨L₁', _, hmono₁', _⟩, ⟨L₂', _, hmono₂', _⟩⟩ hp
    have hA : ∀ M : List (Equiv.Perm (Fin m)), IsMonotoneSwapSteps M →
        ∀ a ∈ M.map ι₁, stanleyBianeLabel a < m := fun M hM _ ha ↦ by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      exact (isSwap_and_label_finSumPerm_left n ((isMonotoneSwapSteps_iff.mp hM).1 g hg)).2.2
    have hB : ∀ M : List (Equiv.Perm (Fin n)), IsMonotoneSwapSteps M →
        ∀ b ∈ M.map ι₂, ¬ stanleyBianeLabel b < m := fun M hM _ hb ↦ by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
      exact not_lt.mpr
        (isSwap_and_label_finSumPerm_right m ((isMonotoneSwapSteps_iff.mp hM).1 g hg)).2.2
    obtain ⟨e₁, e₂⟩ := append_inj_of_pred (stanleyBianeLabel · < m)
      (hA L₁ hmono₁) (hB L₂ hmono₂) (hA L₁' hmono₁') (hB L₂' hmono₂') (Subtype.mk.inj hp)
    exact Prod.ext
      (Subtype.ext <| List.map_injective_iff.mpr (fun _ _ h ↦ (finSumPerm_inj h).1) e₁)
      (Subtype.ext <| List.map_injective_iff.mpr (fun _ _ h ↦ (finSumPerm_inj h).2) e₂)
  · rintro ⟨L, hlen, hmono, hprod⟩
    have hlen_geo := hlen.trans hlen_sum.symm
    have hmono' := isMonotoneSwapSteps_iff.mp hmono
    obtain ⟨A, B, hAB, hA, hB⟩ := exists_append_lt_ge m L hmono'.2
    obtain ⟨L₁, hL₁_swap, hL₁⟩ := exists_map_eq_of_forall IsSwap ι₁ A fun g hg ↦ by
      obtain ⟨⟨u, v⟩, ⟨huv, hgv, hv⟩, -⟩ :=
        existsUnique_lt_swap_eq_of_isSwap (hmono'.1 g (hAB ▸ List.mem_append_left _ hg))
      dsimp only at huv hgv hv; subst hgv
      have hv_lt : v.val < m := hv.trans_lt (hA _ hg)
      have hu_lt : u.val < m := (Fin.lt_def.mp huv).trans hv_lt
      exact ⟨Equiv.swap ⟨u.val, hu_lt⟩ ⟨v.val, hv_lt⟩, Equiv.Perm.swap_isSwap_iff.mpr
        (Fin.ne_of_val_ne (by dsimp; exact Fin.val_ne_of_ne huv.ne)), finSumPerm_swap_one _ _⟩
    obtain ⟨L₂, hL₂_swap, hL₂⟩ := exists_map_eq_of_forall IsSwap ι₂ B fun g hg ↦ by
      have hg_mem : g ∈ L := hAB ▸ List.mem_append_right _ hg
      obtain ⟨⟨u, v⟩, ⟨huv, hgv, hv⟩, -⟩ := existsUnique_lt_swap_eq_of_isSwap (hmono'.1 g hg_mem)
      dsimp only at huv hgv hv; subst hgv
      have hv_ge : m ≤ v.val := hv.symm ▸ hB _ hg
      have hu_ge : m ≤ u.val := by
        by_contra hu_lt; push Not at hu_lt
        have hsame :=
          sameCycle_of_swap_mem_of_length_eq_sub_orbitCount hmono'.1 hprod hlen_geo hg_mem
        rw [show u = Fin.castAdd n ⟨u.val, hu_lt⟩ by ext; rfl,
          show v = Fin.natAdd m ⟨v.val - m, by omega⟩ by ext; simp; omega] at hsame
        exact not_sameCycle_finSumPerm_castAdd_natAdd σ τ _ _ hsame
      have huv_lt : u.val < v.val := Fin.lt_def.mp huv
      refine ⟨Equiv.swap ⟨u.val - m, by omega⟩ ⟨v.val - m, by omega⟩,
        Equiv.Perm.swap_isSwap_iff.mpr (Fin.ne_of_val_ne (by dsimp; omega)), ?_⟩
      dsimp [ι₂]; rw [finSumPerm_one_swap]; congr 1 <;> ext <;> (simp; omega)
    have hAB' : L₁.map ι₁ ++ L₂.map ι₂ = L := (congrArg₂ (· ++ ·) hL₁ hL₂).trans hAB
    have hp_split : finSumPerm L₁.prod L₂.prod = finSumPerm σ τ := by
      have hp : (L₁.map ι₁ ++ L₂.map ι₂).prod = finSumPerm σ τ := hAB'.symm ▸ hprod
      rw [List.prod_append, hι₁_prod, hι₂_prod, finSumPerm_mul, mul_one, one_mul] at hp; exact hp
    obtain ⟨hprod₁, hprod₂⟩ := finSumPerm_inj hp_split
    have hmin₁ : r₁ ≤ L₁.length := by
      have hb := TauCeti.card_le_orbitCount_add_length hL₁_swap
      rw [Nat.card_fin, hprod₁] at hb; omega
    have hmin₂ : r₂ ≤ L₂.length := by
      have hb := TauCeti.card_le_orbitCount_add_length hL₂_swap
      rw [Nat.card_fin, hprod₂] at hb; omega
    have hsum_len : L₁.length + L₂.length = r₁ + r₂ := by
      simpa using (congrArg List.length hAB').trans hlen
    have hmono_AB := isMonotoneSwapSteps_append.mp (hAB'.symm ▸ hmono)
    have hmono₁ : IsMonotoneSwapSteps L₁ := isMonotoneSwapSteps_iff.mpr ⟨hL₁_swap, by
      have hpA := (isMonotoneSwapSteps_iff.mp hmono_AB.1).2; rwa [hmap₁ L₁ hL₁_swap] at hpA⟩
    have hmono₂ : IsMonotoneSwapSteps L₂ := isMonotoneSwapSteps_iff.mpr ⟨hL₂_swap, by
      have hpB := (isMonotoneSwapSteps_iff.mp hmono_AB.2.1).2
      rw [hmap₂ L₂ hL₂_swap, List.pairwise_map] at hpB; exact hpB.imp fun h ↦ by omega⟩
    exact ⟨(⟨L₁, by omega, hmono₁, hprod₁⟩, ⟨L₂, by omega, hmono₂, hprod₂⟩), Subtype.ext hAB'⟩

/-- Product of disjoint contiguous increasing cycles on `Fin d` starting at offset `a` with block
lengths `p : List ℕ` (`a + p.sum ≤ d`). -/
def contiguousBlockCycles {d : ℕ} : ∀ (a : ℕ) (p : List ℕ), a + p.sum ≤ d → Equiv.Perm (Fin d)
  | _, [], _ => 1
  | a, m :: p, h =>
    contiguousCycle' a m (by simp at h; omega) *
      contiguousBlockCycles (a + m) p (by simp at h; omega)

@[simp, grind =]
theorem contiguousBlockCycles_nil {d : ℕ} (a : ℕ) (h : a + ([] : List ℕ).sum ≤ d) :
    contiguousBlockCycles a [] h = 1 := (rfl)

@[simp, grind =]
theorem contiguousBlockCycles_cons {d : ℕ} (a m : ℕ) (p : List ℕ) (h : a + (m :: p).sum ≤ d) :
    contiguousBlockCycles a (m :: p) h = contiguousCycle' a m (by simp at h; omega) *
      contiguousBlockCycles (a + m) p (by simp at h; omega) := (rfl)

private lemma contiguousCycle_congr {d : ℕ} (a len : ℕ) (h₁ h₂ : a + len ≤ d) :
    contiguousCycle' a len h₁ = contiguousCycle' a len h₂ := rfl

private lemma contiguousBlockCycles_congr {d : ℕ} (a : ℕ) (p : List ℕ) (h₁ h₂ : a + p.sum ≤ d) :
    contiguousBlockCycles a p h₁ = contiguousBlockCycles a p h₂ := rfl

private lemma contiguousBlockCycles_natAdd {m n : ℕ} :
    ∀ (p : List ℕ) (a : ℕ) (hp : a + p.sum ≤ n),
      contiguousBlockCycles (d := m + n) (m + a) p (by omega) =
        finSumPerm (1 : Equiv.Perm (Fin m)) (contiguousBlockCycles (d := n) a p hp)
  | [], _, _ => by simp
  | k :: p, a, hp => by
    have hk_le : a + k ≤ n := by simp at hp; omega
    have hp_le : a + k + p.sum ≤ n := by simp at hp; omega
    have hshift : ∀ h', contiguousBlockCycles (d := m + n) (m + a + k) p h' =
        contiguousBlockCycles (d := m + n) (m + (a + k)) p (by omega) := fun _ ↦ by
      have : m + a + k = m + (a + k) := by omega
      grind [contiguousBlockCycles_congr]
    rw [contiguousBlockCycles_cons, contiguousBlockCycles_cons, hshift,
      contiguousBlockCycles_natAdd p (a + k) hp_le]
    have hcc : contiguousCycle' (d := m + n) (m + a) k (by omega) =
        finSumPerm (1 : Equiv.Perm (Fin m)) (contiguousCycle' (d := n) a k hk_le) :=
      Equiv.ext <| Fin.addCases
        (fun _ ↦ by
          rw [finSumPerm_apply_castAdd, Equiv.Perm.one_apply, contiguousCycle_apply_of_notMem]
          simp; omega)
        (fun _ ↦ by
          rw [finSumPerm_apply_natAdd]; ext
          simp only [Fin.val_natAdd, val_contiguousCycle]; split_ifs <;> omega)
    rw [contiguousCycle_congr (m + a) k _ (by omega : m + a + k ≤ m + n), hcc, finSumPerm_mul,
      one_mul]

private lemma contiguousBlockCycles_cons_eq_finSumPerm {m : ℕ} (p : List ℕ) :
    contiguousBlockCycles (d := m + p.sum) 0 (m :: p) (by simp) =
      finSumPerm (finRotate m) (contiguousBlockCycles (d := p.sum) 0 p (by omega)) := by
  rw [contiguousBlockCycles_cons]
  have h1 : contiguousCycle' (d := m + p.sum) 0 m (by omega) =
      finSumPerm (finRotate m) (1 : Equiv.Perm (Fin p.sum)) :=
    Equiv.ext <| Fin.addCases
      (fun _ ↦ by
        rw [finSumPerm_apply_castAdd, ← contiguousCycle_zero_self m]; ext
        simp only [Fin.val_castAdd, val_contiguousCycle])
      (fun _ ↦ by
        rw [finSumPerm_apply_natAdd, Equiv.Perm.one_apply, contiguousCycle_apply_of_notMem]; simp)
  have h2 : contiguousBlockCycles (d := m + p.sum) (0 + m) p (by omega) =
      finSumPerm (1 : Equiv.Perm (Fin m)) (contiguousBlockCycles (d := p.sum) 0 p (by omega)) := by
    have := contiguousBlockCycles_natAdd (m := m) (n := p.sum) p 0 (by omega)
    have : 0 + m = m + 0 := by omega
    grind [contiguousBlockCycles_congr]
  rw [contiguousCycle_congr 0 m _ (by omega),
    contiguousBlockCycles_congr (0 + m) p _ (by omega), h1, h2, finSumPerm_mul, mul_one, one_mul]

/-- Full cycle partition of `contiguousBlockCycles 0 p _` for positive `p` (`p.sum = N`). -/
theorem parts_partition_contiguousBlockCycles {N : ℕ} (p : List ℕ) (hp : ∀ m ∈ p, 1 ≤ m)
    (hN : p.sum = N) :
    (contiguousBlockCycles (d := N) 0 p (by omega)).partition.parts = Multiset.ofList p := by
  induction p generalizing N with
  | nil => rw [List.sum_nil] at hN; subst hN; simp
  | cons m p ih =>
    have hm := hp m List.mem_cons_self
    have hp' : ∀ x ∈ p, 1 ≤ x := fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons] at hN; subst hN
    rw [contiguousBlockCycles_congr 0 (m :: p) _ (by simp),
      contiguousBlockCycles_cons_eq_finSumPerm p, parts_partition_finSumPerm,
      TauCeti.parts_partition_finRotate (by omega), ih hp' rfl]
    exact Multiset.singleton_add m (Multiset.ofList p)

/-- Orbit count of `contiguousBlockCycles 0 p _` for positive block sizes `p` summing to `N`. -/
theorem orbitCount_contiguousBlockCycles {N : ℕ} (p : List ℕ) (hp : ∀ m ∈ p, 1 ≤ m)
    (hN : p.sum = N) :
    TauCeti.orbitCount (contiguousBlockCycles (d := N) 0 p (by omega)) = p.length := by
  rw [Equiv.Perm.orbitCount_eq_card_parts_partition, parts_partition_contiguousBlockCycles p hp hN,
    Multiset.coe_card]

/-- **Multiplicativity of geodesic monotone walk counts over contiguous increasing blocks.** -/
theorem monotoneWalkCount_contiguousBlockCycles {N : ℕ} (p : List ℕ) (hp : ∀ m ∈ p, 1 ≤ m)
    (hN : p.sum = N) :
    monotoneWalkCount (N - p.length) 1 (contiguousBlockCycles (d := N) 0 p (by omega)) =
      (p.map fun m ↦ monotoneWalkCount (m - 1) 1 (finRotate m)).prod := by
  induction p generalizing N with
  | nil => rw [List.sum_nil] at hN; subst hN; simp
  | cons m p ih =>
    have hm := hp m List.mem_cons_self
    have hp' : ∀ x ∈ p, 1 ≤ x := fun x hx ↦ hp x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons] at hN; subst hN
    let σ₀ := contiguousBlockCycles (d := p.sum) 0 p (by omega)
    have horb₀ : TauCeti.orbitCount σ₀ = p.length := orbitCount_contiguousBlockCycles p hp' rfl
    have horb_m : TauCeti.orbitCount (finRotate m) = 1 := by
      rw [TauCeti.orbitCount_finRotate]; split_ifs <;> omega
    have hlen_eq : m + p.sum - (m :: p).length =
        (m + p.sum) - TauCeti.orbitCount (finSumPerm (finRotate m) σ₀) := by
      rw [orbitCount_finSumPerm, horb_m, horb₀, List.length_cons, Nat.add_comm p.length 1]
    rw [contiguousBlockCycles_congr 0 (m :: p) _ (by simp),
      contiguousBlockCycles_cons_eq_finSumPerm p, hlen_eq, monotoneWalkCount_finSumPerm, horb_m,
      horb₀, ih hp' rfl, List.map_cons, List.prod_cons]

/-- Base value `monotoneWalkCount 0 1 (finRotate 1) = 1`. -/
@[grind =]
theorem monotoneWalkCount_zero_finRotate_one : monotoneWalkCount 0 1 (finRotate 1) = 1 := by
  rw [Subsingleton.elim (finRotate 1) 1, monotoneWalkCount_zero]; simp

private lemma apply_eq_of_stanleyBianeLabel_lt {d : ℕ} {g : Equiv.Perm (Fin d)} {x : Fin d}
    (h : stanleyBianeLabel g < x.val) : g x = x := by
  by_contra hne
  have : x.val ≤ stanleyBianeLabel g := by
    rw [stanleyBianeLabel_def]; exact Finset.le_sup (f := Fin.val) (mem_supportFinset_iff.mpr hne)
  omega

private lemma prod_apply_eq_of_forall_stanleyBianeLabel_lt {d : ℕ} {x : Fin d} :
    ∀ (L : List (Equiv.Perm (Fin d))), (∀ g ∈ L, stanleyBianeLabel g < x.val) → L.prod x = x
  | [], _ => rfl
  | g :: L, hL => by
    rw [List.prod_cons, Equiv.Perm.mul_apply,
      prod_apply_eq_of_forall_stanleyBianeLabel_lt L (fun h hh ↦ hL h (List.mem_cons_of_mem _ hh)),
      apply_eq_of_stanleyBianeLabel_lt (hL g List.mem_cons_self)]

/-- **Segner convolution recurrence for `finRotate (n + 1)`:** decomposing an `n`-step monotone
walk to `finRotate (n + 1)` (`1 ≤ n`) by its last transposition `(m n)` yields the Catalan
convolution sum. -/
theorem monotoneWalkCount_finRotate_succ_rec {n : ℕ} (hn : 1 ≤ n) :
    monotoneWalkCount n 1 (finRotate (n + 1)) = ∑ m : Fin n,
      monotoneWalkCount m.val 1 (finRotate (m.val + 1)) *
        monotoneWalkCount (n - 1 - m.val) 1 (finRotate (n - m.val)) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let last : Fin (k + 2) := ⟨k + 1, by omega⟩
  let σ' : Fin (k + 1) → Equiv.Perm (Fin (k + 2)) :=
    fun m ↦ finRotate (k + 2) * Equiv.swap (⟨m.val, by omega⟩ : Fin (k + 2)) last
  let stepBij : (Σ m : Fin (k + 1),
      {w : (transpositionCayleyGraph (k + 2)).Walk 1 (σ' m) //
        w.length = k ∧ IsMonotoneCayleyWalk w}) →
      {L : List (Equiv.Perm (Fin (k + 2))) //
        L.length = k + 1 ∧ IsMonotoneSwapSteps L ∧ L.prod = finRotate (k + 2)} :=
    fun ⟨m, w⟩ ↦
      let L := monotoneCayleyWalkEquivSwapSteps k 1 (σ' m) w
      let u : Fin (k + 2) := ⟨m.val, by omega⟩
      have hul : u < last := Fin.lt_def.mpr m.isLt
      ⟨L.val ++ [Equiv.swap u last], by simp [L.property.1], isMonotoneSwapSteps_concat.mpr
        ⟨L.property.2.1, Equiv.Perm.swap_isSwap_iff.mpr hul.ne, fun g hg ↦ by
          rw [stanleyBianeLabel_swap_of_lt hul]
          have := stanleyBianeLabel_lt_of_isSwap
              ((isMonotoneSwapSteps_iff.mp L.property.2.1).1 g hg)
          dsimp [last]; omega⟩,
        by rw [List.prod_append, List.prod_singleton, show L.val.prod =
            σ' m by simpa using L.property.2.2]
           dsimp [σ', u]; rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩
  have hbij : Function.Bijective stepBij := ⟨fun ⟨m₁, w₁⟩ ⟨m₂, w₂⟩ h ↦ by
    have hL := List.append_inj (Subtype.mk.inj h)
      ((monotoneCayleyWalkEquivSwapSteps k 1 _ w₁).property.1.trans
        (monotoneCayleyWalkEquivSwapSteps k 1 _ w₂).property.1.symm)
    have hsw : Equiv.swap (⟨m₁.val, by omega⟩ : Fin (k + 2)) last =
        Equiv.swap ⟨m₂.val, by omega⟩ last := List.singleton_injective hL.2
    have hm : m₁ = m₂ := Fin.ext <| by
      simpa [Equiv.swap_apply_right] using congrArg (fun π ↦ (π last).val) hsw
    subst hm; exact Sigma.ext rfl <| heq_of_eq <|
      (monotoneCayleyWalkEquivSwapSteps k 1 _).injective (Subtype.ext hL.1),
    fun ⟨Lfull, hlen_f, hmono_f, hprod_f⟩ ↦ by
      have hne : Lfull ≠ [] := fun hc ↦ by simp [hc] at hlen_f
      let τ := Lfull.getLast hne; let L := Lfull.dropLast
      have hconcat : L ++ [τ] = Lfull := List.dropLast_append_getLast hne
      obtain ⟨hmono, hτ, hle⟩ := isMonotoneSwapSteps_concat.mp (hconcat.symm ▸ hmono_f)
      have hprod : L.prod = finRotate (k + 2) * τ := by
        obtain ⟨a, b, -, hτab⟩ := hτ
        have hp : L.prod * Equiv.swap a b = finRotate (k + 2) := by
          simpa [List.prod_append, hτab] using (congrArg List.prod hconcat).trans hprod_f
        rw [hτab, ← hp, mul_assoc, Equiv.swap_mul_self, mul_one]
      have hlab : stanleyBianeLabel τ = k + 1 := by
        have := stanleyBianeLabel_lt_of_isSwap hτ; by_contra hcon
        have hlt_n : stanleyBianeLabel τ < last.val := by dsimp [last]; omega
        have hL_fix :=
          prod_apply_eq_of_forall_stanleyBianeLabel_lt L fun g hg ↦ (hle g hg).trans_lt hlt_n
        have happ := congrArg (fun π ↦ π last) hprod
        rw [hL_fix, Equiv.Perm.mul_apply, apply_eq_of_stanleyBianeLabel_lt hlt_n] at happ
        have hrot_zero : (finRotate (k + 2) last).val = 0 := by dsimp [last]; rw [finRotate_last']
        rw [← happ] at hrot_zero; dsimp [last] at hrot_zero; omega
      obtain ⟨⟨u, v⟩, ⟨huv, hτv, hv⟩, -⟩ := existsUnique_lt_swap_eq_of_isSwap hτ
      dsimp only at huv hτv hv
      have hv_last : v = last := Fin.ext (hv.trans hlab)
      have hu_lt : u.val < k + 1 := by rw [hv_last] at huv; exact Fin.lt_def.mp huv
      let m : Fin (k + 1) := ⟨u.val, hu_lt⟩
      have hτ_eq : τ = Equiv.swap ⟨m.val, by omega⟩ last :=
        hτv.trans (congrArg₂ Equiv.swap rfl hv_last)
      let w := (monotoneCayleyWalkEquivSwapSteps k 1 (σ' m)).symm
        ⟨L, by simp [L, hlen_f], hmono, by rw [one_mul, hprod, hτ_eq]⟩
      refine ⟨⟨m, w⟩, Subtype.ext ?_⟩
      have hwL : (monotoneCayleyWalkEquivSwapSteps k 1 (σ' m) w).val = L :=
        congrArg Subtype.val ((monotoneCayleyWalkEquivSwapSteps k 1 (σ' m)).apply_symm_apply _)
      dsimp [stepBij]; rw [hwL, ← hτ_eq, hconcat]⟩
  rw [monotoneWalkCount_one_eq_natCard_swapSteps, ← Nat.card_congr (Equiv.ofBijective stepBij hbij),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← monotoneWalkCount_eq_card_walk]
  have hm_lt : m.val < k + 1 := m.isLt
  have hsum2 : [m.val + 1, k + 1 - m.val].sum = k + 2 := by
    rw [List.sum_cons, List.sum_cons, List.sum_nil]; omega
  have hcut : σ' m = contiguousBlockCycles (d := k + 2) 0 [m.val + 1, k + 1 - m.val]
      (by rw [hsum2]; omega) := by
    dsimp [σ', last]; rw [finRotate_mul_swap_last hm_lt]
    rw [contiguousBlockCycles_cons, contiguousBlockCycles_cons, contiguousBlockCycles_nil, mul_one]
    have : 0 + (m.val + 1) = m.val + 1 := Nat.zero_add _
    exact congrArg₂ (· * ·) (contiguousCycle_congr _ _ _ _) (by grind [contiguousCycle_congr])
  have hp_pos : ∀ x ∈ [m.val + 1, k + 1 - m.val], 1 ≤ x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have hmb := monotoneWalkCount_contiguousBlockCycles (N := k + 2) [m.val + 1, k + 1 - m.val]
    hp_pos hsum2
  change monotoneWalkCount k 1 _ = _ at hmb; rw [hcut, hmb]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Nat.add_sub_cancel]
  rw [show k + 1 - m.val - 1 = k - m.val by omega]

/-- **Single-cycle Catalan theorem:** there are `catalan n` minimal-length (`n`-step)
Stanley--Biane monotone walks from `1` to `finRotate (n + 1)`. -/
theorem monotoneWalkCount_finRotate_eq_catalan (n : ℕ) :
    monotoneWalkCount n 1 (finRotate (n + 1)) = catalan n := by
  induction n using Nat.caseStrongRecOn with
  | zero => rw [Nat.zero_add, monotoneWalkCount_zero_finRotate_one, catalan_zero]
  | ind k ih =>
    rw [monotoneWalkCount_finRotate_succ_rec (by omega), catalan_succ]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show k + 1 - 1 - m.val = k - m.val by omega,
      show k + 1 - m.val = (k - m.val) + 1 by omega,
      ih m.val (Nat.le_of_lt_succ m.isLt), ih (k - m.val) (Nat.sub_le k m.val)]

end Equiv.Perm

namespace Nat.Partition

/-- **Stanley--Biane--Matsumoto--Novak Catalan leading coefficient:** for every `d : ℕ` and
`α : d.Partition`, $m_0(\alpha) = \prod_{p \in \alpha} \mathrm{Cat}_{p - 1}$. -/
theorem monotoneWalkGenusCount_zero {d : ℕ} (α : d.Partition) :
    α.monotoneWalkGenusCount 0 = (α.parts.map fun p ↦ catalan (p - 1)).prod := by
  let L := α.parts.sort (· ≥ ·)
  have hL_coe : Multiset.ofList L = α.parts := Multiset.sort_eq α.parts (· ≥ ·)
  have hL_pos : ∀ m ∈ L, 1 ≤ m := fun m hm ↦ α.parts_pos ((Multiset.mem_sort (· ≥ ·)).mp hm)
  have hL_sum : L.sum = d := by rw [← Multiset.sum_coe, hL_coe, α.parts_sum]
  have hL_len : L.length = α.parts.card := Multiset.length_sort (· ≥ ·)
  let σ := Equiv.Perm.contiguousBlockCycles (d := d) 0 L (by omega)
  have hσ := (Equiv.Perm.parts_partition_contiguousBlockCycles L hL_pos hL_sum).trans hL_coe
  rw [monotoneWalkGenusCount_def, mul_zero, add_zero, monotoneWalkCount_eq_of_parts_eq hσ,
    ← hL_len, Equiv.Perm.monotoneWalkCount_contiguousBlockCycles L hL_pos hL_sum, ← hL_coe]
  change (L.map fun m ↦ Equiv.Perm.monotoneWalkCount (m - 1) 1 (finRotate m)).prod =
    (L.map fun p ↦ catalan (p - 1)).prod
  congr 1; refine List.map_congr_left fun m hm ↦ ?_
  have hm1 : 1 ≤ m := hL_pos m hm
  conv_lhs => rw [show m = (m - 1) + 1 by omega, Nat.add_sub_cancel]
  exact Equiv.Perm.monotoneWalkCount_finRotate_eq_catalan (m - 1)

/-- Geodesic-distance walk count `α.monotoneWalkCount (d - α.parts.card)` as a Catalan product. -/
theorem monotoneWalkCount_sub_card_parts {d : ℕ} (α : d.Partition) :
    α.monotoneWalkCount (d - α.parts.card) = (α.parts.map fun p ↦ catalan (p - 1)).prod := by
  simpa [monotoneWalkGenusCount_def] using α.monotoneWalkGenusCount_zero

private lemma prod_parts_map_eq_prod_fin_sort {M : Type*} [CommMonoid M] {d : ℕ}
    (α : d.Partition) (f : ℕ → M) (r : ℕ → ℕ → Prop) [DecidableRel r] [IsTrans ℕ r]
    [Std.Antisymm r] [Std.Total r] :
    (α.parts.map f).prod = ∏ i : Fin α.parts.card, f ((α.parts.sort r).getD i.val 0) := by
  let L := α.parts.sort r
  have hcoe : Multiset.ofList L = α.parts := Multiset.sort_eq α.parts r
  have hlen : L.length = α.parts.card := Multiset.length_sort r
  have hofFn : (List.ofFn fun i : Fin α.parts.card ↦ f (L.getD i.val 0)) = L.map f :=
    List.ext_getElem (by simp [hlen]) fun i _ hi ↦ by
      have hi' : i < L.length := by simpa using hi
      simp [hi']
  conv_lhs => rw [← hcoe]
  change (L.map f).prod = _; rw [← hofFn, List.prod_ofFn]

/-- Indexed `Fin α.parts.card` Catalan product formula for `α.monotoneWalkGenusCount 0`. -/
theorem monotoneWalkGenusCount_zero_eq_prod_fin {d : ℕ} (α : d.Partition)
    (r : ℕ → ℕ → Prop := by exact (· ≥ ·)) [DecidableRel r] [IsTrans ℕ r] [Std.Antisymm r]
    [Std.Total r] : α.monotoneWalkGenusCount 0 =
      ∏ i : Fin α.parts.card, catalan ((α.parts.sort r).getD i.val 0 - 1) :=
  α.monotoneWalkGenusCount_zero.trans
    (prod_parts_map_eq_prod_fin_sort α (fun p ↦ catalan (p - 1)) r)

/-- Every partition `α : d.Partition` satisfies `1 ≤ α.monotoneWalkGenusCount 0`. -/
theorem one_le_monotoneWalkGenusCount_zero {d : ℕ} (α : d.Partition) :
    1 ≤ α.monotoneWalkGenusCount 0 := by
  rw [monotoneWalkGenusCount_zero]; refine Nat.one_le_iff_ne_zero.mpr fun hzero ↦ ?_
  obtain ⟨p, _, hp⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hzero)
  exact (catalan_pos (p - 1)).ne' hp

/-- Strict positivity `0 < α.monotoneWalkGenusCount 0` for every `α : d.Partition`. -/
theorem monotoneWalkGenusCount_zero_pos {d : ℕ} (α : d.Partition) :
    0 < α.monotoneWalkGenusCount 0 :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one α.one_le_monotoneWalkGenusCount_zero

/-! ### Small-$x$ positivity, nonvanishing, and asymptotic ratio limits -/

/-- **Uniform lower bound:** `1 ≤ α.monotoneWalkGenusSeries x` on `|x| * (d - 1) < 1`. -/
theorem one_le_monotoneWalkGenusSeries {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) : 1 ≤ α.monotoneWalkGenusSeries x := by
  rw [monotoneWalkGenusSeries_def]; have hsum := α.summable_monotoneWalkGenusCount_mul_pow hx
  have h0 : (1 : ℝ) ≤ (α.monotoneWalkGenusCount 0 : ℝ) * x ^ (2 * 0) := by
    rw [mul_zero, pow_zero, mul_one]; exact_mod_cast α.one_le_monotoneWalkGenusCount_zero
  exact h0.trans (hsum.le_tsum 0 fun _ _ ↦
    mul_nonneg (Nat.cast_nonneg _) (by rw [pow_mul]; positivity))

/-- Strict positivity `0 < α.monotoneWalkGenusSeries x` on `|x| * (d - 1) < 1`. -/
theorem monotoneWalkGenusSeries_pos {d : ℕ} (α : d.Partition) {x : ℝ}
    (hx : |x| * ((d : ℝ) - 1) < 1) : 0 < α.monotoneWalkGenusSeries x :=
  lt_of_lt_of_le zero_lt_one (α.one_le_monotoneWalkGenusSeries hx)

/-- **Small-$x$ nonvanishing:** `α.monotoneWalkSeries x ≠ 0` for `x ≠ 0` and `|x| * (d - 1) < 1`. -/
theorem monotoneWalkSeries_ne_zero {d : ℕ} (α : d.Partition) {x : ℝ} (hx0 : x ≠ 0)
    (hx : |x| * ((d : ℝ) - 1) < 1) : α.monotoneWalkSeries x ≠ 0 := by
  rw [α.monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries hx]
  exact mul_ne_zero (pow_ne_zero _ hx0) (α.monotoneWalkGenusSeries_pos hx).ne'

private lemma eventually_ne_zero_and_mem_domain (d : ℕ) :
    ∀ᶠ x : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ, x ≠ 0 ∧ |x| * ((d : ℝ) - 1) < 1 := by
  have hnhds : {x : ℝ | |x| * ((d : ℝ) - 1) < 1} ∈ nhds (0 : ℝ) :=
    (isOpen_Iio.preimage (continuous_abs.mul continuous_const)).mem_nhds (by simp)
  exact eventually_nhdsWithin_iff.mpr
    (Filter.mem_of_superset hnhds fun _ hx hx0 ↦ ⟨Set.mem_compl_singleton_iff.mp hx0, hx⟩)

private lemma tendsto_monotoneWalkGenusSeries_div_zero {d : ℕ} (α β : d.Partition) :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkGenusSeries x / α.monotoneWalkGenusSeries x)
      (nhds 0) (nhds ((β.monotoneWalkGenusCount 0 : ℝ) / (α.monotoneWalkGenusCount 0 : ℝ))) := by
  have hβ := (β.continuousAt_monotoneWalkGenusSeries (x := 0) (by simp)).tendsto
  have hα := (α.continuousAt_monotoneWalkGenusSeries (x := 0) (by simp)).tendsto
  rw [monotoneWalkGenusSeries_zero] at hβ hα
  exact hβ.div hα (Nat.cast_ne_zero.mpr α.monotoneWalkGenusCount_zero_pos.ne')

/-- **Small-$x$ vanishing ratio limit (`β.parts.card < α.parts.card`)** on `nhdsWithin 0 {0}ᶜ`. -/
theorem tendsto_monotoneWalkSeries_div_eq_zero {d : ℕ} {α β : d.Partition}
    (h : β.parts.card < α.parts.card) :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  have hα_le : α.parts.card ≤ d := α.card_parts_le; set k := α.parts.card - β.parts.card
  have hexp : d - β.parts.card = (d - α.parts.card) + k := by omega
  have hpow0 : Filter.Tendsto (fun x : ℝ ↦ x ^ k) (nhds 0) (nhds 0) := by
    simpa [zero_pow (show k ≠ 0 by omega)] using
      (continuous_pow k).continuousAt (x := (0 : ℝ)).tendsto
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ x ^ k * (β.monotoneWalkGenusSeries x / α.monotoneWalkGenusSeries x))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (hpow0.mul (tendsto_monotoneWalkGenusSeries_div_zero α β))
  refine hlim.congr' ?_; filter_upwards [eventually_ne_zero_and_mem_domain d] with x ⟨hx0, hx⟩
  rw [β.monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries hx,
    α.monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries hx, hexp, pow_add, mul_assoc,
    mul_div_mul_left _ _ (pow_ne_zero _ hx0), mul_div_assoc]

/-- Right-hand `(0, ∞)` vanishing ratio limit when `β.parts.card < α.parts.card`. -/
theorem tendsto_monotoneWalkSeries_div_Ioi_eq_zero {d : ℕ} {α β : d.Partition}
    (h : β.parts.card < α.parts.card) :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
  (tendsto_monotoneWalkSeries_div_eq_zero h).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))

/-- **Small-$x$ Catalan ratio limit (`α.parts.card = β.parts.card`)** on `nhdsWithin 0 {0}ᶜ`. -/
theorem tendsto_monotoneWalkSeries_div_eq_div {d : ℕ} {α β : d.Partition}
    (h : α.parts.card = β.parts.card) :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (((β.parts.map fun p ↦ catalan (p - 1)).prod : ℝ) /
        ((α.parts.map fun p ↦ catalan (p - 1)).prod : ℝ))) := by
  rw [← β.monotoneWalkGenusCount_zero, ← α.monotoneWalkGenusCount_zero]
  refine (tendsto_nhdsWithin_of_tendsto_nhds
    (tendsto_monotoneWalkGenusSeries_div_zero α β)).congr' ?_
  filter_upwards [eventually_ne_zero_and_mem_domain d] with x ⟨hx0, hx⟩
  rw [β.monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries hx,
    α.monotoneWalkSeries_eq_pow_mul_monotoneWalkGenusSeries hx, ← h,
    mul_div_mul_left _ _ (pow_ne_zero _ hx0)]

/-- Right-hand `(0, ∞)` Catalan ratio limit when `α.parts.card = β.parts.card`. -/
theorem tendsto_monotoneWalkSeries_div_Ioi_eq_div {d : ℕ} {α β : d.Partition}
    (h : α.parts.card = β.parts.card) :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (((β.parts.map fun p ↦ catalan (p - 1)).prod : ℝ) /
        ((α.parts.map fun p ↦ catalan (p - 1)).prod : ℝ))) :=
  (tendsto_monotoneWalkSeries_div_eq_div h).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))

/-- Indexed `Fin α.parts.card` product-of-ratios limit on `nhdsWithin 0 {0}ᶜ`. -/
theorem tendsto_monotoneWalkSeries_div_eq_prod_fin {d : ℕ} {α β : d.Partition}
    (h : α.parts.card = β.parts.card) (r : ℕ → ℕ → Prop := by exact (· ≥ ·)) [DecidableRel r]
    [IsTrans ℕ r] [Std.Antisymm r] [Std.Total r] :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (∏ i : Fin α.parts.card,
        (catalan ((β.parts.sort r).getD i.val 0 - 1) : ℝ) /
          (catalan ((α.parts.sort r).getD i.val 0 - 1) : ℝ))) := by
  have heq : (((β.parts.map fun p ↦ catalan (p - 1)).prod : ℝ) /
      ((α.parts.map fun p ↦ catalan (p - 1)).prod : ℝ)) = ∏ i : Fin α.parts.card,
        (catalan ((β.parts.sort r).getD i.val 0 - 1) : ℝ) /
          (catalan ((α.parts.sort r).getD i.val 0 - 1) : ℝ) := by
    rw [Finset.prod_div_distrib, prod_parts_map_eq_prod_fin_sort α _ r,
      prod_parts_map_eq_prod_fin_sort β _ r, Nat.cast_prod, Nat.cast_prod]
    exact congrArg₂ (· / ·) (Fintype.prod_equiv (finCongr h.symm) _ _ fun _ ↦ rfl) rfl
  rw [← heq]; exact tendsto_monotoneWalkSeries_div_eq_div h

/-- Right-hand `(0, ∞)` indexed `Fin α.parts.card` product-of-ratios limit. -/
theorem tendsto_monotoneWalkSeries_div_Ioi_eq_prod_fin {d : ℕ} {α β : d.Partition}
    (h : α.parts.card = β.parts.card) (r : ℕ → ℕ → Prop := by exact (· ≥ ·)) [DecidableRel r]
    [IsTrans ℕ r] [Std.Antisymm r] [Std.Total r] :
    Filter.Tendsto (fun x : ℝ ↦ β.monotoneWalkSeries x / α.monotoneWalkSeries x)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (∏ i : Fin α.parts.card,
        (catalan ((β.parts.sort r).getD i.val 0 - 1) : ℝ) /
          (catalan ((α.parts.sort r).getD i.val 0 - 1) : ℝ))) :=
  (tendsto_monotoneWalkSeries_div_eq_prod_fin h r).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ Set.mem_compl_singleton_iff.mpr (ne_of_gt hx))

end Nat.Partition
