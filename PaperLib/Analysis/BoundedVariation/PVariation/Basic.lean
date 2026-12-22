module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Wiener $p$-Variation: Definitions and Structural API

Wiener's extended $p$-variation `ePVariationOn`, the finiteness predicate `HasFinitePVariationOn`,
and the real $p$-variation seminorm `pVariationSeminorm` for maps from a linearly ordered domain
into extended pseudometric and pseudometric spaces, together with their fundamental structural
properties.

## Main declarations

- `ePVariationOn`, `HasFinitePVariationOn`, `pVariationSeminorm`: Wiener's extended $p$-variation in
  `ℝ≥0∞`, finiteness predicate, and real seminorm `V_p(f, s)^{1/p}`, agreeing at `p = 1` with
  `eVariationOn` and `BoundedVariationOn`.
- `ePVariationOn_le_iff`, `pVariationSeminorm_le_iff`, `ePVariationOn_eq_strictMonoOn`:
  finite-chain upper-bound characterizations and strictly monotone chain reduction.
- `ePVariationOn_le_liminf_of_tendsto`, `ePVariationOn_le_of_tendsto`: pointwise lower
  semicontinuity.
- `ePVariationOn.comp_eq_of_monotoneOn`, `ePVariationOn.comp_eq_of_antitoneOn`,
  `pVariationSeminorm_comp_eq_of_monotoneOn`, `pVariationSeminorm_comp_eq_of_antitoneOn`:
  monotone and antitone reparametrization invariance.
- `ePVariationOn.add_le_union`, `ePVariationOn_Icc_add_Icc_le`,
  `pVariationSeminorm_rpow_Icc_add_Icc_le`: ordered-union and adjacent-interval superadditivity.

## References

* Michał Boczek, Ondrej Hutník, Marek Kaluszka, *Choquet-Sugeno-like operator based on relation
  and conditional aggregation operators*, arXiv:2102.00064 (2021) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set
open scoped ENNReal Topology

/-! ### Foundational definitions and structural API -/

private lemma sum_edist_rpow_eq_ofReal {γ E : Type*} [PseudoMetricSpace E] {p : ℝ} (hp : 0 ≤ p)
    (f : γ → E) (n : ℕ) (u : ℕ → γ) :
    (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p) =
      ENNReal.ofReal (∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ^ p) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg dist_nonneg p]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hp]

section Structure
variable {α β : Type*} [LinearOrder α] [LinearOrder β]
variable {M : Type*} [PseudoEMetricSpace M] {E : Type*} [PseudoMetricSpace E]
/-- Wiener's extended $p$-variation of `f : α → M` on `s : Set α`, defined in `ℝ≥0∞` as the
supremum of `∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p` over monotone `u` in `s`. -/
noncomputable def ePVariationOn (p : ℝ) (f : α → M) (s : Set α) : ℝ≥0∞ :=
  ⨆ q : ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s },
    ∑ i ∈ Finset.range q.1, edist (f (q.2.val (i + 1))) (f (q.2.val i)) ^ p

/-- Explicit unfolding of `ePVariationOn`. -/
theorem ePVariationOn_def (p : ℝ) (f : α → M) (s : Set α) :
    ePVariationOn p f s = ⨆ q : ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ s },
      ∑ i ∈ Finset.range q.1, edist (f (q.2.val (i + 1))) (f (q.2.val i)) ^ p := by rfl

/-- A function `f : α → M` has finite $p$-variation on `s : Set α` if `ePVariationOn p f s ≠ ⊤`. -/
def HasFinitePVariationOn (p : ℝ) (f : α → M) (s : Set α) : Prop := ePVariationOn p f s ≠ ⊤

/-- Characterization of `HasFinitePVariationOn` as `ePVariationOn p f s ≠ ⊤`. -/
@[simp, grind =] theorem hasFinitePVariationOn_iff {p : ℝ} {f : α → M} {s : Set α} :
    HasFinitePVariationOn p f s ↔ ePVariationOn p f s ≠ ⊤ := Iff.rfl

/-- Characterization of `HasFinitePVariationOn` as `ePVariationOn p f s < ⊤`. -/
theorem hasFinitePVariationOn_iff_lt_top {p : ℝ} {f : α → M} {s : Set α} :
    HasFinitePVariationOn p f s ↔ ePVariationOn p f s < ⊤ := lt_top_iff_ne_top.symm

/-- If `f` has finite $p$-variation on `s`, then `ePVariationOn p f s < ⊤`. -/
theorem HasFinitePVariationOn.lt_top {p : ℝ} {f : α → M} {s : Set α}
    (hf : HasFinitePVariationOn p f s) : ePVariationOn p f s < ⊤ := lt_top_iff_ne_top.mpr hf

/-- The real $p$-variation seminorm `(ePVariationOn p f s).toReal ^ (1 / p)` of `f` on `s`. -/
noncomputable def pVariationSeminorm (p : ℝ) (f : α → M) (s : Set α) : ℝ :=
  (ePVariationOn p f s).toReal ^ (1 / p)

/-- Explicit unfolding of `pVariationSeminorm`. -/
theorem pVariationSeminorm_def (p : ℝ) (f : α → M) (s : Set α) :
    pVariationSeminorm p f s = (ePVariationOn p f s).toReal ^ (1 / p) := by rfl

/-- `pVariationSeminorm` is nonnegative for all `p : ℝ`, `f`, and `s`. -/
theorem pVariationSeminorm_nonneg (p : ℝ) (f : α → M) (s : Set α) :
    0 ≤ pVariationSeminorm p f s := Real.rpow_nonneg ENNReal.toReal_nonneg _

/-- At `p = 1`, `ePVariationOn` coincides with `eVariationOn`. -/
@[simp, grind =] theorem ePVariationOn_one (f : α → M) (s : Set α) :
    ePVariationOn 1 f s = eVariationOn f s := by simp [ePVariationOn_def, eVariationOn]

/-- At `p = 1`, `HasFinitePVariationOn` coincides with `BoundedVariationOn`. -/
theorem hasFinitePVariationOn_one_iff (f : α → M) (s : Set α) :
    HasFinitePVariationOn 1 f s ↔ BoundedVariationOn f s := by simp [BoundedVariationOn]

/-- At `p = 1`, `pVariationSeminorm` equals `(eVariationOn f s).toReal`. -/
@[simp, grind =] theorem pVariationSeminorm_one (f : α → M) (s : Set α) :
    pVariationSeminorm 1 f s = (eVariationOn f s).toReal := by simp [pVariationSeminorm_def]

/-- For `0 < p`, `pVariationSeminorm p f s ^ p = (ePVariationOn p f s).toReal`. -/
theorem pVariationSeminorm_rpow {p : ℝ} (hp : 0 < p) (f : α → M) (s : Set α) :
    pVariationSeminorm p f s ^ p = (ePVariationOn p f s).toReal := by
  rw [pVariationSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
    Real.rpow_one]

/-- For `0 < p` and finite $p$-variation, `ofReal (pVariationSeminorm p f s)` is `V_p ^ (1 / p)`. -/
theorem ofReal_pVariationSeminorm {p : ℝ} (hp : 0 < p) {f : α → M} {s : Set α}
    (hf : HasFinitePVariationOn p f s) :
    ENNReal.ofReal (pVariationSeminorm p f s) = ePVariationOn p f s ^ (1 / p) := by
  rw [pVariationSeminorm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.ofReal_toReal hf]

/-- For `0 < p` and finite $p$-variation, `ofReal (pVariationSeminorm ^ p)` recovers `V_p`. -/
theorem ofReal_pVariationSeminorm_rpow {p : ℝ} (hp : 0 < p) {f : α → M} {s : Set α}
    (hf : HasFinitePVariationOn p f s) :
    ENNReal.ofReal (pVariationSeminorm p f s ^ p) = ePVariationOn p f s := by
  rw [pVariationSeminorm_rpow hp, ENNReal.ofReal_toReal hf]

namespace ePVariationOn
/-- Any monotone sequence `u : ℕ → α` in `s` bounds `ePVariationOn p f s` from below. -/
theorem sum_le {p : ℝ} {f : α → M} {s : Set α} {n : ℕ} {u : ℕ → α}
    (hu : Monotone u) (hus : ∀ i, u i ∈ s) :
    (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p) ≤ ePVariationOn p f s :=
  le_iSup_of_le ⟨n, u, hu, hus⟩ le_rfl

/-- Monotone chain lower bound over `Finset.Ico m n` for `u` monotone on `Set.Icc m n`. -/
theorem sum_le_of_monotoneOn_Icc {p : ℝ} {f : α → M} {s : Set α} {m n : ℕ} {u : ℕ → α}
    (hu : MonotoneOn u (Icc m n)) (hus : ∀ i ∈ Icc m n, u i ∈ s) :
    (∑ i ∈ Finset.Ico m n, edist (f (u (i + 1))) (f (u i)) ^ p) ≤ ePVariationOn p f s := by
  rcases le_total n m with hnm | hmn
  · simp [Finset.Ico_eq_empty_of_le hnm]
  let π := projIcc m n hmn
  let v i := u (π i)
  calc ∑ i ∈ Finset.Ico m n, edist (f (u (i + 1))) (f (u i)) ^ p
      = ∑ i ∈ Finset.Ico m n, edist (f (v (i + 1))) (f (v i)) ^ p :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          simp only [v, π, projIcc_of_mem hmn ⟨hi.1, hi.2.le⟩,
            projIcc_of_mem hmn ⟨hi.1.trans i.le_succ, hi.2⟩]
    _ ≤ ∑ i ∈ Finset.range n, edist (f (v (i + 1))) (f (v i)) ^ p :=
        Finset.sum_mono_set _ (Nat.Iio_eq_range n ▸ Finset.Ico_subset_Iio_self)
    _ ≤ ePVariationOn p f s :=
        sum_le (fun _ _ h ↦ hu (π _).property (π _).property (monotone_projIcc hmn h)) fun _ ↦
          hus _ (π _).property

/-- Monotone chain lower bound over `Finset.range n` for `u` monotone on `Set.Iic n`. -/
theorem sum_le_of_monotoneOn_Iic {p : ℝ} {f : α → M} {s : Set α} {n : ℕ} {u : ℕ → α}
    (hu : MonotoneOn u (Iic n)) (hus : ∀ i ≤ n, u i ∈ s) :
    (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p) ≤ ePVariationOn p f s := by
  simpa using sum_le_of_monotoneOn_Icc (m := 0) (hu.mono Icc_subset_Iic_self) fun i hi ↦ hus i hi.2
end ePVariationOn

/-- Upper-bound characterization of `ePVariationOn p f s ≤ B` via finite monotone chains in `s`. -/
theorem ePVariationOn_le_iff {p : ℝ} {f : α → M} {s : Set α} {B : ℝ≥0∞} :
    ePVariationOn p f s ≤ B ↔ ∀ (n : ℕ) (u : ℕ → α), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ s) →
      ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p ≤ B :=
  ⟨fun h _ _ hu hus ↦ (ePVariationOn.sum_le_of_monotoneOn_Iic hu hus).trans h, fun h ↦ by
    rw [ePVariationOn_def]
    exact iSup_le fun ⟨n, u, hu, hus⟩ ↦ h n u (hu.monotoneOn _) fun i _ ↦ hus i⟩

/-- For `0 < p` and finite $p$-variation, monotone chain sums are bounded by the $p$-th power. -/
theorem HasFinitePVariationOn.sum_dist_rpow_le {p : ℝ} {f : α → E} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hp : 0 < p) {n : ℕ} {u : ℕ → α}
    (hu : MonotoneOn u (Iic n)) (hus : ∀ i ≤ n, u i ∈ s) :
    ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ^ p ≤ pVariationSeminorm p f s ^ p := by
  rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (pVariationSeminorm_nonneg p f s) p),
    ofReal_pVariationSeminorm_rpow hp hf, ← sum_edist_rpow_eq_ofReal hp.le]
  exact ePVariationOn.sum_le_of_monotoneOn_Iic hu hus

/-- Uniformly bounded real $p$-variation sums (`0 < p`) imply `HasFinitePVariationOn p f s`. -/
theorem hasFinitePVariationOn_of_sum_dist_rpow_le {p : ℝ} (hp : 0 < p) {f : α → E} {s : Set α}
    {C : ℝ} (hC : ∀ (n : ℕ) (u : ℕ → α), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ s) →
      ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ^ p ≤ C) :
    HasFinitePVariationOn p f s :=
  ne_top_of_le_ne_top (b := ENNReal.ofReal C) ENNReal.ofReal_ne_top <|
    ePVariationOn_le_iff.mpr fun n u hu hus ↦
      sum_edist_rpow_eq_ofReal hp.le f n u ▸ ENNReal.ofReal_le_ofReal (hC n u hu hus)

/-- Uniform bound `B ^ p` (`0 < p`, `0 ≤ B`) on monotone chains gives `pVariationSeminorm ≤ B`. -/
theorem pVariationSeminorm_le_of_sum_dist_rpow_le {p : ℝ} (hp : 0 < p) {f : α → E} {s : Set α}
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ (n : ℕ) (u : ℕ → α), MonotoneOn u (Iic n) → (∀ i ≤ n, u i ∈ s) →
      ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ^ p ≤ B ^ p) :
    pVariationSeminorm p f s ≤ B := by
  have hle : ePVariationOn p f s ≤ ENNReal.ofReal (B ^ p) :=
    ePVariationOn_le_iff.mpr fun n u hu hus ↦
      sum_edist_rpow_eq_ofReal hp.le f n u ▸ ENNReal.ofReal_le_ofReal (h n u hu hus)
  have htoReal : (ePVariationOn p f s).toReal ≤ B ^ p := by
    simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg hB p)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  exact (Real.rpow_le_rpow ENNReal.toReal_nonneg htoReal (one_div_nonneg.mpr hp.le)).trans_eq
    (by rw [← Real.rpow_mul hB, mul_one_div_cancel hp.ne', Real.rpow_one])

/-- Upper-bound characterization of `pVariationSeminorm p f s ≤ B` (`0 < p`, `0 ≤ B`, finite
$p$-variation) via finite monotone chains on `Set.Iic n` in `s`. -/
theorem pVariationSeminorm_le_iff {p : ℝ} (hp : 0 < p) {f : α → E} {s : Set α}
    (hf : HasFinitePVariationOn p f s) {B : ℝ} (hB : 0 ≤ B) :
    pVariationSeminorm p f s ≤ B ↔ ∀ (n : ℕ) (u : ℕ → α), MonotoneOn u (Iic n) →
      (∀ i ≤ n, u i ∈ s) → ∑ i ∈ Finset.range n, dist (f (u (i + 1))) (f (u i)) ^ p ≤ B ^ p :=
  ⟨fun h _ _ hu hus ↦ (hf.sum_dist_rpow_le hp hu hus).trans
    (Real.rpow_le_rpow (pVariationSeminorm_nonneg p f s) h hp.le),
    pVariationSeminorm_le_of_sum_dist_rpow_le hp hB⟩

/-- Two-point lower bound: for `x, y ∈ s`, `edist (f x) (f y) ^ p ≤ ePVariationOn p f s`. -/
theorem edist_rpow_le_ePVariationOn {p : ℝ} {f : α → M} {s : Set α} {x y : α}
    (hx : x ∈ s) (hy : y ∈ s) : edist (f x) (f y) ^ p ≤ ePVariationOn p f s := by
  wlog hxy : y ≤ x generalizing x y
  · rw [edist_comm]; exact this hy hx (le_of_not_ge hxy)
  let u : ℕ → α := fun n ↦ if n = 0 then y else x
  have hu : Monotone u := monotone_nat_of_le_succ fun | 0 => hxy | (_ + 1) => le_rfl
  have hus : ∀ i, u i ∈ s := fun | 0 => hy | (_ + 1) => hx
  simpa only [Finset.sum_range_one, u, zero_add, one_ne_zero, ↓reduceIte] using
    ePVariationOn.sum_le (p := p) (f := f) (n := 1) hu hus

/-- Pointwise oscillation bound (`0 < p`): `dist (f x) (f y) ≤ pVariationSeminorm p f s` on `s`. -/
theorem HasFinitePVariationOn.dist_le_pVariationSeminorm {p : ℝ} {f : α → E} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (hp : 0 < p) {x y : α} (hx : x ∈ s) (hy : y ∈ s) :
    dist (f x) (f y) ≤ pVariationSeminorm p f s := by
  have hpow := ENNReal.rpow_le_rpow
    (edist_rpow_le_ePVariationOn (p := p) (f := f) hx hy) (one_div_nonneg.mpr hp.le)
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ← ofReal_pVariationSeminorm hp hf, edist_dist] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (pVariationSeminorm_nonneg p f s)).mp hpow

/-- For `0 < p`, `ePVariationOn p f s = 0` iff `edist (f x) (f y) = 0` for all `x, y ∈ s`. -/
theorem ePVariationOn.eq_zero_iff {p : ℝ} (hp : 0 < p) (f : α → M) {s : Set α} :
    ePVariationOn p f s = 0 ↔ ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) = 0 := by
  refine ⟨fun h x hx y hy ↦ ?_, fun h ↦ ?_⟩
  · have hle := (edist_rpow_le_ePVariationOn (p := p) (f := f) hx hy).trans_eq h
    exact (ENNReal.rpow_eq_zero_iff.mp (nonpos_iff_eq_zero.mp hle)).elim And.left
      fun h' ↦ absurd h'.2 hp.not_gt
  · rw [ePVariationOn_def, ENNReal.iSup_eq_zero]
    rintro ⟨n, u, _, hus⟩
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [h _ (hus (i + 1)) _ (hus i), ENNReal.zero_rpow_of_pos hp]

/-- Extended $p$-variation on the empty set is `0` for every exponent `p : ℝ`. -/
@[simp, grind =] theorem ePVariationOn_empty (p : ℝ) (f : α → M) : ePVariationOn p f ∅ = 0 := by
  have : IsEmpty (ℕ × { u : ℕ → α // Monotone u ∧ ∀ i, u i ∈ (∅ : Set α) }) :=
    ⟨fun q ↦ q.2.property.2 0⟩
  simp [ePVariationOn_def]

/-- Every function has finite $p$-variation on the empty set for every `p : ℝ`. -/
theorem hasFinitePVariationOn_empty (p : ℝ) (f : α → M) : HasFinitePVariationOn p f ∅ := by simp

/-- For `0 < p`, `pVariationSeminorm` on the empty set vanishes. -/
@[simp] theorem pVariationSeminorm_empty {p : ℝ} (hp : 0 < p) (f : α → M) :
    pVariationSeminorm p f ∅ = 0 := by
  rw [pVariationSeminorm_def, ePVariationOn_empty, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- For `0 < p`, the extended $p$-variation on any subsingleton set is `0`. -/
theorem ePVariationOn_subsingleton {p : ℝ} (hp : 0 < p) (f : α → M) {s : Set α}
    (hs : s.Subsingleton) : ePVariationOn p f s = 0 :=
  (ePVariationOn.eq_zero_iff hp f).mpr fun x hx y hy ↦ by rw [hs hx hy, edist_self]

/-- For `0 < p`, every function has finite $p$-variation on a subsingleton set. -/
theorem HasFinitePVariationOn.of_subsingleton {p : ℝ} (hp : 0 < p) (f : α → M) {s : Set α}
    (hs : s.Subsingleton) : HasFinitePVariationOn p f s := by
  simp [ePVariationOn_subsingleton hp f hs]

/-- For `0 < p`, `pVariationSeminorm` on any subsingleton set vanishes. -/
theorem pVariationSeminorm_subsingleton {p : ℝ} (hp : 0 < p) (f : α → M) {s : Set α}
    (hs : s.Subsingleton) : pVariationSeminorm p f s = 0 := by
  rw [pVariationSeminorm_def, ePVariationOn_subsingleton hp f hs, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- For `0 < p`, the extended $p$-variation of a constant map is `0`. -/
@[simp] theorem ePVariationOn_const {p : ℝ} (hp : 0 < p) (c : M) (s : Set α) :
    ePVariationOn p (fun _ ↦ c) s = 0 :=
  (ePVariationOn.eq_zero_iff hp _).mpr fun _ _ _ _ ↦ edist_self c

/-- For `0 < p`, a constant map has finite $p$-variation on any set. -/
theorem hasFinitePVariationOn_const {p : ℝ} (hp : 0 < p) (c : M) (s : Set α) :
    HasFinitePVariationOn p (fun _ ↦ c) s := by simp [ePVariationOn_const hp]

/-- For `0 < p`, `pVariationSeminorm` of a constant map vanishes. -/
@[simp] theorem pVariationSeminorm_const {p : ℝ} (hp : 0 < p) (c : M) (s : Set α) :
    pVariationSeminorm p (fun _ ↦ c) s = 0 := by
  rw [pVariationSeminorm_def, ePVariationOn_const hp, ENNReal.toReal_zero,
    Real.zero_rpow (one_div_ne_zero hp.ne')]

/-- Domain monotonicity of `ePVariationOn`. -/
theorem ePVariationOn.mono {p : ℝ} (f : α → M) {s t : Set α} (hst : s ⊆ t) :
    ePVariationOn p f s ≤ ePVariationOn p f t := by
  rw [ePVariationOn_def]
  exact iSup_le fun ⟨_, _, hu, hus⟩ ↦ ePVariationOn.sum_le hu fun i ↦ hst (hus i)

/-- Domain monotonicity of `HasFinitePVariationOn`. -/
theorem HasFinitePVariationOn.mono {p : ℝ} {f : α → M} {s t : Set α}
    (hf : HasFinitePVariationOn p f t) (hst : s ⊆ t) : HasFinitePVariationOn p f s :=
  ne_top_of_le_ne_top hf (ePVariationOn.mono f hst)

/-- Domain monotonicity of `pVariationSeminorm` (`0 < p`, `s ⊆ t`). -/
theorem pVariationSeminorm_mono {p : ℝ} (hp : 0 < p) {f : α → M} {s t : Set α} (hst : s ⊆ t)
    (hf : HasFinitePVariationOn p f t) :
    pVariationSeminorm p f s ≤ pVariationSeminorm p f t :=
  Real.rpow_le_rpow ENNReal.toReal_nonneg (ENNReal.toReal_mono hf (ePVariationOn.mono f hst))
    (one_div_nonneg.mpr hp.le)

/-- `ePVariationOn` depends only on the values of `f` on `s`. -/
theorem ePVariationOn.congr {p : ℝ} {f g : α → M} {s : Set α} (h : EqOn f g s) :
    ePVariationOn p f s = ePVariationOn p g s := by
  rw [ePVariationOn_def, ePVariationOn_def]
  exact iSup_congr fun q ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [h (q.2.property.2 (i + 1)), h (q.2.property.2 i)]

/-- `HasFinitePVariationOn` transfers across `EqOn` on `s`. -/
theorem HasFinitePVariationOn.congr {p : ℝ} {f g : α → M} {s : Set α}
    (hf : HasFinitePVariationOn p f s) (h : EqOn f g s) : HasFinitePVariationOn p g s := by
  rwa [hasFinitePVariationOn_iff, ← ePVariationOn.congr h]

/-- Equivalence of `HasFinitePVariationOn` for maps agreeing on `s`. -/
theorem hasFinitePVariationOn_congr {p : ℝ} {f g : α → M} {s : Set α} (h : EqOn f g s) :
    HasFinitePVariationOn p f s ↔ HasFinitePVariationOn p g s :=
  ⟨fun hf ↦ hf.congr h, fun hg ↦ hg.congr h.symm⟩

/-- `pVariationSeminorm` depends only on the values of `f` on `s`. -/
theorem pVariationSeminorm_congr {p : ℝ} {f g : α → M} {s : Set α} (h : EqOn f g s) :
    pVariationSeminorm p f s = pVariationSeminorm p g s := by
  rw [pVariationSeminorm_def, pVariationSeminorm_def, ePVariationOn.congr h]

/-- Lower semicontinuity of `ePVariationOn` in `liminf` form under pointwise convergence on `s`. -/
theorem ePVariationOn_le_liminf_of_tendsto {ι : Type*} {l : Filter ι} {p : ℝ} {F : ι → α → M}
    {f : α → M} {s : Set α} (hF : ∀ x ∈ s, Tendsto (fun j ↦ F j x) l (𝓝 (f x))) :
    ePVariationOn p f s ≤ liminf (fun j ↦ ePVariationOn p (F j) s) l := by
  rw [le_liminf_iff]
  intro v hv
  rw [ePVariationOn_def, lt_iSup_iff] at hv
  obtain ⟨⟨n, u, hu, hus⟩, hlt⟩ := hv
  have htend : Tendsto (fun j ↦ ∑ i ∈ Finset.range n, edist (F j (u (i + 1))) (F j (u i)) ^ p) l
      (𝓝 (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p)) :=
    tendsto_finsetSum _ fun i _ ↦
      ((hF (u (i + 1)) (hus (i + 1))).edist (hF (u i) (hus i))).ennrpow_const p
  exact (htend.eventually_const_lt hlt).mono fun _ hj ↦ hj.trans_le (ePVariationOn.sum_le hu hus)

/-- Lower semicontinuity of `ePVariationOn` under pointwise convergence on `s`. -/
theorem ePVariationOn_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {p : ℝ} {F : ι → α → M}
    {f : α → M} {s : Set α} {B : ℝ≥0∞} (hF : ∀ x ∈ s, Tendsto (fun j ↦ F j x) l (𝓝 (f x)))
    (hB : ∀ᶠ j in l, ePVariationOn p (F j) s ≤ B) : ePVariationOn p f s ≤ B :=
  (ePVariationOn_le_liminf_of_tendsto hF).trans (liminf_le_of_frequently_le' hB.frequently)

/-- For `0 < p`, `ePVariationOn p f s` equals the supremum over chains strictly monotone on
`Set.Iic n`. -/
theorem ePVariationOn_eq_strictMonoOn {p : ℝ} (hp : 0 < p) (f : α → M) (s : Set α) :
    ePVariationOn p f s =
      ⨆ q : (n : ℕ) × { u : ℕ → α // StrictMonoOn u (Iic n) ∧ ∀ i ∈ Iic n, u i ∈ s },
        ∑ i ∈ Finset.range q.1, edist (f (q.2.val (i + 1))) (f (q.2.val i)) ^ p := by
  apply le_antisymm
  · rw [ePVariationOn_def]
    refine iSup_le fun ⟨n, u, u_mono, u_mem⟩ ↦ ?_
    have hex : ∃ q : (n : ℕ) × { u : ℕ → α // StrictMonoOn u (Iic n) ∧ ∀ i ∈ Iic n, u i ∈ s },
        (q.2 : ℕ → α) q.1 = u n ∧
        ∑ x ∈ Finset.range n, edist (f (u (x + 1))) (f (u x)) ^ p =
          ∑ i ∈ Finset.range q.1, edist (f ((q.2 : ℕ → α) (i + 1))) (f ((q.2 : ℕ → α) i)) ^ p := by
      induction n with
      | zero => exact ⟨⟨0, ⟨u, by grind [StrictMonoOn], fun _ _ ↦ u_mem _⟩⟩, by simp⟩
      | succ n ih =>
        rcases ih with ⟨⟨m, v, v_mono, v_mem⟩, hv, h'v⟩
        simp only [Finset.sum_range_succ, Sigma.exists, Subtype.exists, mem_Iic, exists_and_left,
          exists_prop]
        rcases (u_mono (Nat.le_add_right n 1)).eq_or_lt with hn | hn
        · simp only [← hn, edist_self, ENNReal.zero_rpow_of_pos hp, add_zero]
          exact ⟨m, v, hv, ⟨v_mono, v_mem⟩, h'v⟩
        · refine ⟨m + 1, fun i ↦ if i ≤ m then v i else u (n + 1), by simp,
            by grind [StrictMonoOn], ?_⟩
          simp only [h'v, ← hv, Order.add_one_le_iff, Finset.sum_range_succ, lt_self_iff_false,
            ↓reduceIte, le_refl]
          exact congrArg (· + _) (Finset.sum_congr rfl (by grind))
    rcases hex with ⟨q, -, hq⟩
    exact hq ▸ le_iSup
      (fun r : (n : ℕ) × { u : ℕ → α // StrictMonoOn u (Iic n) ∧ ∀ i ∈ Iic n, u i ∈ s } ↦
        ∑ i ∈ Finset.range r.1, edist (f (r.2.val (i + 1))) (f (r.2.val i)) ^ p) q
  · exact iSup_le fun ⟨_, _, u_mono, u_mem⟩ ↦
      ePVariationOn.sum_le_of_monotoneOn_Iic (by grind [MonotoneOn, StrictMonoOn]) (by grind)

namespace ePVariationOn
/-- Monotone reparametrization upper bound. -/
theorem comp_le_of_monotoneOn {p : ℝ} (f : α → M) {s : Set α} {t : Set β} (φ : β → α)
    (hφ : MonotoneOn φ t) (φst : MapsTo φ t s) :
    ePVariationOn p (f ∘ φ) t ≤ ePVariationOn p f s := by
  rw [ePVariationOn_def]
  exact iSup_le fun ⟨_, u, hu, ut⟩ ↦
    sum_le (fun _ _ xy ↦ hφ (ut _) (ut _) (hu xy)) fun i ↦ φst (ut i)

/-- Monotone reparametrization invariance onto `φ '' t`. -/
theorem comp_eq_of_monotoneOn {p : ℝ} (f : α → M) {t : Set β} (φ : β → α) (hφ : MonotoneOn φ t) :
    ePVariationOn p (f ∘ φ) t = ePVariationOn p f (φ '' t) := by
  apply le_antisymm (comp_le_of_monotoneOn f φ hφ (mapsTo_image φ t))
  cases isEmpty_or_nonempty β
  · simp [Set.eq_empty_of_isEmpty]
  let ψ := φ.invFunOn t
  have ψφs : EqOn (φ ∘ ψ) id (φ '' t) := (surjOn_image φ t).rightInvOn_invFunOn
  have ψts : MapsTo ψ (φ '' t) t := (surjOn_image φ t).mapsTo_invFunOn
  have hψ : MonotoneOn ψ (φ '' t) := Function.monotoneOn_of_rightInvOn_of_mapsTo hφ ψφs ψts
  rw [← Function.comp_id f, ← congr (ψφs.comp_left : EqOn (f ∘ φ ∘ ψ) (f ∘ id) (φ '' t))]
  exact comp_le_of_monotoneOn (f ∘ φ) ψ hψ ψts

/-- Antitone reparametrization upper bound. -/
theorem comp_le_of_antitoneOn {p : ℝ} (f : α → M) {s : Set α} {t : Set β} (φ : β → α)
    (hφ : AntitoneOn φ t) (φst : MapsTo φ t s) :
    ePVariationOn p (f ∘ φ) t ≤ ePVariationOn p f s := by
  rw [ePVariationOn_def]
  refine iSup_le fun ⟨n, u, hu, ut⟩ ↦ ?_
  rw [← Finset.sum_range_reflect]
  refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans_le
    (sum_le (u := fun i ↦ φ (u (n - i)))
      (fun _ _ xy ↦ hφ (ut _) (ut _) (hu (Nat.sub_le_sub_left xy n))) fun _ ↦ φst (ut _))
  rw [Finset.mem_range] at hx; dsimp only [Function.comp_apply]; rw [edist_comm]
  exact congrArg (· ^ p) (by congr 4 <;> omega)

/-- Antitone reparametrization invariance onto `φ '' t`. -/
theorem comp_eq_of_antitoneOn {p : ℝ} (f : α → M) {t : Set β} (φ : β → α) (hφ : AntitoneOn φ t) :
    ePVariationOn p (f ∘ φ) t = ePVariationOn p f (φ '' t) := by
  apply le_antisymm (comp_le_of_antitoneOn f φ hφ (mapsTo_image φ t))
  cases isEmpty_or_nonempty β
  · simp [Set.eq_empty_of_isEmpty]
  let ψ := φ.invFunOn t
  have ψφs : EqOn (φ ∘ ψ) id (φ '' t) := (surjOn_image φ t).rightInvOn_invFunOn
  have ψts : MapsTo ψ (φ '' t) t := (surjOn_image φ t).mapsTo_invFunOn
  have hψ : AntitoneOn ψ (φ '' t) := Function.antitoneOn_of_rightInvOn_of_mapsTo hφ ψφs ψts
  rw [← Function.comp_id f, ← congr (ψφs.comp_left : EqOn (f ∘ φ ∘ ψ) (f ∘ id) (φ '' t))]
  exact comp_le_of_antitoneOn (f ∘ φ) ψ hψ ψts

/-- Superadditivity of `ePVariationOn` across ordered sets (`∀ x ∈ s, ∀ y ∈ t, x ≤ y`). -/
theorem add_le_union {p : ℝ} (f : α → M) {s t : Set α} (h : ∀ x ∈ s, ∀ y ∈ t, x ≤ y) :
    ePVariationOn p f s + ePVariationOn p f t ≤ ePVariationOn p f (s ∪ t) := by
  by_cases hs : s = ∅
  · simp [hs]
  have : Nonempty { u // Monotone u ∧ ∀ i : ℕ, u i ∈ s } :=
    eVariationOn.nonempty_monotone_mem (ne_empty_iff_nonempty.mp hs)
  by_cases ht : t = ∅
  · simp [ht]
  have : Nonempty { u // Monotone u ∧ ∀ i : ℕ, u i ∈ t } :=
    eVariationOn.nonempty_monotone_mem (ne_empty_iff_nonempty.mp ht)
  rw [ePVariationOn_def p f s, ePVariationOn_def p f t]
  refine ENNReal.iSup_add_iSup_le fun ⟨n, ⟨u, hu, us⟩⟩ ⟨m, ⟨v, hv, vt⟩⟩ ↦ ?_
  let w i := if i ≤ n then u i else v (i - (n + 1))
  calc (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) ^ p) +
          ∑ i ∈ Finset.range m, edist (f (v (i + 1))) (f (v i)) ^ p
      = (∑ i ∈ Finset.range n, edist (f (w (i + 1))) (f (w i)) ^ p) +
          ∑ i ∈ Finset.range m, edist (f (w (n + 1 + i + 1))) (f (w (n + 1 + i))) ^ p := by
        dsimp only [w]; congr 1 <;> grind [Finset.sum_congr]
    _ = (∑ i ∈ Finset.range n, edist (f (w (i + 1))) (f (w i)) ^ p) +
          ∑ i ∈ Finset.Ico (n + 1) (n + 1 + m), edist (f (w (i + 1))) (f (w i)) ^ p := by
        congr 1; rw [Finset.range_eq_Ico]
        convert Finset.sum_Ico_add
          (fun i : ℕ ↦ edist (f (w (i + 1))) (f (w i)) ^ p) 0 m (n + 1) using 3 <;> abel
    _ ≤ ∑ i ∈ Finset.range (n + 1 + m), edist (f (w (i + 1))) (f (w i)) ^ p := by
        rw [← Finset.sum_union]
        · gcongr; grind
        · exact Finset.disjoint_left.mpr (by grind)
    _ ≤ ePVariationOn p f (s ∪ t) := sum_le (by grind [Monotone]) (by grind)
end ePVariationOn

/-- Monotone reparametrization invariance of `pVariationSeminorm`. -/
theorem pVariationSeminorm_comp_eq_of_monotoneOn (p : ℝ) (f : α → M) {t : Set β} (φ : β → α)
    (hφ : MonotoneOn φ t) :
    pVariationSeminorm p (f ∘ φ) t = pVariationSeminorm p f (φ '' t) := by
  rw [pVariationSeminorm_def, pVariationSeminorm_def, ePVariationOn.comp_eq_of_monotoneOn f φ hφ]

/-- Antitone reparametrization invariance of `pVariationSeminorm`. -/
theorem pVariationSeminorm_comp_eq_of_antitoneOn (p : ℝ) (f : α → M) {t : Set β} (φ : β → α)
    (hφ : AntitoneOn φ t) :
    pVariationSeminorm p (f ∘ φ) t = pVariationSeminorm p f (φ '' t) := by
  rw [pVariationSeminorm_def, pVariationSeminorm_def, ePVariationOn.comp_eq_of_antitoneOn f φ hφ]

/-- Adjacent-interval superadditivity of `ePVariationOn` for `a ≤ c ≤ b`. -/
theorem ePVariationOn_Icc_add_Icc_le {p : ℝ} (f : α → M) {a b c : α} (hac : a ≤ c) (hcb : c ≤ b) :
    ePVariationOn p f (Icc a c) + ePVariationOn p f (Icc c b) ≤ ePVariationOn p f (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc hac hcb]
  exact ePVariationOn.add_le_union f fun _ hx _ hy ↦ hx.2.trans hy.1

/-- Adjacent-interval superadditivity of `pVariationSeminorm ^ p` (`0 < p`, `a ≤ c ≤ b`). -/
theorem pVariationSeminorm_rpow_Icc_add_Icc_le {p : ℝ} (hp : 0 < p) {f : α → M} {a b c : α}
    (hac : a ≤ c) (hcb : c ≤ b) (hf : HasFinitePVariationOn p f (Icc a b)) :
    pVariationSeminorm p f (Icc a c) ^ p + pVariationSeminorm p f (Icc c b) ^ p ≤
      pVariationSeminorm p f (Icc a b) ^ p := by
  have hfac : HasFinitePVariationOn p f (Icc a c) := hf.mono (Icc_subset_Icc_right hcb)
  have hfcb : HasFinitePVariationOn p f (Icc c b) := hf.mono (Icc_subset_Icc_left hac)
  rw [pVariationSeminorm_rpow hp, pVariationSeminorm_rpow hp, pVariationSeminorm_rpow hp,
    ← ENNReal.toReal_add hfac hfcb]
  exact ENNReal.toReal_mono hf (ePVariationOn_Icc_add_Icc_le f hac hcb)
end Structure
