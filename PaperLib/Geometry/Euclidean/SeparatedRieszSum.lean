module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import PaperLib.Geometry.Metric.DiscreteRieszEnergy
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.ZetaValues

/-!
# Far-Field Riesz Sums of Separated Planar Point Configurations

This module establishes annular disc-packing cardinality estimates, convergent pointwise
far-field Riesz-sum bounds in terms of the Riemann zeta function, and linear global Riesz
`s`-energy bounds for `2 r`-separated finite configurations in the Euclidean plane
`EuclideanSpace ℝ (Fin 2)` for every exponent `s > 2`, proved under standard Lean axioms.

Given a configuration `S` of centres of pairwise non-overlapping open discs of radius `r > 0`
(equivalently, pairwise distance at least `2 r`) and a reference centre `p`, the concentric
annulus `separatedAnnulus p r i = {x | 2 i r ≤ dist x p < 2 (i + 1) r}` for `i ≥ 1` contains at
most `16 i + 8` (and hence at most `24 i`) points of `S` by Euclidean area comparison. Summing
`dist p q ^ (-s)` over `i ≥ 1` yields a uniform `O((2 r) ^ (-s) ζ(s - 1))` pointwise bound and
consequently an `O(|S|)` bound on the total discrete Riesz `s`-energy `E_s(S)`.

## Main definitions

* `PaperLib.EuclideanGeometry.separatedAnnulus`: the `i`-th concentric annulus
  `{x ∈ ℝ² | 2 i r ≤ dist x p < 2 (i + 1) r}` around `p` at scale `r`.

## Main results

* `PaperLib.EuclideanGeometry.card_filter_mem_separatedAnnulus_le`: every `2 r`-separated finite
  planar set has at most `16 i + 8` points in `separatedAnnulus p r i` for `i ≥ 1`.
* `PaperLib.EuclideanGeometry.tsum_nat_add_one_rpow_eq_re_riemannZeta`: real `p`-series identity
  `∑' n : ℕ, (n + 1 : ℝ) ^ (-u) = (riemannZeta u).re` for `u > 1`.
* `PaperLib.EuclideanGeometry.sum_dist_rpow_neg_le_mul_tsum`: pointwise far-field Riesz bound
  `∑ q ∈ S.erase p, dist p q ^ (-s) ≤ 24 * (2 r) ^ (-s) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 - s)`.
* `PaperLib.EuclideanGeometry.sum_dist_rpow_neg_le_mul_riemannZeta`: Riemann-zeta formulation
  `∑ q ∈ S.erase p, dist p q ^ (-s) ≤ 24 * (2 r) ^ (-s) * (riemannZeta (s - 1)).re`.
* `PaperLib.EuclideanGeometry.rieszEnergy_le_mul_card_of_pairwise_le_dist`: linear Riesz energy
  bound `E_s(S) ≤ 12 * (2 r) ^ (-s) * (riemannZeta (s - 1)).re * |S|` for `s > 2`.

## References

* S. V. Borodachov, D. P. Hardin, and E. B. Saff, *Discrete Energy on Rectifiable Sets*,
  Springer Monographs in Mathematics, Springer, New York, 2019, Chapter 4,
  doi:10.1007/978-0-387-84808-0.
* L. Fejes Tóth, *Über die dichteste Kugellagerung*, Mathematische Zeitschrift 48 (1943),
  676–684, doi:10.1007/BF01180035.
* Michael T. M. Emmerich, Ksenia Pereverdieva, André Deutz, *On the Complexity of Minimum Riesz
  s-Energy Subset Selection in Euclidean and Ultrametric Spaces*, arXiv:2605.04715 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace PaperLib.EuclideanGeometry

/-- The `i`-th concentric annulus `{x ∈ ℝ² | 2 i r ≤ dist x p < 2 (i + 1) r}` around a point
`p` in the Euclidean plane at disc-radius scale `r`. -/
def separatedAnnulus (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (i : ℕ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 2 * (i : ℝ) * r ≤ dist x p ∧ dist x p < 2 * ((i : ℝ) + 1) * r}

/-- Membership characterization for `separatedAnnulus`. -/
theorem mem_separatedAnnulus_iff {p x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {i : ℕ} :
    x ∈ separatedAnnulus p r i ↔
      2 * (i : ℝ) * r ≤ dist x p ∧ dist x p < 2 * ((i : ℝ) + 1) * r :=
  Iff.rfl

/-- Two open balls of radius `r` are disjoint whenever their centres lie at distance at least
`2 r`. -/
theorem disjoint_ball_of_two_mul_le_dist {X : Type*} [PseudoMetricSpace X] {x y : X} {r : ℝ}
    (h : 2 * r ≤ dist x y) : Disjoint (Metric.ball x r) (Metric.ball y r) := by
  refine Set.disjoint_left.mpr fun z hzx hzy ↦ ?_
  rw [Metric.mem_ball] at hzx hzy
  have htri : dist x y ≤ dist x z + dist z y := dist_triangle x z y
  rw [dist_comm z x] at hzx
  linarith

/-- Euclidean area-packing bound in concentric annuli: for any `r > 0`, any `2 r`-separated
finite set `S ⊆ ℝ²`, any centre `p ∈ ℝ²`, and any index `i ≥ 1`, at most `16 i + 8` points of
`S` lie in `separatedAnnulus p r i`. -/
theorem card_filter_mem_separatedAnnulus_le {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (p : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r)
    (hsep : (S : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y ↦ 2 * r ≤ dist x y)
    {i : ℕ} (hi : 1 ≤ i) :
    have : DecidablePred (· ∈ separatedAnnulus p r i) := Classical.decPred _
    ({q ∈ S | q ∈ separatedAnnulus p r i} : Finset (EuclideanSpace ℝ (Fin 2))).card ≤
      16 * i + 8 := by
  classical
  set T : Finset (EuclideanSpace ℝ (Fin 2)) := {q ∈ S | q ∈ separatedAnnulus p r i}
  set R₁ : ℝ := (2 * (i : ℝ) - 1) * r
  set R₂ : ℝ := (2 * (i : ℝ) + 3) * r
  have hi_real : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hR₁_pos : 0 < R₁ := mul_pos (by linarith) hr
  have hR₁_le_R₂ : R₁ ≤ R₂ := mul_le_mul_of_nonneg_right (by linarith) hr.le
  -- Step 1: Open radius-`r` balls around `q ∈ T` are pairwise disjoint and lie in the
  -- thickened annulus `ball p R₂ \ ball p R₁`.
  have hdisj : (T : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint fun q ↦ Metric.ball q r :=
    fun x hx y hy hxy ↦
      disjoint_ball_of_two_mul_le_dist
        (hsep (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1 hxy)
  have hsub : (⋃ q ∈ T, Metric.ball q r) ⊆ Metric.ball p R₂ \ Metric.ball p R₁ := by
    intro y hy
    obtain ⟨q, hq, hyq⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨hlo, hhi⟩ := (Finset.mem_filter.mp hq).2
    rw [Metric.mem_ball] at hyq
    refine ⟨Metric.mem_ball.mpr ?_, fun hin ↦ ?_⟩
    · have htri : dist y p ≤ dist y q + dist q p := dist_triangle y q p
      linarith
    · rw [Metric.mem_ball] at hin
      have htri : dist q p ≤ dist q y + dist y p := dist_triangle q y p
      rw [dist_comm y q] at hyq
      linarith
  -- Step 2: Compare Lebesgue measures in `ℝ²`.
  have hvol_union : volume (⋃ q ∈ T, Metric.ball q r) =
      (T.card : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
    rw [measure_biUnion_finset hdisj fun _ _ ↦ Metric.isOpen_ball.measurableSet]
    have hcongr : (∑ q ∈ T, volume (Metric.ball q r)) =
        ∑ _q ∈ T, (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) :=
      Finset.sum_congr rfl fun q _ ↦ EuclideanSpace.volume_ball_fin_two q r
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
  have hfin₁ : volume (Metric.ball p R₁) ≠ ⊤ := by
    rw [EuclideanSpace.volume_ball_fin_two]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hvol_diff : volume (Metric.ball p R₂ \ Metric.ball p R₁) =
      ENNReal.ofReal ((16 * (i : ℝ) + 8) * (r ^ 2 * Real.pi)) := by
    rw [measure_sdiff (Metric.ball_subset_ball hR₁_le_R₂)
      Metric.isOpen_ball.measurableSet.nullMeasurableSet hfin₁,
      EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_ball_fin_two,
      ← ENNReal.ofReal_pow (hR₁_pos.trans_le hR₁_le_R₂).le,
      ← ENNReal.ofReal_mul (sq_nonneg R₂),
      ← ENNReal.ofReal_pow hR₁_pos.le,
      ← ENNReal.ofReal_mul (sq_nonneg R₁),
      ← ENNReal.ofReal_sub _ (mul_nonneg (sq_nonneg R₁) Real.pi_pos.le)]
    congr 1
    dsimp only [R₁, R₂]
    ring
  have hle_enn :
      ENNReal.ofReal ((T.card : ℝ) * (r ^ 2 * Real.pi)) ≤
        ENNReal.ofReal ((16 * (i : ℝ) + 8) * (r ^ 2 * Real.pi)) := by
    have hlhs : ENNReal.ofReal ((T.card : ℝ) * (r ^ 2 * Real.pi)) =
        (T.card : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * ENNReal.ofReal Real.pi) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul (sq_nonneg r), ENNReal.ofReal_pow hr.le]
    rw [hlhs, ← hvol_union, ← hvol_diff]
    exact measure_mono hsub
  have hpos_area : 0 < r ^ 2 * Real.pi := mul_pos (sq_pos_of_pos hr) Real.pi_pos
  have hle_real : (T.card : ℝ) * (r ^ 2 * Real.pi) ≤ (16 * (i : ℝ) + 8) * (r ^ 2 * Real.pi) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hpos_area.le)).mp hle_enn
  have hcard_real : (T.card : ℝ) ≤ ((16 * i + 8 : ℕ) : ℝ) := by
    have h1 : (T.card : ℝ) ≤ 16 * (i : ℝ) + 8 := le_of_mul_le_mul_right hle_real hpos_area
    push_cast
    exact h1
  exact_mod_cast hcard_real

/-- Real Dirichlet-series representation of `riemannZeta u` for real `u > 1`:
`∑' n : ℕ, (n + 1 : ℝ) ^ (-u) = (riemannZeta u).re`. -/
theorem tsum_nat_add_one_rpow_eq_re_riemannZeta {u : ℝ} (hu : 1 < u) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-u)) = (riemannZeta (u : ℂ)).re := by
  have hre : 1 < (u : ℂ).re := by simpa only [Complex.ofReal_re] using hu
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hre]
  have hsum_real : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-u) := by
    have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ (-u) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  have hterm : ∀ n : ℕ, (1 / ((n : ℂ) + 1) ^ (u : ℂ)) = (((n : ℝ) + 1) ^ (-u) : ℝ) := by
    intro n
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [one_div, Real.rpow_neg hpos.le, Complex.ofReal_inv]
    congr 1
    exact_mod_cast (Complex.ofReal_cpow hpos.le u).symm
  simp_rw [hterm]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

/-- Strict positivity of the real `p`-series `∑' n : ℕ, (n + 1 : ℝ) ^ (-u)` for `u > 1`. -/
theorem tsum_nat_add_one_rpow_pos {u : ℝ} (hu : 1 < u) :
    0 < ∑' n : ℕ, ((n : ℝ) + 1) ^ (-u) := by
  have hsum : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-u) := by
    have hs : Summable fun n : ℕ ↦ (n : ℝ) ^ (-u) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  calc
    (0 : ℝ) < ((0 : ℝ) + 1) ^ (-u) := by positivity
    _ ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (-u) := by
      simpa only [Nat.cast_zero] using
        hsum.le_tsum 0 fun k _ ↦ Real.rpow_nonneg (by positivity) _

/-- Sharpened pointwise far-field Riesz-sum bound for `2 r`-separated finite planar point sets:
for `s > 2` and `r > 0`,
`∑ q ∈ S \ {p}, ‖p - q‖ ^ (-s) ≤ (2 r) ^ (-s) * (16 ζ(s - 1) + 8 ζ(s))`. -/
theorem sum_dist_rpow_neg_le_sixteen_zeta_add_eight_zeta
    {S : Finset (EuclideanSpace ℝ (Fin 2))} {p : EuclideanSpace ℝ (Fin 2)} {r s : ℝ}
    (hr : 0 < r) (hs : 2 < s)
    (hsep : (S : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y ↦ 2 * r ≤ dist x y)
    (hp : p ∈ S) :
    ∑ q ∈ S.erase p, dist p q ^ (-s) ≤
      (2 * r) ^ (-s) *
        (16 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s)) +
          8 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s))) := by
  classical
  have h2r : 0 < 2 * r := by positivity
  have hs_pos : 0 < s := by linarith
  set T := S.erase p
  set idx : EuclideanSpace ℝ (Fin 2) → ℕ := fun q ↦ ⌊dist q p / (2 * r)⌋₊
  have hidx_pos : ∀ q ∈ T, 1 ≤ idx q := fun q hq ↦ by
    obtain ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq
    have hd : 2 * r ≤ dist q p := hsep hqS hp hqp
    exact Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div h2r).mpr hd)
  have hmem_ann : ∀ q ∈ T, q ∈ separatedAnnulus p r (idx q) := fun q hq ↦ by
    have hnn : 0 ≤ dist q p / (2 * r) := div_nonneg dist_nonneg h2r.le
    refine ⟨?_, ?_⟩
    · have hfl := Nat.floor_le hnn
      have hmul := mul_le_mul_of_nonneg_right hfl h2r.le
      rw [div_mul_cancel₀ _ h2r.ne'] at hmul
      linarith
    · have hlt := Nat.lt_floor_add_one (dist q p / (2 * r))
      have hmul := mul_lt_mul_of_pos_right hlt h2r
      rw [div_mul_cancel₀ _ h2r.ne'] at hmul
      linarith
  set N : ℕ := T.sup idx
  have hmaps : ∀ q ∈ T, idx q ∈ Finset.Icc 1 N := fun q hq ↦
    Finset.mem_Icc.mpr ⟨hidx_pos q hq, Finset.le_sup hq⟩
  -- Step 1: Partition the sum over `T = S.erase p` into concentric annuli `i ∈ [1, N]`.
  rw [← Finset.sum_fiberwise_of_maps_to hmaps fun q ↦ dist p q ^ (-s)]
  have hfiber : ∀ i ∈ Finset.Icc 1 N,
      (∑ q ∈ ({q ∈ T | idx q = i} : Finset _), dist p q ^ (-s)) ≤
        (2 * r) ^ (-s) * (16 * (i : ℝ) ^ (1 - s) + 8 * (i : ℝ) ^ (-s)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hi_pos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hsub_ann : ({q ∈ T | idx q = i} : Finset _) ⊆ {q ∈ S | q ∈ separatedAnnulus p r i} := by
      intro q hq
      obtain ⟨hqT, hqi⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hqT, hqi ▸ hmem_ann q hqT⟩
    have hcard : ({q ∈ T | idx q = i} : Finset _).card ≤ 16 * i + 8 :=
      (Finset.card_le_card hsub_ann).trans (card_filter_mem_separatedAnnulus_le p hr hsep hi1)
    have hcard_real : (({q ∈ T | idx q = i} : Finset _).card : ℝ) ≤ 16 * (i : ℝ) + 8 := by
      exact_mod_cast hcard
    calc
      (∑ q ∈ ({q ∈ T | idx q = i} : Finset _), dist p q ^ (-s))
          ≤ ∑ _q ∈ ({q ∈ T | idx q = i} : Finset _), (2 * (i : ℝ) * r) ^ (-s) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            have hqa : q ∈ separatedAnnulus p r i := (Finset.mem_filter.mp (hsub_ann hq)).2
            rw [dist_comm p q]
            exact PaperLib.Metric.rpow_neg_le_rpow_neg_of_le hs_pos (by positivity) hqa.1
      _ = (({q ∈ T | idx q = i} : Finset _).card : ℝ) * ((2 * r) ^ (-s) * (i : ℝ) ^ (-s)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            congr 1
            rw [show 2 * (i : ℝ) * r = (2 * r) * (i : ℝ) by ring,
              Real.mul_rpow h2r.le hi_pos.le]
      _ ≤ (16 * (i : ℝ) + 8) * ((2 * r) ^ (-s) * (i : ℝ) ^ (-s)) :=
            mul_le_mul_of_nonneg_right hcard_real (by positivity)
      _ = (2 * r) ^ (-s) * (16 * ((i : ℝ) * (i : ℝ) ^ (-s)) + 8 * (i : ℝ) ^ (-s)) := by ring
      _ = (2 * r) ^ (-s) * (16 * (i : ℝ) ^ (1 - s) + 8 * (i : ℝ) ^ (-s)) := by
            have hpow : (i : ℝ) * (i : ℝ) ^ (-s) = (i : ℝ) ^ (1 - s) := by
              rw [show (1 : ℝ) - s = 1 + (-s) from sub_eq_add_neg 1 s,
                Real.rpow_add hi_pos, Real.rpow_one]
            rw [hpow]
  -- Step 2: Bound the finite partial sums by the convergent `p`-series for `s > 2`.
  have hsum1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - s) := by
    have hs1 : Summable fun n : ℕ ↦ (n : ℝ) ^ (1 - s) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs1
  have hsum2 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s) := by
    have hs2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-s) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs2
  have hshift : ∀ f : ℝ → ℝ, (∀ x : ℝ, 0 ≤ x → 0 ≤ f x) →
      Summable (fun n : ℕ ↦ f ((n : ℝ) + 1)) →
      (∑ i ∈ Finset.Icc 1 N, f (i : ℝ)) ≤ ∑' n : ℕ, f ((n : ℝ) + 1) := by
    intro f hf hsf
    have heq : (∑ i ∈ Finset.Icc 1 N, f (i : ℝ)) =
        ∑ n ∈ Finset.range N, f ((n : ℝ) + 1) := by
      refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
      · intro i hi
        have := Finset.mem_Icc.mp hi
        exact Finset.mem_range.mpr (by omega)
      · intro i hi j hj hij
        have := Finset.mem_Icc.mp hi
        have := Finset.mem_Icc.mp hj
        omega
      · intro n hn
        have hn' := Finset.mem_range.mp hn
        exact ⟨n + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro i hi
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have hcast : ((i - 1 : ℕ) : ℝ) + 1 = (i : ℝ) := by exact_mod_cast Nat.sub_add_cancel hi1
        rw [hcast]
    rw [heq]
    exact hsf.sum_le_tsum (Finset.range N) fun n _ ↦ hf _ (by positivity)
  calc
    (∑ i ∈ Finset.Icc 1 N, ∑ q ∈ ({q ∈ T | idx q = i} : Finset _), dist p q ^ (-s))
        ≤ ∑ i ∈ Finset.Icc 1 N,
            (2 * r) ^ (-s) * (16 * (i : ℝ) ^ (1 - s) + 8 * (i : ℝ) ^ (-s)) :=
          Finset.sum_le_sum hfiber
    _ = (2 * r) ^ (-s) *
          (16 * (∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ (1 - s)) +
            8 * (∑ i ∈ Finset.Icc 1 N, (i : ℝ) ^ (-s))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (2 * r) ^ (-s) *
          (16 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s)) +
            8 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s))) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
          · exact mul_le_mul_of_nonneg_left
              (hshift (fun x ↦ x ^ (1 - s)) (fun _ hx ↦ Real.rpow_nonneg hx _) hsum1)
              (by norm_num)
          · exact mul_le_mul_of_nonneg_left
              (hshift (fun x ↦ x ^ (-s)) (fun _ hx ↦ Real.rpow_nonneg hx _) hsum2)
              (by norm_num)

/-- Pointwise far-field Riesz-sum bound for `2 r`-separated finite planar sets in single-series
form: for `s > 2` and `r > 0`,
`∑ q ∈ S \ {p}, dist p q ^ (-s) ≤ 24 * (2 r) ^ (-s) * ∑' n : ℕ, (n + 1 : ℝ) ^ (1 - s)`. -/
theorem sum_dist_rpow_neg_le_mul_tsum {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} {r s : ℝ} (hr : 0 < r) (hs : 2 < s)
    (hsep : (S : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y ↦ 2 * r ≤ dist x y)
    (hp : p ∈ S) :
    ∑ q ∈ S.erase p, dist p q ^ (-s) ≤
      24 * (2 * r) ^ (-s) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s) := by
  have hsum1 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (1 - s) := by
    have hs1 : Summable fun n : ℕ ↦ (n : ℝ) ^ (1 - s) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs1
  have hsum2 : Summable fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s) := by
    have hs2 : Summable fun n : ℕ ↦ (n : ℝ) ^ (-s) :=
      Real.summable_nat_rpow.mpr (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs2
  have htsum_le : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s)) ≤ ∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s) :=
    hsum2.tsum_le_tsum
      (fun n ↦ Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (by linarith))
      hsum1
  have h2r_nn : 0 ≤ (2 * r) ^ (-s) := Real.rpow_nonneg (by positivity) _
  calc
    ∑ q ∈ S.erase p, dist p q ^ (-s)
        ≤ (2 * r) ^ (-s) *
            (16 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s)) +
              8 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (-s))) :=
          sum_dist_rpow_neg_le_sixteen_zeta_add_eight_zeta hr hs hsep hp
    _ ≤ (2 * r) ^ (-s) *
            (16 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s)) +
              8 * (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s))) :=
          mul_le_mul_of_nonneg_left (add_le_add_right
            (by linarith) _) h2r_nn
    _ = 24 * (2 * r) ^ (-s) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s) := by ring

/-- Pointwise far-field Riesz-sum bound in terms of the Riemann zeta function `ζ(s - 1)`. -/
theorem sum_dist_rpow_neg_le_mul_riemannZeta {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {p : EuclideanSpace ℝ (Fin 2)} {r s : ℝ} (hr : 0 < r) (hs : 2 < s)
    (hsep : (S : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y ↦ 2 * r ≤ dist x y)
    (hp : p ∈ S) :
    ∑ q ∈ S.erase p, dist p q ^ (-s) ≤
      24 * (2 * r) ^ (-s) * (riemannZeta ((s - 1 : ℝ) : ℂ)).re := by
  have heq : (∑' n : ℕ, ((n : ℝ) + 1) ^ (1 - s)) = (riemannZeta ((s - 1 : ℝ) : ℂ)).re := by
    have h1 : (1 : ℝ) - s = -(s - 1) := by ring
    simp_rw [h1]
    exact tsum_nat_add_one_rpow_eq_re_riemannZeta (by linarith)
  rw [← heq]
  exact sum_dist_rpow_neg_le_mul_tsum hr hs hsep hp

/-- Basel specialization (`s = 3`) of the real `p`-series `∑' n : ℕ, (n + 1 : ℝ) ^ (-2)`. -/
theorem tsum_nat_add_one_rpow_neg_two :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(2 : ℝ))) = Real.pi ^ 2 / 6 := by
  have h : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] using h0
  rw [← h.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [Nat.cast_add, Nat.cast_one, one_div, Real.rpow_neg hpos.le,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- Linear global Riesz `s`-energy bound for `2 r`-separated finite planar point sets: for every
`s > 2` and `r > 0`, `E_s(S) ≤ (12 * (2 r) ^ (-s) * (riemannZeta (s - 1)).re) * |S|`. -/
theorem rieszEnergy_le_mul_card_of_pairwise_le_dist {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {r s : ℝ} (hr : 0 < r) (hs : 2 < s)
    (hsep : (S : Set (EuclideanSpace ℝ (Fin 2))).Pairwise fun x y ↦ 2 * r ≤ dist x y) :
    PaperLib.Metric.rieszEnergy s S ≤
      (12 * (2 * r) ^ (-s) * (riemannZeta ((s - 1 : ℝ) : ℂ)).re) * (S.card : ℝ) := by
  classical
  rw [PaperLib.Metric.rieszEnergy_eq_half_sum_erase]
  calc
    (1 / 2 : ℝ) * ∑ p ∈ S, ∑ q ∈ S.erase p, dist p q ^ (-s)
        ≤ (1 / 2 : ℝ) * ∑ _p ∈ S,
            (24 * (2 * r) ^ (-s) * (riemannZeta ((s - 1 : ℝ) : ℂ)).re) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun p hp ↦ sum_dist_rpow_neg_le_mul_riemannZeta hr hs hsep hp)
            (by positivity)
    _ = (12 * (2 * r) ^ (-s) * (riemannZeta ((s - 1 : ℝ) : ℂ)).re) * (S.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring

/-- Strict positivity of the linear far-field Riesz-energy constant
`12 * (2 r) ^ (-s) * (riemannZeta (s - 1)).re` for `r > 0` and `s > 2`. -/
theorem linear_rieszEnergy_const_pos {r s : ℝ} (hr : 0 < r) (hs : 2 < s) :
    0 < 12 * (2 * r) ^ (-s) * (riemannZeta ((s - 1 : ℝ) : ℂ)).re := by
  have heq : (∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s - 1))) = (riemannZeta ((s - 1 : ℝ) : ℂ)).re :=
    tsum_nat_add_one_rpow_eq_re_riemannZeta (by linarith)
  rw [← heq]
  have hts : 0 < ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s - 1)) :=
    tsum_nat_add_one_rpow_pos (by linarith)
  positivity

end PaperLib.EuclideanGeometry
