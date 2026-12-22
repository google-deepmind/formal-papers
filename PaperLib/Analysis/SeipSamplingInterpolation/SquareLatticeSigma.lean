module

public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.Density
public import PaperLib.Analysis.SeipSamplingInterpolation.BeurlingDensity.UniformlyDiscrete
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.Contour.Argument.Rectangle.Basic

/-!
# Square-Lattice Injections and the Square-Lattice Weierstrass Sigma Function

This module constructs two foundational ingredients for the sufficiency direction of the
Seip–Wallstén sampling theorem in `Complex.BargmannFockSpace`:

1. **Bounded-displacement square-lattice injections**
   (`Complex.exists_bounded_displacement_injection_squareLattice`): every set `Λ ⊆ ℂ` with bounded
   closed-disk counts and lower Beurling density strictly exceeding `a⁻²` (`a > 0`) admits an
   injective bounded-displacement perturbation of `a (ℤ + I ℤ)`.
2. **Square-lattice Weierstrass sigma function** (`Complex.squareLatticeSigma`): the entire
   function `σ_a(z)` built from the shifted Jacobi theta function `jacobiTheta₂`, with simple zeros
   precisely on `a (ℤ + I ℤ)`, exact Gaussian-weighted lattice periodicity, and uniform two-sided
   Gaussian-distance bounds relative to the nearest lattice point `Complex.nearestSquareLattice`.

## Main declarations

- `Complex.squareLatticePoint`, `Complex.squareLatticePoint_apply`,
  `Complex.squareLatticePoint_re`, `Complex.squareLatticePoint_im`,
  `Complex.squareLatticePoint_injective`,
  `Complex.exists_bounded_displacement_injection_squareLattice`:
  square-lattice coordinates and bounded-displacement injection from supercritical `D⁻(Λ)`.
- `Complex.squareLatticeSigma`, `Complex.squareLatticeSigma_def`,
  `Complex.differentiable_squareLatticeSigma`, `Complex.squareLatticeSigma_eq_zero_iff`,
  `Complex.analyticOrderAt_squareLatticeSigma_lattice`,
  `Complex.norm_squareLatticeSigma_mul_exp_add_lattice`: square-lattice sigma function.
- `Complex.nearestSquareLattice`, `Complex.nearestSquareLattice_def`,
  `Complex.norm_sub_nearestSquareLattice_re_im`,
  `Complex.le_norm_sub_of_ne_nearestSquareLattice`,
  `Complex.exists_two_sided_bounds_squareLatticeSigma`: nearest square-lattice point and
  uniform two-sided Gaussian-distance bounds for `squareLatticeSigma`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate

namespace Complex

/-! ### 1. Bounded-Displacement Injection from a Square Lattice -/

section LatticeInjection

/-- Coordinates of the square lattice `a (ℤ + I ℤ)` indexed by `ℤ × ℤ`. -/
def squareLatticePoint (a : ℝ) (p : ℤ × ℤ) : ℂ :=
  (a : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)

/-- Definitional evaluation of `Complex.squareLatticePoint`. -/
@[simp, grind =] theorem squareLatticePoint_apply (a : ℝ) (p : ℤ × ℤ) :
    squareLatticePoint a p = (a : ℂ) * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by rfl

/-- Real part of `Complex.squareLatticePoint a p`. -/
theorem squareLatticePoint_re (a : ℝ) (p : ℤ × ℤ) :
    (squareLatticePoint a p).re = a * (p.1 : ℝ) := by simp

/-- Imaginary part of `Complex.squareLatticePoint a p`. -/
theorem squareLatticePoint_im (a : ℝ) (p : ℤ × ℤ) :
    (squareLatticePoint a p).im = a * (p.2 : ℝ) := by simp

/-- For `a > 0`, the square-lattice indexing `Complex.squareLatticePoint a` is injective. -/
theorem squareLatticePoint_injective {a : ℝ} (ha : 0 < a) :
    Function.Injective (squareLatticePoint a) := fun p q hpq ↦
  Prod.ext (Int.cast_injective (mul_left_cancel₀ ha.ne'
      (by simpa [squareLatticePoint_re] using congrArg Complex.re hpq)))
    (Int.cast_injective (mul_left_cancel₀ ha.ne'
      (by simpa [squareLatticePoint_im] using congrArg Complex.im hpq)))

private lemma le_norm_sub_squareLatticePoint {a : ℝ} (ha : 0 < a) {p q : ℤ × ℤ} (hpq : p ≠ q) :
    a ≤ ‖squareLatticePoint a p - squareLatticePoint a q‖ := by
  have hcoord : ∀ {j k : ℤ}, j ≠ k → a ≤ |a * (j : ℝ) - a * (k : ℝ)| := fun {j k} hne ↦ by
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - (k : ℝ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne)
    rw [← mul_sub, abs_mul, abs_of_pos ha]; nlinarith
  by_cases h1 : p.1 ≠ q.1
  · exact (hcoord h1).trans_eq (by simp [sub_re]) |>.trans (Complex.abs_re_le_norm _)
  · exact (hcoord fun h2 ↦ hpq (Prod.ext (not_not.mp h1) h2)).trans_eq (by simp [sub_im]) |>.trans
      (Complex.abs_im_le_norm _)

private def squareTile (L : ℝ) (m n : ℤ) : Set ℂ :=
  {z : ℂ | z.re ∈ Ico ((m : ℝ) * L) (((m : ℝ) + 1) * L) ∧
    z.im ∈ Ico ((n : ℝ) * L) (((n : ℝ) + 1) * L)}

private def innerSquareTile (L r : ℝ) (m n : ℤ) : Set ℂ :=
  {z : ℂ | z.re ∈ Ico ((m : ℝ) * L + r) (((m : ℝ) + 1) * L - r) ∧
    z.im ∈ Ico ((n : ℝ) * L + r) (((n : ℝ) + 1) * L - r)}

private lemma squareTile_subset_closedBall {L : ℝ} (hL : 0 < L) (m n : ℤ) :
    squareTile L m n ⊆
      closedBall ((((m : ℝ) * L : ℝ) : ℂ) + (((n : ℝ) * L : ℝ) : ℂ) * I) (2 * L) := fun z hz ↦ by
  rw [mem_closedBall, dist_eq_norm]
  have h1 : |(z - ((((m : ℝ) * L : ℝ) : ℂ) + (((n : ℝ) * L : ℝ) : ℂ) * I)).re| ≤ L := by
    simp only [sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_zero, add_zero, abs_le]; exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have h2 : |(z - ((((m : ℝ) * L : ℝ) : ℂ) + (((n : ℝ) * L : ℝ) : ℂ) * I)).im| ≤ L := by
    simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, abs_le]; exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

/-- **Bounded-displacement square-lattice injection**: if `Λ ⊆ ℂ` has bounded closed-disk counts
and `(a ^ 2)⁻¹ < lowerBeurlingDensity Λ` (`a > 0`), then there exist `M ≥ 0` and an injection
`ψ : ℤ × ℤ → ℂ` into `Λ` with `‖ψ p - squareLatticePoint a p‖ ≤ M` for all `p : ℤ × ℤ`. -/
theorem exists_bounded_displacement_injection_squareLattice {Λ : Set ℂ}
    (hΛ : HasBoundedDiskCounts Λ) {a : ℝ} (ha : 0 < a)
    (hden : (a ^ 2)⁻¹ < lowerBeurlingDensity Λ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ ψ : ℤ × ℤ → ℂ, Function.Injective ψ ∧ (∀ p, ψ p ∈ Λ) ∧
      ∀ p, ‖ψ p - squareLatticePoint a p‖ ≤ M := by
  classical
  set d : ℝ := ((a ^ 2)⁻¹ + lowerBeurlingDensity Λ) / 2
  have hd_gt : (a ^ 2)⁻¹ < d := by dsimp only [d]; linarith
  have hd_lt : d < lowerBeurlingDensity Λ := by dsimp only [d]; linarith
  have hd_pos : 0 < d := lt_trans (by positivity) hd_gt
  obtain ⟨r, hr_bound, hr_pos⟩ := ((Filter.eventually_lt_of_lt_liminf hd_lt
    (HasBoundedDiskCounts.isBoundedUnder_ge_minDiskCount_ratio Λ)).and
    (eventually_gt_atTop (0 : ℝ))).exists
  have hpi_r2 : 0 < Real.pi * r ^ 2 := by positivity
  have hdisk_ge : ∀ u : ℂ, d * (Real.pi * r ^ 2) ≤ ((Λ ∩ closedBall u r).ncard : ℝ) := fun u ↦
    (((lt_div_iff₀ hpi_r2).mp hr_bound).le).trans (Nat.cast_le.mpr (minDiskCount_le_ncard Λ r u))
  have hda2 : 0 < d * a ^ 2 - 1 := by
    have := (inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos ha)).mp hd_gt; nlinarith
  set K : ℕ := max (Nat.ceil ((4 * d * a * r) / (d * a ^ 2 - 1))) (Nat.ceil (2 * r / a) + 1) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  set L : ℝ := (K : ℝ) * a
  have hL_pos : 0 < L := by positivity
  have h2r_lt_L : 2 * r < L := (div_lt_iff₀ ha).mp ((Nat.le_ceil _).trans_lt
    (by exact_mod_cast Nat.lt_of_succ_lt (Nat.lt_succ_of_le (le_max_right _ _))))
  have hK2_le : (K : ℝ) ^ 2 ≤ d * (L - 2 * r) ^ 2 := by
    have h2 : 4 * d * a * r ≤ (d * a ^ 2 - 1) * (K : ℝ) := (div_le_iff₀' hda2).mp
      ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (Nat.le_succ _))))
    have : 4 * d * a * r * (K : ℝ) ≤ (d * a ^ 2 - 1) * (K : ℝ) ^ 2 := by nlinarith
    dsimp only [L]; nlinarith [sq_nonneg r]
  have hball_sub : ∀ {m n : ℤ} {u : ℂ}, u ∈ innerSquareTile L r m n →
      closedBall u r ⊆ squareTile L m n := fun {_ _ u} hu z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre := abs_le.mp (by simpa [sub_re] using (Complex.abs_re_le_norm (z - u)).trans hz)
    have him := abs_le.mp (by simpa [sub_im] using (Complex.abs_im_le_norm (z - u)).trans hz)
    exact ⟨⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩,
      ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩⟩
  have htile_card : ∀ m n : ℤ, K ^ 2 ≤ (Λ ∩ squareTile L m n).ncard ∧
      (Λ ∩ squareTile L m n).Finite := fun m n ↦ by
    have hfin : (Λ ∩ squareTile L m n).Finite :=
      (hΛ.finite_inter_closedBall _ (2 * L)).subset
        (inter_subset_inter_right _ (squareTile_subset_closedBall hL_pos m n))
    refine ⟨?_, hfin⟩
    let F : Finset ℂ := hfin.toFinset
    have hbox : innerSquareTile L r m n = Complex.measurableEquivRealProd ⁻¹'
        (Ico ((m : ℝ) * L + r) (((m : ℝ) + 1) * L - r) ×ˢ
          Ico ((n : ℝ) * L + r) (((n : ℝ) + 1) * L - r)) := by
      ext z; simp [innerSquareTile, Complex.measurableEquivRealProd]
    have hmeas_in : MeasurableSet (innerSquareTile L r m n) :=
      hbox ▸ Complex.measurableEquivRealProd.measurable (measurableSet_Ico.prod measurableSet_Ico)
    have hvol_in_eq : volume.real (innerSquareTile L r m n) = (L - 2 * r) ^ 2 := by
      rw [Measure.real_def, hbox, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (measurableSet_Ico.prod measurableSet_Ico).nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
        show ((m : ℝ) + 1) * L - r - ((m : ℝ) * L + r) = L - 2 * r by ring,
        show ((n : ℝ) + 1) * L - r - ((n : ℝ) * L + r) = L - 2 * r by ring,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith), sq]
    have hvol_in : volume (innerSquareTile L r m n) ≠ ⊤ :=
      ne_top_of_le_ne_top measure_closedBall_lt_top.ne (measure_mono (Subset.trans
        (fun u hu ↦ hball_sub hu (mem_closedBall_self hr_pos.le))
        (squareTile_subset_closedBall hL_pos m n)))
    have hpt : ∀ u ∈ innerSquareTile L r m n, d * (Real.pi * r ^ 2) ≤
        ∑ w ∈ F, (closedBall w r).indicator (fun _ ↦ (1 : ℝ)) u := fun u hu ↦ by
      let G : Finset ℂ := F.filter fun w ↦ u ∈ closedBall w r
      have hcard : (Λ ∩ closedBall u r).ncard ≤ G.card := by
        have hfinB := hΛ.finite_inter_closedBall u r; rw [Set.ncard_eq_toFinset_card _ hfinB]
        refine Finset.card_le_card fun w hw ↦ Finset.mem_filter.mpr ?_
        have hw' := hfinB.mem_toFinset.mp hw
        exact ⟨hfin.mem_toFinset.mpr ⟨hw'.1, hball_sub hu hw'.2⟩,
          by simpa [mem_closedBall, dist_comm] using hw'.2⟩
      rw [← Finset.sum_filter_add_sum_filter_not F (fun w ↦ u ∈ closedBall w r),
        Finset.sum_congr rfl (fun w hw ↦ indicator_of_mem (Finset.mem_filter.mp hw).2 _),
        Finset.sum_eq_zero (fun w hw ↦ indicator_of_notMem (Finset.mem_filter.mp hw).2 _),
        add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact (hdisk_ge u).trans (Nat.cast_le.mpr hcard)
    have hint_term : ∀ w ∈ F, IntegrableOn ((closedBall w r).indicator (fun _ ↦ (1 : ℝ)))
        (innerSquareTile L r m n) volume := fun _ _ ↦
      ((integrableOn_const (hs := measure_closedBall_lt_top.ne)).integrable_indicator
        measurableSet_closedBall).integrableOn
    have hmain : (L - 2 * r) ^ 2 * (d * (Real.pi * r ^ 2)) ≤ (F.card : ℝ) * (Real.pi * r ^ 2) :=
      calc (L - 2 * r) ^ 2 * (d * (Real.pi * r ^ 2))
          = ∫ _ in innerSquareTile L r m n, d * (Real.pi * r ^ 2) := by
            rw [setIntegral_const, smul_eq_mul, hvol_in_eq]
        _ ≤ ∫ u in innerSquareTile L r m n,
              ∑ w ∈ F, (closedBall w r).indicator (fun _ ↦ (1 : ℝ)) u :=
            setIntegral_mono_on (integrableOn_const (hs := hvol_in))
              (integrable_finsetSum F hint_term) hmeas_in hpt
        _ = ∑ w ∈ F, ∫ u in innerSquareTile L r m n,
              (closedBall w r).indicator (fun _ ↦ (1 : ℝ)) u := integral_finsetSum F hint_term
        _ ≤ ∑ _w ∈ F, (Real.pi * r ^ 2) := Finset.sum_le_sum fun w _ ↦ by
            rw [setIntegral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul,
              mul_one]
            have hvol_ball : volume.real (closedBall w r) = Real.pi * r ^ 2 := by
              rw [Measure.real_def, Complex.volume_closedBall, ENNReal.toReal_mul,
                ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_pos.le, ENNReal.coe_toReal,
                NNReal.coe_real_pi, mul_comm]
            rw [← hvol_ball, Measure.real_def, Measure.real_def]
            exact ENNReal.toReal_mono measure_closedBall_lt_top.ne (measure_mono inter_subset_right)
        _ = (F.card : ℝ) * (Real.pi * r ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (K : ℝ) ^ 2 ≤ (F.card : ℝ) :=
      hK2_le.trans (le_of_mul_le_mul_right (by linarith) hpi_r2)
    rw [Set.ncard_eq_toFinset_card _ hfin]; exact_mod_cast hcard_le
  have hex_tile : ∀ m n : ℤ, ∃ f : Fin K × Fin K → ℂ, Function.Injective f ∧
      ∀ idx, f idx ∈ Λ ∩ squareTile L m n := fun m n ↦ by
    obtain ⟨hcard, hfin⟩ := htile_card m n
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin K × Fin K) (β := hfin.toFinset)
      (by simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, ← sq]
          rwa [← Set.ncard_eq_toFinset_card _ hfin])
    exact ⟨fun idx ↦ (e idx : ℂ), Subtype.val_injective.comp e.injective,
      fun idx ↦ hfin.mem_toFinset.mp (e idx).property⟩
  choose tileMap htileMap_inj htileMap_mem using hex_tile
  have hK_int : (0 : ℤ) < (K : ℤ) := Int.natCast_pos.mpr hK_pos
  let tileIdx (k : ℤ) : ℤ := k / (K : ℤ)
  let remIdx (k : ℤ) : Fin K := ⟨(k % (K : ℤ)).toNat, by
    have := Int.emod_lt_of_pos k hK_int; have := Int.emod_nonneg k hK_int.ne'; omega⟩
  let ψ : ℤ × ℤ → ℂ := fun p ↦ tileMap (tileIdx p.1) (tileIdx p.2) (remIdx p.1, remIdx p.2)
  refine ⟨2 * L, by positivity, ψ, ?_, fun p ↦ (htileMap_mem _ _ _).1, fun p ↦ ?_⟩
  · intro p q hpq
    have hmem_p := (htileMap_mem (tileIdx p.1) (tileIdx p.2) (remIdx p.1, remIdx p.2)).2
    have hmem_q' : ψ p ∈ squareTile L (tileIdx q.1) (tileIdx q.2) :=
      hpq ▸ (htileMap_mem (tileIdx q.1) (tileIdx q.2) (remIdx q.1, remIdx q.2)).2
    have hint : ∀ {j k : ℤ} {x : ℝ}, x ∈ Ico ((j : ℝ) * L) (((j : ℝ) + 1) * L) →
        x ∈ Ico ((k : ℝ) * L) (((k : ℝ) + 1) * L) → j = k := fun {j k _} hj hk ↦ by
      have h1 : j < k + 1 := by exact_mod_cast (by nlinarith [hj.1, hk.2] : (j : ℝ) < (k : ℝ) + 1)
      have h2 : k < j + 1 := by exact_mod_cast (by nlinarith [hk.1, hj.2] : (k : ℝ) < (j : ℝ) + 1)
      omega
    have h1 := hint hmem_p.1 hmem_q'.1; have h2 := hint hmem_p.2 hmem_q'.2
    have hrem := htileMap_inj (tileIdx p.1) (tileIdx p.2) (by simpa [ψ, h1, h2] using hpq)
    have hmod : ∀ {x y : ℤ}, tileIdx x = tileIdx y → remIdx x = remIdx y → x = y :=
      fun {x y} hd hr ↦ by
        have hrx : ((x % (K : ℤ)).toNat : ℤ) = ((y % (K : ℤ)).toNat : ℤ) :=
          congrArg (fun f : Fin K ↦ (f.val : ℤ)) hr
        rw [Int.toNat_of_nonneg (Int.emod_nonneg x hK_int.ne'),
          Int.toNat_of_nonneg (Int.emod_nonneg y hK_int.ne')] at hrx
        dsimp only [tileIdx] at hd
        rw [← Int.mul_ediv_add_emod x (K : ℤ), ← Int.mul_ediv_add_emod y (K : ℤ), hd, hrx]
    exact Prod.ext (hmod h1 (congrArg Prod.fst hrem)) (hmod h2 (congrArg Prod.snd hrem))
  · have hmem_ψ := (htileMap_mem (tileIdx p.1) (tileIdx p.2) (remIdx p.1, remIdx p.2)).2
    have hcoord : ∀ k : ℤ,
        a * (k : ℝ) ∈ Ico ((tileIdx k : ℝ) * L) (((tileIdx k : ℝ) + 1) * L) := fun k ↦ by
      have := Int.mul_ediv_add_emod k (K : ℤ)
      have h1' : (tileIdx k : ℝ) * (K : ℝ) ≤ (k : ℝ) :=
        by exact_mod_cast (by linarith [Int.emod_nonneg k hK_int.ne'] : (k / (K : ℤ)) * (K : ℤ) ≤ k)
      have h2' : (k : ℝ) < ((tileIdx k : ℝ) + 1) * (K : ℝ) :=
        by exact_mod_cast (by linarith [Int.emod_lt_of_pos k hK_int] : k < (k / (K : ℤ) + 1) * K)
      dsimp only [L]; exact ⟨by nlinarith, by nlinarith⟩
    have hre : |(ψ p - squareLatticePoint a p).re| ≤ L := by
      rw [sub_re, squareLatticePoint_re, abs_le]
      exact ⟨by linarith [hmem_ψ.1.1, (hcoord p.1).2], by linarith [hmem_ψ.1.2, (hcoord p.1).1]⟩
    have him : |(ψ p - squareLatticePoint a p).im| ≤ L := by
      rw [sub_im, squareLatticePoint_im, abs_le]
      exact ⟨by linarith [hmem_ψ.2.1, (hcoord p.2).2], by linarith [hmem_ψ.2.2, (hcoord p.2).1]⟩
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)

end LatticeInjection

/-! ### 2. Square-Lattice Weierstrass Sigma Function -/

section SquareLatticeSigma

private lemma int_shift_eq {f : ℂ → ℝ} {t : ℂ} (h : ∀ z, f (z + t) = f z) (k : ℤ) (z : ℂ) :
    f (z + (k : ℂ) * t) = f z := by
  induction k using Int.induction_on generalizing z with
  | zero => simp
  | succ k ih => rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, h, ih]
  | pred k ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc]
    have hstep := h (z + (-k : ℤ) * t - t); rw [sub_add_cancel] at hstep; rw [← hstep, ih]

private def shiftedUnitTheta (z : ℂ) : ℂ := jacobiTheta₂ (z + (1 + I) / 2) I

private lemma differentiable_shiftedUnitTheta : Differentiable ℂ shiftedUnitTheta := fun z ↦
  (differentiableAt_jacobiTheta₂_fst (z + (1 + I) / 2) (by simp)).comp z
    (differentiableAt_id.add (differentiableAt_const _))

private lemma shiftedUnitTheta_add_one (z : ℂ) : shiftedUnitTheta (z + 1) = shiftedUnitTheta z := by
  simpa only [shiftedUnitTheta, add_right_comm] using jacobiTheta₂_add_left (z + (1 + I) / 2) I

private lemma shiftedUnitTheta_add_I (z : ℂ) :
    shiftedUnitTheta (z + I) = -cexp (2 * π - 2 * π * I * z) * shiftedUnitTheta z := by
  simp only [shiftedUnitTheta, show z + I + (1 + I) / 2 = z + (1 + I) / 2 + I by ring]
  rw [jacobiTheta₂_add_left']; congr 1
  rw [show -π * I * (I + 2 * (z + (1 + I) / 2)) = (2 * π - 2 * π * I * z) + (-π * I) by
      ring_nf; rw [I_sq]; ring,
    Complex.exp_add, show (-π * I : ℂ) = -(π * I) by ring, Complex.exp_neg,
    Complex.exp_pi_mul_I]; ring

private lemma shiftedUnitTheta_zero : shiftedUnitTheta 0 = 0 := by
  have h1 : jacobiTheta₂ ((1 + I) / 2) I = jacobiTheta₂ (-((1 + I) / 2) + I + 1) I := by
    congr 1; ring
  rw [jacobiTheta₂_add_left, jacobiTheta₂_add_left', jacobiTheta₂_neg_left,
    show -π * I * (I + 2 * -((1 + I) / 2)) = π * I by ring, Complex.exp_pi_mul_I, neg_one_mul] at h1
  have h2 : (2 : ℂ) * jacobiTheta₂ ((1 + I) / 2) I = 0 := by linear_combination h1
  simpa [shiftedUnitTheta] using (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma shiftedUnitTheta_ne_zero_at_half : shiftedUnitTheta (-((1 + I) / 2)) ≠ 0 := by
  rw [show shiftedUnitTheta (-((1 + I) / 2)) = jacobiTheta₂ 0 I by simp [shiftedUnitTheta]]
  have hts := (Complex.reCLM.hasSum (hasSum_jacobiTheta₂_term 0 (τ := I) (by simp))).tsum_eq
  have hre : (jacobiTheta₂ 0 I).re = ∑' n : ℤ, Real.exp (-π * (n : ℝ) ^ 2) := by
    rw [← Complex.reCLM_apply, ← hts]; refine tsum_congr fun n ↦ ?_
    simp only [Complex.reCLM_apply, jacobiTheta₂_term, mul_zero, zero_add]
    rw [show (π : ℂ) * I * (n : ℂ) ^ 2 * I = ((-π * (n : ℝ) ^ 2 : ℝ) : ℂ) by
      push_cast; linear_combination ((π : ℂ) * (n : ℂ) ^ 2) * I_sq,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hsumm : Summable (fun n : ℤ ↦ Real.exp (-π * (n : ℝ) ^ 2)) :=
    (summable_pow_mul_jacobiTheta₂_term_bound 0 zero_lt_one 0).of_nonneg_of_le
      (fun _ ↦ (Real.exp_pos _).le) fun n ↦ by
        simp only [pow_zero, one_mul, neg_mul]; exact Real.exp_le_exp.mpr (by ring_nf; exact le_rfl)
  have hpos : 0 < (jacobiTheta₂ 0 I).re := by
    rw [hre]; exact (Real.exp_pos _).trans_le (hsumm.le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le)
  intro h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

private lemma shiftedUnitTheta_add_int_eq_zero_iff (z : ℂ) (m n : ℤ) :
    shiftedUnitTheta (z + (m : ℂ) + (n : ℂ) * I) = 0 ↔ shiftedUnitTheta z = 0 := by
  have hm : ∀ k : ℤ, ∀ w : ℂ, shiftedUnitTheta (w + (k : ℂ)) = shiftedUnitTheta w := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ k ih =>
      intro w; rw [Int.cast_add, Int.cast_one, ← add_assoc, shiftedUnitTheta_add_one, ih]
    | pred k ih =>
      intro w; have h := shiftedUnitTheta_add_one (w + (-k : ℤ) - 1); rw [sub_add_cancel] at h
      rw [Int.cast_sub, Int.cast_one, ← add_sub_assoc, ← h, ih]
  have hn : ∀ k : ℤ, ∀ w : ℂ, shiftedUnitTheta (w + (k : ℂ) * I) = 0 ↔ shiftedUnitTheta w = 0 :=
    fun k ↦ by
      induction k using Int.induction_on with
      | zero => intro w; simp
      | succ k ih =>
        intro w; rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc,
          shiftedUnitTheta_add_I, mul_eq_zero,
          or_iff_right (neg_ne_zero.mpr (Complex.exp_ne_zero _)), ih]
      | pred k ih =>
        intro w; have h := shiftedUnitTheta_add_I (w + (-k : ℤ) * I - I); rw [sub_add_cancel] at h
        have hiff : shiftedUnitTheta (w + (-k : ℤ) * I) = 0 ↔
            shiftedUnitTheta (w + (-k : ℤ) * I - I) = 0 := by
          rw [h, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (Complex.exp_ne_zero _))]
        rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, ← add_sub_assoc, ← hiff, ih]
  rw [hn n (z + (m : ℂ)), hm m z]

private lemma shiftedUnitTheta_zeros_and_simple :
    (∀ z : ℂ, shiftedUnitTheta z = 0 ↔ ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * I) ∧
      analyticOrderNatAt shiftedUnitTheta 0 = 1 := by
  classical
  have han : AnalyticOnNhd ℂ shiftedUnitTheta Set.univ :=
    differentiable_shiftedUnitTheta.differentiableOn.analyticOnNhd isOpen_univ
  let Z : Set ℂ := {z ∈ closedBall (0 : ℂ) 3 | shiftedUnitTheta z = 0}
  have hZ_fin : Z.Finite := han.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ
    (mem_univ _) shiftedUnitTheta_ne_zero_at_half (isCompact_closedBall 0 3) (subset_univ _)
  obtain ⟨x₀, hx₀, hx₀Z⟩ := Set.not_subset.mp fun hsub ↦
    (Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 0)) ((hZ_fin.image Complex.re).subset hsub)
  obtain ⟨y₀, hy₀, hy₀Z⟩ := Set.not_subset.mp fun hsub ↦
    (Set.Ioo_infinite (by norm_num : (-1 / 2 : ℝ) < 0)) ((hZ_fin.image Complex.im).subset hsub)
  let z₀ : ℂ := (x₀ : ℂ) + (y₀ : ℂ) * I; let w₀ : ℂ := z₀ + 1 + I
  have hz₀_re : z₀.re = x₀ := by simp [z₀]
  have hz₀_im : z₀.im = y₀ := by simp [z₀]
  have hw₀_re : w₀.re = x₀ + 1 := by simp [w₀, z₀]
  have hw₀_im : w₀.im = y₀ + 1 := by simp [w₀, z₀]
  have hcb3 : ∀ u : ℂ, |u.re| ≤ 1 → |u.im| ≤ 1 → u ∈ ball (0 : ℂ) 3 := fun u h1 h2 ↦
    mem_ball_zero_iff.mpr ((Complex.norm_le_abs_re_add_abs_im u).trans_lt (by linarith))
  have hrect_sub : Rectangle z₀ w₀ ⊆ ball (0 : ℂ) 3 := fun z hz ↦ by
    rw [Rectangle, mem_reProdIm, uIcc_of_le (by linarith [hz₀_re, hw₀_re]),
      uIcc_of_le (by linarith [hz₀_im, hw₀_im])] at hz
    exact hcb3 z (abs_le.mpr ⟨by linarith [hz.1.1, hx₀.1], by linarith [hz.1.2, hx₀.2]⟩)
      (abs_le.mpr ⟨by linarith [hz.2.1, hy₀.1], by linarith [hz.2.2, hy₀.2]⟩)
  have hfr_ne : ∀ z ∈ frontier (Rectangle z₀ w₀), shiftedUnitTheta z ≠ 0 := fun z hz h0 ↦ by
    have hz_cb := ball_subset_closedBall (hrect_sub ((isClosed_rectangle z₀ w₀).frontier_subset hz))
    have hfr : z ∈ (Icc x₀ (x₀ + 1) ×ℂ ({y₀, y₀ + 1} : Set ℝ)) ∪
        (({x₀, x₀ + 1} : Set ℝ) ×ℂ Icc y₀ (y₀ + 1)) := by
      simpa [Complex.frontier_rectangle, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        uIcc_of_le (by linarith : x₀ ≤ x₀ + 1), uIcc_of_le (by linarith : y₀ ≤ y₀ + 1)] using hz
    rcases hfr with ⟨hre, him | him⟩ | ⟨hre | hre, him⟩
    · exact hy₀Z ⟨z, ⟨hz_cb, h0⟩, him⟩
    · have h0' : shiftedUnitTheta (z - I) = 0 :=
        (shiftedUnitTheta_add_int_eq_zero_iff (z - I) 0 1).mp (by simpa using h0)
      exact hy₀Z ⟨z - I, ⟨ball_subset_closedBall (hcb3 _
        (by rw [sub_re, I_re, sub_zero, abs_le]
            exact ⟨by linarith [hre.1, hx₀.1], by linarith [hre.2, hx₀.2]⟩)
        (by rw [sub_im, I_im, him, abs_le]; exact ⟨by linarith [hy₀.1], by linarith [hy₀.2]⟩)),
          h0'⟩, by rw [sub_im, I_im, him]; ring⟩
    · exact hx₀Z ⟨z, ⟨hz_cb, h0⟩, hre⟩
    · have h0' : shiftedUnitTheta (z - 1) = 0 := by
        rw [← shiftedUnitTheta_add_one (z - 1), sub_add_cancel]; exact h0
      exact hx₀Z ⟨z - 1, ⟨ball_subset_closedBall (hcb3 _
        (by rw [sub_re, one_re, hre, abs_le]; exact ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩)
        (by rw [sub_im, one_im, sub_zero, abs_le]
            exact ⟨by linarith [him.1, hy₀.1], by linarith [him.2, hy₀.2]⟩)), h0'⟩,
        by rw [sub_re, one_re, hre]; ring⟩
  let S : Finset ℂ := hZ_fin.toFinset
  have harg := TauCeti.Contour.argumentPrinciple_rectBoundary_of_analyticOnNhd
    (z := z₀) (w := w₀) (U := ball (0 : ℂ) 3) (S := S)
    (by linarith [hz₀_re, hw₀_re]) (by linarith [hz₀_im, hw₀_im]) isOpen_ball hrect_sub
    (han.mono (subset_univ _))
    (fun x hx h0 ↦ hZ_fin.mem_toFinset.mpr ⟨ball_subset_closedBall hx, h0⟩) hfr_ne
  have hcont_ld : ContinuousOn (logDeriv shiftedUnitTheta) (frontier (Rectangle z₀ w₀)) :=
    fun z hz ↦ ((han z (mem_univ z)).deriv.continuousAt.div
      (han z (mem_univ z)).differentiableAt.continuousAt (hfr_ne z hz)).continuousWithinAt
  have hint_eq : ∫ t in (0 : ℝ)..4, deriv (rectBoundary z₀ w₀) t •
      logDeriv shiftedUnitTheta (rectBoundary z₀ w₀ t) = 2 * π * I := by
    rw [Complex.integral_rectBoundary hcont_ld, hz₀_re, hz₀_im, hw₀_re, hw₀_im]
    have hld_one : ∀ u : ℂ,
        logDeriv shiftedUnitTheta (u + 1) = logDeriv shiftedUnitTheta u := fun u ↦ by
      simp only [logDeriv_apply, shiftedUnitTheta_add_one]
      have hd1 : HasDerivAt (fun w ↦ shiftedUnitTheta (w + 1))
          (deriv shiftedUnitTheta (u + 1)) u := by
        simpa [Function.comp_def] using (differentiable_shiftedUnitTheta (u + 1)).hasDerivAt.comp u
          ((hasDerivAt_id u).add_const (1 : ℂ))
      rw [hd1.unique (by simpa only [shiftedUnitTheta_add_one] using
        (differentiable_shiftedUnitTheta u).hasDerivAt)]
    have hld_I : ∀ u : ℂ, shiftedUnitTheta u ≠ 0 →
        logDeriv shiftedUnitTheta (u + I) = logDeriv shiftedUnitTheta u - 2 * π * I := fun u hu ↦ by
      have hd1 : HasDerivAt (fun w ↦ shiftedUnitTheta (w + I))
          (deriv shiftedUnitTheta (u + I)) u := by
        simpa [Function.comp_def] using (differentiable_shiftedUnitTheta (u + I)).hasDerivAt.comp u
          ((hasDerivAt_id u).add_const I)
      have hd_lin : HasDerivAt (fun w : ℂ ↦ 2 * π - 2 * π * I * w) (-2 * π * I) u := by
        simpa using (hasDerivAt_const u (2 * π : ℂ)).fun_sub
          ((hasDerivAt_id u).const_mul (2 * π * I))
      have hd2 := (hd_lin.cexp.fun_neg).fun_mul (differentiable_shiftedUnitTheta u).hasDerivAt
      simp only [logDeriv_apply, hd1.unique (by simpa [shiftedUnitTheta_add_I, mul_comm] using hd2),
        shiftedUnitTheta_add_I]
      field_simp [neg_ne_zero.mpr (Complex.exp_ne_zero _), hu]; ring
    have hvert : (∫ y : ℝ in y₀..(y₀ + 1), logDeriv shiftedUnitTheta ((x₀ + 1 : ℝ) + y * I)) =
        ∫ y : ℝ in y₀..(y₀ + 1), logDeriv shiftedUnitTheta (x₀ + y * I) :=
      intervalIntegral.integral_congr fun y _ ↦ by
        rw [show ((x₀ + 1 : ℝ) : ℂ) + (y : ℂ) * I = ((x₀ : ℂ) + (y : ℂ) * I) + 1 by
          push_cast; ring, hld_one]
    have hbot_mem : ∀ x ∈ uIcc x₀ (x₀ + 1),
        (x : ℂ) + (y₀ : ℂ) * I ∈ frontier (Rectangle z₀ w₀) := fun x hx ↦ by
      rw [Complex.frontier_rectangle, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
      exact Or.inl ⟨by simpa using hx, by simp⟩
    have hbot_int : IntervalIntegrable (fun x : ℝ ↦ logDeriv shiftedUnitTheta (x + y₀ * I))
        volume x₀ (x₀ + 1) :=
      (hcont_ld.comp ((Complex.continuous_ofReal.add continuous_const).continuousOn)
        hbot_mem).intervalIntegrable
    have htop_eq : Set.EqOn
        (fun x : ℝ ↦ logDeriv shiftedUnitTheta (x + ((y₀ + 1 : ℝ) : ℂ) * I))
        (fun x : ℝ ↦ logDeriv shiftedUnitTheta (x + y₀ * I) - 2 * π * I) (uIcc x₀ (x₀ + 1)) :=
      fun x hx ↦ by
        dsimp only
        rw [show (x : ℂ) + ((y₀ + 1 : ℝ) : ℂ) * I = ((x : ℂ) + (y₀ : ℂ) * I) + I by push_cast; ring]
        exact hld_I _ (hfr_ne _ (hbot_mem x hx))
    rw [hvert, intervalIntegral.integral_congr htop_eq,
      intervalIntegral.integral_sub hbot_int intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    simp only [add_sub_cancel_left, one_smul]; ring
  have hsum_one : ∑ s ∈ S with s ∈ Rectangle z₀ w₀, analyticOrderNatAt shiftedUnitTheta s = 1 := by
    rw [hint_eq] at harg
    have h2piI : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC := mul_left_cancel₀ h2piI (by simpa using harg.symm :
      (2 * π * I : ℂ) * ∑ s ∈ S with s ∈ Rectangle z₀ w₀,
        (analyticOrderNatAt shiftedUnitTheta s : ℂ) = (2 * π * I : ℂ) * 1)
    rw [← Nat.cast_sum] at hC; exact_mod_cast hC
  have hord_pos : ∀ u : ℂ,
      shiftedUnitTheta u = 0 → 1 ≤ analyticOrderNatAt shiftedUnitTheta u := fun u hu ↦ by
    have hne_top : analyticOrderAt shiftedUnitTheta u ≠ ⊤ := fun htop ↦
      shiftedUnitTheta_ne_zero_at_half (congrFun
        ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero u
          (fun z ↦ han z (mem_univ z))).mp htop) _)
    have hne_zero := fun h0 ↦ ((han u (mem_univ u)).analyticOrderAt_eq_zero.mp h0) hu
    rw [analyticOrderNatAt]
    lift analyticOrderAt shiftedUnitTheta u to ℕ using hne_top with k
    simpa [ENat.toNat_natCast] using
      Nat.one_le_iff_ne_zero.mpr fun h ↦ by subst h; exact hne_zero rfl
  have h0_mem_F : (0 : ℂ) ∈ S.filter (fun s ↦ s ∈ Rectangle z₀ w₀) := by
    refine Finset.mem_filter.mpr
      ⟨hZ_fin.mem_toFinset.mpr ⟨mem_closedBall_self (by norm_num), shiftedUnitTheta_zero⟩, ?_⟩
    rw [Rectangle, mem_reProdIm, uIcc_of_le (by linarith [hz₀_re, hw₀_re]),
      uIcc_of_le (by linarith [hz₀_im, hw₀_im])]
    simp only [zero_re, zero_im, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
    exact ⟨⟨by linarith [hx₀.1, hx₀.2], by linarith [hx₀.1, hx₀.2]⟩,
      ⟨by linarith [hy₀.1, hy₀.2], by linarith [hy₀.1, hy₀.2]⟩⟩
  refine ⟨fun z ↦ ⟨fun hz ↦ ?_, fun ⟨m, n, h⟩ ↦ by
    simpa [h] using (shiftedUnitTheta_add_int_eq_zero_iff 0 m n).mpr shiftedUnitTheta_zero⟩,
      le_antisymm (hsum_one ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0_mem_F)
        (hord_pos 0 shiftedUnitTheta_zero)⟩
  let m : ℤ := ⌊z.re - x₀⌋; let n : ℤ := ⌊z.im - y₀⌋; let w : ℂ := z - (m : ℂ) - (n : ℂ) * I
  have hw_rect : w ∈ Rectangle z₀ w₀ := by
    rw [Rectangle, mem_reProdIm, uIcc_of_le (by linarith [hz₀_re, hw₀_re]),
      uIcc_of_le (by linarith [hz₀_im, hw₀_im])]
    rw [show w.re = z.re - (m : ℝ) by simp [w], show w.im = z.im - (n : ℝ) by simp [w],
      hz₀_re, hw₀_re, hz₀_im, hw₀_im]
    exact ⟨⟨by linarith [Int.floor_le (z.re - x₀)], by linarith [Int.lt_floor_add_one (z.re - x₀)]⟩,
      ⟨by linarith [Int.floor_le (z.im - y₀)], by linarith [Int.lt_floor_add_one (z.im - y₀)]⟩⟩
  have hw_zero : shiftedUnitTheta w = 0 := (shiftedUnitTheta_add_int_eq_zero_iff w m n).mp
    ((show w + (m : ℂ) + (n : ℂ) * I = z by simp only [w]; ring).symm ▸ hz)
  have hw_eq : w = 0 := by
    by_contra hwne
    have hw_F : w ∈ S.filter (fun s ↦ s ∈ Rectangle z₀ w₀) := Finset.mem_filter.mpr
      ⟨hZ_fin.mem_toFinset.mpr ⟨ball_subset_closedBall (hrect_sub hw_rect), hw_zero⟩, hw_rect⟩
    have hsum_ge := Finset.add_le_sum (f := fun s ↦ analyticOrderNatAt shiftedUnitTheta s)
      (fun _ _ ↦ Nat.zero_le _) h0_mem_F hw_F (Ne.symm hwne)
    have h0_pos := hord_pos 0 shiftedUnitTheta_zero
    have hw_pos := hord_pos w hw_zero
    omega
  exact ⟨m, n, by linear_combination hw_eq⟩

/-- Square-lattice Weierstrass sigma function
`σ_a(z) = exp (π / 2 * (z / a) ^ 2 + π * I * (z / a)) * jacobiTheta₂ (z / a + (1 + I) / 2) I`,
an entire function with simple zeros precisely on `a (ℤ + I ℤ)` (`a > 0`). -/
def squareLatticeSigma (a : ℝ) (z : ℂ) : ℂ :=
  cexp ((π / 2 : ℂ) * (z / (a : ℂ)) ^ 2 + π * I * (z / (a : ℂ))) *
    jacobiTheta₂ (z / (a : ℂ) + (1 + I) / 2) I

/-- Definitional formula for `Complex.squareLatticeSigma`. -/
theorem squareLatticeSigma_def (a : ℝ) (z : ℂ) :
    squareLatticeSigma a z =
      cexp ((π / 2 : ℂ) * (z / (a : ℂ)) ^ 2 + π * I * (z / (a : ℂ))) *
        jacobiTheta₂ (z / (a : ℂ) + (1 + I) / 2) I := by rfl

/-- `Complex.squareLatticeSigma a` is an entire function. -/
theorem differentiable_squareLatticeSigma (a : ℝ) : Differentiable ℂ (squareLatticeSigma a) := by
  have hth := differentiable_shiftedUnitTheta
  change Differentiable ℂ (fun z : ℂ ↦
    cexp ((π / 2 : ℂ) * (z / (a : ℂ)) ^ 2 + π * I * (z / (a : ℂ))) * shiftedUnitTheta (z / (a : ℂ)))
  fun_prop

/-- Exact zero set of `Complex.squareLatticeSigma a` (`a > 0`): `σ_a(z) = 0` iff
`z ∈ a (ℤ + I ℤ)`. -/
theorem squareLatticeSigma_eq_zero_iff {a : ℝ} (ha : 0 < a) (z : ℂ) :
    squareLatticeSigma a z = 0 ↔ ∃ p : ℤ × ℤ, z = squareLatticePoint a p := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [squareLatticeSigma_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
  change shiftedUnitTheta (z / (a : ℂ)) = 0 ↔ _
  rw [shiftedUnitTheta_zeros_and_simple.1]
  exact ⟨fun ⟨m, n, h⟩ ↦ ⟨(m, n), by rw [squareLatticePoint, ← h, mul_div_cancel₀ z haC]⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.1, p.2, by rw [hp, squareLatticePoint, mul_div_cancel_left₀ _ haC]⟩⟩

/-- Exact `a (ℤ + I ℤ)`-periodicity of the Gaussian-weighted modulus of `squareLatticeSigma a`. -/
theorem norm_squareLatticeSigma_mul_exp_add_lattice {a : ℝ} (ha : 0 < a) (z : ℂ) (p : ℤ × ℤ) :
    ‖squareLatticeSigma a (z + squareLatticePoint a p)‖ *
        Real.exp (-(π / (2 * a ^ 2)) * ‖z + squareLatticePoint a p‖ ^ 2) =
      ‖squareLatticeSigma a z‖ * Real.exp (-(π / (2 * a ^ 2)) * ‖z‖ ^ 2) := by
  let u : ℂ → ℝ := fun w ↦
    ‖cexp ((π / 2 : ℂ) * w ^ 2 + π * I * w) * shiftedUnitTheta w‖ * Real.exp (-(π / 2) * ‖w‖ ^ 2)
  have hu1 : ∀ w : ℂ, u (w + 1) = u w := fun w ↦ by
    dsimp only [u]; rw [shiftedUnitTheta_add_one, norm_mul, norm_mul, Complex.norm_exp,
      Complex.norm_exp, mul_right_comm _ ‖shiftedUnitTheta w‖,
      mul_right_comm _ ‖shiftedUnitTheta w‖, ← Real.exp_add, ← Real.exp_add]; congr 2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [add_re, add_im, mul_re, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im,
      zero_div, I_re, I_im, one_re, one_im, pow_two, Complex.normSq_apply]; ring
  have huI : ∀ w : ℂ, u (w + I) = u w := fun w ↦ by
    dsimp only [u]; rw [shiftedUnitTheta_add_I, norm_mul, norm_mul, norm_mul, norm_neg,
      Complex.norm_exp, Complex.norm_exp, Complex.norm_exp, ← mul_assoc, ← Real.exp_add,
      mul_right_comm _ ‖shiftedUnitTheta w‖, mul_right_comm _ ‖shiftedUnitTheta w‖,
      ← Real.exp_add, ← Real.exp_add]; congr 2
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [add_re, add_im, sub_re, mul_re, mul_im, div_ofNat_re, div_ofNat_im, ofReal_re,
      ofReal_im, zero_div, I_re, I_im, re_ofNat, im_ofNat, pow_two, Complex.normSq_apply]; ring
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hre : ∀ w : ℂ, ‖squareLatticeSigma a w‖ * Real.exp (-(π / (2 * a ^ 2)) * ‖w‖ ^ 2) =
      u (w / (a : ℂ)) := fun w ↦ by
    dsimp only [u, squareLatticeSigma, shiftedUnitTheta]; congr 2
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le, div_pow]; field_simp [ha.ne']
  rw [hre, hre, show (z + squareLatticePoint a p) / (a : ℂ) =
      z / (a : ℂ) + (p.1 : ℂ) * 1 + (p.2 : ℂ) * I by
    rw [squareLatticePoint, add_div, mul_div_cancel_left₀ _ haC, mul_one, add_assoc],
    int_shift_eq huI p.2, int_shift_eq hu1 p.1]

private lemma deriv_squareLatticeSigma_zero_ne_zero {a : ℝ} (ha : 0 < a) :
    deriv (squareLatticeSigma a) 0 ≠ 0 := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hth_an : AnalyticOnNhd ℂ shiftedUnitTheta Set.univ :=
    differentiable_shiftedUnitTheta.differentiableOn.analyticOnNhd isOpen_univ
  have hth_ord : analyticOrderAt shiftedUnitTheta 0 = (1 : ℕ) := by
    have hne : analyticOrderAt shiftedUnitTheta 0 ≠ ⊤ := fun htop ↦
      shiftedUnitTheta_ne_zero_at_half (congrFun
        ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0
          (fun z ↦ hth_an z (mem_univ z))).mp htop) _)
    lift analyticOrderAt shiftedUnitTheta 0 to ℕ using hne with n hn
    have h1 := shiftedUnitTheta_zeros_and_simple.2
    rw [analyticOrderNatAt, ← hn, ENat.toNat_natCast] at h1; exact_mod_cast h1
  obtain ⟨g, hgan, hg0, hfg⟩ := (hth_an 0 (mem_univ 0)).analyticOrderAt_eq_natCast.mp hth_ord
  have hderiv_th0 : deriv shiftedUnitTheta 0 ≠ 0 := by
    have hd : HasDerivAt (fun z : ℂ ↦ (z - 0) ^ 1 • g z) (g 0) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).fun_mul hgan.differentiableAt.hasDerivAt
    rwa [(hd.congr_of_eventuallyEq hfg).deriv]
  have h1 : HasDerivAt (fun z : ℂ ↦ z / (a : ℂ)) (1 / (a : ℂ)) 0 :=
    (hasDerivAt_id (0 : ℂ)).div_const (a : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (π / 2 : ℂ) * (z / (a : ℂ)) ^ 2 + π * I * (z / (a : ℂ)))
      (π * I * (1 / (a : ℂ))) 0 := by
    simpa using ((h1.pow 2).const_mul (π / 2 : ℂ)).fun_add (h1.const_mul (π * I))
  have hth : HasDerivAt (fun z : ℂ ↦ shiftedUnitTheta (z / (a : ℂ)))
      (deriv shiftedUnitTheta 0 * (1 / (a : ℂ))) 0 := by
    simpa [Function.comp_def, zero_div] using
      (differentiable_shiftedUnitTheta (0 / (a : ℂ))).hasDerivAt.comp 0 h1
  have hd_sig : HasDerivAt (squareLatticeSigma a)
      (cexp ((π / 2 : ℂ) * ((0 : ℂ) / (a : ℂ)) ^ 2 + π * I * ((0 : ℂ) / (a : ℂ))) *
          (π * I * (1 / (a : ℂ))) * shiftedUnitTheta ((0 : ℂ) / (a : ℂ)) +
        cexp ((π / 2 : ℂ) * ((0 : ℂ) / (a : ℂ)) ^ 2 + π * I * ((0 : ℂ) / (a : ℂ))) *
          (deriv shiftedUnitTheta 0 * (1 / (a : ℂ)))) 0 := h2.cexp.fun_mul hth
  rw [hd_sig.deriv, zero_div, shiftedUnitTheta_zero]
  simpa [div_eq_mul_inv] using div_ne_zero hderiv_th0 haC

/-- Every lattice zero `squareLatticePoint a p` of `squareLatticeSigma a` (`a > 0`) is simple
(`analyticOrderAt = 1`). -/
theorem analyticOrderAt_squareLatticeSigma_lattice {a : ℝ} (ha : 0 < a) (p : ℤ × ℤ) :
    analyticOrderAt (squareLatticeSigma a) (squareLatticePoint a p) = 1 := by
  have hlim : ∀ w : ℂ, Tendsto (fun t : ℂ ↦
      ‖(squareLatticeSigma a (w + t) - squareLatticeSigma a w) / t‖ *
        Real.exp (-(π / (2 * a ^ 2)) * ‖w + t‖ ^ 2)) (𝓝[≠] 0)
      (𝓝 (‖deriv (squareLatticeSigma a) w‖ * Real.exp (-(π / (2 * a ^ 2)) * ‖w‖ ^ 2))) :=
    fun w ↦ by
      have hd : HasDerivAt (fun t ↦ squareLatticeSigma a (w + t))
          (deriv (squareLatticeSigma a) w) 0 := by
        simpa [Function.comp_def, add_zero] using
          (differentiable_squareLatticeSigma a (w + 0)).hasDerivAt.comp 0
            ((hasDerivAt_id (0 : ℂ)).const_add w)
      have hc : ContinuousAt
          (fun t : ℂ ↦ Real.exp (-(π / (2 * a ^ 2)) * ‖w + t‖ ^ 2)) 0 := by fun_prop
      exact ((hasDerivAt_iff_tendsto_slope.mp hd).congr fun t ↦ by simp [slope_def_field]).norm.mul
        (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  have h0z : squareLatticeSigma a 0 = 0 :=
    (squareLatticeSigma_eq_zero_iff ha 0).mpr ⟨(0, 0), by simp⟩
  have hpz : squareLatticeSigma a (squareLatticePoint a p) = 0 :=
    (squareLatticeSigma_eq_zero_iff ha _).mpr ⟨p, rfl⟩
  have hnorm : ‖deriv (squareLatticeSigma a) (squareLatticePoint a p)‖ *
      Real.exp (-(π / (2 * a ^ 2)) * ‖squareLatticePoint a p‖ ^ 2) =
      ‖deriv (squareLatticeSigma a) 0‖ := by
    simpa using tendsto_nhds_unique ((hlim (squareLatticePoint a p)).congr fun t ↦ by
      rw [hpz, h0z, sub_zero, sub_zero, zero_add, norm_div, norm_div, div_mul_eq_mul_div,
        div_mul_eq_mul_div, add_comm (squareLatticePoint a p) t,
        norm_squareLatticeSigma_mul_exp_add_lattice ha t p]) (hlim 0)
  have han_p := (differentiable_squareLatticeSigma a).differentiableOn.analyticOnNhd isOpen_univ
    (squareLatticePoint a p) (mem_univ _)
  exact han_p.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hpz fun h0 ↦ by
    rw [h0, norm_zero, zero_mul] at hnorm
    exact deriv_squareLatticeSigma_zero_ne_zero ha (norm_eq_zero.mp hnorm.symm)

/-- Nearest integer coordinates in the square lattice `a (ℤ + I ℤ)` to a complex number `z`. -/
def nearestSquareLattice (a : ℝ) (z : ℂ) : ℤ × ℤ :=
  (⌊z.re / a + 1 / 2⌋, ⌊z.im / a + 1 / 2⌋)

/-- Definitional formula for `Complex.nearestSquareLattice`. -/
theorem nearestSquareLattice_def (a : ℝ) (z : ℂ) :
    nearestSquareLattice a z = (⌊z.re / a + 1 / 2⌋, ⌊z.im / a + 1 / 2⌋) := by rfl

/-- Coordinatewise half-step bound for the displacement from `z` to its nearest square-lattice
point `squareLatticePoint a (nearestSquareLattice a z)`. -/
theorem norm_sub_nearestSquareLattice_re_im {a : ℝ} (ha : 0 < a) (z : ℂ) :
    |(z - squareLatticePoint a (nearestSquareLattice a z)).re| ≤ a / 2 ∧
      |(z - squareLatticePoint a (nearestSquareLattice a z)).im| ≤ a / 2 := by
  have hcoord : ∀ x : ℝ, |x - a * (⌊x / a + 1 / 2⌋ : ℝ)| ≤ a / 2 := fun x ↦ by
    have := Int.floor_le (x / a + 1 / 2); have := Int.lt_floor_add_one (x / a + 1 / 2)
    have hxa : x = a * (x / a) := (mul_div_cancel₀ x ha.ne').symm
    rw [abs_le]; constructor <;> nlinarith
  exact ⟨by simpa [sub_re, nearestSquareLattice] using hcoord z.re,
    by simpa [sub_im, nearestSquareLattice] using hcoord z.im⟩

/-- Every lattice point other than `nearestSquareLattice a z` lies at distance at least `a / 2`
from `z`. -/
theorem le_norm_sub_of_ne_nearestSquareLattice {a : ℝ} (ha : 0 < a) (z : ℂ) {p : ℤ × ℤ}
    (hp : p ≠ nearestSquareLattice a z) : a / 2 ≤ ‖z - squareLatticePoint a p‖ := by
  set q := nearestSquareLattice a z
  have hnr := norm_sub_nearestSquareLattice_re_im ha z
  have hcoord : ∀ {x : ℝ} {j k : ℤ}, j ≠ k → |x - a * (k : ℝ)| ≤ a / 2 →
      a / 2 ≤ |x - a * (j : ℝ)| := fun {x j k} hjk hxk ↦ by
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - (j : ℝ)| :=
      by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hjk))
    have h2 : a ≤ |a * (k : ℝ) - a * (j : ℝ)| := by
      rw [← mul_sub, abs_mul, abs_of_pos ha]; nlinarith
    have h3 : |a * (k : ℝ) - a * (j : ℝ)| ≤ |x - a * (j : ℝ)| + |x - a * (k : ℝ)| := by
      rw [show a * (k : ℝ) - a * (j : ℝ) = (x - a * (j : ℝ)) - (x - a * (k : ℝ)) by ring]
      exact abs_sub _ _
    linarith
  by_cases h1 : p.1 ≠ q.1
  · exact (hcoord h1 (by simpa [sub_re] using hnr.1)).trans_eq (by simp [sub_re]) |>.trans
      (Complex.abs_re_le_norm _)
  · exact (hcoord (fun h2 ↦ hp (Prod.ext (not_not.mp h1) h2))
      (by simpa [sub_im] using hnr.2)).trans_eq (by simp [sub_im]) |>.trans
      (Complex.abs_im_le_norm _)

/-- Uniform two-sided Gaussian-distance bounds for `Complex.squareLatticeSigma a` (`a > 0`)
relative to the nearest lattice zero `squareLatticePoint a (nearestSquareLattice a z)`. -/
theorem exists_two_sided_bounds_squareLatticeSigma {a : ℝ} (ha : 0 < a) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ z : ℂ,
      let p := nearestSquareLattice a z
      c₁ * ‖z - squareLatticePoint a p‖ * Real.exp ((π / (2 * a ^ 2)) * ‖z‖ ^ 2) ≤
        ‖squareLatticeSigma a z‖ ∧
      ‖squareLatticeSigma a z‖ ≤
        c₂ * ‖z - squareLatticePoint a p‖ * Real.exp ((π / (2 * a ^ 2)) * ‖z‖ ^ 2) := by
  let K : Set ℂ := {w : ℂ | |w.re| ≤ a / 2 ∧ |w.im| ≤ a / 2}
  have hK_compact : IsCompact K := by
    have hbox : K = Complex.measurableEquivRealProd ⁻¹'
        (Icc (-(a / 2)) (a / 2) ×ˢ Icc (-(a / 2)) (a / 2)) := by
      ext w
      simp only [K, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, abs_le,
        Complex.measurableEquivRealProd_apply]
    exact hbox ▸ Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
      (isCompact_Icc.prod isCompact_Icc)
  have hK_ne : K.Nonempty := ⟨0, by simp only [K, Set.mem_ofPred_eq, zero_re, zero_im, abs_zero]
                                    exact ⟨by positivity, by positivity⟩⟩
  have h0z : squareLatticeSigma a 0 = 0 :=
    (squareLatticeSigma_eq_zero_iff ha 0).mpr ⟨(0, 0), by simp⟩
  let q : ℂ → ℂ := dslope (squareLatticeSigma a) 0
  have hq_cont : Continuous q := continuous_iff_continuousAt.mpr fun w ↦ by
    by_cases hw : w = 0
    · subst hw; exact continuousAt_dslope_same.mpr (differentiable_squareLatticeSigma a 0)
    · exact (continuousAt_dslope_of_ne hw).mpr
        (differentiable_squareLatticeSigma a).continuous.continuousAt
  have hq_ne : ∀ w ∈ K, q w ≠ 0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0; simpa [q, dslope_same] using deriv_squareLatticeSigma_zero_ne_zero ha
    · rw [show q w = squareLatticeSigma a w / w by
        simp [q, dslope_of_ne _ hw0, slope_def_field, h0z]]
      refine div_ne_zero (fun h0 ↦ ?_) hw0
      obtain ⟨p, hp⟩ := (squareLatticeSigma_eq_zero_iff ha w).mp h0
      have hp0 : p = (0, 0) := by
        by_contra hpne; have hge := le_norm_sub_squareLatticePoint ha hpne
        rw [show squareLatticePoint a (0, 0) = 0 by simp, sub_zero, ← hp] at hge
        have ha1 : w.re ^ 2 ≤ (a / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (half_pos ha)]; exact hw.1)
        have ha2 : w.im ^ 2 ≤ (a / 2) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_pos (half_pos ha)]; exact hw.2)
        have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        nlinarith [norm_nonneg w]
      exact hw0 (by simp [hp, hp0])
  let φ : ℂ → ℝ := fun w ↦ ‖q w‖ * Real.exp (-(π / (2 * a ^ 2)) * ‖w‖ ^ 2)
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  obtain ⟨w_min, hw_minK, hmin⟩ := hK_compact.exists_isMinOn hK_ne hφ_cont.continuousOn
  obtain ⟨w_max, hw_maxK, hmax⟩ := hK_compact.exists_isMaxOn hK_ne hφ_cont.continuousOn
  refine ⟨φ w_min, mul_pos (norm_pos_iff.mpr (hq_ne w_min hw_minK)) (Real.exp_pos _),
    φ w_max, mul_pos (norm_pos_iff.mpr (hq_ne w_max hw_maxK)) (Real.exp_pos _), fun z ↦ ?_⟩
  set p := nearestSquareLattice a z; set w : ℂ := z - squareLatticePoint a p
  have hper : ‖squareLatticeSigma a z‖ * Real.exp (-(π / (2 * a ^ 2)) * ‖z‖ ^ 2) = φ w * ‖w‖ := by
    have h1 := norm_squareLatticeSigma_mul_exp_add_lattice ha w p
    rw [show w + squareLatticePoint a p = z by simp [w]] at h1
    have hqw : w * q w = squareLatticeSigma a w := by
      simpa [q, h0z] using sub_smul_dslope (squareLatticeSigma a) 0 w
    rw [h1, ← hqw, norm_mul]; dsimp only [φ]; ring
  have hexp_inv :
      Real.exp (-(π / (2 * a ^ 2)) * ‖z‖ ^ 2) * Real.exp ((π / (2 * a ^ 2)) * ‖z‖ ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hlo := mul_le_mul_of_nonneg_right
    (hper ▸ mul_le_mul_of_nonneg_right (hmin (norm_sub_nearestSquareLattice_re_im ha z))
      (norm_nonneg w))
    (Real.exp_pos ((π / (2 * a ^ 2)) * ‖z‖ ^ 2)).le
  have hhi := mul_le_mul_of_nonneg_right
    (hper ▸ mul_le_mul_of_nonneg_right (hmax (norm_sub_nearestSquareLattice_re_im ha z))
      (norm_nonneg w))
    (Real.exp_pos ((π / (2 * a ^ 2)) * ‖z‖ ^ 2)).le
  rw [mul_assoc ‖squareLatticeSigma a z‖, hexp_inv, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩

end SquareLatticeSigma

end Complex
