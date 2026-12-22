module

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Dirichlet
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import PaperLib.NumberTheory.DiophantineApproximation.Metric.InhomogeneousDuffinSchaeffer
import PaperLib.NumberTheory.DiophantineApproximation.Metric.LinearForm
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet
import TauCeti.NumberTheory.DiophantineApproximation.Kronecker

/-!
# Convergent Khintchine–Groshev Law, Nullity of Singular Matrices, and Base Cases

This module proves, under standard Lean axioms, the matrix slice volume bound, the convergent
inhomogeneous Khintchine–Groshev theorem, the Lebesgue nullity of inhomogeneously $1$-singular
matrices for all shift vectors $\bm{\gamma} \in \mathbb{R}^m$, the exact rational
characterization and zero Hausdorff dimension of $(1, 1)$ singular and very singular matrices,
Kronecker's full-measure / full-dimension base case at $\kappa = 0$, and the homogeneous Dirichlet
full-cube theorem.

## Main declarations

- `DiophantineApproximation.volume_unitCubeMat_affineResidual_lt_le`,
  `DiophantineApproximation.volume_inhomWellApproxMat_eq_zero`,
  `DiophantineApproximation.volume_inhomWellApproxMat_eq_zero_of_nonneg`,
  `DiophantineApproximation.IsConvergentApproxRate.volume_inhomWellApproxMat_eq_zero`: matrix slice
  volume estimate and convergent inhomogeneous Khintchine–Groshev theorem.
- `DiophantineApproximation.volume_inhomSingularMat_one_eq_zero`: Lebesgue nullity of
  $\mathbf{Sing}_{m,n}^{\bm{\gamma}}(1)$.
- `DiophantineApproximation.inhomSingularMat_one_one_zero_one`,
  `DiophantineApproximation.verySingularMat_one_one`,
  `DiophantineApproximation.dimH_inhomSingularMat_one_one_zero_one`,
  `DiophantineApproximation.dimH_verySingularMat_one_one`: $(1, 1)$ rational characterization and
  sharpness of the $mn > 1$ hypothesis in the singular Hausdorff dimension formula.
- `DiophantineApproximation.volume_diff_inhomSingularMat_zero_eq_zero`,
  `DiophantineApproximation.volume_inhomSingularMat_zero_eq_one`,
  `DiophantineApproximation.dimH_inhomSingularMat_zero_eq`,
  `DiophantineApproximation.psiDirichletMat_zero_const_mul_inv`: Kronecker $\kappa = 0$
  full-measure / full-dimension witness and homogeneous Dirichlet full-cube theorem.

## References

* Bing Li, Bo Wang, *Ramírez's problems and fibers on well approximable set of systems of affine
  forms*, arXiv:2504.02583 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti
open scoped ENNReal NNReal Topology Matrix.Norms.Elementwise DiophantineApproximation

namespace DiophantineApproximation

/-! ### Matrix Slice Volume Bounds and Convergent Inhomogeneous Khintchine–Groshev Theorem -/

private lemma volume_distInt_intMul_add_lt_inter_Ico_le {k : ℤ} (hk : k ≠ 0) (β r : ℝ) :
    volume {x ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((k : ℝ) * x + β) < r} ≤
      ENNReal.ofReal (2 * max r 0) := by
  rcases le_or_gt r 0 with hr | hr
  · have hemp : {x ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((k : ℝ) * x + β) < r} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x ⟨_, hx⟩ ↦
        (Real.distInt_nonneg _).not_gt (hx.trans_le hr)
    rw [hemp, measure_empty]; exact zero_le
  · rw [max_eq_left hr.le]
    have hpos : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
    rcases le_or_gt 0 k with hkn | hkn
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hkn
      have hn1 : 1 ≤ n := by simpa using hpos
      refine (measure_mono ?_).trans (volume_inhomResonantSet_inter_Ico_le (-β) (fun _ ↦ r) hn1)
      rintro x ⟨hx, hd⟩
      exact ⟨mem_inhomResonantSet.mpr ⟨hn1, by simpa [sub_neg_eq_add] using hd⟩, hx⟩
    · obtain ⟨n, hn_eq⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hkn.le)
      have hk_eq : k = -(n : ℤ) := neg_eq_iff_eq_neg.mp hn_eq
      subst hk_eq
      have hn1 : 1 ≤ n := by simpa using hpos
      refine (measure_mono ?_).trans (volume_inhomResonantSet_inter_Ico_le β (fun _ ↦ r) hn1)
      rintro x ⟨hx, hd⟩
      rw [Int.cast_neg, Int.cast_natCast, show -(n : ℝ) * x + β = -((n : ℝ) * x - β) by ring,
        Real.distInt_neg] at hd
      exact ⟨mem_inhomResonantSet.mpr ⟨hn1, hd⟩, hx⟩

private lemma volume_row_linear_distInt_lt_le {n : ℕ} {q : Fin n → ℤ} (hq : q ≠ 0) (γ₀ r : ℝ) :
    volume {w ∈ unitCubeVec n | Real.distInt ((∑ j, w j * (q j : ℝ)) - γ₀) < r} ≤
      ENNReal.ofReal (2 * max r 0) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hq
  have hn_ne : n ≠ 0 := fun h0 ↦ by subst h0; exact Fin.elim0 j₀
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) j₀
  have hmp : MeasurePreserving e volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) j₀
  let b : (Fin d → ℝ) → ℝ := fun z ↦ (∑ k : Fin d, z k * (q (j₀.succAbove k) : ℝ)) - γ₀
  let S : Set (ℝ × (Fin d → ℝ)) :=
    {p | p.1 ∈ Set.Ico (0 : ℝ) 1 ∧ p.2 ∈ unitCubeVec d ∧
      Real.distInt ((q j₀ : ℝ) * p.1 + b p.2) < r}
  have hS_meas : MeasurableSet S := by
    have hb : Continuous b := by fun_prop
    have hcont : Continuous (fun p : ℝ × (Fin d → ℝ) ↦ Real.distInt ((q j₀ : ℝ) * p.1 + b p.2)) :=
      Real.continuous_distInt.comp
        ((continuous_const.mul continuous_fst).add (hb.comp continuous_snd))
    exact (measurableSet_Ico.preimage measurable_fst).inter <|
      ((measurableSet_unitCubeVec d).preimage measurable_snd).inter
        (isOpen_lt hcont continuous_const).measurableSet
  have hpre : {w ∈ unitCubeVec (d + 1) | Real.distInt ((∑ j, w j * (q j : ℝ)) - γ₀) < r} =
      e ⁻¹' S := by
    ext w
    have hsum : (∑ j : Fin (d + 1), w j * (q j : ℝ)) - γ₀ =
        (q j₀ : ℝ) * w j₀ + b (j₀.removeNth w) := by
      rw [j₀.sum_univ_succAbove]; simp [b, Fin.removeNth]; ring
    have he1 : (e w).1 = w j₀ := rfl
    have he2 : (e w).2 = j₀.removeNth w := rfl
    simp only [mem_ofPred_eq, mem_unitCubeVec, mem_preimage, S, he1, he2, hsum]
    exact ⟨fun ⟨hw, hd⟩ ↦ ⟨hw j₀, fun k ↦ hw (j₀.succAbove k), hd⟩,
      fun ⟨hw0, hwk, hd⟩ ↦ ⟨fun j ↦ Fin.succAboveCases j₀ hw0 (fun k ↦ hwk k) j, hd⟩⟩
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, Measure.volume_eq_prod,
    Measure.prod_apply_symm hS_meas]
  calc ∫⁻ z : Fin d → ℝ, volume ((fun t : ℝ ↦ (t, z)) ⁻¹' S) ∂volume
      ≤ ∫⁻ _z in unitCubeVec d, ENNReal.ofReal (2 * max r 0) ∂volume := by
        rw [← lintegral_indicator (measurableSet_unitCubeVec d)]
        refine lintegral_mono fun z ↦ ?_
        by_cases hz : z ∈ unitCubeVec d
        · rw [indicator_of_mem hz]
          have hfib : (fun t : ℝ ↦ (t, z)) ⁻¹' S =
              {t ∈ Set.Ico (0 : ℝ) 1 | Real.distInt ((q j₀ : ℝ) * t + b z) < r} := by
            ext t; simp only [S, mem_preimage, mem_ofPred_eq, hz, true_and]
          rw [hfib]; exact volume_distInt_intMul_add_lt_inter_Ico_le hj₀ (b z) r
        · rw [indicator_of_notMem hz]
          have hemp : (fun t : ℝ ↦ (t, z)) ⁻¹' S = ∅ :=
            Set.eq_empty_iff_forall_notMem.mpr fun _ ht ↦ hz ht.2.1
          rw [hemp, measure_empty]
    _ = ENNReal.ofReal (2 * max r 0) := by rw [setLIntegral_const, volume_unitCubeVec, mul_one]

/-- Matrix slice volume bound on $[0, 1)^{m \times n}$: for every $m \ge 1$ and nonzero
$\bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\}$, the set of $A \in [0, 1)^{m \times n}$ satisfying
$\langle A\bm{q} - \bm{\gamma} \rangle < r$ has volume at most $(2 \max(r, 0))^m$. -/
theorem volume_unitCubeMat_affineResidual_lt_le {m n : ℕ} (hm : 1 ≤ m) (γ : Fin m → ℝ)
    {q : Fin n → ℤ} (hq : q ≠ 0) (r : ℝ) :
    volume {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < r} ≤
      ENNReal.ofReal ((2 * max r 0) ^ m) := by
  let R : Fin m → Set (Fin n → ℝ) := fun i ↦
    {w ∈ unitCubeVec n | Real.distInt ((∑ j, w j * (q j : ℝ)) - γ i) < r}
  have hmeas : MeasurableSet {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < r} :=
    (measurableSet_unitCubeMat m n).inter <|
      (isOpen_lt (continuous_distIntVec.comp
        ((continuous_affineResidual_pair q).comp (continuous_id.prodMk continuous_const)))
        continuous_const).measurableSet
  have hmp := Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin n) ℝ
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet]
  have hpre : Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℝ ⁻¹'
      {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < r} = Set.univ.pi R := by
    ext M
    simp only [mem_preimage, mem_ofPred_eq, mem_unitCubeMat, distIntVec_lt_iff hm,
      affineResidual_apply, Set.mem_univ_pi, R, mem_unitCubeVec]
    exact forall_and.symm
  rw [hpre, volume_pi, Measure.pi_pi]
  calc ∏ i : Fin m, volume (R i)
      ≤ ∏ _i : Fin m, ENNReal.ofReal (2 * max r 0) := by
        gcongr with i; exact volume_row_linear_distInt_lt_le hq (γ i) r
    _ = ENNReal.ofReal ((2 * max r 0) ^ m) := by
        rw [Finset.prod_const, Finset.card_fin, ENNReal.ofReal_pow (by positivity)]

/-- **Convergent inhomogeneous Khintchine–Groshev theorem** (under standard Lean axioms): if
$m \ge 1$ and $\sum_{q=1}^\infty q^{n-1} \max(\psi(q), 0)^m < \infty$, then
$\mu_{mn}(W_{m,n}^{\bm{\gamma}}(\psi)) = 0$ for every $\bm{\gamma} \in \mathbb{R}^m$. -/
theorem volume_inhomWellApproxMat_eq_zero {m n : ℕ} (hm : 1 ≤ m) (γ : Fin m → ℝ) {ψ : ℕ → ℝ}
    (hsum : Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (max (ψ q) 0) ^ m else 0)) :
    volume (inhomWellApproxMat m n γ ψ) = 0 := by
  let U : ℕ → Set (Matrix (Fin m) (Fin n) ℝ) := fun t ↦
    if 1 ≤ t then ⋃ q ∈ intVecSupShellFinset n t,
      {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < ψ t} else ∅
  have hsub : inhomWellApproxMat m n γ ψ ⊆ Filter.limsup U Filter.atTop := fun A hA ↦ by
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]; intro N
    obtain ⟨q, hgt, hd⟩ := infinite_intVec_iff_forall_exists_gt.mp hA.2.2 (max N 1)
    have ht1 : 1 ≤ intVecSupNorm q := by omega
    refine ⟨intVecSupNorm q, by omega, ?_⟩; simp only [U, ht1, ↓reduceIte]
    exact Set.mem_biUnion (mem_intVecSupShellFinset.mpr rfl) ⟨hA.1, hd⟩
  let C : ℝ := 2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (2 : ℝ) ^ m
  have hvol : ∀ t : ℕ, volume (U t) ≤ ENNReal.ofReal
      (C * (if 1 ≤ t then (t : ℝ) ^ (n - 1) * (max (ψ t) 0) ^ m else 0)) := fun t ↦ by
    by_cases ht : 1 ≤ t
    · simp only [U, ht, ↓reduceIte]
      calc volume (⋃ q ∈ intVecSupShellFinset n t,
              {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < ψ t})
          ≤ ∑ q ∈ intVecSupShellFinset n t,
              volume {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < ψ t} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _q ∈ intVecSupShellFinset n t, ENNReal.ofReal ((2 * max (ψ t) 0) ^ m) :=
            Finset.sum_le_sum fun q hq ↦ volume_unitCubeMat_affineResidual_lt_le hm γ
              (intVecSupNorm_pos_iff.mp ((mem_intVecSupShellFinset.mp hq).symm ▸ ht)) (ψ t)
        _ = ((intVecSupShellFinset n t).card : ℝ≥0∞) *
              ENNReal.ofReal ((2 * max (ψ t) 0) ^ m) := by simp
        _ ≤ ENNReal.ofReal (C * ((t : ℝ) ^ (n - 1) * (max (ψ t) 0) ^ m)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ((intVecSupShellFinset n t).card : ℝ) * (2 * max (ψ t) 0) ^ m
                ≤ (2 * (n : ℝ) * (3 : ℝ) ^ (n - 1) * (t : ℝ) ^ (n - 1)) *
                    ((2 : ℝ) ^ m * (max (ψ t) 0) ^ m) := by
                  rw [mul_pow]
                  exact mul_le_mul_of_nonneg_right (card_intVecSupShellFinset_le n ht)
                    (by positivity)
              _ = C * ((t : ℝ) ^ (n - 1) * (max (ψ t) 0) ^ m) := by dsimp [C]; ring
    · simp [U, ht]
  have htsum : ∑' t : ℕ, volume (U t) ≠ ⊤ :=
    ne_top_of_le_ne_top (hsum.mul_left C).tsum_ofReal_ne_top (_root_.tsum_le_tsum hvol)
  exact measure_mono_null hsub (measure_limsup_atTop_eq_zero htsum)

/-- Convergent inhomogeneous Khintchine–Groshev theorem for nonnegative rates $\psi(q) \ge 0$. -/
theorem volume_inhomWellApproxMat_eq_zero_of_nonneg {m n : ℕ} (hm : 1 ≤ m) (γ : Fin m → ℝ)
    {ψ : ℕ → ℝ} (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hsum : Summable (fun q : ℕ ↦ if 1 ≤ q then (q : ℝ) ^ (n - 1) * (ψ q) ^ m else 0)) :
    volume (inhomWellApproxMat m n γ ψ) = 0 :=
  volume_inhomWellApproxMat_eq_zero hm γ <| hsum.congr fun q ↦ by
    split_ifs with hq
    · rw [max_eq_left (hψ q hq)]
    · rfl

/-- Every rate $\psi \in \mathcal{C}_{m,n}$ has
$\mu_{mn}(W_{m,n}^{\bm{\gamma}}(\psi)) = 0$. -/
theorem IsConvergentApproxRate.volume_inhomWellApproxMat_eq_zero {m n : ℕ} (hm : 1 ≤ m)
    (γ : Fin m → ℝ) {ψ : ℕ → ℝ} (hψ : IsConvergentApproxRate m n ψ) :
    volume (inhomWellApproxMat m n γ ψ) = 0 :=
  volume_inhomWellApproxMat_eq_zero_of_nonneg hm γ hψ.1 hψ.2.2


/-! ### Lebesgue Nullity of Inhomogeneously $1$-Singular Matrices -/

/-- **Lebesgue nullity of inhomogeneously $1$-singular matrices** (under standard Lean axioms):
for all $m, n \ge 1$ and $\bm{\gamma} \in \mathbb{R}^m$,
$\mu_{mn}(\mathbf{Sing}_{m,n}^{\bm{\gamma}}(1)) = 0$. -/
theorem volume_inhomSingularMat_one_eq_zero {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (γ : Fin m → ℝ) : volume (inhomSingularMat m n γ 1) = 0 := by
  have hle_all : ∀ ε : ℝ, 0 < ε →
      volume (inhomSingularMat m n γ 1) ≤ ENNReal.ofReal ((3 : ℝ) ^ n * (2 : ℝ) ^ m * ε) := by
    intro ε hε
    let B : ℕ → Finset (Fin n → ℤ) := fun k ↦ (intVecSupBallFinset n (2 ^ k)).filter (· ≠ 0)
    let r : ℕ → ℝ := fun k ↦ (ε * ((2 ^ (k * n) : ℕ) : ℝ)⁻¹) ^ (1 / (m : ℝ))
    let F : ℕ → Set (Matrix (Fin m) (Fin n) ℝ) := fun k ↦
      ⋃ q ∈ B k, {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < r k}
    let G : ℕ → Set (Matrix (Fin m) (Fin n) ℝ) := fun K ↦ ⋂ k ≥ K, F k
    have hmono : Monotone G := fun _ _ hK _ hA ↦ by
      simp only [G, mem_iInter] at hA ⊢; exact fun k hk ↦ hA k (hK.trans hk)
    have hsub : inhomSingularMat m n γ 1 ⊆ ⋃ K : ℕ, G K := fun A hA ↦ by
      have hε_mem := mem_inhomSingularMat.mp hA ε hε
      obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hε_mem.2.2
      refine mem_iUnion.mpr ⟨T₀, mem_iInter₂.mpr fun k hk ↦ ?_⟩
      have hkn : T₀ ≤ 2 ^ (k * n) :=
        hk.trans ((Nat.le_mul_of_pos_right k hn).trans (Nat.le_of_lt Nat.lt_two_pow_self))
      obtain ⟨q, hq1, hqT, hd⟩ := hT₀ (2 ^ (k * n)) hkn
      have hq_ne : q ≠ 0 := fun h0 ↦ by
        rw [h0, intVecSupNorm_zero, Nat.zero_pow (by omega)] at hq1; omega
      have hq_le : intVecSupNorm q ≤ 2 ^ k := by
        by_contra hgt
        have hpow := Nat.pow_lt_pow_left (not_le.mp hgt) (by omega : n ≠ 0)
        rw [← pow_mul] at hpow; exact hpow.not_ge hqT
      have hr_pos : 0 < r k := by dsimp [r]; positivity
      have hr_pow : r k ^ m = ε * ((2 ^ (k * n) : ℕ) : ℝ)⁻¹ := by
        dsimp [r]; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
      have hd_lt : distIntVec (affineResidual A γ q) < r k := by
        by_contra hge
        have hpow := pow_le_pow_left₀ hr_pos.le (not_lt.mp hge) m
        rw [hr_pow] at hpow
        simp only [dirichletPowerRate_apply, Real.rpow_neg_one] at hd; linarith
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨mem_intVecSupBallFinset.mpr hq_le, hq_ne⟩)
        ⟨hε_mem.1, hd_lt⟩
    have hvolF : ∀ k : ℕ,
        volume (F k) ≤ ENNReal.ofReal ((3 : ℝ) ^ n * (2 : ℝ) ^ m * ε) := fun k ↦ by
      have hr_pos : 0 < r k := by dsimp [r]; positivity
      have hr_pow : r k ^ m = ε * ((2 ^ (k * n) : ℕ) : ℝ)⁻¹ := by
        dsimp [r]; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
      have hcard : ((B k).card : ℝ) ≤ (3 : ℝ) ^ n * ((2 ^ (k * n) : ℕ) : ℝ) := by
        have hnat : (B k).card ≤ 3 ^ n * 2 ^ (k * n) := by
          calc (B k).card ≤ (intVecSupBallFinset n (2 ^ k)).card := Finset.card_filter_le _ _
            _ = (2 * 2 ^ k + 1) ^ n := card_intVecSupBallFinset n (2 ^ k)
            _ ≤ (3 * 2 ^ k) ^ n :=
                Nat.pow_le_pow_left (by have := Nat.one_le_two_pow (n := k); omega) n
            _ = 3 ^ n * 2 ^ (k * n) := by rw [mul_pow, ← pow_mul]
        exact_mod_cast hnat
      calc volume (F k)
          ≤ ∑ q ∈ B k, volume {A ∈ unitCubeMat m n | distIntVec (affineResidual A γ q) < r k} :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _q ∈ B k, ENNReal.ofReal ((2 * max (r k) 0) ^ m) :=
            Finset.sum_le_sum fun q hq ↦
              volume_unitCubeMat_affineResidual_lt_le hm γ (Finset.mem_filter.mp hq).2 (r k)
        _ = ((B k).card : ℝ≥0∞) * ENNReal.ofReal ((2 * r k) ^ m) := by
            simp [max_eq_left hr_pos.le]
        _ ≤ ENNReal.ofReal ((3 : ℝ) ^ n * (2 : ℝ) ^ m * ε) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hpow_ne : ((2 ^ (k * n) : ℕ) : ℝ) ≠ 0 := by positivity
            calc ((B k).card : ℝ) * (2 * r k) ^ m
                ≤ ((3 : ℝ) ^ n * ((2 ^ (k * n) : ℕ) : ℝ)) * ((2 : ℝ) ^ m * r k ^ m) := by
                  rw [mul_pow]; exact mul_le_mul_of_nonneg_right hcard (by positivity)
              _ = (3 : ℝ) ^ n * (2 : ℝ) ^ m * ε := by rw [hr_pow]; field_simp [hpow_ne]
    calc volume (inhomSingularMat m n γ 1) ≤ volume (⋃ K : ℕ, G K) := measure_mono hsub
      _ = ⨆ K : ℕ, volume (G K) := hmono.measure_iUnion
      _ ≤ ENNReal.ofReal ((3 : ℝ) ^ n * (2 : ℝ) ^ m * ε) := iSup_le fun K ↦
          (measure_mono (iInter₂_subset K le_rfl)).trans (hvolF K)
  have htend : Tendsto (fun k : ℕ ↦
      ENNReal.ofReal ((3 : ℝ) ^ n * (2 : ℝ) ^ m * (1 / ((k : ℝ) + 1)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((3 : ℝ) ^ n * (2 : ℝ) ^ m))
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦
    hle_all (1 / ((k : ℝ) + 1)) (by positivity)) zero_le


/-! ### Base Cases and Sharpness Witnesses -/

private lemma rat_mem_verySingularMat_one_one {A : Matrix (Fin 1) (Fin 1) ℝ}
    (hA_cube : A ∈ unitCubeMat 1 1) {r : ℚ} (hr : A 0 0 = r) : A ∈ verySingularMat 1 1 := by
  rw [verySingularMat_def, mem_iUnion₂]
  refine ⟨2, one_lt_two, hA_cube, zero_mem_unitCubeVec 1, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop r.den] with T hT
  let q : Fin 1 → ℤ := fun _ ↦ (r.den : ℤ)
  have hnorm : intVecSupNorm q = r.den := by simp [intVecSupNorm_def, q]
  have hd0 : distIntVec (affineResidual A 0 q) = 0 := by
    rw [distIntVec_eq_zero_iff]; refine ⟨fun _ ↦ r.num, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp only [affineResidual_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.zero_apply, sub_zero, q, Int.cast_natCast]
    rw [hr, Rat.cast_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr r.pos.ne')]
  have hTR : (0 : ℝ) < T := by exact_mod_cast (r.pos.trans_le hT)
  refine ⟨q, by rw [hnorm, pow_one]; exact r.pos, by rw [hnorm, pow_one]; exact hT, ?_⟩
  rw [hd0, pow_one, dirichletPowerRate_apply]; positivity

/-- **One-dimensional homogeneous singular characterization** (under standard Lean axioms):
$\mathbf{Sing}_{1,1}^{\bm{0}}(1) = [0, 1) \cap \mathbb{Q}$ (under
`DiophantineApproximation.mat11Equiv`). -/
theorem inhomSingularMat_one_one_zero_one :
    inhomSingularMat 1 1 0 1 = {A ∈ unitCubeMat 1 1 | ∃ r : ℚ, A 0 0 = r} := by
  ext A; constructor
  · intro hA
    refine ⟨inhomSingularMat_subset_unitCubeMat 1 1 0 1 hA, ?_⟩
    by_contra hnot_rat
    have hξ : Irrational (A 0 0) := fun ⟨r, hr⟩ ↦ hnot_rat ⟨r, hr.symm⟩
    set ξ := A 0 0
    obtain ⟨T₀, hT₀⟩ :=
      Filter.eventually_atTop.mp (mem_inhomSingularMat.mp hA (1 / 4) (by positivity)).2.2
    obtain ⟨k₁, hk₁⟩ :=
      Filter.eventually_atTop.mp ((Real.tendsto_den_convergent hξ).eventually_ge_atTop (max T₀ 2))
    obtain ⟨k₂₀, hk₂₀⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_den_convergent hξ).eventually_gt_atTop ((ξ.convergent k₁).den))
    let k₂ : ℕ := max k₂₀ (k₁ + 1)
    have hk12 : k₁ < k₂ := by omega
    have hgt_den : (ξ.convergent k₁).den < (ξ.convergent k₂).den := hk₂₀ k₂ (le_max_left _ _)
    have hex_jump : ∃ k ∈ Finset.Ico k₁ k₂,
        (ξ.convergent k).den < (ξ.convergent (k + 1)).den := by
      by_contra hno; push Not at hno
      have hconst : ∀ j, k₁ ≤ j → j ≤ k₂ → (ξ.convergent j).den ≤ (ξ.convergent k₁).den := by
        intro j hj1 hj2; induction j with
        | zero =>
          obtain rfl : k₁ = 0 := by omega
          exact le_rfl
        | succ j ih =>
          rcases eq_or_lt_of_le hj1 with heq | hlt
          · rw [← heq]
          · exact (hno j (Finset.mem_Ico.mpr ⟨by omega, hj2⟩)).trans (ih (by omega) (by omega))
      exact hgt_den.not_ge (hconst k₂ hk12.le le_rfl)
    obtain ⟨k, hk_mem, hk_lt⟩ := hex_jump
    rw [Finset.mem_Ico] at hk_mem
    have hqk_ge : max T₀ 2 ≤ (ξ.convergent k).den :=
      (hk₁ k₁ le_rfl).trans (Real.monotone_den_convergent ξ hk_mem.1)
    let T : ℕ := (ξ.convergent (k + 1)).den - 1
    have hT_ge_qk : (ξ.convergent k).den ≤ T := by omega
    have hT_pos : 1 ≤ T := by omega
    obtain ⟨q, hq1, hqT, hd⟩ := hT₀ T ((le_max_left T₀ 2).trans (hqk_ge.trans hT_ge_qk))
    simp only [pow_one, dirichletPowerRate_apply, Real.rpow_neg_one] at hq1 hqT hd
    let d : ℕ := (q 0).natAbs
    have hd1 : 1 ≤ d := by simpa [d, intVecSupNorm_def] using hq1
    have hd_lt : d < (ξ.convergent (k + 1)).den := by
      have : d ≤ T := by simpa [d, intVecSupNorm_def] using hqT
      omega
    have hdist_eq : distIntVec (affineResidual A 0 q) = Real.distInt ((d : ℝ) * ξ) := by
      have h0 : distIntVec (affineResidual A 0 q) = Real.distInt (ξ * (q 0 : ℝ)) := by
        rw [distIntVec_def]
        simp [affineResidual_apply, ξ, Real.coe_toNNReal _ (Real.distInt_nonneg _)]
      rw [h0, mul_comm]
      rcases le_or_gt 0 (q 0) with hnn | hneg
      · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnn
        have hd_eq : d = a := by simp [d, ha]
        rw [ha, hd_eq]; push_cast; rfl
      · obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hneg.le)
        have hq0_eq : q 0 = -(a : ℤ) := neg_eq_iff_eq_neg.mp ha
        have hd_eq : d = a := by simp [d, hq0_eq]
        rw [hq0_eq, hd_eq, Int.cast_neg, Int.cast_natCast, neg_mul, Real.distInt_neg]
    have hlag := Real.abs_den_convergent_mul_sub_num_le_distInt (hξ.not_of_terminatedAt k) hd1 hd_lt
    have hcf := Real.one_div_lt_abs_sub_convergent hξ k
    have hqk_pos : (0 : ℝ) < (ξ.convergent k).den := by exact_mod_cast (ξ.convergent k).pos
    have hmul_err : |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| =
        ((ξ.convergent k).den : ℝ) * |ξ - ξ.convergent k| := by
      calc |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num|
          = |((ξ.convergent k).den : ℝ) * (ξ - ξ.convergent k)| := by
              rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hqk_pos.ne']
        _ = ((ξ.convergent k).den : ℝ) * |ξ - ξ.convergent k| := by
              rw [abs_mul, abs_of_pos hqk_pos]
    have hlow1 : 1 / (((ξ.convergent k).den : ℝ) + (ξ.convergent (k + 1)).den) <
        |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| := by
      rw [hmul_err]
      have h := mul_lt_mul_of_pos_left hcf hqk_pos
      field_simp [hqk_pos.ne'] at h ⊢; exact h
    have hsum_le : ((ξ.convergent k).den : ℝ) + (ξ.convergent (k + 1)).den ≤ 4 * (T : ℝ) := by
      exact_mod_cast (show (ξ.convergent k).den + (ξ.convergent (k + 1)).den ≤ 4 * T by omega)
    have hTR : (0 : ℝ) < T := by exact_mod_cast hT_pos
    have hlow_step : 1 / 4 * (T : ℝ)⁻¹ ≤
        1 / (((ξ.convergent k).den : ℝ) + (ξ.convergent (k + 1)).den) := by
      rw [show (1 / 4 : ℝ) * (T : ℝ)⁻¹ = 1 / (4 * (T : ℝ)) by field_simp]
      exact one_div_le_one_div_of_le (by positivity) hsum_le
    have hlow2 : 1 / 4 * (T : ℝ)⁻¹ < Real.distInt ((d : ℝ) * ξ) :=
      hlow_step.trans_lt (hlow1.trans_le hlag)
    rw [← hdist_eq] at hlow2; linarith
  · rintro ⟨hA_cube, r, hr⟩
    exact verySingularMat_subset_inhomSingularMat_one 1 1
      (rat_mem_verySingularMat_one_one hA_cube hr)

/-- **One-dimensional very singular characterization**:
$\mathbf{VSing}_{1,1}^{\bm{0}} = \mathbf{Sing}_{1,1}^{\bm{0}}(1) = [0, 1) \cap \mathbb{Q}$. -/
theorem verySingularMat_one_one :
    verySingularMat 1 1 = {A ∈ unitCubeMat 1 1 | ∃ r : ℚ, A 0 0 = r} :=
  Set.Subset.antisymm ((verySingularMat_subset_inhomSingularMat_one 1 1).trans
    inhomSingularMat_one_one_zero_one.subset)
    fun _ ⟨hA, _, hr⟩ ↦ rat_mem_verySingularMat_one_one hA hr

/-- Zero Hausdorff dimension of $\mathbf{Sing}_{1,1}^{\bm{0}}(1)$. -/
theorem dimH_inhomSingularMat_one_one_zero_one : dimH (inhomSingularMat 1 1 0 1) = 0 := by
  rw [inhomSingularMat_one_one_zero_one]
  refine Set.Countable.dimH_zero (((Set.countable_univ : (Set.univ : Set ℚ).Countable).image
    (fun r : ℚ ↦ mat11Equiv.symm (r : ℝ))).mono ?_)
  rintro A ⟨_, r, hr⟩
  refine ⟨r, mem_univ r, ?_⟩; ext i j; fin_cases i; fin_cases j; simp [hr]

/-- Zero Hausdorff dimension of $\mathbf{VSing}_{1,1}^{\bm{0}}$. -/
theorem dimH_verySingularMat_one_one : dimH (verySingularMat 1 1) = 0 := by
  rw [verySingularMat_one_one, ← inhomSingularMat_one_one_zero_one,
    dimH_inhomSingularMat_one_one_zero_one]

/-- **Kronecker full-measure base case at $\kappa = 0$**: for $m \ge 1$ and
$\bm{\gamma} \in [0, 1)^m$, almost every column vector $A \in [0, 1)^{m \times 1}$ belongs to
$\mathbf{Sing}_{m,1}^{\bm{\gamma}}(0)$. -/
theorem volume_diff_inhomSingularMat_zero_eq_zero {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (hγ : γ ∈ unitCubeVec m) : volume (unitCubeMat m 1 \ inhomSingularMat m 1 γ 0) = 0 := by
  let col0 : Matrix (Fin m) (Fin 1) ℝ ≃ᵐ (Fin m → ℝ) :=
    (Matrix.ofMeasurableEquiv (Fin m) (Fin 1) ℝ).symm.trans
      (MeasurableEquiv.piCongrRight fun _ ↦ MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving col0 volume volume := by
    have h1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin m) (Fin 1) ℝ).symm
      (Matrix.ofMeasurableEquiv (Fin m) (Fin 1) ℝ)
    have h2 : MeasurePreserving
        (MeasurableEquiv.piCongrRight fun _ : Fin m ↦ MeasurableEquiv.funUnique (Fin 1) ℝ)
        (Measure.pi fun _ : Fin m ↦ (volume : Measure (Fin 1 → ℝ)))
        (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)) :=
      measurePreserving_pi _ _ fun _ ↦ volume_preserving_funUnique (Fin 1) ℝ
    rw [volume_pi] at h1
    rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ ↦ volume from volume_pi]
    exact h2.comp h1
  let Bad : Set (Fin m → ℝ) :=
    {v | ¬ ∀ x : ℤ × (Fin m → ℤ), (x.1 : ℝ) + ∑ i, (x.2 i : ℝ) * v i = 0 → x = 0}
  have hBad_null : volume Bad = 0 := by
    simpa [Bad, ae_iff] using (ae_eq_zero_of_int_linearForm_eq_zero (ι := Fin m))
  have hsub : unitCubeMat m 1 \ inhomSingularMat m 1 γ 0 ⊆ col0 ⁻¹' Bad := by
    rintro A ⟨hA_cube, hA_not⟩
    by_contra hgood
    simp only [mem_preimage, Bad, mem_ofPred_eq, not_not] at hgood
    apply hA_not; rw [mem_inhomSingularMat]; intro ε hε
    refine ⟨hA_cube, hγ, ?_⟩
    let δ : ℝ := (ε / 2) ^ (1 / (m : ℝ))
    have hδ : 0 < δ := by dsimp [δ]; positivity
    have hδ_pow : δ ^ m = ε / 2 := by
      dsimp [δ]; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    obtain ⟨q₀, ⟨x, hx⟩, hq₀_gt⟩ :=
      (kronecker_approximation_nat (α := col0 A) hgood γ hδ).exists_gt 0
    filter_upwards [Filter.eventually_ge_atTop q₀] with T hT
    let q : Fin 1 → ℤ := fun _ ↦ (q₀ : ℤ)
    have hnorm : intVecSupNorm q = q₀ := by simp [intVecSupNorm_def, q]
    refine ⟨q, by rw [hnorm, pow_one]; omega, by rw [hnorm, pow_one]; exact hT, ?_⟩
    have hd_le : distIntVec (affineResidual A γ q) ≤ δ := by
      rw [distIntVec_le_iff hδ.le]; intro i
      have hcol : col0 A i = A i 0 := rfl
      have hres : affineResidual A γ q i - (x i : ℝ) =
          col0 A i * (q₀ : ℝ) - (x i : ℝ) - γ i := by
        simp only [affineResidual_apply, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, hcol, q, Int.cast_natCast]; ring
      calc Real.distInt (affineResidual A γ q i)
          ≤ |affineResidual A γ q i - (x i : ℝ)| := Real.distInt_le_abs_sub_int _ (x i)
        _ = |col0 A i * (q₀ : ℝ) - (x i : ℝ) - γ i| := by rw [hres]
        _ ≤ δ := hx i
    calc distIntVec (affineResidual A γ q) ^ m
        ≤ δ ^ m := pow_le_pow_left₀ (distIntVec_nonneg _) hd_le m
      _ = ε / 2 := hδ_pow
      _ < ε * dirichletPowerRate 0 T := by simp [dirichletPowerRate_apply]; linarith
  exact measure_mono_null hsub (hmp.quasiMeasurePreserving.preimage_null hBad_null)

/-- Full Lebesgue volume $\mu_m(\mathbf{Sing}_{m,1}^{\bm{\gamma}}(0)) = 1$ ($m \ge 1$,
$\bm{\gamma} \in [0, 1)^m$). -/
theorem volume_inhomSingularMat_zero_eq_one {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (hγ : γ ∈ unitCubeVec m) : volume (inhomSingularMat m 1 γ 0) = 1 := by
  apply le_antisymm
  · exact (measure_mono (inhomSingularMat_subset_unitCubeMat m 1 γ 0)).trans_eq
      (volume_unitCubeMat m 1)
  · calc (1 : ℝ≥0∞) = volume (unitCubeMat m 1) := (volume_unitCubeMat m 1).symm
      _ = volume (unitCubeMat m 1 ∩ inhomSingularMat m 1 γ 0 ∪
            unitCubeMat m 1 \ inhomSingularMat m 1 γ 0) := by rw [Set.inter_union_sdiff]
      _ ≤ volume (unitCubeMat m 1 ∩ inhomSingularMat m 1 γ 0) +
            volume (unitCubeMat m 1 \ inhomSingularMat m 1 γ 0) := measure_union_le _ _
      _ = volume (inhomSingularMat m 1 γ 0) := by
          rw [inter_eq_self_of_subset_right (inhomSingularMat_subset_unitCubeMat m 1 γ 0),
            volume_diff_inhomSingularMat_zero_eq_zero hm hγ, add_zero]

/-- Hausdorff dimension $\dim_{\mathrm{H}} \mathbf{Sing}_{m,1}^{\bm{\gamma}}(0) = m$ ($m \ge 1$,
$\bm{\gamma} \in [0, 1)^m$). -/
theorem dimH_inhomSingularMat_zero_eq {m : ℕ} (hm : 1 ≤ m) {γ : Fin m → ℝ}
    (hγ : γ ∈ unitCubeVec m) : dimH (inhomSingularMat m 1 γ 0) = m := by
  have hmH : μH[(m : ℝ)] (inhomSingularMat m 1 γ 0) = 1 := by
    have h := hausdorffMeasure_matrix_real m 1
    simp only [Nat.cast_one, mul_one] at h
    rw [h, volume_inhomSingularMat_zero_eq_one hm hγ]
  rw [← ENNReal.coe_natCast]
  refine dimH_of_hausdorffMeasure_ne_zero_ne_top ?_ ?_ <;>
    rw [NNReal.coe_natCast, hmH] <;> simp

/-- **Homogeneous Dirichlet full-cube theorem**: for all $m, n \ge 1$ and $c > 1$, every matrix
in $[0, 1)^{m \times n}$ belongs to $D_{m,n}^{\bm{0}}(T \mapsto c T^{-1})$. -/
theorem psiDirichletMat_zero_const_mul_inv {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {c : ℝ} (hc : 1 < c) :
    psiDirichletMat m n 0 (fun T ↦ c * (T : ℝ)⁻¹) = unitCubeMat m n := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  ext A; refine ⟨fun hA ↦ hA.1, fun hA ↦ ⟨hA, zero_mem_unitCubeVec m, ?_⟩⟩
  filter_upwards [Filter.eventually_ge_atTop 2] with T hT2
  have hTR : (1 : ℝ) < T := by exact_mod_cast (by omega : 1 < T)
  let Q : ℝ := (T : ℝ) ^ (1 / (n : ℝ))
  have hQ : 1 < Q := Real.one_lt_rpow hTR (by positivity)
  obtain ⟨y, x, hy0, hyQ, hx⟩ := Matrix.dirichlet_linearForms A hQ
  have hynorm_pos : 1 ≤ intVecSupNorm y ^ n := Nat.one_le_pow n _ (intVecSupNorm_pos_iff.mpr hy0)
  have hynorm_le : intVecSupNorm y ^ n ≤ T := by
    have hleR : ((intVecSupNorm y : ℝ) ^ n) ≤ (T : ℝ) := by
      obtain ⟨j, hj⟩ := exists_natAbs_eq_intVecSupNorm hy0
      have hjR : (intVecSupNorm y : ℝ) ≤ Q := by
        rw [← hj, Nat.cast_natAbs, Int.cast_abs]; exact hyQ j
      calc (intVecSupNorm y : ℝ) ^ n ≤ Q ^ n := pow_le_pow_left₀ (by positivity) hjR n
        _ = (T : ℝ) := by
            dsimp [Q]; rw [one_div, Real.rpow_inv_natCast_pow (by positivity) (by omega)]
    exact_mod_cast hleR
  have hd_le : distIntVec (affineResidual A 0 y) ≤ Q ^ (-(n : ℝ) / (m : ℝ)) := by
    rw [distIntVec_le_iff (by positivity)]; intro i
    calc Real.distInt (affineResidual A 0 y i)
        ≤ |affineResidual A 0 y i - (x i : ℝ)| := Real.distInt_le_abs_sub_int _ (x i)
      _ ≤ Q ^ (-(Fintype.card (Fin n) : ℝ) / Fintype.card (Fin m)) := by
          simpa [affineResidual_apply] using hx i
      _ = Q ^ (-(n : ℝ) / (m : ℝ)) := by simp
  have hpow : (Q ^ (-(n : ℝ) / (m : ℝ))) ^ m = (T : ℝ)⁻¹ := by
    dsimp [Q]
    rw [← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul (by positivity)]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show 1 / (n : ℝ) * (-(n : ℝ) / (m : ℝ) * (m : ℝ)) = -1 by field_simp [hm0, hn0],
      Real.rpow_neg_one]
  refine ⟨y, hynorm_pos, hynorm_le, ?_⟩
  calc distIntVec (affineResidual A 0 y) ^ m
      ≤ (Q ^ (-(n : ℝ) / (m : ℝ))) ^ m := pow_le_pow_left₀ (distIntVec_nonneg _) hd_le m
    _ = (T : ℝ)⁻¹ := hpow
    _ < c * (T : ℝ)⁻¹ := lt_mul_of_one_lt_left (by positivity) hc


end DiophantineApproximation
