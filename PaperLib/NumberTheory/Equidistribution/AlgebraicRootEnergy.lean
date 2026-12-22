module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Height.NumberField
public import PaperLib.Analysis.Fourier.LogPotentialEnergy

import Mathlib.Analysis.Real.Pi.Bounds
import PaperLib.Analysis.Fourier.LogPotentialPairing
import PaperLib.Analysis.Fourier.TrigPolyLift
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

/-!
# Algebraic-Root Mahler/Discriminant Bounds, Jensen Integrals, and Smeared Orbit Energy

Under standard Lean axioms, this module develops the logarithmic potential-theoretic machinery for
quantitative one-dimensional Galois-orbit equidistribution on $\mathbb{C}^\times$: algebraic-root
Mahler and discriminant bounds, unit-circle Jensen logarithmic potential integrals, smeared
Galois-orbit measures, signed logarithmic energy estimates, and mean-zero trigonometric polynomial
discrepancy bounds.

## Main definitions

- `PaperLib.TorusEquidistribution.unitCirclePlanarHaar`: pushforward of Haar probability measure
  on `UnitAddCircle` to `EuclideanSpace ℝ (Fin 2)` along
  `θ ↦ Complex.orthonormalBasisOneI.repr (fourier 1 θ)`.
- `PaperLib.TorusEquidistribution.smearedOrbitMeasure`: normalized uniform average of circles of
  radius `ε` centered at the complex roots of `minpoly ℚ ξ` in `EuclideanSpace ℝ (Fin 2)`.

## Main results

- `PaperLib.TorusEquidistribution.sum_abs_log_norm_aroots_le`: Mahler height bound on
  `∑ β, |Real.log ‖β‖|`.
- `PaperLib.TorusEquidistribution.sum_neg_log_norm_sub_aroots_le`: discriminant height bound on
  `∑ β, ∑ γ ≠ β, (-Real.log ‖β - γ‖)`.
- `PaperLib.TorusEquidistribution.integral_log_norm_sub_mul_fourier`,
  `PaperLib.TorusEquidistribution.integral_log_norm_sub_fourier`: Jensen circle integral formulas.
- `PaperLib.TorusEquidistribution.logSignedEnergy_smearedOrbitMeasure_le`: upper bound
  `4 * h(ξ) + (-Real.log ε) / d + 2 * ε` for the signed logarithmic energy between the smeared
  Galois-orbit measure and planar unit-circle Haar measure.
- `PaperLib.TorusEquidistribution.abs_aroots_avg_trigPolyEval_sub_le`: quantitative trigonometric
  polynomial conjugate-average discrepancy bound for nonzero algebraic numbers of height `≤ 1`.

## References

- C. D'Andrea, M. Narváez-Clauss, and M. Sombra, *Quantitative equidistribution of Galois orbits of
  small points in the $N$-dimensional torus*, Algebra & Number Theory **11** (2017), no. 7,
  1627–1654.
- C. Favre and J. Rivera-Letelier, *Équidistribution quantitative des points de petite hauteur sur
  la droite projective*, Math. Ann. **335** (2006), 311–361.
* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal

namespace PaperLib.TorusEquidistribution

/-! ### 1. Algebraic-root Mahler and discriminant bounds -/

section AlgebraicRoots

private lemma nodup_aroots_minpoly {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    ((minpoly ℚ ξ).aroots ℂ).Nodup :=
  Polynomial.nodup_roots ((minpoly.irreducible hξ.isIntegral).separable.map)

private lemma card_aroots_minpoly_eq {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    ((minpoly ℚ ξ).aroots ℂ).toFinset.card = (minpoly ℚ ξ).natDegree := by
  rw [Multiset.toFinset_card_of_nodup (nodup_aroots_minpoly hξ), Polynomial.aroots_def,
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots, Polynomial.natDegree_map]

private lemma card_aroots_minpoly_pos {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    0 < ((minpoly ℚ ξ).aroots ℂ).toFinset.card := by
  rw [card_aroots_minpoly_eq hξ]
  exact minpoly.natDegree_pos hξ.isIntegral

private lemma aroots_minpoly_ne_zero {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (hne : ξ ≠ 0) :
    ∀ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, β ≠ 0 := by
  intro β hβ h0
  subst h0
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at hβ
  have hc0 : (minpoly ℚ ξ).coeff 0 = 0 := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hβ.2
  have hassoc : Associated X (minpoly ℚ ξ) :=
    Polynomial.irreducible_X.associated_of_dvd (minpoly.irreducible hξ.isIntegral)
      (Polynomial.X_dvd_iff.mpr hc0)
  have hmin_eq : minpoly ℚ ξ = X :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hξ.isIntegral)
      Polynomial.monic_X hassoc.symm
  have hroot := minpoly.aeval ℚ ξ
  rw [hmin_eq, Polynomial.aeval_X] at hroot
  exact hne hroot

private lemma aroots_minpoly_val_eq_roots_primitiveMinpoly {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    (((minpoly ℚ ξ).aroots ℂ).toFinset).val =
      ((TauCeti.primitiveMinpoly ξ).map (Int.castRingHom ℂ)).roots := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly ξ
  have hlc_ne : ((P.leadingCoeff : ℚ) : ℂ) ≠ 0 := by
    exact_mod_cast (TauCeti.leadingCoeff_primitiveMinpoly_pos ξ).ne'
  have hmap_comp : Int.castRingHom ℂ = (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) :=
    Subsingleton.elim _ _
  have hP_eq : P.map (Int.castRingHom ℂ) =
      C ((P.leadingCoeff : ℚ) : ℂ) * (minpoly ℚ ξ).map (algebraMap ℚ ℂ) := by
    rw [hmap_comp, ← Polynomial.map_map, TauCeti.map_primitiveMinpoly hξ, Polynomial.map_mul,
      Polynomial.map_C]
    rfl
  rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (nodup_aroots_minpoly hξ),
    hP_eq, Polynomial.roots_C_mul _ hlc_ne, Polynomial.aroots_def]

private lemma log_max_one_norm_eq_posLog (z : ℂ) :
    Real.log (max 1 ‖z‖) = Real.posLog ‖z‖ := by
  rw [Real.posLog_apply]
  rcases le_total 1 ‖z‖ with hz | hz
  · rw [max_eq_right hz, max_eq_right (Real.log_nonneg hz)]
  · rw [max_eq_left hz, max_eq_left (Real.log_nonpos (norm_nonneg z) hz), Real.log_one]

private lemma log_leadingCoeff_add_sum_posLog_aroots {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    Real.log ((TauCeti.primitiveMinpoly ξ).leadingCoeff : ℝ) +
      ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, Real.posLog ‖β‖ =
      (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ) * NumberField.absLogHeight₁ ξ := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly ξ
  set P_C : ℂ[X] := P.map (Int.castRingHom ℂ)
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hmah : Real.log P_C.mahlerMeasure = (R.card : ℝ) * NumberField.absLogHeight₁ ξ := by
    have h := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ ξ
    rwa [TauCeti.mahlerMeasure_def ξ, ← card_aroots_minpoly_eq hξ] at h
  have hlc_pos : (0 : ℝ) < (P.leadingCoeff : ℝ) :=
    Int.cast_pos.mpr (TauCeti.leadingCoeff_primitiveMinpoly_pos ξ)
  have hlc_norm : ‖P_C.leadingCoeff‖ = (P.leadingCoeff : ℝ) := by
    rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _) P,
      Int.coe_castRingHom, Complex.norm_intCast, abs_of_pos hlc_pos]
  have hmah_prod : P_C.mahlerMeasure = (P.leadingCoeff : ℝ) * ∏ β ∈ R, max 1 ‖β‖ := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hlc_norm,
      ← aroots_minpoly_val_eq_roots_primitiveMinpoly hξ]
    rfl
  have hprod_pos : 0 < ∏ β ∈ R, max 1 ‖β‖ :=
    Finset.prod_pos fun β _ ↦ zero_lt_one.trans_le (le_max_left 1 ‖β‖)
  rw [hmah_prod, Real.log_mul hlc_pos.ne' hprod_pos.ne',
    Real.log_prod fun β _ ↦ (zero_lt_one.trans_le (le_max_left 1 ‖β‖)).ne'] at hmah
  simp_rw [log_max_one_norm_eq_posLog] at hmah
  exact hmah

private lemma log_leadingCoeff_primitiveMinpoly_nonneg (ξ : ℂ) :
    0 ≤ Real.log ((TauCeti.primitiveMinpoly ξ).leadingCoeff : ℝ) := by
  have hlc : (1 : ℤ) ≤ (TauCeti.primitiveMinpoly ξ).leadingCoeff :=
    TauCeti.leadingCoeff_primitiveMinpoly_pos ξ
  exact Real.log_nonneg (by exact_mod_cast hlc)

private lemma log_leadingCoeff_primitiveMinpoly_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    Real.log ((TauCeti.primitiveMinpoly ξ).leadingCoeff : ℝ) ≤
      (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ) * NumberField.absLogHeight₁ ξ := by
  have hsum_nn : 0 ≤ ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, Real.posLog ‖β‖ :=
    Finset.sum_nonneg fun _ _ ↦ Real.posLog_nonneg
  linarith [log_leadingCoeff_add_sum_posLog_aroots hξ]

private lemma sum_posLog_norm_aroots_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, Real.posLog ‖β‖ ≤
      (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ) * NumberField.absLogHeight₁ ξ := by
  linarith [log_leadingCoeff_add_sum_posLog_aroots hξ,
    log_leadingCoeff_primitiveMinpoly_nonneg ξ]

private lemma absLogHeight₁_nonneg_of_isAlgebraic {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    0 ≤ NumberField.absLogHeight₁ ξ := by
  have hmul_nn : 0 ≤ (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ) * NumberField.absLogHeight₁ ξ :=
    (log_leadingCoeff_primitiveMinpoly_nonneg ξ).trans (log_leadingCoeff_primitiveMinpoly_le hξ)
  nlinarith [show (0 : ℝ) < ((minpoly ℚ ξ).aroots ℂ).toFinset.card from
    Nat.cast_pos.mpr (card_aroots_minpoly_pos hξ)]

/-- **Mahler Height Bound on Conjugate Logarithmic Norms**: for any nonzero algebraic number
$\xi \in \mathbb{C}^\times$, the sum of $|\log \|\beta\||$ over all complex roots $\beta$ of
$\mathrm{minpoly}_{\mathbb{Q}}(\xi)$ is at most $2 \, \deg_{\mathbb{Q}}(\xi) \, h(\xi)$. -/
theorem sum_abs_log_norm_aroots_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (hne : ξ ≠ 0) :
    ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, |Real.log ‖β‖| ≤
      2 * (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ) * NumberField.absLogHeight₁ ξ := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly ξ
  set P_C : ℂ[X] := P.map (Int.castRingHom ℂ)
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hlc_pos : (0 : ℝ) < (P.leadingCoeff : ℝ) :=
    Int.cast_pos.mpr (TauCeti.leadingCoeff_primitiveMinpoly_pos ξ)
  have hlc_norm : ‖P_C.leadingCoeff‖ = (P.leadingCoeff : ℝ) := by
    rw [Polynomial.leadingCoeff_map_of_injective (RingHom.injective_int _) P,
      Int.coe_castRingHom, Complex.norm_intCast, abs_of_pos hlc_pos]
  have hc0_ge : (1 : ℝ) ≤ ‖P_C.coeff 0‖ := by
    rw [Polynomial.coeff_map, Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (TauCeti.coeff_zero_primitiveMinpoly_ne_zero hne)
  have hroots_prod : (P_C.roots.map fun a ↦ -a).prod = ∏ β ∈ R, (-β) := by
    rw [← aroots_minpoly_val_eq_roots_primitiveMinpoly hξ, Finset.prod_eq_multiset_prod]
  have heval0 : P_C.coeff 0 = P_C.leadingCoeff * ∏ β ∈ R, (-β) := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← hroots_prod]
    simpa [Polynomial.eval_multiset_prod, Multiset.map_map, Function.comp_def] using
      congrArg (Polynomial.eval 0) (IsAlgClosed.splits P_C).eq_prod_roots
  have hnorm0 : ‖P_C.coeff 0‖ = (P.leadingCoeff : ℝ) * ∏ β ∈ R, ‖β‖ := by
    rw [heval0, norm_mul, hlc_norm, norm_prod]; simp [norm_neg]
  have hprod_pos : 0 < ∏ β ∈ R, ‖β‖ :=
    Finset.prod_pos fun β hβ ↦ norm_pos_iff.mpr (aroots_minpoly_ne_zero hξ hne β hβ)
  have hlog_ge : -Real.log (P.leadingCoeff : ℝ) ≤ ∑ β ∈ R, Real.log ‖β‖ := by
    have hlog := Real.log_le_log zero_lt_one (hnorm0 ▸ hc0_ge)
    rw [Real.log_one, Real.log_mul hlc_pos.ne' hprod_pos.ne',
      Real.log_prod fun β hβ ↦ norm_ne_zero_iff.mpr (aroots_minpoly_ne_zero hξ hne β hβ)] at hlog
    linarith
  have hterm : ∀ β : ℂ, |Real.log ‖β‖| = 2 * Real.posLog ‖β‖ - Real.log ‖β‖ := fun β ↦ by
    rw [Real.posLog_apply]
    rcases le_total 0 (Real.log ‖β‖) with hlog | hlog
    · rw [abs_of_nonneg hlog, max_eq_right hlog]; ring
    · rw [abs_of_nonpos hlog, max_eq_left hlog]; ring
  have hsum_posLog := log_leadingCoeff_add_sum_posLog_aroots hξ
  have hlc_nn := log_leadingCoeff_primitiveMinpoly_nonneg ξ
  calc ∑ β ∈ R, |Real.log ‖β‖|
      = 2 * (∑ β ∈ R, Real.posLog ‖β‖) - ∑ β ∈ R, Real.log ‖β‖ := by
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ ≤ 2 * ((R.card : ℝ) * NumberField.absLogHeight₁ ξ - Real.log (P.leadingCoeff : ℝ)) +
          Real.log (P.leadingCoeff : ℝ) := by linarith
    _ ≤ 2 * (R.card : ℝ) * NumberField.absLogHeight₁ ξ := by linarith

/-- **Discriminant Height Bound on Conjugate Pairwise Separation**: for any algebraic number
$\xi \in \mathbb{C}$, the sum of $-\log \|\beta - \gamma\|$ over all ordered pairs of distinct
complex roots $(\beta, \gamma)$ of $\mathrm{minpoly}_{\mathbb{Q}}(\xi)$ is at most
$2 \, \deg_{\mathbb{Q}}(\xi)^2 \, h(\xi)$. -/
theorem sum_neg_log_norm_sub_aroots_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) :
    ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
        ∑ γ ∈ (((minpoly ℚ ξ).aroots ℂ).toFinset).erase β, (-Real.log ‖β - γ‖) ≤
      2 * (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ) ^ 2 * NumberField.absLogHeight₁ ξ := by
  set P : ℤ[X] := TauCeti.primitiveMinpoly ξ
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hlc_nn := log_leadingCoeff_primitiveMinpoly_nonneg ξ
  have hlc_le := log_leadingCoeff_primitiveMinpoly_le hξ
  have hh_nn := absLogHeight₁_nonneg_of_isAlgebraic hξ
  rcases le_or_gt R.card 1 with hcard1 | hcard2
  · have hzero : ∑ β ∈ R, ∑ γ ∈ R.erase β, (-Real.log ‖β - γ‖) = 0 :=
      Finset.sum_eq_zero fun β hβ ↦ by
        have herase : R.erase β = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hβ]; omega
        rw [herase, Finset.sum_empty]
    rw [hzero]; positivity
  · set d : ℕ := P.natDegree
    have hd_eq : d = R.card := by
      dsimp only [d]; rw [TauCeti.natDegree_primitiveMinpoly ξ, card_aroots_minpoly_eq hξ]
    have hdeg_C : (P.map (algebraMap ℤ ℂ)).natDegree = Fintype.card (Fin d) := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) P, Fintype.card_fin]
    obtain ⟨r, hr⟩ := (Polynomial.exists_isRootEnumeration_iff_splits hdeg_C).mpr
      (by simpa using IsAlgClosed.splits (P.map (algebraMap ℤ ℂ)))
    have hr_val : Finset.univ.val.map r = R.val := by
      rw [aroots_minpoly_val_eq_roots_primitiveMinpoly hξ, Polynomial.isRootEnumeration_iff] at *
      exact hr.symm
    have hr_img : Finset.univ.image r = R := by
      ext z; simpa [← Finset.mem_def] using congrArg (z ∈ ·) hr_val
    have hr_inj : Function.Injective r := fun i j hij ↦
      Finset.card_image_iff.mp (by rw [hr_img, Finset.card_univ, Fintype.card_fin, hd_eq])
        (Finset.mem_univ i) (Finset.mem_univ j) hij
    have herase : ∀ i : Fin d, R.erase (r i) = (Finset.univ.erase i).image r := fun i ↦ by
      rw [← hr_img]; ext z
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and, and_true]
      exact ⟨fun ⟨hne, a, ha⟩ ↦ ⟨a, fun h ↦ hne (ha ▸ congrArg r h), ha⟩,
        fun ⟨a, hne, ha⟩ ↦ ⟨fun h ↦ hne (hr_inj (ha.trans h)), a, ha⟩⟩
    have hprod_eq : ∏ β ∈ R, ∏ γ ∈ R.erase β, ‖β - γ‖ =
        ∏ i : Fin d, ∏ j ∈ Finset.Ioi i, ‖r i - r j‖ ^ 2 := by
      have h1 : ∏ β ∈ R, ∏ γ ∈ R.erase β, ‖β - γ‖ =
          ∏ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ := by
        rw [← hr_img, Finset.prod_image (fun i _ j _ hij ↦ hr_inj hij)]
        exact Finset.prod_congr rfl fun i _ ↦ by
          rw [hr_img, herase i, Finset.prod_image (fun a _ b _ hab ↦ hr_inj hab)]
      have h2 : ∀ i : Fin d, ∏ j ∈ Finset.univ.erase i, ‖r i - r j‖ =
          (∏ j ∈ Finset.Iio i, ‖r i - r j‖) * (∏ j ∈ Finset.Ioi i, ‖r i - r j‖) := fun i ↦ by
        have hu : Finset.univ.erase i = Finset.Iio i ∪ Finset.Ioi i := by
          ext j; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
        exact hu ▸ Finset.prod_union (Finset.disjoint_left.mpr fun j hj1 hj2 ↦
          ((Finset.mem_Iio.mp hj1).trans (Finset.mem_Ioi.mp hj2)).false)
      have hswap : (∏ i : Fin d, ∏ j ∈ Finset.Iio i, ‖r i - r j‖) =
          ∏ j : Fin d, ∏ i ∈ Finset.Ioi j, ‖r j - r i‖ := by
        have hl : ∀ i : Fin d, ∏ j ∈ Finset.Iio i, ‖r i - r j‖ =
            ∏ j : Fin d, if j < i then ‖r i - r j‖ else 1 := fun i ↦ by
          rw [← Finset.prod_filter]; congr 1; ext j; simp [Finset.mem_Iio]
        have hr' : ∀ j : Fin d, ∏ i ∈ Finset.Ioi j, ‖r j - r i‖ =
            ∏ i : Fin d, if j < i then ‖r i - r j‖ else 1 := fun j ↦ by
          rw [← Finset.prod_filter]
          exact Finset.prod_congr (by ext i; simp [Finset.mem_Ioi]) fun i _ ↦ norm_sub_rev _ _
        simp_rw [hl, hr']; exact Finset.prod_comm
      rw [h1]; simp_rw [h2, Finset.prod_mul_distrib, hswap]; rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by
        rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun j _ ↦ (sq _).symm
    have hlc_pos : (0 : ℝ) < (P.leadingCoeff : ℝ) :=
      Int.cast_pos.mpr (TauCeti.leadingCoeff_primitiveMinpoly_pos ξ)
    have hdiscr_norm : |(P.discr : ℝ)| =
        (P.leadingCoeff : ℝ) ^ (2 * d - 2) * ∏ β ∈ R, ∏ γ ∈ R.erase β, ‖β - γ‖ := by
      have h := congrArg norm (Polynomial.discr_eq_leadingCoeff_pow_mul_prod_roots_sub_sq hr)
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        abs_of_pos hlc_pos, norm_prod] at h
      rw [h, ← hprod_eq]
    have hdiscr_ge : (1 : ℝ) ≤ |(P.discr : ℝ)| := by
      exact_mod_cast Int.one_le_abs
        ((TauCeti.irreducible_primitiveMinpoly hξ).squarefree.discr_ne_zero)
    have hprod_pos : 0 < ∏ β ∈ R, ∏ γ ∈ R.erase β, ‖β - γ‖ :=
      Finset.prod_pos fun β _ ↦ Finset.prod_pos fun γ hγ ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm)
    have hlog_ge : (0 : ℝ) ≤ Real.log ((P.leadingCoeff : ℝ) ^ (2 * d - 2) *
        ∏ β ∈ R, ∏ γ ∈ R.erase β, ‖β - γ‖) := hdiscr_norm ▸ Real.log_nonneg hdiscr_ge
    rw [Real.log_mul (pow_pos hlc_pos _).ne' hprod_pos.ne', Real.log_pow,
      Real.log_prod fun β _ ↦ (Finset.prod_pos fun γ hγ ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm)).ne'] at hlog_ge
    have hterm_prod : ∀ β ∈ R,
        Real.log (∏ γ ∈ R.erase β, ‖β - γ‖) = ∑ γ ∈ R.erase β, Real.log ‖β - γ‖ := fun β _ ↦
      Real.log_prod fun γ hγ ↦
        norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hγ).symm)
    rw [Finset.sum_congr rfl hterm_prod] at hlog_ge
    have hlog_sum : (∑ β ∈ R, ∑ γ ∈ R.erase β, (-Real.log ‖β - γ‖)) ≤
        ((2 * d - 2 : ℕ) : ℝ) * Real.log (P.leadingCoeff : ℝ) := by
      simp_rw [Finset.sum_neg_distrib]; linarith
    have hd_le : ((2 * d - 2 : ℕ) : ℝ) ≤ 2 * (R.card : ℝ) := by
      rw [← hd_eq]; exact_mod_cast Nat.sub_le (2 * d) 2
    calc (∑ β ∈ R, ∑ γ ∈ R.erase β, (-Real.log ‖β - γ‖))
        ≤ ((2 * d - 2 : ℕ) : ℝ) * Real.log (P.leadingCoeff : ℝ) := hlog_sum
      _ ≤ (2 * (R.card : ℝ)) * ((R.card : ℝ) * NumberField.absLogHeight₁ ξ) :=
          mul_le_mul hd_le hlc_le hlc_nn (by positivity)
      _ = 2 * (R.card : ℝ) ^ 2 * NumberField.absLogHeight₁ ξ := by ring

end AlgebraicRoots

/-! ### 2. Unit-circle Jensen logarithmic potential integrals -/

section JensenIntegrals

private lemma integrable_log_norm_eval_unitAddCircle (p : ℂ[X]) :
    Integrable (fun θ : UnitAddCircle ↦ Real.log ‖p.eval (AddCircle.fourier 1 θ)‖) volume := by
  refine ⟨(Real.measurable_log.comp
    (p.continuous.comp (AddCircle.fourier 1).continuous).norm.measurable).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, ← UnitAddCircle.lintegral_preimage 0, zero_add]
  have hint := p.intervalIntegrable_mahlerMeasure.comp_mul_left (c := 2 * Real.pi)
    eNorm_ne_top eNorm_ne_top
  simp only [zero_div, div_self Real.two_pi_pos.ne',
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  refine lt_of_eq_of_lt (lintegral_congr fun x ↦ ?_) hint.2
  have hcoe : (AddCircle.fourier 1 (x : UnitAddCircle) : ℂ) = circleMap 0 1 (2 * Real.pi * x) := by
    rw [AddCircle.fourier_coe_apply, circleMap]
    simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, zero_add, one_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1; ring
  simp only [hcoe]

/-- Integrability of $\theta \mapsto \log \|a - \varepsilon e^{2\pi i \theta}\|$ on
`UnitAddCircle` for any $a \in \mathbb{C}$ and $\varepsilon > 0$. -/
theorem integrable_log_norm_sub_mul_fourier (a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun θ : UnitAddCircle ↦ Real.log ‖a -
        (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖) volume := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let p : ℂ[X] := C (-(ε : ℂ)) * (X + C (-a / (ε : ℂ)))
  have heval : ∀ u : ℂ, p.eval u = a - (ε : ℂ) * u := fun u ↦ by
    simp only [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hε0]; ring
  simpa only [heval] using integrable_log_norm_eval_unitAddCircle p

/-- **Jensen Circle Potential Formula**: for any $a \in \mathbb{C}$ and $\varepsilon > 0$,
$\int_{\mathbb{R}/\mathbb{Z}} \log \|a - \varepsilon e^{2\pi i \theta}\| \, d\theta =
\log \max(\|a\|, \varepsilon)$. -/
theorem integral_log_norm_sub_mul_fourier (a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ θ : UnitAddCircle, Real.log ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ =
        Real.log (max ‖a‖ ε) := by
  have hε0 : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  let p : ℂ[X] := C (-(ε : ℂ)) * (X + C (-a / (ε : ℂ)))
  have heval : ∀ u : ℂ, p.eval u = a - (ε : ℂ) * u := fun u ↦ by
    simp only [p, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    field_simp [hε0]; ring
  have hpre := AddCircle.intervalIntegral_preimage (T := (1 : ℝ)) 0
    (fun θ : UnitAddCircle ↦ Real.log ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖)
  rw [zero_add] at hpre
  have hint_eq : (∫ t in (0 : ℝ)..1,
      Real.log ‖a - (ε : ℂ) * (AddCircle.fourier 1 (t : UnitAddCircle) : ℂ)‖) =
      ∫ t in (0 : ℝ)..1, Real.log ‖p.eval (circleMap 0 1 (2 * Real.pi * t))‖ := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← heval]; congr 3
    rw [AddCircle.fourier_coe_apply, circleMap, zero_add, Complex.ofReal_one, div_one, one_mul]
    congr 1; push_cast; ring
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun θ : ℝ ↦ Real.log ‖p.eval (circleMap 0 1 θ)‖)
    (a := (0 : ℝ)) (b := 1) (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  simp only [mul_zero, mul_one] at hcomp
  rw [← hpre, hint_eq, hcomp]
  have hca : (2 * Real.pi)⁻¹ •
      ∫ θ in (0 : ℝ)..2 * Real.pi, Real.log ‖p.eval (circleMap 0 1 θ)‖ = p.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def]
  rw [hca]; dsimp only [p]
  rw [Polynomial.logMahlerMeasure_C_mul (neg_ne_zero.mpr hε0) (Polynomial.X_add_C_ne_zero _),
    Polynomial.logMahlerMeasure_X_add_C, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hε, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  rcases le_total ‖a‖ ε with haε | haε
  · have hpos0 : Real.posLog (‖a‖ / ε) = 0 := by
      rw [Real.posLog_eq_zero_iff, abs_of_nonneg (div_nonneg (norm_nonneg a) hε.le)]
      exact (div_le_one hε).mpr haε
    rw [hpos0, add_zero, max_eq_right haε]
  · have ha_pos : 0 < ‖a‖ := lt_of_lt_of_le hε haε
    have h1_le : 1 ≤ |‖a‖ / ε| := by
      rw [abs_of_nonneg (div_nonneg ha_pos.le hε.le)]; exact (one_le_div hε).mpr haε
    rw [Real.posLog_eq_log h1_le, Real.log_div ha_pos.ne' hε.ne', max_eq_left haε]; ring

/-- Integrability of $\theta \mapsto \log \|a - e^{2\pi i \theta}\|$ on `UnitAddCircle` for any
$a \in \mathbb{C}$. -/
theorem integrable_log_norm_sub_fourier (a : ℂ) :
    Integrable (fun θ : UnitAddCircle ↦ Real.log ‖a - (AddCircle.fourier 1 θ : ℂ)‖) volume := by
  simpa using integrable_log_norm_sub_mul_fourier a zero_lt_one

/-- Unit-radius Jensen circle potential integral:
$\int_{\mathbb{R}/\mathbb{Z}} \log \|a - e^{2\pi i \theta}\| \, d\theta = \log^+ \|a\|$. -/
theorem integral_log_norm_sub_fourier (a : ℂ) :
    ∫ θ : UnitAddCircle, Real.log ‖a - (AddCircle.fourier 1 θ : ℂ)‖ = Real.posLog ‖a‖ := by
  have h := integral_log_norm_sub_mul_fourier a zero_lt_one
  simp only [Complex.ofReal_one, one_mul] at h
  rw [h, ← log_max_one_norm_eq_posLog, max_comm]

end JensenIntegrals

/-! ### 3. Smeared Galois-orbit measure and planar unit-circle Haar measure -/

section SmearedMeasures

/-- Planar unit-circle Haar probability measure on `EuclideanSpace ℝ (Fin 2)`, defined as the
pushforward of `AddCircle.haarAddCircle` along
`θ ↦ Complex.orthonormalBasisOneI.repr (fourier 1 θ)`. -/
def unitCirclePlanarHaar : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (AddCircle.haarAddCircle : Measure UnitAddCircle).map
    (fun θ ↦ Complex.orthonormalBasisOneI.repr (AddCircle.fourier 1 θ))

/-- Definitional unfolding of `PaperLib.TorusEquidistribution.unitCirclePlanarHaar`. -/
theorem unitCirclePlanarHaar_def :
    unitCirclePlanarHaar =
      (AddCircle.haarAddCircle : Measure UnitAddCircle).map
        (fun θ ↦ Complex.orthonormalBasisOneI.repr (AddCircle.fourier 1 θ)) := by
  rfl

/-- Smeared Galois-orbit probability measure on `EuclideanSpace ℝ (Fin 2)` at radius `ε`, obtained
by replacing each root $\beta$ of `minpoly ℚ ξ` with a uniform circle of radius `ε` centered at
$\beta$. -/
def smearedOrbitMeasure (ξ : ℂ) (ε : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ≥0∞)⁻¹ •
    ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
      (AddCircle.haarAddCircle : Measure UnitAddCircle).map
        (fun θ ↦ Complex.orthonormalBasisOneI.repr (β + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)))

/-- Definitional unfolding of `PaperLib.TorusEquidistribution.smearedOrbitMeasure`. -/
theorem smearedOrbitMeasure_def (ξ : ℂ) (ε : ℝ) :
    smearedOrbitMeasure ξ ε =
      (((minpoly ℚ ξ).aroots ℂ).toFinset.card : ℝ≥0∞)⁻¹ •
        ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
          (AddCircle.haarAddCircle : Measure UnitAddCircle).map
            (fun θ ↦
              Complex.orthonormalBasisOneI.repr (β + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ))) := by
  rfl

private lemma volume_unitAddCircle_eq_haar :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  simp [AddCircle.volume_eq_smul_haarAddCircle]

private def rootCircleMap (β : ℂ) (ε : ℝ) (θ : UnitAddCircle) : EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr (β + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ))

private def rootCircleMeasure (β : ℂ) (ε : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (AddCircle.haarAddCircle : Measure UnitAddCircle).map (rootCircleMap β ε)

private lemma continuous_rootCircleMap (β : ℂ) (ε : ℝ) : Continuous (rootCircleMap β ε) :=
  Complex.orthonormalBasisOneI.repr.continuous.comp
    (continuous_const.add (continuous_const.mul (AddCircle.fourier 1).continuous))

private lemma measurable_rootCircleMap (β : ℂ) (ε : ℝ) : Measurable (rootCircleMap β ε) :=
  (continuous_rootCircleMap β ε).measurable

private lemma dist_rootCircleMap_eq (x : EuclideanSpace ℝ (Fin 2)) (β : ℂ) (ε : ℝ)
    (θ : UnitAddCircle) :
    dist x (rootCircleMap β ε θ) =
      ‖(Complex.orthonormalBasisOneI.repr.symm x - β) -
        (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ := by
  have hsub : x - rootCircleMap β ε θ =
      Complex.orthonormalBasisOneI.repr
        ((Complex.orthonormalBasisOneI.repr.symm x - β) -
          (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)) := by
    apply Complex.orthonormalBasisOneI.repr.symm.injective
    simp [rootCircleMap, sub_sub]
  rw [dist_eq_norm, hsub, Complex.orthonormalBasisOneI.repr.norm_map]

private lemma injective_rootCircleMap (β : ℂ) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (rootCircleMap β ε) := by
  intro θ₁ θ₂ h
  have h1 := Complex.orthonormalBasisOneI.repr.injective h
  have h2 : (ε : ℂ) * (AddCircle.fourier 1 θ₁ : ℂ) = (ε : ℂ) * (AddCircle.fourier 1 θ₂ : ℂ) :=
      add_left_cancel h1
  have h3 : (AddCircle.fourier 1 θ₁ : ℂ) = (AddCircle.fourier 1 θ₂ : ℂ) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hε) h2
  rw [AddCircle.fourier_one, AddCircle.fourier_one] at h3
  exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext h3)

private lemma rootCircleMeasure_zero_one_eq : rootCircleMeasure 0 1 = unitCirclePlanarHaar := by
  rw [rootCircleMeasure, unitCirclePlanarHaar_def]
  congr 1; ext θ i; simp [rootCircleMap]

private lemma isProbabilityMeasure_rootCircleMeasure (β : ℂ) (ε : ℝ) :
    IsProbabilityMeasure (rootCircleMeasure β ε) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_rootCircleMap β ε).aemeasurable).mpr
    inferInstance

private lemma rootCircleMeasure_singleton_eq_zero (β : ℂ) {ε : ℝ} (hε : ε ≠ 0)
    (x : EuclideanSpace ℝ (Fin 2)) : rootCircleMeasure β ε {x} = 0 := by
  rw [rootCircleMeasure,
    Measure.map_apply (measurable_rootCircleMap β ε) (measurableSet_singleton x)]
  by_cases hne : ∃ θ : UnitAddCircle, rootCircleMap β ε θ = x
  · obtain ⟨θ₀, rfl⟩ := hne
    have hpre : rootCircleMap β ε ⁻¹' {rootCircleMap β ε θ₀} = {θ₀} := by
      ext θ; simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact (injective_rootCircleMap β hε).eq_iff
    rw [hpre]; exact MeasureTheory.measure_singleton θ₀
  · push Not at hne
    have hpre : rootCircleMap β ε ⁻¹' {x} = ∅ := by
      ext θ; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact hne θ
    rw [hpre, measure_empty]

private lemma noAtoms_of_forall_singleton_eq_zero {X : Type*} [MeasurableSpace X]
    [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (hnull : ∀ x : X, μ {x} = 0) : NoAtoms μ := by
  refine NoAtoms.mk fun s hs ↦ ?_
  obtain ⟨b, hb_count, _, hb_basis⟩ := TopologicalSpace.exists_countable_basis X
  let b0 : Set (Set X) := {U ∈ b | μ (s ∩ U) = 0}
  have hb0_count : b0.Countable := hb_count.mono (Set.sep_subset _ _)
  let W : Set X := ⋃ U ∈ b0, U
  have hsW_null : μ (s ∩ W) = 0 := by
    rw [Set.inter_iUnion₂, measure_biUnion_null_iff hb0_count]; exact fun U hU ↦ hU.2
  have hsV_eq : μ (s ∩ Wᶜ) = μ s := by
    have hunion : s = (s ∩ W) ∪ (s ∩ Wᶜ) := by
      ext x; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hle : μ s ≤ μ (s ∩ W) + μ (s ∩ Wᶜ) := by
      conv_lhs => rw [hunion]
      exact measure_union_le _ _
    rw [hsW_null, zero_add] at hle; exact le_antisymm (measure_mono Set.inter_subset_left) hle
  have hsV_pos : 0 < μ (s ∩ Wᶜ) := hsV_eq.symm ▸ hs.pos
  have hsV_ne : (s ∩ Wᶜ).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, measure_empty] at hsV_pos
    exact (lt_irrefl (0 : ℝ≥0∞)) hsV_pos
  obtain ⟨x, hx⟩ := hsV_ne
  have hsub : s ∩ Wᶜ ⊆ {x} := by
    intro y hy; rw [Set.mem_singleton_iff]; by_contra hne
    obtain ⟨u, v, hu_open, hv_open, hxu, hyv, huv⟩ := t2_separation (Ne.symm hne)
    obtain ⟨b1, hb1_mem, hxb1, hb1u⟩ := hb_basis.mem_nhds_iff.mp (hu_open.mem_nhds hxu)
    obtain ⟨b2, hb2_mem, hyb2, hb2v⟩ := hb_basis.mem_nhds_iff.mp (hv_open.mem_nhds hyv)
    have hb2_meas : MeasurableSet (s ∩ b2) :=
      hs.measurableSet.inter (hb_basis.isOpen hb2_mem).measurableSet
    have hb1_eq : μ (s ∩ b1) = μ s :=
      (hs.measure_eq_zero_or_eq' (s ∩ b1) Set.inter_subset_left
        (hs.measurableSet.inter (hb_basis.isOpen hb1_mem).measurableSet)).resolve_left
        fun h0 ↦ hx.2 (Set.mem_biUnion ⟨hb1_mem, h0⟩ hxb1)
    have hb2_eq : μ (s ∩ b2) = μ s :=
      (hs.measure_eq_zero_or_eq' (s ∩ b2) Set.inter_subset_left hb2_meas).resolve_left
        fun h0 ↦ hy.2 (Set.mem_biUnion ⟨hb2_mem, h0⟩ hyb2)
    have hdisj : Disjoint (s ∩ b1) (s ∩ b2) :=
      Disjoint.mono Set.inter_subset_right Set.inter_subset_right (huv.mono hb1u hb2v)
    have hadd : μ s + μ s ≤ μ s := by
      calc μ s + μ s = μ (s ∩ b1) + μ (s ∩ b2) := by rw [hb1_eq, hb2_eq]
        _ = μ ((s ∩ b1) ∪ (s ∩ b2)) := (measure_union hdisj hb2_meas).symm
        _ ≤ μ s := measure_mono (Set.union_subset Set.inter_subset_left Set.inter_subset_left)
    have htop : μ s ≠ ⊤ := measure_ne_top μ s
    have htoReal_le := ENNReal.toReal_mono htop hadd
    rw [ENNReal.toReal_add htop htop] at htoReal_le
    linarith [ENNReal.toReal_pos hs.pos.ne' htop]
  have hle0 : μ s ≤ 0 := (hsV_eq.symm.le.trans (measure_mono hsub)).trans (hnull x).le
  exact not_lt_of_ge hle0 hs.pos

/-- `unitCirclePlanarHaar` is a probability measure on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isProbabilityMeasure_unitCirclePlanarHaar : IsProbabilityMeasure unitCirclePlanarHaar := by
  rw [← rootCircleMeasure_zero_one_eq]; exact isProbabilityMeasure_rootCircleMeasure 0 1

/-- `unitCirclePlanarHaar` has no atoms. -/
theorem noAtoms_unitCirclePlanarHaar : NoAtoms unitCirclePlanarHaar := by
  have : IsProbabilityMeasure unitCirclePlanarHaar := isProbabilityMeasure_unitCirclePlanarHaar
  refine noAtoms_of_forall_singleton_eq_zero unitCirclePlanarHaar fun x ↦ ?_
  rw [← rootCircleMeasure_zero_one_eq]; exact rootCircleMeasure_singleton_eq_zero 0 one_ne_zero x

/-- Every `unitCirclePlanarHaar`-almost-every point has Euclidean norm `1`. -/
theorem ae_norm_eq_one_unitCirclePlanarHaar : ∀ᵐ x ∂unitCirclePlanarHaar, ‖x‖ = 1 := by
  rw [unitCirclePlanarHaar_def,
    ae_map_iff (by fun_prop : Measurable fun θ : UnitAddCircle ↦
      Complex.orthonormalBasisOneI.repr (AddCircle.fourier 1 θ)).aemeasurable
      (measurableSet_eq_fun continuous_norm.measurable measurable_const)]
  exact ae_of_all _ fun θ ↦ by
    rw [Complex.orthonormalBasisOneI.repr.norm_map, AddCircle.fourier_one, Circle.norm_coe]

/-- `unitCirclePlanarHaar` is supported inside `Metric.closedBall 0 R` for any `1 ≤ R`. -/
theorem unitCirclePlanarHaar_compl_closedBall_eq_zero {R : ℝ} (hR : 1 ≤ R) :
    unitCirclePlanarHaar (Metric.closedBall 0 R)ᶜ = 0 :=
  ae_iff.mp (ae_norm_eq_one_unitCirclePlanarHaar.mono fun x hx ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, hx] using hR)

/-- For any algebraic `ξ : ℂ`, `smearedOrbitMeasure ξ ε` is a probability measure. -/
theorem isProbabilityMeasure_smearedOrbitMeasure {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (ε : ℝ) :
    IsProbabilityMeasure (smearedOrbitMeasure ξ ε) := by
  refine ⟨?_⟩
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hsum : (∑ β ∈ R, rootCircleMeasure β ε) Set.univ = (R.card : ℝ≥0∞) := by
    rw [sum_apply]
    simp only [fun β ↦ (isProbabilityMeasure_rootCircleMeasure β ε).measure_univ,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [smearedOrbitMeasure_def]
  change ((R.card : ℝ≥0∞)⁻¹ • ∑ β ∈ R, rootCircleMeasure β ε) Set.univ = 1
  rw [smul_apply, smul_eq_mul, hsum]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (card_aroots_minpoly_pos hξ).ne')
    (ENNReal.natCast_ne_top _)

/-- For any `ξ : ℂ` and `0 < ε`, `smearedOrbitMeasure ξ ε` has no atoms. -/
theorem noAtoms_smearedOrbitMeasure (ξ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    NoAtoms (smearedOrbitMeasure ξ ε) := by
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hfin : IsFiniteMeasure (smearedOrbitMeasure ξ ε) := by
    refine ⟨?_⟩
    by_cases hR0 : R.card = 0
    · rw [smearedOrbitMeasure_def]
      change ((R.card : ℝ≥0∞)⁻¹ • ∑ β ∈ R, rootCircleMeasure β ε) Set.univ < ⊤
      simp [Finset.card_eq_zero.mp hR0]
    · have hsum : (∑ β ∈ R, rootCircleMeasure β ε) Set.univ = (R.card : ℝ≥0∞) := by
        rw [sum_apply]
        simp only [fun β ↦ (isProbabilityMeasure_rootCircleMeasure β ε).measure_univ,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [smearedOrbitMeasure_def]
      change ((R.card : ℝ≥0∞)⁻¹ • ∑ β ∈ R, rootCircleMeasure β ε) Set.univ < ⊤
      rw [smul_apply, smul_eq_mul, hsum,
        ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hR0) (ENNReal.natCast_ne_top _)]
      exact ENNReal.one_lt_top
  refine noAtoms_of_forall_singleton_eq_zero (smearedOrbitMeasure ξ ε) fun x ↦ ?_
  rw [smearedOrbitMeasure_def]
  change ((R.card : ℝ≥0∞)⁻¹ • ∑ β ∈ R, rootCircleMeasure β ε) {x} = 0
  rw [smul_apply, smul_eq_mul, sum_apply]
  simp [rootCircleMeasure_singleton_eq_zero _ hε.ne' x]

/-- `smearedOrbitMeasure ξ ε` is supported in `Metric.closedBall 0 R` whenever every root
$\beta$ of `minpoly ℚ ξ` satisfies `‖β‖ + |ε| ≤ R`. -/
theorem smearedOrbitMeasure_compl_closedBall_eq_zero (ξ : ℂ) (ε : ℝ) {R : ℝ}
    (hR : ∀ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, ‖β‖ + |ε| ≤ R) :
    smearedOrbitMeasure ξ ε (Metric.closedBall 0 R)ᶜ = 0 := by
  set roots : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  rw [smearedOrbitMeasure_def]
  change ((roots.card : ℝ≥0∞)⁻¹ • ∑ β ∈ roots, rootCircleMeasure β ε) (Metric.closedBall 0 R)ᶜ = 0
  rw [smul_apply, smul_eq_mul, sum_apply]
  have hzero : ∀ β ∈ roots, rootCircleMeasure β ε (Metric.closedBall 0 R)ᶜ = 0 := fun β hβ ↦ by
    rw [rootCircleMeasure, Measure.map_apply (measurable_rootCircleMap β ε)
      Metric.isClosed_closedBall.measurableSet.compl]
    have hpre : rootCircleMap β ε ⁻¹' (Metric.closedBall 0 R)ᶜ = ∅ := by
      ext θ; simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        Set.mem_empty_iff_false, iff_false, not_not, rootCircleMap,
        Complex.orthonormalBasisOneI.repr.norm_map]
      calc ‖β + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ≤
          ‖β‖ + ‖(ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ :=
            norm_add_le _ _
        _ = ‖β‖ + |ε| := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, AddCircle.fourier_one,
                Circle.norm_coe,
              mul_one]
        _ ≤ R := hR β hβ
    rw [hpre, measure_empty]
  rw [Finset.sum_eq_zero hzero, mul_zero]

private lemma sfinite_finset_sum {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) [∀ i, SFinite (μ i)] :
    SFinite (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; infer_instance
  | @insert a t ha ih => rw [Finset.sum_insert ha]; infer_instance

private lemma prod_finset_sum_left {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) (ν : Measure β) [SFinite ν] [∀ i, SFinite (μ i)] :
    (∑ i ∈ s, μ i).prod ν = ∑ i ∈ s, (μ i).prod ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have := sfinite_finset_sum t μ
    rw [Finset.sum_insert ha, Measure.add_prod, Finset.sum_insert ha, ih]

private lemma prod_finset_sum_right {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (s : Finset ι) (ν : ι → Measure β) [SFinite μ] [∀ i, SFinite (ν i)] :
    μ.prod (∑ i ∈ s, ν i) = ∑ i ∈ s, μ.prod (ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have := sfinite_finset_sum t ν
    rw [Finset.sum_insert ha, Measure.prod_add, Finset.sum_insert ha, ih]

private lemma abs_log_eq_two_mul_posLog_sub_log (r : ℝ) :
    |Real.log r| = 2 * Real.posLog r - Real.log r := by
  rw [Real.posLog_apply]
  rcases le_total 0 (Real.log r) with h | h
  · rw [abs_of_nonneg h, max_eq_right h]; ring
  · rw [abs_of_nonpos h, max_eq_left h]; ring

private lemma integral_abs_log_norm_sub_mul_fourier_le (a : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ θ : UnitAddCircle, |Real.log ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖| ≤
      2 * Real.posLog (‖a‖ + ε) - Real.log ε := by
  have hint_log := integrable_log_norm_sub_mul_fourier a hε
  have hcont_pos : Continuous (fun θ : UnitAddCircle ↦
      Real.posLog ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖) :=
    (Real.continuous_posLog.comp (by fun_prop))
  have hint_pos : Integrable (fun θ : UnitAddCircle ↦
      Real.posLog ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖) volume :=
    hcont_pos.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfn_eq : (fun θ : UnitAddCircle ↦ |Real.log ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖|) =
      fun θ ↦ 2 * Real.posLog ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ -
        Real.log ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ := by
    ext θ; exact abs_log_eq_two_mul_posLog_sub_log _
  rw [hfn_eq, integral_sub (hint_pos.const_mul 2) hint_log, integral_const_mul,
    integral_log_norm_sub_mul_fourier a hε]
  have hpos_le : ∫ θ : UnitAddCircle, Real.posLog ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ≤
      Real.posLog (‖a‖ + ε) := by
    have hprob : (∫ _ : UnitAddCircle, Real.posLog (‖a‖ + ε)) = Real.posLog (‖a‖ + ε) := by
      simp [integral_const, Measure.real_def, volume_unitAddCircle_eq_haar]
    rw [← hprob]
    refine integral_mono hint_pos (integrable_const _) fun θ ↦ ?_
    refine Real.posLog_le_posLog (by linarith [norm_nonneg (a -
        (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ))]) ?_
    calc ‖a - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖
        ≤ ‖a‖ + ‖(ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ := norm_sub_le _ _
      _ = ‖a‖ + ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, AddCircle.fourier_one,
            Circle.norm_coe, mul_one]
  linarith [Real.log_le_log hε (le_max_right ‖a‖ ε)]

private lemma integrable_log_dist_rootCircleMeasure (β₁ β₂ : ℂ) (ε₁ : ℝ) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) ((rootCircleMeasure β₁ ε₁).prod (rootCircleMeasure β₂ ε₂)) := by
  have : IsProbabilityMeasure (rootCircleMeasure β₁ ε₁) :=
    isProbabilityMeasure_rootCircleMeasure β₁ ε₁
  have : IsProbabilityMeasure (rootCircleMeasure β₂ ε₂) :=
    isProbabilityMeasure_rootCircleMeasure β₂ ε₂
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) := Real.measurable_log.comp continuous_dist.measurable
  rw [integrable_prod_iff hmeas.stronglyMeasurable.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun x ↦ ?_, ?_⟩
  · change Integrable (fun y ↦ Real.log (dist x y)) (rootCircleMeasure β₂ ε₂)
    rw [rootCircleMeasure]
    refine (integrable_map_measure (f := rootCircleMap β₂ ε₂) (g := fun y ↦ Real.log (dist x y))
      (Real.measurable_log.comp
        (continuous_const.dist continuous_id).measurable).stronglyMeasurable.aestronglyMeasurable
      (measurable_rootCircleMap β₂ ε₂).aemeasurable).mpr ?_
    rw [← volume_unitAddCircle_eq_haar]
    simp_rw [Function.comp_def, dist_rootCircleMap_eq]
    exact integrable_log_norm_sub_mul_fourier _ hε₂
  · let M : ℝ := ‖β₁‖ + |ε₁| + ‖β₂‖
    let C : ℝ := 2 * Real.posLog (M + ε₂) - Real.log ε₂
    have hae_x : ∀ᵐ x ∂(rootCircleMeasure β₁ ε₁), ‖x‖ ≤ ‖β₁‖ + |ε₁| := by
      rw [rootCircleMeasure, ae_map_iff (measurable_rootCircleMap β₁ ε₁).aemeasurable
        (measurableSet_le continuous_norm.measurable measurable_const)]
      exact ae_of_all _ fun θ ↦ by
        dsimp only [rootCircleMap]; rw [Complex.orthonormalBasisOneI.repr.norm_map]
        calc ‖β₁ + (ε₁ : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ≤
            ‖β₁‖ + ‖(ε₁ : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ :=
              norm_add_le _ _
          _ = ‖β₁‖ + |ε₁| := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, AddCircle.fourier_one,
                  Circle.norm_coe,
                mul_one]
    have hmeas2 : Measurable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 2) ↦
        ‖Real.log (dist x y)‖) := (Real.measurable_log.comp continuous_dist.measurable).norm
    refine (integrable_const C).mono'
      hmeas2.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
      (hae_x.mono fun x hx ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), rootCircleMeasure]
    have him := integral_map (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (φ := rootCircleMap β₂ ε₂) (f := fun y ↦ ‖Real.log (dist x y)‖)
      (measurable_rootCircleMap β₂ ε₂).aemeasurable
      ((Real.measurable_log.comp
        (continuous_const.dist
          continuous_id).measurable).norm.stronglyMeasurable.aestronglyMeasurable)
    rw [him, ← volume_unitAddCircle_eq_haar]; simp_rw [Real.norm_eq_abs, dist_rootCircleMap_eq]
    refine (integral_abs_log_norm_sub_mul_fourier_le _ hε₂).trans ?_
    have ha_le : ‖Complex.orthonormalBasisOneI.repr.symm x - β₂‖ ≤ M := by
      calc ‖Complex.orthonormalBasisOneI.repr.symm x - β₂‖
          ≤ ‖Complex.orthonormalBasisOneI.repr.symm x‖ + ‖β₂‖ := norm_sub_le _ _
        _ = ‖x‖ + ‖β₂‖ := by rw [Complex.orthonormalBasisOneI.repr.symm.norm_map]
        _ ≤ ‖β₁‖ + |ε₁| + ‖β₂‖ := add_le_add_left hx _
    have hpos_le : Real.posLog (‖Complex.orthonormalBasisOneI.repr.symm x - β₂‖ + ε₂) ≤
        Real.posLog (M + ε₂) :=
      Real.posLog_le_posLog
        (by linarith [norm_nonneg (Complex.orthonormalBasisOneI.repr.symm x - β₂), hε₂])
        (add_le_add_left ha_le _)
    linarith

private lemma integral_log_dist_rootCircleMeasure (β₁ β₂ : ℂ) (ε₁ : ℝ) {ε₂ : ℝ} (hε₂ : 0 < ε₂) :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), Real.log (dist p.1 p.2)
        ∂((rootCircleMeasure β₁ ε₁).prod (rootCircleMeasure β₂ ε₂)) =
      ∫ θ : UnitAddCircle, Real.log (max ‖(β₁ - β₂) +
          (ε₁ : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ε₂) := by
  have : IsProbabilityMeasure (rootCircleMeasure β₁ ε₁) :=
    isProbabilityMeasure_rootCircleMeasure β₁ ε₁
  have : IsProbabilityMeasure (rootCircleMeasure β₂ ε₂) :=
    isProbabilityMeasure_rootCircleMeasure β₂ ε₂
  rw [integral_prod _ (integrable_log_dist_rootCircleMeasure β₁ β₂ ε₁ hε₂)]
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      ∫ y, Real.log (dist x y) ∂(rootCircleMeasure β₂ ε₂) =
        Real.log (max ‖Complex.orthonormalBasisOneI.repr.symm x - β₂‖ ε₂) := by
    rw [rootCircleMeasure]
    have him := integral_map (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
      (φ := rootCircleMap β₂ ε₂) (f := fun y ↦ Real.log (dist x y))
      (measurable_rootCircleMap β₂ ε₂).aemeasurable
      (Real.measurable_log.comp
        (continuous_const.dist continuous_id).measurable).stronglyMeasurable.aestronglyMeasurable
    rw [him, ← volume_unitAddCircle_eq_haar]; simp_rw [dist_rootCircleMap_eq]
    exact integral_log_norm_sub_mul_fourier _ hε₂
  simp_rw [hinner]; rw [rootCircleMeasure]
  have him := integral_map (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (φ := rootCircleMap β₁ ε₁)
    (f := fun x ↦ Real.log (max ‖Complex.orthonormalBasisOneI.repr.symm x - β₂‖ ε₂))
    (measurable_rootCircleMap β₁ ε₁).aemeasurable
    (Real.measurable_log.comp ((continuous_norm.comp
      (Complex.orthonormalBasisOneI.repr.symm.continuous.sub continuous_const)).max
      continuous_const).measurable).stronglyMeasurable.aestronglyMeasurable
  rw [him, ← volume_unitAddCircle_eq_haar]
  refine integral_congr_ae (ae_of_all _ fun θ ↦ ?_)
  dsimp only [rootCircleMap]; rw [Complex.orthonormalBasisOneI.repr.symm_apply_apply]
  congr 2; ring

/-- Product logarithmic-distance integrability for `unitCirclePlanarHaar.prod unitCirclePlanarHaar`.
-/
theorem integrable_log_dist_unitCirclePlanarHaar :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) (unitCirclePlanarHaar.prod unitCirclePlanarHaar) := by
  rw [← rootCircleMeasure_zero_one_eq]
  exact integrable_log_dist_rootCircleMeasure 0 0 1 zero_lt_one

/-- Product logarithmic-distance integrability for
`(smearedOrbitMeasure ξ ε).prod unitCirclePlanarHaar`. -/
theorem integrable_log_dist_smearedOrbitMeasure_unitCirclePlanarHaar {ξ : ℂ}
    (hξ : IsAlgebraic ℚ ξ) (ε : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) ((smearedOrbitMeasure ξ ε).prod unitCirclePlanarHaar) := by
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hR_pos : 0 < R.card := card_aroots_minpoly_pos hξ
  have : IsProbabilityMeasure unitCirclePlanarHaar := isProbabilityMeasure_unitCirclePlanarHaar
  have : ∀ β, SFinite (rootCircleMeasure β ε) := fun β ↦
    have := isProbabilityMeasure_rootCircleMeasure β ε; inferInstance
  have := sfinite_finset_sum R (fun β ↦ rootCircleMeasure β ε)
  rw [smearedOrbitMeasure_def]
  change Integrable _ (((R.card : ℝ≥0∞)⁻¹ • ∑ β ∈ R, rootCircleMeasure β ε).prod
    unitCirclePlanarHaar)
  rw [Measure.prod_smul_left, prod_finset_sum_left,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hR_pos)).ne,
    integrable_finsetSum_measure]
  intro β _; rw [← rootCircleMeasure_zero_one_eq]
  exact integrable_log_dist_rootCircleMeasure β 0 ε zero_lt_one

/-- Product logarithmic-distance integrability for
`(smearedOrbitMeasure ξ ε).prod (smearedOrbitMeasure ξ ε)`. -/
theorem integrable_log_dist_smearedOrbitMeasure {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) {ε : ℝ}
    (hε : 0 < ε) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.log (dist p.1 p.2)) ((smearedOrbitMeasure ξ ε).prod (smearedOrbitMeasure ξ ε)) := by
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hR_pos : 0 < R.card := card_aroots_minpoly_pos hξ
  have : ∀ β, SFinite (rootCircleMeasure β ε) := fun β ↦
    have := isProbabilityMeasure_rootCircleMeasure β ε; inferInstance
  have := sfinite_finset_sum R (fun β ↦ rootCircleMeasure β ε)
  rw [smearedOrbitMeasure_def]
  change Integrable _ (((R.card : ℝ≥0∞)⁻¹ • ∑ β ∈ R, rootCircleMeasure β ε).prod
    ((R.card : ℝ≥0∞)⁻¹ • ∑ γ ∈ R, rootCircleMeasure γ ε))
  rw [Measure.prod_smul_left, Measure.prod_smul_right, prod_finset_sum_left,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hR_pos)).ne,
    integrable_smul_measure (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _))
      (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr hR_pos)).ne,
    integrable_finsetSum_measure]
  intro β _; rw [prod_finset_sum_right, integrable_finsetSum_measure]
  exact fun γ _ ↦ integrable_log_dist_rootCircleMeasure β γ ε hε

private lemma integral_log_dist_unitCirclePlanarHaar_eq_zero :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), Real.log (dist p.1 p.2)
      ∂(unitCirclePlanarHaar.prod unitCirclePlanarHaar) = 0 := by
  rw [← rootCircleMeasure_zero_one_eq, integral_log_dist_rootCircleMeasure 0 0 1 zero_lt_one]
  refine integral_eq_zero_of_ae (ae_of_all _ fun θ ↦ ?_); simp

private lemma integral_log_dist_rootCircleMeasure_unitCirclePlanarHaar_le (β : ℂ) {ε : ℝ}
    (hε : 0 < ε) :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), Real.log (dist p.1 p.2)
        ∂((rootCircleMeasure β ε).prod unitCirclePlanarHaar) ≤
      Real.posLog ‖β‖ + ε := by
  rw [← rootCircleMeasure_zero_one_eq, integral_log_dist_rootCircleMeasure β 0 ε zero_lt_one]
  have hprob : (∫ _ : UnitAddCircle, Real.posLog ‖β‖ + ε) = Real.posLog ‖β‖ + ε := by
    simp [integral_const, Measure.real_def, volume_unitAddCircle_eq_haar]
  rw [← hprob]
  have hcont : Continuous (fun θ : UnitAddCircle ↦
      Real.log (max ‖(β - 0) + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ 1)) :=
    Real.continuousOn_log.comp_continuous (by fun_prop) fun _ ↦
      ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  refine integral_mono
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _) fun θ ↦ ?_
  rw [sub_zero, max_comm, log_max_one_norm_eq_posLog]
  have hnorm : ‖β + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ≤ (1 + ε) * max 1 ‖β‖ := by
    calc ‖β + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖
        ≤ ‖β‖ + ‖(ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ := norm_add_le _ _
      _ = ‖β‖ + ε := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε, AddCircle.fourier_one,
            Circle.norm_coe, mul_one]
      _ ≤ max 1 ‖β‖ + ε * max 1 ‖β‖ := by
          gcongr; exacts [le_max_right _ _, le_mul_of_one_le_right hε.le (le_max_left _ _)]
      _ = (1 + ε) * max 1 ‖β‖ := by ring
  calc Real.posLog ‖β + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖
      ≤ Real.posLog ((1 + ε) * max 1 ‖β‖) :=
        Real.posLog_le_posLog (by linarith [norm_nonneg (β +
            (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ))]) hnorm
    _ ≤ Real.posLog (1 + ε) + Real.posLog (max 1 ‖β‖) := Real.posLog_mul
    _ = Real.log (1 + ε) + Real.posLog ‖β‖ := by
        rw [Real.posLog_eq_log (by rw [abs_of_pos (by linarith)]; linarith),
          Real.posLog_eq_log (by rw [abs_of_pos (by positivity)]; exact le_max_left _ _),
          log_max_one_norm_eq_posLog]
    _ ≤ ε + Real.posLog ‖β‖ := by
        linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + ε)]
    _ = Real.posLog ‖β‖ + ε := add_comm _ _

private lemma integral_log_dist_rootCircleMeasure_self (β : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), Real.log (dist p.1 p.2)
        ∂((rootCircleMeasure β ε).prod (rootCircleMeasure β ε)) =
      Real.log ε := by
  rw [integral_log_dist_rootCircleMeasure β β ε hε]
  have hconst : (fun θ : UnitAddCircle ↦
      Real.log (max ‖(β - β) + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ε)) = fun _ ↦ Real.log ε := by
    ext θ
    rw [sub_self, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
      AddCircle.fourier_one, Circle.norm_coe, mul_one, max_self]
  rw [hconst]
  simp [integral_const, Measure.real_def, volume_unitAddCircle_eq_haar]

private lemma log_norm_sub_le_integral_log_dist_rootCircleMeasure {β γ : ℂ} (hne : β ≠ γ)
    {ε : ℝ} (hε : 0 < ε) :
    Real.log ‖β - γ‖ ≤
      ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), Real.log (dist p.1 p.2)
        ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε)) := by
  rw [integral_log_dist_rootCircleMeasure β γ ε hε]
  have hcont : Continuous (fun θ : UnitAddCircle ↦
      Real.log (max ‖(β - γ) + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ε)) := by
    refine Real.continuousOn_log.comp_continuous (by fun_prop) fun θ ↦ ?_
    exact ne_of_gt (lt_of_lt_of_le hε (le_max_right _ _))
  have hint_max : Integrable (fun θ : UnitAddCircle ↦
      Real.log (max ‖(β - γ) + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ ε)) volume :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnorm_pos : 0 < ‖β - γ‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rcases le_or_gt ‖β - γ‖ ε with hle | hgt
  · have hprob : (∫ _ : UnitAddCircle, Real.log ‖β - γ‖) = Real.log ‖β - γ‖ := by
      simp [integral_const, Measure.real_def, volume_unitAddCircle_eq_haar]
    rw [← hprob]
    exact integral_mono (integrable_const _) hint_max fun θ ↦
      Real.log_le_log hnorm_pos (hle.trans (le_max_right _ _))
  · have hj := integral_log_norm_sub_mul_fourier (-(β - γ)) hε
    rw [norm_neg, max_eq_left hgt.le] at hj
    rw [← hj]
    refine integral_mono (integrable_log_norm_sub_mul_fourier (-(β - γ)) hε) hint_max fun θ ↦ ?_
    have hnorm_eq : ‖-(β - γ) - (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ =
        ‖(β - γ) + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ := by
      rw [← norm_neg]; congr 1; ring
    rw [hnorm_eq]
    have hpos_pt : 0 < ‖(β - γ) + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ)‖ := by
      have h := norm_sub_le ((β - γ) + (ε : ℂ) * (AddCircle.fourier 1 θ : ℂ))
        ((ε : ℂ) * (AddCircle.fourier 1 θ : ℂ))
      rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
        AddCircle.fourier_one, Circle.norm_coe, mul_one, ← AddCircle.fourier_one] at h
      linarith
    exact Real.log_le_log hpos_pt (le_max_left _ _)

/-- **Signed Logarithmic Energy Upper Bound for Smeared Galois-Orbit Measures**:
for any algebraic $\xi \in \mathbb{C}$ of degree $d = \deg_{\mathbb{Q}}(\xi)$ and any $\varepsilon >
0$,
$$
\mathrm{logSignedEnergy}(\mu_{\xi, \varepsilon}, \lambda)
\le 4 \, h(\xi) + \frac{-\log \varepsilon}{d} + 2 \varepsilon.
$$ -/
theorem logSignedEnergy_smearedOrbitMeasure_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) {ε : ℝ}
    (hε : 0 < ε) :
    PaperLib.Fourier.logSignedEnergy (smearedOrbitMeasure ξ ε) unitCirclePlanarHaar ≤
      4 * NumberField.absLogHeight₁ ξ +
        (-Real.log ε) / ((minpoly ℚ ξ).natDegree : ℝ) + 2 * ε := by
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hd_eq : R.card = (minpoly ℚ ξ).natDegree := card_aroots_minpoly_eq hξ
  have hd_pos : (0 : ℝ) < R.card := Nat.cast_pos.mpr (card_aroots_minpoly_pos hξ)
  have : IsProbabilityMeasure unitCirclePlanarHaar := isProbabilityMeasure_unitCirclePlanarHaar
  have : ∀ β, SFinite (rootCircleMeasure β ε) := fun β ↦
    have := isProbabilityMeasure_rootCircleMeasure β ε; inferInstance
  have := sfinite_finset_sum R (fun β ↦ rootCircleMeasure β ε)
  rw [PaperLib.Fourier.logSignedEnergy_def, integral_log_dist_unitCirclePlanarHaar_eq_zero,
    sub_zero]
  have hI12_le :
      ∫ p, Real.log (dist p.1 p.2) ∂((smearedOrbitMeasure ξ ε).prod unitCirclePlanarHaar) ≤
        NumberField.absLogHeight₁ ξ + ε := by
    rw [smearedOrbitMeasure_def]
    change ∫ p, Real.log (dist p.1 p.2) ∂(((R.card : ℝ≥0∞)⁻¹ •
      ∑ β ∈ R, rootCircleMeasure β ε).prod unitCirclePlanarHaar) ≤ _
    rw [Measure.prod_smul_left, prod_finset_sum_left, integral_smul_measure,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
      integral_finsetSum_measure fun β _ ↦ by
        rw [← rootCircleMeasure_zero_one_eq]
        exact integrable_log_dist_rootCircleMeasure β 0 ε zero_lt_one]
    calc (R.card : ℝ)⁻¹ * ∑ β ∈ R, ∫ p, Real.log (dist p.1 p.2)
            ∂((rootCircleMeasure β ε).prod unitCirclePlanarHaar)
        ≤ (R.card : ℝ)⁻¹ * ∑ β ∈ R, (Real.posLog ‖β‖ + ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦
            integral_log_dist_rootCircleMeasure_unitCirclePlanarHaar_le β hε) (by positivity)
      _ = (R.card : ℝ)⁻¹ * ∑ β ∈ R, Real.posLog ‖β‖ + ε := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_add,
            ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
      _ ≤ (R.card : ℝ)⁻¹ * ((R.card : ℝ) * NumberField.absLogHeight₁ ξ) + ε := by
          gcongr; exact sum_posLog_norm_aroots_le hξ
      _ = NumberField.absLogHeight₁ ξ + ε := by
          rw [← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
  have hprod11 :
      ∫ p, Real.log (dist p.1 p.2) ∂((smearedOrbitMeasure ξ ε).prod (smearedOrbitMeasure ξ ε)) =
        (R.card : ℝ)⁻¹ ^ 2 * ∑ β ∈ R, ∑ γ ∈ R, ∫ p, Real.log (dist p.1 p.2)
          ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε)) := by
    rw [smearedOrbitMeasure_def]
    change ∫ p, Real.log (dist p.1 p.2) ∂(((R.card : ℝ≥0∞)⁻¹ •
      ∑ β ∈ R, rootCircleMeasure β ε).prod ((R.card : ℝ≥0∞)⁻¹ •
      ∑ γ ∈ R, rootCircleMeasure γ ε)) = _
    rw [Measure.prod_smul_left, Measure.prod_smul_right, prod_finset_sum_left,
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, integral_finsetSum_measure]
    · congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [prod_finset_sum_right, integral_finsetSum_measure]
      exact fun γ _ ↦ integrable_log_dist_rootCircleMeasure β γ ε hε
    · exact fun β _ ↦ by
        rw [prod_finset_sum_right, integrable_finsetSum_measure]
        exact fun γ _ ↦ integrable_log_dist_rootCircleMeasure β γ ε hε
  have hI11_ge : -(((R.card : ℝ)⁻¹) * (-Real.log ε) + 2 * NumberField.absLogHeight₁ ξ) ≤
      ∫ p, Real.log (dist p.1 p.2) ∂((smearedOrbitMeasure ξ ε).prod (smearedOrbitMeasure ξ ε)) := by
    rw [neg_le, hprod11, ← mul_neg, ← Finset.sum_neg_distrib]
    simp_rw [← Finset.sum_neg_distrib]
    have hsplit : ∑ β ∈ R, ∑ γ ∈ R, (-∫ p, Real.log (dist p.1 p.2)
          ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε))) =
        (R.card : ℝ) * (-Real.log ε) + ∑ β ∈ R, ∑ γ ∈ R.erase β,
          (-∫ p, Real.log (dist p.1 p.2) ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε)))
            := by
      have hterm : ∀ β ∈ R, ∑ γ ∈ R, (-∫ p, Real.log (dist p.1 p.2)
            ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε))) = (-Real.log ε) +
          ∑ γ ∈ R.erase β, (-∫ p, Real.log (dist p.1 p.2)
            ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε))) := fun β hβ ↦ by
        rw [← Finset.add_sum_erase R _ hβ, integral_log_dist_rootCircleMeasure_self β hε]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsplit]
    have hoff_le : ∑ β ∈ R, ∑ γ ∈ R.erase β, (-∫ p, Real.log (dist p.1 p.2)
          ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε))) ≤
        2 * (R.card : ℝ) ^ 2 * NumberField.absLogHeight₁ ξ :=
      (Finset.sum_le_sum fun β _ ↦ Finset.sum_le_sum fun γ hγ ↦
        neg_le_neg (log_norm_sub_le_integral_log_dist_rootCircleMeasure
          (Finset.ne_of_mem_erase hγ).symm hε)).trans (sum_neg_log_norm_sub_aroots_le hξ)
    calc (R.card : ℝ)⁻¹ ^ 2 * ((R.card : ℝ) * (-Real.log ε) + ∑ β ∈ R, ∑ γ ∈ R.erase β,
            (-∫ p, Real.log (dist p.1 p.2) ∂((rootCircleMeasure β ε).prod (rootCircleMeasure γ ε))))
        ≤ (R.card : ℝ)⁻¹ ^ 2 * ((R.card : ℝ) * (-Real.log ε) +
            2 * (R.card : ℝ) ^ 2 * NumberField.absLogHeight₁ ξ) := by gcongr
      _ = (R.card : ℝ)⁻¹ * (-Real.log ε) + 2 * NumberField.absLogHeight₁ ξ := by
          field_simp [hd_pos.ne']
  rw [← hd_eq, div_eq_inv_mul]; linarith

end SmearedMeasures

/-! ### 4. Quantitative trigonometric polynomial discrepancy bound -/

section TrigPolyDiscrepancy

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have h := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hlog := Real.log_lt_log (by norm_num) h
  rw [Real.log_exp, show (-1 / 2 : ℝ) + 1 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv] at hlog
  linarith

private lemma trigPolyEval_div_norm (c : ℤ → ℂ) (S : Finset ℤ) {β : ℂ} (hβ : β ≠ 0) :
    PaperLib.Fourier.trigPolyEval c S (β / ‖β‖) = PaperLib.Fourier.trigPolyEval c S β := by
  have hnorm : ‖β / (‖β‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hβ)]
  rw [PaperLib.Fourier.trigPolyEval_def, PaperLib.Fourier.trigPolyEval_def, hnorm,
    Complex.ofReal_one, div_one]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
  split_ifs
  · rfl
  · rw [map_div₀, Complex.conj_ofReal, div_one]

private lemma norm_div_two_pi_I_mul (z : ℂ) {k : ℤ} (_hk : k ≠ 0) :
    ‖z / (2 * Real.pi * Complex.I * (k : ℂ))‖ = ‖z‖ / (2 * Real.pi * (k.natAbs : ℝ)) := by
  have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one, Complex.norm_intCast,
    hk_abs]

private lemma sum_weighted_norm_div_eq (c : ℤ → ℂ) {S : Finset ℤ} (hS : (0 : ℤ) ∉ S) :
    ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖c k / (2 * Real.pi * Complex.I * (k : ℂ))‖ =
      (∑ k ∈ S, ‖c k‖) / (2 * Real.pi) := by
  have hterm : ∀ k ∈ S,
      max (k.natAbs : ℝ) 1 * ‖c k / (2 * Real.pi * Complex.I * (k : ℂ))‖ =
        ‖c k‖ / (2 * Real.pi) := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h ↦ hS (h ▸ hk)
    have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
    have hk_pos : (0 : ℝ) < k.natAbs := by exact_mod_cast hk1
    rw [max_eq_left (by exact_mod_cast hk1), norm_div_two_pi_I_mul _ hk0]
    field_simp [Real.pi_ne_zero, hk_pos.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]

private lemma sum_natAbs_mul_norm_sq_div_le (c : ℤ → ℂ) {S : Finset ℤ} (hS : (0 : ℤ) ∉ S) :
    ∑ k ∈ S, (k.natAbs : ℝ) * ‖c k / (2 * Real.pi * Complex.I * (k : ℂ))‖ ^ 2 ≤
      (∑ k ∈ S, ‖c k‖) ^ 2 / (4 * Real.pi ^ 2) := by
  have hterm : ∀ k ∈ S,
      (k.natAbs : ℝ) * ‖c k / (2 * Real.pi * Complex.I * (k : ℂ))‖ ^ 2 ≤
        ‖c k‖ ^ 2 / (4 * Real.pi ^ 2) := fun k hk ↦ by
    have hk0 : k ≠ 0 := fun h ↦ hS (h ▸ hk)
    have hk1 : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk0
    have hk_ge1 : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast hk1
    have hk_pos : (0 : ℝ) < k.natAbs := by linarith
    rw [norm_div_two_pi_I_mul _ hk0, div_pow, mul_pow]
    have heq : (k.natAbs : ℝ) * (‖c k‖ ^ 2 / ((2 * Real.pi) ^ 2 * (k.natAbs : ℝ) ^ 2)) =
        (‖c k‖ ^ 2 / (4 * Real.pi ^ 2)) / (k.natAbs : ℝ) := by
      field_simp [Real.pi_ne_zero, hk_pos.ne']; ring
    rw [heq]; exact div_le_self (by positivity) hk_ge1
  calc ∑ k ∈ S, (k.natAbs : ℝ) * ‖c k / (2 * Real.pi * Complex.I * (k : ℂ))‖ ^ 2
      ≤ ∑ k ∈ S, ‖c k‖ ^ 2 / (4 * Real.pi ^ 2) := Finset.sum_le_sum hterm
    _ = (∑ k ∈ S, ‖c k‖ ^ 2) / (4 * Real.pi ^ 2) := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ k ∈ S, ‖c k‖) ^ 2 / (4 * Real.pi ^ 2) := by
        gcongr; exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ norm_nonneg _

private lemma integral_trigPolyHarmonicLift_unitCirclePlanarHaar (b : ℤ → ℂ) {S : Finset ℤ}
    (hS : (0 : ℤ) ∉ S) :
    ∫ x, PaperLib.Fourier.trigPolyHarmonicLift b S x ∂unitCirclePlanarHaar = 0 := by
  have hcont := (PaperLib.Fourier.trigPolyHarmonicLift_contDiff b S).continuous
  rw [unitCirclePlanarHaar_def]
  have him := integral_map (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (φ := fun θ : UnitAddCircle ↦ Complex.orthonormalBasisOneI.repr (AddCircle.fourier 1 θ))
    (f := PaperLib.Fourier.trigPolyHarmonicLift b S)
    (by fun_prop : Measurable fun θ : UnitAddCircle ↦
      Complex.orthonormalBasisOneI.repr (AddCircle.fourier 1 θ)).aemeasurable
    hcont.aestronglyMeasurable
  rw [him, ← volume_unitAddCircle_eq_haar]
  have hcomp : (fun θ : UnitAddCircle ↦ PaperLib.Fourier.trigPolyHarmonicLift b S
      (Complex.orthonormalBasisOneI.repr (AddCircle.fourier 1 θ))) =
      fun θ : UnitAddCircle ↦ PaperLib.Fourier.trigPolyEval b S (AddCircle.fourier 1 θ) := by
    ext θ
    have hnorm : ‖Complex.orthonormalBasisOneI.repr (AddCircle.fourier 1 θ)‖ = 1 := by
      rw [Complex.orthonormalBasisOneI.repr.norm_map, AddCircle.fourier_one, Circle.norm_coe]
    rw [PaperLib.Fourier.trigPolyHarmonicLift_eq_trigPolyEval_on_unitCircle b S hnorm,
      Complex.orthonormalBasisOneI.repr.symm_apply_apply]
  rw [hcomp]; exact PaperLib.Fourier.integral_trigPolyEval_unitCircle b hS

private lemma integral_trigPolyHarmonicLift_smearedOrbitMeasure {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ)
    (ε : ℝ) (b : ℤ → ℂ) (S : Finset ℤ) :
    ∫ x, PaperLib.Fourier.trigPolyHarmonicLift b S x ∂(smearedOrbitMeasure ξ ε) =
      ((minpoly ℚ ξ).natDegree : ℝ)⁻¹ * ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
        ∫ θ : UnitAddCircle, PaperLib.Fourier.trigPolyHarmonicLift b S (rootCircleMap β ε θ) := by
  set R : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hd_eq : R.card = (minpoly ℚ ξ).natDegree := card_aroots_minpoly_eq hξ
  have hΨ_cont := (PaperLib.Fourier.trigPolyHarmonicLift_contDiff b S).continuous
  have h_int (β : ℂ) :
      Integrable (PaperLib.Fourier.trigPolyHarmonicLift b S) (rootCircleMeasure β ε) :=
    have := isProbabilityMeasure_rootCircleMeasure β ε
    hΨ_cont.integrable_of_hasCompactSupport
      (PaperLib.Fourier.trigPolyHarmonicLift_hasCompactSupport b S)
  rw [smearedOrbitMeasure_def]
  change ∫ x, PaperLib.Fourier.trigPolyHarmonicLift b S x
      ∂((R.card : ℝ≥0∞)⁻¹ • ∑ β ∈ R, rootCircleMeasure β ε) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    integral_finsetSum_measure fun β _ ↦ h_int β, hd_eq]
  congr 1; refine Finset.sum_congr rfl fun β _ ↦ ?_; rw [rootCircleMeasure]
  have him := integral_map (μ := (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (φ := rootCircleMap β ε) (f := PaperLib.Fourier.trigPolyHarmonicLift b S)
    (measurable_rootCircleMap β ε).aemeasurable hΨ_cont.aestronglyMeasurable
  rw [him, ← volume_unitAddCircle_eq_haar]

private lemma abs_smeared_lift_pairing_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (b : ℤ → ℂ)
    {S : Finset ℤ} (hS : (0 : ℤ) ∉ S) {M Q : ℝ} (hM : 0 ≤ M) (hQ : 0 ≤ Q)
    (hdir_sum : ∑ k ∈ S, (k.natAbs : ℝ) * ‖b k‖ ^ 2 ≤ M ^ 2 / (4 * Real.pi ^ 2))
    {ε : ℝ} (hε : 0 < ε)
    (hE_le : PaperLib.Fourier.logSignedEnergy (smearedOrbitMeasure ξ ε) unitCirclePlanarHaar ≤ Q) :
    |∫ x, PaperLib.Fourier.trigPolyHarmonicLift b S x ∂(smearedOrbitMeasure ξ ε)| ≤
      (3 / 2) * M * Real.sqrt Q := by
  set μ₁ := smearedOrbitMeasure ξ ε; set μ₂ := unitCirclePlanarHaar
  set Ψ := PaperLib.Fourier.trigPolyHarmonicLift b S
  have : IsProbabilityMeasure μ₁ := isProbabilityMeasure_smearedOrbitMeasure hξ ε
  have : IsProbabilityMeasure μ₂ := isProbabilityMeasure_unitCirclePlanarHaar
  have : NoAtoms μ₁ := noAtoms_smearedOrbitMeasure ξ hε
  have : NoAtoms μ₂ := noAtoms_unitCirclePlanarHaar
  let R : ℝ := 1 + ε + ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, ‖β‖
  have hR_pos : 0 < R := by positivity
  have hR_ge1 : 1 ≤ R := by
    have : 0 ≤ ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, ‖β‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [R]; linarith
  have hsupp₁ : μ₁ (Metric.closedBall 0 R)ᶜ = 0 := by
    refine smearedOrbitMeasure_compl_closedBall_eq_zero ξ ε fun β hβ ↦ ?_
    rw [abs_of_pos hε]
    have hle := Finset.single_le_sum (f := fun z : ℂ ↦ ‖z‖) (fun _ _ ↦ norm_nonneg _) hβ
    dsimp only [R]; linarith
  have hsupp₂ := unitCirclePlanarHaar_compl_closedBall_eq_zero hR_ge1
  have hint₁₁ := integrable_log_dist_smearedOrbitMeasure hξ hε
  have hint₁₂ := integrable_log_dist_smearedOrbitMeasure_unitCirclePlanarHaar hξ ε
  have hint₂₂ := integrable_log_dist_unitCirclePlanarHaar
  have hpair := PaperLib.Fourier.abs_integral_sub_sq_le_dirichlet_mul_logSignedEnergy
    μ₁ μ₂ hR_pos hsupp₁ hsupp₂ hint₁₁ hint₁₂ hint₂₂
    (PaperLib.Fourier.trigPolyHarmonicLift_contDiff b S)
    (PaperLib.Fourier.trigPolyHarmonicLift_hasCompactSupport b S)
  have hdir := (PaperLib.Fourier.dirichletEnergy_trigPolyHarmonicLift_le b hS).trans
    (mul_le_mul_of_nonneg_left hdir_sum (by positivity))
  have hE_nn := PaperLib.Fourier.logSignedEnergy_nonneg μ₁ μ₂ hR_pos hsupp₁ hsupp₂
    hint₁₁ hint₁₂ hint₂₂
  rw [show μ₂ = unitCirclePlanarHaar from rfl,
    integral_trigPolyHarmonicLift_unitCirclePlanarHaar b hS, sub_zero] at hpair
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hsq_le : (∫ x, Ψ x ∂μ₁) ^ 2 ≤ ((3 / 2) * M * Real.sqrt Q) ^ 2 := by
    have h1 : (∫ x, Ψ x ∂μ₁) ^ 2 ≤ (66 / (4 * Real.pi ^ 2)) * M ^ 2 * Q := by
      calc (∫ x, Ψ x ∂μ₁) ^ 2
          ≤ (2 * Real.pi)⁻¹ * (∫ x : EuclideanSpace ℝ (Fin 2),
              ∑ j : Fin 2, (fderiv ℝ Ψ x (EuclideanSpace.single j 1)) ^ 2) *
              PaperLib.Fourier.logSignedEnergy μ₁ μ₂ := hpair
        _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 66 * (M ^ 2 / (4 * Real.pi ^ 2))) * Q :=
            mul_le_mul (mul_le_mul_of_nonneg_left hdir (by positivity)) hE_le hE_nn (by positivity)
        _ = (66 / (4 * Real.pi ^ 2)) * M ^ 2 * Q := by field_simp [Real.pi_ne_zero]
    refine h1.trans ?_; rw [mul_pow, mul_pow, Real.sq_sqrt hQ]
    have hcoef : 66 / (4 * Real.pi ^ 2) ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    gcongr
  exact abs_le.mpr (abs_le_of_sq_le_sq' hsq_le (by positivity))

private lemma abs_lift_avg_sub_smeared_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (b : ℤ → ℂ)
    (S : Finset ℤ) {M Q : ℝ} (hM : 0 ≤ M)
    (hM_norm : ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖b k‖ = M / (2 * Real.pi))
    (hQ_ge : 1 / (((minpoly ℚ ξ).natDegree : ℝ) + 1) ^ 2 ≤ Q) :
    |((minpoly ℚ ξ).natDegree : ℝ)⁻¹ * ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
        PaperLib.Fourier.trigPolyHarmonicLift b S (Complex.orthonormalBasisOneI.repr β) -
      ((minpoly ℚ ξ).natDegree : ℝ)⁻¹ * ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
        ∫ θ : UnitAddCircle, PaperLib.Fourier.trigPolyHarmonicLift b S
          (rootCircleMap β (32 * (((minpoly ℚ ξ).natDegree : ℝ) + 1) ^ 2)⁻¹ θ)| ≤
      (1 / 4) * M * Real.sqrt Q := by
  set d : ℝ := ((minpoly ℚ ξ).natDegree : ℝ)
  set ε : ℝ := (32 * (d + 1) ^ 2)⁻¹
  set Ψ := PaperLib.Fourier.trigPolyHarmonicLift b S
  set roots : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hd_eq : roots.card = (minpoly ℚ ξ).natDegree := card_aroots_minpoly_eq hξ
  have hd_pos : 0 < d := Nat.cast_pos.mpr (minpoly.natDegree_pos hξ.isIntegral)
  have hε_pos : 0 < ε := by positivity
  have hΨ_cont := (PaperLib.Fourier.trigPolyHarmonicLift_contDiff b S).continuous
  have hdiff_eq : d⁻¹ * ∑ β ∈ roots, Ψ (Complex.orthonormalBasisOneI.repr β) -
      d⁻¹ * ∑ β ∈ roots, ∫ θ : UnitAddCircle, Ψ (rootCircleMap β ε θ) =
      d⁻¹ * ∑ β ∈ roots, ∫ θ : UnitAddCircle,
        (Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]; congr 1
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hprob : (∫ _ : UnitAddCircle, Ψ (Complex.orthonormalBasisOneI.repr β)) =
        Ψ (Complex.orthonormalBasisOneI.repr β) := by
      simp [integral_const, Measure.real_def, volume_unitAddCircle_eq_haar]
    have hint_θ : Integrable (fun θ : UnitAddCircle ↦ Ψ (rootCircleMap β ε θ)) volume :=
      (hΨ_cont.comp (continuous_rootCircleMap β ε)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const _) hint_θ, hprob]
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  have hpt (β : ℂ) (θ : UnitAddCircle) :
      |Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ)| ≤
        (10 / Real.pi) * M * ε := by
    have hdist : dist (Complex.orthonormalBasisOneI.repr β) (rootCircleMap β ε θ) = ε := by
      dsimp only [rootCircleMap]
      rw [dist_eq_norm, ← map_sub, Complex.orthonormalBasisOneI.repr.norm_map,
        sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hε_pos, AddCircle.fourier_one, Circle.norm_coe, mul_one]
    have hlip := PaperLib.Fourier.abs_trigPolyHarmonicLift_sub_le b S
      (Complex.orthonormalBasisOneI.repr β) (rootCircleMap β ε θ)
    rw [hM_norm, hdist] at hlip; refine hlip.trans_eq ?_; field_simp [Real.pi_ne_zero]; ring
  have hint_le : ∀ β ∈ roots, |∫ θ : UnitAddCircle,
        (Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ))| ≤
      (10 / Real.pi) * M * ε := fun β _ ↦ by
    have hprob : (∫ _ : UnitAddCircle, (10 / Real.pi) * M * ε) = (10 / Real.pi) * M * ε := by
      simp [integral_const, Measure.real_def, volume_unitAddCircle_eq_haar]
    refine abs_integral_le_integral_abs.trans ?_; rw [← hprob]
    have hint_abs : Integrable (fun θ : UnitAddCircle ↦
        |Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ)|) volume :=
      ((continuous_const.sub
        (hΨ_cont.comp (continuous_rootCircleMap β ε))).abs).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    exact integral_mono hint_abs (integrable_const _) (hpt β)
  have hsum_le : d⁻¹ * |∑ β ∈ roots, ∫ θ : UnitAddCircle,
        (Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ))| ≤
      (10 / Real.pi) * M * ε := by
    calc d⁻¹ * |∑ β ∈ roots, ∫ θ : UnitAddCircle,
            (Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ))|
        ≤ d⁻¹ * ∑ β ∈ roots, |∫ θ : UnitAddCircle,
            (Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ d⁻¹ * ∑ _β ∈ roots, ((10 / Real.pi) * M * ε) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hint_le) (by positivity)
      _ = (10 / Real.pi) * M * ε := by
          rw [Finset.sum_const, nsmul_eq_mul, hd_eq, ← mul_assoc, inv_mul_cancel₀ hd_pos.ne',
            one_mul]
  have hsqrt_ge : 1 / (d + 1) ≤ Real.sqrt Q := by
    rw [show 1 / (d + 1) = Real.sqrt (1 / (d + 1) ^ 2) by
      rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hQ_ge
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hε_bound : (10 / Real.pi) * ε ≤ (1 / 4) / (d + 1) := by
    have h10pi : 10 / Real.pi ≤ 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have hinv_le : (32 * (d + 1) ^ 2)⁻¹ ≤ (16 * (d + 1))⁻¹ :=
      inv_anti₀ (by positivity) (by nlinarith)
    calc (10 / Real.pi) * (32 * (d + 1) ^ 2)⁻¹ ≤ 4 * (16 * (d + 1))⁻¹ := by gcongr
      _ = (1 / 4) / (d + 1) := by field_simp; ring
  calc d⁻¹ * |∑ β ∈ roots, ∫ θ : UnitAddCircle,
          (Ψ (Complex.orthonormalBasisOneI.repr β) - Ψ (rootCircleMap β ε θ))|
      ≤ ((10 / Real.pi) * ε) * M := by linarith
    _ ≤ ((1 / 4) / (d + 1)) * M := mul_le_mul_of_nonneg_right hε_bound hM
    _ ≤ (1 / 4) * M * Real.sqrt Q := by
        rw [show ((1 / 4) / (d + 1)) * M = (1 / 4) * M * (1 / (d + 1)) by ring]; gcongr

private lemma abs_trigPolyEval_avg_sub_lift_avg_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (hne : ξ ≠ 0)
    (hh : NumberField.absLogHeight₁ ξ ≤ 1) (b : ℤ → ℂ) (S : Finset ℤ) {M Q : ℝ} (hM : 0 ≤ M)
    (hM_norm : ∑ k ∈ S, max (k.natAbs : ℝ) 1 * ‖b k‖ = M / (2 * Real.pi))
    (hQ_ge : 4 * NumberField.absLogHeight₁ ξ ≤ Q) :
    |((minpoly ℚ ξ).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset, PaperLib.Fourier.trigPolyEval b S (β / ‖β‖) -
      ((minpoly ℚ ξ).natDegree : ℝ)⁻¹ * ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
        PaperLib.Fourier.trigPolyHarmonicLift b S (Complex.orthonormalBasisOneI.repr β)| ≤
      (7 / 4) * M * Real.sqrt Q := by
  set d : ℝ := ((minpoly ℚ ξ).natDegree : ℝ)
  set Ψ := PaperLib.Fourier.trigPolyHarmonicLift b S
  set roots : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hd_eq : roots.card = (minpoly ℚ ξ).natDegree := card_aroots_minpoly_eq hξ
  have hd_pos : 0 < d := Nat.cast_pos.mpr (minpoly.natDegree_pos hξ.isIntegral)
  have hh_nn := absLogHeight₁_nonneg_of_isAlgebraic hξ
  have hlog2 := half_lt_log_two
  have hE1 : ∑ β ∈ roots, PaperLib.Fourier.trigPolyEval b S (β / ‖β‖) =
      ∑ β ∈ roots, PaperLib.Fourier.trigPolyEval b S β :=
    Finset.sum_congr rfl fun β hβ ↦ trigPolyEval_div_norm b S (aroots_minpoly_ne_zero hξ hne β hβ)
  rw [hE1, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_pos (inv_pos.mpr hd_pos)]
  have hterm_le : ∀ β ∈ roots,
      |PaperLib.Fourier.trigPolyEval b S β - Ψ (Complex.orthonormalBasisOneI.repr β)| ≤
        (M / (Real.pi * Real.log 2)) * |Real.log ‖β‖| := fun β hβ ↦ by
    rw [abs_sub_comm]
    have happrox := PaperLib.Fourier.abs_trigPolyHarmonicLift_sub_trigPolyEval_le b S
      (aroots_minpoly_ne_zero hξ hne β hβ)
    rw [hM_norm] at happrox
    refine happrox.trans_eq ?_; field_simp [Real.pi_ne_zero, (by linarith : Real.log 2 ≠ 0)]
  have hsum_le : d⁻¹ * |∑ β ∈ roots, (PaperLib.Fourier.trigPolyEval b S β -
        Ψ (Complex.orthonormalBasisOneI.repr β))| ≤
      (2 * M / (Real.pi * Real.log 2)) * NumberField.absLogHeight₁ ξ := by
    calc d⁻¹ * |∑ β ∈ roots, (PaperLib.Fourier.trigPolyEval b S β -
            Ψ (Complex.orthonormalBasisOneI.repr β))|
        ≤ d⁻¹ * ∑ β ∈ roots, |PaperLib.Fourier.trigPolyEval b S β -
            Ψ (Complex.orthonormalBasisOneI.repr β)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
      _ ≤ d⁻¹ * ∑ β ∈ roots, (M / (Real.pi * Real.log 2)) * |Real.log ‖β‖| :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
      _ = (M / (Real.pi * Real.log 2)) * (d⁻¹ * ∑ β ∈ roots, |Real.log ‖β‖|) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (M / (Real.pi * Real.log 2)) * (2 * NumberField.absLogHeight₁ ξ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hmah := sum_abs_log_norm_aroots_le hξ hne; rw [hd_eq] at hmah
          calc d⁻¹ * ∑ β ∈ roots, |Real.log ‖β‖|
              ≤ d⁻¹ * (2 * d * NumberField.absLogHeight₁ ξ) :=
                mul_le_mul_of_nonneg_left hmah (by positivity)
            _ = 2 * NumberField.absLogHeight₁ ξ := by field_simp [hd_pos.ne']
      _ = (2 * M / (Real.pi * Real.log 2)) * NumberField.absLogHeight₁ ξ := by ring
  have hh_le_sqrt : NumberField.absLogHeight₁ ξ ≤ (1 / 2) * Real.sqrt Q := by
    have h1 : 4 * NumberField.absLogHeight₁ ξ ^ 2 ≤ Q := by
      have hsq : NumberField.absLogHeight₁ ξ ^ 2 ≤ NumberField.absLogHeight₁ ξ := by nlinarith
      linarith
    have h2 := Real.sqrt_le_sqrt h1
    rw [show 4 * NumberField.absLogHeight₁ ξ ^ 2 = (2 * NumberField.absLogHeight₁ ξ) ^ 2 by ring,
      Real.sqrt_sq (by positivity)] at h2
    linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hcoef_le : 2 * M / (Real.pi * Real.log 2) ≤ (7 / 2) * M := by
    have hpilog : (3 / 2 : ℝ) < Real.pi * Real.log 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc d⁻¹ * |∑ β ∈ roots, (PaperLib.Fourier.trigPolyEval b S β -
          Ψ (Complex.orthonormalBasisOneI.repr β))|
      ≤ (2 * M / (Real.pi * Real.log 2)) * NumberField.absLogHeight₁ ξ := hsum_le
    _ ≤ ((7 / 2) * M) * ((1 / 2) * Real.sqrt Q) :=
        mul_le_mul hcoef_le hh_le_sqrt hh_nn (by positivity)
    _ = (7 / 4) * M * Real.sqrt Q := by ring

/-- **Quantitative Trigonometric Polynomial Conjugate-Average Bound**: for any nonzero algebraic
number $\xi \in \mathbb{C}^\times$ with $h(\xi) \le 1$, any finite set of nonzero frequencies
$S \subset \mathbb{Z} \setminus \{0\}$, and any coefficients $c \colon \mathbb{Z} \to \mathbb{C}$,
$$
\left| \frac{1}{\deg_{\mathbb{Q}}(\xi)} \sum_{\beta \in R(\xi)}
  P_{d}\!\left(\frac{\beta}{\|\beta\|}\right) \right|
\le 4 \left(\sum_{k \in S} \|c_k\|\right)
  \sqrt{4 h(\xi) + \frac{64 \log(\deg_{\mathbb{Q}}(\xi) + 1)}{\deg_{\mathbb{Q}}(\xi)}},
$$
where $d_k = c_k / (2\pi i k)$. -/
theorem abs_aroots_avg_trigPolyEval_sub_le {ξ : ℂ} (hξ : IsAlgebraic ℚ ξ) (hne : ξ ≠ 0)
    (hh : NumberField.absLogHeight₁ ξ ≤ 1) (c : ℤ → ℂ) {S : Finset ℤ} (hS : (0 : ℤ) ∉ S) :
    |(((minpoly ℚ ξ).natDegree : ℝ)⁻¹ *
        ∑ β ∈ ((minpoly ℚ ξ).aroots ℂ).toFinset,
          PaperLib.Fourier.trigPolyEval
            (fun k ↦ c k / (2 * Real.pi * Complex.I * (k : ℂ))) S (β / ‖β‖))| ≤
      4 * (∑ k ∈ S, ‖c k‖) *
        Real.sqrt (4 * NumberField.absLogHeight₁ ξ +
          64 * Real.log (((minpoly ℚ ξ).natDegree : ℝ) + 1) /
            ((minpoly ℚ ξ).natDegree : ℝ)) := by
  let d : ℝ := ((minpoly ℚ ξ).natDegree : ℝ)
  let roots : Finset ℂ := ((minpoly ℚ ξ).aroots ℂ).toFinset
  have hd_pos : 0 < d := Nat.cast_pos.mpr (minpoly.natDegree_pos hξ.isIntegral)
  have hd_ge1 : 1 ≤ d := Nat.one_le_cast.mpr (minpoly.natDegree_pos hξ.isIntegral)
  let b : ℤ → ℂ := fun k ↦ c k / (2 * Real.pi * Complex.I * (k : ℂ))
  let M : ℝ := ∑ k ∈ S, ‖c k‖
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  let Q : ℝ := 4 * NumberField.absLogHeight₁ ξ + 64 * Real.log (d + 1) / d
  have hlog2 := half_lt_log_two
  have hlogd_ge : Real.log 2 ≤ Real.log (d + 1) := Real.log_le_log (by norm_num) (by linarith)
  have hlogd_pos : 0 < Real.log (d + 1) := by linarith
  have hQ_nn : 0 ≤ Q := by
    have := absLogHeight₁_nonneg_of_isAlgebraic hξ; dsimp only [Q]; positivity
  let ε : ℝ := (32 * (d + 1) ^ 2)⁻¹
  have hε_pos : 0 < ε := by positivity
  have hlog_inv_ε : -Real.log ε ≤ 7 * Real.log (d + 1) := by
    dsimp only [ε]
    rw [Real.log_inv, neg_neg, Real.log_mul (by norm_num) (pow_pos (by positivity) 2).ne',
      Real.log_pow, show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num, Real.log_pow]
    push_cast; linarith
  have hE_le_Q :
      PaperLib.Fourier.logSignedEnergy (smearedOrbitMeasure ξ ε) unitCirclePlanarHaar ≤ Q := by
    have hE := logSignedEnergy_smearedOrbitMeasure_le hξ hε_pos
    have hε_le : 2 * ε ≤ Real.log (d + 1) / d := by
      have h1 : 2 * ε = (16 * (d + 1) ^ 2)⁻¹ := by dsimp only [ε]; field_simp; ring
      have h2 : (16 * (d + 1) ^ 2)⁻¹ ≤ (2 * d)⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
      have h3 : (2 * d)⁻¹ ≤ Real.log (d + 1) / d := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hd_pos]; nlinarith
      linarith
    have hinv_le := div_le_div_of_nonneg_right hlog_inv_ε hd_pos.le
    have h78 : 7 * Real.log (d + 1) / d + Real.log (d + 1) / d = 8 * Real.log (d + 1) / d := by ring
    have h8_le : 8 * Real.log (d + 1) / d ≤ 64 * Real.log (d + 1) / d := by gcongr; norm_num
    dsimp only [Q]
    change PaperLib.Fourier.logSignedEnergy (smearedOrbitMeasure ξ ε) unitCirclePlanarHaar ≤
      4 * NumberField.absLogHeight₁ ξ + (-Real.log ε) / d + 2 * ε at hE
    linarith
  have hE4 := abs_smeared_lift_pairing_le hξ b hS hM_nn hQ_nn
    (sum_natAbs_mul_norm_sq_div_le c hS) hε_pos hE_le_Q
  rw [integral_trigPolyHarmonicLift_smearedOrbitMeasure hξ ε b S] at hE4
  have hQ_ge_inv : 1 / (d + 1) ^ 2 ≤ Q := by
    have h1 : 1 / (d + 1) ^ 2 ≤ 32 / d := by rw [div_le_div_iff₀ (by positivity) hd_pos]; nlinarith
    have h2 : 32 / d ≤ 64 * Real.log (d + 1) / d := by rw [div_le_div_iff₀ hd_pos hd_pos]; nlinarith
    have := absLogHeight₁_nonneg_of_isAlgebraic hξ; dsimp only [Q]; linarith
  have hE3 := abs_lift_avg_sub_smeared_le hξ b S hM_nn (sum_weighted_norm_div_eq c hS) hQ_ge_inv
  have hQ_ge_h : 4 * NumberField.absLogHeight₁ ξ ≤ Q :=
    le_add_of_nonneg_right (by positivity)
  have hE2 := abs_trigPolyEval_avg_sub_lift_avg_le hξ hne hh b S hM_nn
    (sum_weighted_norm_div_eq c hS) hQ_ge_h
  let Ψ := PaperLib.Fourier.trigPolyHarmonicLift b S
  have htri1 := abs_add_le (d⁻¹ * ∑ β ∈ roots, PaperLib.Fourier.trigPolyEval b S (β / ‖β‖) -
    d⁻¹ * ∑ β ∈ roots, Ψ (Complex.orthonormalBasisOneI.repr β))
    (d⁻¹ * ∑ β ∈ roots, Ψ (Complex.orthonormalBasisOneI.repr β))
  have htri2 := abs_add_le (d⁻¹ * ∑ β ∈ roots, Ψ (Complex.orthonormalBasisOneI.repr β) -
    d⁻¹ * ∑ β ∈ roots, ∫ θ : UnitAddCircle, Ψ (rootCircleMap β ε θ))
    (d⁻¹ * ∑ β ∈ roots, ∫ θ : UnitAddCircle, Ψ (rootCircleMap β ε θ))
  rw [sub_add_cancel] at htri1 htri2
  change |d⁻¹ * ∑ β ∈ roots, PaperLib.Fourier.trigPolyEval b S (β / ‖β‖)| ≤ 4 * M * Real.sqrt Q
  dsimp only [d, roots, ε, Ψ] at hE2 hE3 hE4 htri1 htri2 ⊢
  have hsum : (7 / 4) * M * Real.sqrt Q + ((1 / 4) * M * Real.sqrt Q + (3 / 2) * M * Real.sqrt Q) ≤
      4 * M * Real.sqrt Q := by
    have hMsqrt : 0 ≤ M * Real.sqrt Q := mul_nonneg hM_nn (Real.sqrt_nonneg Q)
    rw [show (7 / 4) * M * Real.sqrt Q + ((1 / 4) * M * Real.sqrt Q + (3 / 2) * M * Real.sqrt Q) =
      (7 / 2) * (M * Real.sqrt Q) by ring, show 4 * M * Real.sqrt Q = 4 * (M * Real.sqrt Q) by ring]
    linarith
  linarith

end TrigPolyDiscrepancy
end PaperLib.TorusEquidistribution
