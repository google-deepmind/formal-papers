module

public import PaperLib.Analysis.FiniteFieldRestriction.Kakeya

import PaperLib.Combinatorics.FiniteFieldIncidence.KakeyaMaximal
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Positivity
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# Ellenberg--Oberlin--Tao Finite-Field Kakeya Pillar and Paraboloid Interpolation

Formalization of the Ellenberg--Oberlin--Tao finite-field Kakeya maximal estimate
$K_{F, d}(d \to d) \le C_d$ ($d = m + 1 \ge 3$) proved under standard Lean axioms from
`FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal`, its universe-polymorphic finite-field
interface covering all $d \ge 2$ ($m \ge 1$), and Riesz--Thorin interpolation against the
$L^1 \to L^\infty$ endpoint $K_{F, d}(1 \to \infty) = 1$ under standard Lean axioms to obtain the
paraboloid-critical Kakeya bounds
$$K_{F, d}\Bigl(\frac{r}{r - 2} \longrightarrow \frac{r(d - 1)}{2}\Bigr) \le C_d^{2d / (r(d - 1))}$$
for all real $r \ge \frac{2d}{d - 1}$. Also records the $d = 2$ ($m = 1$) interpolated bound with
explicit constant $(\sqrt{2})^{4 / r}$ for $r \ge 4$ proved under standard Lean axioms.

## Main declarations

* `FiniteFieldRestriction.ellenberg_oberlin_tao_kakeya_maximal`: Ellenberg--Oberlin--Tao critical
  $L^d \to L^d$ Kakeya bound ($d = m + 1 \ge 3$) proved under standard Lean axioms.
* `FiniteFieldRestriction.kakeyaBestConst_self_le`: universe-polymorphic critical Kakeya bound
  for every $m \ge 1$ ($d = m + 1 \ge 2$).
* `FiniteFieldRestriction.kakeyaBestConst_paraboloid_interp_of_self_le`: Riesz--Thorin
  interpolation under standard Lean axioms deriving the paraboloid-critical Kakeya range from any
  critical $L^d \to L^d$ bound.
* `FiniteFieldRestriction.kakeyaBestConst_paraboloid_interp_dim_two_le`: $d = 2$ ($m = 1$)
  interpolated Kakeya estimate $K_{F, 2}(r / (r - 2) \to r / 2) \le (\sqrt{2})^{4 / r}$ ($r \ge 4$)
  under standard Lean axioms.
* `FiniteFieldRestriction.kakeyaBestConst_paraboloid_interp_le`: interpolated Kakeya maximal
  estimate for all $m \ge 1$ and $r \ge 2(m + 1)/m$.
* `FiniteFieldRestriction.kakeyaBestConst_paraboloid_interp_zmod3_six`: non-degeneracy witness over
  $\mathbb{F}_3$ at $r = 6$ under standard Lean axioms.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace FiniteFieldRestriction

/-! ### 1. Ellenberg--Oberlin--Tao Kakeya Maximal Theorem -/

private def appendLast {F : Type*} {m : ℕ} (v : Fin m → F) (t : F) : Fin (m + 1) → F :=
  fun i ↦ if h : i.val < m then v ⟨i.val, h⟩ else t

@[simp]
private lemma appendLast_last {F : Type*} {m : ℕ} (v : Fin m → F) (t : F) :
    appendLast v t (Fin.last m) = t := by
  simp [appendLast]

@[simp]
private lemma appendLast_castSucc {F : Type*} {m : ℕ} (v : Fin m → F) (t : F) (j : Fin m) :
    appendLast v t j.castSucc = v j := by
  simp [appendLast, j.isLt]

private lemma appendLast_add_smul {F : Type*} [Ring F] {m : ℕ} (z₀ v : Fin m → F) (t : F) :
    appendLast (z₀ + t • v) t = appendLast z₀ 0 + t • appendLast v 1 := by
  ext i
  dsimp only [appendLast, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private lemma appendLast_one_ne_zero {F : Type*} [Ring F] [Nontrivial F] {m : ℕ}
    (v : Fin m → F) : appendLast v (1 : F) ≠ 0 := fun h0 ↦ by
  have h1 : (1 : F) = 0 := by simpa using congrFun h0 (Fin.last m)
  exact one_ne_zero h1

private lemma appendLast_dir_injective {F : Type*} [Field F] {m : ℕ} :
    Function.Injective (fun v : Fin m → F ↦
      Projectivization.mk F (appendLast v (1 : F)) (appendLast_one_ne_zero v)) := by
  intro v₁ v₂ h
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' F (appendLast v₁ (1 : F))
    (appendLast v₂ (1 : F)) (appendLast_one_ne_zero v₁) (appendLast_one_ne_zero v₂)).1 h
  have hc1 : c = 1 := by
    have hlast := congrFun hc (Fin.last m)
    simpa [Pi.smul_apply] using hlast
  subst hc1
  rw [one_smul] at hc
  ext j
  have hj := congrFun hc j.castSucc
  simpa using hj.symm

private lemma kakeyaMaximal_le_finiteFieldIncidence {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    kakeyaMaximal h v ≤
      FiniteFieldIncidence.kakeyaMaximal
        (fun x : Fin (m + 1) → F ↦ ‖h (fun j : Fin m ↦ x j.castSucc, x (Fin.last m))‖)
        (Projectivization.mk F (appendLast v (1 : F)) (appendLast_one_ne_zero v)) := by
  classical
  obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal h v
  rw [← hz₀]
  let f : (Fin (m + 1) → F) → ℝ := fun x ↦ ‖h (fun j : Fin m ↦ x j.castSucc, x (Fin.last m))‖
  let p₀ : Fin (m + 1) → F := appendLast z₀ 0
  let ω := Projectivization.mk F (appendLast v (1 : F)) (appendLast_one_ne_zero v)
  have hinj : Function.Injective (fun t : F ↦ p₀ + t • appendLast v 1) := fun t₁ t₂ ht ↦ by
    have hlast := congrFun ht (Fin.last m)
    simpa [p₀, Pi.add_apply, Pi.smul_apply] using hlast
  have hterm : ∀ t : F, ‖h (z₀ + t • v, t)‖ = |f (p₀ + t • appendLast v 1)| := fun t ↦ by
    have hinit : (fun j : Fin m ↦ (p₀ + t • appendLast v 1) j.castSucc) = z₀ + t • v := by
      rw [← appendLast_add_smul]; ext j; simp
    have hlast : (p₀ + t • appendLast v 1) (Fin.last m) = t := by
      rw [← appendLast_add_smul]; simp
    dsimp only [f]
    rw [hinit, hlast, abs_of_nonneg (norm_nonneg _)]
  calc ∑ t : F, ‖h (z₀ + t • v, t)‖
      = ∑ t : F, |f (p₀ + t • appendLast v 1)| := Finset.sum_congr rfl fun t _ ↦ hterm t
    _ = ∑ x ∈ FiniteFieldIncidence.vecAffineLine p₀ (appendLast v 1), |f x| := by
        rw [FiniteFieldIncidence.vecAffineLine_def, Finset.sum_image fun _ _ _ _ ht ↦ hinj ht]
    _ = ∑ x ∈ FiniteFieldIncidence.vecAffineLineOfDir p₀ ω, |f x| := by
        rw [FiniteFieldIncidence.vecAffineLineOfDir_mk]
    _ ≤ FiniteFieldIncidence.kakeyaMaximal f ω :=
        FiniteFieldIncidence.sum_vecAffineLineOfDir_le_kakeyaMaximal f p₀ ω

universe u in
/-- **Ellenberg--Oberlin--Tao finite-field Kakeya maximal theorem** (Ellenberg, Oberlin, and Tao
2010, *Mathematika* 56(1), 1--25, Theorem 1.5 and Corollary 1.6): in every dimension
$d = m + 1 \ge 3$ ($m \ge 2$), there exists a constant $C_d > 0$ depending only on $d$ such that
$K_{F, d}(d \to d) \le C_d$ uniformly over all finite fields $F$. Proved under standard Lean
axioms by reducing to `FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal`. -/
theorem ellenberg_oberlin_tao_kakeya_maximal (m : ℕ) (hm : 2 ≤ m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : Type u) [Field F] [Fintype F],
      kakeyaBestConst F m ((m + 1 : ℕ) : ℝ≥0∞) ((m + 1 : ℕ) : ℝ≥0∞) ≤ C := by
  classical
  let d : ℕ := m + 1
  obtain ⟨C, hC_pos, hEOT⟩ :=
    FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal.{u} d (by omega)
  refine ⟨C, hC_pos, fun F _ _ ↦ ?_⟩
  let p : ℝ≥0∞ := (d : ℝ≥0∞)
  have hp1 : 1 ≤ p := by dsimp [p, d]; exact_mod_cast Nat.succ_pos m
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hptop : p ≠ ∞ := ENNReal.natCast_ne_top d
  rw [kakeyaBestConst_le_iff hp1 hp1 hC_pos.le]
  intro h
  let f : (Fin d → F) → ℝ := fun x ↦ ‖h (fun j : Fin m ↦ x j.castSucc, x (Fin.last m))‖
  let _instP : Fintype (Projectivization F (Fin d → F)) := Fintype.ofFinite _
  let dir : (Fin m → F) → Projectivization F (Fin d → F) := fun v ↦
    Projectivization.mk F (appendLast v (1 : F)) (appendLast_one_ne_zero v)
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
  have hdir_sum :
      ∑ v : Fin m → F, |kakeyaMaximal h v| ^ (d : ℝ) ≤
        ∑ ω : Projectivization F (Fin d → F),
          ‖FiniteFieldIncidence.kakeyaMaximal f ω‖ ^ (d : ℝ) := by
    have hstep :
        ∑ v : Fin m → F, |kakeyaMaximal h v| ^ (d : ℝ) ≤
          ∑ v : Fin m → F, ‖FiniteFieldIncidence.kakeyaMaximal f (dir v)‖ ^ (d : ℝ) := by
      refine Finset.sum_le_sum fun v _ ↦ Real.rpow_le_rpow (abs_nonneg _) ?_ hd_pos.le
      rw [abs_of_nonneg (kakeyaMaximal_nonneg h v),
        Real.norm_of_nonneg (FiniteFieldIncidence.kakeyaMaximal_nonneg f (dir v))]
      exact kakeyaMaximal_le_finiteFieldIncidence h v
    refine hstep.trans ?_
    rw [← Finset.sum_image (f := fun ω ↦ ‖FiniteFieldIncidence.kakeyaMaximal f ω‖ ^ (d : ℝ))
      fun _ _ _ _ hv ↦ appendLast_dir_injective hv]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hnorm_dir :
      kakeyaDirLpNorm p (kakeyaMaximal h) ≤
        q ^ (-(m : ℝ) / (d : ℝ)) *
          MeasureTheory.finiteLpNorm p (FiniteFieldIncidence.kakeyaMaximal f) := by
    have hpow :
        kakeyaDirLpNorm p (kakeyaMaximal h) ^ (d : ℝ) ≤
          (q ^ (-(m : ℝ)) *
            MeasureTheory.finiteLpNorm p (FiniteFieldIncidence.kakeyaMaximal f) ^ (d : ℝ)) := by
      rw [show (d : ℝ) = p.toReal from (ENNReal.toReal_natCast d).symm,
        kakeyaDirLpNorm_rpow hp0 hptop, MeasureTheory.finiteLpNorm_rpow_eq_sum hp0 hptop,
        ENNReal.toReal_natCast]
      exact mul_le_mul_of_nonneg_left hdir_sum (Real.rpow_nonneg hq_pos.le _)
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (kakeyaDirLpNorm_nonneg p _) _)
      hpow (by positivity : 0 ≤ 1 / (d : ℝ))
    have hlhs :
        (kakeyaDirLpNorm p (kakeyaMaximal h) ^ (d : ℝ)) ^ (1 / (d : ℝ)) =
          kakeyaDirLpNorm p (kakeyaMaximal h) := by
      rw [← Real.rpow_mul (kakeyaDirLpNorm_nonneg p _), mul_one_div_cancel hd_pos.ne',
        Real.rpow_one]
    have hrhs :
        (q ^ (-(m : ℝ)) *
            MeasureTheory.finiteLpNorm p (FiniteFieldIncidence.kakeyaMaximal f) ^ (d : ℝ)) ^
            (1 / (d : ℝ)) =
          q ^ (-(m : ℝ) / (d : ℝ)) *
            MeasureTheory.finiteLpNorm p (FiniteFieldIncidence.kakeyaMaximal f) := by
      rw [Real.mul_rpow (Real.rpow_nonneg hq_pos.le _)
          (Real.rpow_nonneg (MeasureTheory.finiteLpNorm_nonneg p _) _),
        ← Real.rpow_mul hq_pos.le,
        ← Real.rpow_mul (MeasureTheory.finiteLpNorm_nonneg p _),
        mul_one_div_cancel hd_pos.ne', Real.rpow_one, mul_one_div]
    exact hlhs ▸ hrhs ▸ hrpow
  have hdom : MeasureTheory.finiteLpNorm p f = kakeyaDomLpNorm p h := by
    let e : (Fin d → F) ≃ (Fin m → F) × F :=
      { toFun := fun x ↦ (fun j : Fin m ↦ x j.castSucc, x (Fin.last m))
        invFun := fun η ↦ appendLast η.1 η.2
        left_inv := fun x ↦ by
          ext i
          dsimp only [appendLast]
          split_ifs with hlt
          · rfl
          · congr 1; ext; change m = i.val; have := i.isLt; omega
        right_inv := fun η ↦ by
          refine Prod.ext (funext fun j ↦ ?_) ?_ <;> simp }
    rw [MeasureTheory.finiteLpNorm_eq_sum_rpow hp0 hptop,
      kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop, ffLpNorm_def]
    simp only [p, ENNReal.toReal_natCast]
    congr 1
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    simp [f, e]
  have hpow_cancel : q ^ (-(m : ℝ) / (d : ℝ)) * q ^ (((d : ℝ) - 1) / (d : ℝ)) = 1 := by
    rw [← Real.rpow_add hq_pos]
    have hexp : -(m : ℝ) / (d : ℝ) + ((d : ℝ) - 1) / (d : ℝ) = 0 := by
      dsimp [d]; push_cast; ring
    rw [hexp, Real.rpow_zero]
  calc kakeyaDirLpNorm p (kakeyaMaximal h)
      ≤ q ^ (-(m : ℝ) / (d : ℝ)) *
          MeasureTheory.finiteLpNorm p (FiniteFieldIncidence.kakeyaMaximal f) := hnorm_dir
    _ ≤ q ^ (-(m : ℝ) / (d : ℝ)) *
          (C * q ^ (((d : ℝ) - 1) / (d : ℝ)) * MeasureTheory.finiteLpNorm p f) :=
        mul_le_mul_of_nonneg_left (hEOT f) (Real.rpow_nonneg hq_pos.le _)
    _ = C * (q ^ (-(m : ℝ) / (d : ℝ)) * q ^ (((d : ℝ) - 1) / (d : ℝ))) *
          kakeyaDomLpNorm p h := by rw [hdom]; ring
    _ = C * kakeyaDomLpNorm p h := by rw [hpow_cancel, mul_one]

/-- Universe-polymorphic critical $L^{m + 1} \to L^{m + 1}$ Kakeya maximal bound for every
dimension $d = m + 1 \ge 2$ ($m \ge 1$), combining the planar bound `kakeyaBestConst_planar_two_le`
($m = 1$) with `ellenberg_oberlin_tao_kakeya_maximal` ($m \ge 2$) under standard Lean axioms. -/
theorem kakeyaBestConst_self_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Type*} [Field F] [Fintype F],
      kakeyaBestConst F m ((m + 1 : ℕ) : ℝ≥0∞) ((m + 1 : ℕ) : ℝ≥0∞) ≤ C := by
  by_cases hm1 : m = 1
  · subst hm1
    refine ⟨Real.sqrt 2, Real.one_le_sqrt.mpr (by norm_num), fun {F} _ _ ↦ ?_⟩
    simpa using kakeyaBestConst_planar_two_le F
  have hm2 : 2 ≤ m := by omega
  obtain ⟨C, _, hC⟩ := ellenberg_oberlin_tao_kakeya_maximal m hm2
  exact ⟨max C 1, le_max_right C 1, fun {F} _ _ ↦ (hC F).trans (le_max_left C 1)⟩

/-! ### 2. Riesz--Thorin Interpolation to the Paraboloid Range -/

private lemma eLpNorm_count_eq_kakeyaDomLpNorm {F : Type*} [Fintype F] {m : ℕ}
    [MeasurableSpace ((Fin m → F) × F)] [MeasurableSingletonClass ((Fin m → F) × F)]
    {s : ℝ≥0∞} (hs0 : s ≠ 0) (hstop : s ≠ ∞) (f : (Fin m → F) × F → ℂ) :
    MeasureTheory.eLpNorm f s MeasureTheory.Measure.count =
      ENNReal.ofReal (kakeyaDomLpNorm s f) := by
  have hspos : 0 < s.toReal := ENNReal.toReal_pos hs0 hstop
  rw [MeasureTheory.eLpNorm_count_eq_tsum hs0 hstop,
    kakeyaDomLpNorm_of_ne_zero_of_ne_top hs0 hstop, ffLpNorm_def, tsum_fintype]
  have hsum : (∑ η : (Fin m → F) × F, ‖f η‖ₑ ^ s.toReal) =
      ENNReal.ofReal (∑ η : (Fin m → F) × F, ‖f η‖ ^ s.toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _]
    refine Finset.sum_congr rfl fun η _ ↦ ?_
    rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hspos.le]
  rw [hsum, ← ENNReal.ofReal_rpow_of_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)]

private lemma eLpNorm_prob_eq_kakeyaDirLpNorm {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    [MeasurableSpace (Fin m → F)] [MeasurableSingletonClass (Fin m → F)]
    {t : ℝ≥0∞} (ht0 : t ≠ 0) (g : (Fin m → F) → ℂ) :
    MeasureTheory.eLpNorm g t
        ((((Fintype.card F : ℝ≥0∞)⁻¹) ^ m) • MeasureTheory.Measure.count) =
      ENNReal.ofReal (kakeyaDirLpNorm t (fun v ↦ ‖g v‖)) := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  let c : ℝ≥0∞ := ((Fintype.card F : ℝ≥0∞)⁻¹) ^ m
  have hc0 : c ≠ 0 :=
    pow_ne_zero m (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top (Fintype.card F)))
  rw [MeasureTheory.eLpNorm_smul_measure_of_ne_zero hc0]
  by_cases httop : t = ∞
  · rw [httop, ENNReal.div_top, ENNReal.toReal_zero, ENNReal.rpow_zero, smul_eq_mul, one_mul,
      MeasureTheory.eLpNorm_count_top, kakeyaDirLpNorm_top, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_finset_sup]
    refine le_antisymm (iSup_le fun v ↦ ?_) (Finset.sup_le fun v _ ↦ ?_)
    · calc
        ‖g v‖ₑ = ((‖‖g v‖‖₊ : ℝ≥0) : ℝ≥0∞) := by rw [← eNorm_eq_nnNorm]; simp
        _ ≤ Finset.univ.sup (fun w : Fin m → F ↦ (‖‖g w‖‖₊ : ℝ≥0∞)) :=
          Finset.le_sup (f := fun w : Fin m → F ↦ (‖‖g w‖‖₊ : ℝ≥0∞)) (Finset.mem_univ v)
    · calc
        ((‖‖g v‖‖₊ : ℝ≥0) : ℝ≥0∞) = ‖g v‖ₑ := by rw [← eNorm_eq_nnNorm]; simp
        _ ≤ ⨆ w : Fin m → F, ‖g w‖ₑ := le_iSup (fun w : Fin m → F ↦ ‖g w‖ₑ) v
  have htpos : 0 < t.toReal := ENNReal.toReal_pos ht0 httop
  rw [MeasureTheory.eLpNorm_count_eq_tsum ht0 httop, tsum_fintype,
    kakeyaDirLpNorm_of_ne_zero_of_ne_top ht0 httop, smul_eq_mul, one_div, ENNReal.toReal_inv]
  have hc_ofReal : c = ENNReal.ofReal ((Fintype.card F : ℝ) ^ (-(m : ℝ))) := by
    dsimp [c]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hcard_pos,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr hcard_pos.le), Real.rpow_neg hcard_pos.le,
      Real.rpow_natCast, inv_pow]
  have hsum : (∑ v : Fin m → F, ‖g v‖ₑ ^ t.toReal) =
      ENNReal.ofReal (∑ v : Fin m → F, |‖g v‖| ^ t.toReal) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [abs_of_nonneg (norm_nonneg _), ← ofReal_norm,
      ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) htpos.le]
  rw [hc_ofReal, hsum, ← one_div,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hcard_pos.le _),
    ← ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hcard_pos.le _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (by positivity)]

private lemma kakeya_interp_exponents {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (hr_lt : 2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) < r) :
    let θ : ℝ := 2 * ((m + 1 : ℕ) : ℝ) / (r * (m : ℝ))
    0 < θ ∧ θ < 1 ∧ 1 ≤ ENNReal.ofReal (r / (r - 2)) ∧ 1 ≤ ENNReal.ofReal (r * (m : ℝ) / 2) ∧
      (ENNReal.ofReal (r / (r - 2)))⁻¹ =
        ENNReal.ofReal (1 - θ) * (1 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ ∧
      (ENNReal.ofReal (r * (m : ℝ) / 2))⁻¹ =
        ENNReal.ofReal (1 - θ) * (∞ : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ := by
  intro θ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr_gt2 : 2 < r := by
    have h2 : (2 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos]; push_cast; linarith
    exact h2.trans hr_lt
  have hr0 : r ≠ 0 := by linarith
  have hm1_ne0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := (div_lt_one (by positivity)).mpr ((div_lt_iff₀ hm_pos).mp hr_lt)
  have hp₁_inv : (((m + 1 : ℕ) : ℝ≥0∞))⁻¹ = ENNReal.ofReal (((m + 1 : ℕ) : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_inv_of_pos (by positivity)]
  refine ⟨hθ_pos, hθ_lt1,
    ENNReal.one_le_ofReal.mpr ((one_le_div (by linarith)).mpr (by linarith)),
    ENNReal.one_le_ofReal.mpr ((one_le_div zero_lt_two).mpr (by nlinarith)), ?_, ?_⟩
  · rw [inv_one, mul_one, ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)),
      inv_div, hp₁_inv, ← ENNReal.ofReal_mul hθ_pos.le,
      ← ENNReal.ofReal_add (sub_nonneg.mpr hθ_lt1.le) (mul_nonneg hθ_pos.le (by positivity))]
    congr 1; dsimp [θ]; field_simp; push_cast; ring
  · rw [ENNReal.inv_top, mul_zero, zero_add,
      ← ENNReal.ofReal_inv_of_pos (div_pos (by positivity) zero_lt_two), inv_div,
      hp₁_inv, ← ENNReal.ofReal_mul hθ_pos.le]
    congr 1; dsimp [θ]; field_simp

private lemma kakeyaBestConst_paraboloid_interp_strict {F : Type*} [Ring F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hself : kakeyaBestConst F m ((m + 1 : ℕ) : ℝ≥0∞) ((m + 1 : ℕ) : ℝ≥0∞) ≤ C₀)
    {r : ℝ} (hr_lt : 2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) < r) (h : (Fin m → F) × F → ℂ) :
    kakeyaDirLpNorm (ENNReal.ofReal (r * (m : ℝ) / 2)) (kakeyaMaximal h) ≤
      C₀ ^ (2 * ((m + 1 : ℕ) : ℝ) / (r * (m : ℝ))) *
        kakeyaDomLpNorm (ENNReal.ofReal (r / (r - 2))) h := by
  let θ : ℝ := 2 * ((m + 1 : ℕ) : ℝ) / (r * (m : ℝ))
  let p : ℝ≥0∞ := ENNReal.ofReal (r / (r - 2))
  let q : ℝ≥0∞ := ENNReal.ofReal (r * (m : ℝ) / 2)
  let p₁ : ℝ≥0∞ := ((m + 1 : ℕ) : ℝ≥0∞)
  obtain ⟨hθ_pos, hθ_lt1, hp1, hq1, hp_inv, hq_inv⟩ := kakeya_interp_exponents hm hr_lt
  have hCθ_nn : 0 ≤ C₀ ^ θ := Real.rpow_nonneg (zero_le_one.trans hC₀) θ
  let α := (Fin m → F) × F
  let β := Fin m → F
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤
  let _ : MeasurableSingletonClass β := ⟨fun _ ↦ trivial⟩
  let μ : MeasureTheory.Measure α := MeasureTheory.Measure.count
  let ν : MeasureTheory.Measure β :=
    (((Fintype.card F : ℝ≥0∞)⁻¹) ^ m) • MeasureTheory.Measure.count
  choose z₀ hz₀ using fun v : β ↦ exists_sum_norm_eq_kakeyaMaximal h v
  let ω : α → ℂ := fun η ↦ if h η = 0 then 1 else star (h η) / (‖h η‖ : ℂ)
  have hω_norm : ∀ η : α, ‖ω η‖ = 1 := fun η ↦ by
    dsimp [ω]
    by_cases hη : h η = 0
    · simp [hη]
    · simp only [hη, ↓reduceIte, norm_div, Complex.norm_conj,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hη)
  have hω_mul : ∀ η : α, ω η * h η = (‖h η‖ : ℂ) := fun η ↦ by
    dsimp [ω]
    by_cases hη : h η = 0
    · simp [hη]
    · simp only [hη, ↓reduceIte, div_mul_eq_mul_div]
      rw [Complex.conj_mul']
      have hn : (‖h η‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hη)
      rw [sq, mul_div_cancel_right₀ _ hn]
  let T₀ : (α → ℂ) →ₗ[ℂ] (β → ℂ) :=
    { toFun := fun f v ↦ ∑ t : F, ω (z₀ v + t • v, t) * f (z₀ v + t • v, t)
      map_add' := fun f₁ f₂ ↦ funext fun v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun a f ↦ funext fun v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ ?_; ring }
  have hT₀_le : ∀ (f : α → ℂ) (v : β), ‖T₀ f v‖ ≤ kakeyaMaximal f v := fun f v ↦ by
    calc
      ‖T₀ f v‖ ≤ ∑ t : F, ‖ω (z₀ v + t • v, t) * f (z₀ v + t • v, t)‖ := norm_sum_le _ _
      _ = ∑ t : F, ‖f (z₀ v + t • v, t)‖ := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          rw [norm_mul, hω_norm, one_mul]
      _ ≤ kakeyaMaximal f v := sum_norm_le_kakeyaMaximal f (z₀ v) v
  have hT₀_h : ∀ v : β, ‖T₀ h v‖ = kakeyaMaximal h v := fun v ↦ by
    have hsum : T₀ h v = ((kakeyaMaximal h v : ℝ) : ℂ) := by
      dsimp [T₀]; simp_rw [hω_mul, ← Complex.ofReal_sum, hz₀ v]
    rw [hsum, Complex.norm_real, Real.norm_of_nonneg (kakeyaMaximal_nonneg h v)]
  let T : MeasureTheory.SimpleFunc α ℂ →ₗ[ℂ] (β →ₘ[ν] ℂ) :=
    { toFun := fun s ↦ MeasureTheory.AEEqFun.mk (T₀ s)
        (Measurable.of_discrete.aestronglyMeasurable)
      map_add' := fun s₁ s₂ ↦ by
        rw [MeasureTheory.AEEqFun.mk_add_mk]
        exact MeasureTheory.AEEqFun.mk_eq_mk.mpr (Filter.Eventually.of_forall fun v ↦ by
          simp [FunLike.coe_add])
      map_smul' := fun a s ↦ by
        simp only [RingHom.id_apply, MeasureTheory.AEEqFun.smul_mk]
        exact MeasureTheory.AEEqFun.mk_eq_mk.mpr (Filter.Eventually.of_forall fun v ↦ by
          simp [FunLike.coe_smul]) }
  have heLpNorm_T : ∀ {t : ℝ≥0∞} (ht0 : t ≠ 0) (s : MeasureTheory.SimpleFunc α ℂ),
      MeasureTheory.eLpNorm (T s) t ν ≤ ENNReal.ofReal (kakeyaDirLpNorm t (kakeyaMaximal s)) := by
    intro t ht0 s
    dsimp [T]
    rw [MeasureTheory.eLpNorm_congr_ae (MeasureTheory.AEEqFun.coeFn_mk _ _),
      eLpNorm_prob_eq_kakeyaDirLpNorm ht0]
    refine ENNReal.ofReal_le_ofReal (kakeyaDirLpNorm_mono_abs t fun v ↦ ?_)
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (kakeyaMaximal_nonneg s v)]
    exact hT₀_le s v
  let M₀ : ℝ≥0 := 1
  let M₁ : ℝ≥0 := ⟨C₀, zero_le_one.trans hC₀⟩
  have h₀ : ∀ s : MeasureTheory.SimpleFunc α ℂ,
      MeasureTheory.eLpNorm (T s) ⊤ ν ≤ (M₀ : ℝ≥0∞) * MeasureTheory.eLpNorm s 1 μ := fun s ↦ by
    refine (heLpNorm_T ENNReal.top_ne_zero s).trans ?_
    rw [eLpNorm_count_eq_kakeyaDomLpNorm one_ne_zero ENNReal.one_ne_top s,
      show (M₀ : ℝ≥0∞) = 1 from rfl, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := kakeyaDirLpNorm_kakeyaMaximal_le (F := F) (m := m) le_rfl le_top (⇑s)
    rwa [kakeyaBestConst_one_top F m, one_mul] at h1
  have h₁ : ∀ s : MeasureTheory.SimpleFunc α ℂ,
      MeasureTheory.eLpNorm (T s) p₁ ν ≤ (M₁ : ℝ≥0∞) * MeasureTheory.eLpNorm s p₁ μ := fun s ↦ by
    have hp₁0 : p₁ ≠ 0 := by positivity
    have hp₁top : p₁ ≠ ∞ := ENNReal.natCast_ne_top (m + 1)
    have hp₁1 : 1 ≤ p₁ := by dsimp [p₁]; exact_mod_cast Nat.succ_pos m
    refine (heLpNorm_T hp₁0 s).trans ?_
    rw [eLpNorm_count_eq_kakeyaDomLpNorm hp₁0 hp₁top s,
      show (M₁ : ℝ≥0∞) = ENNReal.ofReal C₀ from ENNReal.ofReal_coe_nnreal.symm,
      ← ENNReal.ofReal_mul (zero_le_one.trans hC₀)]
    exact ENNReal.ofReal_le_ofReal ((kakeyaDirLpNorm_kakeyaMaximal_le hp₁1 hp₁1 (⇑s)).trans
      (mul_le_mul_of_nonneg_right hself (kakeyaDomLpNorm_nonneg p₁ _)))
  have hinterp := TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := T) (μ := μ) (ν := ν)
    le_top (by exact_mod_cast Nat.succ_pos m) ⟨hθ_pos, hθ_lt1⟩ hp_inv hq_inv
    ENNReal.ofReal_ne_top h₀ h₁ (MeasureTheory.SimpleFunc.ofFinite h)
  have hL : MeasureTheory.eLpNorm (T (MeasureTheory.SimpleFunc.ofFinite h)) q ν =
      ENNReal.ofReal (kakeyaDirLpNorm q (kakeyaMaximal h)) := by
    dsimp [T]
    rw [MeasureTheory.eLpNorm_congr_ae (MeasureTheory.AEEqFun.coeFn_mk _ _),
      eLpNorm_prob_eq_kakeyaDirLpNorm (zero_lt_one.trans_le hq1).ne',
      show (⇑(MeasureTheory.SimpleFunc.ofFinite h) : α → ℂ) = h from rfl]
    simp [hT₀_h]; rfl
  have hR : ↑(M₀ ^ (1 - θ) * M₁ ^ θ) *
      MeasureTheory.eLpNorm (MeasureTheory.SimpleFunc.ofFinite h) p μ =
      ENNReal.ofReal (C₀ ^ θ * kakeyaDomLpNorm p h) := by
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
    rw [eLpNorm_count_eq_kakeyaDomLpNorm hp0 ENNReal.ofReal_ne_top]
    have hM : ((M₀ ^ (1 - θ) * M₁ ^ θ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (C₀ ^ θ) := by
      rw [← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_rpow]
      change (1 : ℝ) ^ (1 - θ) * C₀ ^ θ = C₀ ^ θ
      rw [Real.one_rpow, one_mul]
    rw [hM, ← ENNReal.ofReal_mul hCθ_nn]; rfl
  rw [hL, hR, ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCθ_nn (kakeyaDomLpNorm_nonneg p h))]
    at hinterp
  exact hinterp

/-- **Riesz--Thorin interpolation of Kakeya bounds onto the paraboloid line.** Given any
critical $L^{m + 1} \to L^{m + 1}$ bound $K_{F, m + 1}(m + 1 \to m + 1) \le C_0$ with $C_0 \ge 1$
($m \ge 1$), interpolating against the $L^1 \to L^\infty$ endpoint `kakeyaBestConst_one_top` under
standard Lean axioms via `TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top` yields
$K_{F, m + 1}(r / (r - 2) \to r m / 2) \le C_0^{2 (m + 1) / (r m)}$ for every real
$r \ge 2 (m + 1) / m$. -/
theorem kakeyaBestConst_paraboloid_interp_of_self_le {F : Type*} [Ring F] [Fintype F]
    {m : ℕ} (hm : 1 ≤ m) {C₀ : ℝ} (hC₀ : 1 ≤ C₀)
    (hself : kakeyaBestConst F m ((m + 1 : ℕ) : ℝ≥0∞) ((m + 1 : ℕ) : ℝ≥0∞) ≤ C₀)
    {r : ℝ} (hr : 2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ r) :
    kakeyaBestConst F m (ENNReal.ofReal (r / (r - 2))) (ENNReal.ofReal (r * (m : ℝ) / 2)) ≤
      C₀ ^ (2 * ((m + 1 : ℕ) : ℝ) / (r * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  rcases eq_or_lt_of_le hr with rfl | hr_lt
  · have hp_eq : 2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) /
        (2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 2) = ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    have hq_eq : 2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) * (m : ℝ) / 2 = ((m + 1 : ℕ) : ℝ) := by
      field_simp
    have hexp_eq : 2 * ((m + 1 : ℕ) : ℝ) / (2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) * (m : ℝ)) = 1 := by
      field_simp
    rw [hp_eq, hq_eq, hexp_eq, ENNReal.ofReal_natCast, Real.rpow_one]
    exact hself
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr_gt2 : 2 < r := by
    have h2 : (2 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by
      rw [lt_div_iff₀ hm_pos]; push_cast; linarith
    exact h2.trans hr_lt
  have hp1 : 1 ≤ ENNReal.ofReal (r / (r - 2)) :=
    ENNReal.one_le_ofReal.mpr ((one_le_div (by linarith)).mpr (by linarith))
  have hq1 : 1 ≤ ENNReal.ofReal (r * (m : ℝ) / 2) :=
    ENNReal.one_le_ofReal.mpr ((one_le_div zero_lt_two).mpr (by nlinarith))
  have hCθ_nn : 0 ≤ C₀ ^ (2 * ((m + 1 : ℕ) : ℝ) / (r * (m : ℝ))) :=
    Real.rpow_nonneg (zero_le_one.trans hC₀) _
  rw [kakeyaBestConst_le_iff hp1 hq1 hCθ_nn]
  exact fun h ↦ kakeyaBestConst_paraboloid_interp_strict hm hC₀ hself hr_lt h

/-- **Planar ($d = 2$, $m = 1$) interpolated Kakeya maximal bound:** for every finite field $F$ and
every real $r \ge 4$, $K_{F, 2}(r / (r - 2) \to r / 2) \le (\sqrt{2})^{4 / r}$. Proved under
standard Lean axioms without invoking `ellenberg_oberlin_tao_kakeya_maximal`. -/
theorem kakeyaBestConst_paraboloid_interp_dim_two_le {F : Type*} [Field F] [Fintype F]
    {r : ℝ} (hr : 4 ≤ r) :
    kakeyaBestConst F 1 (ENNReal.ofReal (r / (r - 2))) (ENNReal.ofReal (r / 2)) ≤
      (Real.sqrt 2) ^ (4 / r) := by
  have hC₀ : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hself : kakeyaBestConst F 1 ((1 + 1 : ℕ) : ℝ≥0∞) ((1 + 1 : ℕ) : ℝ≥0∞) ≤ Real.sqrt 2 := by
    simpa using kakeyaBestConst_planar_two_le F
  have hr' : 2 * ((1 + 1 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) ≤ r := by push_cast; linarith
  have h := kakeyaBestConst_paraboloid_interp_of_self_le (m := 1) le_rfl hC₀ hself hr'
  rw [show (2 : ℝ) * ((1 + 1 : ℕ) : ℝ) / (r * ((1 : ℕ) : ℝ)) = 4 / r by push_cast; ring,
    show r * ((1 : ℕ) : ℝ) / 2 = r / 2 by push_cast; ring] at h
  exact h

/-- **Ellenberg--Oberlin--Tao interpolated Kakeya maximal theorem:** for every dimension
$d = m + 1 \ge 2$ ($m \ge 1$), there exists $C_d \ge 1$ depending only on $d$ such that
$K_{F, d}(r / (r - 2) \to r (d - 1) / 2) \le C_d^{2 d / (r (d - 1))}$ uniformly over all finite
fields $F$ and all real exponents $r \ge 2 d / (d - 1)$. -/
theorem kakeyaBestConst_paraboloid_interp_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {F : Type*} [Field F] [Fintype F] {r : ℝ},
      2 * ((m + 1 : ℕ) : ℝ) / (m : ℝ) ≤ r →
        kakeyaBestConst F m (ENNReal.ofReal (r / (r - 2))) (ENNReal.ofReal (r * (m : ℝ) / 2)) ≤
          C ^ (2 * ((m + 1 : ℕ) : ℝ) / (r * (m : ℝ))) := by
  obtain ⟨C, hC1, hC⟩ := kakeyaBestConst_self_le m hm
  exact ⟨C, hC1, fun {_} _ _ {_} hr ↦ kakeyaBestConst_paraboloid_interp_of_self_le hm hC1 hC hr⟩

/-! ### 3. Non-Degeneracy Witness over `ZMod 3` -/

/-- Interpolated Kakeya witness over $\mathbb{F}_3$ at $r = 6$ under standard Lean axioms:
$K_{\mathbb{F}_3, 2}(3/2 \to 3) \le (\sqrt{2})^{2/3}$. -/
theorem kakeyaBestConst_paraboloid_interp_zmod3_six :
    kakeyaBestConst (ZMod 3) 1 (ENNReal.ofReal (3 / 2)) 3 ≤ (Real.sqrt 2) ^ (2 / 3 : ℝ) := by
  have h := kakeyaBestConst_paraboloid_interp_dim_two_le (F := ZMod 3) (r := 6) (by norm_num)
  norm_num at h
  exact h

end FiniteFieldRestriction
