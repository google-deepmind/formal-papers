module

public import Mathlib.Algebra.Order.Ring.IsNonarchimedean
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.FieldTheory.IsAlgClosed.Basic.Characterization
import PaperLib.FieldTheory.IsAlgClosed.Basic.Closure
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Polynomial.Cardinal
import Mathlib.Analysis.Polynomial.Factorization
import Mathlib.NumberTheory.Ostrowski
import Mathlib.RingTheory.Algebraic.Cardinality
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Complete Archimedean Characterization and Endomorphisms of the Complex Field

This module formalizes the analytic-topological and Steinitz-cardinal characterizations of `ℂ`,
together with Darboux–Ostrowski rigidity of continuous complex endomorphisms and the existence of
nonsurjective self-embeddings and discontinuous automorphisms:

1. **Archimedean normed fields**: `NormedField.IsArchimedean F` (`∃ n : ℕ, 1 < ‖(n : F)‖`) holds
   iff `norm : F → ℝ` fails `IsNonarchimedean`
   (`NormedField.isArchimedean_iff_not_isNonarchimedean`),
   forces `CharZero F` (`NormedField.IsArchimedean.charZero`), and separates `ℝ`, `ℂ`, `ℚ` from
   every `ℚ_[p]` (`NormedField.not_isArchimedean_padic`).
2. **Ostrowski–Gelfand–Mazur classification**: for any complete archimedean normed field `F`,
   Ostrowski's theorem on `ℚ` yields a unique `c = NormedField.archimedeanExponent F ∈ (0, 1]`
   (`Real.logb 2 ‖(2 : F)‖`) with `‖(q : F)‖ = |(q : ℝ)| ^ c`, and uniform extension yields a
   unique continuous `NormedField.realRingHom F : ℝ →+* F` with `‖φ r‖ = |r| ^ c`. A clopen
   quadratic-minimum argument proves `Algebra.IsAlgebraic ℝ F`, classifying `F` up to homeomorphic
   ring isomorphism and `c`-power norm law as `ℝ` or `ℂ` (`NormedField.ostrowski_archimedean`,
   `NormedField.isAlgClosed_iff_nonempty_ringEquiv_complex_of_isArchimedean`).
3. **Steinitz self-embeddings and Darboux–Ostrowski rigidity on `ℂ`**: `K ≃+* ℂ` exists iff
   `CharZero K`, `IsAlgClosed K`, and `#K = Cardinal.lift.{u} Cardinal.continuum`
   (`Complex.nonempty_ringEquiv_iff`), yielding `AlgebraicClosure (RatFunc ℂ) ≃+* ℂ` and
   nonsurjective endomorphisms `ℂ →+* ℂ` (`Complex.exists_ringHom_not_surjective`). Continuity,
   being `RingHom.id ℂ` or `starRingEnd ℂ`, preserving `ℝ`, preserving norms, and boundedness on a
   nonempty open disk are equivalent (`Complex.continuous_ringHom_tfae`), while transcendental
   lifting yields wild automorphisms (`Complex.exists_ringEquiv_not_continuous`).

## Main declarations

- `NormedField.IsArchimedean`, `NormedField.isArchimedean_def`, `NormedField.isArchimedean_iff`,
  `NormedField.not_isArchimedean_iff`, `NormedField.isArchimedean_iff_of_ringEquiv_of_norm_rpow`,
  `NormedField.instIsArchimedeanReal`, `NormedField.instIsArchimedeanComplex`,
  `NormedField.instIsArchimedeanRat`, `NormedField.not_isArchimedean_padic`,
  `NormedField.not_isArchimedean_padic_two`: archimedean normed fields and `p`-adic separation.
- `NormedField.isArchimedean_iff_not_isNonarchimedean`,
  `NormedField.not_isArchimedean_iff_isNonarchimedean`,
  `NormedField.isArchimedean_iff_not_isUltrametricDist`, `NormedField.IsArchimedean.charZero`,
  `NormedField.IsArchimedean.one_lt_norm_natCast`, `NormedField.IsArchimedean.one_lt_norm_two`:
  equivalence with failure of `IsNonarchimedean`, characteristic zero, and growth on `ℕ`.
- `NormedField.archimedeanExponent`, `NormedField.archimedeanExponent_def`,
  `NormedField.archimedeanExponent_mem_Ioc`, `NormedField.norm_ratCast_eq_rpow`,
  `NormedField.existsUnique_archimedean_exponent`, `NormedField.realRingHom`,
  `NormedField.continuous_realRingHom`, `NormedField.norm_realRingHom`,
  `NormedField.eq_realRingHom_of_continuous`,
  `NormedField.existsUnique_continuous_ringHom_real`: Ostrowski exponent and continuous `ℝ →+* F`.
- `Real.instSubsingletonRingEquiv`, `NormedField.norm_eq_rpow_of_ringEquiv_real`,
  `NormedField.isHomeomorph_of_ringEquiv_real`,
  `NormedField.ostrowski_archimedean_of_isAlgClosed`,
  `NormedField.ostrowski_archimedean_of_not_isAlgClosed`, `NormedField.ostrowski_archimedean`,
  `NormedField.isAlgClosed_iff_nonempty_ringEquiv_complex_of_isArchimedean`,
  `NormedField.isAlgClosed_iff_exists_isHomeomorph_ringEquiv_complex_of_isArchimedean`:
  Ostrowski–Gelfand–Mazur classification of complete archimedean normed fields.
- `Complex.nonempty_ringEquiv_iff`, `Complex.nonempty_ringEquiv_algebraicClosure_ratFunc`,
  `Complex.exists_ringHom_not_surjective`, `Complex.mapsTo_range_ofReal_iff`,
  `Complex.continuous_ringHom_tfae`, `Complex.continuous_ringHom_iff_eq_id_or_conj`,
  `Complex.continuous_ringHom_iff_mapsTo_range_ofReal`,
  `Complex.continuous_ringHom_iff_forall_ofReal`, `Complex.continuous_ringHom_iff_norm_eq`,
  `Complex.continuous_ringHom_iff_exists_isBounded_image_ball`,
  `Complex.not_isBounded_image_ball_of_not_continuous`, `Complex.exists_ringEquiv_not_continuous`,
  `Complex.exists_ringEquiv_not_isBounded_image_ball`: Steinitz classification, self-embeddings,
  Darboux–Ostrowski rigidity, and wild automorphisms of `ℂ`.

## References

* Petr Kiyashko, *Bases for counting functions on free monoids and groups*, arXiv:2306.15520
  (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Polynomial Set
open scoped Cardinal Topology

namespace Real

/-- Every semiring `R` admits at most one ring isomorphism `R ≃+* ℝ`, since `RingHom.id ℝ` is the
unique ring endomorphism of `ℝ`. -/
instance instSubsingletonRingEquiv {R : Type*} [Semiring R] :
    Subsingleton (R ≃+* ℝ) :=
  ⟨fun e₁ e₂ ↦ RingEquiv.ext fun x ↦ by
    simpa only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] using
      Real.ringHom_apply (e₂.symm.trans e₁) (e₂ x)⟩

end Real

namespace NormedField

/-! ### Archimedean normed fields and the strong triangle inequality -/

/-- A normed field `F` is *archimedean* if its canonical natural-number multiples are unbounded in
norm, equivalently if `1 < ‖(n : F)‖` for some `n : ℕ`. -/
class IsArchimedean (F : Type*) [NormedField F] : Prop where
  /-- Some natural-number cast in `F` has norm strictly greater than `1`. -/
  exists_one_lt_norm_natCast : ∃ n : ℕ, 1 < ‖(n : F)‖

/-- Propositional unfolding equation for `NormedField.IsArchimedean`. -/
theorem isArchimedean_def (F : Type*) [NormedField F] :
    IsArchimedean F = ∃ n : ℕ, 1 < ‖(n : F)‖ :=
  propext ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A normed field `F` is archimedean if and only if `1 < ‖(n : F)‖` for some `n : ℕ`. -/
@[simp, grind =]
theorem isArchimedean_iff (F : Type*) [NormedField F] :
    IsArchimedean F ↔ ∃ n : ℕ, 1 < ‖(n : F)‖ :=
  ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

/-- A normed field `F` fails to be archimedean if and only if every natural-number cast has norm at
most `1`. -/
theorem not_isArchimedean_iff (F : Type*) [NormedField F] :
    ¬ IsArchimedean F ↔ ∀ n : ℕ, ‖(n : F)‖ ≤ 1 := by
  rw [isArchimedean_iff]; push Not; rfl

/-- Archimedeanity transfers forward along any ring isomorphism `e : F ≃+* E` scaling norms by a
positive real power `c`. -/
theorem IsArchimedean.of_ringEquiv_of_norm_rpow {F E : Type*} [NormedField F] [NormedField E]
    [IsArchimedean F] (e : F ≃+* E) {c : ℝ} (hc : 0 < c) (hnorm : ∀ x : F, ‖x‖ = ‖e x‖ ^ c) :
    IsArchimedean E := by
  obtain ⟨n, hn⟩ := IsArchimedean.exists_one_lt_norm_natCast (F := F)
  refine ⟨n, ?_⟩
  rw [hnorm n, map_natCast] at hn
  by_contra! hle
  exact hn.not_ge (Real.rpow_le_one (norm_nonneg _) hle hc.le)

/-- Two normed fields linked by a ring isomorphism `e : F ≃+* E` with `‖x‖ = ‖e x‖ ^ c` (`0 < c`)
are simultaneously archimedean or nonarchimedean. -/
theorem isArchimedean_iff_of_ringEquiv_of_norm_rpow {F E : Type*} [NormedField F] [NormedField E]
    (e : F ≃+* E) {c : ℝ} (hc : 0 < c) (hnorm : ∀ x : F, ‖x‖ = ‖e x‖ ^ c) :
    IsArchimedean F ↔ IsArchimedean E := by
  refine ⟨fun _ ↦ IsArchimedean.of_ringEquiv_of_norm_rpow e hc hnorm, fun _ ↦ ?_⟩
  refine IsArchimedean.of_ringEquiv_of_norm_rpow e.symm (inv_pos.mpr hc) fun y ↦ ?_
  have hy := hnorm (e.symm y)
  rw [e.apply_symm_apply] at hy
  rw [hy, Real.rpow_rpow_inv (norm_nonneg y) hc.ne']

/-- The field `ℝ` of real numbers with its Euclidean absolute value is archimedean. -/
instance instIsArchimedeanReal : IsArchimedean ℝ := ⟨⟨2, by norm_num⟩⟩

/-- The field `ℂ` of complex numbers with its Euclidean modulus is archimedean. -/
instance instIsArchimedeanComplex : IsArchimedean ℂ := ⟨⟨2, by norm_num⟩⟩

/-- The field `ℚ` of rational numbers with its Euclidean norm is archimedean. -/
instance instIsArchimedeanRat : IsArchimedean ℚ := ⟨⟨2, by rw [← Rat.norm_cast_real]; norm_num⟩⟩

/-- Every `p`-adic field `ℚ_[p]` (`p` prime) is nonarchimedean and hence not archimedean. -/
theorem not_isArchimedean_padic (p : ℕ) [Fact p.Prime] : ¬ IsArchimedean ℚ_[p] :=
  (not_isArchimedean_iff ℚ_[p]).mpr fun n ↦ mod_cast Padic.norm_int_le_one (p := p) n

/-- Concrete prime separation witness: the `2`-adic field `ℚ_[2]` is not archimedean. -/
theorem not_isArchimedean_padic_two : ¬ IsArchimedean ℚ_[2] := not_isArchimedean_padic 2

private lemma tendsto_add_one_rpow_inv :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
  have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) :=
    ((continuous_iff_continuousAt.mpr fun _ ↦
      Real.continuousAt_const_rpow (by norm_num)).tendsto' 0 1 (Real.rpow_zero 2)).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have hm : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (m : ℝ)⁻¹) atTop (𝓝 1) := by
    simp_rw [← one_div]; exact tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using h2.mul hm)
    (eventually_atTop.mpr ⟨1, fun m _ ↦ ?_⟩) (eventually_atTop.mpr ⟨1, fun m hm₁ ↦ ?_⟩)
  · exact Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) m])
      (inv_nonneg.mpr (Nat.cast_nonneg m))
  · rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) (by linarith [Nat.one_le_cast (α := ℝ).mpr hm₁])
      (by positivity)

/-- A normed field `F` is archimedean if and only if its norm fails to satisfy the strong
(ultrametric) triangle inequality `IsNonarchimedean (norm : F → ℝ)`. -/
theorem isArchimedean_iff_not_isNonarchimedean (F : Type*) [NormedField F] :
    IsArchimedean F ↔ ¬ IsNonarchimedean (norm : F → ℝ) := by
  rw [← not_iff_not, not_not, not_isArchimedean_iff]
  refine ⟨fun hbdd x y ↦ ?_, fun hna n ↦ hna.apply_natCast_le_one (by simp) norm_one⟩
  set M := max ‖x‖ ‖y‖
  have hM : 0 ≤ M := le_max_of_le_left (norm_nonneg x)
  rcases hM.eq_or_lt with hM₀ | hM₀
  · have hx : x = 0 := norm_le_zero_iff.mp ((le_max_left ‖x‖ ‖y‖).trans hM₀.symm.le)
    have hy : y = 0 := norm_le_zero_iff.mp ((le_max_right ‖x‖ ‖y‖).trans hM₀.symm.le)
    simp [hx, hy, hM]
  have hineq : ∀ m : ℕ, 1 ≤ m → ‖x + y‖ ≤ ((m : ℝ) + 1) ^ (m : ℝ)⁻¹ * M := fun m hm₁ ↦ by
    have hm₀ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpow : ‖x + y‖ ^ m ≤ ((m : ℝ) + 1) * M ^ m := by
      calc
        ‖x + y‖ ^ m = ‖∑ k ∈ Finset.range (m + 1), x ^ k * y ^ (m - k) * (m.choose k : F)‖ := by
          rw [← norm_pow, add_pow]
        _ ≤ ∑ k ∈ Finset.range (m + 1), ‖x ^ k * y ^ (m - k) * (m.choose k : F)‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (m + 1), M ^ m := Finset.sum_le_sum fun k hk ↦ by
          rw [Finset.mem_range, Nat.lt_succ_iff] at hk
          rw [norm_mul, norm_mul, norm_pow, norm_pow]
          calc
            ‖x‖ ^ k * ‖y‖ ^ (m - k) * ‖(m.choose k : F)‖ ≤ (M ^ k * M ^ (m - k)) * 1 := by
              gcongr; exacts [le_max_left _ _, le_max_right _ _, hbdd _]
            _ = M ^ m := by rw [mul_one, ← pow_add, Nat.add_sub_of_le hk]
        _ = ((m : ℝ) + 1) * M ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
    calc
      ‖x + y‖ = (‖x + y‖ ^ m) ^ (m : ℝ)⁻¹ := by
        rw [← Real.rpow_natCast, Real.rpow_rpow_inv (norm_nonneg _) hm₀]
      _ ≤ (((m : ℝ) + 1) * M ^ m) ^ (m : ℝ)⁻¹ := by gcongr
      _ = ((m : ℝ) + 1) ^ (m : ℝ)⁻¹ * M := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast M,
          Real.rpow_rpow_inv hM₀.le hm₀]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using tendsto_add_one_rpow_inv.mul_const M) (eventually_atTop.mpr ⟨1, hineq⟩)

/-- A normed field `F` fails to be archimedean if and only if `norm : F → ℝ` is nonarchimedean. -/
theorem not_isArchimedean_iff_isNonarchimedean (F : Type*) [NormedField F] :
    ¬ IsArchimedean F ↔ IsNonarchimedean (norm : F → ℝ) := by
  rw [isArchimedean_iff_not_isNonarchimedean, not_not]

/-- A normed field `F` is archimedean if and only if its metric is not ultrametric. -/
theorem isArchimedean_iff_not_isUltrametricDist (F : Type*) [NormedField F] :
    IsArchimedean F ↔ ¬ IsUltrametricDist F := by
  rw [isArchimedean_iff_not_isNonarchimedean,
    IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm]

/-- Every archimedean normed field has characteristic zero. -/
instance IsArchimedean.charZero (F : Type*) [NormedField F] [IsArchimedean F] : CharZero F := by
  suffices ringChar F = 0 by
    have : CharP F 0 := this ▸ ringChar.of_eq rfl
    exact CharP.charP_to_charZero F
  by_contra hp
  set p := ringChar F
  obtain ⟨n, hn⟩ := IsArchimedean.exists_one_lt_norm_natCast (F := F)
  obtain ⟨k, hk⟩ := (tendsto_atTop.mp (tendsto_pow_atTop_atTop_of_one_lt hn) ((p : ℝ) + 1)).exists
  have hcast : ((n ^ k : ℕ) : F) = ((n ^ k % p : ℕ) : F) := by
    conv_lhs => rw [← Nat.mod_add_div (n ^ k) p]
    simp [Nat.cast_add, Nat.cast_mul]
  have hle : ‖(n : F)‖ ^ k ≤ p := by
    calc
      ‖(n : F)‖ ^ k = ‖((n ^ k : ℕ) : F)‖ := by rw [Nat.cast_pow, norm_pow]
      _ = ‖(n ^ k % p) • (1 : F)‖ := by rw [hcast, nsmul_one]
      _ ≤ (n ^ k % p : ℕ) := by simpa using (norm_nsmul_le : ‖(n ^ k % p) • (1 : F)‖ ≤ _)
      _ ≤ p := mod_cast (Nat.mod_lt _ (Nat.pos_of_ne_zero hp)).le
  linarith

/-! ### Ostrowski's rational exponent and canonical continuous real embedding -/

private noncomputable def ratAbsVal (F : Type*) [NormedField F] [IsArchimedean F] :
    AbsoluteValue ℚ ℝ where
  toFun q := ‖(q : F)‖
  map_mul' p q := by rw [Rat.cast_mul, norm_mul]
  nonneg' _ := norm_nonneg _
  eq_zero' _ := by rw [norm_eq_zero, Rat.cast_eq_zero]
  add_le' p q := by rw [Rat.cast_add]; exact norm_add_le _ _

private lemma ratAbsVal_not_bdd (F : Type*) [NormedField F] [IsArchimedean F] :
    ¬ ∀ n : ℕ, ratAbsVal F n ≤ 1 := by
  obtain ⟨n, hn⟩ := IsArchimedean.exists_one_lt_norm_natCast (F := F)
  push Not; exact ⟨n, by simpa [ratAbsVal] using hn⟩

/-- In an archimedean normed field `F`, every natural number `n ≥ 2` satisfies `1 < ‖(n : F)‖`. -/
theorem IsArchimedean.one_lt_norm_natCast {F : Type*} [NormedField F] [IsArchimedean F]
    {n : ℕ} (hn : 1 < n) : 1 < ‖(n : F)‖ := by
  simpa [ratAbsVal] using Rat.AbsoluteValue.one_lt_of_not_bounded (ratAbsVal_not_bdd F) hn

/-- In an archimedean normed field `F`, `1 < ‖(2 : F)‖`. -/
theorem IsArchimedean.one_lt_norm_two (F : Type*) [NormedField F] [IsArchimedean F] :
    1 < ‖(2 : F)‖ :=
  IsArchimedean.one_lt_norm_natCast one_lt_two

private lemma exists_archimedean_exponent (F : Type*) [NormedField F] [IsArchimedean F] :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∀ q : ℚ, ‖(q : F)‖ = |(q : ℝ)| ^ c := by
  have hnt : (ratAbsVal F).IsNontrivial :=
    ⟨2, by norm_num, by simpa [ratAbsVal] using (IsArchimedean.one_lt_norm_two F).ne'⟩
  have heq : (ratAbsVal F).IsEquiv Rat.AbsoluteValue.real := by
    rcases Rat.AbsoluteValue.equiv_real_or_padic (ratAbsVal F) hnt with
      hreal | ⟨p, ⟨hp, hpadic⟩, -⟩
    · exact hreal
    · exfalso
      have : Fact p.Prime := hp
      have hgt : 1 < ratAbsVal F 2 := by simpa [ratAbsVal] using IsArchimedean.one_lt_norm_two F
      exact (Rat.AbsoluteValue.padic_le_one p 2).not_gt ((hpadic.one_lt_iff (x := 2)).mp hgt)
  obtain ⟨c, hc_pos, hc_eq⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq.symm
  have hq_all : ∀ r : ℚ, ‖(r : F)‖ = |(r : ℝ)| ^ c := fun r ↦ by
    simpa [ratAbsVal, Rat.AbsoluteValue.real_eq_abs] using (congr_fun hc_eq r).symm
  have h2 : (2 : ℝ) ^ c ≤ (2 : ℝ) ^ (1 : ℝ) := by
    rw [Real.rpow_one, ← show ‖(2 : F)‖ = (2 : ℝ) ^ c by simpa using hq_all 2]
    simpa [one_add_one_eq_two] using norm_add_le (1 : F) 1
  exact ⟨c, ⟨hc_pos, (Real.rpow_le_rpow_left_iff one_lt_two).mp h2⟩, hq_all⟩

/-- The unique Ostrowski exponent `c ∈ (0, 1]` of an archimedean normed field `F` such that
`‖(q : F)‖ = |(q : ℝ)| ^ c` for every rational `q : ℚ` (equal to `\log_2 ‖(2 : F)‖`). -/
noncomputable def archimedeanExponent (F : Type*) [NormedField F] [IsArchimedean F] : ℝ :=
  Classical.choose (exists_archimedean_exponent F)

/-- The archimedean exponent of `F` belongs to `Set.Ioc 0 1`. -/
theorem archimedeanExponent_mem_Ioc (F : Type*) [NormedField F] [IsArchimedean F] :
    archimedeanExponent F ∈ Ioc 0 1 :=
  (Classical.choose_spec (exists_archimedean_exponent F)).1

/-- The archimedean exponent of `F` is strictly positive. -/
theorem archimedeanExponent_pos (F : Type*) [NormedField F] [IsArchimedean F] :
    0 < archimedeanExponent F :=
  (archimedeanExponent_mem_Ioc F).1

/-- The archimedean exponent of `F` is at most `1`. -/
theorem archimedeanExponent_le_one (F : Type*) [NormedField F] [IsArchimedean F] :
    archimedeanExponent F ≤ 1 :=
  (archimedeanExponent_mem_Ioc F).2

/-- For every rational number `q : ℚ` in an archimedean normed field `F`,
`‖(q : F)‖ = |(q : ℝ)| ^ archimedeanExponent F`. -/
theorem norm_ratCast_eq_rpow (F : Type*) [NormedField F] [IsArchimedean F] (q : ℚ) :
    ‖(q : F)‖ = |(q : ℝ)| ^ archimedeanExponent F :=
  (Classical.choose_spec (exists_archimedean_exponent F)).2 q

/-- Explicit formula `archimedeanExponent F = Real.logb 2 ‖(2 : F)‖` in an archimedean normed
field `F` (where `1 < ‖(2 : F)‖`). -/
theorem archimedeanExponent_def (F : Type*) [NormedField F] [IsArchimedean F] :
    archimedeanExponent F = Real.logb 2 ‖(2 : F)‖ := by
  rw [show ‖(2 : F)‖ = (2 : ℝ) ^ archimedeanExponent F by simpa using norm_ratCast_eq_rpow F 2,
    Real.logb_rpow zero_lt_two one_lt_two.ne']

/-- Any real exponent `c` satisfying `‖(q : F)‖ = |(q : ℝ)| ^ c` for all `q : ℚ` equals
`NormedField.archimedeanExponent F`. -/
theorem eq_archimedeanExponent_of_norm_ratCast {F : Type*} [NormedField F] [IsArchimedean F]
    {c : ℝ} (hc : ∀ q : ℚ, ‖(q : F)‖ = |(q : ℝ)| ^ c) :
    c = archimedeanExponent F := by
  rw [archimedeanExponent_def, show ‖(2 : F)‖ = (2 : ℝ) ^ c by simpa using hc 2,
    Real.logb_rpow zero_lt_two one_lt_two.ne']

/-- **Ostrowski's rational exponent theorem**: for any archimedean normed field `F`, there exists a
unique `c ∈ Set.Ioc (0 : ℝ) 1` such that `‖(q : F)‖ = |(q : ℝ)| ^ c` for all `q : ℚ`. -/
theorem existsUnique_archimedean_exponent (F : Type*) [NormedField F] [IsArchimedean F] :
    ∃! c : ℝ, c ∈ Ioc 0 1 ∧ ∀ q : ℚ, ‖(q : F)‖ = |(q : ℝ)| ^ c :=
  ⟨archimedeanExponent F, ⟨archimedeanExponent_mem_Ioc F, norm_ratCast_eq_rpow F⟩,
    fun _ ⟨_, hc⟩ ↦ eq_archimedeanExponent_of_norm_ratCast hc⟩

/-- The archimedean exponent of `ℝ` is `1`. -/
@[simp, grind =]
theorem archimedeanExponent_real : archimedeanExponent ℝ = 1 := by simp [archimedeanExponent_def]

/-- The archimedean exponent of `ℂ` is `1`. -/
@[simp, grind =]
theorem archimedeanExponent_complex : archimedeanExponent ℂ = 1 := by simp [archimedeanExponent_def]

/-- The archimedean exponent of `ℚ` is `1`. -/
@[simp, grind =]
theorem archimedeanExponent_rat : archimedeanExponent ℚ = 1 := by
  rw [archimedeanExponent_def, ← Rat.norm_cast_real]; simp

private lemma uniformContinuous_ratCastHom (F : Type*) [NormedField F] [IsArchimedean F] :
    UniformContinuous (Rat.castHom F) := by
  rw [Metric.uniformContinuous_iff]
  intro ε hε
  have hc : 0 < archimedeanExponent F := archimedeanExponent_pos F
  refine ⟨ε ^ (archimedeanExponent F)⁻¹, Real.rpow_pos_of_pos hε _, fun p q hpq ↦ ?_⟩
  rw [dist_eq_norm, eq_ratCast, eq_ratCast, ← Rat.cast_sub,
    norm_ratCast_eq_rpow F (p - q), Rat.cast_sub, ← Real.dist_eq, Rat.dist_cast]
  exact (Real.rpow_lt_rpow dist_nonneg hpq hc).trans_eq (Real.rpow_inv_rpow hε.le hc.ne')

/-- The canonical continuous ring homomorphism `ℝ →+* F` into a complete archimedean normed field
`F`, obtained by extending `Rat.castHom F : ℚ →+* F` from the dense uniform subfield `ℚ ⊆ ℝ`. -/
noncomputable def realRingHom (F : Type*) [NormedField F] [CompleteSpace F] [IsArchimedean F] :
    ℝ →+* F :=
  IsDenseInducing.extendRingHom (i := Rat.castHom ℝ)
    Rat.isUniformEmbedding_coe_real.isUniformInducing Rat.denseRange_cast
    (uniformContinuous_ratCastHom F)

/-- The canonical ring homomorphism `NormedField.realRingHom F : ℝ →+* F` is continuous. -/
@[continuity, fun_prop]
theorem continuous_realRingHom (F : Type*) [NormedField F] [CompleteSpace F] [IsArchimedean F] :
    Continuous (realRingHom F) :=
  (uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
    Rat.denseRange_cast (uniformContinuous_ratCastHom F)).continuous

/-- For every `r : ℝ`, `‖realRingHom F r‖ = |r| ^ archimedeanExponent F`. -/
theorem norm_realRingHom (F : Type*) [NormedField F] [CompleteSpace F] [IsArchimedean F]
    (r : ℝ) : ‖realRingHom F r‖ = |r| ^ archimedeanExponent F :=
  Rat.denseRange_cast.induction_on r
    (isClosed_eq (continuous_norm.comp (continuous_realRingHom F))
      (continuous_abs.rpow_const fun _ ↦ Or.inr (archimedeanExponent_pos F).le))
    fun q ↦ by rw [map_ratCast, norm_ratCast_eq_rpow F q]

/-- Every continuous ring homomorphism `φ : ℝ →+* F` into a complete archimedean normed field
coincides with `NormedField.realRingHom F`. -/
theorem eq_realRingHom_of_continuous {F : Type*} [NormedField F] [CompleteSpace F]
    [IsArchimedean F] {φ : ℝ →+* F} (hφ : Continuous φ) : φ = realRingHom F :=
  RingHom.ext fun r ↦ Rat.denseRange_cast.induction_on r
    (isClosed_eq hφ (continuous_realRingHom F)) fun q ↦ by rw [map_ratCast, map_ratCast]

/-- Every continuous ring homomorphism `φ : ℝ →+* F` into a complete archimedean normed field
satisfies `‖φ r‖ = |r| ^ archimedeanExponent F` for all `r : ℝ`. -/
theorem norm_of_continuous_ringHom_real {F : Type*} [NormedField F] [CompleteSpace F]
    [IsArchimedean F] {φ : ℝ →+* F} (hφ : Continuous φ) (r : ℝ) :
    ‖φ r‖ = |r| ^ archimedeanExponent F := by
  rw [eq_realRingHom_of_continuous hφ, norm_realRingHom]

/-- For every complete archimedean normed field `F`, there exists a unique continuous ring
homomorphism `ℝ →+* F`. -/
theorem existsUnique_continuous_ringHom_real (F : Type*) [NormedField F] [CompleteSpace F]
    [IsArchimedean F] : ∃! φ : ℝ →+* F, Continuous φ :=
  ⟨realRingHom F, continuous_realRingHom F, fun _ hφ ↦ eq_realRingHom_of_continuous hφ⟩

/-- On `ℝ`, `NormedField.realRingHom` is the identity ring homomorphism. -/
@[simp, grind =]
theorem realRingHom_real : realRingHom ℝ = RingHom.id ℝ :=
  (eq_realRingHom_of_continuous continuous_id).symm

/-- On `ℂ`, `NormedField.realRingHom` is `Complex.ofRealHom`. -/
@[simp, grind =]
theorem realRingHom_complex : realRingHom ℂ = Complex.ofRealHom :=
  (eq_realRingHom_of_continuous Complex.continuous_ofReal).symm

/-! ### Clopen quadratic-minimum argument and Ostrowski–Gelfand–Mazur classification -/

section OstrowskiGelfandMazur

open Bornology

private lemma norm_eq_of_isMinOn_of_forall_le {X E : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] [SeminormedAddCommGroup E] {f : X → E} {M : ℝ} {x : X} (hM : 0 < M)
    (hx : ‖f x‖ = M) (h : IsMinOn (‖f ·‖) univ x) (hf : Continuous f)
    (H : ∀ {y} z, ‖f y‖ = M → ∀ n > 0, ‖f z‖ ≤ M * (1 + (‖f z - f y‖ / M) ^ n)) (y : X) :
    ‖f y‖ = M := by
  suffices {w | ‖f w‖ = M} = univ from Set.ext_iff.mp this y |>.mpr (mem_univ y)
  refine IsClopen.eq_univ ⟨isClosed_eq (by fun_prop) (by fun_prop), ?_⟩ ⟨x, hx⟩
  rw [isOpen_iff_eventually]
  intro w hw
  filter_upwards [mem_map.mp <| hf.tendsto w (Metric.ball_mem_nhds (f w) hM)] with u hu
  simp only [mem_preimage, Metric.mem_ball, dist_eq_norm, ← div_lt_one₀ hM] at hu
  refine le_antisymm ?_ (hx ▸ isMinOn_univ_iff.mp h u)
  have htend : Tendsto (fun n : ℕ ↦ M * (1 + (‖f u - f w‖ / M) ^ n)) atTop (𝓝 (M * (1 + 0))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hu).const_add 1 |>.const_mul M
  refine ge_of_tendsto (by simpa using htend) ?_
  filter_upwards [Ioi_mem_atTop 0] with n hn; exact H u hw n hn

private def quadEval {F : Type*} [NormedField F] (φ : ℝ →+* F) (x : F) (u : ℝ × ℝ) : F :=
  x ^ 2 - φ u.1 * x + φ u.2

private lemma continuous_quadEval {F : Type*} [NormedField F] {φ : ℝ →+* F}
    (hφ : Continuous φ) (x : F) : Continuous (quadEval φ x) := by
  change Continuous fun u : ℝ × ℝ ↦ x ^ 2 - φ u.1 * x + φ u.2
  fun_prop

private lemma eval₂_quadratic_eq_quadEval {F : Type*} [NormedField F] (φ : ℝ →+* F) (x : F)
    (u : ℝ × ℝ) : eval₂ φ x (X ^ 2 - C u.1 * X + C u.2) = quadEval φ x u := by simp [quadEval]

private lemma exists_isMinOn_norm_sub_ringHom {F : Type*} [NormedField F] {φ : ℝ →+* F}
    (hφ : Continuous φ) {c : ℝ} (hc : 0 < c) (hnorm : ∀ r : ℝ, ‖φ r‖ = |r| ^ c) (x : F) :
    ∃ r₀ : ℝ, IsMinOn (‖x - φ ·‖) univ r₀ := by
  have hlow : Tendsto (fun r : ℝ ↦ |r| ^ c - ‖x‖) (cobounded ℝ) atTop :=
    tendsto_atTop_add_const_right _ (-‖x‖)
      ((tendsto_rpow_atTop hc).comp tendsto_norm_cobounded_atTop)
  have hlim : Tendsto (fun r : ℝ ↦ ‖x - φ r‖) (cobounded ℝ) atTop :=
    tendsto_atTop_mono (fun r ↦ by rw [← hnorm r, norm_sub_rev]; exact norm_sub_norm_le (φ r) x)
      hlow
  simp only [isMinOn_univ_iff]
  refine (show Continuous fun r : ℝ ↦ ‖x - φ r‖ by fun_prop).exists_forall_le_of_isBounded 0 ?_
  simpa [isBounded_def, compl_ofPred, Ioi] using hlim (Ioi_mem_atTop ‖x - φ 0‖)

private lemma tendsto_quadEval_cobounded {F : Type*} [NormedField F] {φ : ℝ →+* F}
    {c : ℝ} (hc : 0 < c) (hnorm : ∀ r : ℝ, ‖φ r‖ = |r| ^ c) {x : F} {d : ℝ} (hd : 0 < d)
    (hbd : ∀ r : ℝ, d ≤ ‖x - φ r‖) :
    Tendsto (quadEval φ x) (cobounded (ℝ × ℝ)) (cobounded F) := by
  rw [show quadEval φ x = fun w : ℝ × ℝ ↦ x ^ 2 - (φ w.1 * x - φ w.2) by
    ext; simp [quadEval, sub_add]]
  refine (tendsto_const_sub_cobounded (x ^ 2)).comp (tendsto_norm_atTop_iff_cobounded.mp ?_)
  refine Tendsto.coprod_of_prod_top_right (α := ℝ) (fun s hs ↦ ?_) ?_
  · rw [← isCobounded_def, ← isBounded_compl_iff] at hs
    obtain ⟨B, _, hB⟩ := hs.exists_pos_norm_le
    suffices Tendsto (fun w : ℝ × ℝ ↦ |w.2| ^ c - B ^ c * ‖x‖) (𝓟 sᶜ ×ˢ cobounded ℝ) atTop by
      refine tendsto_atTop_mono' _ ?_ this
      filter_upwards [prod_mem_prod (mem_principal_self sᶜ) univ_mem] with w hw
      rw [norm_sub_rev]
      refine le_trans ?_ (norm_sub_norm_le (φ w.2) (φ w.1 * x))
      rw [hnorm w.2, norm_mul, hnorm w.1]
      have hw1_pow : |w.1| ^ c ≤ B ^ c :=
        Real.rpow_le_rpow (abs_nonneg _) (by simpa using hB w.1 hw.1) hc.le
      gcongr
    simp only [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _
      ((tendsto_rpow_atTop hc).comp (tendsto_norm_cobounded_atTop.comp tendsto_snd))
  · suffices Tendsto (fun w : ℝ × ℝ ↦ |w.1| ^ c * d) (cobounded ℝ ×ˢ ⊤) atTop by
      refine tendsto_atTop_mono' _ ?_ this
      filter_upwards [prod_mem_prod (isBounded_singleton (x := (0 : ℝ))) univ_mem] with w hw
      have hw1 : w.1 ≠ 0 := hw.1
      rw [show φ w.1 * x - φ w.2 = φ w.1 * (x - φ (w.1⁻¹ * w.2)) by
        rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ hw1], norm_mul, hnorm w.1]
      gcongr; exact hbd _
    exact (tendsto_mul_const_atTop_of_pos hd).mpr
      ((tendsto_rpow_atTop hc).comp (tendsto_norm_cobounded_atTop.comp tendsto_fst))

private lemma exists_isMinOn_norm_quadEval {F : Type*} [NormedField F] {φ : ℝ →+* F}
    (hφ : Continuous φ) {c : ℝ} (hc : 0 < c) (hnorm : ∀ r : ℝ, ‖φ r‖ = |r| ^ c) (x : F) :
    ∃ z : ℝ × ℝ, IsMinOn (‖quadEval φ x ·‖) univ z := by
  obtain ⟨r₀, hr₀⟩ := exists_isMinOn_norm_sub_ringHom hφ hc hnorm x
  rcases (norm_nonneg (x - φ r₀)).eq_or_lt with hd₀ | hd₀
  · rw [eq_comm, norm_eq_zero, sub_eq_zero] at hd₀
    exact ⟨(r₀, 0), fun _ _ ↦ by simp [quadEval, hd₀, sq]⟩
  · simp only [isMinOn_univ_iff] at hr₀ ⊢
    refine (continuous_quadEval hφ x).norm.exists_forall_le_of_isBounded (0, 0) ?_
    simpa [isBounded_def, compl_ofPred, Ioi] using
      tendsto_norm_cobounded_atTop.comp (tendsto_quadEval_cobounded hc hnorm hd₀ hr₀)
        (Ioi_mem_atTop _)

private lemma le_norm_eval₂_of_isMonicOfDegree {F : Type*} [NormedField F] {φ : ℝ →+* F}
    {x : F} {M : ℝ} (hM : 0 ≤ M) (h : ∀ z : ℝ × ℝ, M ≤ ‖quadEval φ x z‖)
    {p : ℝ[X]} {n : ℕ} (hp : p.IsMonicOfDegree (2 * n)) :
    M ^ n ≤ ‖eval₂ φ x p‖ := by
  induction n generalizing p with
  | zero => rw [Nat.mul_zero] at hp; simp [isMonicOfDegree_zero_iff.mp hp]
  | succ n ih =>
    rw [mul_add, mul_one] at hp
    obtain ⟨f₁, f₂, hf₁, hf₂, rfl⟩ := hp.eq_isMonicOfDegree_two_mul_isMonicOfDegree
    obtain ⟨a, b, rfl⟩ := isMonicOfDegree_two_iff'.mp hf₁
    rw [eval₂_mul, norm_mul, mul_comm, pow_succ, eval₂_quadratic_eq_quadEval φ x (a, b)]
    exact mul_le_mul (ih hf₂) (h (a, b)) hM (norm_nonneg _)

private lemma norm_quadEval_eq_of_isMinOn {F : Type*} [NormedField F] {φ : ℝ →+* F}
    (hφ : Continuous φ) {x : F} {z : ℝ × ℝ} (h : IsMinOn (‖quadEval φ x ·‖) univ z)
    (hz : ‖quadEval φ x z‖ ≠ 0) (w : ℝ × ℝ) :
    ‖quadEval φ x w‖ = ‖quadEval φ x z‖ := by
  set M : ℝ := ‖quadEval φ x z‖ with hM
  have hM₀ : 0 < M := lt_of_le_of_ne (norm_nonneg _) hz.symm
  refine norm_eq_of_isMinOn_of_forall_le hM₀ hM.symm h (continuous_quadEval hφ x)
    (fun {w₀} u hw₀ n hn ↦ ?_) w
  have hrew : M * (1 + (‖quadEval φ x u - quadEval φ x w₀‖ / M) ^ n) =
      (M ^ n + ‖quadEval φ x u - quadEval φ x w₀‖ ^ n) / M ^ (n - 1) := by
    simp only [field, div_pow, ← pow_succ', Nat.sub_add_cancel hn]
  rw [hrew, le_div_iff₀ (by positivity)]
  let q : ℝ × ℝ → ℝ[X] := fun y ↦ X ^ 2 - C y.1 * X + C y.2
  have hq : ∀ y : ℝ × ℝ, (q y).IsMonicOfDegree 2 := fun y ↦ isMonicOfDegree_sub_add_two y.1 y.2
  have hdvd : q u ∣ q w₀ ^ n - (q w₀ - q u) ^ n := by
    nth_rewrite 1 [← sub_sub_self (q w₀) (q u)]; exact sub_dvd_pow_sub_pow _ _ n
  have hdeg : ((q w₀ - q u) ^ n).natDegree < 2 * n := by
    rw [show q w₀ - q u = (C u.1 - C w₀.1) * X + C w₀.2 - C u.2 by simp only [q]; ring]
    compute_degree; omega
  obtain ⟨p, hp, hrel⟩ := ((hq w₀).pow n).of_dvd_sub (by omega) (hq u) hdeg hdvd
  rw [show 2 * n - 2 = 2 * (n - 1) by omega] at hp
  calc
    ‖quadEval φ x u‖ * M ^ (n - 1)
      ≤ ‖quadEval φ x u‖ * ‖eval₂ φ x p‖ := by
        gcongr; exact le_norm_eval₂_of_isMonicOfDegree hM₀.le (isMinOn_univ_iff.mp h) hp
    _ = ‖eval₂ φ x (q w₀ ^ n) - eval₂ φ x ((q w₀ - q u) ^ n)‖ := by
      rw [← sub_eq_iff_eq_add, eq_comm, mul_comm] at hrel
      simpa only [eval₂_mul, norm_mul, eval₂_sub, q, eval₂_quadratic_eq_quadEval] using
        congrArg (fun r : ℝ[X] ↦ ‖eval₂ φ x r‖) hrel
    _ ≤ ‖eval₂ φ x (q w₀ ^ n)‖ + ‖eval₂ φ x ((q w₀ - q u) ^ n)‖ := norm_sub_le _ _
    _ = M ^ n + ‖quadEval φ x u - quadEval φ x w₀‖ ^ n := by
      rw [eval₂_pow, eval₂_pow, eval₂_sub, norm_pow, norm_pow,
        eval₂_quadratic_eq_quadEval, eval₂_quadratic_eq_quadEval, hw₀, norm_sub_rev]

private lemma exists_monic_quadratic_eval₂_eq_zero {F : Type*} [NormedField F] {φ : ℝ →+* F}
    (hφ : Continuous φ) {c : ℝ} (hc : 0 < c) (hnorm : ∀ r : ℝ, ‖φ r‖ = |r| ^ c) (x : F) :
    ∃ p : ℝ[X], p.IsMonicOfDegree 2 ∧ eval₂ φ x p = 0 := by
  obtain ⟨z, hz⟩ := exists_isMinOn_norm_quadEval hφ hc hnorm x
  suffices quadEval φ x z = 0 from
    ⟨X ^ 2 - C z.1 * X + C z.2, isMonicOfDegree_sub_add_two z.1 z.2,
      by rwa [eval₂_quadratic_eq_quadEval]⟩
  by_contra hne
  set M := ‖quadEval φ x z‖
  have hM_pos : 0 < M := norm_pos_iff.mpr hne
  have hlow : ∀ r : ℝ, √M ≤ ‖x - φ r‖ := fun r ↦ by
    rw [← sq_le_sq₀ (Real.sqrt_nonneg M) (norm_nonneg _), Real.sq_sqrt hM_pos.le, ← norm_pow,
      show (x - φ r) ^ 2 = quadEval φ x (2 * r, r ^ 2) by
        simp only [quadEval, map_mul, map_ofNat, map_pow]; ring]
    exact isMinOn_univ_iff.mp hz (2 * r, r ^ 2)
  have htend := tendsto_norm_atTop_iff_cobounded.mpr
    (tendsto_quadEval_cobounded hc hnorm (Real.sqrt_pos.mpr hM_pos) hlow)
  simp only [norm_quadEval_eq_of_isMinOn hφ hz (norm_ne_zero_iff.mpr hne)] at htend
  exact Filter.not_tendsto_const_atTop _ _ htend

private lemma isHomeomorph_of_norm_eq_rpow {F E : Type*} [NormedField F] [NormedField E]
    (e : F ≃+* E) {c : ℝ} (hc : 0 < c) (hnorm : ∀ x : F, ‖x‖ = ‖e x‖ ^ c) :
    IsHomeomorph e := by
  have hcont_fwd : Continuous e :=
    (Metric.uniformContinuous_iff.mpr fun ε hε ↦
      ⟨ε ^ c, Real.rpow_pos_of_pos hε c, fun x y hxy ↦ by
        rw [dist_eq_norm, ← map_sub]
        rw [dist_eq_norm, hnorm (x - y)] at hxy
        exact (Real.rpow_lt_rpow_iff (norm_nonneg _) hε.le hc).mp hxy⟩).continuous
  have hcont_inv : Continuous e.symm :=
    (Metric.uniformContinuous_iff.mpr fun ε hε ↦
      ⟨ε ^ c⁻¹, Real.rpow_pos_of_pos hε c⁻¹, fun x y hxy ↦ by
        rw [dist_eq_norm, ← map_sub, hnorm (e.symm (x - y)), e.apply_symm_apply]
        rw [dist_eq_norm] at hxy
        exact (Real.rpow_lt_rpow (norm_nonneg _) hxy hc).trans_eq
          (Real.rpow_inv_rpow hε.le hc.ne')⟩).continuous
  exact (Homeomorph.mk e.toEquiv hcont_fwd hcont_inv).isHomeomorph

/-- Every abstract ring isomorphism `e : F ≃+* ℝ` on a complete archimedean normed field `F`
automatically satisfies `‖x‖ = ‖e x‖ ^ archimedeanExponent F` for all `x : F`. -/
theorem norm_eq_rpow_of_ringEquiv_real {F : Type*} [NormedField F] [CompleteSpace F]
    [IsArchimedean F] (e : F ≃+* ℝ) (x : F) : ‖x‖ = ‖e x‖ ^ archimedeanExponent F := by
  have hcomp : ∀ r : ℝ, e (realRingHom F r) = r :=
    Real.ringHom_apply ((e : F →+* ℝ).comp (realRingHom F))
  conv_lhs => rw [show x = realRingHom F (e x) from e.injective (by rw [hcomp (e x)])]
  rw [norm_realRingHom, Real.norm_eq_abs]

/-- Every abstract ring isomorphism `e : F ≃+* ℝ` on a complete archimedean normed field `F` is
automatically a homeomorphism. -/
theorem isHomeomorph_of_ringEquiv_real {F : Type*} [NormedField F] [CompleteSpace F]
    [IsArchimedean F] (e : F ≃+* ℝ) : IsHomeomorph e :=
  isHomeomorph_of_norm_eq_rpow e (archimedeanExponent_pos F) (norm_eq_rpow_of_ringEquiv_real e)

private lemma norm_algEquiv_complex_eq_rpow {F : Type*} [NormedField F] [CompleteSpace F]
    [IsArchimedean F] [Algebra ℝ F] (hφ : algebraMap ℝ F = realRingHom F)
    (e : F ≃ₐ[ℝ] ℂ) (x : F) : ‖x‖ = ‖e x‖ ^ archimedeanExponent F := by
  set φ := realRingHom F
  set c := archimedeanExponent F
  have hsymm_eq : ∀ z : ℂ, e.symm z = φ z.re + φ z.im * e.symm Complex.I := fun z ↦ by
    conv_lhs => rw [← Complex.re_add_im z]
    change e.symm (algebraMap ℝ ℂ z.re + algebraMap ℝ ℂ z.im * Complex.I) = _
    rw [map_add, map_mul, e.symm.commutes, e.symm.commutes, hφ]
  have hsymm_cont : Continuous e.symm := by
    rw [funext hsymm_eq]
    have : Continuous φ := continuous_realRingHom F
    fun_prop
  have hrat_circle : ∀ q : ℚ,
      ‖e.symm (Complex.exp (2 * Real.pi * Complex.I * ((q : ℝ) : ℂ)))‖ = 1 := fun q ↦ by
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) q.den_nz).mp ?_
    rw [← norm_pow, ← map_pow, ← Complex.exp_natCast_mul]
    have hqd : ((q : ℝ) : ℂ) * (q.den : ℂ) = (q.num : ℂ) := by
      exact_mod_cast (show (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) by
        exact_mod_cast Rat.mul_den_eq_num q)
    rw [show (q.den : ℂ) * (2 * ↑Real.pi * Complex.I * ((q : ℝ) : ℂ)) =
        (q.num : ℂ) * (2 * ↑Real.pi * Complex.I) by
        linear_combination 2 * ↑Real.pi * Complex.I * hqd,
      Complex.exp_int_mul_two_pi_mul_I, map_one, norm_one]
  have hreal_circle : ∀ t : ℝ,
      ‖e.symm (Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)))‖ = 1 := fun t ↦
    Rat.denseRange_cast.induction_on t (isClosed_eq (by fun_prop) continuous_const) hrat_circle
  have hexp_I : ∀ θ : ℝ, ‖e.symm (Complex.exp ((θ : ℂ) * Complex.I))‖ = 1 := fun θ ↦ by
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    rw [← show 2 * ↑Real.pi * Complex.I * ((θ / (2 * Real.pi) : ℝ) : ℂ) = (θ : ℂ) * Complex.I by
      push_cast; field_simp [h2pi]]
    exact hreal_circle (θ / (2 * Real.pi))
  have hsymm_norm : ∀ z : ℂ, ‖e.symm z‖ = ‖z‖ ^ c := fun z ↦ by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I z]
    change ‖e.symm (algebraMap ℝ ℂ ‖z‖ * Complex.exp (↑z.arg * Complex.I))‖ = _
    rw [map_mul, e.symm.commutes, hφ, norm_mul, hexp_I z.arg, mul_one,
      norm_realRingHom, abs_of_nonneg (norm_nonneg z)]
  simpa using hsymm_norm (e x)

private lemma isAlgebraic_real_of_realRingHom (F : Type*) [NormedField F] [CompleteSpace F]
    [IsArchimedean F] [Algebra ℝ F] (hφ : algebraMap ℝ F = realRingHom F) :
    Algebra.IsAlgebraic ℝ F := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨p, hp, hpx⟩ := exists_monic_quadratic_eval₂_eq_zero (continuous_realRingHom F)
    (archimedeanExponent_pos F) (norm_realRingHom F) x
  exact ⟨p, hp.ne_zero, by rwa [aeval_def, hφ]⟩

/-- **Ostrowski–Gelfand–Mazur theorem (algebraically closed case)**: every complete archimedean
algebraically closed normed field `F` admits an exponent `c ∈ Set.Ioc (0 : ℝ) 1` and a topological
ring isomorphism `e : F ≃+* ℂ` satisfying `‖x‖ = ‖e x‖ ^ c` for all `x : F`, unique up to
post-composition with complex conjugation among continuous ring isomorphisms `F ≃+* ℂ`. -/
theorem ostrowski_archimedean_of_isAlgClosed (F : Type*) [NormedField F] [CompleteSpace F]
    [IsArchimedean F] [IsAlgClosed F] :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∃ e : F ≃+* ℂ,
      IsHomeomorph e ∧ (∀ x : F, ‖x‖ = ‖e x‖ ^ c) ∧
        ∀ e' : F ≃+* ℂ, Continuous e' → e' = e ∨ e' = e.trans Complex.conjAe.toRingEquiv := by
  let _ : Algebra ℝ F := (realRingHom F).toAlgebra
  have : Algebra.IsAlgebraic ℝ F := isAlgebraic_real_of_realRingHom F rfl
  rcases _root_.Real.nonempty_algEquiv_or F with hR | hC
  · exfalso
    obtain ⟨eR⟩ := hR
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) two_pos
    have hxR : (eR x) ^ 2 = -1 := by rw [← map_pow, hx, map_neg, map_one]
    nlinarith [sq_nonneg (eR x)]
  · obtain ⟨eC⟩ := hC
    set e : F ≃+* ℂ := eC.toRingEquiv
    have hnorm : ∀ x : F, ‖x‖ = ‖e x‖ ^ archimedeanExponent F :=
      norm_algEquiv_complex_eq_rpow rfl eC
    have hhomeo : IsHomeomorph e :=
      isHomeomorph_of_norm_eq_rpow e (archimedeanExponent_pos F) hnorm
    refine ⟨archimedeanExponent F, archimedeanExponent_mem_Ioc F, e, hhomeo, hnorm,
      fun e' he' ↦ ?_⟩
    let f : ℂ →+* ℂ := (e' : F →+* ℂ).comp (e.symm : ℂ →+* F)
    have he_symm : Continuous e.symm :=
      hhomeo.isEmbedding.continuous_iff.mpr (by simpa [Function.comp_def] using continuous_id')
    have hf_cont : Continuous f := he'.comp he_symm
    rcases Complex.ringHom_eq_id_or_conj_of_continuous hf_cont with hfid | hfconj
    · exact Or.inl (RingEquiv.ext fun x ↦ by simpa [f] using RingHom.congr_fun hfid (e x))
    · exact Or.inr (RingEquiv.ext fun x ↦ by simpa [f] using RingHom.congr_fun hfconj (e x))

/-- **Ostrowski–Gelfand–Mazur theorem (non-algebraically closed case)**: every complete archimedean
normed field `F` that is not algebraically closed admits an exponent `c ∈ Set.Ioc (0 : ℝ) 1` and a
ring isomorphism `e : F ≃+* ℝ` that is a homeomorphism satisfying `‖x‖ = ‖e x‖ ^ c` for all
`x : F`, and `e` is unique among all abstract ring isomorphisms `F ≃+* ℝ`. -/
theorem ostrowski_archimedean_of_not_isAlgClosed (F : Type*) [NormedField F] [CompleteSpace F]
    [IsArchimedean F] (hF : ¬ IsAlgClosed F) :
    ∃ c ∈ Ioc (0 : ℝ) 1, ∃ e : F ≃+* ℝ,
      IsHomeomorph e ∧ (∀ x : F, ‖x‖ = ‖e x‖ ^ c) ∧ ∀ e' : F ≃+* ℝ, e' = e := by
  let _ : Algebra ℝ F := (realRingHom F).toAlgebra
  have : Algebra.IsAlgebraic ℝ F := isAlgebraic_real_of_realRingHom F rfl
  rcases _root_.Real.nonempty_algEquiv_or F with hR | hC
  · obtain ⟨eR⟩ := hR
    set e : F ≃+* ℝ := eR.toRingEquiv
    exact ⟨archimedeanExponent F, archimedeanExponent_mem_Ioc F, e,
      isHomeomorph_of_ringEquiv_real e, norm_eq_rpow_of_ringEquiv_real e,
      fun e' ↦ Subsingleton.elim e' e⟩
  · obtain ⟨eC⟩ := hC
    exact False.elim (hF eC.toRingEquiv.symm.isAlgClosed)

/-- **Ostrowski–Gelfand–Mazur classification of complete archimedean normed fields**: every
complete archimedean normed field `F` admits an exponent `c ∈ Set.Ioc (0 : ℝ) 1` and a
homeomorphic ring isomorphism satisfying `‖x‖ = ‖e x‖ ^ c` either onto `ℝ` (unique among all ring
isomorphisms `F ≃+* ℝ`) or onto `ℂ` (unique up to complex conjugation among continuous ring
isomorphisms `F ≃+* ℂ`). -/
theorem ostrowski_archimedean (F : Type*) [NormedField F] [CompleteSpace F] [IsArchimedean F] :
    (∃ c ∈ Ioc (0 : ℝ) 1, ∃ e : F ≃+* ℝ,
      IsHomeomorph e ∧ (∀ x : F, ‖x‖ = ‖e x‖ ^ c) ∧ ∀ e' : F ≃+* ℝ, e' = e) ∨
    (∃ c ∈ Ioc (0 : ℝ) 1, ∃ e : F ≃+* ℂ,
      IsHomeomorph e ∧ (∀ x : F, ‖x‖ = ‖e x‖ ^ c) ∧
        ∀ e' : F ≃+* ℂ, Continuous e' → e' = e ∨ e' = e.trans Complex.conjAe.toRingEquiv) := by
  by_cases hF : IsAlgClosed F
  · exact Or.inr (ostrowski_archimedean_of_isAlgClosed F)
  · exact Or.inl (ostrowski_archimedean_of_not_isAlgClosed F hF)

/-- Among complete archimedean normed fields `F`, algebraic closure is equivalent to the existence
of a ring isomorphism `F ≃+* ℂ`. -/
theorem isAlgClosed_iff_nonempty_ringEquiv_complex_of_isArchimedean
    (F : Type*) [NormedField F] [CompleteSpace F] [IsArchimedean F] :
    IsAlgClosed F ↔ Nonempty (F ≃+* ℂ) := by
  refine ⟨fun _ ↦ ?_, fun ⟨e⟩ ↦ e.symm.isAlgClosed⟩
  obtain ⟨_, _, e, -⟩ := ostrowski_archimedean_of_isAlgClosed F
  exact ⟨e⟩

/-- Among complete archimedean normed fields `F`, algebraic closure is equivalent to the existence
of a homeomorphic ring isomorphism (`IsHomeomorph`) `F ≃+* ℂ`. -/
theorem isAlgClosed_iff_exists_isHomeomorph_ringEquiv_complex_of_isArchimedean
    (F : Type*) [NormedField F] [CompleteSpace F] [IsArchimedean F] :
    IsAlgClosed F ↔ ∃ e : F ≃+* ℂ, IsHomeomorph e := by
  refine ⟨fun _ ↦ ?_, ?_⟩
  · obtain ⟨_, _, e, hhomeo, -⟩ := ostrowski_archimedean_of_isAlgClosed F
    exact ⟨e, hhomeo⟩
  · rintro ⟨e, -⟩
    exact e.symm.isAlgClosed

end OstrowskiGelfandMazur

end NormedField

namespace Complex

/-! ### Steinitz cardinal classification and proper self-embeddings of `ℂ` -/

universe u

/-- **Steinitz characterization of the complex field**: an abstract field `K : Type u` is
ring-isomorphic to `ℂ` if and only if `K` has characteristic zero, is algebraically closed, and has
cardinality continuum (`#K = Cardinal.lift.{u} Cardinal.continuum`). -/
theorem nonempty_ringEquiv_iff (K : Type u) [Field K] :
    Nonempty (K ≃+* ℂ) ↔
      CharZero K ∧ IsAlgClosed K ∧ #K = Cardinal.lift.{u} Cardinal.continuum := by
  refine ⟨fun ⟨e⟩ ↦ ⟨(e : K →+* ℂ).charZero, e.symm.isAlgClosed, ?_⟩,
    fun ⟨hchar, halg, hcard⟩ ↦ ?_⟩
  · simpa [Cardinal.mk_complex] using Cardinal.lift_mk_eq'.mpr ⟨e.toEquiv⟩
  · have hK_unc : ℵ₀ < #K := hcard ▸ Cardinal.aleph0_lt_lift.mpr Cardinal.aleph0_lt_continuum
    have heqv : Nonempty (K ≃ ℂ) := Cardinal.lift_mk_eq'.mp (by
      rw [Cardinal.lift_uzero, hcard, Cardinal.mk_complex]; simp)
    exact IsAlgClosed.ringEquiv_of_equiv_of_charZero hK_unc heqv

/-- The algebraic closure of the rational function field `RatFunc ℂ` is ring-isomorphic to `ℂ`. -/
theorem nonempty_ringEquiv_algebraicClosure_ratFunc :
    Nonempty (AlgebraicClosure (RatFunc ℂ) ≃+* ℂ) := by
  rw [nonempty_ringEquiv_iff, Cardinal.lift_id]
  have hcharAC : CharZero (AlgebraicClosure (RatFunc ℂ)) :=
    ⟨fun m n h ↦ Nat.cast_inj.mp ((algebraMap ℂ (AlgebraicClosure (RatFunc ℂ))).injective
      (by simpa using h))⟩
  refine ⟨hcharAC, inferInstance, le_antisymm ?_ ?_⟩
  · have hpoly : #ℂ[X] = Cardinal.continuum := by
      rw [Polynomial.cardinalMk_eq_max, Cardinal.mk_complex,
        max_eq_left Cardinal.aleph0_lt_continuum.le]
    have hsurj : Function.Surjective (fun pq : ℂ[X] × ℂ[X] ↦ RatFunc.mk pq.1 pq.2) :=
      fun r ↦ r.induction_on' fun p q _ ↦ ⟨(p, q), rfl⟩
    have hrf : #(RatFunc ℂ) ≤ Cardinal.continuum :=
      (Cardinal.mk_le_of_surjective hsurj).trans_eq
        (by simp [Cardinal.mk_prod, hpoly, Cardinal.continuum_mul_self])
    calc
      #(AlgebraicClosure (RatFunc ℂ)) ≤ max #(RatFunc ℂ) ℵ₀ :=
        Algebra.IsAlgebraic.cardinalMk_le_max (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))
      _ ≤ max Cardinal.continuum ℵ₀ := max_le_max_right ℵ₀ hrf
      _ = Cardinal.continuum := max_eq_left Cardinal.aleph0_lt_continuum.le
  · rw [← Cardinal.mk_complex]
    exact Cardinal.mk_le_of_injective (algebraMap ℂ (AlgebraicClosure (RatFunc ℂ))).injective

/-- Unlike `ℝ`, the complex field `ℂ` admits ring endomorphisms `f : ℂ →+* ℂ` (automatically
injective) that are not surjective. -/
theorem exists_ringHom_not_surjective : ∃ f : ℂ →+* ℂ, ¬ Function.Surjective f := by
  obtain ⟨e⟩ := nonempty_ringEquiv_algebraicClosure_ratFunc
  refine ⟨(e : AlgebraicClosure (RatFunc ℂ) →+* ℂ).comp
    (algebraMap ℂ (AlgebraicClosure (RatFunc ℂ))), fun hsurj ↦ ?_⟩
  set t : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) X
  obtain ⟨c, hc⟩ := hsurj (e (algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ)) t))
  have hc' :
      algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ)) (algebraMap ℂ (RatFunc ℂ) c) =
        algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ)) t := by
    apply e.injective
    simpa [IsScalarTower.algebraMap_apply ℂ (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))] using hc
  have hpoly : (C c : ℂ[X]) = X := IsFractionRing.injective ℂ[X] (RatFunc ℂ) <| by
    simpa [t, IsScalarTower.algebraMap_apply ℂ ℂ[X] (RatFunc ℂ)] using
      (algebraMap (RatFunc ℂ) (AlgebraicClosure (RatFunc ℂ))).injective hc'
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff 1) hpoly
  simp at hcoeff

/-! ### Darboux–Ostrowski rigidity of continuous complex endomorphisms and wild automorphisms -/

/-- A ring endomorphism `f : ℂ →+* ℂ` maps the real axis `Set.range Complex.ofReal` into itself if
and only if `f` fixes every real number pointwise (`∀ r : ℝ, f r = r`). -/
theorem mapsTo_range_ofReal_iff (f : ℂ →+* ℂ) :
    MapsTo f (range Complex.ofReal) (range Complex.ofReal) ↔ ∀ r : ℝ, f r = r := by
  refine ⟨fun h ↦ ?_, fun h z hz ↦ ?_⟩
  · have hre : ∀ r : ℝ, ((f r).re : ℂ) = f r := fun r ↦ by
      obtain ⟨s, hs⟩ := h (mem_range_self r)
      rw [← hs, ofReal_re]
    let g : ℝ →+* ℝ :=
      { toFun := fun r ↦ (f r).re
        map_zero' := by simp
        map_one' := by simp
        map_add' := fun r s ↦ ofReal_injective (by
          rw [hre (r + s), ofReal_add, map_add, ofReal_add, hre r, hre s])
        map_mul' := fun r s ↦ ofReal_injective (by
          rw [hre (r * s), ofReal_mul, map_mul, ofReal_mul, hre r, hre s]) }
    exact fun r ↦ (hre r).symm.trans (congrArg Complex.ofReal (Real.ringHom_apply g r))
  · rcases hz with ⟨r, rfl⟩
    exact ⟨r, (h r).symm⟩

/-- **Darboux–Ostrowski rigidity of complex ring endomorphisms**: for any ring homomorphism
`f : ℂ →+* ℂ`, the following five conditions are equivalent:
1. `f` is continuous (`Continuous f`);
2. `f` is either the identity or complex conjugation (`f = RingHom.id ℂ ∨ f = starRingEnd ℂ`);
3. `f` maps the real axis `Set.range Complex.ofReal` into itself;
4. `f` is norm-preserving (`∀ z : ℂ, ‖f z‖ = ‖z‖`);
5. `f` is bounded on some nonempty open disk `Metric.ball z₀ ε` (`ε > 0`). -/
theorem continuous_ringHom_tfae (f : ℂ →+* ℂ) :
    List.TFAE
      [Continuous f,
       f = RingHom.id ℂ ∨ f = starRingEnd ℂ,
       MapsTo f (range Complex.ofReal) (range Complex.ofReal),
       ∀ z : ℂ, ‖f z‖ = ‖z‖,
       ∃ z₀ : ℂ, ∃ ε > 0, Bornology.IsBounded (f '' Metric.ball z₀ ε)] := by
  tfae_have 1 → 2 := fun hf ↦ ringHom_eq_id_or_conj_of_continuous hf
  tfae_have 2 → 3 := by rw [mapsTo_range_ofReal_iff]; rintro (rfl | rfl) r <;> simp
  tfae_have 3 → 4 := by
    rw [mapsTo_range_ofReal_iff]
    intro hreal z
    have hI_sq : f I ^ 2 = -1 := by rw [← map_pow, I_sq, map_neg, map_one]
    have hI_cases : f I = I ∨ f I = -I := by
      have hmul : (f I - I) * (f I + I) = 0 := by
        linear_combination hI_sq - I_sq
      rcases mul_eq_zero.mp hmul with hsub | hadd
      · exact Or.inl (sub_eq_zero.mp hsub)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
    have hf_decomp : f z = z.re + z.im * f I := by
      conv_lhs => rw [← re_add_im z]
      rw [map_add, map_mul, hreal z.re, hreal z.im]
    rcases hI_cases with hI | hI
    · rw [hf_decomp, hI, re_add_im]
    · rw [hf_decomp, hI, show (z.re : ℂ) + z.im * -I = starRingEnd ℂ z by
        apply Complex.ext <;> simp, norm_conj]
  tfae_have 4 → 5 := by
    intro hnorm
    refine ⟨0, 1, zero_lt_one, (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simpa [Metric.mem_ball, dist_zero_right, hnorm z] using hz
  tfae_have 5 → 1 := by
    rintro ⟨z₀, ε, hε, hbdd⟩
    obtain ⟨M, _, hM⟩ := hbdd.exists_pos_norm_le
    have hball0 : ∀ w : ℂ, ‖w‖ < ε → ‖f w‖ ≤ 2 * M := fun w hw ↦ by
      have hz₀w : f (z₀ + w) ∈ f '' Metric.ball z₀ ε :=
        ⟨z₀ + w, by simpa [Metric.mem_ball, dist_eq_norm] using hw, rfl⟩
      have hz₀ : f z₀ ∈ f '' Metric.ball z₀ ε := ⟨z₀, Metric.mem_ball_self hε, rfl⟩
      calc
        ‖f w‖ = ‖f (z₀ + w) - f z₀‖ := by rw [map_add, add_sub_cancel_left]
        _ ≤ ‖f (z₀ + w)‖ + ‖f z₀‖ := norm_sub_le _ _
        _ ≤ 2 * M := by linarith [hM _ hz₀w, hM _ hz₀]
    refine continuous_of_continuousAt_zero f (Metric.continuousAt_iff.mpr fun δ hδ ↦ ?_)
    let n : ℕ := ⌊2 * M / δ⌋₊ + 1
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast Nat.succ_pos _
    have hn_gt : 2 * M / δ < (n : ℝ) := by
      dsimp only [n]; push_cast; exact Nat.lt_floor_add_one (2 * M / δ)
    have hdiv_lt : 2 * M / (n : ℝ) < δ := (div_lt_comm₀ hδ hn_pos).mp hn_gt
    refine ⟨ε / (n : ℝ), div_pos hε hn_pos, fun z hz ↦ ?_⟩
    rw [dist_zero_right] at hz
    rw [map_zero, dist_zero_right]
    have hfnz := hball0 ((n : ℂ) * z) (by
      rw [norm_mul, Complex.norm_natCast]; exact (lt_div_iff₀' hn_pos).mp hz)
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hfnz
    exact ((le_div_iff₀' hn_pos).mpr hfnz).trans_lt hdiv_lt
  tfae_finish

/-- A ring endomorphism of `ℂ` is continuous if and only if it is the identity or complex
conjugation. -/
theorem continuous_ringHom_iff_eq_id_or_conj (f : ℂ →+* ℂ) :
    Continuous f ↔ f = RingHom.id ℂ ∨ f = starRingEnd ℂ :=
  (continuous_ringHom_tfae f).out 1 2

/-- A ring endomorphism of `ℂ` is continuous if and only if it maps `Set.range Complex.ofReal` into
itself. -/
theorem continuous_ringHom_iff_mapsTo_range_ofReal (f : ℂ →+* ℂ) :
    Continuous f ↔ MapsTo f (range Complex.ofReal) (range Complex.ofReal) :=
  (continuous_ringHom_tfae f).out 1 3

/-- A ring endomorphism of `ℂ` is continuous if and only if it fixes every real number pointwise. -/
theorem continuous_ringHom_iff_forall_ofReal (f : ℂ →+* ℂ) :
    Continuous f ↔ ∀ r : ℝ, f r = r :=
  (continuous_ringHom_iff_mapsTo_range_ofReal f).trans (mapsTo_range_ofReal_iff f)

/-- A ring endomorphism of `ℂ` is continuous if and only if it preserves the complex norm. -/
theorem continuous_ringHom_iff_norm_eq (f : ℂ →+* ℂ) :
    Continuous f ↔ ∀ z : ℂ, ‖f z‖ = ‖z‖ :=
  (continuous_ringHom_tfae f).out 1 4

/-- A ring endomorphism of `ℂ` is continuous if and only if it is bounded on some nonempty open
disk. -/
theorem continuous_ringHom_iff_exists_isBounded_image_ball (f : ℂ →+* ℂ) :
    Continuous f ↔ ∃ z₀ : ℂ, ∃ ε > 0, Bornology.IsBounded (f '' Metric.ball z₀ ε) :=
  (continuous_ringHom_tfae f).out 1 5

/-- Every discontinuous ring endomorphism `f : ℂ →+* ℂ` is unbounded on every nonempty open disk
`Metric.ball z₀ ε` (`0 < ε`). -/
theorem not_isBounded_image_ball_of_not_continuous {f : ℂ →+* ℂ} (hf : ¬ Continuous f)
    (z₀ : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ¬ Bornology.IsBounded (f '' Metric.ball z₀ ε) :=
  fun hbdd ↦ hf ((continuous_ringHom_iff_exists_isBounded_image_ball f).mpr ⟨z₀, ε, hε, hbdd⟩)

/-- There exists a discontinuous field automorphism `τ : ℂ ≃+* ℂ`. -/
theorem exists_ringEquiv_not_continuous : ∃ τ : ℂ ≃+* ℂ, ¬ Continuous τ := by
  have hex_trans : ∃ r : ℝ, Transcendental ℚ r := by
    by_contra! hall
    have hsurj : Function.Surjective (Subtype.val : algebraicClosure ℚ ℝ → ℝ) := fun r ↦
      ⟨⟨r, mem_algebraicClosure_iff.mpr (hall r)⟩, rfl⟩
    have hcard_ge : Cardinal.continuum ≤ #(algebraicClosure ℚ ℝ) :=
      Cardinal.mk_real ▸ Cardinal.mk_le_of_surjective hsurj
    have hcard_le : #(algebraicClosure ℚ ℝ) ≤ ℵ₀ :=
      (Algebra.IsAlgebraic.cardinalMk_le_max ℚ (algebraicClosure ℚ ℝ)).trans_eq
        (max_eq_right Cardinal.mk_le_aleph0)
    exact Cardinal.aleph0_lt_continuum.not_ge (hcard_ge.trans hcard_le)
  obtain ⟨r, hr⟩ := hex_trans
  have hrC : Transcendental ℚ (r : ℂ) := by
    rintro ⟨p, hp0, hp⟩
    have hhom := Polynomial.hom_eval₂ p (algebraMap ℚ ℝ) Complex.ofRealHom r
    rw [Subsingleton.elim (Complex.ofRealHom.comp (algebraMap ℚ ℝ)) (algebraMap ℚ ℂ)] at hhom
    exact hr ⟨p, hp0, ofReal_injective ((hhom.trans hp).trans ofReal_zero.symm)⟩
  obtain ⟨τ, hτ⟩ := Transcendental.exists_algEquiv_apply_eq_add_one (R := ℚ) (Ω := ℂ) hrC
  refine ⟨τ.toRingEquiv, fun hcont ↦ ?_⟩
  have hr_fix : τ (r : ℂ) = (r : ℂ) :=
    (continuous_ringHom_iff_forall_ofReal (τ.toRingEquiv : ℂ →+* ℂ)).mp hcont r
  have heq := hr_fix.symm.trans hτ
  simp at heq

/-- There exists a field automorphism `τ : ℂ ≃+* ℂ` whose image of every nonempty open disk
`Metric.ball z₀ ε` (`0 < ε`) is unbounded in `ℂ`. -/
theorem exists_ringEquiv_not_isBounded_image_ball :
    ∃ τ : ℂ ≃+* ℂ, ∀ z₀ : ℂ, ∀ ε > 0, ¬ Bornology.IsBounded (τ '' Metric.ball z₀ ε) := by
  obtain ⟨τ, hτ⟩ := exists_ringEquiv_not_continuous
  exact ⟨τ, fun z₀ ε hε ↦ not_isBounded_image_ball_of_not_continuous (f := (τ : ℂ →+* ℂ)) hτ z₀ hε⟩

end Complex

end
