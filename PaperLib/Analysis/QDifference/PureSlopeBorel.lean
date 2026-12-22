module

public import PaperLib.Analysis.QDifference.Summability
public import Mathlib.Algebra.Polynomial.Roots

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-Slope $q$-Borel Functional Equations and Local Convergence

Analytic $q$-Borel functional equations, characteristic polynomial lower bounds on avoiding sectors,
and formal-to-local convergence for pure-slope linear $q$-difference operators ($q > 1$).

All results are proved under standard Lean axioms.

## Main declarations

* `QDifference.pureSlopeCharPoly`, `QDifference.pureSlopeSingularDirs`,
  `QDifference.pureSlopeBorelTerm`, `QDifference.SatisfiesPureSlopeBorelEq` (with `_def` and
  `@[simp]` API lemmas).
* `QDifference.exists_sector_lowerBound_pureSlopeCharPoly`: lower bound on avoiding sectors.
* `QDifference.isConvergent_qBorelTransformReal_of_pureSlope`,
  `QDifference.satisfiesPureSlopeBorelEq_near_zero`: local convergence and functional equation.
-/

public section

open Complex Finset PowerSeries Set
open scoped LaurentSeries PowerSeries Real NNReal ENNReal

namespace QDifference

/-! ### Characteristic polynomial, singular directions, and Borel equation -/

/-- Characteristic polynomial $Q_\ell(\xi)$ attached to a pure-slope convergent $q$-difference
operator $L$ of slope $\ell \in \mathbb{N}_+$. -/
noncomputable def pureSlopeCharPoly {q : ℝ} (hq : 1 < q) (ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (L.natDegree + 1),
    Polynomial.monomial (j * (ℓ : ℕ))
      (PowerSeries.coeff (j * (ℓ : ℕ)) (L.coeff j : ℂ⟦X⟧) *
        ((q ^ (-(((j * (ℓ : ℕ)) * (j * (ℓ : ℕ) - 1) : ℕ) : ℝ) / (2 * (ℓ : ℝ))) : ℝ) : ℂ))

theorem pureSlopeCharPoly_def {q : ℝ} (hq : 1 < q) (ℓ : ℕ+) (L : ConvergentOp ℂ (realUnit hq)) :
    pureSlopeCharPoly hq ℓ L =
      ∑ j ∈ Finset.range (L.natDegree + 1),
        Polynomial.monomial (j * (ℓ : ℕ))
          (PowerSeries.coeff (j * (ℓ : ℕ)) (L.coeff j : ℂ⟦X⟧) *
            ((q ^ (-(((j * (ℓ : ℕ)) * (j * (ℓ : ℕ) - 1) : ℕ) : ℝ) / (2 * (ℓ : ℝ))) : ℝ) : ℂ)) :=
  by rfl

@[simp]
theorem pureSlopeCharPoly_zero {q : ℝ} (hq : 1 < q) (ℓ : ℕ+) :
    pureSlopeCharPoly hq ℓ 0 = 0 := by
  rw [pureSlopeCharPoly_def]
  exact Finset.sum_eq_zero fun j _ ↦ by simp

/-- Finite set of singular directions in $(-\pi, \pi]$ given by principal arguments of roots of
`pureSlopeCharPoly hq ℓ L`. -/
noncomputable def pureSlopeSingularDirs {q : ℝ} (hq : 1 < q) (ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) : Finset ℝ :=
  ((pureSlopeCharPoly hq ℓ L).roots.toFinset).image Complex.arg

theorem pureSlopeSingularDirs_def {q : ℝ} (hq : 1 < q) (ℓ : ℕ+) (L : ConvergentOp ℂ (realUnit hq)) :
    pureSlopeSingularDirs hq ℓ L =
      ((pureSlopeCharPoly hq ℓ L).roots.toFinset).image Complex.arg := by rfl

@[simp]
theorem mem_pureSlopeSingularDirs_iff {q : ℝ} (hq : 1 < q) (ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) {θ : ℝ} :
    θ ∈ pureSlopeSingularDirs hq ℓ L ↔
      ∃ ζ ∈ (pureSlopeCharPoly hq ℓ L).roots, Complex.arg ζ = θ := by
  rw [pureSlopeSingularDirs_def, Finset.mem_image]
  simp only [Multiset.mem_toFinset]

/-- The $(j, m)$-th term of the $q$-Borel functional equation at level $k$ for a pure-slope
operator $L$ of slope $\ell$. -/
noncomputable def pureSlopeBorelTerm {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) (G : ℂ → ℂ) (j m : ℕ) (ξ : ℂ) : ℂ :=
  PowerSeries.coeff (j * (ℓ : ℕ) + m) (L.coeff j : ℂ⟦X⟧) *
    ((q ^ (-(((j * (ℓ : ℕ) + m) * (j * (ℓ : ℕ) + m - 1) : ℕ) : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) *
    ξ ^ (j * (ℓ : ℕ) + m) *
    G (((q ^ (-(((j : ℝ) * ((ℓ : ℝ) - (k : ℝ)) + (m : ℝ)) / (k : ℝ))) : ℝ) : ℂ) * ξ)

theorem pureSlopeBorelTerm_def {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) (G : ℂ → ℂ) (j m : ℕ) (ξ : ℂ) :
    pureSlopeBorelTerm hq k ℓ L G j m ξ =
      PowerSeries.coeff (j * (ℓ : ℕ) + m) (L.coeff j : ℂ⟦X⟧) *
        ((q ^ (-(((j * (ℓ : ℕ) + m) * (j * (ℓ : ℕ) + m - 1) : ℕ) : ℝ) / (2 * (k : ℝ))) : ℝ) : ℂ) *
        ξ ^ (j * (ℓ : ℕ) + m) *
        G (((q ^ (-(((j : ℝ) * ((ℓ : ℝ) - (k : ℝ)) + (m : ℝ)) / (k : ℝ))) : ℝ) : ℂ) * ξ) := by rfl

@[simp]
theorem pureSlopeBorelTerm_zero_fun {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) (j m : ℕ) (ξ : ℂ) :
    pureSlopeBorelTerm hq k ℓ L 0 j m ξ = 0 := by
  rw [pureSlopeBorelTerm_def]
  simp

/-- Functional equation predicate for a pair of functions $(G, H)$ on $U \subseteq \mathbb{C}$
under the level-$k$ $q$-Borel transform of a pure-slope operator $L$ of slope $\ell$. -/
def SatisfiesPureSlopeBorelEq {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) (G H : ℂ → ℂ) (U : Set ℂ) : Prop :=
  ∀ ξ ∈ U,
    (∑ j ∈ Finset.range (L.natDegree + 1),
      ∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L G j m ξ) = H ξ

theorem satisfiesPureSlopeBorelEq_def {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) (G H : ℂ → ℂ) (U : Set ℂ) :
    SatisfiesPureSlopeBorelEq hq k ℓ L G H U ↔
      ∀ ξ ∈ U,
        (∑ j ∈ Finset.range (L.natDegree + 1),
          ∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L G j m ξ) = H ξ := by rfl

@[simp]
theorem satisfiesPureSlopeBorelEq_empty {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) (G H : ℂ → ℂ) :
    SatisfiesPureSlopeBorelEq hq k ℓ L G H ∅ := by
  rw [satisfiesPureSlopeBorelEq_def]
  simp

/-! ### Polynomial lower bound on sectors avoiding singular directions -/

section CharPolyLowerBound

private lemma coeff_pureSlopeCharPoly_mul {q : ℝ} (hq : 1 < q) (ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) {j : ℕ} (hj : j ≤ L.natDegree) :
    (pureSlopeCharPoly hq ℓ L).coeff (j * (ℓ : ℕ)) =
      PowerSeries.coeff (j * (ℓ : ℕ)) (L.coeff j : ℂ⟦X⟧) *
        ((q ^ (-(((j * (ℓ : ℕ)) * (j * (ℓ : ℕ) - 1) : ℕ) : ℝ) / (2 * (ℓ : ℝ))) : ℝ) : ℂ) := by
  rw [pureSlopeCharPoly_def, ← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
    exact fun heq ↦ absurd (Nat.eq_of_mul_eq_mul_right ℓ.pos heq) hij.symm
  · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot

private lemma eval_zero_pureSlopeCharPoly {q : ℝ} (hq : 1 < q) (ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) (h0 : L.coeff 0 = 1) :
    (pureSlopeCharPoly hq ℓ L).eval 0 = 1 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]
  have h := coeff_pureSlopeCharPoly_mul hq ℓ L (Nat.zero_le L.natDegree)
  simp only [zero_mul, Nat.zero_sub, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
    Complex.ofReal_one, mul_one] at h
  rw [h, h0]; simp

private lemma natDegree_pureSlopeCharPoly {q : ℝ} (hq : 1 < q) (ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq))
    (htop : PowerSeries.coeff (L.natDegree * (ℓ : ℕ)) (L.coeff L.natDegree : ℂ⟦X⟧) ≠ 0) :
    (pureSlopeCharPoly hq ℓ L).natDegree = L.natDegree * (ℓ : ℕ) := by
  have hne : (pureSlopeCharPoly hq ℓ L).coeff (L.natDegree * (ℓ : ℕ)) ≠ 0 := by
    rw [coeff_pureSlopeCharPoly_mul hq ℓ L le_rfl]
    exact mul_ne_zero htop
      (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (zero_lt_one.trans hq) _).ne')
  refine le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
    (Polynomial.le_natDegree_of_ne_zero hne)
  rw [pureSlopeCharPoly_def, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right_iff]
  intro heq
  have := Nat.mul_le_mul_right (ℓ : ℕ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)); omega

private lemma norm_exp_neg_mul_I_mul (θ : ℝ) (w : ℂ) :
    ‖Complex.exp (-(θ : ℂ) * Complex.I) * w‖ = ‖w‖ := by
  rw [norm_mul, show -(θ : ℂ) * Complex.I = ((-(θ : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma arg_pos_of_avoid {θ : ℝ} {ζ : ℂ} (hζ : ζ ≠ 0)
    (havoid : ¬ ∃ m : ℤ, θ = ζ.arg + m * (2 * Real.pi)) :
    0 < |(Complex.exp (-(θ : ℂ) * Complex.I) * ζ).arg| := by
  rw [abs_pos]; intro harg0
  have hpair := Complex.arg_eq_zero_iff.mp harg0
  set u : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) * ζ
  have hu_eq : u = (‖ζ‖ : ℂ) := Complex.ext (by
    rw [Complex.ofReal_re]
    have h := Complex.sq_norm u
    rw [norm_exp_neg_mul_I_mul, Complex.normSq_apply, hpair.2, mul_zero, add_zero, ← sq] at h
    nlinarith [hpair.1, norm_nonneg ζ]) (by simpa using hpair.2)
  have hζ_eq : ζ = (‖ζ‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    have hmul := congrArg (fun w ↦ Complex.exp ((θ : ℂ) * Complex.I) * w) hu_eq
    dsimp only [u] at hmul
    rwa [← mul_assoc, ← Complex.exp_add, show (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 by
      ring, Complex.exp_zero, one_mul, mul_comm] at hmul
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp <|
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ))
      (hζ_eq.symm.trans (Complex.norm_mul_exp_arg_mul_I ζ).symm)
  refine havoid ⟨m, ?_⟩
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_im, Complex.intCast_re,
    Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at him
  linarith

private lemma sin_mul_max_le_norm_sub {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2)
    {z u : ℂ} (hz_arg : |z.arg| < ε) (hu_arg : 2 * ε ≤ |u.arg|) :
    Real.sin ε * max ‖z‖ ‖u‖ ≤ ‖z - u‖ := by
  have hdiff : ε ≤ |z.arg - u.arg| := (show ε ≤ |u.arg| - |z.arg| by linarith).trans
    ((abs_sub_abs_le_abs_sub u.arg z.arg).trans_eq (abs_sub_comm _ _))
  have hcos_le : Real.cos (z.arg - u.arg) ≤ Real.cos ε := by
    have hmax : |z.arg - u.arg| ≤ 2 * Real.pi - ε := by
      linarith [abs_sub z.arg u.arg, Complex.abs_arg_le_pi u]
    rw [← Real.cos_abs (z.arg - u.arg)]
    rcases le_or_gt |z.arg - u.arg| Real.pi with hpi | hpi
    · exact Real.cos_le_cos_of_nonneg_of_le_pi hε0.le hpi hdiff
    · rw [← Real.cos_two_pi_sub]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hε0.le (by linarith) (by linarith)
  have hinner : z.re * u.re + z.im * u.im = ‖z‖ * ‖u‖ * Real.cos (z.arg - u.arg) := by
    rw [← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z,
      ← Complex.norm_mul_cos_arg u, ← Complex.norm_mul_sin_arg u, Real.cos_sub]; ring
  have hnorm_sq : ‖z - u‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * ‖z‖ * ‖u‖ * Real.cos (z.arg - u.arg) + ‖u‖ ^ 2 := by
    have hsq : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq]
    rw [hsq (z - u), hsq z, hsq u, mul_assoc 2, mul_assoc 2, ← hinner]
    simp only [Complex.sub_re, Complex.sub_im]; ring
  have hge_cos : ‖z‖ ^ 2 - 2 * ‖z‖ * ‖u‖ * Real.cos ε + ‖u‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by
    rw [hnorm_sq]
    linarith [mul_le_mul_of_nonneg_left hcos_le (by positivity : 0 ≤ 2 * ‖z‖ * ‖u‖)]
  have hsin_nn : 0 ≤ Real.sin ε := (Real.sin_pos_of_pos_of_lt_pi hε0
    (hεpi.trans_lt (by linarith [Real.pi_pos]))).le
  rw [mul_max_of_nonneg _ _ hsin_nn, max_le_iff]
  exact ⟨le_of_sq_le_sq ((by nlinarith [sq_nonneg (‖u‖ - ‖z‖ * Real.cos ε), Real.sin_sq ε] :
      (Real.sin ε * ‖z‖) ^ 2 ≤ _).trans hge_cos) (norm_nonneg _),
    le_of_sq_le_sq ((by nlinarith [sq_nonneg (‖z‖ - ‖u‖ * Real.cos ε), Real.sin_sq ε] :
      (Real.sin ε * ‖u‖) ^ 2 ≤ _).trans hge_cos) (norm_nonneg _)⟩

private lemma norm_multiset_prod_complex (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map fun w ↦ ‖w‖).prod := by
  induction s using Multiset.induction_on with | empty => simp | cons a t ih => simp [ih]

private lemma multiset_pow_card_le_prod_real {s : Multiset ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hle : ∀ x ∈ s, a ≤ x) : a ^ s.card ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.card_cons, pow_succ', Multiset.prod_cons]
    have hb := hle b (Multiset.mem_cons_self b t)
    exact mul_le_mul hb (ih fun x hx ↦ hle x (Multiset.mem_cons_of_mem hx))
      (pow_nonneg ha _) (ha.trans hb)

/-- Uniform polynomial lower bound for `pureSlopeCharPoly hq ℓ L` on an open sector avoiding all
singular directions. -/
theorem exists_sector_lowerBound_pureSlopeCharPoly
    {q : ℝ} (hq : 1 < q) (ℓ : ℕ+) (L : ConvergentOp ℂ (realUnit hq))
    (hd : 1 ≤ L.natDegree) (h0 : L.coeff 0 = 1)
    (htop : PowerSeries.coeff (L.natDegree * (ℓ : ℕ)) (L.coeff L.natDegree : ℂ⟦X⟧) ≠ 0)
    {θ : ℝ}
    (hθ : ∀ θ₀ ∈ pureSlopeSingularDirs hq ℓ L, ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi)) :
    ∃ ε c₀ : ℝ, 0 < ε ∧ ε ≤ Real.pi / 2 ∧ 0 < c₀ ∧
      ∀ ξ ∈ dirOpenSector θ ε,
        c₀ * (1 + ‖ξ‖ ^ (L.natDegree * (ℓ : ℕ))) ≤ ‖(pureSlopeCharPoly hq ℓ L).eval ξ‖ := by
  set Q : Polynomial ℂ := pureSlopeCharPoly hq ℓ L; set D : ℕ := L.natDegree * (ℓ : ℕ)
  have hD_pos : 0 < D := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hd) ℓ.pos
  have hdeg : Q.natDegree = D := natDegree_pureSlopeCharPoly hq ℓ L htop
  have heval0 : Q.eval 0 = 1 := eval_zero_pureSlopeCharPoly hq ℓ L h0
  have hQ_ne : Q ≠ 0 := fun h ↦ by simp [h] at heval0
  have hcards : Q.roots.card = D := by
    rw [← hdeg]; exact (IsAlgClosed.splits Q).natDegree_eq_card_roots.symm
  have hroots_ne : Q.roots.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]; intro hemp; rw [hemp, Multiset.card_zero] at hcards; omega
  have hroot_ne_zero : ∀ ζ ∈ Q.roots.toFinset, ζ ≠ 0 := fun ζ hζ h0ζ ↦ by
    have hroot := (Polynomial.mem_roots hQ_ne).mp (h0ζ ▸ Multiset.mem_toFinset.mp hζ)
    rw [Polynomial.IsRoot, heval0] at hroot; exact one_ne_zero hroot
  let ε₀ : ℝ :=
    Q.roots.toFinset.inf' hroots_ne fun ζ ↦ |(Complex.exp (-(θ : ℂ) * Complex.I) * ζ).arg| / 2
  have hε₀_pos : 0 < ε₀ := by
    rw [Finset.lt_inf'_iff]; exact fun ζ hζ ↦ half_pos (arg_pos_of_avoid (hroot_ne_zero ζ hζ)
      (hθ ζ.arg (by rw [pureSlopeSingularDirs_def]; exact Finset.mem_image_of_mem Complex.arg hζ)))
  let ε : ℝ := min (Real.pi / 2) ε₀
  have hε_pos : 0 < ε := lt_min Real.pi_div_two_pos hε₀_pos
  have hε_le : ε ≤ Real.pi / 2 := min_le_left _ _
  have hsin_pos : 0 < Real.sin ε :=
    Real.sin_pos_of_pos_of_lt_pi hε_pos (hε_le.trans_lt (by linarith [Real.pi_pos]))
  let rmin : ℝ := Q.roots.toFinset.inf' hroots_ne fun ζ ↦ ‖ζ‖
  have hrmin_pos : 0 < rmin := by
    rw [Finset.lt_inf'_iff]; exact fun ζ hζ ↦ norm_pos_iff.mpr (hroot_ne_zero ζ hζ)
  have hlc_pos : 0 < ‖Q.leadingCoeff‖ :=
    norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ_ne)
  let c₀ : ℝ := (1 / 2) * ‖Q.leadingCoeff‖ * (Real.sin ε) ^ D * min (rmin ^ D) 1
  have hc₀_pos : 0 < c₀ := by
    have : 0 < min (rmin ^ D) 1 := lt_min (pow_pos hrmin_pos D) zero_lt_one; positivity
  refine ⟨ε, c₀, hε_pos, hε_le, hc₀_pos, fun ξ hξ ↦ ?_⟩
  have hfactor : ‖Q.eval ξ‖ = ‖Q.leadingCoeff‖ * (Q.roots.map fun ζ ↦ ‖ξ - ζ‖).prod := by
    have hsplit := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hcards.trans hdeg.symm)
    have hev : Q.eval ξ = Q.leadingCoeff * (Q.roots.map fun ζ ↦ ξ - ζ).prod := by
      conv_lhs => rw [← hsplit]
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
      congr 2; ext ζ; simp
    rw [hev, norm_mul, norm_multiset_prod_complex, Multiset.map_map]; rfl
  have hdist : ∀ ζ ∈ Q.roots, Real.sin ε * max ‖ξ‖ ‖ζ‖ ≤ ‖ξ - ζ‖ := fun ζ hζ ↦ by
    have h2ε : 2 * ε ≤ |(Complex.exp (-(θ : ℂ) * Complex.I) * ζ).arg| := by
      have hle := Finset.inf'_le
        (f := fun w ↦ |(Complex.exp (-(θ : ℂ) * Complex.I) * w).arg| / 2)
        (Multiset.mem_toFinset.mpr hζ)
      linarith [min_le_right (Real.pi / 2) ε₀]
    have hstep := sin_mul_max_le_norm_sub hε_pos hε_le hξ.2 h2ε
    rwa [norm_exp_neg_mul_I_mul, norm_exp_neg_mul_I_mul, ← mul_sub,
      norm_exp_neg_mul_I_mul] at hstep
  have hprod_ge : ∀ a : ℝ, 0 ≤ a → (∀ ζ ∈ Q.roots, a ≤ max ‖ξ‖ ‖ζ‖) →
      (Real.sin ε * a) ^ D ≤ (Q.roots.map fun ζ ↦ ‖ξ - ζ‖).prod := fun a ha hle ↦ by
    rw [← hcards, ← Multiset.card_map (fun ζ ↦ ‖ξ - ζ‖)]
    refine multiset_pow_card_le_prod_real (by positivity) fun x hx ↦ ?_
    obtain ⟨ζ, hζ, rfl⟩ := Multiset.mem_map.mp hx
    exact (mul_le_mul_of_nonneg_left (hle ζ hζ) hsin_pos.le).trans (hdist ζ hζ)
  have hprod1 := hprod_ge rmin hrmin_pos.le fun ζ hζ ↦
    (Finset.inf'_le (f := fun w ↦ ‖w‖) (Multiset.mem_toFinset.mpr hζ)).trans (le_max_right _ _)
  have hprod2 := hprod_ge ‖ξ‖ (norm_nonneg _) fun _ _ ↦ le_max_left _ _
  have h1 : c₀ ≤ (1 / 2) * ‖Q.eval ξ‖ := by
    rw [hfactor]; dsimp only [c₀]
    calc (1 / 2) * ‖Q.leadingCoeff‖ * (Real.sin ε) ^ D * min (rmin ^ D) 1
        ≤ (1 / 2) * ‖Q.leadingCoeff‖ * (Real.sin ε) ^ D * rmin ^ D := by
          gcongr; exact min_le_left _ _
      _ = (1 / 2) * (‖Q.leadingCoeff‖ * (Real.sin ε * rmin) ^ D) := by rw [mul_pow]; ring
      _ ≤ (1 / 2) * (‖Q.leadingCoeff‖ * (Q.roots.map fun ζ ↦ ‖ξ - ζ‖).prod) := by gcongr
  have h2 : c₀ * ‖ξ‖ ^ D ≤ (1 / 2) * ‖Q.eval ξ‖ := by
    rw [hfactor]; dsimp only [c₀]
    calc (1 / 2) * ‖Q.leadingCoeff‖ * (Real.sin ε) ^ D * min (rmin ^ D) 1 * ‖ξ‖ ^ D
        ≤ (1 / 2) * ‖Q.leadingCoeff‖ * (Real.sin ε) ^ D * 1 * ‖ξ‖ ^ D := by
          gcongr; exact min_le_right _ _
      _ = (1 / 2) * (‖Q.leadingCoeff‖ * (Real.sin ε * ‖ξ‖) ^ D) := by rw [mul_pow]; ring
      _ ≤ (1 / 2) * (‖Q.leadingCoeff‖ * (Q.roots.map fun ζ ↦ ‖ξ - ζ‖).prod) := by gcongr
  linarith

end CharPolyLowerBound

/-! ### Formal-to-local convergence and functional equation near zero -/

section LocalBorelEq

private lemma natCast_mul_pred (s : ℕ) :
    ((s * (s - 1) : ℕ) : ℝ) = (s : ℝ) * ((s : ℝ) - 1) := by
  cases s with | zero => simp | succ t => simp [Nat.cast_add]

private lemma pureSlope_exp_identity (k ℓ : ℕ+) (hkl : k ≤ ℓ) (j m r : ℕ) :
    ((j * r : ℕ) : ℝ) + ((r : ℝ) * ((r : ℝ) - 1) -
          (((j * (ℓ : ℕ) + m + r : ℕ) : ℝ) * (((j * (ℓ : ℕ) + m + r : ℕ) : ℝ) - 1))) /
          (2 * (k : ℝ)) =
      -(((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ)) * (r : ℝ) -
        (((j * (ℓ : ℕ) + m) * (j * (ℓ : ℕ) + m - 1) : ℕ) : ℝ) / (2 * (k : ℝ)) := by
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
  rw [natCast_mul_pred (j * (ℓ : ℕ) + m)]; push_cast
  rw [Nat.cast_sub (show (k : ℕ) ≤ (ℓ : ℕ) from hkl)]; field_simp [hk]; ring

private lemma exists_uniform_coeff_bound {q : ℝ} (hq : 1 < q)
    (L : ConvergentOp ℂ (realUnit hq)) :
    ∃ C A : ℝ, 1 ≤ C ∧ 1 ≤ A ∧
      ∀ j ≤ L.natDegree, ∀ s : ℕ, ‖PowerSeries.coeff s (L.coeff j : ℂ⟦X⟧)‖ ≤ C * A ^ s := by
  have hex : ∀ j ∈ Finset.range (L.natDegree + 1),
      ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧
        ∀ s : ℕ, ‖PowerSeries.coeff s (L.coeff j : ℂ⟦X⟧)‖ ≤ p.1 * p.2 ^ s := fun j _ ↦ by
    obtain ⟨C, A, hC, hA, hbd⟩ := (L.coeff j).property.exists_bound; exact ⟨⟨C, A⟩, hC, hA, hbd⟩
  choose f hf using hex
  have hne : (Finset.range (L.natDegree + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let g1 : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.range (L.natDegree + 1) then (f j hj).1 else 0
  let g2 : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.range (L.natDegree + 1) then (f j hj).2 else 0
  refine ⟨max 1 ((Finset.range (L.natDegree + 1)).sup' hne g1),
    max 1 ((Finset.range (L.natDegree + 1)).sup' hne g2), le_max_left _ _, le_max_left _ _,
    fun j hj s ↦ ?_⟩
  have hj' : j ∈ Finset.range (L.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  exact ((hf j hj').2.2 s).trans (mul_le_mul
    (le_trans (by simpa only [g1, hj', ↓reduceDIte] using Finset.le_sup' g1 hj') (le_max_right _ _))
    (pow_le_pow_left₀ (hf j hj').2.1.le (le_trans
      (by simpa only [g2, hj', ↓reduceDIte] using Finset.le_sup' g2 hj') (le_max_right _ _)) s)
    (pow_nonneg (hf j hj').2.1.le s) (zero_le_one.trans (le_max_left _ _)))

private lemma coeff_eq_of_apply_convergentOp {q : ℝ} (hq : 1 < q)
    (L : ConvergentOp ℂ (realUnit hq)) (f f₁ : ℂ⟦X⟧)
    (heq : apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩) = (f₁ : ℂ⸨X⸩))
    (n : ℕ) :
    PowerSeries.coeff n f₁ =
      ∑ j ∈ Finset.range (L.natDegree + 1),
        ∑ p ∈ HasAntidiagonal.antidiagonal n,
          PowerSeries.coeff p.1 (L.coeff j : ℂ⟦X⟧) *
            ((q : ℂ) ^ (j * p.2) * PowerSeries.coeff p.2 f) := by
  have hsum_laurent :
      ∑ j ∈ Finset.range (L.natDegree + 1), ((L.coeff j : ℂ⟦X⟧) : ℂ⸨X⸩) *
        TauCeti.LaurentSeries.rescale ((realUnit hq) ^ j) (f : ℂ⸨X⸩) = (f₁ : ℂ⸨X⸩) := by
    rw [← heq, apply_eq_sum_support]
    have hsub : (toLaurentOp ℂ (realUnit hq) L).toFinsupp.support ⊆
        Finset.range (L.natDegree + 1) := fun j hj ↦ by
      rw [Finsupp.mem_support_iff] at hj; rw [Finset.mem_range, Nat.lt_succ_iff]
      by_contra hgt; push Not at hgt
      have hcz : (toLaurentOp ℂ (realUnit hq) L).coeff j = 0 := by
        rw [coeff_toLaurentOp, TauCeti.OreExtension.natDegree_le_iff.mp le_rfl j hgt]; simp
      exact hj (by simpa [TauCeti.OreExtension.coeff_def] using hcz)
    rw [Finset.sum_subset hsub fun j _ hnot ↦ by
      rw [Finsupp.mem_support_iff, not_not] at hnot
      rw [show (toLaurentOp ℂ (realUnit hq) L).coeff j = 0 by
        simpa [TauCeti.OreExtension.coeff_def] using hnot, zero_mul]]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [coeff_toLaurentOp]
  have hps_eq : ∑ j ∈ Finset.range (L.natDegree + 1),
      (L.coeff j : ℂ⟦X⟧) * PowerSeries.rescale ((q : ℂ) ^ j) f = f₁ := by
    have hcoe : ((∑ j ∈ Finset.range (L.natDegree + 1),
        (L.coeff j : ℂ⟦X⟧) * PowerSeries.rescale ((q : ℂ) ^ j) f : ℂ⟦X⟧) : ℂ⸨X⸩) =
        (f₁ : ℂ⸨X⸩) := by
      rw [← PowerSeries.toLaurentAlgHom_apply, map_sum]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hsum_laurent
      rw [map_mul, PowerSeries.toLaurentAlgHom_apply, PowerSeries.toLaurentAlgHom_apply,
        TauCeti.LaurentSeries.rescale_coe]; simp [coe_realUnit]
    ext m; simpa only [HahnSeries.ofPowerSeries_apply_coeff] using
      congrArg (fun g : ℂ⸨X⸩ ↦ HahnSeries.coeff g (m : ℤ)) hcoe
  rw [← hps_eq, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_congr rfl fun p _ ↦ by rw [PowerSeries.coeff_rescale, ← pow_mul]

private noncomputable def qShift (q : ℝ) (k ℓ : ℕ+) (j m : ℕ) : ℝ :=
  q ^ (-(((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ)))

private noncomputable def qQuad (q : ℝ) (k : ℕ+) (s : ℕ) : ℝ :=
  q ^ (-(((s * (s - 1) : ℕ) : ℝ) / (2 * (k : ℝ))))

private noncomputable def borelWeight (q : ℝ) (k ℓ : ℕ+) (j s r : ℕ) : ℝ :=
  q ^ (-(((j * ((ℓ : ℕ) - (k : ℕ)) + (s - j * (ℓ : ℕ)) : ℕ) : ℝ) / (k : ℝ)) * (r : ℝ) -
    (((s * (s - 1) : ℕ) : ℝ) / (2 * (k : ℝ))))

private lemma qShift_pos {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (j m : ℕ) : 0 < qShift q k ℓ j m :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hq) _

private lemma qShift_le_one {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (j m : ℕ) : qShift q k ℓ j m ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr (by positivity))

private lemma qQuad_pos {q : ℝ} (hq : 1 < q) (k : ℕ+) (s : ℕ) : 0 < qQuad q k s :=
  Real.rpow_pos_of_pos (zero_lt_one.trans hq) _

private lemma qQuad_le_one {q : ℝ} (hq : 1 < q) (k : ℕ+) (s : ℕ) : qQuad q k s ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr (by positivity))

private lemma borelWeight_pos {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (j s r : ℕ) :
    0 < borelWeight q k ℓ j s r := Real.rpow_pos_of_pos (zero_lt_one.trans hq) _

private lemma borelWeight_le_one {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (j s r : ℕ) :
    borelWeight q k ℓ j s r ≤ 1 := by
  refine Real.rpow_le_one_of_one_le_of_nonpos hq.le ?_
  have h1 : 0 ≤ (((j * ((ℓ : ℕ) - (k : ℕ)) + (s - j * (ℓ : ℕ)) : ℕ) : ℝ) / (k : ℝ)) * (r : ℝ) :=
    by positivity
  linarith [show 0 ≤ (((s * (s - 1) : ℕ) : ℝ) / (2 * (k : ℝ))) by positivity]

private lemma pureSlopeBorelTerm_eq {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k ≤ ℓ)
    (L : ConvergentOp ℂ (realUnit hq)) (G : ℂ → ℂ) (j m : ℕ) (ξ : ℂ) :
    pureSlopeBorelTerm hq k ℓ L G j m ξ =
      PowerSeries.coeff (j * (ℓ : ℕ) + m) (L.coeff j : ℂ⟦X⟧) *
        (qQuad q k (j * (ℓ : ℕ) + m) : ℂ) * ξ ^ (j * (ℓ : ℕ) + m) *
        G ((qShift q k ℓ j m : ℂ) * ξ) := by
  rw [pureSlopeBorelTerm_def, qQuad, qShift, neg_div]
  have hcast : ((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) =
      (j : ℝ) * ((ℓ : ℝ) - (k : ℝ)) + (m : ℝ) := by
    push_cast
    rw [Nat.cast_sub (show (k : ℕ) ≤ (ℓ : ℕ) from hkl)]
  rw [hcast]

private lemma coeff_qBorel_recurrence {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k ≤ ℓ)
    (L : ConvergentOp ℂ (realUnit hq))
    (hvan : ∀ j n, n < j * (ℓ : ℕ) → PowerSeries.coeff n (L.coeff j : ℂ⟦X⟧) = 0)
    (f f₁ : ℂ⟦X⟧)
    (heq : apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩) = (f₁ : ℂ⸨X⸩))
    (n : ℕ) :
    PowerSeries.coeff n (qBorelTransformReal q (k : ℝ)⁻¹ f₁) =
      ∑ j ∈ Finset.range (L.natDegree + 1), ∑ p ∈ HasAntidiagonal.antidiagonal n,
        if j * (ℓ : ℕ) ≤ p.1 then
          PowerSeries.coeff p.1 (L.coeff j : ℂ⟦X⟧) * (borelWeight q k ℓ j p.1 p.2 : ℂ) *
            PowerSeries.coeff p.2 (qBorelTransformReal q (k : ℝ)⁻¹ f)
        else 0 := by
  have hq_pos : 0 < q := zero_lt_one.trans hq
  rw [coeff_qBorelTransformReal, coeff_eq_of_apply_convergentOp hq L f f₁ heq n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
  split_ifs with hge
  · rw [coeff_qBorelTransformReal, borelWeight]
    set m : ℕ := p.1 - j * (ℓ : ℕ)
    have hp1 : p.1 = j * (ℓ : ℕ) + m := (Nat.add_sub_of_le hge).symm
    have hn : n = j * (ℓ : ℕ) + m + p.2 := by omega
    have hexp := pureSlope_exp_identity k ℓ hkl j m p.2
    have hcombine : ((q ^ ((j * p.2 : ℕ) : ℝ) : ℝ) : ℂ) *
        ((q ^ (-(k : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) - 1) / 2)) : ℝ) : ℂ) =
        ((q ^ (-(((j * ((ℓ : ℕ) - (k : ℕ)) + m : ℕ) : ℝ) / (k : ℝ)) * (p.2 : ℝ) -
            (((p.1 * (p.1 - 1) : ℕ) : ℝ) / (2 * (k : ℝ)))) : ℝ) : ℂ) *
          ((q ^ (-(k : ℝ)⁻¹ * ((p.2 : ℝ) * ((p.2 : ℝ) - 1) / 2)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.rpow_add hq_pos,
        ← Real.rpow_add hq_pos]; congr 2; rw [hp1, hn]
      have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.pos.ne'
      have hleft : ((j * p.2 : ℕ) : ℝ) + -(k : ℝ)⁻¹ *
            ((((j * (ℓ : ℕ) + m + p.2 : ℕ) : ℝ) *
              (((j * (ℓ : ℕ) + m + p.2 : ℕ) : ℝ) - 1)) / 2) -
          -(k : ℝ)⁻¹ * ((p.2 : ℝ) * ((p.2 : ℝ) - 1) / 2) = ((j * p.2 : ℕ) : ℝ) +
            ((p.2 : ℝ) * ((p.2 : ℝ) - 1) - (((j * (ℓ : ℕ) + m + p.2 : ℕ) : ℝ) *
              (((j * (ℓ : ℕ) + m + p.2 : ℕ) : ℝ) - 1))) / (2 * (k : ℝ)) := by
        field_simp [hk]; ring
      linarith
    rw [show ((q : ℂ) ^ (j * p.2)) = ((q ^ ((j * p.2 : ℕ) : ℝ) : ℝ) : ℂ) by
      rw [Real.rpow_natCast, Complex.ofReal_pow]]
    linear_combination
      PowerSeries.coeff p.1 (L.coeff j : ℂ⟦X⟧) * PowerSeries.coeff p.2 f * hcombine
  · rw [hvan j p.1 (Nat.lt_of_not_ge hge), zero_mul, zero_mul]

private lemma sum_geom_half_le_two (n : ℕ) :
    ∑ s ∈ Finset.range n, ((1 / 2 : ℝ) ^ s) ≤ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have : ∑ s ∈ Finset.range (m + 1), (1 / 2 : ℝ) ^ s =
        1 + (1 / 2 : ℝ) * ∑ s ∈ Finset.range m, (1 / 2 : ℝ) ^ s := by
      rw [Finset.sum_range_succ', Finset.mul_sum]; simp only [pow_zero, pow_succ']; ring
    linarith

private lemma sum_antidiag_fst {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ∑ p ∈ HasAntidiagonal.antidiagonal n, f p.1 = ∑ s ∈ Finset.range (n + 1), f s := by
  refine Finset.sum_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by rw [HasAntidiagonal.mem_antidiagonal] at hp; rw [Finset.mem_range]; omega)
    (fun a ha b hb h ↦ by
      rw [HasAntidiagonal.mem_antidiagonal] at ha hb; exact Prod.ext h (by omega))
    (fun s hs ↦ by
      rw [Finset.mem_range] at hs
      exact ⟨(s, n - s), HasAntidiagonal.mem_antidiagonal.mpr (by omega), rfl⟩)
    (fun _ _ ↦ rfl)

/-- If $L$ is a pure-slope convergent $q$-difference operator of slope $\ell$ with constant term
$L_0 = 1$, and $L(f) = f_1$ where $\hat{\mathcal{B}}_{q; k^{-1}}(f_1)$ converges ($k \le \ell$),
then $\hat{\mathcal{B}}_{q; k^{-1}}(f)$ also converges. -/
theorem isConvergent_qBorelTransformReal_of_pureSlope
    {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k ≤ ℓ)
    (L : ConvergentOp ℂ (realUnit hq))
    (h0 : L.coeff 0 = 1)
    (hvan : ∀ j n, n < j * (ℓ : ℕ) → PowerSeries.coeff n (L.coeff j : ℂ⟦X⟧) = 0)
    (f f₁ : ℂ⟦X⟧)
    (heq : apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩) = (f₁ : ℂ⸨X⸩))
    (hf₁ : (qBorelTransformReal q (k : ℝ)⁻¹ f₁).IsConvergent) :
    (qBorelTransformReal q (k : ℝ)⁻¹ f).IsConvergent := by
  obtain ⟨CL, AL, hCL1, hAL1, hLbd⟩ := exists_uniform_coeff_bound hq L
  obtain ⟨C₁, A₁, hC₁0, hA₁0, hf₁bd⟩ := hf₁.exists_bound
  let d : ℕ := L.natDegree; let M : ℝ := max C₁ 1
  let R : ℝ := max A₁ (max (2 * AL) (4 * (d : ℝ) * CL * AL + 1))
  have hM1 : 1 ≤ M := le_max_right _ _
  have hR_ge_2AL : 2 * AL ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_ge_dom : 4 * (d : ℝ) * CL * AL + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le (by positivity) hR_ge_2AL
  let b : ℕ → ℂ := fun n ↦ PowerSeries.coeff n (qBorelTransformReal q (k : ℝ)⁻¹ f)
  let c : ℕ → ℂ := fun n ↦ PowerSeries.coeff n (qBorelTransformReal q (k : ℝ)⁻¹ f₁)
  let term : ℕ → ℕ × ℕ → ℂ := fun j p ↦ if j * (ℓ : ℕ) ≤ p.1 then
    PowerSeries.coeff p.1 (L.coeff j : ℂ⟦X⟧) * (borelWeight q k ℓ j p.1 p.2 : ℂ) * b p.2 else 0
  have hbound : ∀ n : ℕ, ‖b n‖ ≤ 2 * M * R ^ n := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hrec : c n = ∑ j ∈ Finset.range (d + 1),
          ∑ p ∈ HasAntidiagonal.antidiagonal n, term j p :=
        coeff_qBorel_recurrence hq k ℓ hkl L hvan f f₁ heq n
      have hj0 : (∑ p ∈ HasAntidiagonal.antidiagonal n, term 0 p) = b n := by
        rw [Finset.sum_eq_single (0, n)]
        · simp [term, borelWeight, h0]
        · intro p hp hne
          have hp0 : p.1 ≠ 0 := fun h1 ↦ hne (Prod.ext h1 (by
            have := HasAntidiagonal.mem_antidiagonal.mp hp; omega))
          simp [term, h0, PowerSeries.coeff_one, hp0]
        · exact fun hnot ↦ absurd (HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)) hnot
      have hrange : Finset.range (d + 1) = insert 0 (Finset.Ico 1 (d + 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have hbn_eq : b n = c n - ∑ j ∈ Finset.Ico 1 (d + 1),
          ∑ p ∈ HasAntidiagonal.antidiagonal n, term j p := by
        rw [hrange, Finset.sum_insert (by simp), hj0] at hrec; exact eq_sub_of_add_eq hrec.symm
      have hcn_le : ‖c n‖ ≤ M * R ^ n := (hf₁bd n).trans (mul_le_mul (le_max_left C₁ 1)
        (pow_le_pow_left₀ hA₁0.le (le_max_left _ _) n) (pow_nonneg hA₁0.le n) (by positivity))
      have hper_j : ∀ j ∈ Finset.Ico 1 (d + 1),
          ‖∑ p ∈ HasAntidiagonal.antidiagonal n, term j p‖ ≤
            CL * (2 * M * R ^ n) * (2 * (AL / R)) := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
        have hjd : j ≤ L.natDegree := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        let g : ℕ × ℕ → ℝ := fun p ↦ if 1 ≤ p.1 then CL * (2 * M * R ^ n) * (AL / R) ^ p.1 else 0
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := g) fun p hp ↦ ?_).trans ?_)
        · have hp_sum : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
          dsimp only [term, g]; split_ifs with hge h1 h1
          · have hq_le1 : ‖(borelWeight q k ℓ j p.1 p.2 : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_real, Real.norm_of_nonneg (borelWeight_pos hq k ℓ j p.1 p.2).le]
              exact borelWeight_le_one hq k ℓ j p.1 p.2
            have hRp : R ^ p.2 = R ^ n * (R ^ p.1)⁻¹ := by
              rw [← hp_sum, pow_add, mul_comm (R ^ p.1), mul_assoc,
                mul_inv_cancel₀ (pow_pos hR_pos p.1).ne', mul_one]
            rw [norm_mul, norm_mul]
            exact (mul_le_mul (mul_le_mul (hLbd j hjd p.1) hq_le1 (norm_nonneg _) (by positivity))
              (ih p.2 (by omega)) (norm_nonneg _) (by positivity)).trans_eq
              (by rw [hRp, div_pow, div_eq_mul_inv]; ring)
          · have := Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hj1) ℓ.pos; omega
          · simp only [norm_zero]; positivity
          · simp
        · dsimp only [g]
          rw [sum_antidiag_fst n
              (fun s ↦ if 1 ≤ s then CL * (2 * M * R ^ n) * (AL / R) ^ s else 0),
            Finset.sum_range_succ']
          have h0_ite :
              (if (1 : ℕ) ≤ 0 then CL * (2 * M * R ^ n) * (AL / R) ^ 0 else 0) = 0 := by simp
          have hs_ite : ∀ t : ℕ,
              (if 1 ≤ t + 1 then CL * (2 * M * R ^ n) * (AL / R) ^ (t + 1) else 0) =
                CL * (2 * M * R ^ n) * ((AL / R) * (AL / R) ^ t) := fun t ↦ by simp [pow_succ']
          simp_rw [h0_ite, add_zero, hs_ite, ← Finset.mul_sum]
          have hratio : AL / R ≤ 1 / 2 := by rw [div_le_div_iff₀ hR_pos zero_lt_two]; linarith
          have hle2 : ∑ t ∈ Finset.range n, (AL / R) ^ t ≤ 2 :=
            (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (by positivity) hratio t).trans
              (sum_geom_half_le_two n)
          exact mul_le_mul_of_nonneg_left
            (by nlinarith [div_nonneg (zero_le_one.trans hAL1) hR_pos.le]) (by positivity)
      have htail_le : ‖∑ j ∈ Finset.Ico 1 (d + 1),
          ∑ p ∈ HasAntidiagonal.antidiagonal n, term j p‖ ≤ M * R ^ n := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_j).trans ?_)
        rw [Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul]
        have hfac : 4 * (d : ℝ) * CL * AL / R ≤ 1 := by rw [div_le_one hR_pos]; linarith
        rw [show (d : ℝ) * (CL * (2 * M * R ^ n) * (2 * (AL / R))) =
          (4 * (d : ℝ) * CL * AL / R) * (M * R ^ n) by ring]
        exact mul_le_of_le_one_left (by positivity) hfac
      rw [hbn_eq]; exact (norm_sub_le _ _).trans (by linarith)
  let r : ℝ≥0 := ⟨R⁻¹, inv_nonneg.mpr hR_pos.le⟩
  rw [PowerSeries.isConvergent_iff]
  refine lt_of_lt_of_le (ENNReal.coe_pos.mpr (show (0 : ℝ) < R⁻¹ from inv_pos.mpr hR_pos))
    (PowerSeries.le_radius_of_bound (2 * M) (r := r) fun n ↦ ?_)
  exact (mul_le_mul_of_nonneg_right (hbound n) (by positivity)).trans_eq
    (by
      rw [show (r : ℝ) = R⁻¹ from rfl, mul_assoc, ← mul_pow, mul_inv_cancel₀ hR_pos.ne',
        one_pow, mul_one])

/-- On a sufficiently small open disk around $0$, the real-order $q$-Borel transforms of $f$ and
$f_1 = L(f)$ satisfy the pure-slope $q$-Borel functional equation. -/
theorem satisfiesPureSlopeBorelEq_near_zero
    {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+) (hkl : k ≤ ℓ)
    (L : ConvergentOp ℂ (realUnit hq))
    (h0 : L.coeff 0 = 1)
    (hvan : ∀ j n, n < j * (ℓ : ℕ) → PowerSeries.coeff n (L.coeff j : ℂ⟦X⟧) = 0)
    (f f₁ : ℂ⟦X⟧)
    (heq : apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩) = (f₁ : ℂ⸨X⸩))
    (hf₁ : (qBorelTransformReal q (k : ℝ)⁻¹ f₁).IsConvergent) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      (ENNReal.ofReal r₀ : ENNReal) ≤ (qBorelTransformReal q (k : ℝ)⁻¹ f).radius ∧
      (ENNReal.ofReal r₀ : ENNReal) ≤ (qBorelTransformReal q (k : ℝ)⁻¹ f₁).radius ∧
      SatisfiesPureSlopeBorelEq hq k ℓ L
        (fun ξ ↦ (qBorelTransformReal q (k : ℝ)⁻¹ f).evalAt ξ)
        (fun ξ ↦ (qBorelTransformReal q (k : ℝ)⁻¹ f₁).evalAt ξ)
        (Metric.ball 0 r₀) := by
  set g : ℂ⟦X⟧ := qBorelTransformReal q (k : ℝ)⁻¹ f
  set g₁ : ℂ⟦X⟧ := qBorelTransformReal q (k : ℝ)⁻¹ f₁
  have hg : g.IsConvergent :=
    isConvergent_qBorelTransformReal_of_pureSlope hq k ℓ hkl L h0 hvan f f₁ heq hf₁
  obtain ⟨CL, AL, hCL1, hAL1, hLbd⟩ := exists_uniform_coeff_bound hq L
  obtain ⟨Cg, Ag, hCg0, hAg0, hgbd⟩ := hg.exists_bound
  obtain ⟨Cg₁, Ag₁, hCg₁0, hAg₁0, hg₁bd⟩ := hf₁.exists_bound
  obtain ⟨rf, hrf, hrf_res⟩ := (PowerSeries.isConvergent_iff_exists_isRestricted g).mp hg
  obtain ⟨rf₁, hrf₁, hrf₁_res⟩ := (PowerSeries.isConvergent_iff_exists_isRestricted g₁).mp hf₁
  let r₀ : ℝ := min (min rf rf₁) (min ((2 * AL)⁻¹) (min ((2 * Ag)⁻¹) ((2 * Ag₁)⁻¹)))
  have hr₀_pos : 0 < r₀ := by
    refine lt_min (lt_min hrf hrf₁) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  have hmul_half : ∀ {a : ℝ}, 0 < a → r₀ ≤ (2 * a)⁻¹ → a * r₀ ≤ 1 / 2 := fun {a} ha hle ↦
    (mul_le_mul_of_nonneg_left hle ha.le).trans_eq (by field_simp [ha.ne'])
  have hr₀_AL := hmul_half (zero_lt_one.trans_le hAL1) ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_Ag :=
    hmul_half hAg0 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr₀_Ag₁ := hmul_half hAg₁0
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrad_g : ENNReal.ofReal r₀ ≤ g.radius := le_trans (by
    rw [Real.eNorm_eq_ofReal hrf.le]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_left _ _)))
    (PowerSeries.le_radius_of_isRestricted hrf_res)
  have hrad_g₁ : ENNReal.ofReal r₀ ≤ g₁.radius := le_trans (by
    rw [Real.eNorm_eq_ofReal hrf₁.le]
    exact ENNReal.ofReal_le_ofReal ((min_le_left _ _).trans (min_le_right _ _)))
    (PowerSeries.le_radius_of_isRestricted hrf₁_res)
  refine ⟨r₀, hr₀_pos, hrad_g, hrad_g₁, ?_⟩
  rw [satisfiesPureSlopeBorelEq_def]; intro ξ hξ
  have hξ_lt : ‖ξ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
  have hq_pos : 0 < q := zero_lt_one.trans hq
  let F : ℕ → ℕ × ℕ → ℂ := fun j p ↦
    PowerSeries.coeff (j * (ℓ : ℕ) + p.1) (L.coeff j : ℂ⟦X⟧) *
      (qQuad q k (j * (ℓ : ℕ) + p.1) : ℂ) * ξ ^ (j * (ℓ : ℕ) + p.1) *
      (PowerSeries.coeff p.2 g * ((qShift q k ℓ j p.1 : ℂ) * ξ) ^ p.2)
  have hhalf : Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hF_summable : ∀ j ∈ Finset.range (L.natDegree + 1), Summable (F j) := fun j hj ↦ by
    have hjd : j ≤ L.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdom : Summable fun p : ℕ × ℕ ↦
        (CL * Cg * (AL * r₀) ^ (j * (ℓ : ℕ))) * (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 := by
      simpa only [mul_assoc] using (hhalf.mul_of_nonneg hhalf (fun _ ↦ by positivity)
        (fun _ ↦ by positivity)).mul_left (CL * Cg * (AL * r₀) ^ (j * (ℓ : ℕ)))
    refine Summable.of_norm_bounded hdom fun p ↦ ?_; dsimp only [F]
    have hq1 : ‖(qQuad q k (j * (ℓ : ℕ) + p.1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (qQuad_pos hq k _).le]; exact qQuad_le_one hq k _
    have hq2 : ‖(qShift q k ℓ j p.1 : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (qShift_pos hq k ℓ j p.1).le]
      exact qShift_le_one hq k ℓ j p.1
    have hsc : ‖(qShift q k ℓ j p.1 : ℂ) * ξ‖ ≤ r₀ := by
      rw [norm_mul]
      exact (mul_le_mul hq2 hξ_lt.le (norm_nonneg _) zero_le_one).trans (one_mul _).le
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow]
    have h1 := hLbd j hjd (j * (ℓ : ℕ) + p.1); have h2 := hgbd p.2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) hξ_lt.le (j * (ℓ : ℕ) + p.1)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) hsc p.2
    have hALp := pow_le_pow_left₀ (by positivity) hr₀_AL p.1
    have hAgp := pow_le_pow_left₀ (by positivity) hr₀_Ag p.2
    calc ‖PowerSeries.coeff (j * (ℓ : ℕ) + p.1) (L.coeff j : ℂ⟦X⟧)‖ *
          ‖(qQuad q k (j * (ℓ : ℕ) + p.1) : ℂ)‖ * ‖ξ‖ ^ (j * (ℓ : ℕ) + p.1) *
          (‖PowerSeries.coeff p.2 g‖ * ‖(qShift q k ℓ j p.1 : ℂ) * ξ‖ ^ p.2)
        ≤ (CL * AL ^ (j * (ℓ : ℕ) + p.1)) * 1 * r₀ ^ (j * (ℓ : ℕ) + p.1) *
            (Cg * Ag ^ p.2 * r₀ ^ p.2) := by gcongr
      _ = (CL * Cg * (AL * r₀) ^ (j * (ℓ : ℕ))) * (AL * r₀) ^ p.1 * (Ag * r₀) ^ p.2 := by
            rw [pow_add, pow_add, mul_pow, mul_pow, mul_pow]; ring
      _ ≤ (CL * Cg * (AL * r₀) ^ (j * (ℓ : ℕ))) * (1 / 2 : ℝ) ^ p.1 * (1 / 2 : ℝ) ^ p.2 := by
            gcongr
  let termJ : ℕ → ℕ → ℂ := fun j n ↦ (∑ p ∈ HasAntidiagonal.antidiagonal n,
    if j * (ℓ : ℕ) ≤ p.1 then PowerSeries.coeff p.1 (L.coeff j : ℂ⟦X⟧) *
      (borelWeight q k ℓ j p.1 p.2 : ℂ) * PowerSeries.coeff p.2 g else 0) * ξ ^ n
  have hstep_j : ∀ j ∈ Finset.range (L.natDegree + 1),
      HasSum (termJ j) (∑' m : ℕ, pureSlopeBorelTerm hq k ℓ L (fun w ↦ g.evalAt w) j m ξ) :=
    fun j hj ↦ by
    have hsumF := hF_summable j hj
    have htsum_m : ∀ m : ℕ,
        pureSlopeBorelTerm hq k ℓ L (fun w ↦ g.evalAt w) j m ξ = ∑' r : ℕ, F j (m, r) :=
      fun m ↦ by
      rw [pureSlopeBorelTerm_eq hq k ℓ hkl, PowerSeries.evalAt_def]
      simpa only [smul_eq_mul] using (tsum_mul_left (a :=
        PowerSeries.coeff (j * (ℓ : ℕ) + m) (L.coeff j : ℂ⟦X⟧) *
          (qQuad q k (j * (ℓ : ℕ) + m) : ℂ) * ξ ^ (j * (ℓ : ℕ) + m))).symm
    simp_rw [htsum_m]
    rw [← hsumF.tsum_prod' (fun m ↦ hsumF.comp_injective (Prod.mk_right_injective m))]
    refine (hsumF.hasSum.tsum_fiberwise (fun p : ℕ × ℕ ↦ j * (ℓ : ℕ) + p.1 + p.2)).congr_fun
      fun n ↦ ?_
    have hfin : Finite ↑((fun p : ℕ × ℕ ↦ j * (ℓ : ℕ) + p.1 + p.2) ⁻¹' {n}) :=
      Finite.of_injective (fun p : ↑((fun p : ℕ × ℕ ↦ j * (ℓ : ℕ) + p.1 + p.2) ⁻¹' {n}) ↦
        (⟨p.val.1, by have h := Set.mem_singleton_iff.mp p.property; dsimp at h; omega⟩,
         ⟨p.val.2, by have h := Set.mem_singleton_iff.mp p.property; dsimp at h; omega⟩) :
          _ → Fin (n + 1) × Fin (n + 1)) fun a b hab ↦ by
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hab; exact Subtype.ext (Prod.ext hab.1 hab.2)
    let _ : Fintype ↑((fun p : ℕ × ℕ ↦ j * (ℓ : ℕ) + p.1 + p.2) ⁻¹' {n}) := Fintype.ofFinite _
    rw [tsum_fintype]; dsimp only [termJ]
    rw [Finset.sum_mul]; simp only [ite_mul, zero_mul]; rw [← Finset.sum_filter]; symm
    refine Finset.sum_bij (fun p _ ↦ (j * (ℓ : ℕ) + p.val.1, p.val.2))
      (fun p _ ↦ by
        rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal]
        exact ⟨Set.mem_singleton_iff.mp p.property, Nat.le_add_right _ _⟩)
      (fun a _ b _ hab ↦ by
        simp only [Prod.mk.injEq] at hab
        exact Subtype.ext (Prod.ext (Nat.add_left_cancel hab.1) hab.2))
      (fun a ha ↦ by
        rw [Finset.mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
        exact ⟨⟨(a.1 - j * (ℓ : ℕ), a.2), Set.mem_singleton_iff.mpr (by dsimp; omega)⟩,
          Finset.mem_univ _, Prod.ext (Nat.add_sub_of_le ha.2) rfl⟩)
      (fun p _ ↦ by
        have hp : j * (ℓ : ℕ) + p.val.1 + p.val.2 = n := Set.mem_singleton_iff.mp p.property
        have hpow_ξ : ξ ^ (j * (ℓ : ℕ) + p.val.1) * ξ ^ p.val.2 = ξ ^ n := by rw [← pow_add, hp]
        have hpow_q :
            (qQuad q k (j * (ℓ : ℕ) + p.val.1) : ℂ) * (qShift q k ℓ j p.val.1 : ℂ) ^ p.val.2 =
              (borelWeight q k ℓ j (j * (ℓ : ℕ) + p.val.1) p.val.2 : ℂ) := by
          rw [qQuad, qShift, borelWeight, Nat.add_sub_cancel_left, ← Complex.ofReal_pow,
            ← Real.rpow_mul_natCast hq_pos.le, ← Complex.ofReal_mul, ← Real.rpow_add hq_pos]
          congr 2; ring
        dsimp only [F]; rw [mul_pow, ← hpow_q, ← hpow_ξ]; ring)
  have hsum_all := hasSum_sum hstep_j
  have hsum_g₁ : HasSum (fun n : ℕ ↦ PowerSeries.coeff n g₁ * ξ ^ n) (g₁.evalAt ξ) := by
    have hsumm₁ : Summable fun n : ℕ ↦ PowerSeries.coeff n g₁ * ξ ^ n :=
      Summable.of_norm_bounded (hhalf.mul_left Cg₁) fun n ↦ by
        rw [norm_mul, norm_pow]
        exact ((mul_le_mul (hg₁bd n) (pow_le_pow_left₀ (norm_nonneg _) hξ_lt.le n) (by positivity)
          (by positivity)).trans_eq (by rw [mul_assoc, ← mul_pow])).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hr₀_Ag₁ n) hCg₁0)
    rw [PowerSeries.evalAt_def]; simpa only [smul_eq_mul] using hsumm₁.hasSum
  have hfun_eq : (fun n : ℕ ↦ ∑ j ∈ Finset.range (L.natDegree + 1), termJ j n) =
      fun n : ℕ ↦ PowerSeries.coeff n g₁ * ξ ^ n := by
    ext n; dsimp only [termJ]
    rw [← Finset.sum_mul, ← coeff_qBorel_recurrence hq k ℓ hkl L hvan f f₁ heq n]
  rw [hfun_eq] at hsum_all; exact hsum_all.unique hsum_g₁

end LocalBorelEq

end QDifference
