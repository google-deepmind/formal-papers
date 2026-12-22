module

public import PaperLib.Analysis.Calculus.Nonstandard.Defs
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.Semigroup

/-!
# Ultrafilter Hyperreals, Idempotent Ultrafilters, and Entire Real Functions: Main Theorems

Main structural theorems for ultrafilter-based nonstandard real extensions
`Filter.Germ.HyperrealOn`, idempotent ultrafilters on `(ℝ, +)` and `(ℕ+, +)` (including
Bergelson's circle-group accumulation property), and entire real-analytic functions `Real.IsEntire`.

## Main declarations

- `Filter.Germ.isFinite_iff_exists_nat_abs_le`, `Filter.Germ.isFinite_iff_exists_real_abs_le`,
  `Filter.Germ.isInfinitesimal_iff_forall_pos_lt`, `Filter.Germ.isInfinitesimal_sub_stdPart`,
  `Filter.Germ.stdPart_eq_iff`: Archimedean characterization of finite and infinitesimal germs and
  standard part approximation.
- `Filter.Germ.isFinite_add`, `Filter.Germ.isFinite_neg`, `Filter.Germ.isFinite_sub`,
  `Filter.Germ.isFinite_mul`, `Filter.Germ.isFinite_div_of_not_isInfinitesimal`,
  `Filter.Germ.stdPart_add`, `Filter.Germ.stdPart_neg`, `Filter.Germ.stdPart_sub`,
  `Filter.Germ.stdPart_mul`, `Filter.Germ.stdPart_div`: ring and division laws for finite germs and
  standard parts.
- `Filter.Germ.isFinite_of_tendsto`, `Filter.Germ.stdPart_of_tendsto`,
  `Filter.Germ.isInfinitePos_of_tendsto_atTop`, `Filter.Germ.isInfiniteNeg_of_tendsto_atBot`,
  `Filter.Germ.not_isFinite_of_isInfinitePos`, `Filter.Germ.not_isFinite_of_isInfiniteNeg`,
  `Filter.Germ.isInfinitePos_iff_inv_isInfinitesimal_pos`: filter limit transfer and infinite
  elements in `HyperrealOn p`.
- `Ultrafilter.isFree_of_isRightZeroLimit`, `Ultrafilter.exists_idempotent_isRightZeroLimit`,
  `Ultrafilter.exists_idempotent_pnat`, `Ultrafilter.isFree_of_idempotent_pnat`,
  `Ultrafilter.tendsto_addCircle_of_idempotent_pnat`,
  `Ultrafilter.mem_abs_toIcoMod_lt_of_idempotent_pnat`: existence and circle-accumulation
  properties of idempotent ultrafilters on `ℝ` and `ℕ+`.
- `Real.IsEntire.hasFPowerSeriesOnBall`, `Real.IsEntire.analyticOnNhd`,
  `Real.IsEntire.contDiff`, `Real.IsEntire.eq_of_iteratedDeriv_zero_eq`, `Real.IsEntire.deriv`,
  `Real.IsEntire.comp`, `Real.isEntire_const`, `Real.isEntire_id`, `Real.IsEntire.add`,
  `Real.IsEntire.mul`, `Real.IsEntire.smul`: global power series, smoothness, identity principle,
  and algebraic/differential closure of entire real functions.

## References

* Samuel Allen Alexander, Bryan Dawson, *Hyperreal differentiation with an idempotent
  ultrafilter*, arXiv:2411.14689 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter ArchimedeanClass
open scoped ENNReal NNReal Nat Topology

namespace Filter.Germ

section HyperrealTransfer

/-- A germ `x : HyperrealOn p` is finite if and only if `|x|` is bounded by some natural
number. -/
theorem isFinite_iff_exists_nat_abs_le {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) :
    IsFinite x ↔ ∃ n : ℕ, |x| ≤ ofReal p n := by
  rw [isFinite_def, ← ArchimedeanClass.mk_one, ArchimedeanClass.mk_le_mk]
  simp [nsmul_eq_mul]
  rfl

/-- A germ `x : HyperrealOn p` is finite if and only if `|x|` is bounded by some real number. -/
theorem isFinite_iff_exists_real_abs_le {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) :
    IsFinite x ↔ ∃ r : ℝ, |x| ≤ ofReal p r := by
  rw [isFinite_iff_exists_nat_abs_le]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, hn⟩
  · rintro ⟨r, hr⟩
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨n, hr.trans ((ofReal_le_iff p r n).mpr hn)⟩

/-- A germ `x : HyperrealOn p` is infinitesimal if and only if `|x|` is strictly smaller than
every positive real number. -/
theorem isInfinitesimal_iff_forall_pos_lt {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) :
    IsInfinitesimal x ↔ ∀ ε : ℝ, 0 < ε → |x| < ofReal p ε := by
  constructor
  · intro hx ε hε
    rw [isInfinitesimal_def, ← ArchimedeanClass.mk_abs] at hx
    exact ArchimedeanClass.lt_of_pos_of_archimedean (coeOrderRingHom p) hx hε
  · intro h
    rw [isInfinitesimal_def, ← ArchimedeanClass.mk_one, ArchimedeanClass.mk_lt_mk]
    intro n
    simp only [abs_one, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hlt := h ((n + 1 : ℝ)⁻¹) (by positivity)
      have hn_pos : (0 : HyperrealOn p) < (n : HyperrealOn p) := by exact_mod_cast hn
      refine (mul_lt_mul_of_pos_left hlt hn_pos).trans_le ?_
      have hcast :
          (n : HyperrealOn p) * ofReal p ((n + 1 : ℝ)⁻¹) =
            ofReal p ((n : ℝ) * (n + 1 : ℝ)⁻¹) :=
        rfl
      rw [hcast, ← ofReal_one, ofReal_le_iff, mul_inv_le_iff₀ (by positivity), one_mul]
      linarith

/-- Every finite germ `x : HyperrealOn p` differs from its standard part by an infinitesimal. -/
theorem isInfinitesimal_sub_stdPart {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    (hx : IsFinite x) : IsInfinitesimal (x - ofReal p (stdPart x)) :=
  ArchimedeanClass.mk_sub_stdPart_pos (coeOrderRingHom p) hx

/-- For a finite germ `x : HyperrealOn p`, `stdPart x = r` if and only if `x - ofReal p r` is
infinitesimal. -/
theorem stdPart_eq_iff {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    (hx : IsFinite x) (r : ℝ) : stdPart x = r ↔ IsInfinitesimal (x - ofReal p r) :=
  (ArchimedeanClass.mk_sub_pos_iff (coeOrderRingHom p) hx).symm

/-- The sum of two finite germs in `HyperrealOn p` is finite. -/
theorem isFinite_add {α : Type*} {p : Ultrafilter α} {x y : HyperrealOn p}
    (hx : IsFinite x) (hy : IsFinite y) : IsFinite (x + y) :=
  (le_min hx hy).trans (ArchimedeanClass.min_le_mk_add x y)

/-- The negation of a finite germ in `HyperrealOn p` is finite. -/
theorem isFinite_neg {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    (hx : IsFinite x) : IsFinite (-x) := by
  simpa [isFinite_def] using hx

/-- The difference of two finite germs in `HyperrealOn p` is finite. -/
theorem isFinite_sub {α : Type*} {p : Ultrafilter α} {x y : HyperrealOn p}
    (hx : IsFinite x) (hy : IsFinite y) : IsFinite (x - y) :=
  (le_min hx hy).trans (ArchimedeanClass.min_le_mk_sub x y)

/-- The product of two finite germs in `HyperrealOn p` is finite. -/
theorem isFinite_mul {α : Type*} {p : Ultrafilter α} {x y : HyperrealOn p}
    (hx : IsFinite x) (hy : IsFinite y) : IsFinite (x * y) := by
  simpa [isFinite_def] using add_nonneg hx hy

private lemma mk_neg_nonneg_of_not_isInfinitesimal {α : Type*} {p : Ultrafilter α}
    {y : HyperrealOn p} (hy : ¬ IsInfinitesimal y) :
    0 ≤ -ArchimedeanClass.mk y := by
  have hle : ArchimedeanClass.mk y ≤ 0 := le_of_not_gt hy
  have hne : ArchimedeanClass.mk y ≠ ⊤ :=
    (hle.trans_lt (lt_top_iff_ne_top.mpr ArchimedeanClass.zero_ne_top)).ne
  have hle' := add_le_add_left hle (-ArchimedeanClass.mk y)
  rwa [LinearOrderedAddCommGroupWithTop.add_neg_cancel_of_ne_top hne, zero_add] at hle'

/-- The quotient `x / y` of a finite germ `x` by a non-infinitesimal germ `y` is finite. -/
theorem isFinite_div_of_not_isInfinitesimal {α : Type*} {p : Ultrafilter α}
    {x y : HyperrealOn p} (hx : IsFinite x) (hy : ¬ IsInfinitesimal y) :
    IsFinite (x / y) := by
  rw [isFinite_def, ArchimedeanClass.mk_div, sub_eq_add_neg]
  exact add_nonneg hx (mk_neg_nonneg_of_not_isInfinitesimal hy)

/-- `stdPart` commutes with addition on finite germs. -/
theorem stdPart_add {α : Type*} {p : Ultrafilter α} {x y : HyperrealOn p}
    (hx : IsFinite x) (hy : IsFinite y) : stdPart (x + y) = stdPart x + stdPart y :=
  ArchimedeanClass.stdPart_add hx hy

/-- `stdPart` commutes with negation on all germs. -/
@[simp]
theorem stdPart_neg {α : Type*} {p : Ultrafilter α} (x : HyperrealOn p) :
    stdPart (-x) = -stdPart x :=
  ArchimedeanClass.stdPart_neg x

/-- `stdPart` commutes with subtraction on finite germs. -/
theorem stdPart_sub {α : Type*} {p : Ultrafilter α} {x y : HyperrealOn p}
    (hx : IsFinite x) (hy : IsFinite y) : stdPart (x - y) = stdPart x - stdPart y :=
  ArchimedeanClass.stdPart_sub hx hy

/-- `stdPart` commutes with multiplication on finite germs. -/
theorem stdPart_mul {α : Type*} {p : Ultrafilter α} {x y : HyperrealOn p}
    (hx : IsFinite x) (hy : IsFinite y) : stdPart (x * y) = stdPart x * stdPart y :=
  ArchimedeanClass.stdPart_mul hx hy

/-- `stdPart` commutes with division when the numerator is finite and the denominator is not
infinitesimal. -/
theorem stdPart_div {α : Type*} {p : Ultrafilter α} {x y : HyperrealOn p}
    (hx : IsFinite x) (hy : ¬ IsInfinitesimal y) :
    stdPart (x / y) = stdPart x / stdPart y :=
  ArchimedeanClass.stdPart_div hx (mk_neg_nonneg_of_not_isInfinitesimal hy)

/-- Filter convergence of `HyperrealOn.ofFun p f` to `lb` coincides with `Filter.Tendsto f p lb`.
-/
@[simp]
theorem tendsto_ofFun {α : Type*} {p : Ultrafilter α} {f : α → ℝ} {lb : Filter ℝ} :
    (HyperrealOn.ofFun p f).Tendsto lb ↔ Filter.Tendsto f p lb :=
  Iff.rfl

private lemma ofReal_le_of_tendsto {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    {r s : ℝ} (hx : x.Tendsto (𝓝 r)) (hs : s < r) : ofReal p s ≤ x := by
  rcases Quotient.exists_rep x with ⟨f, rfl⟩
  change Filter.Tendsto f p (𝓝 r) at hx
  exact (ofFun_le_iff p (fun _ ↦ s) f).mpr ((hx.eventually (Ioi_mem_nhds hs)).mono fun _ h ↦ h.le)

private lemma le_ofReal_of_tendsto {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    {r s : ℝ} (hx : x.Tendsto (𝓝 r)) (hs : r < s) : x ≤ ofReal p s := by
  rcases Quotient.exists_rep x with ⟨f, rfl⟩
  change Filter.Tendsto f p (𝓝 r) at hx
  exact (ofFun_le_iff p f (fun _ ↦ s)).mpr ((hx.eventually (Iio_mem_nhds hs)).mono fun _ h ↦ h.le)

/-- A germ `x : HyperrealOn p` converging to a real limit `r` along `p` is finite. -/
theorem isFinite_of_tendsto {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p} {r : ℝ}
    (hx : x.Tendsto (𝓝 r)) : IsFinite x :=
  ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean (coeOrderRingHom p)
    (ofReal_le_of_tendsto hx (sub_one_lt r)) (le_ofReal_of_tendsto hx (lt_add_one r))

/-- The standard part of a germ `x : HyperrealOn p` converging to `r` along `p` equals `r`. -/
theorem stdPart_of_tendsto {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p} {r : ℝ}
    (hx : x.Tendsto (𝓝 r)) : stdPart x = r :=
  ArchimedeanClass.stdPart_eq (coeOrderRingHom p)
    (fun _ hs ↦ ofReal_le_of_tendsto hx hs) (fun _ hs ↦ le_ofReal_of_tendsto hx hs)

/-- A germ `x : HyperrealOn p` tending to `+∞` along `p` is positive infinite. -/
theorem isInfinitePos_of_tendsto_atTop {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    (hx : x.Tendsto atTop) : IsInfinitePos x := by
  rcases Quotient.exists_rep x with ⟨f, rfl⟩
  change Filter.Tendsto f p atTop at hx
  intro r
  exact (ofFun_lt_iff p (fun _ ↦ r) f).mpr (hx.eventually (Ioi_mem_atTop r))

/-- A germ `x : HyperrealOn p` tending to `-∞` along `p` is negative infinite. -/
theorem isInfiniteNeg_of_tendsto_atBot {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    (hx : x.Tendsto atBot) : IsInfiniteNeg x := by
  rcases Quotient.exists_rep x with ⟨f, rfl⟩
  change Filter.Tendsto f p atBot at hx
  intro r
  exact (ofFun_lt_iff p f (fun _ ↦ r)).mpr (hx.eventually (Iio_mem_atBot r))

/-- A positive infinite germ in `HyperrealOn p` is not finite. -/
theorem not_isFinite_of_isInfinitePos {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    (hx : IsInfinitePos x) : ¬ IsFinite x := by
  rw [isFinite_iff_exists_real_abs_le]
  rintro ⟨r, hr⟩
  exact (hx r).not_ge ((le_abs_self x).trans hr)

/-- A negative infinite germ in `HyperrealOn p` is not finite. -/
theorem not_isFinite_of_isInfiniteNeg {α : Type*} {p : Ultrafilter α} {x : HyperrealOn p}
    (hx : IsInfiniteNeg x) : ¬ IsFinite x := by
  rw [isFinite_iff_exists_real_abs_le]
  rintro ⟨r, hr⟩
  have hneg : ofReal p (-r) ≤ x := by
    rw [ofReal_neg, neg_le]
    exact (neg_le_abs x).trans hr
  exact (hx (-r)).not_ge hneg

/-- A germ `x : HyperrealOn p` is positive infinite if and only if `x⁻¹` is a positive
infinitesimal. -/
theorem isInfinitePos_iff_inv_isInfinitesimal_pos {α : Type*} {p : Ultrafilter α}
    (x : HyperrealOn p) : IsInfinitePos x ↔ IsInfinitesimal x⁻¹ ∧ 0 < x⁻¹ := by
  rw [isInfinitesimal_iff_forall_pos_lt]
  constructor
  · intro hx
    have hx0 : 0 < x := hx 0
    have hinv0 : 0 < x⁻¹ := inv_pos.mpr hx0
    refine ⟨fun ε hε ↦ ?_, hinv0⟩
    rw [abs_of_pos hinv0]
    have hlt := hx ε⁻¹
    have hinv_eq : ofReal p ε⁻¹ = (ofReal p ε)⁻¹ := by
      rw [inv_eq_one_div, ofReal_div, ofReal_one, one_div]
    rw [hinv_eq] at hlt
    have hε_pos : (0 : HyperrealOn p) < ofReal p ε := (ofReal_lt_iff p 0 ε).mpr hε
    exact (inv_lt_inv₀ hε_pos hinv0).mp (by simpa using hlt)
  · rintro ⟨hinf, hinv0⟩ r
    have hx0 : 0 < x := inv_pos.mp hinv0
    rcases le_or_gt r 0 with hr | hr
    · exact ((ofReal_le_iff p r 0).mpr hr).trans_lt hx0
    · have hlt := hinf r⁻¹ (inv_pos.mpr hr)
      rw [abs_of_pos hinv0] at hlt
      have hinv_eq : ofReal p r⁻¹ = (ofReal p r)⁻¹ := by
        rw [inv_eq_one_div, ofReal_div, ofReal_one, one_div]
      rw [hinv_eq] at hlt
      have hr_pos : (0 : HyperrealOn p) < ofReal p r := (ofReal_lt_iff p 0 r).mpr hr
      exact (inv_lt_inv₀ hx0 hr_pos).mp hlt

end HyperrealTransfer

end Filter.Germ

namespace Ultrafilter

section IdempotentUltrafilters

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

/-- Every right-zero-limit ultrafilter on `ℝ` is free. -/
theorem isFree_of_isRightZeroLimit {p : Ultrafilter ℝ} (hp : IsRightZeroLimit p) : IsFree p := by
  rw [isFree_iff_singleton_notMem]
  intro a ha
  rcases le_or_gt a 0 with ha0 | ha0
  · have hmem : ({a} ∩ Set.Ioo 0 1 : Set ℝ) ∈ p := Filter.inter_mem ha (hp 1 zero_lt_one)
    have hempty : ({a} ∩ Set.Ioo 0 1 : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioo,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl hx
      linarith
    rw [hempty] at hmem
    exact p.empty_notMem hmem
  · have hmem : ({a} ∩ Set.Ioo 0 a : Set ℝ) ∈ p := Filter.inter_mem ha (hp a ha0)
    have hempty : ({a} ∩ Set.Ioo 0 a : Set ℝ) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_Ioo,
        Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl _ hx2
      exact hx2.false
    rw [hempty] at hmem
    exact p.empty_notMem hmem

/-- There exists an idempotent ultrafilter `p` on `(ℝ, +)` that is a right-zero limit. -/
theorem exists_idempotent_isRightZeroLimit :
    ∃ p : Ultrafilter ℝ, IsRightZeroLimit p ∧ p + p = p := by
  let S : Set (Ultrafilter ℝ) := {p | IsRightZeroLimit p}
  have hS_eq : S = ⋂ ε : {r : ℝ // 0 < r}, {p : Ultrafilter ℝ | Set.Ioo 0 ε.val ∈ p} := by
    ext p
    simp only [S, isRightZeroLimit_def, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_iInter fun ε ↦ ultrafilter_isClosed_basic (Set.Ioo 0 ε.val)
  have hS_nonempty : S.Nonempty := by
    refine ⟨Ultrafilter.of (𝓝[>] (0 : ℝ)), ?_⟩
    rw [Set.mem_ofPred_eq, isRightZeroLimit_iff]
    exact Ultrafilter.of_le (𝓝[>] (0 : ℝ))
  have hS_add : ∀ p ∈ S, ∀ q ∈ S, p + q ∈ S := by
    intro p hp q hq ε hε
    change ∀ᶠ m : ℝ in ↑(p + q), m ∈ Set.Ioo 0 ε
    rw [Ultrafilter.eventually_add]
    filter_upwards [hp (ε / 2) (half_pos hε)] with x hx
    filter_upwards [hq (ε / 2) (half_pos hε)] with y hy
    exact ⟨add_pos hx.1 hy.1, by linarith [hx.2, hy.2]⟩
  exact exists_idempotent_in_compact_add_subsemigroup
    Ultrafilter.continuous_add_left S hS_nonempty hS_closed.isCompact hS_add

/-- There exists an idempotent ultrafilter on `(ℕ+, +)`. -/
theorem exists_idempotent_pnat : ∃ q : Ultrafilter ℕ+, q + q = q :=
  exists_idempotent_of_compact_t2_of_continuous_add_left Ultrafilter.continuous_add_left

/-- Every idempotent ultrafilter on `(ℕ+, +)` is free. -/
theorem isFree_of_idempotent_pnat {q : Ultrafilter ℕ+} (hq : q + q = q) :
    IsFree q := by
  rw [isFree_iff_ne_pure]
  intro a ha
  subst ha
  have hmem :
      ∀ᶠ m : ℕ+ in ↑((pure a : Ultrafilter ℕ+) + pure a), m = a + a := by
    rw [Ultrafilter.eventually_add]
    simp
  rw [hq, Ultrafilter.coe_pure, Filter.eventually_pure] at hmem
  exact (Nat.lt_add_of_pos_right a.pos).ne (congrArg PNat.val hmem)

private theorem tendsto_addCircle_of_idempotent_pnat_aux {q : Ultrafilter ℕ+}
    (hq : q + q = q) (γ : ℝ) [Fact (0 < γ)] :
    Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℝ) : AddCircle γ)) q (𝓝 0) := by
  let ψ : ℕ+ → AddCircle γ := fun n ↦ ((n : ℝ) : AddCircle γ)
  have hψ_add : ∀ m n : ℕ+, ψ (m + n) = ψ m + ψ n := fun m n ↦ by
    simp only [ψ, PNat.add_coe, Nat.cast_add, AddCircle.coe_add]
  obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.ultrafilter_le_nhds (q.map ψ) (by simp)
  change Filter.Tendsto ψ q (𝓝 x₀) at hx₀
  have hadd : Filter.Tendsto ψ (q + q) (𝓝 (x₀ + x₀)) := by
    rw [(nhds_basis_opens (x₀ + x₀)).tendsto_right_iff]
    rintro W ⟨hxW, hW⟩
    have hW_pre : (· + x₀) ⁻¹' W ∈ 𝓝 x₀ :=
      ((continuous_add_const x₀).isOpen_preimage W hW).mem_nhds hxW
    have hm_set : {m : ℕ+ | ψ m + x₀ ∈ W} ∈ q := hx₀ hW_pre
    change ∀ᶠ x : ℕ+ in ↑(q + q), ψ x ∈ W
    rw [Ultrafilter.eventually_add]
    filter_upwards [hm_set] with m hm
    have hW_nhds : W ∈ 𝓝 (ψ m + x₀) := hW.mem_nhds hm
    have htend_m : Filter.Tendsto (fun n : ℕ+ ↦ ψ m + ψ n) q (𝓝 (ψ m + x₀)) :=
      ((continuous_const_add (ψ m)).tendsto x₀).comp hx₀
    filter_upwards [htend_m hW_nhds] with n hn
    simpa [hψ_add m n] using hn
  have hx₀' : Filter.Tendsto ψ q (𝓝 (x₀ + x₀)) := by
    simpa [hq] using hadd
  have hx₀_eq : x₀ = x₀ + x₀ := tendsto_nhds_unique hx₀ hx₀'
  have hx₀_zero : x₀ = 0 := left_eq_add.mp hx₀_eq
  rwa [hx₀_zero] at hx₀

/-- For any idempotent ultrafilter `q` on `(ℕ+, +)` and any period `γ > 0`, the image of `n : ℕ+`
in `AddCircle γ` converges to `0` along `q`. -/
theorem tendsto_addCircle_of_idempotent_pnat {q : Ultrafilter ℕ+}
    (hq : q + q = q) {γ : ℝ} (hγ : 0 < γ) :
    Filter.Tendsto (fun n : ℕ+ ↦ ((n : ℝ) : AddCircle γ)) q (𝓝 0) :=
  @tendsto_addCircle_of_idempotent_pnat_aux q hq γ ⟨hγ⟩

private theorem mem_abs_toIcoMod_lt_of_idempotent_pnat_aux {q : Ultrafilter ℕ+}
    (hq : q + q = q) (γ : ℝ) [hγ : Fact (0 < γ)] {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ+ | |toIcoMod hγ.out (-γ / 2) n| < ε} ∈ q := by
  have htend := tendsto_addCircle_of_idempotent_pnat hq hγ.out
  have hne : (0 : AddCircle γ) ≠ ((-γ / 2 : ℝ) : AddCircle γ) := by
    intro h
    have h0_mem : (0 : ℝ) ∈ Set.Ico (-γ / 2) (-γ / 2 + γ) :=
      ⟨by linarith [hγ.out], by linarith [hγ.out]⟩
    have ha_mem : (-γ / 2 : ℝ) ∈ Set.Ico (-γ / 2) (-γ / 2 + γ) :=
      ⟨le_rfl, by linarith [hγ.out]⟩
    have heq := (AddCircle.coe_eq_coe_iff_of_mem_Ico h0_mem ha_mem).mp h
    linarith [hγ.out]
  have hcont : ContinuousAt (fun z : AddCircle γ ↦ (AddCircle.equivIco γ (-γ / 2) z : ℝ)) 0 :=
    continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco γ (-γ / 2) hne)
  have h0_val : (AddCircle.equivIco γ (-γ / 2) (0 : AddCircle γ) : ℝ) = 0 := by
    have h0_mem : (0 : ℝ) ∈ Set.Ico (-γ / 2) (-γ / 2 + γ) :=
      ⟨by linarith [hγ.out], by linarith [hγ.out]⟩
    change (AddCircle.equivIco γ (-γ / 2) ((0 : ℝ) : AddCircle γ) : ℝ) = 0
    rw [AddCircle.equivIco_coe_eq h0_mem]
  have htend_real :
      Filter.Tendsto (fun n : ℕ+ ↦ (AddCircle.equivIco γ (-γ / 2) ((n : ℝ) : AddCircle γ) : ℝ))
        q (𝓝 0) := by
    have hcomp :
        Filter.Tendsto (fun n : ℕ+ ↦ (AddCircle.equivIco γ (-γ / 2) ((n : ℝ) : AddCircle γ) : ℝ))
          q (𝓝 (AddCircle.equivIco γ (-γ / 2) (0 : AddCircle γ) : ℝ)) :=
      hcont.tendsto.comp htend
    rwa [h0_val] at hcomp
  have hmem := htend_real (Metric.ball_mem_nhds 0 hε)
  refine Filter.mem_of_superset hmem fun n hn ↦ ?_
  have h_equiv_eq :
      (AddCircle.equivIco γ (-γ / 2) ((n : ℝ) : AddCircle γ) : ℝ) =
        toIcoMod hγ.out (-γ / 2) (n : ℝ) := by
    have h1_mem :
        (AddCircle.equivIco γ (-γ / 2) ((n : ℝ) : AddCircle γ) : ℝ) ∈
          Set.Ico (-γ / 2) (-γ / 2 + γ) :=
      (AddCircle.equivIco γ (-γ / 2) ((n : ℝ) : AddCircle γ)).property
    have h2_mem : toIcoMod hγ.out (-γ / 2) (n : ℝ) ∈ Set.Ico (-γ / 2) (-γ / 2 + γ) :=
      toIcoMod_mem_Ico hγ.out (-γ / 2) (n : ℝ)
    refine (AddCircle.coe_eq_coe_iff_of_mem_Ico h1_mem h2_mem).mp ?_
    rw [AddCircle.coe_equivIco]
    symm
    rw [toIcoMod, sub_eq_add_neg, AddCircle.coe_add, ← neg_zsmul, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, add_zero]
  simpa [Metric.mem_ball, dist_zero_right, h_equiv_eq] using hn

/-- Bergelson's circle-accumulation property for an idempotent ultrafilter `q` on `(ℕ+, +)`:
for every `γ > 0` and `ε > 0`, `{n : ℕ+ | |toIcoMod hγ (-γ / 2) n| < ε} ∈ q`. -/
theorem mem_abs_toIcoMod_lt_of_idempotent_pnat {q : Ultrafilter ℕ+}
    (hq : q + q = q) {γ : ℝ} (hγ : 0 < γ) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ+ | |toIcoMod hγ (-γ / 2) n| < ε} ∈ q :=
  @mem_abs_toIcoMod_lt_of_idempotent_pnat_aux q hq γ ⟨hγ⟩ ε hε

end IdempotentUltrafilters

end Ultrafilter

namespace Real

section EntireFunctions

/-- An entire real function admits a global power series expansion around `0` with infinite radius
of convergence. -/
theorem IsEntire.hasFPowerSeriesOnBall {f : ℝ → ℝ} (hf : IsEntire f) :
    HasFPowerSeriesOnBall f
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ iteratedDeriv k f 0 / (k ! : ℝ)) 0 ⊤ := by
  let p : FormalMultilinearSeries ℝ ℝ ℝ :=
    FormalMultilinearSeries.ofScalars ℝ fun k ↦ iteratedDeriv k f 0 / (k ! : ℝ)
  refine ⟨top_le_iff.mpr (ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_), ENNReal.coe_lt_top,
      fun {y} _ ↦ ?_⟩
  · refine p.le_radius_of_tendsto (l := 0) ?_
    have hlim := (hf.2 (r : ℝ)).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at hlim
    refine hlim.congr fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm, norm_div, norm_mul, norm_pow,
      Real.norm_of_nonneg r.coe_nonneg, norm_div, mul_div_right_comm]
  · rw [zero_add]
    refine (hf.2 y).congr_fun fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, div_mul_eq_mul_div]

/-- Every entire real function is real-analytic on all of `ℝ`. -/
theorem IsEntire.analyticOnNhd {f : ℝ → ℝ} (hf : IsEntire f) :
    AnalyticOnNhd ℝ f Set.univ := by
  simpa using hf.hasFPowerSeriesOnBall.analyticOnNhd

/-- Every entire real function is `ContDiff ℝ n` for any smoothness order `n : WithTop ℕ∞`. -/
theorem IsEntire.contDiff {f : ℝ → ℝ} (hf : IsEntire f) {n : WithTop ℕ∞} :
    ContDiff ℝ n f :=
  hf.analyticOnNhd.contDiff

/-- Two entire real functions whose iterated derivatives at `0` agree are equal everywhere. -/
theorem IsEntire.eq_of_iteratedDeriv_zero_eq {f g : ℝ → ℝ} (hf : IsEntire f) (hg : IsEntire g)
    (h : ∀ k : ℕ, iteratedDeriv k f 0 = iteratedDeriv k g 0) : f = g := by
  ext x
  exact (hf.2 x).unique (by simpa [h] using hg.2 x)

private lemma isEntire_of_hasFPowerSeriesOnBall {f : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} (hp : HasFPowerSeriesOnBall f p 0 ⊤) :
    IsEntire f := by
  have han : AnalyticOnNhd ℝ f Set.univ := by
    simpa using hp.analyticOnNhd
  refine ⟨han.contDiff.contDiffAt, fun x ↦ ?_⟩
  have hs := hp.hasSum_iteratedFDeriv (y := x) (by simp)
  rw [zero_add] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Finset.prod_const, Finset.card_fin,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The derivative of an entire real function is entire. -/
theorem IsEntire.deriv {f : ℝ → ℝ} (hf : IsEntire f) : IsEntire (_root_.deriv f) := by
  have hp :
      HasFPowerSeriesOnBall (_root_.deriv f)
        ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compFormalMultilinearSeries
          (FormalMultilinearSeries.ofScalars ℝ
            fun k ↦ iteratedDeriv k f 0 / (k ! : ℝ)).derivSeries) 0 ⊤ := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp_hasFPowerSeriesOnBall
        hf.hasFPowerSeriesOnBall.fderiv
  exact isEntire_of_hasFPowerSeriesOnBall hp

private lemma comp_radius_eq_top {q p : FormalMultilinearSeries ℝ ℝ ℝ}
    (hq : q.radius = ⊤) (hp : p.radius = ⊤) :
    (q.comp p).radius = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r' ↦ ?_
  let rp : ℝ≥0 := 4 * r' + 1
  have hrp : (rp : ℝ≥0∞) < p.radius := by simp [hp]
  obtain ⟨Cp0, -, hCp0⟩ := p.nnNorm_mul_pow_le_of_lt_radius hrp
  let Cp : ℝ≥0 := max Cp0 1
  have hCp : ∀ k : ℕ, ‖p k‖₊ * (4 * r') ^ k ≤ Cp := fun k ↦ by
    have hle : 4 * r' ≤ rp := le_self_add
    calc
      ‖p k‖₊ * (4 * r') ^ k ≤ ‖p k‖₊ * rp ^ k := by gcongr
      _ ≤ Cp0 := hCp0 k
      _ ≤ Cp := le_max_left Cp0 1
  have hrq : (Cp : ℝ≥0∞) < q.radius := by simp [hq]
  obtain ⟨Cq, _, hCq⟩ := q.nnNorm_mul_pow_le_of_lt_radius hrq
  have hbound :
      ∀ i : Σ n : ℕ, Composition n, ‖q.compAlongComposition p i.2‖₊ * r' ^ i.1 ≤ Cq / 4 ^ i.1 := by
    rintro ⟨n, c⟩
    rw [le_div_iff₀ (pow_pos (by norm_num : (0 : ℝ≥0) < 4) n)]
    have hprod :
        (∏ i : Fin c.length, ‖p (c.blocksFun i)‖₊) * (4 * r') ^ n ≤ Cp ^ c.length := by
      calc
        (∏ i : Fin c.length, ‖p (c.blocksFun i)‖₊) * (4 * r') ^ n =
            ∏ i : Fin c.length, ‖p (c.blocksFun i)‖₊ * (4 * r') ^ c.blocksFun i := by
          simp only [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, c.sum_blocksFun]
        _ ≤ ∏ _i : Fin c.length, Cp := by gcongr with i; exact hCp (c.blocksFun i)
        _ = Cp ^ c.length := by simp
    calc
      ‖q.compAlongComposition p c‖₊ * r' ^ n * 4 ^ n ≤
          (‖q c.length‖₊ * ∏ i : Fin c.length, ‖p (c.blocksFun i)‖₊) * r' ^ n * 4 ^ n := by
        grw [q.compAlongComposition_nnNorm p c]
      _ = ‖q c.length‖₊ * ((∏ i : Fin c.length, ‖p (c.blocksFun i)‖₊) * (4 * r') ^ n) := by
        ring
      _ ≤ ‖q c.length‖₊ * Cp ^ c.length := by gcongr
      _ ≤ Cq := hCq c.length
  have hsum : Summable fun i : Σ n : ℕ, Composition n ↦ Cq / (4 : ℝ≥0) ^ i.1 := by
    simp_rw [div_eq_mul_inv]
    refine Summable.mul_left Cq ?_
    have hrow :
        ∀ n : ℕ, HasSum (fun _ : Composition n ↦ (4 ^ n : ℝ≥0)⁻¹) (2 ^ (n - 1) / 4 ^ n) := by
      intro n
      convert hasSum_fintype fun _ : Composition n ↦ (4 ^ n : ℝ≥0)⁻¹
      simp [Finset.card_univ, composition_card, div_eq_mul_inv]
    refine NNReal.summable_sigma.2
      ⟨fun n ↦ (hrow n).summable, (NNReal.summable_nat_add_iff 1).1 ?_⟩
    convert (NNReal.summable_geometric (NNReal.div_lt_one_of_lt one_lt_two)).mul_left (1 / 4)
      using 1
    ext1 n
    rw [(hrow (n + 1)).tsum_eq, add_tsub_cancel_right]
    simp [field, pow_succ, mul_pow, show (4 : ℝ≥0) = 2 * 2 by norm_num]
  exact FormalMultilinearSeries.le_comp_radius_of_summable q p r'
    (NNReal.summable_of_le hbound hsum)

/-- The composition of two entire real functions is entire. -/
theorem IsEntire.comp {g f : ℝ → ℝ} (hg : IsEntire g) (hf : IsEntire f) :
    IsEntire (g ∘ f) := by
  have Hq := hg.hasFPowerSeriesOnBall.changeOrigin (y := f 0) ENNReal.coe_lt_top
  rw [zero_add, ENNReal.top_sub_coe] at Hq
  have Hp := hf.hasFPowerSeriesOnBall
  set q' := (FormalMultilinearSeries.ofScalars ℝ
    fun k ↦ iteratedDeriv k g 0 / (k ! : ℝ)).changeOrigin (f 0)
  set p := FormalMultilinearSeries.ofScalars ℝ fun k ↦ iteratedDeriv k f 0 / (k ! : ℝ)
  have hq_rad : q'.radius = ⊤ := top_le_iff.mp Hq.r_le
  have hp_rad : p.radius = ⊤ := top_le_iff.mp Hp.r_le
  have hcomp_rad : (q'.comp p).radius = ⊤ := comp_radius_eq_top hq_rad hp_rad
  have hsum_series : HasFPowerSeriesOnBall (q'.comp p).sum (q'.comp p) 0 ⊤ := by
    have hpos : 0 < (q'.comp p).radius := by simp [hcomp_rad]
    simpa [hcomp_rad] using (q'.comp p).hasFPowerSeriesOnBall hpos
  obtain ⟨r₀, hr₀⟩ := Hq.hasFPowerSeriesAt.comp Hp.hasFPowerSeriesAt
  have hev : (g ∘ f) =ᶠ[𝓝 (0 : ℝ)] (q'.comp p).sum := by
    filter_upwards [Metric.eball_mem_nhds (0 : ℝ) hr₀.r_pos] with y hy
    simpa using hr₀.sum hy
  have heq : (g ∘ f) = (q'.comp p).sum :=
    (hg.analyticOnNhd.comp hf.analyticOnNhd (Set.mapsTo_univ _ _)).eq_of_eventuallyEq
      (by simpa [hcomp_rad] using (q'.comp p).analyticOnNhd) hev
  rw [heq]
  exact isEntire_of_hasFPowerSeriesOnBall hsum_series

/-- Constant real functions are entire. -/
theorem isEntire_const (c : ℝ) : IsEntire (fun _ : ℝ ↦ c) := by
  refine ⟨contDiffAt_const, fun x ↦ ?_⟩
  convert hasSum_single (0 : ℕ)
      (f := fun k : ℕ ↦ iteratedDeriv k (fun _ : ℝ ↦ c) 0 * x ^ k / (k ! : ℝ))
      (fun k hk ↦ by simp [iteratedDeriv_const, hk]) using 1
  simp

/-- The identity function on `ℝ` is entire. -/
theorem isEntire_id : IsEntire id := by
  refine ⟨contDiffAt_id, fun x ↦ ?_⟩
  convert hasSum_single (1 : ℕ)
      (f := fun k : ℕ ↦ iteratedDeriv k id 0 * x ^ k / (k ! : ℝ)) (fun k hk ↦ ?_) using 1
  · simp [iteratedDeriv_id]
  · rw [iteratedDeriv_id]
    rcases eq_or_ne k 0 with rfl | h0
    · simp
    · simp [hk, h0]

/-- The sum of two entire real functions is entire. -/
theorem IsEntire.add {f g : ℝ → ℝ} (hf : IsEntire f) (hg : IsEntire g) :
    IsEntire (f + g) :=
  isEntire_of_hasFPowerSeriesOnBall (hf.hasFPowerSeriesOnBall.add hg.hasFPowerSeriesOnBall)

/-- The product of two entire real functions is entire. -/
theorem IsEntire.mul {f g : ℝ → ℝ} (hf : IsEntire f) (hg : IsEntire g) :
    IsEntire (f * g) := by
  refine ⟨hf.1.mul hg.1, fun x ↦ ?_⟩
  let pf := FormalMultilinearSeries.ofScalars ℝ fun k ↦ iteratedDeriv k f 0 / (k ! : ℝ)
  let pg := FormalMultilinearSeries.ofScalars ℝ fun k ↦ iteratedDeriv k g 0 / (k ! : ℝ)
  have hsf : Summable fun k : ℕ ↦ ‖iteratedDeriv k f 0 * x ^ k / (k ! : ℝ)‖ := by
    have hmem : x ∈ Metric.eball (0 : ℝ) pf.radius := by
      rw [top_le_iff.mp hf.hasFPowerSeriesOnBall.r_le, Metric.eball_top]
      exact Set.mem_univ x
    refine (pf.summable_norm_apply hmem).congr fun k ↦ ?_
    simp only [pf, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_div, norm_mul,
      norm_pow]
    ring
  have hsg : Summable fun k : ℕ ↦ ‖iteratedDeriv k g 0 * x ^ k / (k ! : ℝ)‖ := by
    have hmem : x ∈ Metric.eball (0 : ℝ) pg.radius := by
      rw [top_le_iff.mp hg.hasFPowerSeriesOnBall.r_le, Metric.eball_top]
      exact Set.mem_univ x
    refine (pg.summable_norm_apply hmem).congr fun k ↦ ?_
    simp only [pg, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, norm_div, norm_mul,
      norm_pow]
    ring
  have hprod := hasSum_sum_range_mul_of_summable_norm hsf hsg
  rw [(hf.2 x).tsum_eq, (hg.2 x).tsum_eq] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  have hfn : ContDiffAt ℝ n f 0 := hf.1.of_le le_top
  have hgn : ContDiffAt ℝ n g 0 := hg.1.of_le le_top
  rw [iteratedDeriv_mul hfn hgn, Finset.sum_mul, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow : x ^ k * x ^ (n - k) = x ^ n := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnk_ne : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hn_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp
  rw [← hchoose, ← hpow]
  ring

/-- A scalar multiple of an entire real function is entire. -/
theorem IsEntire.smul {f : ℝ → ℝ} (c : ℝ) (hf : IsEntire f) : IsEntire (c • f) :=
  isEntire_of_hasFPowerSeriesOnBall (hf.hasFPowerSeriesOnBall.const_smul (c := c))

end EntireFunctions

end Real

end
