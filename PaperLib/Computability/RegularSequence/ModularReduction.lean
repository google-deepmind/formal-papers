module

public import PaperLib.Computability.Automata.Substitution
public import PaperLib.Computability.RegularSequence.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.Computability.AutomaticSequence.PowerBase
import TauCeti.Computability.AutomaticSequence.ReadingDirection

/-!
# Integral Kernel Spans, Modular Automaticity Reductions, and Power Subsequences

This module extends `PaperLib.Computability.RegularSequence.Basic` with integral-rational
regularity equivalence, Allouche–Shallit modular reductions, power-subsequence eventual
periodicity for $k$-automatic sequences, and modular non-regularity criteria:

- `PaperLib.Computability.isKRegular_rat_iff_int`: a sequence `n ↦ (x n : ℚ)` is
  `(ℚ, k)`-regular if and only if `x : ℕ → ℤ` is `(ℤ, k)`-regular.
- `PaperLib.Computability.IsKRegular.isAutomatic_modCast`,
  `PaperLib.Computability.IsKRegular.isAutomatic_modCast_rat`,
  `PaperLib.Computability.IsKRegular.isAutomatic_emod`,
  `PaperLib.Computability.IsKRegular.isAutomatic_natMod`,
  `PaperLib.Computability.IsKRegular.isAutomatic_natMod_rat`: for `2 ≤ k` and `m ≥ 1`, reducing
  a `(ℤ, k)`- or `(ℚ, k)`-regular integer sequence modulo `m` produces a `k`-automatic sequence
  in `ZMod m`, `ℤ`, or `ℕ`.
- `PaperLib.Computability.IsAutomatic.isEventuallyPeriodicSeq_pow_one`,
  `PaperLib.Computability.IsAutomatic.isEventuallyPeriodicSeq_pow`,
  `PaperLib.Computability.IsAutomatic.isEventuallyPeriodicSeq_pow_mul`: for `2 ≤ k` and `0 < r`,
  every `k`-automatic sequence `a : ℕ → Δ` is eventually periodic along `n ↦ a (k ^ n)`,
  `n ↦ a ((k ^ r) ^ n)`, and `n ↦ a (k ^ (r * n))`.
- `PaperLib.Computability.not_isKRegular_int_of_not_isAutomatic_natMod`,
  `PaperLib.Computability.not_isKRegular_rat_of_not_isAutomatic_natMod`: modular automaticity
  criteria for non-regularity, illustrated by positive
  (`PaperLib.Computability.isAutomatic_two_natCast_mod`), sharpness
  (`PaperLib.Computability.not_isAutomatic_two_natCast_zmodZero`), and indicator
  (`PaperLib.Computability.not_isKRegular_int_two_pow_sq_indicator`) witnesses.

## Main declarations

- `PaperLib.Computability.isKRegular_rat_iff_int`
- `PaperLib.Computability.IsKRegular.isAutomatic_modCast`,
  `PaperLib.Computability.IsKRegular.isAutomatic_modCast_rat`,
  `PaperLib.Computability.IsKRegular.isAutomatic_emod`,
  `PaperLib.Computability.IsKRegular.isAutomatic_natMod`,
  `PaperLib.Computability.IsKRegular.isAutomatic_natMod_rat`
- `PaperLib.Computability.IsAutomatic.isEventuallyPeriodicSeq_pow_one`,
  `PaperLib.Computability.IsAutomatic.isEventuallyPeriodicSeq_pow`,
  `PaperLib.Computability.IsAutomatic.isEventuallyPeriodicSeq_pow_mul`
- `PaperLib.Computability.not_isKRegular_int_of_not_isAutomatic_natMod`,
  `PaperLib.Computability.not_isKRegular_rat_of_not_isAutomatic_natMod`,
  `PaperLib.Computability.isAutomatic_two_natCast_mod`,
  `PaperLib.Computability.not_isAutomatic_two_natCast_zmodZero`,
  `PaperLib.Computability.not_isKRegular_int_two_pow_sq_indicator`

## References

* Jean-Paul Allouche, Narad Rampersad, Michel Rigo, Jeffrey Shallit, Manon Stipulanti, *An
  example of an automatic sequence with non-regular abelian complexity*, arXiv:2610.03837 (2026)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib.Computability

open TauCeti

/-! ### Rational vs. integral `k`-regularity -/

section IntegralSpan

private def intCastSeqHom : (ℕ → ℤ) →ₗ[ℤ] (ℕ → ℚ) where
  toFun y n := (y n : ℚ)
  map_add' y z := funext fun n ↦ Int.cast_add (y n) (z n)
  map_smul' c y := funext fun n ↦ by simp

private lemma intCastSeqHom_injective : Function.Injective intCastSeqHom := by
  intro y z hyz
  funext n
  exact Int.cast_injective (congrArg (fun f : ℕ → ℚ ↦ f n) hyz)

private lemma intCastSeqHom_mem_kernel {k : ℕ} {x y : ℕ → ℤ} (hy : y ∈ kernel k x) :
    intCastSeqHom y ∈ kernel k fun n ↦ (x n : ℚ) := by
  rw [mem_kernel] at hy ⊢
  obtain ⟨e, r, hr, rfl⟩ := hy
  exact ⟨e, r, hr, rfl⟩

private lemma intCastSeqHom_mem_span {k : ℕ} {x y : ℕ → ℤ}
    (hy : y ∈ Submodule.span ℤ (kernel k x)) :
    intCastSeqHom y ∈ Submodule.span ℚ (kernel k fun n ↦ (x n : ℚ)) := by
  induction hy using Submodule.span_induction with
  | mem g hg => exact Submodule.subset_span (intCastSeqHom_mem_kernel hg)
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb
  | smul c a _ ha =>
    rw [map_smul]
    have hsmul : c • intCastSeqHom a = (c : ℚ) • intCastSeqHom a := by
      ext n
      simp
    rw [hsmul]
    exact Submodule.smul_mem _ (c : ℚ) ha

private lemma exists_finset_separating_span (T : Finset (ℕ → ℚ)) :
    ∃ I : Finset ℕ, ∀ w ∈ Submodule.span ℚ (T : Set (ℕ → ℚ)), (∀ i ∈ I, w i = 0) → w = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅, fun w hw _ ↦ ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hw
    exact hw
  | @insert t T _ ih =>
    obtain ⟨I, hI⟩ := ih
    let S : Submodule ℚ (ℕ → ℚ) := Submodule.span ℚ (T : Set (ℕ → ℚ))
    let res : S →ₗ[ℚ] (I → ℚ) :=
      { toFun := fun u i ↦ u.val i.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    by_cases hmem : (fun i : I ↦ t i.val) ∈ LinearMap.range res
    · obtain ⟨⟨u₀, hu₀⟩, hu₀_eq⟩ := hmem
      let v₀ : ℕ → ℚ := t - u₀
      by_cases hv₀ : v₀ = 0
      · have ht_mem : t ∈ S := by
          have ht_eq : t = u₀ := sub_eq_zero.mp hv₀
          rw [ht_eq]
          exact hu₀
        refine ⟨I, fun w hw hzero ↦ hI w ?_ hzero⟩
        rw [Finset.coe_insert] at hw
        exact (Submodule.span_insert_eq_span ht_mem).le hw
      · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv₀
        refine ⟨insert i₀ I, fun w hw hzero ↦ ?_⟩
        rw [Finset.coe_insert] at hw
        obtain ⟨c, u, hu, rfl⟩ := Submodule.mem_span_insert.mp hw
        let u' : ℕ → ℚ := c • u₀ + u
        have hu' : u' ∈ S := Submodule.add_mem S (Submodule.smul_mem S c hu₀) hu
        have hv₀_I : ∀ i ∈ I, v₀ i = 0 := by
          intro i hi
          have hev : res ⟨u₀, hu₀⟩ ⟨i, hi⟩ = t i := congrFun hu₀_eq ⟨i, hi⟩
          change t i - u₀ i = 0
          rw [sub_eq_zero]
          exact hev.symm
        have hu'_I : ∀ i ∈ I, u' i = 0 := by
          intro i hi
          have hwi : (c • t + u) i = 0 := hzero i (Finset.mem_insert_of_mem hi)
          have hvi : v₀ i = 0 := hv₀_I i hi
          change c * u₀ i + u i = 0
          change c * t i + u i = 0 at hwi
          change t i - u₀ i = 0 at hvi
          rw [show c * u₀ i + u i = (c * t i + u i) - c * (t i - u₀ i) by ring, hwi, hvi,
            mul_zero, sub_zero]
        have hu'_zero : u' = 0 := hI u' hu' hu'_I
        have hc0 : c = 0 := by
          have hwi₀ : (c • t + u) i₀ = 0 := hzero i₀ (Finset.mem_insert_self i₀ I)
          have hu'i₀ : u' i₀ = 0 := congrFun hu'_zero i₀
          change c * t i₀ + u i₀ = 0 at hwi₀
          change c * u₀ i₀ + u i₀ = 0 at hu'i₀
          have hmul : c * v₀ i₀ = 0 := by
            change c * (t i₀ - u₀ i₀) = 0
            rw [show c * (t i₀ - u₀ i₀) = (c * t i₀ + u i₀) - (c * u₀ i₀ + u i₀) by ring, hwi₀,
              hu'i₀, sub_self]
          exact (mul_eq_zero.mp hmul).resolve_right hi₀
        have hu_zero : u = 0 := by
          simpa [u', hc0] using hu'_zero
        simp [hc0, hu_zero]
    · refine ⟨I, fun w hw hzero ↦ ?_⟩
      rw [Finset.coe_insert] at hw
      obtain ⟨c, u, hu, rfl⟩ := Submodule.mem_span_insert.mp hw
      by_cases hc : c = 0
      · subst hc
        simp only [zero_smul, zero_add] at hzero ⊢
        exact hI u hu hzero
      · exfalso
        apply hmem
        refine ⟨⟨-c⁻¹ • u, Submodule.smul_mem S (-c⁻¹) hu⟩, funext fun i ↦ ?_⟩
        have hwi : (c • t + u) i.val = 0 := hzero i.val i.property
        change -c⁻¹ * u i.val = t i.val
        change c * t i.val + u i.val = 0 at hwi
        have hct : c * t i.val = -u i.val := eq_neg_of_add_eq_zero_left hwi
        calc
          -c⁻¹ * u i.val = c⁻¹ * (-u i.val) := by ring
          _ = c⁻¹ * (c * t i.val) := by rw [hct]
          _ = t i.val := by rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- An integer-valued sequence `x : ℕ → ℤ` is `(ℤ, k)`-regular (`IsKRegular ℤ k x`) if and only
if its rational cast `n ↦ (x n : ℚ)` is `(ℚ, k)`-regular (`IsKRegular ℚ k fun n ↦ (x n : ℚ)`). -/
theorem isKRegular_rat_iff_int {k : ℕ} {x : ℕ → ℤ} :
    IsKRegular ℚ k (fun n ↦ (x n : ℚ)) ↔ IsKRegular ℤ k x := by
  rw [isKRegular_iff, isKRegular_iff]
  constructor
  · intro hx
    obtain ⟨T₀, hT₀_fin, hT₀⟩ := Submodule.fg_def.mp hx
    let T : Finset (ℕ → ℚ) := hT₀_fin.toFinset
    have hT : Submodule.span ℚ (T : Set (ℕ → ℚ)) =
        Submodule.span ℚ (kernel k fun n ↦ (x n : ℚ)) := by
      simpa [T] using hT₀
    obtain ⟨I, hI⟩ := exists_finset_separating_span T
    let evalHom : Submodule.span ℤ (kernel k x) →ₗ[ℤ] (I → ℤ) :=
      { toFun := fun y i ↦ y.val i.val
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hinj : Function.Injective evalHom := by
      intro y₁ y₂ hy
      apply Subtype.ext
      have hsub : y₁.val - y₂.val ∈ Submodule.span ℤ (kernel k x) :=
        Submodule.sub_mem _ y₁.property y₂.property
      have hV : intCastSeqHom (y₁.val - y₂.val) ∈ Submodule.span ℚ (T : Set (ℕ → ℚ)) :=
        hT ▸ intCastSeqHom_mem_span hsub
      have hzero : ∀ i ∈ I, intCastSeqHom (y₁.val - y₂.val) i = 0 := by
        intro i hi
        have heval : evalHom y₁ ⟨i, hi⟩ = evalHom y₂ ⟨i, hi⟩ := congrFun hy ⟨i, hi⟩
        change ((y₁.val - y₂.val) i : ℚ) = 0
        rw [Pi.sub_apply, Int.cast_sub, sub_eq_zero]
        exact congrArg Int.cast heval
      have hcast0 : intCastSeqHom (y₁.val - y₂.val) = 0 := hI _ hV hzero
      rw [← map_zero intCastSeqHom] at hcast0
      exact sub_eq_zero.mp (intCastSeqHom_injective hcast0)
    exact Module.Finite.iff_fg.mp (Module.Finite.of_injective evalHom hinj)
  · intro hx
    obtain ⟨T₀, hT₀_fin, hT₀⟩ := Submodule.fg_def.mp hx
    let T : Finset (ℕ → ℤ) := hT₀_fin.toFinset
    have hT : Submodule.span ℤ (T : Set (ℕ → ℤ)) = Submodule.span ℤ (kernel k x) := by
      simpa [T] using hT₀
    let U : Submodule ℚ (ℕ → ℚ) :=
      Submodule.span ℚ (intCastSeqHom '' (T : Set (ℕ → ℤ)))
    have hfinU : Module.Finite ℚ U :=
      Module.Finite.span_of_finite ℚ (T.finite_toSet.image intCastSeqHom)
    have hle : Submodule.span ℚ (kernel k fun n ↦ (x n : ℚ)) ≤ U := by
      refine Submodule.span_le.mpr ?_
      intro z hz
      rw [mem_kernel] at hz
      obtain ⟨e, r, hr, rfl⟩ := hz
      let y : ℕ → ℤ := fun n ↦ x (k ^ e * n + r)
      have hy_ker : y ∈ kernel k x := mem_kernel.mpr ⟨e, r, hr, rfl⟩
      have hy_span : y ∈ Submodule.span ℤ (T : Set (ℕ → ℤ)) :=
        hT.symm ▸ Submodule.subset_span hy_ker
      obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp hy_span
      have hcast_eq : (fun n ↦ (x (k ^ e * n + r) : ℚ)) =
          ∑ t ∈ T, (c t : ℚ) • intCastSeqHom t := by
        funext n
        have hyn : (∑ t ∈ T, c t • t) n = y n := congrFun hc n
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyn ⊢
        change (y n : ℚ) = ∑ x_1 ∈ T, (c x_1 : ℚ) * intCastSeqHom x_1 n
        rw [← hyn]
        push_cast
        rfl
      rw [hcast_eq]
      exact Submodule.sum_mem U fun t ht ↦
        Submodule.smul_mem U (c t : ℚ) (Submodule.subset_span (Set.mem_image_of_mem _ ht))
    exact Module.Finite.iff_fg.mp
      (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))

end IntegralSpan

/-! ### Allouche–Shallit modular automaticity reductions -/

section ModularReduction

/-- **Allouche–Shallit modular reduction (`ZMod m` form over `ℤ`)**: for `2 ≤ k` and `m ≥ 1`,
reducing a `(ℤ, k)`-regular sequence modulo `m` yields a `k`-automatic sequence in `ZMod m`. -/
theorem IsKRegular.isAutomatic_modCast {k m : ℕ} [NeZero k] (hk : 2 ≤ k) [NeZero m]
    {x : ℕ → ℤ} (hx : IsKRegular ℤ k x) :
    IsAutomatic k fun n ↦ (x n : ZMod m) := by
  rw [isKRegular_iff] at hx
  obtain ⟨T₀, hT₀_fin, hT₀⟩ := Submodule.fg_def.mp hx
  let T : Finset (ℕ → ℤ) := hT₀_fin.toFinset
  have hT : Submodule.span ℤ (T : Set (ℕ → ℤ)) = Submodule.span ℤ (kernel k x) := by
    simpa [T] using hT₀
  let Φ : (T → ZMod m) → (ℕ → ZMod m) := fun c n ↦ ∑ t : T, c t * (t.val n : ZMod m)
  refine isAutomatic_of_finite_kernel hk ((Set.finite_range Φ).subset ?_)
  intro z hz
  rw [mem_kernel] at hz
  obtain ⟨e, r, hr, rfl⟩ := hz
  let y : ℕ → ℤ := fun n ↦ x (k ^ e * n + r)
  have hy_ker : y ∈ kernel k x := mem_kernel.mpr ⟨e, r, hr, rfl⟩
  have hy_span : y ∈ Submodule.span ℤ (T : Set (ℕ → ℤ)) :=
    hT.symm ▸ Submodule.subset_span hy_ker
  obtain ⟨a, _, ha⟩ := Submodule.mem_span_finset.mp hy_span
  refine ⟨fun t ↦ (a t.val : ZMod m), funext fun n ↦ ?_⟩
  have hyn : (∑ t ∈ T, a t • t) n = y n := congrFun ha n
  simp only [Φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hyn ⊢
  rw [Finset.sum_coe_sort T (fun t ↦ (a t : ZMod m) * (t n : ZMod m))]
  change ∑ t ∈ T, (a t : ZMod m) * (t n : ZMod m) = (y n : ZMod m)
  rw [← hyn]
  push_cast
  rfl

/-- **Allouche–Shallit modular reduction (`ZMod m` form over `ℚ`)**: for `2 ≤ k` and `m ≥ 1`,
if `n ↦ (x n : ℚ)` is `(ℚ, k)`-regular for `x : ℕ → ℤ`, then `n ↦ (x n : ZMod m)` is
`k`-automatic. -/
theorem IsKRegular.isAutomatic_modCast_rat {k m : ℕ} [NeZero k] (hk : 2 ≤ k) [NeZero m]
    {x : ℕ → ℤ} (hx : IsKRegular ℚ k fun n ↦ (x n : ℚ)) :
    IsAutomatic k fun n ↦ (x n : ZMod m) :=
  (isKRegular_rat_iff_int.mp hx).isAutomatic_modCast hk

/-- **Allouche–Shallit modular reduction (`ℤ` remainder form)**: for `2 ≤ k` and `0 < m`,
reducing a `(ℤ, k)`-regular sequence modulo `(m : ℤ)` yields a `k`-automatic sequence in `ℤ`. -/
theorem IsKRegular.isAutomatic_emod {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (hm : 0 < m)
    {x : ℕ → ℤ} (hx : IsKRegular ℤ k x) :
    IsAutomatic k fun n ↦ x n % (m : ℤ) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hEq : (fun n ↦ ((x n : ZMod m).val : ℤ)) = fun n ↦ x n % (m : ℤ) := by
    funext n
    rw [ZMod.val_intCast]
  rw [← hEq]
  exact (hx.isAutomatic_modCast hk (m := m)).map fun z : ZMod m ↦ (z.val : ℤ)

/-- **Allouche–Shallit modular reduction (`ℕ` remainder form over `ℤ`)**: for `2 ≤ k` and `0 < m`,
if `n ↦ (f n : ℤ)` is `(ℤ, k)`-regular for `f : ℕ → ℕ`, then `n ↦ f n % m` is `k`-automatic. -/
theorem IsKRegular.isAutomatic_natMod {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (hm : 0 < m)
    {f : ℕ → ℕ} (hf : IsKRegular ℤ k fun n ↦ (f n : ℤ)) :
    IsAutomatic k fun n ↦ f n % m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hEq : (fun n ↦ ((f n : ℤ) : ZMod m).val) = fun n ↦ f n % m := by
    funext n
    rw [Int.cast_natCast, ZMod.val_natCast]
  rw [← hEq]
  exact (hf.isAutomatic_modCast hk (m := m)).map ZMod.val

/-- **Allouche–Shallit modular reduction (`ℕ` remainder form over `ℚ`)**: for `2 ≤ k` and `0 < m`,
if `n ↦ (f n : ℚ)` is `(ℚ, k)`-regular for `f : ℕ → ℕ`, then `n ↦ f n % m` is `k`-automatic. -/
theorem IsKRegular.isAutomatic_natMod_rat {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (hm : 0 < m)
    {f : ℕ → ℕ} (hf : IsKRegular ℚ k fun n ↦ (f n : ℚ)) :
    IsAutomatic k fun n ↦ f n % m := by
  have hfZ : IsKRegular ℤ k fun n ↦ (f n : ℤ) :=
    isKRegular_rat_iff_int.mp (by simpa using hf)
  exact hfZ.isAutomatic_natMod hk hm

end ModularReduction

/-! ### Power-subsequence eventual periodicity for `k`-automatic sequences -/

section PowerSubsequencePeriodicity

/-- For `2 ≤ k`, the prime-power subsequence `n ↦ a (k ^ n)` of any `k`-automatic sequence
`a : ℕ → Δ` is eventually periodic (`Function.IsEventuallyPeriodicSeq`). -/
theorem IsAutomatic.isEventuallyPeriodicSeq_pow_one {k : ℕ} [NeZero k] (hk : 2 ≤ k)
    {Δ : Type*} {a : ℕ → Δ} (ha : IsAutomatic k a) :
    Function.IsEventuallyPeriodicSeq fun n ↦ a (k ^ n) := by
  obtain ⟨σ, _, M, hM⟩ :=
    (isAutomatic_iff_exists_dfao_output_eval_eq_ofDigits_reverse (d := k) hk (by omega)).mp ha
  let d₀ : Fin (k + 1) := ⟨0, Nat.succ_pos k⟩
  let d₁ : Fin (k + 1) := ⟨1, by omega⟩
  let M' : DFAO (Fin (k + 1)) σ Δ :=
    { step := M.step
      start := M.step M.start d₁
      output := M.output }
  have heval : ∀ (q : σ) (w : List (Fin (k + 1))), M'.evalFrom q w = M.evalFrom q w := by
    intro q w
    induction w generalizing q with
    | nil => rw [DFAO.evalFrom_nil, DFAO.evalFrom_nil]
    | cons d w ih =>
      rw [DFAO.evalFrom_cons, DFAO.evalFrom_cons]
      exact ih (M.step q d)
  have hEq : (fun n ↦ a (k ^ n)) = fun n ↦ M'.compute (List.replicate n d₀) := by
    funext n
    rw [DFAO.compute_def, DFAO.eval_eq_evalFrom, heval]
    change a (k ^ n) = M.output (M.evalFrom (M.step M.start d₁) (List.replicate n d₀))
    rw [← DFAO.eval_cons, hM]
    congr 1
    simp [d₀, d₁, List.map_replicate, Nat.ofDigits_append, Nat.ofDigits_replicate_zero]
  rw [hEq]
  exact M'.isEventuallyPeriodicSeq_compute_replicate d₀

/-- For `2 ≤ k` and `0 < r`, the subsequence `n ↦ a ((k ^ r) ^ n)` of any `k`-automatic
sequence `a : ℕ → Δ` is eventually periodic (`Function.IsEventuallyPeriodicSeq`). -/
theorem IsAutomatic.isEventuallyPeriodicSeq_pow {k r : ℕ} [NeZero k] (hk : 2 ≤ k) (hr : 0 < r)
    {Δ : Type*} {a : ℕ → Δ} (ha : IsAutomatic k a) :
    Function.IsEventuallyPeriodicSeq fun n ↦ a ((k ^ r) ^ n) := by
  have : NeZero (k ^ r) := ⟨pow_ne_zero r (NeZero.ne k)⟩
  have hkr : 2 ≤ k ^ r := hk.trans (Nat.le_self_pow hr.ne' k)
  exact IsAutomatic.isEventuallyPeriodicSeq_pow_one hkr ((isAutomatic_pow_iff hk hr).mpr ha)

/-- For `2 ≤ k` and `0 < r`, the subsequence `n ↦ a (k ^ (r * n))` of any `k`-automatic
sequence `a : ℕ → Δ` is eventually periodic (`Function.IsEventuallyPeriodicSeq`). -/
theorem IsAutomatic.isEventuallyPeriodicSeq_pow_mul {k r : ℕ} [NeZero k] (hk : 2 ≤ k)
    (hr : 0 < r) {Δ : Type*} {a : ℕ → Δ} (ha : IsAutomatic k a) :
    Function.IsEventuallyPeriodicSeq fun n ↦ a (k ^ (r * n)) := by
  simpa [pow_mul] using IsAutomatic.isEventuallyPeriodicSeq_pow hk hr ha

end PowerSubsequencePeriodicity

/-! ### Modular non-regularity criteria and witnesses -/

section NonRegularityCriteria

/-- If `n ↦ f n % m` is not `k`-automatic for some `2 ≤ k` and `0 < m`, then `n ↦ (f n : ℤ)` is
not `(ℤ, k)`-regular. -/
theorem not_isKRegular_int_of_not_isAutomatic_natMod {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (hm : 0 < m)
    {f : ℕ → ℕ} (hnot : ¬ IsAutomatic k fun n ↦ f n % m) :
    ¬ IsKRegular ℤ k fun n ↦ (f n : ℤ) :=
  fun hf ↦ hnot (hf.isAutomatic_natMod hk hm)

/-- If `n ↦ f n % m` is not `k`-automatic for some `2 ≤ k` and `0 < m`, then `n ↦ (f n : ℚ)` is
not `(ℚ, k)`-regular. -/
theorem not_isKRegular_rat_of_not_isAutomatic_natMod {k m : ℕ} [NeZero k] (hk : 2 ≤ k) (hm : 0 < m)
    {f : ℕ → ℕ} (hnot : ¬ IsAutomatic k fun n ↦ f n % m) :
    ¬ IsKRegular ℚ k fun n ↦ (f n : ℚ) :=
  fun hf ↦ hnot (hf.isAutomatic_natMod_rat hk hm)

/-- Positive witness: for every positive modulus `m ≥ 1` (`[NeZero m]`), reducing the
`(ℤ, 2)`-regular sequence `n ↦ (n : ℤ)` modulo `m` yields a `2`-automatic sequence
`n ↦ (n : ZMod m)`. -/
theorem isAutomatic_two_natCast_mod (m : ℕ) [NeZero m] :
    IsAutomatic 2 fun n : ℕ ↦ (n : ZMod m) := by
  simpa using (isKRegular_two_natCastInt.isAutomatic_modCast (m := m) (by norm_num))

/-- Sharpness witness for `[NeZero m]`: at modulus `m = 0` (where `ZMod 0 = ℤ`), the sequence
`n ↦ (n : ZMod 0)` has infinite range and is not `2`-automatic. -/
theorem not_isAutomatic_two_natCast_zmodZero :
    ¬ IsAutomatic 2 fun n : ℕ ↦ (n : ZMod 0) := by
  intro ha
  have hinj : Function.Injective fun n : ℕ ↦ (n : ZMod 0) := by
    intro a b hab
    have hZ : (a : ℤ) = (b : ℤ) := hab
    exact Nat.cast_injective hZ
  exact (Set.infinite_range_of_injective hinj) ha.finite_range

/-- Non-regularity witness via modular reduction: the binary indicator sequence of
`{2 ^ (r * r) | r : ℕ}` is not `(ℤ, 2)`-regular. -/
theorem not_isKRegular_int_two_pow_sq_indicator :
    ¬ IsKRegular ℤ 2 ({n : ℕ | ∃ r : ℕ, n = 2 ^ (r * r)}.indicator (fun _ ↦ (1 : ℤ))) := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ r : ℕ, n = 2 ^ (r * r)}
  let f : ℕ → ℕ := S.indicator fun _ ↦ 1
  intro hf
  have hcast : ({n : ℕ | ∃ r : ℕ, n = 2 ^ (r * r)}.indicator (fun _ ↦ (1 : ℤ))) =
      fun n ↦ (f n : ℤ) := by
    funext n
    by_cases hn : n ∈ S <;> simp [S, f, hn]
  rw [hcast] at hf
  have ha := hf.isAutomatic_natMod (k := 2) (m := 2) (by norm_num) (by norm_num)
  have hmod : (fun n : ℕ ↦ f n % 2) = f := by
    funext n
    by_cases hn : n ∈ S <;> simp [f, hn]
  rw [hmod] at ha
  obtain ⟨N, p, hp, hper⟩ := IsAutomatic.isEventuallyPeriodicSeq_pow_one (by norm_num) ha
  let s : ℕ := N + p
  have hs_ge : N ≤ s * s := by
    have hs1 : 1 ≤ s := by omega
    calc
      N ≤ s := Nat.le_add_right N p
      _ = s * 1 := (mul_one s).symm
      _ ≤ s * s := Nat.mul_le_mul_left s hs1
  have heq := hper (s * s) hs_ge
  dsimp only at heq
  have hinj : Function.Injective (2 ^ · : ℕ → ℕ) :=
    Nat.pow_right_injective (by norm_num : 1 < 2)
  have h1 : f (2 ^ (s * s)) = 1 := Set.indicator_of_mem (show 2 ^ (s * s) ∈ S from ⟨s, rfl⟩) _
  rw [h1] at heq
  have h2 : 2 ^ (s * s + p) ∈ S := by
    by_contra hnot
    have : f (2 ^ (s * s + p)) = 0 := Set.indicator_of_notMem hnot _
    omega
  obtain ⟨r, hr⟩ := h2
  have hsq : s * s + p = r * r := hinj hr
  rcases le_or_gt r s with hle | hgt
  · have hmul : r * r ≤ s * s := Nat.mul_le_mul hle hle
    omega
  · have hmul : (s + 1) * (s + 1) ≤ r * r := Nat.mul_le_mul hgt hgt
    have hexp : (s + 1) * (s + 1) = s * s + s + s + 1 := by ring
    omega

end NonRegularityCriteria

end PaperLib.Computability
