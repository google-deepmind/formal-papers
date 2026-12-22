module

public import PaperLib.NumberTheory.Transcendental.PeriodicSum.FourierLog
public import PaperLib.NumberTheory.Transcendental.PeriodicSum.SmoothDirichlet
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.NumberTheory.Transcendental.Baker
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import TauCeti.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Okada's Vanishing Criterion, Saradha–Tijdeman Decomposition, and Baker–Birch–Wirsing

This module develops the $L$-function and prime-logarithm decomposition of ordered periodic
harmonic sums $S(q, f) = \sum_{n=1}^{\infty} f(n)/n$, Okada's vanishing criterion (1982) together
with the Saradha–Tijdeman reformulation (2003), and their principal consequences: multiplicative
scaling invariance, the Baker–Birch–Wirsing non-vanishing and transcendence theorem (1973), and
divisor/subfield inheritance of cyclotomic irreducibility.

## Main declarations

- `PaperLib.NumberTheory.okadaSmoothPartialSum`, `PaperLib.NumberTheory.okadaSmoothSeries`: the
  $q$-smooth partial sum $F_a = \sum_{m \in M} f(am)/m$ and its Dirichlet series
  $F_a(s) = \sum_{m \in M} f(am)m^{-s}$, with absolute summability
  (`PaperLib.NumberTheory.summable_okadaSmoothPartialSum`), expansion in
  `PaperLib.NumberTheory.okadaCoeff`
  (`PaperLib.NumberTheory.okadaSmoothPartialSum_eq_sum_okadaCoeff`), unit-sum vanishing
  (`PaperLib.NumberTheory.sum_okadaUnits_okadaSmoothPartialSum_eq_zero`), and derivative at $s = 1$.
- `PaperLib.NumberTheory.periodicHarmonicSum_eq_LFunction_sub_log_prime`: the unconditional
  decomposition of $S(q, f)$ into non-principal Dirichlet $L$-values $L(1, \chi)$ and prime
  logarithms $\log p$ ($p \mid q$).
- `PaperLib.NumberTheory.periodicHarmonicSum_eq_zero_iff_saradhaTijdeman`,
  `PaperLib.NumberTheory.periodicHarmonicSum_eq_zero_iff_okada` (and `_adjoin` specializations):
  Saradha–Tijdeman and Okada vanishing criteria when $\Phi_q$ is irreducible over a coefficient
  field $K \subset \mathbb{C}$ containing the algebraic values of $f$.
- `PaperLib.NumberTheory.periodicHarmonicSum_comp_mul_eq_zero`: multiplicative scaling invariance
  $S(q, f) = 0 \implies S(q, f^{(k)}) = 0$ for $\gcd(k, q) = 1$.
- `PaperLib.NumberTheory.periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors`,
  `PaperLib.NumberTheory.transcendental_periodicHarmonicSum_of_vanishes_on_properDivisors`: the
  Baker–Birch–Wirsing non-vanishing and transcendence theorem.
- `PaperLib.NumberTheory.cyclotomic_irreducible_of_dvd`,
  `PaperLib.NumberTheory.cyclotomic_irreducible_of_ringHom`,
  `PaperLib.NumberTheory.cyclotomic_irreducible_of_le`: divisor and subfield inheritance of
  cyclotomic irreducibility.

## References

* Pingzhi Yuan, Juan Li, *On the transcendence of some infinite sums*, arXiv:0909.2387 (2009)
  (source licensed under CC BY 3.0).
-/

public section

open Filter
open scoped Topology

namespace PaperLib.NumberTheory

/-! ### Private Periodic, Residue, and Analytic Helpers -/

private lemma periodic_mul_add {q : ℕ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) :
    ∀ m r : ℕ, f (q * m + r) = f r := fun m r ↦ by
  induction m with
  | zero => simp
  | succ m ih => rw [show q * (m + 1) + r = (q * m + r) + q by ring, hper, ih]

private lemma periodic_eq_of_zmod_eq {q : ℕ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    {a b : ℕ} (hab : (a : ZMod q) = (b : ZMod q)) : f a = f b := by
  have hmod : ∀ n, f n = f (n % q) := fun n ↦ by
    conv_lhs => rw [← Nat.div_add_mod n q]
    exact periodic_mul_add hper (n / q) (n % q)
  rw [hmod a, hmod b, (ZMod.natCast_eq_natCast_iff a b q).mp hab]

private lemma periodic_comp_mul {q k : ℕ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) :
    ∀ n, f (k * (n + q)) = f (k * n) := fun n ↦ by
  rw [mul_add, mul_comm k q, add_comm (k * n), periodic_mul_add hper]

private def repIcc (q n : ℕ) : ℕ := if n % q = 0 then q else n % q

private lemma repIcc_mem_Icc {q : ℕ} (hq : 0 < q) (n : ℕ) : repIcc q n ∈ Finset.Icc 1 q := by
  simp only [repIcc, Finset.mem_Icc]
  split_ifs with h
  · exact ⟨hq, le_rfl⟩
  · have := Nat.mod_lt n hq; omega

private lemma zmod_repIcc (q n : ℕ) : (repIcc q n : ZMod q) = (n : ZMod q) := by
  simp only [repIcc]
  split_ifs with h
  · rw [ZMod.natCast_self]
    exact ((ZMod.natCast_eq_zero_iff n q).mpr (Nat.dvd_of_mod_eq_zero h)).symm
  · rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_mod]

private lemma periodic_repIcc {q : ℕ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) (n : ℕ) :
    f (repIcc q n) = f n :=
  periodic_eq_of_zmod_eq hper (zmod_repIcc q n)

private lemma repIcc_eq_self_of_mem_Icc {q r : ℕ} (hr : r ∈ Finset.Icc 1 q) :
    repIcc q r = r := by
  rw [Finset.mem_Icc] at hr
  simp only [repIcc]
  rcases eq_or_lt_of_le hr.2 with rfl | hlt
  · simp
  · have hmod : r % q = r := Nat.mod_eq_of_lt hlt
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), hmod]

private lemma repIcc_inj_of_mem_Icc {q r₁ r₂ : ℕ} (hr₁ : r₁ ∈ Finset.Icc 1 q)
    (hr₂ : r₂ ∈ Finset.Icc 1 q) (h : (r₁ : ZMod q) = (r₂ : ZMod q)) : r₁ = r₂ := by
  rw [← repIcc_eq_self_of_mem_Icc hr₁, ← repIcc_eq_self_of_mem_Icc hr₂, repIcc, repIcc,
    (ZMod.natCast_eq_natCast_iff r₁ r₂ q).mp h]

private lemma norm_periodic_le {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (n : ℕ) : ‖f n‖ ≤ ∑ r ∈ Finset.Icc 1 q, ‖f r‖ := by
  rw [← periodic_repIcc hper n]
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (repIcc_mem_Icc hq n)

private def unitInvNat (q t : ℕ) (ht : t.Coprime q) : ℕ :=
  ((ZMod.unitOfCoprime t ht)⁻¹ : (ZMod q)ˣ).val.val

private lemma unitInvNat_coprime {q t : ℕ} (ht : t.Coprime q) : (unitInvNat q t ht).Coprime q :=
  ZMod.val_coe_unit_coprime _

private lemma mul_unitInvNat_zmod {q t : ℕ} (hq : 0 < q) (ht : t.Coprime q) :
    ((t * unitInvNat q t ht : ℕ) : ZMod q) = 1 := by
  have : NeZero q := ⟨hq.ne'⟩
  push_cast
  have h1 : (t : ZMod q) = ((ZMod.unitOfCoprime t ht : (ZMod q)ˣ) : ZMod q) := by
    rw [ZMod.coe_unitOfCoprime]
  have h2 : (unitInvNat q t ht : ZMod q) =
      (((ZMod.unitOfCoprime t ht)⁻¹ : (ZMod q)ˣ) : ZMod q) := by simp [unitInvNat]
  rw [h1, h2, ← Units.val_mul, mul_inv_cancel, Units.val_one]

private lemma unitInvNat_mul_zmod {q t : ℕ} (hq : 0 < q) (ht : t.Coprime q) :
    ((unitInvNat q t ht * t : ℕ) : ZMod q) = 1 := by
  rw [mul_comm, mul_unitInvNat_zmod hq ht]

private lemma repIcc_mem_okadaUnits {q a : ℕ} (hq : 0 < q) (ha : a.Coprime q) :
    repIcc q a ∈ okadaUnits q := by
  have hmem := Finset.mem_Icc.mp (repIcc_mem_Icc hq a)
  exact mem_okadaUnits.mpr ⟨hmem.1, hmem.2, (ZMod.isUnit_iff_coprime _ q).mp <| by
    rw [zmod_repIcc]; exact (ZMod.isUnit_iff_coprime a q).mpr ha⟩

private lemma repIcc_mul_mem_okadaUnits {q t a : ℕ} (hq : 0 < q) (ht : t.Coprime q)
    (ha : a ∈ okadaUnits q) : repIcc q (t * a) ∈ okadaUnits q :=
  repIcc_mem_okadaUnits hq (ht.mul_left (mem_okadaUnits.mp ha).2.2)

private lemma repIcc_mul_mem_okadaNonUnits {q t r : ℕ} (hq : 0 < q) (ht : t.Coprime q)
    (hr : r ∈ okadaNonUnits q) : repIcc q (t * r) ∈ okadaNonUnits q := by
  rw [mem_okadaNonUnits] at hr ⊢
  have hmem := Finset.mem_Icc.mp (repIcc_mem_Icc hq (t * r))
  have hmod : repIcc q (t * r) ≡ t * r [MOD q] :=
    (ZMod.natCast_eq_natCast_iff _ _ q).mp (zmod_repIcc q (t * r))
  exact ⟨hmem.1, hmem.2, by rw [Nat.ModEq.gcd_eq hmod, ht.gcd_mul_left_cancel r]; exact hr.2.2⟩

private lemma sum_repIcc_mul_eq {q t : ℕ} (hq : 0 < q) (ht : t.Coprime q) (S : Finset ℕ)
    (hSIcc : ∀ r ∈ S, r ∈ Finset.Icc 1 q) (hSmul : ∀ r ∈ S, repIcc q (t * r) ∈ S)
    (hSinv : ∀ r ∈ S, repIcc q (unitInvNat q t ht * r) ∈ S) (g : ℕ → ℂ) :
    ∑ r ∈ S, g (repIcc q (t * r)) = ∑ r ∈ S, g r := by
  refine Finset.sum_nbij' (fun r ↦ repIcc q (t * r)) (fun r ↦ repIcc q (unitInvNat q t ht * r))
    hSmul hSinv (fun r hr ↦ ?_) (fun r hr ↦ ?_) (fun _ _ ↦ rfl)
  · refine repIcc_inj_of_mem_Icc (repIcc_mem_Icc hq _) (hSIcc r hr) ?_
    rw [zmod_repIcc, Nat.cast_mul, zmod_repIcc, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
      unitInvNat_mul_zmod hq ht, one_mul]
  · refine repIcc_inj_of_mem_Icc (repIcc_mem_Icc hq _) (hSIcc r hr) ?_
    rw [zmod_repIcc, Nat.cast_mul, zmod_repIcc, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
      mul_unitInvNat_zmod hq ht, one_mul]

private lemma sum_Icc_comp_mul {q k : ℕ} (hq : 0 < q) (hk : k.Coprime q)
    {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) :
    ∑ r ∈ Finset.Icc 1 q, f (k * r) = ∑ r ∈ Finset.Icc 1 q, f r := by
  rw [Finset.sum_congr rfl fun r _ ↦ (periodic_repIcc hper (k * r)).symm]
  exact sum_repIcc_mul_eq hq hk (Finset.Icc 1 q) (fun _ h ↦ h)
    (fun _ _ ↦ repIcc_mem_Icc hq _) (fun _ _ ↦ repIcc_mem_Icc hq _) f

private lemma okadaWeight_repIcc_mul {q t r p : ℕ} (hq : 0 < q) (hr : 0 < r)
    (ht : t.Coprime q) (hp : p ∈ q.primeFactors) :
    okadaWeight q (repIcc q (t * r)) p = okadaWeight q r p := by
  let r' := repIcc q (t * r)
  have hr' : 0 < r' := (Finset.mem_Icc.mp (repIcc_mem_Icc hq (t * r))).1
  have hmod : t * r ≡ r' [MOD q] := (ZMod.natCast_eq_natCast_iff _ _ q).mp (zmod_repIcc q _).symm
  have hp_prime := (Nat.mem_primeFactors.mp hp).1
  have hpq := (Nat.mem_primeFactors.mp hp).2.1
  have hpt : ¬ p ∣ t := fun h ↦ hp_prime.not_dvd_one (ht ▸ Nat.dvd_gcd h hpq)
  have hcop_pt : ∀ k, (p ^ k).Coprime t := fun k ↦
    (hp_prime.coprime_iff_not_dvd.mpr hpt).pow_left k
  have hdvd_iff : ∀ k ≤ q.factorization p, p ^ k ∣ r' ↔ p ^ k ∣ r := fun k hk ↦ by
    have hpk_q : p ^ k ∣ q := (Nat.pow_dvd_pow p hk).trans (Nat.ordProj_dvd q p)
    have hsub : ((p ^ k : ℕ) : ℤ) ∣ (r' : ℤ) - (t * r : ℕ) :=
      (Int.natCast_dvd_natCast.mpr hpk_q).trans (Nat.modEq_iff_dvd.mp hmod)
    have hpk_mod : p ^ k ∣ r' ↔ p ^ k ∣ t * r := by
      refine ⟨fun h ↦ Int.natCast_dvd_natCast.mp ?_, fun h ↦ Int.natCast_dvd_natCast.mp ?_⟩
      · simpa using dvd_sub (Int.natCast_dvd_natCast.mpr h) hsub
      · simpa using dvd_add (Int.natCast_dvd_natCast.mpr h) hsub
    rw [hpk_mod, (hcop_pt k).dvd_mul_left]
  have hfull_iff : p ∈ okadaFullValPrimes q r' ↔ p ∈ okadaFullValPrimes q r := by
    simp only [mem_okadaFullValPrimes, hp_prime, hpq, hq.ne', ne_eq, not_false_eq_true, true_and]
    rw [← hp_prime.pow_dvd_iff_le_factorization hr'.ne',
      ← hp_prime.pow_dvd_iff_le_factorization hr.ne']
    exact hdvd_iff _ le_rfl
  rw [okadaWeight_def, okadaWeight_def]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (hfull_iff.mp h₁) h₂
  · exact absurd (hfull_iff.mpr h₂) h₁
  · have hlt : ∀ {u}, p ∉ okadaFullValPrimes q u → u.factorization p < q.factorization p :=
      fun hu ↦ not_le.mp fun hle ↦ hu (mem_okadaFullValPrimes.mpr ⟨hp_prime, hpq, hq.ne', hle⟩)
    exact congrArg ((↑) : ℕ → ℚ) <| le_antisymm
      ((hp_prime.pow_dvd_iff_le_factorization hr.ne').mp <| (hdvd_iff _ (hlt h₁).le).mp <|
        (hp_prime.pow_dvd_iff_le_factorization hr'.ne').mpr le_rfl)
      ((hp_prime.pow_dvd_iff_le_factorization hr'.ne').mp <| (hdvd_iff _ (hlt h₂).le).mpr <|
        (hp_prime.pow_dvd_iff_le_factorization hr.ne').mpr le_rfl)

private lemma zmod_char_inv_apply {q : ℕ} (χ : DirichletCharacter ℂ q) {a : ZMod q}
    (ha : IsUnit a) : χ⁻¹ a = χ a⁻¹ := by
  refine mul_right_cancel₀ (b := χ a) ((MulChar.apply_ne_zero_iff).mpr ha) ?_
  rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply ha, ← map_mul,
    (ZMod.inv_mul_eq_one_of_isUnit ha a).mpr rfl, MulChar.map_one]

private lemma sum_okadaUnits_dirichletChar {q : ℕ} (hq : 0 < q)
    [DecidableEq (DirichletCharacter ℂ q)] (χ : DirichletCharacter ℂ q) :
    ∑ t ∈ okadaUnits q, χ (t : ZMod q) = if χ = 1 then (q.totient : ℂ) else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have hunits : ∑ t ∈ okadaUnits q, χ (t : ZMod q) = ∑ u : (ZMod q)ˣ, χ (u : ZMod q) := by
    rw [← Finset.sum_coe_sort (okadaUnits q)]
    exact Fintype.sum_equiv (okadaUnitsEquivZModUnits q hq) _ _
      fun a ↦ by rw [coe_okadaUnitsEquivZModUnits hq]
  split_ifs with h1
  · subst h1
    rw [hunits]
    simp only [MulChar.one_apply (Units.isUnit _), Finset.sum_const, Finset.card_univ,
      ZMod.card_units_eq_totient, nsmul_eq_mul, mul_one]
  · have h2 : ∑ z : ZMod q, χ z = ∑ u : (ZMod q)ˣ, χ (u : ZMod q) := by
      refine (Finset.sum_subset (s₁ := Finset.univ.map ⟨Units.val, Units.val_injective⟩)
        (Finset.subset_univ _) fun z _ hz ↦ ?_).symm.trans (by rw [Finset.sum_map]; rfl)
      exact MulChar.map_nonunit χ fun ⟨u, hu⟩ ↦ hz (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, hu⟩)
    rw [hunits, ← h2]
    exact MulChar.sum_eq_zero_of_ne_one h1

/-! ### Smooth Partial Sums and Smooth Dirichlet Series -/

section SmoothPartialSums

/-- The $q$-smooth partial sum $F_a = \sum_{m \in M} f(am)/m$ associated to modulus `q`,
arithmetic sequence `f : ℕ → ℂ`, and unit representative `a : ℕ`. -/
noncomputable def okadaSmoothPartialSum (q : ℕ) (f : ℕ → ℂ) (a : ℕ) : ℂ :=
  ∑' m : Nat.factoredNumbers q.primeFactors, f (a * m.val) / (m.val : ℂ)

/-- Explicit definition of `PaperLib.NumberTheory.okadaSmoothPartialSum`. -/
theorem okadaSmoothPartialSum_def (q : ℕ) (f : ℕ → ℂ) (a : ℕ) :
    okadaSmoothPartialSum q f a =
      ∑' m : Nat.factoredNumbers q.primeFactors, f (a * m.val) / (m.val : ℂ) := by rfl

/-- Unfolded evaluation form of `PaperLib.NumberTheory.okadaSmoothPartialSum`. -/
@[grind =]
theorem okadaSmoothPartialSum_apply (q : ℕ) (f : ℕ → ℂ) (a : ℕ) :
    okadaSmoothPartialSum q f a =
      ∑' m : Nat.factoredNumbers q.primeFactors, f (a * m.val) / (m.val : ℂ) := by rfl

/-- The holomorphic $q$-smooth Dirichlet series $F_a(s) = \sum_{m \in M} f(am) m^{-s}$. -/
noncomputable def okadaSmoothSeries (q : ℕ) (f : ℕ → ℂ) (a : ℕ) (s : ℂ) : ℂ :=
  ∑' m : Nat.factoredNumbers q.primeFactors, f (a * m.val) * (m.val : ℂ) ^ (-s)

/-- Explicit definition of `PaperLib.NumberTheory.okadaSmoothSeries`. -/
theorem okadaSmoothSeries_def (q : ℕ) (f : ℕ → ℂ) (a : ℕ) (s : ℂ) :
    okadaSmoothSeries q f a s =
      ∑' m : Nat.factoredNumbers q.primeFactors, f (a * m.val) * (m.val : ℂ) ^ (-s) := by rfl

/-- Unfolded evaluation form of `PaperLib.NumberTheory.okadaSmoothSeries`. -/
@[grind =]
theorem okadaSmoothSeries_apply (q : ℕ) (f : ℕ → ℂ) (a : ℕ) (s : ℂ) :
    okadaSmoothSeries q f a s =
      ∑' m : Nat.factoredNumbers q.primeFactors, f (a * m.val) * (m.val : ℂ) ^ (-s) := by rfl

/-- At `s = 1`, `okadaSmoothSeries q f a 1` equals `okadaSmoothPartialSum q f a`. -/
@[simp]
theorem okadaSmoothSeries_one (q : ℕ) (f : ℕ → ℂ) (a : ℕ) :
    okadaSmoothSeries q f a 1 = okadaSmoothPartialSum q f a := by
  rw [okadaSmoothSeries_def, okadaSmoothPartialSum_def]
  exact tsum_congr fun m ↦ by rw [Complex.cpow_neg_one, div_eq_mul_inv]

/-- Congruence modulo `q` for `okadaSmoothSeries` when `f` is `q`-periodic. -/
theorem okadaSmoothSeries_congr_zmod {q : ℕ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    {a b : ℕ} (hab : (a : ZMod q) = (b : ZMod q)) (s : ℂ) :
    okadaSmoothSeries q f a s = okadaSmoothSeries q f b s := by
  rw [okadaSmoothSeries_def, okadaSmoothSeries_def]
  refine tsum_congr fun m ↦ ?_
  rw [periodic_eq_of_zmod_eq hper
    (show ((a * m.val : ℕ) : ZMod q) = ((b * m.val : ℕ) : ZMod q) by push_cast; rw [hab])]

/-- Congruence modulo `q` for `okadaSmoothPartialSum` when `f` is `q`-periodic. -/
theorem okadaSmoothPartialSum_congr_zmod {q : ℕ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    {a b : ℕ} (hab : (a : ZMod q) = (b : ZMod q)) :
    okadaSmoothPartialSum q f a = okadaSmoothPartialSum q f b := by
  simpa only [okadaSmoothSeries_one] using okadaSmoothSeries_congr_zmod hper hab 1

/-- Absolute summability of `okadaSmoothSeries` for `0 < q`, `q`-periodic `f`, and `0 < s.re`. -/
theorem summable_norm_okadaSmoothSeries {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (a : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : Nat.factoredNumbers q.primeFactors ↦ ‖f (a * m.val) * (m.val : ℂ) ^
        (-s)‖) := by
  let C : ℝ := ∑ r ∈ Finset.Icc 1 q, ‖f r‖
  have hF : ∀ p ∈ q.primeFactors, p.Prime := fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    ((summable_norm_factoredNumbers_cpow_neg hF hs).mul_left C)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (norm_periodic_le hq hper (a * m.val)) (norm_nonneg _)

/-- Summability of `okadaSmoothSeries` for `0 < q`, `q`-periodic `f`, and `0 < s.re`. -/
theorem summable_okadaSmoothSeries {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (a : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Summable (fun m : Nat.factoredNumbers q.primeFactors ↦ f (a * m.val) * (m.val : ℂ) ^ (-s)) :=
  (summable_norm_okadaSmoothSeries hq hper a hs).of_norm

/-- Absolute summability of `okadaSmoothPartialSum` for `0 < q` and `q`-periodic `f`. -/
theorem summable_norm_okadaSmoothPartialSum {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (a : ℕ) :
    Summable (fun m : Nat.factoredNumbers q.primeFactors ↦ ‖f (a * m.val) / (m.val : ℂ)‖) := by
  simpa only [div_eq_mul_inv, ← Complex.cpow_neg_one] using
    summable_norm_okadaSmoothSeries hq hper a (s := 1) (by norm_num)

/-- Summability of `okadaSmoothPartialSum` for `0 < q` and `q`-periodic `f`. -/
theorem summable_okadaSmoothPartialSum {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (a : ℕ) :
    Summable (fun m : Nat.factoredNumbers q.primeFactors ↦ f (a * m.val) / (m.val : ℂ)) :=
  (summable_norm_okadaSmoothPartialSum hq hper a).of_norm

/-- Expansion of `okadaSmoothSeries q f a s` into `f a` plus `okadaNonUnits q` terms
weighted by `okadaSeriesFactor q r a s`. -/
theorem okadaSmoothSeries_eq_add_sum_nonUnits {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) {a : ℕ} (ha : a ∈ okadaUnits q) {s : ℂ} (hs : 0 < s.re) :
    okadaSmoothSeries q f a s = f a + ∑ r ∈ okadaNonUnits q, f r * okadaSeriesFactor q r a s := by
  classical
  let M_res (r : ℕ) :=
    {m : ℕ // m ∈ Nat.factoredNumbers q.primeFactors ∧ ((a * m : ℕ) : ZMod q) = (r : ZMod q)}
  let e : Nat.factoredNumbers q.primeFactors ≃ Σ r : Finset.Icc 1 q, M_res r.val :=
    { toFun := fun m ↦ ⟨⟨repIcc q (a * m.val), repIcc_mem_Icc hq (a * m.val)⟩,
        ⟨m.val, m.property, (zmod_repIcc q (a * m.val)).symm⟩⟩
      invFun := fun p ↦ ⟨p.2.val, p.2.property.1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨r, hr⟩, ⟨m, hm, hcong⟩⟩ ↦ by
        have hr_eq : repIcc q (a * m) = r := repIcc_inj_of_mem_Icc
          (repIcc_mem_Icc hq (a * m)) hr ((zmod_repIcc q (a * m)).trans hcong)
        cases hr_eq; rfl }
  have hsumm : Summable (fun p : Σ r : Finset.Icc 1 q, M_res r.val ↦
      f (a * p.2.val) * (p.2.val : ℂ) ^ (-s)) :=
    (e.symm.summable_iff).mpr (summable_okadaSmoothSeries hq hper a hs)
  have he : ∑' m : Nat.factoredNumbers q.primeFactors, f (a * m.val) * (m.val : ℂ) ^ (-s) =
      ∑' p : Σ r : Finset.Icc 1 q, M_res r.val, f (a * p.2.val) * (p.2.val : ℂ) ^ (-s) :=
    (e.symm.tsum_eq fun m : Nat.factoredNumbers q.primeFactors ↦
      f (a * m.val) * (m.val : ℂ) ^ (-s)).symm
  rw [okadaSmoothSeries_def, he, hsumm.tsum_sigma, tsum_fintype]
  let g : ℕ → ℂ := fun r ↦ ∑' m : M_res r, f (a * m.val) * (m.val : ℂ) ^ (-s)
  change ∑ b : Finset.Icc 1 q, g b.val = _
  rw [Finset.sum_coe_sort (Finset.Icc 1 q) g]
  dsimp only [g]
  have hterm : ∀ r ∈ Finset.Icc 1 q, (∑' m : M_res r, f (a * m.val) * (m.val : ℂ) ^ (-s)) =
      if r = a then f a else if r ∈ okadaNonUnits q then f r * okadaSeriesFactor q r a s else 0 :=
    fun r hr ↦ by
      rw [show (∑' m : M_res r, f (a * m.val) * (m.val : ℂ) ^ (-s)) =
          f r * ∑' m : M_res r, (m.val : ℂ) ^ (-s) by
        rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [periodic_eq_of_zmod_eq hper
            m.property.2]]
      by_cases hrunit : r ∈ okadaUnits q
      · by_cases hra : r = a
        · subst hra
          let e1 : M_res r ≃ Unit :=
            { toFun := fun _ ↦ ()
              invFun := fun _ ↦
                ⟨1, Nat.mem_factoredNumbers_of_primeFactors_subset one_ne_zero (by simp), by simp⟩
              left_inv := fun ⟨m, hm, hcong⟩ ↦ Subtype.ext
                ((mem_factoredNumbers_and_zmod_eq_iff_of_coprime hq ha ha hm).mp hcong).1.symm
              right_inv := fun _ ↦ rfl }
          have hsum1 : (∑' m : M_res r, (m.val : ℂ) ^ (-s)) = 1 :=
            (e1.symm.tsum_eq (fun m : M_res r ↦ (m.val : ℂ) ^ (-s))).symm.trans
              (by rw [tsum_fintype, Fintype.sum_unique]; simp [e1])
          rw [hsum1, mul_one, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        · have : IsEmpty (M_res r) := ⟨fun ⟨m, hm, hcong⟩ ↦
            hra ((mem_factoredNumbers_and_zmod_eq_iff_of_coprime hq ha hrunit hm).mp hcong).2⟩
          simp [hra, Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) hrunit]
      · have hrnon : r ∈ okadaNonUnits q :=
          (Finset.mem_union.mp (okadaUnits_union_okadaNonUnits q ▸ hr)).resolve_left hrunit
        rw [ite_eq_right_iff.mpr fun (heq : r = a) ↦ absurd (heq ▸ ha) hrunit,
          ite_eq_left_iff.mpr fun h ↦ absurd hrnon h,
          tsum_factoredNumbers_zmod_eq_okadaSeriesFactor hrnon ha hs]
  rw [Finset.sum_congr rfl hterm, ← okadaUnits_union_okadaNonUnits q,
    Finset.sum_union (disjoint_okadaUnits_okadaNonUnits q)]
  have h1 : ∑ r ∈ okadaUnits q, (if r = a then f a
      else if r ∈ okadaNonUnits q then f r * okadaSeriesFactor q r a s else 0) = f a :=
    Finset.sum_eq_single a (fun r hr hra ↦ by
        have hnot := Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) hr
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hra,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot])
      (fun hnot ↦ absurd ha hnot) |>.trans (by simp)
  have h2 : ∑ r ∈ okadaNonUnits q, (if r = a then f a
      else if r ∈ okadaNonUnits q then f r * okadaSeriesFactor q r a s else 0) =
      ∑ r ∈ okadaNonUnits q, f r * okadaSeriesFactor q r a s :=
    Finset.sum_congr rfl fun r hr ↦ by
      have hra : r ≠ a := fun h ↦
        Finset.disjoint_left.mp (disjoint_okadaUnits_okadaNonUnits q) ha (h ▸ hr)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hra, ite_eq_left_iff.mpr fun h ↦ absurd hr h]
  rw [h1, h2]

/-- Expansion of `okadaSmoothSeries q f a s` in terms of `okadaSeriesFactor` for `1 < q`. -/
theorem okadaSmoothSeries_eq_sum_okadaSeriesFactor {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) {a : ℕ} (ha : a ∈ okadaUnits q) {s : ℂ} (hs : 0 < s.re) :
    okadaSmoothSeries q f a s =
      f a + ∑ r ∈ okadaProperDivisors q, f r * okadaSeriesFactor q r a s +
        f q * okadaSeriesFactor q q a s := by
  rw [okadaSmoothSeries_eq_add_sum_nonUnits (by omega) hper ha hs,
    okadaNonUnits_eq_insert_self hq, Finset.sum_insert (self_notMem_okadaProperDivisors q)]
  ring

/-- Expansion of `okadaSmoothPartialSum q f a` in terms of `okadaCoeff q r a` for `1 < q`. -/
theorem okadaSmoothPartialSum_eq_sum_okadaCoeff {q : ℕ} (hq : 1 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) {a : ℕ} (ha : a ∈ okadaUnits q) :
    okadaSmoothPartialSum q f a =
      f a + ∑ r ∈ okadaProperDivisors q, f r * (okadaCoeff q r a : ℂ) +
        f q / (q.totient : ℂ) := by
  have h := okadaSmoothSeries_eq_sum_okadaSeriesFactor hq hper ha (s := 1) (by norm_num)
  rw [okadaSmoothSeries_one] at h
  simp_rw [okadaSeriesFactor_one, okadaCoeff_self (by omega : 0 < q) a, Rat.cast_inv,
    Rat.cast_natCast, ← div_eq_mul_inv] at h
  exact h

/-- Sum of `okadaSmoothSeries` over `okadaUnits q`. -/
theorem sum_okadaUnits_okadaSmoothSeries {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) {s : ℂ} (hs : 0 < s.re) :
    ∑ a ∈ okadaUnits q, okadaSmoothSeries q f a s =
      ∑ a ∈ okadaUnits q, f a +
        ∑ r ∈ okadaNonUnits q, f r * ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s := by
  rw [Finset.sum_congr rfl fun a ha ↦ okadaSmoothSeries_eq_add_sum_nonUnits hq hper ha hs,
    Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [← Finset.mul_sum]

/-- Sum of `okadaSmoothPartialSum q f a` over `a ∈ okadaUnits q` equals `∑ r ∈ Icc 1 q, f r`. -/
theorem sum_okadaUnits_okadaSmoothPartialSum {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) :
    ∑ a ∈ okadaUnits q, okadaSmoothPartialSum q f a = ∑ r ∈ Finset.Icc 1 q, f r := by
  have h1 := sum_okadaUnits_okadaSmoothSeries hq hper (s := 1) (by norm_num)
  simp_rw [okadaSmoothSeries_one, okadaSeriesFactor_one] at h1
  rw [h1, ← okadaUnits_union_okadaNonUnits q,
    Finset.sum_union (disjoint_okadaUnits_okadaNonUnits q)]
  congr 1
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hsum : ∑ a ∈ okadaUnits q, (okadaCoeff q r a : ℂ) = 1 := by
    exact_mod_cast sum_okadaUnits_okadaCoeff hq (pos_of_mem_okadaNonUnits hr)
  rw [hsum, mul_one]

/-- If `f` is `q`-periodic with mean zero, then
`∑ a ∈ okadaUnits q, okadaSmoothPartialSum q f a = 0`. -/
theorem sum_okadaUnits_okadaSmoothPartialSum_eq_zero {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) :
    ∑ a ∈ okadaUnits q, okadaSmoothPartialSum q f a = 0 := by
  rw [sum_okadaUnits_okadaSmoothPartialSum hq hper, hsum]

/-- Derivative at `s = 1` of the sum `s ↦ ∑ a ∈ okadaUnits q, okadaSmoothSeries q f a s`. -/
theorem hasDerivAt_sum_okadaUnits_okadaSmoothSeries_one {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hper : ∀ n, f (n + q) = f n) :
    HasDerivAt (fun s ↦ ∑ a ∈ okadaUnits q, okadaSmoothSeries q f a s)
      (-∑ p ∈ q.primeFactors,
        (∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ)) * (Real.log p : ℂ)) 1 := by
  let g : ℂ → ℂ := fun s ↦ ∑ a ∈ okadaUnits q, f a +
    ∑ r ∈ okadaNonUnits q, f r * ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s
  have hev : (fun s ↦ ∑ a ∈ okadaUnits q, okadaSmoothSeries q f a s) =ᶠ[𝓝 (1 : ℂ)] g := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (0 : ℝ) < (1 : ℂ).re)] with s hs
    exact sum_okadaUnits_okadaSmoothSeries hq hper hs
  have hterm : ∀ r ∈ okadaNonUnits q,
      HasDerivAt (fun s ↦ f r * ∑ a ∈ okadaUnits q, okadaSeriesFactor q r a s)
        (f r * (-∑ p ∈ q.primeFactors, (okadaWeight q r p : ℂ) * (Real.log p : ℂ))) 1 :=
    fun r hr ↦ (hasDerivAt_sum_okadaUnits_okadaSeriesFactor_one hq
      (pos_of_mem_okadaNonUnits hr)).const_mul (f r)
  have hg : HasDerivAt g (-∑ p ∈ q.primeFactors,
      (∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ)) * (Real.log p : ℂ)) 1 := by
    refine ((hasDerivAt_const (1 : ℂ) (∑ a ∈ okadaUnits q, f a)).add
      (HasDerivAt.fun_sum hterm)).congr_deriv ?_
    rw [zero_add]
    simp_rw [mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ (mul_assoc _ _ _).symm
  exact hg.congr_of_eventuallyEq hev

end SmoothPartialSums

/-! ### Unconditional $L$-Function and Prime-Logarithm Decomposition -/

section LLogDecomp

private lemma abs_rpow_neg_sub_rpow_neg_le {a b x : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hx1 : 1 ≤ x) (hx2 : x ≤ 2) :
    |a ^ (-x) - b ^ (-x)| ≤ 2 * (b - a) / a ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-x)) (Set.Icc a b) :=
      ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (lt_of_lt_of_le ha_pos ht.1).ne'
    have hdiff : ∀ t ∈ Set.Ioo a b,
        HasDerivAt (fun u : ℝ ↦ u ^ (-x)) (-x * t ^ (-x - 1)) t := fun t ht ↦ by
      simpa using (Real.hasDerivAt_rpow_const (p := -x) (Or.inl (lt_trans ha_pos ht.1).ne'))
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (-x))
      (fun t ↦ -x * t ^ (-x - 1)) hlt hcont hdiff
    have hc1 : 1 ≤ c := le_trans ha hc.1.le
    have hba : 0 < b - a := sub_pos.mpr hlt
    rw [show a ^ (-x) - b ^ (-x) = -((-x * c ^ (-x - 1)) * (b - a)) by
      rw [hc_eq, div_mul_cancel₀ _ hba.ne']; ring, abs_neg, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg (by linarith : 0 ≤ x),
      abs_of_nonneg (Real.rpow_nonneg (le_trans zero_le_one hc1) _), abs_of_nonneg hba.le]
    have hpow_le : c ^ (-x - 1) ≤ (a ^ 2)⁻¹ := by
      calc c ^ (-x - 1) ≤ c ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hc1 (by linarith)
        _ ≤ a ^ (-2 : ℝ) := Real.rpow_le_rpow_of_nonpos ha_pos hc.1.le (by norm_num)
        _ = (a ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha_pos.le,
            Real.rpow_natCast]
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hx2 hpow_le
      (Real.rpow_nonneg (le_trans zero_le_one hc1) _) (by norm_num)) hba.le |>.trans_eq (by ring)

private lemma tendsto_tsum_periodic_block_rpow {q : ℕ} (hq : 0 < q) {f : ℕ → ℂ}
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) :
    Tendsto (fun x : ℝ ↦ ∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q,
        f r * ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)))
      (𝓝[>] (1 : ℝ))
      (𝓝 (∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ))) := by
  let F : ℕ → ℝ → ℂ := fun n x ↦
    ∑ r ∈ Finset.Icc 1 q, f r * ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ))
  let C : ℝ := (∑ r ∈ Finset.Icc 1 q, ‖f r‖) * (2 * (q : ℝ))
  let bound : ℕ → ℝ := fun n ↦ C * ((n + 1 : ℝ) ^ 2)⁻¹
  have hbound_sum : Summable bound := by
    have h2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact ((summable_nat_add_iff 1).mpr h2).congr (fun n ↦ by simp [Nat.cast_add]) |>.mul_left C
  have hlim : ∀ n : ℕ, Tendsto (F n) (𝓝[>] (1 : ℝ))
      (𝓝 (∑ r ∈ Finset.Icc 1 q, f r / ((q * n + r : ℕ) : ℂ))) := fun n ↦
    tendsto_finsetSum _ fun r hr ↦ by
      have hnr : 0 < q * n + r := by have := (Finset.mem_Icc.mp hr).1; positivity
      have hcont : Continuous fun x : ℝ ↦ f r * ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)) :=
        continuous_const.mul (Continuous.const_cpow Complex.continuous_ofReal.neg
          (Or.inl (Nat.cast_ne_zero.mpr hnr.ne')))
      have hval : f r * ((q * n + r : ℕ) : ℂ) ^ (-((1 : ℝ) : ℂ)) =
          f r / ((q * n + r : ℕ) : ℂ) := by
        rw [Complex.ofReal_one, Complex.cpow_neg_one, div_eq_mul_inv]
      exact hval ▸ (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have hdom : ∀ᶠ x in 𝓝[>] (1 : ℝ), ∀ n : ℕ, ‖F n x‖ ≤ bound n := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx n
    have hzero : ∑ r ∈ Finset.Icc 1 q, f r * ((q * n + q : ℕ) : ℂ) ^ (-(x : ℂ)) = 0 := by
      rw [← Finset.sum_mul, hsum, zero_mul]
    have hdiff : F n x = ∑ r ∈ Finset.Icc 1 q, f r *
        (((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)) - ((q * n + q : ℕ) : ℂ) ^ (-(x : ℂ))) := by
      dsimp only [F]
      rw [← sub_zero (∑ r ∈ Finset.Icc 1 q, f r * ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ))),
        ← hzero, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hdiff]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r ∈ Finset.Icc 1 q, ‖f r * (((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)) -
            ((q * n + q : ℕ) : ℂ) ^ (-(x : ℂ)))‖
      _ ≤ ∑ r ∈ Finset.Icc 1 q, ‖f r‖ * (2 * (q : ℝ) * ((n + 1 : ℝ) ^ 2)⁻¹) := by
          refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hr1 := (Finset.mem_Icc.mp hr).1; have hrq := (Finset.mem_Icc.mp hr).2
          let a : ℝ := (q * n + r : ℕ); let b : ℝ := (q * n + q : ℕ)
          have ha_ge : (n + 1 : ℝ) ≤ a := by
            dsimp only [a]; exact_mod_cast (by nlinarith : n + 1 ≤ q * n + r)
          have hab : a ≤ b := by
            dsimp only [a, b]; exact_mod_cast (by omega : q * n + r ≤ q * n + q)
          have hreal : ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)) -
              ((q * n + q : ℕ) : ℂ) ^ (-(x : ℂ)) = ((a ^ (-x) - b ^ (-x) : ℝ) : ℂ) := by
            simp only [a, b, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
              ← Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_sub]
          rw [hreal, Complex.norm_real, Real.norm_eq_abs]
          have hba_le : b - a ≤ (q : ℝ) := by
            rw [show b - a = ((q - r : ℕ) : ℝ) by simp only [a, b]; push_cast [hrq]; ring]
            exact_mod_cast Nat.sub_le q r
          refine (abs_rpow_neg_sub_rpow_neg_le
            (le_trans (by linarith) ha_ge) hab hx.1.le hx.2).trans ?_
          rw [div_eq_mul_inv]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hba_le (by norm_num))
            (inv_anti₀ (by positivity) (sq_le_sq' (by linarith) ha_ge))
            (by positivity) (by positivity)
      _ = bound n := by simp only [bound, C, ← Finset.sum_mul, mul_assoc]
  exact tendsto_tsum_of_dominated_convergence hbound_sum hlim hdom

private def equivNatProdIccPos (q : ℕ) (hq : 0 < q) : ℕ × Finset.Icc 1 q ≃ {n : ℕ // 0 < n} where
  toFun := fun ⟨n, r⟩ ↦ ⟨q * n + r.val, by have := (Finset.mem_Icc.mp r.property).1; omega⟩
  invFun := fun k ↦ ⟨(k.val - 1) / q, ⟨(k.val - 1) % q + 1,
    Finset.mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (Nat.mod_lt _ hq)⟩⟩⟩
  left_inv := fun ⟨n, ⟨r, hr⟩⟩ ↦ by
    have hr1 := (Finset.mem_Icc.mp hr).1; have hrq := (Finset.mem_Icc.mp hr).2
    ext <;> dsimp only
    · rw [show q * n + r - 1 = q * n + (r - 1) by omega, Nat.mul_add_div hq,
        Nat.div_eq_of_lt (by omega : r - 1 < q), add_zero]
    · rw [show q * n + r - 1 = q * n + (r - 1) by omega, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : r - 1 < q)]; omega
  right_inv := fun ⟨k, hk⟩ ↦ by ext; dsimp only; have := Nat.div_add_mod (k - 1) q; omega

private def equivSmoothCoprime (q : ℕ) (hq : 0 < q) :
    Nat.factoredNumbers q.primeFactors × {k : ℕ // 0 < k ∧ k.Coprime q} ≃ {n : ℕ // 0 < n} where
  toFun := fun ⟨m, k⟩ ↦
    ⟨m.val * k.val, mul_pos (Nat.pos_of_ne_zero
        (Nat.ne_zero_of_mem_factoredNumbers m.property)) k.property.1⟩
  invFun := fun n ↦
    ⟨⟨Nat.radicalPart q n.val, radicalPart_mem_factoredNumbers hq.ne'⟩,
      ⟨Nat.radicalCoprimePart q n.val, Nat.radicalCoprimePart_pos q n.val,
        Nat.coprime_radicalCoprimePart q n.val⟩⟩
  left_inv := fun ⟨⟨m, hm⟩, ⟨k, hk0, hkc⟩⟩ ↦ by
    have hm0 := Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hm)
    have h := eq_radicalPart_and_radicalCoprimePart_of_factoredNumbers_mul_eq hq.ne'
      (mul_pos hm0 hk0).ne' hm hkc rfl
    ext <;> dsimp only <;> [exact h.1.symm; exact h.2.symm]
  right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.radicalPart_mul_radicalCoprimePart q hn.ne')

private lemma LFunction_eq_tsum_coprime {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    χ.LFunction s =
      ∑' k : {k : ℕ // 0 < k ∧ k.Coprime q}, χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs, LSeries]
  let f : ℕ → ℂ := fun n ↦ LSeries.term (χ ·) s n
  have hsupp : Function.support f ⊆
      Set.range (Subtype.val : {k : ℕ // 0 < k ∧ k.Coprime q} → ℕ) := fun n hn ↦ by
    simp only [Function.mem_support, f] at hn
    rcases eq_or_ne n 0 with rfl | hn0
    · simp at hn
    · by_contra hnot
      have hnu : ¬ IsUnit (n : ZMod q) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun hcop ↦ hnot ⟨⟨n, Nat.pos_of_ne_zero hn0, hcop⟩, rfl⟩
      rw [LSeries.term_of_ne_zero hn0, MulChar.map_nonunit χ hnu, zero_div] at hn
      exact hn rfl
  have hts : (∑' k : {k : ℕ // 0 < k ∧ k.Coprime q}, f k.val) = ∑' n : ℕ, f n :=
    Function.Injective.tsum_eq Subtype.val_injective hsupp
  change ∑' n : ℕ, f n = _
  rw [← hts]
  exact tsum_congr fun k ↦ by
    dsimp only [f]; rw [LSeries.term_of_ne_zero k.property.1.ne', Complex.cpow_neg, div_eq_mul_inv]

private lemma summable_norm_nat_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
  refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · have hs0 : -s ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; rw [Complex.neg_re, Complex.zero_re] at this; linarith
    simp [Complex.zero_cpow hs0, Real.zero_rpow (by linarith : s.re ≠ 0)]
  · rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)),
      Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg n)]

private lemma summable_coprime_dirichletChar {q : ℕ} (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : {k : ℕ // 0 < k ∧ k.Coprime q} ↦ χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s)) :=
  Summable.of_norm_bounded ((summable_norm_nat_cpow_neg hs).subtype _) fun k ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)

private lemma tsum_periodic_block_eq_char_LFunction {q : ℕ} [NeZero q] (hq : 0 < q)
    {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) {x : ℝ} (hx : 1 < x) :
    ∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r * ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a (x : ℂ)) *
          χ.LFunction (x : ℂ) := by
  let s : ℂ := (x : ℂ)
  have hs : 1 < s.re := by simpa [s] using hx
  let C : ℝ := ∑ r ∈ Finset.Icc 1 q, ‖f r‖
  have hnat_summ : Summable (fun n : {n : ℕ // 0 < n} ↦ ‖f n.val * (n.val : ℂ) ^ (-s)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (norm_periodic_le hq hper n.val) (norm_nonneg _))
      (((summable_norm_nat_cpow_neg hs).subtype _).mul_left C)
  have hprod1 : Summable (fun p : ℕ × Finset.Icc 1 q ↦
      f (q * p.1 + p.2.val) * ((q * p.1 + p.2.val : ℕ) : ℂ) ^ (-s)) :=
    ((equivNatProdIccPos q hq).summable_iff.mpr hnat_summ.of_norm).congr fun _ ↦ rfl
  have hprod2 : Summable (fun p : Nat.factoredNumbers q.primeFactors ×
      {k : ℕ // 0 < k ∧
          k.Coprime q} ↦ f (p.1.val * p.2.val) * ((p.1.val * p.2.val : ℕ) : ℂ) ^ (-s)) :=
    ((equivSmoothCoprime q hq).summable_iff.mpr hnat_summ.of_norm).congr fun _ ↦ rfl
  have hLHS : ∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r * ((q * n + r : ℕ) : ℂ) ^ (-s) =
      ∑' k : {k : ℕ // 0 < k ∧
          k.Coprime q}, (k.val : ℂ) ^ (-s) * okadaSmoothSeries q f k.val s := by
    calc ∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r * ((q * n + r : ℕ) : ℂ) ^ (-s)
      _ = ∑' n : ℕ, ∑ r : Finset.Icc 1 q, f (q * n + r.val) * ((q * n + r.val : ℕ) : ℂ) ^ (-s) :=
          tsum_congr fun n ↦ by
            rw [← Finset.sum_coe_sort (Finset.Icc 1 q)]
            exact Finset.sum_congr rfl fun r _ ↦ by rw [periodic_mul_add hper]
      _ = ∑' p : ℕ × Finset.Icc 1 q,
            f (q * p.1 + p.2.val) * ((q * p.1 + p.2.val : ℕ) : ℂ) ^ (-s) := by
          rw [hprod1.tsum_prod]; exact tsum_congr fun n ↦ (tsum_fintype _).symm
      _ = ∑' n : {n : ℕ // 0 < n}, f n.val * (n.val : ℂ) ^ (-s) :=
          (equivNatProdIccPos q hq).tsum_eq (fun n : {n : ℕ // 0 < n} ↦ f n.val * (n.val : ℂ) ^
              (-s))
      _ = ∑' p : Nat.factoredNumbers q.primeFactors × {k : ℕ // 0 < k ∧ k.Coprime q},
            f (p.1.val * p.2.val) * ((p.1.val * p.2.val : ℕ) : ℂ) ^ (-s) :=
          ((equivSmoothCoprime q hq).tsum_eq
            (fun n : {n : ℕ // 0 < n} ↦ f n.val * (n.val : ℂ) ^ (-s))).symm
      _ = ∑' k : {k : ℕ // 0 < k ∧ k.Coprime q}, ∑' m : Nat.factoredNumbers q.primeFactors,
            f (m.val * k.val) * ((m.val * k.val : ℕ) : ℂ) ^ (-s) := by
          rw [hprod2.tsum_prod]
          exact (hprod2 : Summable (Function.uncurry fun
            (m : Nat.factoredNumbers q.primeFactors) (k : {k : ℕ // 0 < k ∧ k.Coprime q}) ↦
              f (m.val * k.val) * ((m.val * k.val : ℕ) : ℂ) ^ (-s))).tsum_comm.symm
      _ = ∑' k : {k : ℕ // 0 < k ∧ k.Coprime q},
            (k.val : ℂ) ^ (-s) * okadaSmoothSeries q f k.val s := tsum_congr fun k ↦ by
          rw [okadaSmoothSeries_def, ← tsum_mul_left]
          exact tsum_congr fun m ↦ by
            rw [mul_comm m.val k.val, Nat.cast_mul, Complex.natCast_mul_cpow]; ring
  have hRHS : (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a s) * χ.LFunction s =
      ∑' k : {k : ℕ // 0 < k ∧
          k.Coprime q}, (k.val : ℂ) ^ (-s) * okadaSmoothSeries q f k.val s := by
    simp_rw [LFunction_eq_tsum_coprime _ hs]
    have hsumm_term : ∀ χ : DirichletCharacter ℂ q, ∀ a ∈ okadaUnits q,
        Summable (fun k : {k : ℕ // 0 < k ∧ k.Coprime q} ↦
          (χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a s) *
            (χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s))) :=
      fun χ _ _ ↦ (summable_coprime_dirichletChar χ hs).mul_left _
    have hpull : ∑ χ : DirichletCharacter ℂ q,
        (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a s) *
          (∑' k : {k : ℕ // 0 < k ∧ k.Coprime q}, χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s)) =
        ∑' k : {k : ℕ // 0 < k ∧ k.Coprime q}, ∑ χ : DirichletCharacter ℂ q,
          ∑ a ∈ okadaUnits q, (χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a s) *
            (χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s)) := by
      have h1 : ∀ χ : DirichletCharacter ℂ q,
          (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a s) *
            (∑' k : {k : ℕ // 0 < k ∧ k.Coprime q}, χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s)) =
          ∑' k : {k : ℕ // 0 < k ∧ k.Coprime q}, ∑ a ∈ okadaUnits q,
            (χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a s) *
              (χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s)) := fun χ ↦ by
        rw [Finset.sum_mul]; simp_rw [← tsum_mul_left]
        exact (Summable.tsum_finsetSum fun a ha ↦ hsumm_term χ a ha).symm
      rw [Finset.sum_congr rfl fun χ _ ↦ h1 χ]
      exact (Summable.tsum_finsetSum fun χ _ ↦ summable_sum fun a ha ↦ hsumm_term χ a ha).symm
    rw [hpull, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [Finset.sum_comm]
    have hinner : ∑ a ∈ okadaUnits q, ∑ χ : DirichletCharacter ℂ q,
        (χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a s) * (χ (k.val : ZMod q) * (k.val : ℂ) ^ (-s)) =
        (k.val : ℂ) ^ (-s) * ∑ a ∈ okadaUnits q, okadaSmoothSeries q f a s *
          (∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * χ (k.val : ZMod q)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun χ _ ↦ by ring
    have horth : ∀ a ∈ okadaUnits q,
        ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * χ (k.val : ZMod q) =
          if (a : ZMod q) = (k.val : ZMod q) then (q.totient : ℂ) else 0 := fun a ha ↦ by
      have ha_u : IsUnit (a : ZMod q) :=
        (ZMod.isUnit_iff_coprime a q).mpr (mem_okadaUnits.mp ha).2.2
      simp_rw [zmod_char_inv_apply _ ha_u]
      exact DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_u (k.val : ZMod q)
    let a₀ := repIcc q k.val
    have ha₀_mem : a₀ ∈ okadaUnits q := repIcc_mem_okadaUnits hq k.property.2
    have ha₀_zmod : (a₀ : ZMod q) = (k.val : ZMod q) := zmod_repIcc q k.val
    have hcollapse : ∑ a ∈ okadaUnits q, okadaSmoothSeries q f a s *
        (if (a : ZMod q) = (k.val : ZMod q) then (q.totient : ℂ) else 0) =
        okadaSmoothSeries q f k.val s * (q.totient : ℂ) :=
      Finset.sum_eq_single a₀
        (fun a ha hne ↦ by
          rw [ite_eq_right_iff.mpr fun heq ↦ absurd (repIcc_inj_of_mem_Icc
            (Finset.mem_Icc.mpr ⟨(mem_okadaUnits.mp ha).1, (mem_okadaUnits.mp ha).2.1⟩)
            (Finset.mem_Icc.mpr ⟨(mem_okadaUnits.mp ha₀_mem).1, (mem_okadaUnits.mp ha₀_mem).2.1⟩)
            (heq.trans ha₀_zmod.symm)) hne, mul_zero])
        (fun hnot ↦ absurd ha₀_mem hnot) |>.trans (by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd ha₀_zmod h,
            okadaSmoothSeries_congr_zmod hper ha₀_zmod])
    have htot0 : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq).ne'
    rw [hinner, Finset.sum_congr rfl fun a ha ↦ by rw [horth a ha], hcollapse]; field_simp [htot0]
  exact hLHS.trans hRHS.symm

/-- **Unconditional $L$-function and prime-logarithm decomposition**: for every `1 < q` and every
`q`-periodic function `f : ℕ → ℂ` with mean zero,
$$S(q, f) = \frac{1}{\varphi(q)} \sum_{\chi \ne \chi_0}
  \left(\sum_{a \in J} \chi^{-1}(a) F_a\right) L(1, \chi)
  - \frac{1}{q} \sum_{p \in \mathcal{P}(q)}
    \left(\sum_{r \in L'} f(r)\,\varepsilon(r, p)\right) \log p.$$ -/
theorem periodicHarmonicSum_eq_LFunction_sub_log_prime {q : ℕ} [NeZero q] (hq : 1 < q)
    [DecidableEq (DirichletCharacter ℂ q)] {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) :
    periodicHarmonicSum f =
      (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
          (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothPartialSum q f a) *
            DirichletCharacter.LFunction χ 1 -
      (q : ℂ)⁻¹ *
        ∑ p ∈ q.primeFactors,
          (∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ)) * (Real.log p : ℂ) := by
  have hq0 : 0 < q := by omega
  let G : ℂ → ℂ := fun s ↦ ∑ a ∈ okadaUnits q, okadaSmoothSeries q f a s
  have hG1 : G 1 = 0 := by
    simpa [G, okadaSmoothSeries_one] using
      sum_okadaUnits_okadaSmoothPartialSum_eq_zero hq0 hper hsum
  let ΛP : ℂ := -∑ p ∈ q.primeFactors,
    (∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ)) * (Real.log p : ℂ)
  have hofReal_tend : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds),
        eventually_nhdsWithin_of_forall fun x (hx : 1 < x) ↦ by simp [hx.ne']⟩
  have htriv_lim : Tendsto
      (fun x : ℝ ↦ (q.totient : ℂ)⁻¹ * G (x : ℂ) * DirichletCharacter.LFunctionTrivChar q (x : ℂ))
      (𝓝[>] (1 : ℝ)) (𝓝 (-(q : ℂ)⁻¹ * ∑ p ∈ q.primeFactors,
        (∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ)) * (Real.log p : ℂ))) := by
    have hG_real : Tendsto (fun x : ℝ ↦ (G (x : ℂ) - G 1) / ((x : ℂ) - 1))
        (𝓝[>] (1 : ℝ)) (𝓝 ΛP) :=
      ((hasDerivAt_sum_okadaUnits_okadaSmoothSeries_one hq0 hper).tendsto_slope.congr
        fun s ↦ slope_def_field G 1 s).comp hofReal_tend
    have hres_real :
        Tendsto (fun x : ℝ ↦ ((x : ℂ) - 1) * DirichletCharacter.LFunctionTrivChar q (x : ℂ))
          (𝓝[>] (1 : ℝ)) (𝓝 (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹))) :=
      (DirichletCharacter.LFunctionTrivChar_residue_one (N := q)).comp hofReal_tend
    have htot := congrArg ((↑) : ℚ → ℂ) (Nat.totient_eq_mul_prod_factors q)
    push_cast at htot
    have hprod_ne : (∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ by
        have hp1 : (p : ℂ) ≠ 1 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_one
        exact sub_ne_zero.mpr fun h ↦ hp1 (inv_eq_one.mp h.symm)
    have htriv_eq : (q.totient : ℂ)⁻¹ * ΛP * ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) =
        -(q : ℂ)⁻¹ * ∑ p ∈ q.primeFactors,
          (∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ)) * (Real.log p : ℂ) := by
      have hratio : (q.totient : ℂ)⁻¹ * ∏ p ∈ q.primeFactors, (1 - (p : ℂ)⁻¹) = (q : ℂ)⁻¹ := by
        rw [htot, mul_inv, mul_assoc, inv_mul_cancel₀ hprod_ne, mul_one]
      rw [mul_right_comm, hratio]; dsimp only [ΛP]; ring
    refine htriv_eq ▸
      ((((tendsto_const_nhds (x := (q.totient : ℂ)⁻¹)).mul hG_real).mul hres_real).congr' ?_)
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : 1 < x)
    have hne : (x : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by simp [hx.ne'])
    rw [hG1, sub_zero]; field_simp [hne]
  have hsmooth_cont : ∀ a ∈ okadaUnits q,
      Tendsto (fun x : ℝ ↦ okadaSmoothSeries q f a (x : ℂ)) (𝓝[>] (1 : ℝ))
        (𝓝 (okadaSmoothPartialSum q f a)) := fun a ha ↦ by
    have hcont_at : ContinuousAt (fun s : ℂ ↦ f a + ∑ r ∈ okadaNonUnits q,
        f r * okadaSeriesFactor q r a s) 1 :=
      continuousAt_const.add (tendsto_finsetSum _ fun r _ ↦ continuousAt_const.mul
        ((differentiableOn_okadaSeriesFactor hq0).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
            (by norm_num : (0 : ℝ) < (1 : ℂ).re))).continuousAt)
    have hev : (fun x : ℝ ↦ okadaSmoothSeries q f a (x : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun x : ℝ ↦ f a + ∑ r ∈ okadaNonUnits q, f r * okadaSeriesFactor q r a (x : ℂ)) := by
      filter_upwards [eventually_mem_nhdsWithin] with x (hx : 1 < x)
      exact okadaSmoothSeries_eq_add_sum_nonUnits hq0 hper ha
        (by simpa using zero_lt_one.trans hx)
    have hval1 : f a + ∑ r ∈ okadaNonUnits q, f r * okadaSeriesFactor q r a 1 =
        okadaSmoothPartialSum q f a := by
      rw [← okadaSmoothSeries_one,
        okadaSmoothSeries_eq_add_sum_nonUnits hq0 hper ha (by norm_num)]
    exact hval1 ▸
      ((hcont_at.tendsto.comp Complex.continuous_ofReal.continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds).congr' hev.symm
  have hnontriv_lim : Tendsto
      (fun x : ℝ ↦ (q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
          (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a (x : ℂ)) *
            χ.LFunction (x : ℂ))
      (𝓝[>] (1 : ℝ))
      (𝓝 ((q.totient : ℂ)⁻¹ *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
          (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothPartialSum q f a) *
            χ.LFunction 1)) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum _ fun χ hχ ↦ ?_)
    have hL_cont : Tendsto (fun x : ℝ ↦ χ.LFunction (x : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (χ.LFunction 1)) :=
      ((DirichletCharacter.differentiable_LFunction
          (Finset.mem_filter.mp hχ).2).continuous.continuousAt.tendsto.comp
        Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact (tendsto_finsetSum _ fun a ha ↦ tendsto_const_nhds.mul (hsmooth_cont a ha)).mul hL_cont
  have hLHS_lim : Tendsto
      (fun x : ℝ ↦ ∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r * ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)))
      (𝓝[>] (1 : ℝ)) (𝓝 (periodicHarmonicSum f)) := by
    rw [periodicHarmonicSum_eq_tsum_block hq0 hper hsum]
    exact tendsto_tsum_periodic_block_rpow hq0 hsum
  have hev_eq :
      (fun x : ℝ ↦ ∑' n : ℕ, ∑ r ∈ Finset.Icc 1 q, f r * ((q * n + r : ℕ) : ℂ) ^ (-(x : ℂ)))
        =ᶠ[𝓝[>] (1 : ℝ)]
      (fun x : ℝ ↦ (q.totient : ℂ)⁻¹ *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
            (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a (x : ℂ)) *
              χ.LFunction (x : ℂ) +
        (q.totient : ℂ)⁻¹ * G (x : ℂ) * DirichletCharacter.LFunctionTrivChar q (x : ℂ)) := by
    filter_upwards [eventually_mem_nhdsWithin] with x (hx : 1 < x)
    have hsplit : ∑ χ : DirichletCharacter ℂ q,
        (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a (x : ℂ)) *
          χ.LFunction (x : ℂ) =
        G (x : ℂ) * DirichletCharacter.LFunctionTrivChar q (x : ℂ) +
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
            (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothSeries q f a (x : ℂ)) *
              χ.LFunction (x : ℂ) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : DirichletCharacter ℂ q))]
      have herase : (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1 =
          Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1) := by ext χ; simp
      have h1_sum : ∑ a ∈ okadaUnits q,
          (1 : DirichletCharacter ℂ q)⁻¹ (a : ZMod q) * okadaSmoothSeries q f a (x : ℂ) =
          G (x : ℂ) := Finset.sum_congr rfl fun a ha ↦ by
        have ha_u := (ZMod.isUnit_iff_coprime a q).mpr (mem_okadaUnits.mp ha).2.2
        rw [inv_one, MulChar.one_apply ha_u, one_mul]
      rw [herase, h1_sum]
    rw [tsum_periodic_block_eq_char_LFunction hq0 hper hx, hsplit]
    ring
  rw [tendsto_nhds_unique (hLHS_lim.congr' hev_eq) (hnontriv_lim.add htriv_lim)]
  ring

end LLogDecomp

/-! ### Okada's Vanishing Criterion and the Saradha–Tijdeman Decomposition -/

section OkadaCriterion

private lemma zpow_stdRootOfUnity_eq_of_dvd {q : ℕ} (hq : 0 < q) {z₁ z₂ : ℤ}
    (hdvd : (q : ℤ) ∣ z₁ - z₂) : stdRootOfUnity q ^ z₁ = stdRootOfUnity q ^ z₂ := by
  have hζ := isPrimitiveRoot_stdRootOfUnity hq
  rw [← sub_add_cancel z₁ z₂, zpow_add₀ (hζ.ne_zero hq.ne'),
    (hζ.zpow_eq_one_iff_dvd _).mpr hdvd, one_mul]

private lemma periodicHarmonicSum_comp_mul_eq_zero_of_eq_zero {q t : ℕ} (hq : 1 < q)
    (ht : t.Coprime q) {K : IntermediateField ℚ ℂ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q K)) (hzero : periodicHarmonicSum f = 0) :
    periodicHarmonicSum (fun n ↦ f (t * n)) = 0 := by
  classical
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  let E := IntermediateField.adjoin K ({stdRootOfUnity q} : Set ℂ)
  have hζC : IsPrimitiveRoot (stdRootOfUnity q) q := isPrimitiveRoot_stdRootOfUnity hq0
  have hcycE : IsCyclotomicExtension {q} K E :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin q K ℂ E hζC).mpr rfl
  have : Normal K E := (IsCyclotomicExtension.isGalois {q} K E).to_normal
  let ζE : E := ⟨stdRootOfUnity q, IntermediateField.mem_adjoin_simple_self K (stdRootOfUnity q)⟩
  have hζE : IsPrimitiveRoot ζE q := IsPrimitiveRoot.coe_submonoidClass_iff.mp hζC
  let tinv : ℕ := unitInvNat q t ht
  obtain ⟨σ, hσ⟩ := IsPrimitiveRoot.exists_algEquiv_apply_eq_pow_of_coprime hζE
    (unitInvNat_coprime ht).symm hirr
  let φ : E →ₐ[ℚ] ℂ := E.val.restrictScalars ℚ
  let ψ : E →ₐ[ℚ] ℂ := (E.val.comp σ.toAlgHom).restrictScalars ℚ
  let ι := ↥(Finset.Icc 1 (q - 1))
  let l : ι → ℂ := fun j ↦ Complex.log (1 - stdRootOfUnity q ^ j.val)
  let β : ι → E := fun j ↦
    ∑ a ∈ (Finset.Icc 1 q).attach, algebraMap K E ⟨f a.val, hfK a.val a.property⟩ * ζE ^
        (-(a.val * j.val : ℤ))
  have hl : ∀ j : ι, l j ∈ TauCeti.algebraicLogs := fun j ↦
    log_one_sub_stdRootOfUnity_pow_mem_algebraicLogs (Finset.mem_Icc.mp j.property).1
      (by have := (Finset.mem_Icc.mp j.property).2; omega)
  have hφβ : ∀ j : ι,
      φ (β j) = ∑ a ∈ Finset.Icc 1 q, f a * stdRootOfUnity q ^ (-(a * j.val : ℤ)) := fun j ↦ by
    dsimp only [β, φ]; rw [map_sum, Finset.sum_congr rfl fun a _ ↦ by rw [map_mul, map_zpow₀]]
    exact Finset.sum_attach (Finset.Icc 1 q) fun a ↦ f a * stdRootOfUnity q ^ (-(a * j.val : ℤ))
  have hβ_alg : ∀ j : ι, IsAlgebraic ℚ (φ (β j)) := fun j ↦ by
    rw [hφβ j]
    refine Finset.sum_induction _ (fun x ↦ IsAlgebraic ℚ x)
      (fun _ _ hx hy ↦ hx.add hy) isAlgebraic_zero fun a ha ↦ ?_
    have hpow : IsAlgebraic ℚ (stdRootOfUnity q ^ (-(a * j.val : ℤ))) := by
      rw [zpow_neg, show (a * j.val : ℤ) = ((a * j.val : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
      exact ((isAlgebraic_stdRootOfUnity hq0).pow (a * j.val)).inv
    exact (halg a ha).mul hpow
  have hsum_φ : ∑ j : ι, φ (β j) * l j = 0 := by
    have hfl := periodicHarmonicSum_eq_fourier_log hq hper hsum
    rw [hzero] at hfl
    have hqC : -(q : ℂ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hq0.ne'))
    have hsum0 := (mul_eq_zero.mp hfl.symm).resolve_left hqC
    rw [← Finset.sum_coe_sort (Finset.Icc 1 (q - 1))] at hsum0
    simpa only [hφβ, l] using hsum0
  have hsum_ψ := sum_algHom_mul_eq_zero_of_sum_mul_eq_zero φ ψ hl hβ_alg hsum_φ
  have hψβ : ∀ j : ι, ψ (β j) =
      ∑ b ∈ Finset.Icc 1 q, f (t * b) * stdRootOfUnity q ^ (-(b * j.val : ℤ)) := fun j ↦ by
    have hterm : ∀ a : {a : ℕ // a ∈ Finset.Icc 1 q},
        ψ (algebraMap K E ⟨f a.val, hfK a.val a.property⟩ * ζE ^ (-(a.val * j.val : ℤ))) =
          f a.val * stdRootOfUnity q ^ (-((tinv * a.val : ℕ) * j.val : ℤ)) := fun a ↦ by
      rw [map_mul, map_zpow₀]
      have hK : ψ (algebraMap K E ⟨f a.val, hfK a.val a.property⟩) = f a.val := by
        dsimp only [ψ]
        rw [AlgHom.coe_restrictScalars', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, σ.commutes]
        rfl
      have hζ : ψ ζE = stdRootOfUnity q ^ tinv := by
        dsimp only [ψ]
        rw [AlgHom.coe_restrictScalars', AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hσ, map_pow]
        rfl
      rw [hK, hζ, ← zpow_natCast, ← zpow_mul]; congr 2; push_cast; ring
    have hsum1 : ψ (β j) =
        ∑ a ∈ Finset.Icc 1 q, f a * stdRootOfUnity q ^ (-((tinv * a : ℕ) * j.val : ℤ)) := by
      dsimp only [β]; rw [map_sum, Finset.sum_congr rfl fun a _ ↦ hterm a]
      exact Finset.sum_attach (Finset.Icc 1 q)
        fun a ↦ f a * stdRootOfUnity q ^ (-((tinv * a : ℕ) * j.val : ℤ))
    have hreidx : ∑ a ∈ Finset.Icc 1 q, f a * stdRootOfUnity q ^ (-((tinv * a : ℕ) * j.val : ℤ)) =
        ∑ a ∈ Finset.Icc 1 q, f (t * repIcc q (tinv * a)) *
          stdRootOfUnity q ^ (-(repIcc q (tinv * a) * j.val : ℤ)) :=
      Finset.sum_congr rfl fun a _ ↦ by
        have hzb : (repIcc q (tinv * a) : ZMod q) = ((tinv * a : ℕ) : ZMod q) := zmod_repIcc q _
        have hfa : f a = f (t * repIcc q (tinv * a)) := periodic_eq_of_zmod_eq hper (by
          rw [Nat.cast_mul, hzb, Nat.cast_mul, ← mul_assoc, ← Nat.cast_mul,
            mul_unitInvNat_zmod hq0 ht, one_mul])
        have hdvd : (q : ℤ) ∣
            (-((tinv * a : ℕ) * j.val : ℤ)) - (-(repIcc q (tinv * a) * j.val : ℤ)) := by
          rw [show (-((tinv * a : ℕ) * j.val : ℤ)) - (-(repIcc q (tinv * a) * j.val : ℤ)) =
            ((repIcc q (tinv * a) : ℤ) - (tinv * a : ℕ)) * j.val by push_cast; ring]
          exact dvd_mul_of_dvd_left
            (Nat.modEq_iff_dvd.mp ((ZMod.natCast_eq_natCast_iff _ _ q).mp hzb.symm)) _
        rw [hfa, zpow_stdRootOfUnity_eq_of_dvd hq0 hdvd]
    rw [hsum1, hreidx]
    exact sum_repIcc_mul_eq hq0 (unitInvNat_coprime ht) (Finset.Icc 1 q) (fun _ h ↦ h)
      (fun _ _ ↦ repIcc_mem_Icc hq0 _)
      (fun r _ ↦ by
        change repIcc q (unitInvNat q tinv (unitInvNat_coprime ht) * r) ∈ Finset.Icc 1 q
        exact repIcc_mem_Icc hq0 _)
      (fun b ↦ f (t * b) * stdRootOfUnity q ^ (-(b * j.val : ℤ)))
  have hsum_t : ∑ b ∈ Finset.Icc 1 q, f (t * b) = 0 := by rw [sum_Icc_comp_mul hq0 ht hper, hsum]
  rw [periodicHarmonicSum_eq_fourier_log hq (periodic_comp_mul hper) hsum_t,
    ← Finset.sum_coe_sort (Finset.Icc 1 (q - 1))]
  have hsum_eq : ∑ j : ι,
      (∑ b ∈ Finset.Icc 1 q, f (t * b) * stdRootOfUnity q ^ (-(b * j.val : ℤ))) *
        Complex.log (1 - stdRootOfUnity q ^ j.val) = 0 := by simpa only [hψβ, l] using hsum_ψ
  rw [hsum_eq, mul_zero]

/-- **Saradha–Tijdeman decomposition criterion (2003)** over an arbitrary subfield `K ⊂ ℂ`
containing `{f(1), ..., f(q)}` over which `Φ_q` is irreducible: for `1 < q`, `f` `q`-periodic
with mean zero and algebraic values, `S(q, f) = 0` if and only if every `q`-smooth partial sum
`F_a = 0` (`a ∈ okadaUnits q`) and every prime-logarithm weight sum vanishes (`p ∣ q`). -/
theorem periodicHarmonicSum_eq_zero_iff_saradhaTijdeman {q : ℕ} (hq : 1 < q)
    {K : IntermediateField ℚ ℂ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q K)) :
    periodicHarmonicSum f = 0 ↔
      (∀ a ∈ okadaUnits q, okadaSmoothPartialSum q f a = 0) ∧
        ∀ p ∈ q.primeFactors, ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) = 0 := by
  classical
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  have htot0 : (q.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hq0).ne'
  constructor
  · intro hzero
    let c : DirichletCharacter ℂ q → ℂ := fun χ ↦ (q.totient : ℂ)⁻¹ *
      (∑ b ∈ okadaUnits q, χ⁻¹ (b : ZMod q) * okadaSmoothPartialSum q f b) * χ.LFunction 1
    let ΛP : ℂ := -(q : ℂ)⁻¹ * ∑ p ∈ q.primeFactors,
      (∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ)) * (Real.log p : ℂ)
    have ht_rel : ∀ t ∈ okadaUnits q,
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
          χ (t : ZMod q) * c χ + ΛP = 0 := fun t ht_mem ↦ by
      have ht : t.Coprime q := (mem_okadaUnits.mp ht_mem).2.2
      have hS :=
        periodicHarmonicSum_comp_mul_eq_zero_of_eq_zero hq ht hper hsum hfK halg hirr hzero
      have hL := periodicHarmonicSum_eq_LFunction_sub_log_prime hq (periodic_comp_mul hper)
        (by rw [sum_Icc_comp_mul hq0 ht hper, hsum])
      rw [hS] at hL
      have hSmooth_shift : ∀ χ : DirichletCharacter ℂ q,
          ∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothPartialSum q (fun n ↦ f (t * n)) a =
          χ (t : ZMod q) * ∑ b ∈ okadaUnits q, χ⁻¹ (b : ZMod q) * okadaSmoothPartialSum q f b :=
        fun χ ↦ by
          have hF : ∀ a ∈ okadaUnits q, okadaSmoothPartialSum q (fun n ↦ f (t * n)) a =
              okadaSmoothPartialSum q f (repIcc q (t * a)) := fun a _ ↦ by
            rw [okadaSmoothPartialSum_def, okadaSmoothPartialSum_def]
            exact tsum_congr fun m ↦ by
              rw [periodic_eq_of_zmod_eq hper (show ((t * (a * m.val) : ℕ) : ZMod q) =
                ((repIcc q (t * a) * m.val : ℕ) : ZMod q) by
                push_cast; rw [zmod_repIcc]; push_cast; ring)]
          have hmul_id : ∀ a ∈ okadaUnits q,
              χ⁻¹ (a : ZMod q) * okadaSmoothPartialSum q (fun n ↦ f (t * n)) a =
              χ (t : ZMod q) * (χ⁻¹ (repIcc q (t * a) : ZMod q) *
                okadaSmoothPartialSum q f (repIcc q (t * a))) := fun a ha ↦ by
            have ht_unit : IsUnit (t : ZMod q) := (ZMod.isUnit_iff_coprime t q).mpr ht
            have hinv : χ (t : ZMod q) * χ⁻¹ (repIcc q (t * a) : ZMod q) = χ⁻¹ (a : ZMod q) := by
              rw [zmod_repIcc, Nat.cast_mul, map_mul, ← mul_assoc, ← MulChar.mul_apply,
                mul_inv_cancel, MulChar.one_apply ht_unit, one_mul]
            rw [hF a ha, ← mul_assoc, hinv]
          rw [Finset.sum_congr rfl hmul_id, ← Finset.mul_sum]
          congr 1
          exact sum_repIcc_mul_eq hq0 ht (okadaUnits q)
            (fun r hr ↦ Finset.mem_Icc.mpr ⟨(mem_okadaUnits.mp hr).1, (mem_okadaUnits.mp hr).2.1⟩)
            (fun r hr ↦ repIcc_mul_mem_okadaUnits hq0 ht hr)
            (fun r hr ↦ repIcc_mul_mem_okadaUnits hq0 (unitInvNat_coprime ht) hr)
            (fun b ↦ χ⁻¹ (b : ZMod q) * okadaSmoothPartialSum q f b)
      have hWeight_shift : ∀ p ∈ q.primeFactors,
          ∑ r ∈ okadaNonUnits q, f (t * r) * (okadaWeight q r p : ℂ) =
          ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) := fun p hp ↦ by
        rw [Finset.sum_congr rfl fun r hr ↦ by
          rw [← periodic_repIcc hper (t * r),
            ← okadaWeight_repIcc_mul hq0 (pos_of_mem_okadaNonUnits hr) ht hp]]
        exact sum_repIcc_mul_eq hq0 ht (okadaNonUnits q)
          (fun r hr ↦
            Finset.mem_Icc.mpr ⟨(mem_okadaNonUnits.mp hr).1, (mem_okadaNonUnits.mp hr).2.1⟩)
          (fun r hr ↦ repIcc_mul_mem_okadaNonUnits hq0 ht hr)
          (fun r hr ↦ repIcc_mul_mem_okadaNonUnits hq0 (unitInvNat_coprime ht) hr)
          (fun r ↦ f r * (okadaWeight q r p : ℂ))
      have hL1 : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
          (∑ a ∈ okadaUnits q, χ⁻¹ (a : ZMod q) * okadaSmoothPartialSum q (fun n ↦ f (t * n)) a) *
            χ.LFunction 1 =
          (q.totient : ℂ) * ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
            χ (t : ZMod q) * c χ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [hSmooth_shift χ]; dsimp only [c]; field_simp [htot0]
      have hL2 := Finset.sum_congr rfl fun (p : ℕ) hp ↦
        congrArg (· * (Real.log p : ℂ)) (hWeight_shift p hp)
      rw [hL1, hL2] at hL
      have hnorm : (q.totient : ℂ)⁻¹ * ((q.totient : ℂ) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
            χ (t : ZMod q) * c χ) =
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
            χ (t : ZMod q) * c χ := by field_simp [htot0]
      rw [hnorm] at hL; dsimp only [ΛP]; linear_combination -hL
    have hΛP : ΛP = 0 := by
      have hsum_t : ∑ t ∈ okadaUnits q,
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
            χ (t : ZMod q) * c χ + ΛP) = 0 := Finset.sum_eq_zero fun t ht ↦ ht_rel t ht
      rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_const, card_okadaUnits hq0,
        nsmul_eq_mul] at hsum_t
      have h0_sum : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
          ∑ t ∈ okadaUnits q, χ (t : ZMod q) * c χ = 0 := Finset.sum_eq_zero fun χ hχ ↦ by
        rw [← Finset.sum_mul, sum_okadaUnits_dirichletChar hq0 χ,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hχ).2, zero_mul]
      rw [h0_sum, zero_add] at hsum_t
      exact (mul_eq_zero.mp hsum_t).resolve_left htot0
    have hprime_zero : ∀ p ∈ q.primeFactors,
        ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) = 0 := by
      have hqC0 : -(q : ℂ)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hq0.ne'))
      have hlog_sum := (mul_eq_zero.mp hΛP).resolve_left hqC0
      let ιP := ↥q.primeFactors
      have hli := Real.linearIndependent_algebraic_log_of_prime
        (fun p : ιP ↦ Nat.prime_of_mem_primeFactors p.property) Subtype.val_injective
      let βP : ιP → integralClosure ℚ ℂ := fun p ↦ ⟨∑ r ∈ okadaNonUnits q,
        f r * (okadaWeight q r p.val : ℂ), IsIntegral.sum _ fun r hr ↦
          ((halg r (Finset.mem_Icc.mpr ⟨(mem_okadaNonUnits.mp hr).1,
            (mem_okadaNonUnits.mp hr).2.1⟩)).mul (isAlgebraic_ratCast ℚ _)).isIntegral⟩
      have hrel : ∑ p : ιP, βP p • (Real.log p.val : ℂ) = 0 := by
        rw [← Finset.sum_coe_sort q.primeFactors] at hlog_sum
        simpa only [βP, Subalgebra.smul_def, smul_eq_mul] using hlog_sum
      intro p hp
      exact congrArg Subtype.val (Fintype.linearIndependent_iff.mp hli βP hrel ⟨p, hp⟩)
    have hc_zero : ∀ χ : DirichletCharacter ℂ q,
        ∑ b ∈ okadaUnits q, χ⁻¹ (b : ZMod q) * okadaSmoothPartialSum q f b = 0 := fun ψ ↦ by
      by_cases hψ : ψ = 1
      · subst hψ
        rw [Finset.sum_congr rfl fun b hb ↦ by
          have hb_u := (ZMod.isUnit_iff_coprime b q).mpr (mem_okadaUnits.mp hb).2.2
          rw [inv_one, MulChar.one_apply hb_u, one_mul]]
        exact sum_okadaUnits_okadaSmoothPartialSum_eq_zero hq0 hper hsum
      · have hsum_ψ : ∑ t ∈ okadaUnits q, ψ⁻¹ (t : ZMod q) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
              χ (t : ZMod q) * c χ = 0 := Finset.sum_eq_zero fun t ht ↦ by
          have := ht_rel t ht; rw [hΛP, add_zero] at this; rw [this, mul_zero]
        have hcollapse : ∑ t ∈ okadaUnits q, ψ⁻¹ (t : ZMod q) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
              χ (t : ZMod q) * c χ = (q.totient : ℂ) * c ψ := by
          calc ∑ t ∈ okadaUnits q, ψ⁻¹ (t : ZMod q) *
              ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
                χ (t : ZMod q) * c χ
            _ = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
                (∑ t ∈ okadaUnits q, (ψ⁻¹ * χ) (t : ZMod q)) * c χ := by
                simp_rw [Finset.mul_sum, ← mul_assoc, ← MulChar.mul_apply]
                rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul]
            _ = ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q ↦ χ ≠ 1),
                (if ψ = χ then (q.totient : ℂ) else 0) * c χ :=
                Finset.sum_congr rfl fun χ _ ↦ by
                  rw [sum_okadaUnits_dirichletChar hq0 (ψ⁻¹ * χ), inv_mul_eq_one]
            _ = (q.totient : ℂ) * c ψ := Finset.sum_eq_single ψ
                (fun χ _ hne ↦ by rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne, zero_mul])
                (fun hnot ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ ψ, hψ⟩) hnot) |>.trans
                (by simp)
        rw [hcollapse] at hsum_ψ
        have hcψ := (mul_eq_zero.mp hsum_ψ).resolve_left htot0
        have h1 :=
          (mul_eq_zero.mp hcψ).resolve_right (DirichletCharacter.LFunction_apply_one_ne_zero hψ)
        exact (mul_eq_zero.mp h1).resolve_left (inv_ne_zero htot0)
    refine ⟨fun a ha ↦ ?_, hprime_zero⟩
    have hsum_χ : ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) *
        ∑ b ∈ okadaUnits q, χ⁻¹ (b : ZMod q) * okadaSmoothPartialSum q f b = 0 :=
      Finset.sum_eq_zero fun χ _ ↦ by rw [hc_zero χ, mul_zero]
    have hswap : ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) *
        ∑ b ∈ okadaUnits q, χ⁻¹ (b : ZMod q) * okadaSmoothPartialSum q f b =
        (q.totient : ℂ) * okadaSmoothPartialSum q f a := by
      calc ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) *
          ∑ b ∈ okadaUnits q, χ⁻¹ (b : ZMod q) * okadaSmoothPartialSum q f b
        _ = ∑ b ∈ okadaUnits q, (∑ χ : DirichletCharacter ℂ q,
            χ⁻¹ (b : ZMod q) * χ (a : ZMod q)) * okadaSmoothPartialSum q f b := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ _ ↦ by ring
        _ = ∑ b ∈ okadaUnits q,
            (if (b : ZMod q) = (a : ZMod q) then (q.totient : ℂ) else 0) *
              okadaSmoothPartialSum q f b :=
          Finset.sum_congr rfl fun b hb ↦ by
            have hb_u := (ZMod.isUnit_iff_coprime b q).mpr (mem_okadaUnits.mp hb).2.2
            simp_rw [zmod_char_inv_apply _ hb_u]
            rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb_u (a : ZMod q)]
        _ = (q.totient : ℂ) * okadaSmoothPartialSum q f a := Finset.sum_eq_single a
            (fun b hb hne ↦ by
              rw [ite_eq_right_iff.mpr fun heq ↦ absurd (repIcc_inj_of_mem_Icc
                (Finset.mem_Icc.mpr ⟨(mem_okadaUnits.mp hb).1, (mem_okadaUnits.mp hb).2.1⟩)
                (Finset.mem_Icc.mpr ⟨(mem_okadaUnits.mp ha).1, (mem_okadaUnits.mp ha).2.1⟩) heq)
                hne, zero_mul])
            (fun hnot ↦ absurd ha hnot) |>.trans (by simp)
    rw [hswap] at hsum_χ
    exact (mul_eq_zero.mp hsum_χ).resolve_left htot0
  · rintro ⟨hF, hP⟩
    rw [periodicHarmonicSum_eq_LFunction_sub_log_prime hq hper hsum,
      Finset.sum_eq_zero fun χ _ ↦ by
        rw [Finset.sum_eq_zero fun a ha ↦ by rw [hF a ha, mul_zero], zero_mul],
      Finset.sum_eq_zero fun p hp ↦ by rw [hP p hp, zero_mul], mul_zero, mul_zero, sub_zero]

/-- **Okada's vanishing criterion (1982)** over an arbitrary subfield `K ⊂ ℂ` containing
`{f(1), ..., f(q)}` over which `Φ_q` is irreducible: `S(q, f) = 0` if and only if
`f(a) + ∑_{r ∈ L} f(r) A(r, a) + f(q)/φ(q) = 0` for all `a ∈ okadaUnits q` and
`∑_{r ∈ L'} f(r) ε(r, p) = 0` for all `p ∣ q`. -/
theorem periodicHarmonicSum_eq_zero_iff_okada {q : ℕ} (hq : 1 < q)
    {K : IntermediateField ℚ ℂ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q K)) :
    periodicHarmonicSum f = 0 ↔
      (∀ a ∈ okadaUnits q,
        f a + ∑ r ∈ okadaProperDivisors q, f r * (okadaCoeff q r a : ℂ) +
          f q / (q.totient : ℂ) = 0) ∧
        ∀ p ∈ q.primeFactors, ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) = 0 := by
  rw [periodicHarmonicSum_eq_zero_iff_saradhaTijdeman hq hper hsum hfK halg hirr]
  exact and_congr ⟨fun h a ha ↦ okadaSmoothPartialSum_eq_sum_okadaCoeff hq hper ha ▸ h a ha,
    fun h a ha ↦ (okadaSmoothPartialSum_eq_sum_okadaCoeff hq hper ha).symm ▸ h a ha⟩ Iff.rfl

/-- **Saradha–Tijdeman decomposition criterion** specialized to the coefficient field
`ℚ(f(1), ..., f(q))`. -/
theorem periodicHarmonicSum_eq_zero_iff_saradhaTijdeman_adjoin {q : ℕ} (hq : 1 < q)
    {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ))))) :
    periodicHarmonicSum f = 0 ↔
      (∀ a ∈ okadaUnits q, okadaSmoothPartialSum q f a = 0) ∧
        ∀ p ∈ q.primeFactors, ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) = 0 :=
  periodicHarmonicSum_eq_zero_iff_saradhaTijdeman hq hper hsum
    (fun _ ha ↦ IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem f ha)) halg hirr

/-- **Okada's vanishing criterion (1982)** specialized to the coefficient field
`ℚ(f(1), ..., f(q))`. -/
theorem periodicHarmonicSum_eq_zero_iff_okada_adjoin {q : ℕ} (hq : 1 < q)
    {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ))))) :
    periodicHarmonicSum f = 0 ↔
      (∀ a ∈ okadaUnits q,
        f a + ∑ r ∈ okadaProperDivisors q, f r * (okadaCoeff q r a : ℂ) +
          f q / (q.totient : ℂ) = 0) ∧
        ∀ p ∈ q.primeFactors, ∑ r ∈ okadaNonUnits q, f r * (okadaWeight q r p : ℂ) = 0 :=
  periodicHarmonicSum_eq_zero_iff_okada hq hper hsum
    (fun _ ha ↦ IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem f ha)) halg hirr

end OkadaCriterion

/-! ### Multiplicative Scaling Invariance, Baker–Birch–Wirsing, and Divisor Irreducibility -/

section Consequences

/-- **Multiplicative scaling invariance (Saradha–Tijdeman, 2003)**: under the hypotheses of
Okada's criterion, if `S(q, f) = 0` and `k.Coprime q`, then `S(q, fun n ↦ f (k * n)) = 0`. -/
theorem periodicHarmonicSum_comp_mul_eq_zero {q k : ℕ} (hq : 1 < q) (hk : k.Coprime q)
    {K : IntermediateField ℚ ℂ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q K)) (hzero : periodicHarmonicSum f = 0) :
    periodicHarmonicSum (fun n ↦ f (k * n)) = 0 :=
  periodicHarmonicSum_comp_mul_eq_zero_of_eq_zero hq hk hper hsum hfK halg hirr hzero

/-- **Multiplicative scaling invariance** specialized to the coefficient field
`ℚ(f(1), ..., f(q))`. -/
theorem periodicHarmonicSum_comp_mul_eq_zero_adjoin {q k : ℕ} (hq : 1 < q) (hk : k.Coprime q)
    {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ)))))
    (hzero : periodicHarmonicSum f = 0) :
    periodicHarmonicSum (fun n ↦ f (k * n)) = 0 :=
  periodicHarmonicSum_comp_mul_eq_zero hq hk hper hsum
    (fun _ ha ↦ IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem f ha)) halg hirr hzero

/-- **Baker–Birch–Wirsing non-vanishing theorem (1973)**: if `1 < q`, `f : ℕ → ℂ` is
`q`-periodic, mean-zero, algebraic-valued, not identically zero, vanishes on
`okadaProperDivisors q`, and `Φ_q` is irreducible over a subfield `K ⊂ ℂ` containing
`{f(1), ..., f(q)}`, then `periodicHarmonicSum f ≠ 0`. -/
theorem periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors {q : ℕ} (hq : 1 < q)
    {K : IntermediateField ℚ ℂ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q K)) (hne : ∃ n, f n ≠ 0)
    (hprop : ∀ r ∈ okadaProperDivisors q, f r = 0) :
    periodicHarmonicSum f ≠ 0 := by
  intro hzero
  obtain ⟨hunits, hprimes⟩ :=
    (periodicHarmonicSum_eq_zero_iff_okada hq hper hsum hfK halg hirr).mp hzero
  obtain ⟨p, hp_prime, hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have hp : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpq, by omega⟩
  have hwp_sum := hprimes p hp
  rw [okadaNonUnits_eq_insert_self hq, Finset.sum_insert (self_notMem_okadaProperDivisors q),
    Finset.sum_eq_zero fun r hr ↦ by rw [hprop r hr, zero_mul], add_zero] at hwp_sum
  have hwC_ne : (okadaWeight q q p : ℂ) ≠ 0 := by
    exact_mod_cast ((okadaWeight_pos_iff (by omega : 0 < q) hp).mpr hpq).ne'
  have hfq : f q = 0 := (mul_eq_zero.mp hwp_sum).resolve_right hwC_ne
  have hfa : ∀ a ∈ okadaUnits q, f a = 0 := fun a ha ↦ by
    have ha_eq := hunits a ha
    rw [Finset.sum_eq_zero fun r hr ↦ by rw [hprop r hr, zero_mul], add_zero, hfq, zero_div,
      add_zero] at ha_eq
    exact ha_eq
  obtain ⟨n, hn⟩ := hne
  refine hn ?_
  rw [← periodic_repIcc hper n]
  have hr := repIcc_mem_Icc (by omega : 0 < q) n
  rw [← okadaUnits_union_okadaNonUnits q, Finset.mem_union, okadaNonUnits_eq_insert_self hq,
    Finset.mem_insert] at hr
  rcases hr with ha | heq | hr_prop <;>
    [exact hfa _ ha; (rw [heq]; exact hfq); exact hprop _ hr_prop]

/-- **Baker–Birch–Wirsing transcendence theorem (1973)**: under the hypotheses of
`periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors`, `periodicHarmonicSum f` is
transcendental over `ℚ`. -/
theorem transcendental_periodicHarmonicSum_of_vanishes_on_properDivisors {q : ℕ} (hq : 1 < q)
    {K : IntermediateField ℚ ℂ} {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (hfK : ∀ a ∈ Finset.Icc 1 q, f a ∈ K)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q K)) (hne : ∃ n, f n ≠ 0)
    (hprop : ∀ r ∈ okadaProperDivisors q, f r = 0) :
    Transcendental ℚ (periodicHarmonicSum f) :=
  (eq_zero_or_transcendental_periodicHarmonicSum hq hper hsum halg).resolve_left
    (periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors
      hq hper hsum hfK halg hirr hne hprop)

/-- **Baker–Birch–Wirsing non-vanishing theorem** specialized to `ℚ(f(1), ..., f(q))`. -/
theorem periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors_adjoin {q : ℕ} (hq : 1 < q)
    {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n) (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0)
    (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ)))))
    (hne : ∃ n, f n ≠ 0) (hprop : ∀ r ∈ okadaProperDivisors q, f r = 0) :
    periodicHarmonicSum f ≠ 0 :=
  periodicHarmonicSum_ne_zero_of_vanishes_on_properDivisors hq hper hsum
    (fun _ ha ↦ IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem f ha))
    halg hirr hne hprop

/-- **Baker–Birch–Wirsing transcendence theorem** specialized to `ℚ(f(1), ..., f(q))`. -/
theorem transcendental_periodicHarmonicSum_of_vanishes_on_properDivisors_adjoin {q : ℕ}
    (hq : 1 < q) {f : ℕ → ℂ} (hper : ∀ n, f (n + q) = f n)
    (hsum : ∑ r ∈ Finset.Icc 1 q, f r = 0) (halg : ∀ a ∈ Finset.Icc 1 q, IsAlgebraic ℚ (f a))
    (hirr : Irreducible (Polynomial.cyclotomic q
      (IntermediateField.adjoin ℚ (f '' (Finset.Icc 1 q : Set ℕ)))))
    (hne : ∃ n, f n ≠ 0) (hprop : ∀ r ∈ okadaProperDivisors q, f r = 0) :
    Transcendental ℚ (periodicHarmonicSum f) :=
  transcendental_periodicHarmonicSum_of_vanishes_on_properDivisors hq hper hsum
    (fun _ ha ↦ IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem f ha))
    halg hirr hne hprop

/-- **Divisor inheritance of cyclotomic irreducibility**: for any field `K` of characteristic `0`
and positive integers `q' ∣ q`, irreducibility of `Polynomial.cyclotomic q K` implies
irreducibility of `Polynomial.cyclotomic q' K`. -/
theorem cyclotomic_irreducible_of_dvd {K : Type*} [Field K] [CharZero K] {q q' : ℕ}
    (hq' : 0 < q') (hdvd : q' ∣ q) (hirr : Irreducible (Polynomial.cyclotomic q K)) :
    Irreducible (Polynomial.cyclotomic q' K) := by
  have hq0 : 0 < q := Nat.pos_of_ne_zero fun h ↦ by
    subst h; rw [Polynomial.cyclotomic_zero] at hirr; exact hirr.not_isUnit isUnit_one
  have : NeZero q := ⟨hq0.ne'⟩
  have : NeZero q' := ⟨hq'.ne'⟩
  let L := CyclotomicField q K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : IsScalarTower ℚ K L :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (map_ratCast (algebraMap K L) r).symm
  let ζ : L := IsCyclotomicExtension.zeta q K L
  have hζ : IsPrimitiveRoot ζ q := IsCyclotomicExtension.zeta_spec q K L
  let d : ℕ := q / q'
  let ζ' : L := ζ ^ d
  have hζ' : IsPrimitiveRoot ζ' q' := hζ.pow hq0 (by rw [mul_comm, Nat.mul_div_cancel' hdvd])
  let E' : IntermediateField K L := IntermediateField.adjoin K {ζ'}
  let F : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ}
  let F' : IntermediateField ℚ L := IntermediateField.adjoin ℚ {ζ'}
  have hF_cyc : IsCyclotomicExtension {q} ℚ F :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin q ℚ L F hζ).mpr rfl
  have hF'_cyc : IsCyclotomicExtension {q'} ℚ F' :=
    (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin q' ℚ L F' hζ').mpr rfl
  have hF_fin : Module.finrank ℚ F = q.totient :=
    IsCyclotomicExtension.finrank F (Polynomial.cyclotomic.irreducible_rat hq0)
  have hF'_fin : Module.finrank ℚ F' = q'.totient :=
    IsCyclotomicExtension.finrank F' (Polynomial.cyclotomic.irreducible_rat hq')
  have hF'F : F' ≤ F := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) d))
  let Fext : IntermediateField F' L := IntermediateField.extendScalars hF'F
  have hFext_rat : Module.finrank ℚ Fext = q.totient := by
    let e : Fext ≃ₐ[ℚ] F :=
      IntermediateField.equivOfEq (IntermediateField.extendScalars_restrictScalars hF'F)
    rw [e.toLinearEquiv.finrank_eq, hF_fin]
  have hFext_eq : Fext = IntermediateField.adjoin F' {ζ} := by
    refine IntermediateField.restrictScalars_injective ℚ ?_
    rw [IntermediateField.extendScalars_restrictScalars, IntermediateField.restrictScalars_adjoin]
    exact le_antisymm
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_union_right _ rfl))))
      (IntermediateField.adjoin_le_iff.mpr (Set.union_subset hF'F
        (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self ℚ ζ))))
  have hζ_intQ : IsIntegral ℚ ζ := (hζ.isIntegral hq0).tower_top
  have hζ_intF' : IsIntegral F' ζ := hζ_intQ.tower_top
  have hζ_intE' : IsIntegral E' ζ := (hζ_intQ.tower_top : IsIntegral K ζ).tower_top
  have hζ'_intK : IsIntegral K ζ' := (hζ'.isIntegral hq').tower_top
  have htower_F : q'.totient * (minpoly F' ζ).natDegree = q.totient := by
    rw [← hF'_fin, ← IntermediateField.adjoin.finrank hζ_intF', ← hFext_eq,
      Module.finrank_mul_finrank ℚ F' Fext, hFext_rat]
  have hE'_top : IntermediateField.adjoin E' {ζ} = ⊤ := by
    refine IntermediateField.restrictScalars_injective K ?_
    rw [IntermediateField.restrictScalars_top, IntermediateField.restrictScalars_adjoin,
      ← top_le_iff, ← IntermediateField.adjoin_eq_top_of_algebra K _
        (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)]
    exact IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
      (IntermediateField.subset_adjoin K _ (Set.mem_union_right _ rfl)))
  have hE'L_fin : Module.finrank E' L = (minpoly E' ζ).natDegree := by
    rw [← IntermediateField.finrank_top' (F := E'), ← hE'_top]
    exact IntermediateField.adjoin.finrank hζ_intE'
  have hF'E' : F' ≤ E'.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr
    (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self K ζ'))
  let ι : F' →+* E' := (IntermediateField.inclusion hF'E').toRingHom
  have hι_eval : Polynomial.aeval ζ ((minpoly F' ζ).map ι) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap E' L).comp ι = algebraMap F' L from by ext; rfl,
      ← Polynomial.aeval_def, minpoly.aeval F' ζ]
  have hdeg_le : (minpoly E' ζ).natDegree ≤ (minpoly F' ζ).natDegree :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd E' ζ hι_eval)
      ((minpoly.monic hζ_intF').map ι).ne_zero).trans Polynomial.natDegree_map_le
  have hprod_le : q.totient ≤ (minpoly K ζ').natDegree * (minpoly F' ζ).natDegree := by
    calc q.totient = Module.finrank K L := (IsCyclotomicExtension.finrank L hirr).symm
      _ = Module.finrank K E' * Module.finrank E' L := (Module.finrank_mul_finrank K E' L).symm
      _ = (minpoly K ζ').natDegree * (minpoly E' ζ).natDegree := by
          rw [IntermediateField.adjoin.finrank hζ'_intK, hE'L_fin]
      _ ≤ (minpoly K ζ').natDegree * (minpoly F' ζ).natDegree := Nat.mul_le_mul_left _ hdeg_le
  have htot_le : q'.totient ≤ (minpoly K ζ').natDegree := by
    have hmul : q'.totient * q.totient ≤ (minpoly K ζ').natDegree * q.totient :=
      (Nat.mul_le_mul_left _ hprod_le).trans_eq (by rw [← htower_F]; ring)
    exact Nat.le_of_mul_le_mul_right hmul (Nat.totient_pos.mpr hq0)
  have hmin_dvd : minpoly K ζ' ∣ Polynomial.cyclotomic q' K := by
    refine minpoly.dvd K ζ' ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
      ← Polynomial.IsRoot.def]
    exact hζ'.isRoot_cyclotomic hq'
  rw [Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hζ'_intK)
    (Polynomial.cyclotomic.monic q' K) hmin_dvd
    (by simpa [Polynomial.natDegree_cyclotomic] using htot_le)]
  exact minpoly.irreducible hζ'_intK

/-- **Field-homomorphism descent of cyclotomic irreducibility**: if `φ : K₁ →+* K₂` is a ring
homomorphism between fields and `Polynomial.cyclotomic q K₂` is irreducible, then
`Polynomial.cyclotomic q K₁` is irreducible. -/
theorem cyclotomic_irreducible_of_ringHom {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    (φ : K₁ →+* K₂) {q : ℕ} (hirr : Irreducible (Polynomial.cyclotomic q K₂)) :
    Irreducible (Polynomial.cyclotomic q K₁) :=
  Polynomial.Monic.irreducible_of_irreducible_map φ (Polynomial.cyclotomic q K₁)
    (Polynomial.cyclotomic.monic q K₁) (by rwa [Polynomial.map_cyclotomic])

/-- **Subfield inheritance of cyclotomic irreducibility**: if `K₁ ≤ K₂` in `IntermediateField F E`
and `Polynomial.cyclotomic q K₂` is irreducible, then `Polynomial.cyclotomic q K₁` is
irreducible. -/
theorem cyclotomic_irreducible_of_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {K₁ K₂ : IntermediateField F E} (hK : K₁ ≤ K₂) {q : ℕ}
    (hirr : Irreducible (Polynomial.cyclotomic q K₂)) :
    Irreducible (Polynomial.cyclotomic q K₁) :=
  cyclotomic_irreducible_of_ringHom (IntermediateField.inclusion hK).toRingHom hirr

end Consequences

end PaperLib.NumberTheory
