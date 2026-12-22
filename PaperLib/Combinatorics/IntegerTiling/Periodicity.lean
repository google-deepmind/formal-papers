module

public import PaperLib.Combinatorics.IntegerTiling.Tijdeman

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodic Integer Tilings: Newman's Periodicity Theorem, Fundamental Periods, and Mask Polynomials

This module establishes the integer-tiling foundations bridging translational tilings
$A \oplus T = \mathbb{Z}$ with cyclic tilings of $\mathbb{Z}/M\mathbb{Z}$: integer periodicity and
the fundamental period of subsets $T \subseteq \mathbb{Z}$, the fundamental-period formula for
periodic lifts `ZMod.periodicComplement M B`, Newman's pigeonhole periodicity theorem (Lemma 1.2 of
Coven–Meyerowitz), integer mask polynomials $A(X) = \sum_{a \in A} X^a \in \mathbb{Z}[X]$, and
Coven–Meyerowitz Lemma 2.1 showing that every prime-power cyclotomic divisor of $A(X)$ divides every
period of $T$.

## Main declarations

* `Int.IsPeriod`, `Int.isPeriod_gcd`, `Int.fundamentalPeriod`, `Int.isPeriod_fundamentalPeriod`,
  `Int.fundamentalPeriod_dvd_of_isPeriod`, `Int.fundamentalPeriod_eq_iff`: integer periods of
  subsets $T \subseteq \mathbb{Z}$, closure under $\gcd$, and the minimal positive period.
* `ZMod.isPeriod_periodicComplement`, `ZMod.isPeriod_periodicComplement_iff_vadd`,
  `ZMod.fundamentalPeriod_periodicComplement_eq`,
  `ZMod.fundamentalPeriod_periodicComplement_eq_self_iff`, `ZMod.periodicComplement_eq_iff`,
  `ZMod.IsTiling.isComplement_of_injOn_periodicComplement`: periods and exact fundamental-period
  formulas for `ZMod.periodicComplement M B` in terms of the translation stabilizer of
  $B \subseteq \mathbb{Z}/M\mathbb{Z}$, plus lifting general injective tiles to $\mathbb{Z}$.
* `AddSubgroup.IsComplement.vadd_left`, `AddSubgroup.IsComplement.vadd_right`,
  `AddSubgroup.IsComplement.exists_isPeriod_of_finset`,
  `AddSubgroup.IsComplement.fundamentalPeriod_pos_of_finset`,
  `AddSubgroup.IsComplement.isPeriod_fundamentalPeriod_of_finset`,
  `AddSubgroup.IsComplement.card_eq_of_eq_right`: translation invariance, Newman's periodicity
  theorem for finite-tile tilings $A \oplus T = \mathbb{Z}$, and uniqueness of tile cardinality.
* `Int.maskPoly`, `Int.X_pow_sub_one_dvd_maskPoly_sub_setMaskPoly`,
  `Int.cyclotomic_dvd_maskPoly_iff_setMaskPoly`, `Int.cyclotomic_dvd_isPeriod_of_isPrimePow`,
  `Int.cyclotomic_dvd_fundamentalPeriod_of_isPrimePow`, `Int.primePowCyclotomicDivisors_image_eq`:
  integer mask polynomials, congruence reduction modulo $X^M - 1$, and Coven–Meyerowitz Lemma 2.1.
* `Int.exists_fundamentalPeriod_periodicComplement_eq_twelve`,
  `Int.exists_fundamentalPeriod_periodicComplement_zmod_twelve_eq_four`,
  `Int.exists_cyclotomic_dvd_not_dvd_period_of_not_isPrimePow`: concrete `[Nontrivial]` positive,
  proper-subperiod, and prime-power sharpness witnesses.
-/

@[expose] public section

open Polynomial
open scoped Pointwise

/-! ### Integer Periodicity and Fundamental Periods -/

namespace Int

section Periodicity

/-- A positive natural number $N > 0$ is a period of $T \subseteq \mathbb{Z}$ if
$t + N \in T \iff t \in T$ for all $t \in \mathbb{Z}$. -/
def IsPeriod (T : Set ℤ) (N : ℕ) : Prop :=
  0 < N ∧ ∀ t : ℤ, t + (N : ℤ) ∈ T ↔ t ∈ T

theorem isPeriod_def (T : Set ℤ) (N : ℕ) :
    IsPeriod T N = (0 < N ∧ ∀ t : ℤ, t + (N : ℤ) ∈ T ↔ t ∈ T) := rfl

@[grind =]
theorem isPeriod_iff {T : Set ℤ} {N : ℕ} :
    IsPeriod T N ↔ 0 < N ∧ ∀ t : ℤ, t + (N : ℤ) ∈ T ↔ t ∈ T := Iff.rfl

/-- Every period of $T \subseteq \mathbb{Z}$ is strictly positive. -/
theorem isPeriod_pos {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) : 0 < N := h.1

@[simp]
theorem not_isPeriod_zero (T : Set ℤ) : ¬ IsPeriod T 0 := fun h ↦ Nat.lt_irrefl 0 h.1

/-- Membership invariance under shifting by a period $N$ of $T$. -/
theorem isPeriod_add_mem_iff {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) (t : ℤ) :
    t + (N : ℤ) ∈ T ↔ t ∈ T := h.2 t

/-- Membership invariance under shifting by any integer multiple of a period $N$ of $T$. -/
theorem isPeriod_add_mul_mem_iff {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) (t k : ℤ) :
    t + (N : ℤ) * k ∈ T ↔ t ∈ T := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show t + (N : ℤ) * (↑k + 1) = (t + (N : ℤ) * ↑k) + (N : ℤ) by ring, h.2, ih]
  | pred k ih =>
    have hstep := (h.2 (t + (N : ℤ) * (-↑k - 1))).symm
    rw [show t + (N : ℤ) * (-↑k - 1) + (N : ℤ) = t + (N : ℤ) * (-↑k) by ring] at hstep
    exact hstep.trans ih

/-- Any positive multiple of a period of $T$ is again a period of $T$. -/
theorem isPeriod_mul {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) {k : ℕ} (hk : 0 < k) :
    IsPeriod T (N * k) :=
  ⟨Nat.mul_pos h.1 hk, fun t ↦ by rw [Nat.cast_mul]; exact isPeriod_add_mul_mem_iff h t k⟩

/-- If $M$ and $N$ are periods of $T \subseteq \mathbb{Z}$, then $\gcd(M, N)$ is also a period of
$T$. -/
theorem isPeriod_gcd {T : Set ℤ} {M N : ℕ} (hM : IsPeriod T M) (hN : IsPeriod T N) :
    IsPeriod T (Nat.gcd M N) :=
  ⟨Nat.gcd_pos_of_pos_left N hM.1, fun t ↦ by
    rw [show ((M.gcd N : ℕ) : ℤ) = Int.gcd (M : ℤ) (N : ℤ) from rfl, Int.gcd_eq_gcd_ab,
      ← add_assoc, isPeriod_add_mul_mem_iff hN, isPeriod_add_mul_mem_iff hM]⟩

/-- Translating $T \subseteq \mathbb{Z}$ preserves periods. -/
theorem isPeriod_vadd {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) (c : ℤ) : IsPeriod (c +ᵥ T) N :=
  ⟨h.1, fun t ↦ by
    simp only [Set.mem_vadd_set, vadd_eq_add]
    refine ⟨fun ⟨s, hs, hst⟩ ↦ ⟨s - N, ?_, by linarith⟩,
      fun ⟨s, hs, hst⟩ ↦ ⟨s + N, (h.2 s).mpr hs, by linarith⟩⟩
    rw [show s - (N : ℤ) = s + (N : ℤ) * (-1) by ring]
    exact (isPeriod_add_mul_mem_iff h s (-1)).mpr hs⟩

@[simp, grind =]
theorem isPeriod_vadd_iff {c : ℤ} {T : Set ℤ} {N : ℕ} :
    IsPeriod (c +ᵥ T) N ↔ IsPeriod T N :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using isPeriod_vadd h (-c), fun h ↦ isPeriod_vadd h c⟩

/-- Negating $T \subseteq \mathbb{Z}$ preserves periods. -/
theorem isPeriod_neg {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) : IsPeriod (-T) N :=
  ⟨h.1, fun t ↦ by
    simp only [Set.mem_neg, show -(t + (N : ℤ)) = -t + (N : ℤ) * (-1) by ring]
    exact isPeriod_add_mul_mem_iff h (-t) (-1)⟩

@[simp, grind =]
theorem isPeriod_neg_iff {T : Set ℤ} {N : ℕ} : IsPeriod (-T) N ↔ IsPeriod T N :=
  ⟨fun h ↦ by simpa using isPeriod_neg h, fun h ↦ isPeriod_neg h⟩

/-- The fundamental (minimal positive) period of $T \subseteq \mathbb{Z}$, defaulting to $0$ if
$T$ is aperiodic. -/
noncomputable def fundamentalPeriod (T : Set ℤ) : ℕ :=
  sInf {N : ℕ | IsPeriod T N}

theorem fundamentalPeriod_def (T : Set ℤ) :
    fundamentalPeriod T = sInf {N : ℕ | IsPeriod T N} :=
  rfl

/-- Whenever $T \subseteq \mathbb{Z}$ admits at least one period, `fundamentalPeriod T` is itself
a period of $T$. -/
theorem isPeriod_fundamentalPeriod {T : Set ℤ} (h : ∃ N : ℕ, IsPeriod T N) :
    IsPeriod T (fundamentalPeriod T) :=
  Nat.sInf_mem (s := {N : ℕ | IsPeriod T N}) h

/-- Whenever $T \subseteq \mathbb{Z}$ admits a period, `fundamentalPeriod T` is positive. -/
theorem fundamentalPeriod_pos {T : Set ℤ} (h : ∃ N : ℕ, IsPeriod T N) :
    0 < fundamentalPeriod T :=
  (isPeriod_fundamentalPeriod h).1

/-- Membership invariance under shifting by `fundamentalPeriod T` for periodic sets $T$. -/
theorem add_fundamentalPeriod_mem_iff {T : Set ℤ} (h : ∃ N : ℕ, IsPeriod T N) (t : ℤ) :
    t + (fundamentalPeriod T : ℤ) ∈ T ↔ t ∈ T :=
  (isPeriod_fundamentalPeriod h).2 t

/-- Every period of $T \subseteq \mathbb{Z}$ is a multiple of `fundamentalPeriod T`. -/
theorem fundamentalPeriod_dvd_of_isPeriod {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) :
    fundamentalPeriod T ∣ N := by
  have hfp : IsPeriod T (fundamentalPeriod T) := isPeriod_fundamentalPeriod ⟨N, h⟩
  have hgcd : IsPeriod T (Nat.gcd (fundamentalPeriod T) N) := isPeriod_gcd hfp h
  have heq : fundamentalPeriod T = Nat.gcd (fundamentalPeriod T) N :=
    le_antisymm (Nat.sInf_le hgcd) (Nat.le_of_dvd hfp.1 (Nat.gcd_dvd_left _ _))
  exact heq ▸ Nat.gcd_dvd_right _ _

/-- Every period of $T \subseteq \mathbb{Z}$ is at least `fundamentalPeriod T`. -/
theorem fundamentalPeriod_le_of_isPeriod {T : Set ℤ} {N : ℕ} (h : IsPeriod T N) :
    fundamentalPeriod T ≤ N :=
  Nat.le_of_dvd h.1 (fundamentalPeriod_dvd_of_isPeriod h)

/-- Characterization of `fundamentalPeriod T = N` for $N > 0$: $N$ is a period of $T$ and divides
every period of $T$. -/
theorem fundamentalPeriod_eq_iff {T : Set ℤ} {N : ℕ} (hN : 0 < N) :
    fundamentalPeriod T = N ↔ IsPeriod T N ∧ ∀ M : ℕ, IsPeriod T M → N ∣ M := by
  refine ⟨fun h ↦ ?_, fun ⟨hper, hdvd⟩ ↦ ?_⟩
  · have hex : ∃ M : ℕ, IsPeriod T M := by
      by_contra hempty
      have hset : {M : ℕ | IsPeriod T M} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun M hM ↦ hempty ⟨M, hM⟩
      rw [fundamentalPeriod_def, hset, Nat.sInf_empty] at h
      lia
    exact ⟨h ▸ isPeriod_fundamentalPeriod hex, fun M hM ↦ h ▸ fundamentalPeriod_dvd_of_isPeriod hM⟩
  · exact Nat.dvd_antisymm (fundamentalPeriod_dvd_of_isPeriod hper)
      (hdvd _ (isPeriod_fundamentalPeriod ⟨N, hper⟩))

/-- Sufficient condition for `fundamentalPeriod T = N`: $N$ is a period of $T$ dividing all other
periods of $T$. -/
theorem fundamentalPeriod_eq_of_dvd {T : Set ℤ} {N : ℕ} (hN : IsPeriod T N)
    (hdvd : ∀ M : ℕ, IsPeriod T M → N ∣ M) : fundamentalPeriod T = N :=
  (fundamentalPeriod_eq_iff hN.1).mpr ⟨hN, hdvd⟩

@[simp, grind =]
theorem fundamentalPeriod_vadd (c : ℤ) (T : Set ℤ) :
    fundamentalPeriod (c +ᵥ T) = fundamentalPeriod T := by
  simp only [fundamentalPeriod_def, isPeriod_vadd_iff]

@[simp, grind =]
theorem fundamentalPeriod_neg (T : Set ℤ) : fundamentalPeriod (-T) = fundamentalPeriod T := by
  simp only [fundamentalPeriod_def, isPeriod_neg_iff]

end Periodicity

end Int

namespace ZMod

section PeriodicComplementPeriod

variable {M : ℕ}

/-- For $M \ne 0$, `periodicComplement M B` is $M$-periodic. -/
theorem isPeriod_periodicComplement [NeZero M] (B : Finset (ZMod M)) :
    Int.IsPeriod (periodicComplement M B) M :=
  ⟨NeZero.pos M, add_period_mem_periodicComplement_iff B⟩

/-- For $M \ne 0$, the fundamental period of `periodicComplement M B` divides $M$. -/
theorem fundamentalPeriod_periodicComplement_dvd [NeZero M] (B : Finset (ZMod M)) :
    Int.fundamentalPeriod (periodicComplement M B) ∣ M :=
  Int.fundamentalPeriod_dvd_of_isPeriod (isPeriod_periodicComplement B)

/-- For $M \ne 0$ and $d > 0$, $d$ is a period of `periodicComplement M B` if and only if
$B \subseteq \mathbb{Z}/M\mathbb{Z}$ is invariant under translation by
$(d : \mathbb{Z}/M\mathbb{Z})$. -/
theorem isPeriod_periodicComplement_iff_vadd [NeZero M] {B : Finset (ZMod M)} {d : ℕ}
    (hd : 0 < d) :
    Int.IsPeriod (periodicComplement M B) d ↔ (d : ZMod M) +ᵥ B = B := by
  rw [Int.isPeriod_iff]
  simp_rw [mem_periodicComplement_iff, Int.cast_add, Int.cast_natCast]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hvadd ↦ ⟨hd, fun t ↦ ?_⟩⟩
  · ext x
    rw [Finset.mem_vadd_finset]
    refine ⟨fun ⟨b, hb, hbx⟩ ↦ ?_, fun hx ↦ ⟨x - (d : ZMod M), ?_, by simp⟩⟩
    · rw [← hbx, vadd_eq_add, add_comm]
      simpa using (h (b.val : ℤ)).mpr (by simpa using hb)
    · have ht := h ((x - (d : ZMod M)).val : ℤ)
      simp only [Int.cast_natCast, natCast_zmod_val, sub_add_cancel] at ht
      exact ht.mp hx
  · refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
    · have hmem' : (d : ZMod M) + (t : ZMod M) ∈ (d : ZMod M) +ᵥ B := by rwa [hvadd, add_comm]
      rcases Finset.mem_vadd_finset.mp hmem' with ⟨b, hb, hba⟩
      rwa [← add_left_cancel hba]
    · have hmem' : (d : ZMod M) + (t : ZMod M) ∈ (d : ZMod M) +ᵥ B :=
        Finset.mem_vadd_finset.mpr ⟨(t : ZMod M), hmem, rfl⟩
      rw [hvadd, add_comm] at hmem'
      exact hmem'

private lemma periodStabilizer_eq_grid [NeZero M] (B : Finset (ZMod M)) :
    (Finset.univ.filter fun h : ZMod M ↦ h +ᵥ B = B) =
      grid (0 : ZMod M) (Int.fundamentalPeriod (periodicComplement M B)) := by
  set p := Int.fundamentalPeriod (periodicComplement M B)
  have hp_per : Int.IsPeriod (periodicComplement M B) p :=
    Int.isPeriod_fundamentalPeriod ⟨M, isPeriod_periodicComplement B⟩
  have hpM : p ∣ M := fundamentalPeriod_periodicComplement_dvd B
  have hp_vadd : (p : ZMod M) +ᵥ B = B := (isPeriod_periodicComplement_iff_vadd hp_per.1).mp hp_per
  have hvadd_nsmul : ∀ (n : ℕ), ((n : ZMod M) * (p : ZMod M)) +ᵥ B = B := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (((n + 1 : ℕ) : ZMod M) * (p : ZMod M)) =
          (p : ZMod M) + (n : ZMod M) * (p : ZMod M) := by push_cast; ring
      rw [heq, add_vadd, ih, hp_vadd]
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_grid_iff_dvd_val_sub hpM, zero_sub]
  refine ⟨fun hh ↦ ?_, fun hp_dvd ↦ ?_⟩
  · by_cases h0 : h = 0
    · subst h0; simp
    · have hpos : 0 < h.val := Nat.pos_of_ne_zero fun hz ↦ h0 ((val_eq_zero h).mp hz)
      have hh_per : Int.IsPeriod (periodicComplement M B) h.val :=
        (isPeriod_periodicComplement_iff_vadd hpos).mpr (by simpa using hh)
      have hp_dvd_h : p ∣ h.val := Int.fundamentalPeriod_dvd_of_isPeriod hh_per
      rw [← ZMod.natCast_eq_zero_iff, natCast_val_eq_castHom hpM, map_neg, neg_eq_zero,
        ← natCast_val_eq_castHom hpM, ZMod.natCast_eq_zero_iff]
      exact hp_dvd_h
  · have hp_dvd_h : p ∣ h.val := by
      rw [← ZMod.natCast_eq_zero_iff, natCast_val_eq_castHom hpM]
      have hz : ((-h).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
      rwa [natCast_val_eq_castHom hpM, map_neg, neg_eq_zero] at hz
    rcases hp_dvd_h with ⟨n, hn⟩
    rw [show h = (n : ZMod M) * (p : ZMod M) by rw [← natCast_zmod_val h, hn, Nat.cast_mul,
      mul_comm]]
    exact hvadd_nsmul n

/-- The order of the translation stabilizer $\{h \in \mathbb{Z}/M\mathbb{Z} : h +ᵥ B = B\}$ divides
$M$ (for $M \ne 0$). -/
theorem card_filter_vadd_eq_dvd [NeZero M] (B : Finset (ZMod M)) :
    (Finset.univ.filter fun h : ZMod M ↦ h +ᵥ B = B).card ∣ M := by
  rw [periodStabilizer_eq_grid B, card_grid 0 (fundamentalPeriod_periodicComplement_dvd B)]
  exact Nat.div_dvd_of_dvd (fundamentalPeriod_periodicComplement_dvd B)

/-- Exact formula for the fundamental period of `periodicComplement M B` ($M \ne 0$):
$\mathrm{fundamentalPeriod}(\mathrm{periodicComplement}(M, B)) =$
$M / |\{h \in \mathbb{Z}/M\mathbb{Z} : h +ᵥ B = B\}|$. -/
theorem fundamentalPeriod_periodicComplement_eq [NeZero M] (B : Finset (ZMod M)) :
    Int.fundamentalPeriod (periodicComplement M B) =
      M / (Finset.univ.filter fun h : ZMod M ↦ h +ᵥ B = B).card := by
  rw [periodStabilizer_eq_grid B, card_grid 0 (fundamentalPeriod_periodicComplement_dvd B),
    Nat.div_div_self (fundamentalPeriod_periodicComplement_dvd B) (NeZero.ne M)]

/-- Prime-divisor characterization of maximal fundamental period $M$:
$\mathrm{fundamentalPeriod}(\mathrm{periodicComplement}(M, B)) = M$ if and only if no shift
$(M / q) \bmod M$ ($q$ prime dividing $M$) fixes $B$. -/
theorem fundamentalPeriod_periodicComplement_eq_self_iff [NeZero M] (B : Finset (ZMod M)) :
    Int.fundamentalPeriod (periodicComplement M B) = M ↔
      ∀ q : ℕ, q.Prime → q ∣ M → ((M / q : ℕ) : ZMod M) +ᵥ B ≠ B := by
  set p := Int.fundamentalPeriod (periodicComplement M B)
  have hp_per : Int.IsPeriod (periodicComplement M B) p :=
    Int.isPeriod_fundamentalPeriod ⟨M, isPeriod_periodicComplement B⟩
  have hpM : p ∣ M := fundamentalPeriod_periodicComplement_dvd B
  refine ⟨fun hp_eq q hq hqM hvadd ↦ ?_, fun hq_ne ↦ ?_⟩
  · have hdiv_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hqM) hq.pos
    have hper_q : Int.IsPeriod (periodicComplement M B) (M / q) :=
      (isPeriod_periodicComplement_iff_vadd hdiv_pos).mpr hvadd
    have hdvd : p ∣ M / q := Int.fundamentalPeriod_dvd_of_isPeriod hper_q
    rw [hp_eq] at hdvd
    exact absurd (Nat.le_of_dvd hdiv_pos hdvd) (not_le.mpr (Nat.div_lt_self (NeZero.pos M)
      hq.one_lt))
  · by_contra hp_ne
    obtain ⟨k, hk⟩ := hpM
    have hk_gt1 : 1 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | _
      · simp [NeZero.ne M] at hk
      · rcases eq_or_ne k 1 with rfl | _
        · exact absurd (by simpa using hk.symm) hp_ne
        · lia
    set q := k.minFac
    have hq : q.Prime := Nat.minFac_prime hk_gt1.ne'
    have hqk : q ∣ k := Nat.minFac_dvd k
    have hqM : q ∣ M := ⟨p * (k / q), by
      calc M = p * k := hk
        _ = p * (q * (k / q)) := by rw [Nat.mul_div_cancel' hqk]
        _ = q * (p * (k / q)) := by ring⟩
    have hdiv_pos : 0 < M / q := Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) hqM) hq.pos
    have hk_div_pos : 0 < k / q := Nat.div_pos (Nat.le_of_dvd (by lia) hqk) hq.pos
    have hMq_eq : M / q = p * (k / q) := by
      conv_lhs => rw [hk]
      exact Nat.mul_div_assoc p hqk
    have hper_Mq : Int.IsPeriod (periodicComplement M B) (M / q) := by
      rw [hMq_eq]; exact Int.isPeriod_mul hp_per hk_div_pos
    exact hq_ne q hq hqM ((isPeriod_periodicComplement_iff_vadd hdiv_pos).mp hper_Mq)

/-- For $M \ne 0$, `periodicComplement M` is injective on subsets of $\mathbb{Z}/M\mathbb{Z}$. -/
@[simp, grind =]
theorem periodicComplement_eq_iff [NeZero M] {B₁ B₂ : Finset (ZMod M)} :
    periodicComplement M B₁ = periodicComplement M B₂ ↔ B₁ = B₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  ext x
  have hx := congrArg (fun S : Set ℤ ↦ (x.val : ℤ) ∈ S) h
  simpa [mem_periodicComplement_iff] using hx

/-- Lifting an arbitrary finite integer tile $A \subset \mathbb{Z}$ that injects modulo $M$ and
tiles $\mathbb{Z}/M\mathbb{Z}$ with $B$ yields a translational tiling
$A \oplus \mathrm{periodicComplement}(M, B) = \mathbb{Z}$. -/
theorem IsTiling.isComplement_of_injOn_periodicComplement [NeZero M] {A : Finset ℤ}
    {B : Finset (ZMod M)} (hinj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A)
    (h : IsTiling (A.image fun a : ℤ ↦ (a : ZMod M)) B) :
    AddSubgroup.IsComplement (A : Set ℤ) (periodicComplement M B) := by
  rw [AddSubgroup.isComplement_iff_existsUnique]
  rw [isTiling_iff_existsUnique] at h
  intro n
  obtain ⟨⟨a0, b⟩, ⟨hab, hsum⟩, huniq⟩ := h (n : ZMod M)
  rcases Finset.mem_product.mp hab with ⟨ha0, hb⟩
  rcases Finset.mem_image.mp ha0 with ⟨a, ha, rfl⟩
  set t : ℤ := n - a
  have ht_cast : (t : ZMod M) = b := by
    dsimp only [t]; dsimp only at hsum; rw [Int.cast_sub, ← hsum, add_sub_cancel_left]
  have ht : t ∈ periodicComplement M B := mem_periodicComplement_iff.mpr (ht_cast ▸ hb)
  refine ⟨(⟨a, Finset.mem_coe.mpr ha⟩, ⟨t, ht⟩), add_sub_cancel a n, ?_⟩
  rintro ⟨⟨a', ha'⟩, ⟨t', ht'⟩⟩ hsum'
  have ha'_im : (a' : ZMod M) ∈ A.image fun a : ℤ ↦ (a : ZMod M) :=
    Finset.mem_image_of_mem _ (Finset.mem_coe.mp ha')
  have hsum_mod : (a' : ZMod M) + (t' : ZMod M) = (n : ZMod M) := by
    simpa using congrArg (Int.cast : ℤ → ZMod M) hsum'
  have heq := huniq ((a' : ZMod M), (t' : ZMod M))
    ⟨Finset.mem_product.mpr ⟨ha'_im, mem_periodicComplement_iff.mp ht'⟩, hsum_mod⟩
  have ha_eq : a' = a := hinj (Finset.mem_coe.mp ha') ha (Prod.ext_iff.mp heq).1
  subst ha_eq
  exact Prod.ext rfl (Subtype.ext (by dsimp [t]; linarith [hsum']))

end PeriodicComplementPeriod

end ZMod

/-! ### Translation Invariance and Newman's Periodicity Theorem -/

namespace AddSubgroup

section TranslationAndNewman

/-- Translating the left factor preserves `AddSubgroup.IsComplement`. -/
theorem IsComplement.vadd_left {G : Type*} [AddGroup G] {S T : Set G}
    (h : IsComplement S T) (c : G) : IsComplement (c +ᵥ S) T := by
  rw [isComplement_iff_existsUnique] at h ⊢
  intro g
  obtain ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, hsum, huniq⟩ := h (-c + g)
  refine ⟨(⟨c + s, Set.vadd_mem_vadd_set hs⟩, ⟨t, ht⟩), by dsimp only; rw [add_assoc, hsum,
    add_neg_cancel_left], ?_⟩
  rintro ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ hsum'
  rcases Set.mem_vadd_set.mp hs' with ⟨s₀, hs₀, rfl⟩
  have hsum₀ : s₀ + t' = -c + g := by
    dsimp only [vadd_eq_add] at hsum'; rw [← hsum', ← add_assoc, neg_add_cancel_left]
  have heq := huniq (⟨s₀, hs₀⟩, ⟨t', ht'⟩) hsum₀
  have hs_eq : s₀ = s := congrArg Subtype.val (Prod.ext_iff.mp heq).1
  have ht_eq : t' = t := congrArg Subtype.val (Prod.ext_iff.mp heq).2
  exact Prod.ext (Subtype.ext (by simp [vadd_eq_add, hs_eq])) (Subtype.ext ht_eq)

/-- Translating the right factor preserves `AddSubgroup.IsComplement` in an abelian group. -/
theorem IsComplement.vadd_right {G : Type*} [AddCommGroup G] {S T : Set G}
    (h : IsComplement S T) (c : G) : IsComplement S (c +ᵥ T) := by
  rw [isComplement_iff_existsUnique] at h ⊢
  intro g
  obtain ⟨⟨⟨s, hs⟩, ⟨t, ht⟩⟩, hsum, huniq⟩ := h (g - c)
  refine ⟨(⟨s, hs⟩, ⟨c + t, Set.vadd_mem_vadd_set ht⟩), by dsimp only; rw [← add_comm t c,
    ← add_assoc, hsum, sub_add_cancel], ?_⟩
  rintro ⟨⟨s', hs'⟩, ⟨t', ht'⟩⟩ hsum'
  rcases Set.mem_vadd_set.mp ht' with ⟨t₀, ht₀, rfl⟩
  have hsum₀ : s' + t₀ = g - c := by
    dsimp only [vadd_eq_add] at hsum'
    rw [eq_sub_iff_add_eq, add_assoc, add_comm t₀ c]
    exact hsum'
  have heq := huniq (⟨s', hs'⟩, ⟨t₀, ht₀⟩) hsum₀
  have hs_eq : s' = s := congrArg Subtype.val (Prod.ext_iff.mp heq).1
  have ht_eq : t₀ = t := congrArg Subtype.val (Prod.ext_iff.mp heq).2
  exact Prod.ext (Subtype.ext hs_eq) (Subtype.ext (by simp [vadd_eq_add, ht_eq]))

@[simp, grind =]
theorem isComplement_vadd_left_iff {G : Type*} [AddGroup G] (c : G) (S T : Set G) :
    IsComplement (c +ᵥ S) T ↔ IsComplement S T :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_left (-c), fun h ↦ h.vadd_left c⟩

@[simp, grind =]
theorem isComplement_vadd_right_iff {G : Type*} [AddCommGroup G] (c : G) (S T : Set G) :
    IsComplement S (c +ᵥ T) ↔ IsComplement S T :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_right (-c), fun h ↦ h.vadd_right c⟩

private lemma newman_window_step_right {A : Finset ℤ} {T : Set ℤ}
    (h : IsComplement (A : Set ℤ) T) (hAne : A.Nonempty) (x : ℤ) :
    x + (A.max' hAne - A.min' hAne) ∈ T ↔
      ¬ ∃ a ∈ A, a ≠ A.min' hAne ∧ x + (A.max' hAne - a) ∈ T := by
  set aMin := A.min' hAne
  set aMax := A.max' hAne
  refine ⟨fun hxD ⟨a, ha, hne, hxt⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hpair := h.1 (a₁ := (⟨a, Finset.mem_coe.mpr ha⟩, ⟨x + (aMax - a), hxt⟩))
      (a₂ := (⟨aMin, Finset.mem_coe.mpr (A.min'_mem hAne)⟩, ⟨x + (aMax - aMin), hxD⟩))
      (by dsimp only; ring)
    exact hne (congrArg Subtype.val (Prod.ext_iff.mp hpair).1)
  · obtain ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, hsum, _⟩ := h.existsUnique (x + aMax)
    have haA : a ∈ A := Finset.mem_coe.mp ha
    by_cases ha_eq : a = aMin
    · have ht_eq : t = x + (aMax - aMin) := by dsimp only at hsum; linarith
      rwa [← ht_eq]
    · exact absurd ⟨a, haA, ha_eq, by rwa [show x + (aMax - a) = t by dsimp only at hsum; linarith]⟩
        hnot

private lemma newman_window_step_left {A : Finset ℤ} {T : Set ℤ}
    (h : IsComplement (A : Set ℤ) T) (hAne : A.Nonempty) (x : ℤ) :
    x - 1 ∈ T ↔ ¬ ∃ a ∈ A, a ≠ A.max' hAne ∧ x + (A.max' hAne - a - 1) ∈ T := by
  set aMax := A.max' hAne
  refine ⟨fun hx1 ⟨a, ha, hne, hxt⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · have hpair := h.1 (a₁ := (⟨a, Finset.mem_coe.mpr ha⟩, ⟨x + (aMax - a - 1), hxt⟩))
      (a₂ := (⟨aMax, Finset.mem_coe.mpr (A.max'_mem hAne)⟩, ⟨x - 1, hx1⟩))
      (by dsimp only; ring)
    exact hne (congrArg Subtype.val (Prod.ext_iff.mp hpair).1)
  · obtain ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, hsum, _⟩ := h.existsUnique (x - 1 + aMax)
    have haA : a ∈ A := Finset.mem_coe.mp ha
    by_cases ha_eq : a = aMax
    · have ht_eq : t = x - 1 := by dsimp only at hsum; linarith
      rwa [← ht_eq]
    · exact absurd ⟨a, haA, ha_eq, by
        rwa [show x + (aMax - a - 1) = t by dsimp only at hsum; linarith]⟩ hnot

/-- **Newman's Periodicity Theorem** (Coven–Meyerowitz Lemma 1.2): every translational tiling
$A \oplus T = \mathbb{Z}$ by a finite set $A \subset \mathbb{Z}$ is periodic. -/
theorem IsComplement.exists_isPeriod_of_finset {A : Finset ℤ} {T : Set ℤ}
    (h : IsComplement (A : Set ℤ) T) : ∃ N : ℕ, Int.IsPeriod T N := by
  classical
  have hAne : A.Nonempty := Finset.coe_nonempty.mp h.nonempty_left
  set aMin := A.min' hAne
  set aMax := A.max' hAne
  have hle : aMin ≤ aMax := A.min'_le aMax (A.max'_mem hAne)
  set D : ℕ := (aMax - aMin).toNat
  have hD_cast : (D : ℤ) = aMax - aMin := Int.toNat_of_nonneg (sub_nonneg.mpr hle)
  by_cases hD0 : D = 0
  · refine ⟨1, Nat.one_pos, fun t ↦ ?_⟩
    have hD_iff : ∀ x : ℤ, x ∈ T := fun x ↦ by
      have hstep := (newman_window_step_right h hAne x).mpr (by
        rintro ⟨a, ha, hne, _⟩
        have haMax_eq : aMax = aMin := by lia
        exact hne (le_antisymm (A.le_max' a ha |>.trans_eq haMax_eq) (A.min'_le a ha)))
      rwa [← hD_cast, hD0, Nat.cast_zero, add_zero] at hstep
    simp [hD_iff]
  · have hD_pos : 0 < D := Nat.pos_of_ne_zero hD0
    let S : ℤ → Finset (Fin D) := fun x ↦ Finset.univ.filter fun k : Fin D ↦ x + (k.val : ℤ) ∈ T
    have hcard_lt : Fintype.card (Finset (Fin D)) < Fintype.card (Fin (2 ^ D + 1)) := by
      simp [Fintype.card_fin]
    obtain ⟨i, j, hij, hSij⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (2 ^ D + 1) ↦ S i.val) hcard_lt
    have hS_step_right : ∀ {x y : ℤ}, S x = S y → S (x + 1) = S (y + 1) := fun {x y} hSxy ↦ by
      have htop : x + (D : ℤ) ∈ T ↔ y + (D : ℤ) ∈ T := by
        rw [hD_cast, newman_window_step_right h hAne x, newman_window_step_right h hAne y]
        refine not_congr (exists_congr fun a ↦ and_congr_right fun ha ↦
          and_congr_right fun hne ↦ ?_)
        have ha_gt : aMin < a := lt_of_le_of_ne (A.min'_le a ha) (Ne.symm hne)
        have ha_le : a ≤ aMax := A.le_max' a ha
        let k : Fin D := ⟨(aMax - a).toNat, by lia⟩
        have hk_eq : (k.val : ℤ) = aMax - a := by simp only [k]; lia
        simpa [S, hk_eq] using Finset.ext_iff.mp hSxy k
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk1 : k.val + 1 < D
      · let k' : Fin D := ⟨k.val + 1, hk1⟩
        have hmem := Finset.ext_iff.mp hSxy k'
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rwa [show x + 1 + (k.val : ℤ) = x + (k'.val : ℤ) by simp [k']; ring,
          show y + 1 + (k.val : ℤ) = y + (k'.val : ℤ) by simp [k']; ring]
      · have hk_eq : k.val + 1 = D := by lia
        rwa [show x + 1 + (k.val : ℤ) = x + (D : ℤ) by lia,
          show y + 1 + (k.val : ℤ) = y + (D : ℤ) by lia]
    have hS_step_left : ∀ {x y : ℤ}, S x = S y → S (x - 1) = S (y - 1) := fun {x y} hSxy ↦ by
      have hbot : x - 1 ∈ T ↔ y - 1 ∈ T := by
        rw [newman_window_step_left h hAne x, newman_window_step_left h hAne y]
        refine not_congr (exists_congr fun a ↦ and_congr_right fun ha ↦
          and_congr_right fun hne ↦ ?_)
        have ha_ge : aMin ≤ a := A.min'_le a ha
        have ha_lt : a < aMax := lt_of_le_of_ne (A.le_max' a ha) hne
        let k : Fin D := ⟨(aMax - a - 1).toNat, by lia⟩
        have hk_eq : (k.val : ℤ) = aMax - a - 1 := by simp only [k]; lia
        simpa [S, hk_eq] using Finset.ext_iff.mp hSxy k
      ext k
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hk0 : k.val = 0
      · simp [hk0, hbot]
      · let k' : Fin D := ⟨k.val - 1, by lia⟩
        have hmem := Finset.ext_iff.mp hSxy k'
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        rwa [show x - 1 + (k.val : ℤ) = x + (k'.val : ℤ) by simp [k']; lia,
          show y - 1 + (k.val : ℤ) = y + (k'.val : ℤ) by simp [k']; lia]
    have hS_int : ∀ (x y : ℤ), S x = S y → ∀ k : ℤ, S (x + k) = S (y + k) := fun x y hxy k ↦ by
      induction k using Int.induction_on with
      | zero => simpa using hxy
      | succ k ih =>
        rw [show x + (↑k + 1) = (x + ↑k) + 1 by ring, show y + (↑k + 1) = (y + ↑k) + 1 by ring]
        exact hS_step_right ih
      | pred k ih =>
        rw [show x + (-↑k - 1) = (x + -↑k) - 1 by ring, show y + (-↑k - 1) = (y + -↑k) - 1 by ring]
        exact hS_step_left ih
    have hper_pair : ∀ {a b : ℕ}, a < b → S a = S b → Int.IsPeriod T (b - a) :=
      fun {a b} hab hSab ↦ by
      refine ⟨Nat.sub_pos_of_lt hab, fun t ↦ ?_⟩
      have hSk := Finset.ext_iff.mp (hS_int a b hSab (t - a)) ⟨0, hD_pos⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_zero, add_zero] at hSk
      rw [show (a : ℤ) + (t - (a : ℤ)) = t by ring,
        show (b : ℤ) + (t - (a : ℤ)) = t + ((b - a : ℕ) : ℤ) by rw [Nat.cast_sub hab.le]; ring]
        at hSk
      exact hSk.symm
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij_lt | hji_lt
    · exact ⟨j.val - i.val, hper_pair hij_lt hSij⟩
    · exact ⟨i.val - j.val, hper_pair hji_lt hSij.symm⟩

/-- For every translational tiling $A \oplus T = \mathbb{Z}$ with finite $A$, the fundamental period
of $T$ is strictly positive. -/
theorem IsComplement.fundamentalPeriod_pos_of_finset {A : Finset ℤ} {T : Set ℤ}
    (h : IsComplement (A : Set ℤ) T) : 0 < Int.fundamentalPeriod T :=
  Int.fundamentalPeriod_pos h.exists_isPeriod_of_finset

/-- For every translational tiling $A \oplus T = \mathbb{Z}$ with finite $A$, the fundamental period
of $T$ is a period of $T$. -/
theorem IsComplement.isPeriod_fundamentalPeriod_of_finset {A : Finset ℤ} {T : Set ℤ}
    (h : IsComplement (A : Set ℤ) T) : Int.IsPeriod T (Int.fundamentalPeriod T) :=
  Int.isPeriod_fundamentalPeriod h.exists_isPeriod_of_finset

/-- Two finite tiles sharing the same translational complement $T \subseteq \mathbb{Z}$ have equal
cardinality. -/
theorem IsComplement.card_eq_of_eq_right {A₁ A₂ : Finset ℤ} {T : Set ℤ}
    (h₁ : IsComplement (A₁ : Set ℤ) T) (h₂ : IsComplement (A₂ : Set ℤ) T) :
    A₁.card = A₂.card := by
  obtain ⟨N, hN⟩ := h₁.exists_isPeriod_of_finset
  have : NeZero N := ⟨hN.1.ne'⟩
  obtain ⟨hinj₁, B₁, hT₁, htil₁⟩ := ZMod.exists_isTiling_of_isComplement_periodic hN.2 h₁
  obtain ⟨hinj₂, B₂, hT₂, htil₂⟩ := ZMod.exists_isTiling_of_isComplement_periodic hN.2 h₂
  have hB_eq : B₁ = B₂ := ZMod.periodicComplement_eq_iff.mp (hT₁.symm.trans hT₂)
  have hmul₁ : A₁.card * B₁.card = N := by
    have hcard := htil₁.card_mul_card
    rwa [Finset.card_image_of_injOn hinj₁] at hcard
  have hmul₂ : A₂.card * B₁.card = N := by
    have hcard := htil₂.card_mul_card
    rwa [Finset.card_image_of_injOn hinj₂, ← hB_eq] at hcard
  exact Nat.eq_of_mul_eq_mul_right htil₁.nonempty_right.card_pos (hmul₁.trans hmul₂.symm)

end TranslationAndNewman

end AddSubgroup

/-! ### Integer Mask Polynomials and Coven–Meyerowitz Lemma 2.1 -/

namespace Int

section IntegerMaskPoly

/-- The integer mask polynomial $A(X) = \sum_{a \in A} X^{\mathrm{toNat}(a)} \in \mathbb{Z}[X]$ of
a finite set $A \subset \mathbb{Z}$ (intended for $A \subseteq \mathbb{Z}_{\ge 0}$). -/
noncomputable def maskPoly (A : Finset ℤ) : Polynomial ℤ :=
  ∑ a ∈ A, Polynomial.X ^ a.toNat

theorem maskPoly_def (A : Finset ℤ) :
    maskPoly A = ∑ a ∈ A, Polynomial.X ^ a.toNat :=
  rfl

@[simp, grind =]
theorem maskPoly_empty : maskPoly ∅ = 0 := by
  simp [maskPoly_def]

@[simp, grind =]
theorem maskPoly_singleton (a : ℤ) : maskPoly {a} = Polynomial.X ^ a.toNat := by
  simp [maskPoly_def]

/-- `Int.maskPoly` is additive on disjoint unions. -/
theorem maskPoly_disjoint_union {A B : Finset ℤ} (h : Disjoint A B) :
    maskPoly (A ∪ B) = maskPoly A + maskPoly B := by
  rw [maskPoly_def, Finset.sum_union h, ← maskPoly_def, ← maskPoly_def]

@[simp, grind =]
theorem eval_one_maskPoly (A : Finset ℤ) : (maskPoly A).eval 1 = (A.card : ℤ) := by
  simp [maskPoly_def, eval_finsetSum]

/-- Translating a nonnegative finite set $A \subset \mathbb{Z}_{\ge 0}$ by $k \in \mathbb{N}$
multiplies `maskPoly A` by $X^k$. -/
theorem maskPoly_vadd_nat {A : Finset ℤ} (hA : ∀ a ∈ A, 0 ≤ a) (k : ℕ) :
    maskPoly ((k : ℤ) +ᵥ A) = Polynomial.X ^ k * maskPoly A := by
  rw [maskPoly_def, maskPoly_def, Finset.mul_sum]
  change (∑ a ∈ A.image ((k : ℤ) +ᵥ ·), Polynomial.X ^ a.toNat) = _
  rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ by simpa [vadd_eq_add] using h)]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have htoNat : ((k : ℤ) + a).toNat = k + a.toNat := by have := hA a ha; lia
  simp [vadd_eq_add, htoNat, pow_add]

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_mod_nat {M : ℕ} (a : ℕ) :
    (Polynomial.X ^ M - 1 : Polynomial ℤ) ∣ Polynomial.X ^ a - Polynomial.X ^ (a % M) := by
  have hdiv : a = M * (a / M) + a % M := (Nat.div_add_mod a M).symm
  conv_rhs => arg 1; rw [hdiv, pow_add, pow_mul]
  have hsub : ((Polynomial.X : Polynomial ℤ) ^ M) ^ (a / M) * Polynomial.X ^ (a % M) -
      Polynomial.X ^ (a % M) =
      (((Polynomial.X : Polynomial ℤ) ^ M) ^ (a / M) - (1 : Polynomial ℤ) ^ (a / M)) *
        Polynomial.X ^ (a % M) := by
    rw [one_pow]; ring
  rw [hsub]
  exact (sub_dvd_pow_sub_pow ((Polynomial.X : Polynomial ℤ) ^ M) 1 (a / M)).mul_right
    (Polynomial.X ^ (a % M))

/-- If $A \subset \mathbb{Z}_{\ge 0}$ injects into $\mathbb{Z}/M\mathbb{Z}$, then `maskPoly A`
agrees with `ZMod.setMaskPoly (A.image Int.cast)` modulo $X^M - 1$. -/
theorem X_pow_sub_one_dvd_maskPoly_sub_setMaskPoly {M : ℕ} {A : Finset ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hinj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A) :
    (Polynomial.X ^ M - 1 : Polynomial ℤ) ∣
      maskPoly A - ZMod.setMaskPoly (A.image fun a : ℤ ↦ (a : ZMod M)) := by
  rw [maskPoly_def, ZMod.setMaskPoly_def, Finset.sum_image hinj, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun a ha ↦ ?_
  have hval : ((a : ZMod M).val) = a.toNat % M := by
    have ha_eq : a = (a.toNat : ℤ) := (Int.toNat_of_nonneg (hA a ha)).symm
    conv_lhs => rw [ha_eq, Int.cast_natCast, ZMod.val_natCast]
  rw [hval]
  exact X_pow_sub_one_dvd_X_pow_sub_X_pow_mod_nat a.toNat

/-- When $A \subset \mathbb{Z}_{\ge 0}$ injects into $\mathbb{Z}/M\mathbb{Z}$ ($M \ne 0$) and
$s \mid M$, $\Phi_s(X)$ divides `maskPoly A` in $\mathbb{Z}[X]$ if and only if $\Phi_s(X)$ divides
`ZMod.setMaskPoly (A.image Int.cast)`. -/
theorem cyclotomic_dvd_maskPoly_iff_setMaskPoly {M s : ℕ} [NeZero M] {A : Finset ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hinj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A) (hs : s ∣ M) :
    Polynomial.cyclotomic s ℤ ∣ maskPoly A ↔
      Polynomial.cyclotomic s ℤ ∣ ZMod.setMaskPoly (A.image fun a : ℤ ↦ (a : ZMod M)) := by
  have hdvd_XM : Polynomial.cyclotomic s ℤ ∣ Polynomial.X ^ M - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one (NeZero.pos M) ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hs, NeZero.ne M⟩)
  have hdiff := hdvd_XM.trans (X_pow_sub_one_dvd_maskPoly_sub_setMaskPoly hA hinj)
  exact ⟨fun h ↦ by simpa using dvd_sub h hdiff, fun h ↦ by simpa using dvd_add hdiff h⟩

private lemma dvd_of_cyclotomic_dvd_X_pow_sub_one {s N : ℕ} (hs : 0 < s) (hN : 0 < N)
    (hdvd : Polynomial.cyclotomic s ℤ ∣ Polynomial.X ^ N - 1) : s ∣ N := by
  have hdvdQ : Polynomial.cyclotomic s ℚ ∣ ∏ d ∈ N.divisors, Polynomial.cyclotomic d ℚ := by
    rw [prod_cyclotomic_eq_X_pow_sub_one hN ℚ]
    simpa [Polynomial.map_cyclotomic] using map_dvd (Int.castRingHom ℚ) hdvd
  have hs_prime : Prime (Polynomial.cyclotomic s ℚ) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (Polynomial.cyclotomic.irreducible_rat hs)
  obtain ⟨d, hd, hsd⟩ := (hs_prime.dvd_finsetProd_iff _).mp hdvdQ
  by_cases heq : s = d
  · exact heq ▸ Nat.dvd_of_mem_divisors hd
  · exfalso
    have hdvd1 : Polynomial.cyclotomic s ℚ ∣ 1 :=
      (Polynomial.cyclotomic.isCoprime_rat heq).dvd_of_dvd_mul_left (by simpa using hsd)
    have hdeg := natDegree_le_of_dvd hdvd1 one_ne_zero
    rw [natDegree_one, natDegree_cyclotomic] at hdeg
    have htot : 0 < s.totient := Nat.totient_pos.mpr hs
    lia

/-- **Coven–Meyerowitz Lemma 2.1**: if $A \subset \mathbb{Z}_{\ge 0}$ tiles $\mathbb{Z}$ with
an $N$-periodic complement $T \subseteq \mathbb{Z}$, then every prime power $s$ with
$\Phi_s(X) \mid A(X)$ in $\mathbb{Z}[X]$ divides $N$. -/
theorem cyclotomic_dvd_isPeriod_of_isPrimePow {A : Finset ℤ} {T : Set ℤ} {N s : ℕ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T)
    (hper : IsPeriod T N) (hs : IsPrimePow s) (hdvd : Polynomial.cyclotomic s ℤ ∣ maskPoly A) :
    s ∣ N := by
  set M := N * s
  have hM_pos : 0 < M := Nat.mul_pos hper.1 hs.pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hperM : IsPeriod T M := isPeriod_mul hper hs.pos
  obtain ⟨hinj, B, hT_eq, htil⟩ := ZMod.exists_isTiling_of_isComplement_periodic hperM.2 hcomp
  have hsM : s ∣ M := dvd_mul_left s N
  have hdvd_A : Polynomial.cyclotomic s ℤ ∣
      ZMod.setMaskPoly (A.image fun a : ℤ ↦ (a : ZMod M)) :=
    (cyclotomic_dvd_maskPoly_iff_setMaskPoly hA hinj hsM).mp hdvd
  have hs_SA : s ∈ ZMod.primePowCyclotomicDivisors (A.image fun a : ℤ ↦ (a : ZMod M)) :=
    ZMod.mem_primePowCyclotomicDivisors_iff.mpr ⟨hsM, hs, hdvd_A⟩
  have hnot_SB : s ∉ ZMod.primePowCyclotomicDivisors B :=
    Finset.disjoint_left.mp htil.disjoint_primePowCyclotomicDivisors hs_SA
  have hnot_dvd_B : ¬ Polynomial.cyclotomic s ℤ ∣ ZMod.setMaskPoly B := fun hB ↦
    hnot_SB (ZMod.mem_primePowCyclotomicDivisors_iff.mpr ⟨hsM, hs, hB⟩)
  have hvadd_B : (N : ZMod M) +ᵥ B = B :=
    (ZMod.isPeriod_periodicComplement_iff_vadd hper.1).mp (hT_eq ▸ hper)
  have hN_lt_M : N < M := by
    calc N = N * 1 := (mul_one N).symm
      _ < N * s := (Nat.mul_lt_mul_left hper.1).mpr hs.one_lt
  have hB_mul : (Polynomial.X ^ M - 1 : Polynomial ℤ) ∣
      (Polynomial.X ^ N - 1) * ZMod.setMaskPoly B := by
    have hshift := ZMod.X_pow_sub_one_dvd_X_pow_mul_setMaskPoly_sub_vadd (N : ZMod M) B
    rw [ZMod.val_natCast_of_lt hN_lt_M, hvadd_B] at hshift
    simpa [sub_mul, one_mul] using hshift
  have hcyc_XM : Polynomial.cyclotomic s ℤ ∣ Polynomial.X ^ M - 1 := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hM_pos ℤ]
    exact Finset.dvd_prod_of_mem _ (Nat.mem_divisors.mpr ⟨hsM, NeZero.ne M⟩)
  have hcyc_XN : Polynomial.cyclotomic s ℤ ∣ Polynomial.X ^ N - 1 :=
    ((ZMod.cyclotomic_dvd_mul_iff hs.pos _ _).mp (hcyc_XM.trans hB_mul)).resolve_right hnot_dvd_B
  exact dvd_of_cyclotomic_dvd_X_pow_sub_one hs.pos hper.1 hcyc_XN

/-- Every prime power $s$ with $\Phi_s(X) \mid A(X)$ divides the fundamental period of any
translational complement $T$ of $A \subset \mathbb{Z}_{\ge 0}$. -/
theorem cyclotomic_dvd_fundamentalPeriod_of_isPrimePow {A : Finset ℤ} {T : Set ℤ} {s : ℕ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T)
    (hs : IsPrimePow s) (hdvd : Polynomial.cyclotomic s ℤ ∣ maskPoly A) :
    s ∣ fundamentalPeriod T :=
  cyclotomic_dvd_isPeriod_of_isPrimePow hA hcomp hcomp.isPeriod_fundamentalPeriod_of_finset hs hdvd

/-- Characterization of `ZMod.primePowCyclotomicDivisors (A.image Int.cast)` for an $M$-periodic
translational tiling $A \oplus T = \mathbb{Z}$ with $A \subset \mathbb{Z}_{\ge 0}$. -/
theorem mem_primePowCyclotomicDivisors_image_iff {M : ℕ} [NeZero M] {A : Finset ℤ} {T : Set ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T)
    (hper : IsPeriod T M) {s : ℕ} :
    s ∈ ZMod.primePowCyclotomicDivisors (A.image fun a : ℤ ↦ (a : ZMod M)) ↔
      IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ maskPoly A := by
  obtain ⟨hinj, _⟩ := ZMod.exists_isTiling_of_isComplement_periodic hper.2 hcomp
  rw [ZMod.mem_primePowCyclotomicDivisors_iff]
  refine ⟨fun ⟨hsM, hsP, hdvd⟩ ↦ ⟨hsP, (cyclotomic_dvd_maskPoly_iff_setMaskPoly hA hinj hsM).mpr
    hdvd⟩, fun ⟨hsP, hdvd⟩ ↦ ?_⟩
  have hsM : s ∣ M := cyclotomic_dvd_isPeriod_of_isPrimePow hA hcomp hper hsP hdvd
  exact ⟨hsM, hsP, (cyclotomic_dvd_maskPoly_iff_setMaskPoly hA hinj hsM).mp hdvd⟩

/-- Global-to-cyclic prime-power divisor equality: when $A \subset \mathbb{Z}_{\ge 0}$ tiles
$\mathbb{Z}$ with an $M$-periodic complement $T$, the prime-power cyclotomic divisors of
`A.image Int.cast` in $\mathbb{Z}/M\mathbb{Z}$ coincide with all prime powers $s$ such that
$\Phi_s(X) \mid \mathrm{maskPoly}(A)$ in $\mathbb{Z}[X]$. -/
theorem primePowCyclotomicDivisors_image_eq {M : ℕ} [NeZero M] {A : Finset ℤ} {T : Set ℤ}
    (hA : ∀ a ∈ A, 0 ≤ a) (hcomp : AddSubgroup.IsComplement (A : Set ℤ) T)
    (hper : IsPeriod T M) :
    (ZMod.primePowCyclotomicDivisors (A.image fun a : ℤ ↦ (a : ZMod M)) : Set ℕ) =
      {s : ℕ | IsPrimePow s ∧ Polynomial.cyclotomic s ℤ ∣ maskPoly A} := by
  ext s; exact mem_primePowCyclotomicDivisors_image_iff hA hcomp hper

end IntegerMaskPoly

/-! ### Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

/-- Concrete `[Nontrivial]` positive witness for fundamental period $12$ and Coven–Meyerowitz
Lemma 2.1: $B = \{0, 2\} \subseteq \mathbb{Z}/12\mathbb{Z}$ has
`Int.fundamentalPeriod (ZMod.periodicComplement 12 B) = 12`, and the complementary tile
$A = \{0, 1, 4, 5, 8, 9\} \subset \mathbb{Z}_{\ge 0}$ satisfies $A \oplus T = \mathbb{Z}$ with
$\Phi_2(X), \Phi_3(X) \mid A(X)$ and $2, 3 \mid 12$. -/
theorem exists_fundamentalPeriod_periodicComplement_eq_twelve :
    ∃ (A : Finset ℤ) (B : Finset (ZMod 12)),
      (∀ a ∈ A, 0 ≤ a) ∧
      AddSubgroup.IsComplement (A : Set ℤ) (ZMod.periodicComplement 12 B) ∧
      fundamentalPeriod (ZMod.periodicComplement 12 B) = 12 ∧
      Polynomial.cyclotomic 2 ℤ ∣ maskPoly A ∧
      Polynomial.cyclotomic 3 ℤ ∣ maskPoly A ∧
      2 ∣ fundamentalPeriod (ZMod.periodicComplement 12 B) ∧
      3 ∣ fundamentalPeriod (ZMod.periodicComplement 12 B) := by
  let A₀ : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  let B : Finset (ZMod 12) := {0, 2}
  let A : Finset ℤ := ZMod.liftToInt A₀
  have htil : ZMod.IsTiling A₀ B := by
    rw [ZMod.isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hcomp : AddSubgroup.IsComplement (A : Set ℤ) (ZMod.periodicComplement 12 B) :=
    htil.isComplement_liftToInt_periodicComplement
  have hA_nonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦ ZMod.liftToInt_nonneg ha
  have hfp : fundamentalPeriod (ZMod.periodicComplement 12 B) = 12 := by
    have hH : (Finset.univ.filter fun h : ZMod 12 ↦ h +ᵥ B = B) = {0} := by decide
    rw [ZMod.fundamentalPeriod_periodicComplement_eq, hH]; decide
  have hpolyA : maskPoly A = 1 + X + X ^ 4 + X ^ 5 + X ^ 8 + X ^ 9 := by
    have hA_eq : A = {0, 1, 4, 5, 8, 9} := by decide
    rw [hA_eq, maskPoly_def]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; norm_num; ring
  have hdvd2 : Polynomial.cyclotomic 2 ℤ ∣ maskPoly A :=
    ⟨1 + X ^ 4 + X ^ 8, by rw [hpolyA, cyclotomic_two]; ring⟩
  have hdvd3 : Polynomial.cyclotomic 3 ℤ ∣ maskPoly A :=
    ⟨(1 + X) * (X ^ 2 - X + 1) * (1 - X ^ 2 + X ^ 4), by rw [hpolyA, cyclotomic_three]; ring⟩
  exact ⟨A, B, hA_nonneg, hcomp, hfp, hdvd2, hdvd3,
    cyclotomic_dvd_fundamentalPeriod_of_isPrimePow hA_nonneg hcomp Nat.prime_two.isPrimePow hdvd2,
    cyclotomic_dvd_fundamentalPeriod_of_isPrimePow hA_nonneg hcomp Nat.prime_three.isPrimePow hdvd3⟩

/-- Concrete `[Nontrivial]` witness showing that the fundamental period of
`ZMod.periodicComplement 12 B` can be a proper divisor of $M = 12$: for
$B = \{0, 1, 4, 5, 8, 9\} \subseteq \mathbb{Z}/12\mathbb{Z}$, $B$ is invariant under translation by
$4$, so `Int.fundamentalPeriod (ZMod.periodicComplement 12 B) = 4`, and $\{0, 2\}$ tiles with $T$
with $\Phi_4(X) \mid \mathrm{maskPoly}(\{0, 2\})$ and $4 \mid 4$. -/
theorem exists_fundamentalPeriod_periodicComplement_zmod_twelve_eq_four :
    ∃ (A : Finset ℤ) (B : Finset (ZMod 12)),
      (∀ a ∈ A, 0 ≤ a) ∧
      AddSubgroup.IsComplement (A : Set ℤ) (ZMod.periodicComplement 12 B) ∧
      fundamentalPeriod (ZMod.periodicComplement 12 B) = 4 ∧
      Polynomial.cyclotomic 4 ℤ ∣ maskPoly A ∧
      4 ∣ fundamentalPeriod (ZMod.periodicComplement 12 B) := by
  let A₀ : Finset (ZMod 12) := {0, 2}
  let B : Finset (ZMod 12) := {0, 1, 4, 5, 8, 9}
  let A : Finset ℤ := ZMod.liftToInt A₀
  have htil : ZMod.IsTiling A₀ B := by
    rw [ZMod.isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hcomp : AddSubgroup.IsComplement (A : Set ℤ) (ZMod.periodicComplement 12 B) :=
    htil.isComplement_liftToInt_periodicComplement
  have hA_nonneg : ∀ a ∈ A, 0 ≤ a := fun a ha ↦ ZMod.liftToInt_nonneg ha
  have hfp : fundamentalPeriod (ZMod.periodicComplement 12 B) = 4 := by
    have hH : (Finset.univ.filter fun h : ZMod 12 ↦ h +ᵥ B = B) = {0, 4, 8} := by decide
    rw [ZMod.fundamentalPeriod_periodicComplement_eq, hH]; decide
  have hpolyA : maskPoly A = 1 + X ^ 2 := by
    have hA_eq : A = {0, 2} := by decide
    rw [hA_eq, maskPoly_def, Finset.sum_insert (by decide), Finset.sum_singleton]; norm_num
  have h4eq : Polynomial.cyclotomic 4 ℤ = X ^ 2 + 1 := by
    have h4 := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (n := 1) Nat.prime_two
    norm_num [Finset.sum_range_succ] at h4; rw [h4]; ring
  have hdvd4 : Polynomial.cyclotomic 4 ℤ ∣ maskPoly A := ⟨1, by rw [hpolyA, h4eq]; ring⟩
  have h4P : IsPrimePow 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 from rfl]; exact Nat.prime_two.isPrimePow.pow (by decide)
  exact ⟨A, B, hA_nonneg, hcomp, hfp, hdvd4,
    cyclotomic_dvd_fundamentalPeriod_of_isPrimePow hA_nonneg hcomp h4P hdvd4⟩

/-- Hypothesis-sharpness witness for `Int.cyclotomic_dvd_isPeriod_of_isPrimePow`: the prime-power
hypothesis `IsPrimePow s` cannot be omitted. Indeed, $A = \{0, 3, 10, 13\}$ tiles $\mathbb{Z}$ with
the $4$-periodic complement $T = 4\mathbb{Z} = \mathrm{periodicComplement}(4, \{0\})$, and
$\Phi_{20}(X) \mid A(X) = 1 + X^3 + X^{10} + X^{13}$, yet $20 \nmid 4$. -/
theorem exists_cyclotomic_dvd_not_dvd_period_of_not_isPrimePow :
    ∃ (A : Finset ℤ) (T : Set ℤ),
      (∀ a ∈ A, 0 ≤ a) ∧
      AddSubgroup.IsComplement (A : Set ℤ) T ∧
      IsPeriod T 4 ∧
      fundamentalPeriod T = 4 ∧
      Polynomial.cyclotomic 20 ℤ ∣ maskPoly A ∧
      ¬ IsPrimePow 20 ∧
      ¬ 20 ∣ 4 := by
  let A : Finset ℤ := {0, 3, 10, 13}
  let B : Finset (ZMod 4) := {0}
  let T : Set ℤ := ZMod.periodicComplement 4 B
  have hA_nonneg : ∀ a ∈ A, 0 ≤ a := by decide
  have hinj : Set.InjOn (fun a : ℤ ↦ (a : ZMod 4)) A := by decide
  have hIm : (A.image fun a : ℤ ↦ (a : ZMod 4)) = Finset.univ := by decide
  have htil : ZMod.IsTiling (A.image fun a : ℤ ↦ (a : ZMod 4)) B := by
    rw [hIm, ZMod.isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hcomp : AddSubgroup.IsComplement (A : Set ℤ) T :=
    htil.isComplement_of_injOn_periodicComplement hinj
  have hper : IsPeriod T 4 := ZMod.isPeriod_periodicComplement B
  have hfp : fundamentalPeriod T = 4 := by
    have hH : (Finset.univ.filter fun h : ZMod 4 ↦ h +ᵥ B = B) = {0} := by decide
    rw [ZMod.fundamentalPeriod_periodicComplement_eq, hH]; decide
  have hpolyA : maskPoly A = 1 + X ^ 3 + X ^ 10 + X ^ 13 := by
    rw [maskPoly_def]
    change (∑ a ∈ insert (0 : ℤ) (insert 3 (insert 10 ({13} : Finset ℤ))), X ^ a.toNat) = _
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton]; norm_num; ring
  have hcyc20_dvd_X10 : Polynomial.cyclotomic 20 ℤ ∣ X ^ 10 + 1 := by
    have hdiv10 : Polynomial.cyclotomic 20 ℤ ∣ X ^ 20 - 1 := by
      rw [← prod_cyclotomic_eq_X_pow_sub_one (by decide : 0 < 20) ℤ]
      exact Finset.dvd_prod_of_mem _ (by decide)
    rw [show (X ^ 20 - 1 : Polynomial ℤ) = (X ^ 10 - 1) * (X ^ 10 + 1) by ring,
      ZMod.cyclotomic_dvd_mul_iff (by decide : 0 < 20)] at hdiv10
    exact hdiv10.resolve_left fun hbad ↦ absurd
      (dvd_of_cyclotomic_dvd_X_pow_sub_one (by decide : 0 < 20) (by decide : 0 < 10) hbad)
      (by decide)
  have hdvd20 : Polynomial.cyclotomic 20 ℤ ∣ maskPoly A := by
    rw [show maskPoly A = (1 + X ^ 3) * (X ^ 10 + 1) by rw [hpolyA]; ring]
    exact hcyc20_dvd_X10.mul_left (1 + X ^ 3)
  have hnotP : ¬ IsPrimePow 20 := by
    rintro ⟨p, k, hp, _, hpk⟩
    rw [← Nat.prime_iff] at hp
    have hdvd2 : 2 ∣ p ^ k := by rw [hpk]; decide
    have hdvd5 : 5 ∣ p ^ k := by rw [hpk]; decide
    have h2 : p = 2 := (hp.dvd_iff_eq (by decide)).mp (Nat.prime_two.dvd_of_dvd_pow hdvd2)
    have h5 : p = 5 := (hp.dvd_iff_eq (by decide)).mp
      ((by decide : Nat.Prime 5).dvd_of_dvd_pow hdvd5)
    lia
  exact ⟨A, T, hA_nonneg, hcomp, hper, hfp, hdvd20, hnotP, by decide⟩

end Witnesses

end Int
