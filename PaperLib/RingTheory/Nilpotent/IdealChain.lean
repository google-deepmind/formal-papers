module

public import PaperLib.RingTheory.Nilpotent.NilIdeal
public import PaperLib.RingTheory.Nilpotent.NilpotencyClass

import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ideal Nilpotency Indices, Relative Characteristics, and CNC Ideal Chains

This module develops ideal nilpotency indices `Ideal.nilpotencyClass N`, relative nilpotency
indices `Ideal.relNilpotencyClass I J`, relative characteristics `Ideal.relChar I J`,
quotient-ideal characterizations, nil ideal chains `Ideal.IsNilChain N`,
Chain-Nilpotent-Characteristic (CNC) ideal chains `Ideal.IsCNCChain N`, chain characteristic
products `Ideal.chainCharProd N`, and nilpotent-power chains `Ideal.powChain N k`, together with
a concrete `[Nontrivial]` witness on `ZMod 125`.

## Main declarations

* `Ideal.nilpotencyClass`, `Ideal.nilpotencyClass_def`, `Ideal.pow_nilpotencyClass`,
  `Ideal.IsNilpotent.nilpotencyClass_le_iff`, `Ideal.IsNilpotent.lt_nilpotencyClass_iff`,
  `Ideal.nilpotencyClass_span_singleton`: nilpotency index of an ideal and coincidence with
  element nilpotency class on principal ideals.
* `Ideal.relNilpotencyClass`, `Ideal.relNilpotencyClass_def`, `Ideal.two_le_relNilpotencyClass`,
  `Ideal.pow_relNilpotencyClass_le`, `Ideal.relNilpotencyClass_le`, `Ideal.relChar`,
  `Ideal.relChar_def`, `Ideal.one_le_relChar`, `Ideal.relChar_smul_mem`,
  `Ideal.relChar_dvd_of_smul_mem`, `Ideal.relNilpotencyClass_le_of_dvd_relChar`,
  `Ideal.pow_map_quotient_eq_bot_iff`, `Ideal.nsmul_map_quotient_eq_zero_iff`: relative
  nilpotency indices, relative characteristics, and quotient-ideal characterizations.
* `Ideal.IsNilChain`, `Ideal.isNilChain_def`, `Ideal.isNilChain_iff`,
  `Ideal.IsNilChain.antitone`, `Ideal.IsNilChain.isNilpotent_apply`,
  `Ideal.IsNilChain.isNil_apply`, `Ideal.IsCNCChain`, `Ideal.isCNCChain_def`,
  `Ideal.isCNCChain_iff`, `Ideal.chainCharProd`, `Ideal.chainCharProd_def`:
  nil ideal chains, CNC ideal chains, and chain characteristic products.
* `Ideal.powChain`, `Ideal.powChain_def`, `Ideal.powChain_apply`, `Ideal.isNilChain_powChain`,
  `Ideal.isCNCChain_powChain`, `Ideal.isCNCChain_powChain_of_natCast_mem`,
  `Ideal.chainCharProd_powChain_dvd`, `Ideal.chainCharProd_powChain_dvd_of_natCast_mem`:
  nilpotent-power ideal chains and characteristic divisibility bounds.
* `Ideal.zmod_125_cnc_chain_witness`: concrete `[Nontrivial]` 3-step CNC-chain witness on
  `ZMod 125`.

## References

* Fernanda D. de Melo Hernández, Cesar A. Hernández Melo, Horacio Tapia-Recillas, *About
  quadratic residues in a class of rings*, arXiv:2207.04002 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Ideal

/-! ### Ideal nilpotency indices and relative invariants -/

section NilpotencyAndRelative

section Semiring

variable {R : Type*} [Semiring R]

/-- The nilpotency class of an ideal `N` in a semiring `R`, defined as the smallest `k : ℕ`
such that `N ^ k = ⊥` (taking the totalized value `0` when `N` is not nilpotent). -/
noncomputable def nilpotencyClass (N : Ideal R) : ℕ :=
  sInf {k : ℕ | N ^ k = ⊥}

/-- Definitional expansion of `Ideal.nilpotencyClass N`. -/
theorem nilpotencyClass_def (N : Ideal R) :
    N.nilpotencyClass = sInf {k : ℕ | N ^ k = ⊥} := by
  rfl

/-- A nilpotent ideal `N` vanishes at power `N.nilpotencyClass`. -/
theorem pow_nilpotencyClass {N : Ideal R} (hN : IsNilpotent N) :
    N ^ N.nilpotencyClass = ⊥ :=
  Nat.sInf_mem (s := {k : ℕ | N ^ k = ⊥}) hN

/-- Guarded upper-bound characterization of `Ideal.nilpotencyClass`: for a nilpotent ideal `N`,
`N.nilpotencyClass ≤ k` holds if and only if `N ^ k = ⊥`. -/
theorem IsNilpotent.nilpotencyClass_le_iff {N : Ideal R} (hN : IsNilpotent N) {k : ℕ} :
    N.nilpotencyClass ≤ k ↔ N ^ k = ⊥ :=
  ⟨fun h ↦ le_bot_iff.mp ((Ideal.pow_le_pow_right h).trans (pow_nilpotencyClass hN).le),
   fun hk ↦ Nat.sInf_le hk⟩

/-- Guarded strict lower-bound characterization of `Ideal.nilpotencyClass`: for a nilpotent ideal
`N`, `k < N.nilpotencyClass` holds if and only if `N ^ k ≠ ⊥`. -/
theorem IsNilpotent.lt_nilpotencyClass_iff {N : Ideal R} (hN : IsNilpotent N) {k : ℕ} :
    k < N.nilpotencyClass ↔ N ^ k ≠ ⊥ := by
  rw [← not_le, IsNilpotent.nilpotencyClass_le_iff hN]

/-- The relative nilpotency index `I.relNilpotencyClass J` of ideals `I` and `J`, defined as the
smallest integer `t ≥ 2` such that `I ^ t ≤ J` (defaulting to `0` when no such `t` exists). -/
noncomputable def relNilpotencyClass (I J : Ideal R) : ℕ :=
  sInf {t : ℕ | 2 ≤ t ∧ I ^ t ≤ J}

/-- Definitional expansion of `Ideal.relNilpotencyClass I J`. -/
theorem relNilpotencyClass_def (I J : Ideal R) :
    I.relNilpotencyClass J = sInf {t : ℕ | 2 ≤ t ∧ I ^ t ≤ J} := by
  rfl

/-- Whenever `∃ t ≥ 2, I ^ t ≤ J`, the relative nilpotency index `I.relNilpotencyClass J` is at
least `2`. -/
theorem two_le_relNilpotencyClass {I J : Ideal R} (h : ∃ t ≥ 2, I ^ t ≤ J) :
    2 ≤ I.relNilpotencyClass J :=
  (Nat.sInf_mem (s := {t : ℕ | 2 ≤ t ∧ I ^ t ≤ J}) h).1

/-- Whenever `∃ t ≥ 2, I ^ t ≤ J`, the power `I ^ (I.relNilpotencyClass J)` is contained in
`J`. -/
theorem pow_relNilpotencyClass_le {I J : Ideal R} (h : ∃ t ≥ 2, I ^ t ≤ J) :
    I ^ (I.relNilpotencyClass J) ≤ J :=
  (Nat.sInf_mem (s := {t : ℕ | 2 ≤ t ∧ I ^ t ≤ J}) h).2

/-- Upper-bound introduction for `Ideal.relNilpotencyClass`: if `2 ≤ t` and `I ^ t ≤ J`, then
`I.relNilpotencyClass J ≤ t`. -/
theorem relNilpotencyClass_le {I J : Ideal R} {t : ℕ} (ht : 2 ≤ t) (hpow : I ^ t ≤ J) :
    I.relNilpotencyClass J ≤ t :=
  Nat.sInf_le (s := {t : ℕ | 2 ≤ t ∧ I ^ t ≤ J}) ⟨ht, hpow⟩

/-- The relative characteristic `I.relChar J` of ideals `I` and `J`, defined as the smallest
integer `s ≥ 1` such that `s • x ∈ J` for all `x ∈ I` (defaulting to `0` when no such `s`
exists). -/
noncomputable def relChar (I J : Ideal R) : ℕ :=
  sInf {s : ℕ | 1 ≤ s ∧ ∀ x ∈ I, s • x ∈ J}

/-- Definitional expansion of `Ideal.relChar I J`. -/
theorem relChar_def (I J : Ideal R) :
    I.relChar J = sInf {s : ℕ | 1 ≤ s ∧ ∀ x ∈ I, s • x ∈ J} := by
  rfl

/-- Whenever `∃ s ≥ 1, ∀ x ∈ I, s • x ∈ J`, the relative characteristic `I.relChar J` is at
least `1`. -/
theorem one_le_relChar {I J : Ideal R} (h : ∃ s ≥ 1, ∀ x ∈ I, s • x ∈ J) :
    1 ≤ I.relChar J :=
  (Nat.sInf_mem (s := {s : ℕ | 1 ≤ s ∧ ∀ x ∈ I, s • x ∈ J}) h).1

/-- Whenever `∃ s ≥ 1, ∀ x ∈ I, s • x ∈ J`, scaling any `x ∈ I` by `I.relChar J` lies in `J`. -/
theorem relChar_smul_mem {I J : Ideal R} (h : ∃ s ≥ 1, ∀ x ∈ I, s • x ∈ J) :
    ∀ x ∈ I, I.relChar J • x ∈ J :=
  (Nat.sInf_mem (s := {s : ℕ | 1 ≤ s ∧ ∀ x ∈ I, s • x ∈ J}) h).2

end Semiring

section CommRingSpan

/-- Over a commutative ring `R`, the nilpotency class of the principal ideal `Ideal.span {c}`
equals the element nilpotency class `_root_.nilpotencyClass c`. -/
theorem nilpotencyClass_span_singleton {R : Type*} [CommRing R] (c : R) :
    (Ideal.span {c}).nilpotencyClass = _root_.nilpotencyClass c := by
  rw [nilpotencyClass_def, _root_.nilpotencyClass]
  refine congrArg sInf (Set.ext fun k ↦ ?_)
  simp only [Set.mem_ofPred_eq, Ideal.span_singleton_pow, Ideal.span_singleton_eq_bot]

end CommRingSpan

section RingRelChar

variable {R : Type*} [Ring R]

/-- Over an associative ring `R`, if `∀ x ∈ I, s • x ∈ J`, then `I.relChar J ∣ s`. -/
theorem relChar_dvd_of_smul_mem {I J : Ideal R} {s : ℕ} (hs : ∀ x ∈ I, s • x ∈ J) :
    I.relChar J ∣ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · exact dvd_zero _
  · have hex : ∃ t ≥ 1, ∀ x ∈ I, t • x ∈ J := ⟨s, hs_pos, hs⟩
    set s₀ := I.relChar J
    have hs₀_pos : 0 < s₀ := one_le_relChar hex
    have hs₀_mem : ∀ x ∈ I, s₀ • x ∈ J := relChar_smul_mem hex
    refine Nat.dvd_of_mod_eq_zero ?_
    by_contra hmod
    have hmod_pos : 1 ≤ s % s₀ := Nat.pos_of_ne_zero hmod
    have hmod_mem : ∀ x ∈ I, (s % s₀) • x ∈ J := by
      intro x hx
      have hdecomp : s • x = (s / s₀) • (s₀ • x) + (s % s₀) • x := by
        rw [← mul_nsmul', ← add_nsmul, Nat.div_add_mod' s s₀]
      have hsub : (s % s₀) • x = s • x - (s / s₀) • (s₀ • x) :=
        eq_sub_of_add_eq' hdecomp.symm
      rw [hsub]
      exact J.sub_mem (hs x hx) (J.nsmul_mem (hs₀_mem x hx) (s / s₀))
    have hle : s₀ ≤ s % s₀ := Nat.sInf_le (s := {t : ℕ | 1 ≤ t ∧ ∀ x ∈ I, t • x ∈ J})
      ⟨hmod_pos, hmod_mem⟩
    exact absurd hle (not_le_of_gt (Nat.mod_lt s hs₀_pos))

/-- Over an associative ring `R`, if `∀ x ∈ I, s • x ∈ J` and every prime factor `q` of `s`
satisfies `I.relNilpotencyClass J ≤ q`, then every prime factor `p` of `I.relChar J` also
satisfies `I.relNilpotencyClass J ≤ p`. -/
theorem relNilpotencyClass_le_of_dvd_relChar {I J : Ideal R} {s p : ℕ}
    (hs : ∀ x ∈ I, s • x ∈ J) (hsp : ∀ q, q.Prime → q ∣ s → I.relNilpotencyClass J ≤ q)
    (hp : p.Prime) (hdvd : p ∣ I.relChar J) :
    I.relNilpotencyClass J ≤ p :=
  hsp p hp (hdvd.trans (relChar_dvd_of_smul_mem hs))

end RingRelChar

section QuotientRelInvariants

/-- Over a commutative ring `R`, the quotient image ideal `I.map (Ideal.Quotient.mk J)` satisfies
`(I.map (Ideal.Quotient.mk J)) ^ t = ⊥` in `R ⧸ J` if and only if `I ^ t ≤ J`. -/
theorem pow_map_quotient_eq_bot_iff {R : Type*} [CommRing R] (I J : Ideal R) (t : ℕ) :
    (I.map (Ideal.Quotient.mk J)) ^ t = ⊥ ↔ I ^ t ≤ J := by
  rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]

/-- Over an associative ring `R` and a two-sided ideal `J`,
`(∀ y ∈ I.map (Ideal.Quotient.mk J), s • y = 0) ↔ ∀ x ∈ I, s • x ∈ J`. -/
theorem nsmul_map_quotient_eq_zero_iff {R : Type*} [Ring R] (I J : Ideal R) [J.IsTwoSided]
    (s : ℕ) :
    (∀ y ∈ I.map (Ideal.Quotient.mk J), s • y = 0) ↔ ∀ x ∈ I, s • x ∈ J := by
  refine ⟨fun hy x hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · have h0 := hy (Ideal.Quotient.mk J x) (Ideal.mem_map_of_mem _ hx)
    rwa [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem] at h0
  · refine Submodule.span_induction (p := fun y _ ↦ s • y = 0)
      (fun z hz ↦ ?_) (smul_zero s) (fun u v _ _ hu hv ↦ by simp [smul_add, hu, hv])
      (fun c u _ hu ↦ ?_) hy
    · obtain ⟨x, hxI, rfl⟩ := hz
      rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem]
      exact hx x hxI
    · rw [smul_eq_mul, nsmul_eq_mul, ← mul_assoc, (Nat.cast_commute s c).eq, mul_assoc,
        ← nsmul_eq_mul, hu, mul_zero]

end QuotientRelInvariants

end NilpotencyAndRelative

/-! ### Nil ideal chains and CNC ideal chains -/

section IdealChains

variable {R : Type*} [Semiring R]

/-- A finite descending chain of ideals `N : Fin k → Ideal R` (`2 ≤ k`) is a nil chain
(`Ideal.IsNilChain N`) if `N ⟨k - 1, _⟩ = ⊥`, `N ⟨i + 1, _⟩ ≤ N ⟨i, _⟩`, and each step admits
an exponent `t ≥ 2` with `N ⟨i, _⟩ ^ t ≤ N ⟨i + 1, _⟩`. -/
def IsNilChain {k : ℕ} (N : Fin k → Ideal R) : Prop :=
  2 ≤ k ∧
    (∃ h : 0 < k, N ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = ⊥) ∧
    (∀ i : Fin (k - 1), N ⟨i.val + 1, by omega⟩ ≤ N ⟨i.val, by omega⟩) ∧
    (∀ i : Fin (k - 1), ∃ t ≥ 2, N ⟨i.val, by omega⟩ ^ t ≤ N ⟨i.val + 1, by omega⟩)

/-- Definitional expansion of `Ideal.IsNilChain N`. -/
theorem isNilChain_def {k : ℕ} (N : Fin k → Ideal R) :
    IsNilChain N =
      (2 ≤ k ∧
        (∃ h : 0 < k, N ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = ⊥) ∧
        (∀ i : Fin (k - 1), N ⟨i.val + 1, by omega⟩ ≤ N ⟨i.val, by omega⟩) ∧
        (∀ i : Fin (k - 1), ∃ t ≥ 2, N ⟨i.val, by omega⟩ ^ t ≤ N ⟨i.val + 1, by omega⟩)) := by
  rfl

/-- Characterization of `Ideal.IsNilChain N`. -/
@[grind =]
theorem isNilChain_iff {k : ℕ} {N : Fin k → Ideal R} :
    IsNilChain N ↔
      2 ≤ k ∧
        (∃ h : 0 < k, N ⟨k - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = ⊥) ∧
        (∀ i : Fin (k - 1), N ⟨i.val + 1, by omega⟩ ≤ N ⟨i.val, by omega⟩) ∧
        (∀ i : Fin (k - 1), ∃ t ≥ 2, N ⟨i.val, by omega⟩ ^ t ≤ N ⟨i.val + 1, by omega⟩) := by
  rfl

private lemma isNilChain_add_le {k : ℕ} {N : Fin k → Ideal R} (hN : IsNilChain N) (a : Fin k) :
    ∀ m : ℕ, ∀ hm : a.val + m < k, N ⟨a.val + m, hm⟩ ≤ N a
  | 0, hm => by
    have ha : (⟨a.val + 0, hm⟩ : Fin k) = a := Fin.ext rfl
    rw [ha]
  | m + 1, hm => by
    have hm' : a.val + m < k := by omega
    have hstep : N ⟨a.val + m + 1, hm⟩ ≤ N ⟨a.val + m, hm'⟩ := hN.2.2.1 ⟨a.val + m, by omega⟩
    exact hstep.trans (isNilChain_add_le hN a m hm')

/-- A nil chain `N : Fin k → Ideal R` is antitone (`a ≤ b → N b ≤ N a`). -/
theorem IsNilChain.antitone {k : ℕ} {N : Fin k → Ideal R} (hN : IsNilChain N) : Antitone N := by
  intro a b hab
  have ha_lt : a.val < k := a.isLt
  have hb_lt : b.val < k := b.isLt
  have hm : a.val + (b.val - a.val) < k := by omega
  have hb : b = ⟨a.val + (b.val - a.val), hm⟩ := Fin.ext (by dsimp; omega)
  rw [hb]
  exact isNilChain_add_le hN a (b.val - a.val) hm

private lemma ideal_pow_mul_of_ne_zero (I : Ideal R) {t : ℕ} (ht : t ≠ 0) :
    ∀ m : ℕ, I ^ (t * m) = (I ^ t) ^ m
  | 0 => by simp [Submodule.pow_zero]
  | m + 1 => by
    rw [Nat.mul_succ, Submodule.pow_add I ht, ideal_pow_mul_of_ne_zero I ht m, Submodule.pow_succ]

private lemma isNilpotent_of_sub_eq {k : ℕ} {N : Fin k → Ideal R} (hN : IsNilChain N) :
    ∀ d : ℕ, ∀ i : Fin k, (k - 1) - i.val = d → IsNilpotent (N i)
  | 0, i, hi => by
    obtain ⟨hk_pos, hbot⟩ := hN.2.1
    have hi_lt : i.val < k := i.isLt
    have hik : i = ⟨k - 1, Nat.sub_lt hk_pos Nat.zero_lt_one⟩ := Fin.ext (by dsimp; omega)
    rw [hik, hbot]
    exact ⟨1, by simp⟩
  | d + 1, i, hi => by
    have hi_lt : i.val < k - 1 := by omega
    let i' : Fin k := ⟨i.val + 1, by omega⟩
    obtain ⟨m, hm⟩ := isNilpotent_of_sub_eq hN d i' (by dsimp [i']; omega)
    obtain ⟨t, ht, hpow⟩ := hN.2.2.2 ⟨i.val, hi_lt⟩
    refine ⟨t * m, ?_⟩
    rw [Ideal.zero_eq_bot] at hm ⊢
    rw [ideal_pow_mul_of_ne_zero (N i) (by omega : t ≠ 0), ← le_bot_iff, ← hm]
    exact Ideal.pow_right_mono hpow m

/-- Every ideal `N i` in a nil chain `N : Fin k → Ideal R` is nilpotent. -/
theorem IsNilChain.isNilpotent_apply {k : ℕ} {N : Fin k → Ideal R} (hN : IsNilChain N) (i : Fin k) :
    IsNilpotent (N i) :=
  isNilpotent_of_sub_eq hN ((k - 1) - i.val) i rfl

/-- Every ideal `N i` in a nil chain `N : Fin k → Ideal R` is nil (`Ideal.IsNil (N i)`). -/
theorem IsNilChain.isNil_apply {k : ℕ} {N : Fin k → Ideal R} (hN : IsNilChain N) (i : Fin k) :
    (N i).IsNil :=
  Ideal.IsNil.of_isNilpotent (hN.isNilpotent_apply i)

/-- A finite descending chain of ideals `N : Fin k → Ideal R` is a Chain-Nilpotent-Characteristic
(CNC) ideal chain (`Ideal.IsCNCChain N`) if `Ideal.IsNilChain N` and each step `(N_i, N_{i+1})`
admits an integer `s ≥ 1` with `∀ x ∈ N_i, s • x ∈ N_{i+1}` such that every prime factor `p` of
`s` satisfies `N_i.relNilpotencyClass N_{i+1} ≤ p`. -/
def IsCNCChain {k : ℕ} (N : Fin k → Ideal R) : Prop :=
  IsNilChain N ∧
    ∀ i : Fin (k - 1),
      ∃ s ≥ 1,
        (∀ x ∈ N ⟨i.val, by omega⟩, s • x ∈ N ⟨i.val + 1, by omega⟩) ∧
          ∀ p, p.Prime → p ∣ s →
            Ideal.relNilpotencyClass (N ⟨i.val, by omega⟩) (N ⟨i.val + 1, by omega⟩) ≤ p

/-- Definitional expansion of `Ideal.IsCNCChain N`. -/
theorem isCNCChain_def {k : ℕ} (N : Fin k → Ideal R) :
    IsCNCChain N =
      (IsNilChain N ∧
        ∀ i : Fin (k - 1),
          ∃ s ≥ 1,
            (∀ x ∈ N ⟨i.val, by omega⟩, s • x ∈ N ⟨i.val + 1, by omega⟩) ∧
              ∀ p, p.Prime → p ∣ s →
                Ideal.relNilpotencyClass (N ⟨i.val, by omega⟩) (N ⟨i.val + 1, by omega⟩) ≤ p) := by
  rfl

/-- Characterization of `Ideal.IsCNCChain N`. -/
@[grind =]
theorem isCNCChain_iff {k : ℕ} {N : Fin k → Ideal R} :
    IsCNCChain N ↔
      IsNilChain N ∧
        ∀ i : Fin (k - 1),
          ∃ s ≥ 1,
            (∀ x ∈ N ⟨i.val, by omega⟩, s • x ∈ N ⟨i.val + 1, by omega⟩) ∧
              ∀ p, p.Prime → p ∣ s →
                Ideal.relNilpotencyClass (N ⟨i.val, by omega⟩) (N ⟨i.val + 1, by omega⟩) ≤ p := by
  rfl

/-- Product of the relative characteristics `∏ i : Fin (k - 1), (N_i).relChar N_{i+1}` along a
chain of ideals `N : Fin k → Ideal R`. -/
noncomputable def chainCharProd {k : ℕ} (N : Fin k → Ideal R) : ℕ :=
  ∏ i : Fin (k - 1), Ideal.relChar (N ⟨i.val, by omega⟩) (N ⟨i.val + 1, by omega⟩)

/-- Definitional expansion of `Ideal.chainCharProd N`. -/
theorem chainCharProd_def {k : ℕ} (N : Fin k → Ideal R) :
    chainCharProd N =
      ∏ i : Fin (k - 1), Ideal.relChar (N ⟨i.val, by omega⟩) (N ⟨i.val + 1, by omega⟩) := by
  rfl

end IdealChains

/-! ### Nilpotent-power chains -/

section PowChain

section SemiringPowChain

variable {R : Type*} [Semiring R]

/-- The ideal-power chain `i ↦ N ^ (i.1 + 1)` of length `k` associated to an ideal `N`. -/
def powChain (N : Ideal R) (k : ℕ) : Fin k → Ideal R :=
  fun i ↦ N ^ (i.val + 1)

/-- Definitional expansion of `Ideal.powChain N k`. -/
theorem powChain_def (N : Ideal R) (k : ℕ) :
    N.powChain k = fun i : Fin k ↦ N ^ (i.val + 1) := by
  rfl

/-- Evaluation of `Ideal.powChain N k` at index `i : Fin k`. -/
@[simp]
theorem powChain_apply (N : Ideal R) (k : ℕ) (i : Fin k) :
    N.powChain k i = N ^ (i.val + 1) := by
  rfl

/-- If `2 ≤ k` and `N ^ k = ⊥`, then `N.powChain k` is a nil chain (`Ideal.IsNilChain`). -/
theorem isNilChain_powChain {N : Ideal R} {k : ℕ} (hk : 2 ≤ k) (hNk : N ^ k = ⊥) :
    IsNilChain (N.powChain k) := by
  refine ⟨hk, ⟨by omega, ?_⟩, fun i ↦ ?_, fun i ↦ ⟨2, le_rfl, ?_⟩⟩
  · simp [Nat.sub_add_cancel (by omega : 1 ≤ k), hNk]
  · have hi_lt : i.val < k - 1 := i.isLt
    exact Ideal.pow_le_pow_right (by dsimp; omega)
  · dsimp [powChain]
    rw [Submodule.pow_succ, Submodule.pow_one, ← Submodule.pow_add N (Nat.succ_ne_zero i.val)]
    exact Ideal.pow_le_pow_right (by omega)

private lemma nsmul_pow_eq_zero {N : Ideal R} {s : ℕ} (hsN : ∀ x ∈ N, s • x = 0) :
    ∀ {m : ℕ}, 1 ≤ m → ∀ {x : R}, x ∈ N ^ m → s • x = 0
  | 0, hm, _, _ => absurd hm (by omega)
  | 1, _, x, hx => by
    rw [Submodule.pow_one] at hx
    exact hsN x hx
  | m + 2, _, x, hx => by
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [nsmul_eq_mul, ← mul_assoc, ← nsmul_eq_mul,
        nsmul_pow_eq_zero hsN (by omega : 1 ≤ m + 1) ha, zero_mul]
    · rw [smul_add, hu, hv, add_zero]

private lemma relNilpotencyClass_powChain_le (N : Ideal R) (k : ℕ) (i : Fin (k - 1)) :
    Ideal.relNilpotencyClass ((N.powChain k) ⟨i.val, by omega⟩)
      ((N.powChain k) ⟨i.val + 1, by omega⟩) ≤ 2 := by
  refine relNilpotencyClass_le (le_rfl : 2 ≤ 2) ?_
  dsimp [powChain]
  rw [Submodule.pow_succ, Submodule.pow_one, ← Submodule.pow_add N (Nat.succ_ne_zero i.val)]
  exact Ideal.pow_le_pow_right (by omega)

/-- If `2 ≤ k`, `N ^ k = ⊥`, `1 ≤ s`, and `∀ x ∈ N, s • x = 0`, then `N.powChain k` is a CNC
ideal chain (`Ideal.IsCNCChain`). -/
theorem isCNCChain_powChain {N : Ideal R} {k s : ℕ} (hk : 2 ≤ k) (hNk : N ^ k = ⊥)
    (hs : 1 ≤ s) (hsN : ∀ x ∈ N, s • x = 0) :
    IsCNCChain (N.powChain k) := by
  refine ⟨isNilChain_powChain hk hNk, fun i ↦ ⟨s, hs, fun x hx ↦ ?_, fun p hp _ ↦ ?_⟩⟩
  · rw [powChain_apply] at hx ⊢
    rw [nsmul_pow_eq_zero hsN (Nat.succ_pos i.val) hx]
    exact Ideal.zero_mem _
  · exact (relNilpotencyClass_powChain_le N k i).trans hp.two_le

end SemiringPowChain

section RingPowChain

/-- Over an associative ring `R`, if `∀ x ∈ N, s • x = 0`, then
`Ideal.chainCharProd (N.powChain k) ∣ s ^ (k - 1)`. -/
theorem chainCharProd_powChain_dvd {R : Type*} [Ring R] {N : Ideal R} {k s : ℕ}
    (hsN : ∀ x ∈ N, s • x = 0) :
    chainCharProd (N.powChain k) ∣ s ^ (k - 1) := by
  rw [chainCharProd_def]
  have hdvd : ∀ i : Fin (k - 1),
      ((N.powChain k) ⟨i.val, by omega⟩).relChar ((N.powChain k) ⟨i.val + 1, by omega⟩) ∣ s := by
    intro i
    refine relChar_dvd_of_smul_mem fun x hx ↦ ?_
    rw [powChain_apply] at hx ⊢
    rw [nsmul_pow_eq_zero hsN (Nat.succ_pos i.val) hx]
    exact Ideal.zero_mem _
  calc
    ∏ i : Fin (k - 1),
        ((N.powChain k) ⟨i.val, by omega⟩).relChar ((N.powChain k) ⟨i.val + 1, by omega⟩)
      ∣ ∏ _i : Fin (k - 1), s := Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ hdvd i
    _ = s ^ (k - 1) := by simp

end RingPowChain

section CommRingPowChain

variable {R : Type*} [CommRing R]

private lemma smul_mem_powChain_of_natCast_mem {N : Ideal R} {k s : ℕ} (hsN : (s : R) ∈ N)
    (i : Fin (k - 1)) {x : R} (hx : x ∈ (N.powChain k) ⟨i.val, by omega⟩) :
    s • x ∈ (N.powChain k) ⟨i.val + 1, by omega⟩ := by
  rw [powChain_apply] at hx ⊢
  rw [nsmul_eq_mul, mul_comm (s : R) x, Submodule.pow_succ]
  exact Ideal.mul_mem_mul hx hsN

/-- If `2 ≤ k`, `N ^ k = ⊥`, `1 ≤ s`, and `(s : R) ∈ N`, then `N.powChain k` is a CNC ideal
chain (`Ideal.IsCNCChain`). -/
theorem isCNCChain_powChain_of_natCast_mem {N : Ideal R} {k s : ℕ} (hk : 2 ≤ k) (hNk : N ^ k = ⊥)
    (hs : 1 ≤ s) (hsN : (s : R) ∈ N) :
    IsCNCChain (N.powChain k) :=
  ⟨isNilChain_powChain hk hNk, fun i ↦
    ⟨s, hs, fun _ hx ↦ smul_mem_powChain_of_natCast_mem hsN i hx,
      fun _ hp _ ↦ (relNilpotencyClass_powChain_le N k i).trans hp.two_le⟩⟩

/-- Over a commutative ring `R`, if `(s : R) ∈ N`, then
`Ideal.chainCharProd (N.powChain k) ∣ s ^ (k - 1)`. -/
theorem chainCharProd_powChain_dvd_of_natCast_mem {N : Ideal R} {k s : ℕ}
    (hsN : (s : R) ∈ N) :
    chainCharProd (N.powChain k) ∣ s ^ (k - 1) := by
  have hdvd : ∀ i : Fin (k - 1),
      ((N.powChain k) ⟨i.val, by omega⟩).relChar ((N.powChain k) ⟨i.val + 1, by omega⟩) ∣ s :=
    fun i ↦ relChar_dvd_of_smul_mem fun _ hx ↦ smul_mem_powChain_of_natCast_mem hsN i hx
  simpa [chainCharProd_def] using
    Finset.prod_dvd_prod_of_dvd _ _ fun i (_ : i ∈ Finset.univ) ↦ hdvd i

end CommRingPowChain

end PowChain

/-! ### Concrete `[Nontrivial]` witness on `ZMod 125` -/

/-- Concrete `[Nontrivial]` 3-step CNC ideal-chain witness on `ZMod 125`:
for `N = Ideal.span {(5 : ZMod 125)}`, `N.nilpotencyClass = 3`, `N.powChain 3` satisfies
`Ideal.IsCNCChain`, and `Ideal.chainCharProd (N.powChain 3) = 25`. -/
theorem zmod_125_cnc_chain_witness :
    let N : Ideal (ZMod 125) := Ideal.span {(5 : ZMod 125)}
    Nontrivial (ZMod 125) ∧
    N.nilpotencyClass = 3 ∧
    IsCNCChain (N.powChain 3) ∧
    chainCharProd (N.powChain 3) = 25 := by
  dsimp only
  let N : Ideal (ZMod 125) := Ideal.span {(5 : ZMod 125)}
  have hN3 : N ^ 3 = ⊥ := by
    rw [Ideal.span_singleton_pow, (by decide : (5 : ZMod 125) ^ 3 = 0),
      Ideal.span_singleton_eq_bot.mpr rfl]
  have hnil : N.nilpotencyClass = 3 := by
    rw [nilpotencyClass_span_singleton]
    exact ZMod.nilpotencyClass_natCast_pow (b := 5) (m := 3) (by decide) (by decide)
  have h5N : (5 : ZMod 125) ∈ N := Ideal.mem_span_singleton_self _
  have hcnc : IsCNCChain (N.powChain 3) :=
    isCNCChain_powChain_of_natCast_mem (by decide) hN3 (by decide) h5N
  have hstep : ∀ i : Fin (3 - 1),
      ((N.powChain 3) ⟨i.val, by omega⟩).relChar ((N.powChain 3) ⟨i.val + 1, by omega⟩) = 5 := by
    intro i
    have hsmul : ∀ x ∈ (N.powChain 3) ⟨i.val, by omega⟩,
        (5 : ℕ) • x ∈ (N.powChain 3) ⟨i.val + 1, by omega⟩ :=
      fun _ hx ↦ smul_mem_powChain_of_natCast_mem h5N i hx
    have hdvd : ((N.powChain 3) ⟨i.val, by omega⟩).relChar
        ((N.powChain 3) ⟨i.val + 1, by omega⟩) ∣ 5 :=
      relChar_dvd_of_smul_mem hsmul
    rcases (Nat.dvd_prime Nat.prime_five).mp hdvd with h1 | h5
    · exfalso
      have hmem1 := relChar_smul_mem ⟨5, by omega, hsmul⟩
      rw [h1] at hmem1
      rcases i with ⟨idx, hidx⟩
      have hidx2 : idx = 0 ∨ idx = 1 := by omega
      rcases hidx2 with rfl | rfl
      · have h5mem : (5 : ZMod 125) ∈ N.powChain 3 ⟨0, by decide⟩ := by
          rw [powChain_apply, Submodule.pow_one]
          exact h5N
        have h5in : (5 : ZMod 125) ∈ N ^ 2 := by
          have h := hmem1 5 h5mem
          rw [one_nsmul, powChain_apply] at h
          exact h
        rw [Ideal.span_singleton_pow, (by decide : (5 : ZMod 125) ^ 2 = 25),
          Ideal.mem_span_singleton'] at h5in
        obtain ⟨k, hk⟩ := h5in
        have hkval : (k.val * (25 : ZMod 125).val) % 125 = (5 : ZMod 125).val := by
          simpa [ZMod.val_mul] using congrArg ZMod.val hk
        have h25v : (25 : ZMod 125).val = 25 := by decide
        have h5v : (5 : ZMod 125).val = 5 := by decide
        rw [h25v, h5v] at hkval
        omega
      · have h25mem : (25 : ZMod 125) ∈ N.powChain 3 ⟨1, by decide⟩ := by
          rw [powChain_apply, Ideal.span_singleton_pow, (by decide : (5 : ZMod 125) ^ 2 = 25)]
          exact Ideal.mem_span_singleton_self _
        have h25in : (25 : ZMod 125) ∈ N ^ 3 := by
          have h := hmem1 25 h25mem
          rw [one_nsmul, powChain_apply] at h
          exact h
        rw [hN3, Ideal.mem_bot] at h25in
        exact (by decide : (25 : ZMod 125) ≠ 0) h25in
    · exact h5
  have hprod : chainCharProd (N.powChain 3) = 25 := by
    rw [chainCharProd_def, Fin.prod_univ_two, hstep 0, hstep 1]
    decide
  exact ⟨⟨⟨0, 1, by decide⟩⟩, hnil, hcnc, hprod⟩

end Ideal
