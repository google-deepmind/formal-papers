module

public import PaperLib.Combinatorics.Design.ComplementarySequence.Basic
public import PaperLib.Combinatorics.LegendrePair.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Periodic Autocorrelation, Dihedral/Multiplier Symmetries, and Legendre Pairs on `Fin ℓ`

This module develops finite `Fin ℓ → R` periodic sequences, dihedral and `ZMod ℓ` multiplier
symmetries, and Legendre pairs of odd length `ℓ`, bridged canonically to
`Combinatorics.IsBinarySeq`, `Combinatorics.periodicAutocorr`, `Combinatorics.IsLegendrePair`,
`PaperLib.ZMod.paf`, and `PaperLib.ZMod.IsLegendrePair`:

1. **Multipliers (`Finset.IsZModMultiplier`)**: closure under `1`, `*`, `⁻¹`, and complement.
2. **Autocorrelation & power sums (`PeriodicSeq.paf`, `powerSumOne`, `powerSumTwo`,
   `elemSymmTwo`)**: modular periodicity, reflection symmetry, Newton's identity, and ring homs.
3. **Dihedral symmetries (`PeriodicSeq.shift`, `shiftInt`, `reverse`)**: invariance of `paf`,
   `powerSumOne`, and `powerSumTwo`, plus inner products of shifted copies.
4. **Sign sequences, orbits, and Legendre pairs (`PeriodicSeq.IsSignSeq`, `seqOfZModSupport`,
   `orbitUnion`, `PeriodicSeq.IsLegendrePair`)**: automatic balance `p₁(a)^2 = 1`, symmetry
   closure, sum-one normalization, concrete witnesses, and upstream `Combinatorics`/`ZMod` bridges.

## Main declarations

- `Finset.IsZModMultiplier`, `Finset.isZModMultiplier_iff_forall_mem`,
  `Finset.IsZModMultiplier.one`, `.mul`, `.inv`, `.compl`.
- `PeriodicSeq.cyclicAdd`, `PeriodicSeq.cyclicAddEquiv`, `PeriodicSeq.paf`,
  `PeriodicSeq.powerSumOne`, `PeriodicSeq.powerSumTwo`, `PeriodicSeq.elemSymmTwo`,
  `PeriodicSeq.paf_sub_self`, `PeriodicSeq.sum_paf_eq_powerSumOne_sq`,
  `PeriodicSeq.two_mul_elemSymmTwo_eq`, `PeriodicSeq.elemSymmTwo_eq_div`.
- `PeriodicSeq.shift`, `PeriodicSeq.shiftInt`, `PeriodicSeq.reverse`, `PeriodicSeq.paf_shift`,
  `PeriodicSeq.paf_shiftInt`, `PeriodicSeq.paf_reverse`, `PeriodicSeq.paf_neg`.
- `PeriodicSeq.IsSignSeq`, `PeriodicSeq.normalizeSumOne`, `PeriodicSeq.oneBasedZMod`,
  `PeriodicSeq.oneBasedZModEquiv`, `PeriodicSeq.supportPos`, `PeriodicSeq.supportNeg`,
  `PeriodicSeq.IsSeqMultiplier`, `PeriodicSeq.orbitUnion`, `PeriodicSeq.seqOfZModSupport`,
  `PeriodicSeq.isSeqMultiplier_seqOfZModSupport_orbitUnion`, `PeriodicSeq.IsSeqMultiplier.paf_*`.
- `PeriodicSeq.IsLegendrePair`, `PeriodicSeq.IsLegendrePair.paf_add_eq_of_lt`,
  `PeriodicSeq.IsLegendrePair.powerSumOne_sq_add_sq`,
  `PeriodicSeq.isLegendrePair_iff_abs_sum_eq_one`,
  `PeriodicSeq.IsLegendrePair.normalizeSumOne`, `PeriodicSeq.isSignSeq_iff_combinatorics`,
  `PeriodicSeq.periodicAutocorr_eq_paf`, `PeriodicSeq.isLegendrePair_iff_combinatorics`,
  `PeriodicSeq.paf_eq_zmod_paf`, `PeriodicSeq.isLegendrePair_iff_zmod`.

## References

* Ilias Kotsireas, Christoph Koutschan, *Legendre pairs of lengths $\ell \equiv 0$ (mod $3$)*,
  arXiv:2101.03116 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace Finset

/-- A unit `t ∈ (ZMod ℓ)ˣ` is a multiplier of `I ⊆ ZMod ℓ` if `t · I = I + g` for some `g`. -/
def IsZModMultiplier {ℓ : ℕ} (I : Finset (ZMod ℓ)) (t : (ZMod ℓ)ˣ) : Prop :=
  ∃ g : ZMod ℓ, I.image (fun x ↦ (t : ZMod ℓ) * x) = I.image (fun x ↦ x + g)

lemma isZModMultiplier_def {ℓ : ℕ} (I : Finset (ZMod ℓ)) (t : (ZMod ℓ)ˣ) :
    I.IsZModMultiplier t =
      ∃ g : ZMod ℓ, I.image (fun x ↦ (t : ZMod ℓ) * x) = I.image (fun x ↦ x + g) := by
  unfold IsZModMultiplier; rfl

/-- Pointwise characterization of `Finset.IsZModMultiplier`: `t` is a multiplier of `I` iff there
exists `g ∈ ZMod ℓ` such that `x ∈ I ↔ t * x - g ∈ I` for all `x ∈ ZMod ℓ`. -/
theorem isZModMultiplier_iff_forall_mem {ℓ : ℕ} {I : Finset (ZMod ℓ)} {t : (ZMod ℓ)ˣ} :
    I.IsZModMultiplier t ↔ ∃ g : ZMod ℓ, ∀ x : ZMod ℓ, x ∈ I ↔ (t : ZMod ℓ) * x - g ∈ I := by
  refine ⟨?_, ?_⟩
  · rintro ⟨g, hg⟩; refine ⟨g, fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩⟩
    · rcases mem_image.mp (hg ▸ mem_image_of_mem _ hx) with ⟨y, hy, hy_eq⟩
      rwa [← hy_eq, add_sub_cancel_right]
    · have htx : (t : ZMod ℓ) * x ∈ I.image (fun y ↦ (t : ZMod ℓ) * y) := by
        rw [hg]; exact mem_image.mpr ⟨(t : ZMod ℓ) * x - g, hx, sub_add_cancel _ _⟩
      rcases mem_image.mp htx with ⟨y, hy, hy_eq⟩
      have hxy : y = x := by
        simpa [← mul_assoc] using congrArg (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * ·) hy_eq
      rwa [← hxy]
  · rintro ⟨g, hg⟩; refine ⟨g, ext fun z ↦ ?_⟩; simp only [mem_image]
    refine ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨(t : ZMod ℓ) * x - g, (hg x).mp hx, hzx ▸ sub_add_cancel _ _⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    refine ⟨((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (y + g), ?_, by rw [← mul_assoc, Units.mul_inv, one_mul]⟩
    rwa [hg, ← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel_right]

/-- The identity unit `1 ∈ (ZMod ℓ)ˣ` is a multiplier of every subset `I ⊆ ZMod ℓ`. -/
theorem IsZModMultiplier.one {ℓ : ℕ} (I : Finset (ZMod ℓ)) : I.IsZModMultiplier 1 := ⟨0, by simp⟩

/-- Multipliers of a subset `I ⊆ ZMod ℓ` are closed under multiplication in `(ZMod ℓ)ˣ`. -/
theorem IsZModMultiplier.mul {ℓ : ℕ} {I : Finset (ZMod ℓ)} {t₁ t₂ : (ZMod ℓ)ˣ}
    (h₁ : I.IsZModMultiplier t₁) (h₂ : I.IsZModMultiplier t₂) : I.IsZModMultiplier (t₁ * t₂) := by
  rcases isZModMultiplier_iff_forall_mem.mp h₁ with ⟨g₁, hg₁⟩
  rcases isZModMultiplier_iff_forall_mem.mp h₂ with ⟨g₂, hg₂⟩
  refine isZModMultiplier_iff_forall_mem.mpr ⟨(t₁ : ZMod ℓ) * g₂ + g₁, fun x ↦ ?_⟩
  rw [hg₂ x, hg₁, show (t₁ : ZMod ℓ) * ((t₂ : ZMod ℓ) * x - g₂) - g₁ =
    ((t₁ * t₂ : (ZMod ℓ)ˣ) : ZMod ℓ) * x - ((t₁ : ZMod ℓ) * g₂ + g₁) by push_cast; ring]

/-- Multipliers of a subset `I ⊆ ZMod ℓ` are closed under inversion in `(ZMod ℓ)ˣ`. -/
theorem IsZModMultiplier.inv {ℓ : ℕ} {I : Finset (ZMod ℓ)} {t : (ZMod ℓ)ˣ}
    (h : I.IsZModMultiplier t) : I.IsZModMultiplier t⁻¹ := by
  rcases isZModMultiplier_iff_forall_mem.mp h with ⟨g, hg⟩
  refine isZModMultiplier_iff_forall_mem.mpr ⟨-(((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * g), fun x ↦ ?_⟩
  have hspec := hg (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (x + g))
  have hsimp : (t : ZMod ℓ) * (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (x + g)) - g = x := by
    rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel_right]
  rw [show ((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * x - -(((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * g) =
    ((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (x + g) by ring]
  exact (hsimp ▸ hspec).symm

/-- For `ℓ ≠ 0`, any multiplier of `I ⊆ ZMod ℓ` is also a multiplier of its complement `Iᶜ`. -/
theorem IsZModMultiplier.compl {ℓ : ℕ} [NeZero ℓ] {I : Finset (ZMod ℓ)} {t : (ZMod ℓ)ˣ}
    (h : I.IsZModMultiplier t) : Iᶜ.IsZModMultiplier t := by
  rcases isZModMultiplier_iff_forall_mem.mp h with ⟨g, hg⟩
  exact isZModMultiplier_iff_forall_mem.mpr ⟨g, fun x ↦ by simp only [mem_compl, hg x]⟩

end Finset

namespace PeriodicSeq

section CyclicIndex

variable {ℓ : ℕ}

/-- Cyclic forward translation `(i + s) mod ℓ` on `Fin ℓ`. -/
@[expose] def cyclicAdd (i : Fin ℓ) (s : ℕ) : Fin ℓ :=
  ⟨(i.val + s) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma cyclicAdd_def (i : Fin ℓ) (s : ℕ) :
    cyclicAdd i s = ⟨(i.val + s) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

@[simp] lemma cyclicAdd_val (i : Fin ℓ) (s : ℕ) : (cyclicAdd i s).val = (i.val + s) % ℓ := rfl

@[simp] lemma cyclicAdd_zero (i : Fin ℓ) : cyclicAdd i 0 = i := by
  ext; simp [Nat.mod_eq_of_lt i.isLt]

@[simp] lemma cyclicAdd_mod (i : Fin ℓ) (s : ℕ) : cyclicAdd i (s % ℓ) = cyclicAdd i s := by
  ext; simp

@[simp] lemma cyclicAdd_add_length (i : Fin ℓ) (s : ℕ) : cyclicAdd i (s + ℓ) = cyclicAdd i s := by
  ext; simp [← add_assoc]

lemma cyclicAdd_add (i : Fin ℓ) (s₁ s₂ : ℕ) :
    cyclicAdd (cyclicAdd i s₁) s₂ = cyclicAdd i (s₁ + s₂) := by ext; simp [add_assoc]

/-- Cyclic forward translation by `s` as a bijection on `Fin ℓ`. -/
@[expose] def cyclicAddEquiv (s : ℕ) : Fin ℓ ≃ Fin ℓ where
  toFun i := cyclicAdd i s
  invFun i := ⟨(i.val + ℓ - s % ℓ) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  left_inv i := by
    ext
    have hs : s % ℓ < ℓ := Nat.mod_lt s (Nat.zero_lt_of_lt i.isLt)
    have hℓ_mod : ℓ ≡ 0 [MOD ℓ] := by simp [Nat.ModEq]
    have hmod : ((i.val + s) % ℓ + ℓ - s % ℓ) ≡ i.val [MOD ℓ] := by
      apply Nat.ModEq.add_right_cancel' (s % ℓ)
      rw [Nat.sub_add_cancel (by omega : s % ℓ ≤ (i.val + s) % ℓ + ℓ)]
      calc
        (i.val + s) % ℓ + ℓ ≡ (i.val + s) % ℓ + 0 [MOD ℓ] := (Nat.ModEq.refl _).add hℓ_mod
        _ = (i.val + s) % ℓ := by omega
        _ ≡ i.val + s [MOD ℓ] := Nat.mod_modEq _ _
        _ ≡ i.val + s % ℓ [MOD ℓ] := (Nat.ModEq.refl _).add (Nat.mod_modEq s ℓ).symm
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using hmod
  right_inv i := by
    ext
    have hs : s % ℓ < ℓ := Nat.mod_lt s (Nat.zero_lt_of_lt i.isLt)
    have hℓ_mod : ℓ ≡ 0 [MOD ℓ] := by simp [Nat.ModEq]
    have hmod : ((i.val + ℓ - s % ℓ) % ℓ + s) ≡ i.val [MOD ℓ] := by
      calc
        (i.val + ℓ - s % ℓ) % ℓ + s ≡ (i.val + ℓ - s % ℓ) + s % ℓ [MOD ℓ] :=
          (Nat.mod_modEq _ _).add (Nat.mod_modEq s ℓ).symm
        _ = i.val + ℓ := by omega
        _ ≡ i.val + 0 [MOD ℓ] := (Nat.ModEq.refl _).add hℓ_mod
        _ = i.val := by omega
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt] using hmod

@[simp] lemma cyclicAddEquiv_apply (s : ℕ) (i : Fin ℓ) : cyclicAddEquiv s i = cyclicAdd i s := rfl

@[simp] lemma cyclicAddEquiv_symm_val (s : ℕ) (i : Fin ℓ) :
    ((cyclicAddEquiv s).symm i).val = (i.val + ℓ - s % ℓ) % ℓ := rfl

end CyclicIndex

section CoreDefs

variable {ℓ : ℕ}

/-- First power sum `p₁(a) = ∑ i, a i` of a finite sequence `a : Fin ℓ → R`. -/
@[expose] def powerSumOne {R : Type*} [AddCommMonoid R] (a : Fin ℓ → R) : R :=
  ∑ i : Fin ℓ, a i

lemma powerSumOne_def {R : Type*} [AddCommMonoid R] (a : Fin ℓ → R) :
    powerSumOne a = ∑ i : Fin ℓ, a i := rfl

/-- Periodic autocorrelation function `PAF(a, s) = ∑ i, a i * a ((i + s) mod ℓ)` of `a`. -/
@[expose] def paf {R : Type*} [Semiring R] (a : Fin ℓ → R) (s : ℕ) : R :=
  ∑ i : Fin ℓ, a i * a ⟨(i.val + s) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma paf_def {R : Type*} [Semiring R] (a : Fin ℓ → R) (s : ℕ) :
    paf a s = ∑ i : Fin ℓ, a i * a ⟨(i.val + s) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

lemma paf_eq_sum_cyclicAdd {R : Type*} [Semiring R] (a : Fin ℓ → R) (s : ℕ) :
    paf a s = ∑ i : Fin ℓ, a i * a (cyclicAdd i s) := rfl

/-- Second power sum `p₂(a) = ∑ i, a i ^ 2` of a finite sequence `a : Fin ℓ → R`. -/
@[expose] def powerSumTwo {R : Type*} [Semiring R] (a : Fin ℓ → R) : R :=
  ∑ i : Fin ℓ, a i ^ 2

lemma powerSumTwo_def {R : Type*} [Semiring R] (a : Fin ℓ → R) :
    powerSumTwo a = ∑ i : Fin ℓ, a i ^ 2 := rfl

/-- Second elementary symmetric sum `e₂(a) = ∑_{i < j} a i * a j` of `a : Fin ℓ → R`. -/
@[expose] def elemSymmTwo {R : Type*} [Semiring R] (a : Fin ℓ → R) : R :=
  ∑ p ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p ↦ p.1 < p.2), a p.1 * a p.2

lemma elemSymmTwo_def {R : Type*} [Semiring R] (a : Fin ℓ → R) :
    elemSymmTwo a =
      ∑ p ∈ (Finset.univ : Finset (Fin ℓ × Fin ℓ)).filter (fun p ↦ p.1 < p.2),
        a p.1 * a p.2 := rfl

end CoreDefs

section AlgebraicIdentities

variable {ℓ : ℕ}

@[simp] theorem paf_zero {R : Type*} [Semiring R] (a : Fin ℓ → R) :
    paf a 0 = powerSumTwo a := by
  simp only [paf_eq_sum_cyclicAdd, cyclicAdd_zero, powerSumTwo_def, sq]

@[simp] theorem paf_mod {R : Type*} [Semiring R] (a : Fin ℓ → R) (s : ℕ) :
    paf a (s % ℓ) = paf a s := by simp only [paf_eq_sum_cyclicAdd, cyclicAdd_mod]

@[simp] theorem paf_add_length {R : Type*} [Semiring R] (a : Fin ℓ → R) (s : ℕ) :
    paf a (s + ℓ) = paf a s := by simp only [paf_eq_sum_cyclicAdd, cyclicAdd_add_length]

theorem paf_eq_of_modeq {R : Type*} [Semiring R] (a : Fin ℓ → R) {s₁ s₂ : ℕ}
    (h : s₁ ≡ s₂ [MOD ℓ]) : paf a s₁ = paf a s₂ := by rw [← paf_mod a s₁, ← paf_mod a s₂, h]

/-- Reflection symmetry of periodic autocorrelation over a commutative semiring (`s ≤ ℓ`). -/
theorem paf_sub_self {R : Type*} [CommSemiring R] (a : Fin ℓ → R) {s : ℕ} (hs : s ≤ ℓ) :
    paf a (ℓ - s) = paf a s := by
  rw [paf_eq_sum_cyclicAdd, paf_eq_sum_cyclicAdd, ← (cyclicAddEquiv s).sum_comp]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcancel : cyclicAdd (cyclicAdd i s) (ℓ - s) = i := by
    ext; simp only [cyclicAdd_val]
    rw [Nat.mod_add_mod, add_assoc, Nat.add_sub_of_le hs, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  rw [cyclicAddEquiv_apply, hcancel, mul_comm]

/-- The sum of all periodic autocorrelation values over `Fin ℓ` equals `powerSumOne a ^ 2`. -/
theorem sum_paf_eq_powerSumOne_sq {R : Type*} [Semiring R] (a : Fin ℓ → R) :
    ∑ s : Fin ℓ, paf a s.val = powerSumOne a ^ 2 := by
  simp only [paf_eq_sum_cyclicAdd, powerSumOne_def, sq]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_congr rfl fun s _ ↦ congrArg a (by ext; simp [add_comm] :
    cyclicAdd i s.val = cyclicAddEquiv i.val s)]
  exact (cyclicAddEquiv i.val).sum_comp a

/-- Newton's quadratic identity `2 * e₂(a) = p₁(a)^2 - p₂(a)` over any commutative ring. -/
theorem two_mul_elemSymmTwo_eq {R : Type*} [CommRing R] (a : Fin ℓ → R) :
    2 * elemSymmTwo a = powerSumOne a ^ 2 - powerSumTwo a := by
  classical
  have hsq : powerSumOne a ^ 2 = ∑ p : Fin ℓ × Fin ℓ, a p.1 * a p.2 := by
    rw [powerSumOne_def, sq, Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
  let ltSet : Finset (Fin ℓ × Fin ℓ) := Finset.univ.filter fun p ↦ p.1 < p.2
  let gtSet : Finset (Fin ℓ × Fin ℓ) := Finset.univ.filter fun p ↦ p.2 < p.1
  let eqSet : Finset (Fin ℓ × Fin ℓ) := Finset.univ.filter fun p ↦ p.1 = p.2
  have hunion : (Finset.univ : Finset (Fin ℓ × Fin ℓ)) = eqSet ∪ (ltSet ∪ gtSet) := by
    ext ⟨i, j⟩; simp only [ltSet, gtSet, eqSet, Finset.mem_univ, Finset.mem_union,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inr (Or.inl hij)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr hji)
  have hdisj₁ : Disjoint eqSet (ltSet ∪ gtSet) := Finset.disjoint_left.mpr fun ⟨i, j⟩ heq hltgt ↦ by
    simp only [eqSet, ltSet, gtSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at heq hltgt
    rcases hltgt with hij | hji <;> omega
  have hdisj₂ : Disjoint ltSet gtSet := Finset.disjoint_left.mpr fun ⟨i, j⟩ hlt hgt ↦ by
    simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at hlt hgt
    exact lt_asymm hlt hgt
  have heqSum : ∑ p ∈ eqSet, a p.1 * a p.2 = powerSumTwo a := by
    rw [powerSumTwo_def]
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun i _ ↦ ⟨(i, i), by simp [eqSet], rfl⟩) ?_
    · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : i₁ = i₂)
      simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      subst h₁ h₂; rfl
    · rintro ⟨i, j⟩ h
      simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
      subst h; exact (sq (a i)).symm
  have hgtSum : ∑ p ∈ gtSet, a p.1 * a p.2 = elemSymmTwo a := by
    rw [elemSymmTwo_def]
    exact Finset.sum_bij (fun p _ ↦ (p.2, p.1)) (fun ⟨i, j⟩ h ↦ by simpa [gtSet] using h)
      (fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ h ↦ by cases h; rfl)
      (fun ⟨i, j⟩ h ↦ ⟨(j, i), by simpa [gtSet] using h, rfl⟩) fun ⟨i, j⟩ _ ↦ mul_comm (a i) (a j)
  rw [hsq, hunion, Finset.sum_union hdisj₁, Finset.sum_union hdisj₂, heqSum, hgtSum]
  change 2 * elemSymmTwo a = powerSumTwo a + (elemSymmTwo a + elemSymmTwo a) - powerSumTwo a; ring

/-- Divided Newton identity `e₂(a) = p₁(a)^2 / 2 - p₂(a) / 2` over a field of characteristic `0`. -/
theorem elemSymmTwo_eq_div {K : Type*} [Field K] [CharZero K] (a : Fin ℓ → K) :
    elemSymmTwo a = powerSumOne a ^ 2 / 2 - powerSumTwo a / 2 := by
  rw [← mul_div_cancel_left₀ (elemSymmTwo a) (two_ne_zero : (2 : K) ≠ 0), two_mul_elemSymmTwo_eq,
    sub_div]

theorem powerSumOne_fin_three {R : Type*} [AddCommMonoid R] (a : Fin 3 → R) :
    powerSumOne a = a 0 + a 1 + a 2 := by rw [powerSumOne_def, Fin.sum_univ_three]

theorem powerSumTwo_fin_three {R : Type*} [Semiring R] (a : Fin 3 → R) :
    powerSumTwo a = a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 := by rw [powerSumTwo_def, Fin.sum_univ_three]

theorem elemSymmTwo_fin_three {R : Type*} [Semiring R] (a : Fin 3 → R) :
    elemSymmTwo a = a 0 * a 1 + a 0 * a 2 + a 1 * a 2 := by
  have huniv : ((Finset.univ : Finset (Fin 3 × Fin 3)).filter fun p ↦ p.1 < p.2) =
      {(0, 1), (0, 2), (1, 2)} := by decide
  rw [elemSymmTwo_def, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, add_assoc]

theorem map_paf {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a : Fin ℓ → R) (s : ℕ) :
    f (paf a s) = paf (fun i ↦ f (a i)) s := by simp [paf_def]

theorem map_powerSumOne {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N)
    (a : Fin ℓ → M) : f (powerSumOne a) = powerSumOne (fun i ↦ f (a i)) := by simp [powerSumOne_def]

theorem map_powerSumTwo {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a : Fin ℓ → R) :
    f (powerSumTwo a) = powerSumTwo (fun i ↦ f (a i)) := by simp [powerSumTwo_def]

theorem map_elemSymmTwo {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (a : Fin ℓ → R) :
    f (elemSymmTwo a) = elemSymmTwo (fun i ↦ f (a i)) := by simp [elemSymmTwo_def]

end AlgebraicIdentities

section DihedralSymmetries

variable {ℓ : ℕ}

/-- Forward cyclic shift `σ^k` (`k : ℕ`) on `Fin ℓ → R`: entry `i` comes from `(i - k) mod ℓ`. -/
@[expose] def shift {R : Type*} (k : ℕ) (a : Fin ℓ → R) : Fin ℓ → R :=
  fun i ↦ a ⟨(i.val + ℓ - k % ℓ) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

lemma shift_def {R : Type*} (k : ℕ) (a : Fin ℓ → R) : shift k a = fun i ↦
    a ⟨(i.val + ℓ - k % ℓ) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

lemma shift_apply {R : Type*} (k : ℕ) (a : Fin ℓ → R) (i : Fin ℓ) : shift k a i =
    a ⟨(i.val + ℓ - k % ℓ) % ℓ, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl

/-- Integer cyclic shift `σ^k` (`k : ℤ`) on `Fin ℓ → R`: entry `i` comes from `(i - k) mod ℓ`. -/
@[expose] def shiftInt {R : Type*} (k : ℤ) (a : Fin ℓ → R) : Fin ℓ → R :=
  fun i ↦ a ⟨((i.val : ℤ) - k).emod ℓ |>.toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by have := i.isLt; omega))).mpr
      (Int.emod_lt_of_pos _ (by have := i.isLt; omega))⟩

lemma shiftInt_def {R : Type*} (k : ℤ) (a : Fin ℓ → R) : shiftInt k a = fun i ↦
    a ⟨((i.val : ℤ) - k).emod ℓ |>.toNat, (Int.toNat_lt (Int.emod_nonneg _
      (by have := i.isLt; omega))).mpr (Int.emod_lt_of_pos _ (by have := i.isLt; omega))⟩ := rfl

lemma shiftInt_apply {R : Type*} (k : ℤ) (a : Fin ℓ → R) (i : Fin ℓ) : shiftInt k a i =
    a ⟨((i.val : ℤ) - k).emod ℓ |>.toNat, (Int.toNat_lt (Int.emod_nonneg _
      (by have := i.isLt; omega))).mpr (Int.emod_lt_of_pos _ (by have := i.isLt; omega))⟩ := rfl

/-- Reversal `ρ` on `Fin ℓ → R`, sending index `i` to `Fin.rev i` (`ℓ - 1 - i`). -/
@[expose] def reverse {R : Type*} (a : Fin ℓ → R) : Fin ℓ → R := fun i ↦ a (Fin.rev i)

lemma reverse_def {R : Type*} (a : Fin ℓ → R) : reverse a = fun i ↦ a (Fin.rev i) := rfl

lemma reverse_apply {R : Type*} (a : Fin ℓ → R) (i : Fin ℓ) : reverse a i = a (Fin.rev i) := rfl

private lemma toNat_emod_eq_of_zmod_eq (hℓ : 0 < ℓ) (z : ℤ) {m : ℕ} (hm : m < ℓ)
    (hz : (z : ZMod ℓ) = (m : ZMod ℓ)) : (z.emod ℓ).toNat = m := by
  have : NeZero ℓ := ⟨hℓ.ne'⟩
  have hnn : 0 ≤ z % (ℓ : ℤ) := Int.emod_nonneg z (by omega)
  have hr_lt : (z.emod ℓ).toNat < ℓ := (Int.toNat_lt hnn).mpr (Int.emod_lt_of_pos z (by omega))
  have hrz : (((z.emod ℓ).toNat : ℕ) : ℤ) = z % (ℓ : ℤ) := Int.toNat_of_nonneg hnn
  have hcast : (((z.emod ℓ).toNat : ℕ) : ZMod ℓ) = (m : ZMod ℓ) := by
    rw [← Int.cast_natCast, hrz, ZMod.intCast_mod, hz]
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt, Nat.mod_eq_of_lt hm] using
    congrArg ZMod.val hcast

private def shiftIntIdx (k : ℤ) (i : Fin ℓ) : Fin ℓ :=
  ⟨((i.val : ℤ) - k).emod ℓ |>.toNat,
    (Int.toNat_lt (Int.emod_nonneg _ (by have := i.isLt; omega))).mpr
      (Int.emod_lt_of_pos _ (by have := i.isLt; omega))⟩

private lemma zmod_shiftIntIdx (k : ℤ) (i : Fin ℓ) :
    ((shiftIntIdx k i).val : ZMod ℓ) = (i.val : ZMod ℓ) - (k : ZMod ℓ) := by
  have hi := i.isLt
  rw [← Int.cast_natCast, show (((shiftIntIdx k i).val : ℕ) : ℤ) = ((i.val : ℤ) - k) % (ℓ : ℤ) from
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), ZMod.intCast_mod]
  push_cast; rfl

private lemma shiftIntIdx_zero (i : Fin ℓ) : shiftIntIdx 0 i = i := by
  ext
  exact toNat_emod_eq_of_zmod_eq (Nat.zero_lt_of_lt i.isLt) ((i.val : ℤ) - 0) i.isLt
    (by push_cast; ring)

private lemma shiftIntIdx_add (k₁ k₂ : ℤ) (i : Fin ℓ) :
    shiftIntIdx k₂ (shiftIntIdx k₁ i) = shiftIntIdx (k₁ + k₂) i := by
  ext; refine toNat_emod_eq_of_zmod_eq (Nat.zero_lt_of_lt i.isLt) _
    (shiftIntIdx (k₁ + k₂) i).isLt (by rw [zmod_shiftIntIdx]; push_cast [zmod_shiftIntIdx]; ring)

@[simp] theorem shiftInt_zero {R : Type*} (a : Fin ℓ → R) : shiftInt 0 a = a := by
  funext i; exact congrArg a (shiftIntIdx_zero i)

@[simp] theorem shiftInt_natCast {R : Type*} (k : ℕ) (a : Fin ℓ → R) :
    shiftInt (k : ℤ) a = shift k a := by
  funext i; rw [shiftInt_apply, shift_apply]; congr 1; ext
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt i.isLt
  have hk : k % ℓ ≤ i.val + ℓ := le_trans (le_of_lt (Nat.mod_lt k hℓ)) (Nat.le_add_left _ _)
  refine toNat_emod_eq_of_zmod_eq hℓ _ (Nat.mod_lt _ hℓ) ?_
  rw [ZMod.natCast_mod, Nat.cast_sub hk]; push_cast [ZMod.natCast_mod, ZMod.natCast_self]; ring

@[simp] theorem shiftInt_add {R : Type*} (k₁ k₂ : ℤ) (a : Fin ℓ → R) :
    shiftInt (k₁ + k₂) a = shiftInt k₁ (shiftInt k₂ a) := by
  funext i; exact congrArg a (shiftIntIdx_add k₁ k₂ i).symm

@[simp] theorem shiftInt_neg_cancel {R : Type*} (k : ℤ) (a : Fin ℓ → R) :
    shiftInt (-k) (shiftInt k a) = a := by rw [← shiftInt_add, neg_add_cancel, shiftInt_zero]

@[simp] theorem shiftInt_cancel_neg {R : Type*} (k : ℤ) (a : Fin ℓ → R) :
    shiftInt k (shiftInt (-k) a) = a := by rw [← shiftInt_add, add_neg_cancel, shiftInt_zero]

@[simp] theorem shift_zero {R : Type*} (a : Fin ℓ → R) : shift 0 a = a := by
  rw [← shiftInt_natCast, Nat.cast_zero, shiftInt_zero]

@[simp] theorem shift_add {R : Type*} (k₁ k₂ : ℕ) (a : Fin ℓ → R) :
    shift (k₁ + k₂) a = shift k₁ (shift k₂ a) := by
  rw [← shiftInt_natCast, Nat.cast_add, shiftInt_add, shiftInt_natCast, shiftInt_natCast]

@[simp] theorem reverse_reverse {R : Type*} (a : Fin ℓ → R) : reverse (reverse a) = a := by
  funext i; simp [reverse_apply]

private def shiftIntIdxEquiv (k : ℤ) : Fin ℓ ≃ Fin ℓ where
  toFun := shiftIntIdx (-k)
  invFun := shiftIntIdx k
  left_inv i := by rw [shiftIntIdx_add, neg_add_cancel, shiftIntIdx_zero]
  right_inv i := by rw [shiftIntIdx_add, add_neg_cancel, shiftIntIdx_zero]

private lemma cyclicAdd_shiftIntIdx (k : ℤ) (i : Fin ℓ) (s : ℕ) :
    shiftIntIdx k (cyclicAdd i s) = cyclicAdd (shiftIntIdx k i) s := by
  ext; have hℓ : 0 < ℓ := Nat.zero_lt_of_lt i.isLt
  refine toNat_emod_eq_of_zmod_eq hℓ _ (Nat.mod_lt _ hℓ) ?_
  simp only [cyclicAdd_val, ZMod.natCast_mod]; push_cast [ZMod.natCast_mod, zmod_shiftIntIdx]; ring

/-- Integer cyclic shifts preserve `PeriodicSeq.paf`. -/
@[simp] theorem paf_shiftInt {R : Type*} [Semiring R] (k : ℤ) (a : Fin ℓ → R) (s : ℕ) :
    paf (shiftInt k a) s = paf a s := by
  simp only [paf_eq_sum_cyclicAdd, shiftInt_apply]
  change ∑ i : Fin ℓ, a (shiftIntIdx k i) * a (shiftIntIdx k (cyclicAdd i s)) = _
  simp_rw [cyclicAdd_shiftIntIdx]
  exact (shiftIntIdxEquiv k).symm.sum_comp (fun j ↦ a j * a (cyclicAdd j s))

/-- Natural cyclic shifts preserve `PeriodicSeq.paf`. -/
@[simp] theorem paf_shift {R : Type*} [Semiring R] (k : ℕ) (a : Fin ℓ → R) (s : ℕ) :
    paf (shift k a) s = paf a s := by rw [← shiftInt_natCast, paf_shiftInt]

/-- Sequence reversal preserves `PeriodicSeq.paf` over a commutative semiring. -/
@[simp] theorem paf_reverse {R : Type*} [CommSemiring R] (a : Fin ℓ → R) (s : ℕ) :
    paf (reverse a) s = paf a s := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp [paf_def]
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  rw [← paf_mod (reverse a) s, ← paf_mod a s, paf_eq_sum_cyclicAdd, ← Equiv.sum_comp Fin.revPerm]
  set r := s % ℓ
  have hr : r < ℓ := Nat.mod_lt s hℓ
  have hrev_idx : ∀ j : Fin ℓ,
      reverse a (Fin.revPerm j) * reverse a (cyclicAdd (Fin.revPerm j) r) =
        a j * a (cyclicAdd j (ℓ - r)) := fun j ↦ by
    simp only [reverse_apply, Fin.revPerm_apply, Fin.rev_rev]; congr 2; ext
    simp only [Fin.val_rev, cyclicAdd_val]
    set u := (ℓ - (j.val + 1) + r) % ℓ; set v := (j.val + (ℓ - r)) % ℓ
    have hu : u < ℓ := Nat.mod_lt _ hℓ; have hv : v < ℓ := Nat.mod_lt _ hℓ
    have hj := j.isLt
    have hmod : (u + v) % ℓ = ℓ - 1 := by
      have h1 : u + v ≡ (ℓ - (j.val + 1) + r) + (j.val + (ℓ - r)) [MOD ℓ] :=
        (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)
      rw [(by omega : (ℓ - (j.val + 1) + r) + (j.val + (ℓ - r)) = (ℓ - 1) + ℓ)] at h1
      have h2 := h1.trans (by simp [Nat.ModEq] : (ℓ - 1) + ℓ ≡ ℓ - 1 [MOD ℓ])
      rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : ℓ - 1 < ℓ)] at h2
    have hdiv := Nat.div_add_mod (u + v) ℓ
    have hq : (u + v) / ℓ = 0 := by
      by_contra hq0
      have hge := calc
        ℓ + (ℓ - 1) = ℓ * 1 + (u + v) % ℓ := by rw [mul_one, hmod]
        _ ≤ ℓ * ((u + v) / ℓ) + (u + v) % ℓ :=
          Nat.add_le_add_right (Nat.mul_le_mul_left ℓ (Nat.pos_of_ne_zero hq0)) _
        _ = u + v := hdiv
      omega
    rw [hq, mul_zero, zero_add, hmod] at hdiv; omega
  exact (Finset.sum_congr rfl fun j _ ↦ hrev_idx j).trans (paf_sub_self a (le_of_lt hr))

/-- Negating a sequence preserves `PeriodicSeq.paf` over any ring. -/
@[simp] theorem paf_neg {R : Type*} [Ring R] (a : Fin ℓ → R) (s : ℕ) : paf (-a) s = paf a s := by
  simp [paf_def]

@[simp] theorem powerSumOne_shiftInt {R : Type*} [AddCommMonoid R] (k : ℤ) (a : Fin ℓ → R) :
    powerSumOne (shiftInt k a) = powerSumOne a :=
  (shiftIntIdxEquiv k).symm.sum_comp a

@[simp] theorem powerSumOne_shift {R : Type*} [AddCommMonoid R] (k : ℕ) (a : Fin ℓ → R) :
    powerSumOne (shift k a) = powerSumOne a := by rw [← shiftInt_natCast, powerSumOne_shiftInt]

@[simp] theorem powerSumOne_reverse {R : Type*} [AddCommMonoid R] (a : Fin ℓ → R) :
    powerSumOne (reverse a) = powerSumOne a := Equiv.sum_comp Fin.revPerm a

@[simp] theorem powerSumTwo_shiftInt {R : Type*} [Semiring R] (k : ℤ) (a : Fin ℓ → R) :
    powerSumTwo (shiftInt k a) = powerSumTwo a := by rw [← paf_zero, paf_shiftInt, paf_zero]

@[simp] theorem powerSumTwo_shift {R : Type*} [Semiring R] (k : ℕ) (a : Fin ℓ → R) :
    powerSumTwo (shift k a) = powerSumTwo a := by rw [← paf_zero, paf_shift, paf_zero]

@[simp] theorem powerSumTwo_reverse {R : Type*} [Semiring R] (a : Fin ℓ → R) :
    powerSumTwo (reverse a) = powerSumTwo a :=
  Equiv.sum_comp Fin.revPerm (fun i ↦ a i ^ 2)

/-- Inner product of two shifted copies of `a` equals `paf a` at their modular lag difference. -/
theorem sum_shift_mul_shift_eq_paf {R : Type*} [Semiring R] (a : Fin ℓ → R) (i k : ℕ) :
    ∑ j : Fin ℓ, shift i a j * shift k a j = paf a ((i % ℓ + ℓ - k % ℓ) % ℓ) := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ0
  · simp [paf_def]
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero hℓ0
  calc
    ∑ j : Fin ℓ, shift i a j * shift k a j
        = ∑ j : Fin ℓ, shiftInt (i : ℤ) a j * shiftInt (k : ℤ) a j := by
        simp only [shiftInt_natCast]
    _ = ∑ u : Fin ℓ, a u * shiftInt ((k : ℤ) - (i : ℤ)) a u := by
        rw [← (shiftIntIdxEquiv (i : ℤ)).sum_comp]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        have h1 : shiftInt (i : ℤ) a (shiftIntIdxEquiv (i : ℤ) u) = a u := by
          change a (shiftIntIdx (i : ℤ) (shiftIntIdx (-(i : ℤ)) u)) = a u
          rw [shiftIntIdx_add, neg_add_cancel, shiftIntIdx_zero]
        have h2 : shiftInt (k : ℤ) a (shiftIntIdxEquiv (i : ℤ) u) =
            shiftInt ((k : ℤ) - (i : ℤ)) a u := by
          change a (shiftIntIdx (k : ℤ) (shiftIntIdx (-(i : ℤ)) u)) =
            a (shiftIntIdx ((k : ℤ) - (i : ℤ)) u)
          rw [shiftIntIdx_add, sub_eq_neg_add]
        rw [h1, h2]
    _ = paf a ((i % ℓ + ℓ - k % ℓ) % ℓ) := by
        rw [paf_eq_sum_cyclicAdd]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 2; rw [shiftInt_apply]; congr 1; ext
        have hk_le : k % ℓ ≤ i % ℓ + ℓ :=
          le_trans (le_of_lt (Nat.mod_lt k hℓ)) (Nat.le_add_left _ _)
        refine toNat_emod_eq_of_zmod_eq hℓ _ (Nat.mod_lt _ hℓ) ?_
        simp only [cyclicAdd_val, ZMod.natCast_mod]
        push_cast [ZMod.natCast_mod, Nat.cast_sub hk_le, ZMod.natCast_self]; ring

end DihedralSymmetries

section SignSeqAndMultipliers

variable {ℓ : ℕ}

/-- A sequence `a : Fin ℓ → ℤ` is a sign (`{-1, +1}`) sequence if every entry equals `1` or `-1`. -/
def IsSignSeq (a : Fin ℓ → ℤ) : Prop := ∀ i : Fin ℓ, a i = 1 ∨ a i = -1

lemma isSignSeq_def (a : Fin ℓ → ℤ) :
    IsSignSeq a = ∀ i : Fin ℓ, a i = 1 ∨ a i = -1 := by
  unfold IsSignSeq; rfl

lemma isSignSeq_iff {a : Fin ℓ → ℤ} : IsSignSeq a ↔ ∀ i : Fin ℓ, a i = 1 ∨ a i = -1 := Iff.rfl

theorem IsSignSeq.sq_eq_one {a : Fin ℓ → ℤ} (ha : IsSignSeq a) (i : Fin ℓ) : a i ^ 2 = 1 := by
  rcases ha i with h | h <;> simp [h]

theorem IsSignSeq.mul_self_eq_one {a : Fin ℓ → ℤ} (ha : IsSignSeq a) (i : Fin ℓ) :
    a i * a i = 1 := by simpa [sq] using ha.sq_eq_one i

theorem IsSignSeq.odd_apply {a : Fin ℓ → ℤ} (ha : IsSignSeq a) (i : Fin ℓ) : Odd (a i) := by
  rcases ha i with h | h <;> [exact h ▸ odd_one; exact h ▸ odd_one.neg]

theorem IsSignSeq.powerSumTwo_eq {a : Fin ℓ → ℤ} (ha : IsSignSeq a) : powerSumTwo a = ℓ := by
  simp [powerSumTwo_def, ha.sq_eq_one]

theorem IsSignSeq.paf_zero_eq {a : Fin ℓ → ℤ} (ha : IsSignSeq a) : paf a 0 = ℓ := by
  rw [paf_zero, ha.powerSumTwo_eq]

/-- For odd length `ℓ`, the first power sum of any sign sequence `a : Fin ℓ → ℤ` is odd. -/
theorem IsSignSeq.odd_powerSumOne {a : Fin ℓ → ℤ} (ha : IsSignSeq a) (hℓ : Odd ℓ) :
    Odd (powerSumOne a) := by
  have hdvd : (2 : ℤ) ∣ ∑ i, (a i - 1) := Finset.dvd_sum fun i _ ↦ by
    rcases ha i with h | h <;> [simp [h]; exact ⟨-1, by omega⟩]
  rcases hdvd with ⟨d, hd⟩; rcases hℓ with ⟨m, rfl⟩
  have hsum : ∑ i, (a i - 1) = powerSumOne a - (2 * (m : ℤ) + 1) := by
    rw [Finset.sum_sub_distrib, ← powerSumOne_def]; simp [mul_comm]
  exact ⟨d + m, by linarith⟩

theorem IsSignSeq.neg {a : Fin ℓ → ℤ} (ha : IsSignSeq a) : IsSignSeq (-a) := fun i ↦ by
  rcases ha i with h | h <;> [exact Or.inr (by simp [h]); exact Or.inl (by simp [h])]

theorem IsSignSeq.shift {a : Fin ℓ → ℤ} (ha : IsSignSeq a) (k : ℕ) :
    IsSignSeq (PeriodicSeq.shift k a) := fun _ ↦ ha _

theorem IsSignSeq.shiftInt {a : Fin ℓ → ℤ} (ha : IsSignSeq a) (k : ℤ) :
    IsSignSeq (PeriodicSeq.shiftInt k a) := fun _ ↦ ha _

theorem IsSignSeq.reverse {a : Fin ℓ → ℤ} (ha : IsSignSeq a) :
    IsSignSeq (PeriodicSeq.reverse a) := fun i ↦ ha (Fin.rev i)

theorem IsSignSeq.reverse_iter {a : Fin ℓ → ℤ} (ha : IsSignSeq a) (n : ℕ) :
    IsSignSeq ((PeriodicSeq.reverse^[n]) a) := by
  induction n with
  | zero => exact ha
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.reverse

/-- Sum-one normalization `a ↦ powerSumOne a • a` of an integer sequence. -/
@[expose] def normalizeSumOne (a : Fin ℓ → ℤ) : Fin ℓ → ℤ := fun i ↦ powerSumOne a * a i

lemma normalizeSumOne_def (a : Fin ℓ → ℤ) :
    normalizeSumOne a = fun i ↦ powerSumOne a * a i := rfl

@[simp, grind =] lemma normalizeSumOne_apply (a : Fin ℓ → ℤ) (i : Fin ℓ) :
    normalizeSumOne a i = powerSumOne a * a i := rfl

theorem powerSumOne_normalizeSumOne (a : Fin ℓ → ℤ) :
    powerSumOne (normalizeSumOne a) = powerSumOne a ^ 2 := by
  simp only [powerSumOne_def, normalizeSumOne_apply, ← Finset.mul_sum, sq]

theorem paf_normalizeSumOne (a : Fin ℓ → ℤ) (s : ℕ) :
    paf (normalizeSumOne a) s = powerSumOne a ^ 2 * paf a s := by
  simp only [paf_eq_sum_cyclicAdd, normalizeSumOne_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Canonical `1`-based residue-class embedding `Fin ℓ → ZMod ℓ` sending `i` to `i + 1`. -/
@[expose] def oneBasedZMod (i : Fin ℓ) : ZMod ℓ := (i.val + 1 : ZMod ℓ)

lemma oneBasedZMod_def (i : Fin ℓ) : oneBasedZMod i = (i.val + 1 : ZMod ℓ) := rfl

theorem oneBasedZMod_cyclicAdd (i : Fin ℓ) (s : ℕ) :
    oneBasedZMod (cyclicAdd i s) = oneBasedZMod i + (s : ZMod ℓ) := by
  simp only [oneBasedZMod_def, cyclicAdd_val, ZMod.natCast_mod, Nat.cast_add]; ring

/-- Bundled equivalence `Fin ℓ ≃ ZMod ℓ` given by `1`-based indexing `i ↦ i + 1` when `ℓ ≠ 0`. -/
@[expose] def oneBasedZModEquiv (ℓ : ℕ) [NeZero ℓ] : Fin ℓ ≃ ZMod ℓ where
  toFun := oneBasedZMod
  invFun x := ⟨(x - 1).val, ZMod.val_lt (x - 1)⟩
  left_inv i := by ext; simp [oneBasedZMod_def, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  right_inv x := by simp [oneBasedZMod_def]

@[simp] lemma oneBasedZModEquiv_apply (ℓ : ℕ) [NeZero ℓ] (i : Fin ℓ) :
    oneBasedZModEquiv ℓ i = oneBasedZMod i := rfl

@[simp] lemma oneBasedZMod_symm_oneBasedZModEquiv (ℓ : ℕ) [NeZero ℓ] (x : ZMod ℓ) :
    oneBasedZMod ((oneBasedZModEquiv ℓ).symm x) = x := (oneBasedZModEquiv ℓ).apply_symm_apply x

@[simp] lemma oneBasedZModEquiv_symm_val (ℓ : ℕ) [NeZero ℓ] (x : ZMod ℓ) :
    ((oneBasedZModEquiv ℓ).symm x).val = (x - 1).val := rfl

/-- Positive `1`-based support `{i + 1 ∈ ZMod ℓ | a i = 1}` of `a : Fin ℓ → ℤ`. -/
@[expose] def supportPos (a : Fin ℓ → ℤ) : Finset (ZMod ℓ) :=
  (Finset.univ.filter fun i : Fin ℓ ↦ a i = 1).image oneBasedZMod

lemma supportPos_def (a : Fin ℓ → ℤ) :
    supportPos a = (Finset.univ.filter fun i : Fin ℓ ↦ a i = 1).image oneBasedZMod := rfl

/-- Negative `1`-based support `{i + 1 ∈ ZMod ℓ | a i = -1}` of `a : Fin ℓ → ℤ`. -/
@[expose] def supportNeg (a : Fin ℓ → ℤ) : Finset (ZMod ℓ) :=
  (Finset.univ.filter fun i : Fin ℓ ↦ a i = -1).image oneBasedZMod

lemma supportNeg_def (a : Fin ℓ → ℤ) :
    supportNeg a = (Finset.univ.filter fun i : Fin ℓ ↦ a i = -1).image oneBasedZMod := rfl

@[simp] theorem mem_supportPos_oneBasedZMod_iff [NeZero ℓ] {a : Fin ℓ → ℤ} {i : Fin ℓ} :
    oneBasedZMod i ∈ supportPos a ↔ a i = 1 := by
  simp only [supportPos_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ (oneBasedZModEquiv ℓ).injective hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

@[simp] theorem mem_supportNeg_oneBasedZMod_iff [NeZero ℓ] {a : Fin ℓ → ℤ} {i : Fin ℓ} :
    oneBasedZMod i ∈ supportNeg a ↔ a i = -1 := by
  simp only [supportNeg_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ (oneBasedZModEquiv ℓ).injective hji ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

theorem mem_supportPos_iff [NeZero ℓ] {a : Fin ℓ → ℤ} {x : ZMod ℓ} :
    x ∈ supportPos a ↔ a ((oneBasedZModEquiv ℓ).symm x) = 1 := by
  conv_lhs => rw [← oneBasedZMod_symm_oneBasedZModEquiv ℓ x]
  exact mem_supportPos_oneBasedZMod_iff

theorem mem_supportNeg_iff [NeZero ℓ] {a : Fin ℓ → ℤ} {x : ZMod ℓ} :
    x ∈ supportNeg a ↔ a ((oneBasedZModEquiv ℓ).symm x) = -1 := by
  conv_lhs => rw [← oneBasedZMod_symm_oneBasedZModEquiv ℓ x]
  exact mem_supportNeg_oneBasedZMod_iff

/-- A unit `t ∈ (ZMod ℓ)ˣ` is a sequence multiplier of `a` if it is a multiplier of
`supportPos a`. -/
def IsSeqMultiplier (a : Fin ℓ → ℤ) (t : (ZMod ℓ)ˣ) : Prop := (supportPos a).IsZModMultiplier t

lemma isSeqMultiplier_def (a : Fin ℓ → ℤ) (t : (ZMod ℓ)ˣ) :
    IsSeqMultiplier a t = (supportPos a).IsZModMultiplier t := by
  unfold IsSeqMultiplier; rfl

lemma isSeqMultiplier_iff {a : Fin ℓ → ℤ} {t : (ZMod ℓ)ˣ} :
    IsSeqMultiplier a t ↔ (supportPos a).IsZModMultiplier t := Iff.rfl

theorem IsSeqMultiplier.one (a : Fin ℓ → ℤ) : IsSeqMultiplier a 1 := Finset.IsZModMultiplier.one _

theorem IsSeqMultiplier.mul {a : Fin ℓ → ℤ} {t₁ t₂ : (ZMod ℓ)ˣ}
    (h₁ : IsSeqMultiplier a t₁) (h₂ : IsSeqMultiplier a t₂) : IsSeqMultiplier a (t₁ * t₂) :=
  Finset.IsZModMultiplier.mul h₁ h₂

theorem IsSeqMultiplier.inv {a : Fin ℓ → ℤ} {t : (ZMod ℓ)ˣ}
    (h : IsSeqMultiplier a t) : IsSeqMultiplier a t⁻¹ := Finset.IsZModMultiplier.inv h

/-- Union of multiplicative `H`-orbits `⋃ r ∈ reps, H · r` in `ZMod ℓ`. -/
noncomputable def orbitUnion (H : Subgroup (ZMod ℓ)ˣ) (reps : Finset (ZMod ℓ)) :
    Finset (ZMod ℓ) := by
  have hfin : ({x : ZMod ℓ | ∃ r ∈ reps, ∃ h ∈ H, (h : ZMod ℓ) * r = x} : Set (ZMod ℓ)).Finite := by
    have : Finite (ZMod ℓ)ˣ := by
      rcases eq_or_ne ℓ 0 with rfl | hℓ
      · change Finite ℤˣ
        exact Finite.of_injective (fun u : ℤˣ ↦ (⟨u.val, by
          simpa using Int.units_eq_one_or u⟩ : ({1, -1} : Finset ℤ)))
          fun _ _ h ↦ Units.ext (congrArg Subtype.val h)
      · have : NeZero ℓ := ⟨hℓ⟩; infer_instance
    have hEq : ({x : ZMod ℓ | ∃ r ∈ reps, ∃ h ∈ H, (h : ZMod ℓ) * r = x} : Set (ZMod ℓ)) =
        ⋃ r ∈ (reps : Set (ZMod ℓ)),
          (fun h : (ZMod ℓ)ˣ ↦ (h : ZMod ℓ) * r) '' (H : Set (ZMod ℓ)ˣ) := by
      ext x; simp [Set.mem_iUnion, Set.mem_image]
    rw [hEq]; exact reps.finite_toSet.biUnion fun _ _ ↦ (Set.toFinite (H : Set (ZMod ℓ)ˣ)).image _
  exact hfin.toFinset

@[simp, grind =] theorem mem_orbitUnion_iff {H : Subgroup (ZMod ℓ)ˣ} {reps : Finset (ZMod ℓ)}
    {x : ZMod ℓ} :
    x ∈ orbitUnion H reps ↔ ∃ r ∈ reps, ∃ h ∈ H, (h : ZMod ℓ) * r = x := by simp [orbitUnion]

theorem isZModMultiplier_orbitUnion (H : Subgroup (ZMod ℓ)ˣ) (reps : Finset (ZMod ℓ))
    {t : (ZMod ℓ)ˣ} (ht : t ∈ H) : (orbitUnion H reps).IsZModMultiplier t := by
  refine Finset.isZModMultiplier_iff_forall_mem.mpr ⟨0, fun x ↦ ?_⟩
  simp only [sub_zero, mem_orbitUnion_iff]
  refine ⟨fun ⟨r, hr, h, hh, hrx⟩ ↦ ⟨r, hr, t * h, H.mul_mem ht hh, by rw [← hrx]; push_cast; ring⟩,
    fun ⟨r, hr, h, hh, htx⟩ ↦ ⟨r, hr, t⁻¹ * h, H.mul_mem (H.inv_mem ht) hh, ?_⟩⟩
  simpa [← mul_assoc] using congrArg (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * ·) htx

/-- Sign sequence `Fin ℓ → ℤ` built from a `1`-based support subset `S ⊆ ZMod ℓ`: entries on `S`
take sign `+1` when `posSign = true` and `-1` when `posSign = false`. -/
@[expose] def seqOfZModSupport (S : Finset (ZMod ℓ)) (posSign : Bool) : Fin ℓ → ℤ :=
  fun i ↦ if oneBasedZMod i ∈ S then (if posSign then 1 else -1) else (if posSign then -1 else 1)

lemma seqOfZModSupport_def (S : Finset (ZMod ℓ)) (posSign : Bool) :
    seqOfZModSupport S posSign = fun i ↦
      if oneBasedZMod i ∈ S then (if posSign then 1 else -1) else (if posSign then -1 else 1) := rfl

@[simp] lemma seqOfZModSupport_true_apply (S : Finset (ZMod ℓ)) (i : Fin ℓ) :
    seqOfZModSupport S true i = if oneBasedZMod i ∈ S then 1 else -1 := by
  simp [seqOfZModSupport_def]

@[simp] lemma seqOfZModSupport_false_apply (S : Finset (ZMod ℓ)) (i : Fin ℓ) :
    seqOfZModSupport S false i = if oneBasedZMod i ∈ S then -1 else 1 := by
  simp [seqOfZModSupport_def]

theorem isSignSeq_seqOfZModSupport (S : Finset (ZMod ℓ)) (posSign : Bool) :
    IsSignSeq (seqOfZModSupport S posSign) := fun i ↦ by
  cases posSign <;> by_cases h : oneBasedZMod i ∈ S <;> simp [h]

@[simp] theorem supportPos_seqOfZModSupport_true [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    supportPos (seqOfZModSupport S true) = S := by ext x; simp [mem_supportPos_iff]

@[simp] theorem supportNeg_seqOfZModSupport_true [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    supportNeg (seqOfZModSupport S true) = Sᶜ := by ext x; simp [mem_supportNeg_iff]

@[simp] theorem supportNeg_seqOfZModSupport_false [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    supportNeg (seqOfZModSupport S false) = S := by ext x; simp [mem_supportNeg_iff]

@[simp] theorem supportPos_seqOfZModSupport_false [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    supportPos (seqOfZModSupport S false) = Sᶜ := by ext x; simp [mem_supportPos_iff]

/-- First power sum of `seqOfZModSupport S true` equals `2 * |S| - ℓ`. -/
theorem powerSumOne_seqOfZModSupport_true [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    powerSumOne (seqOfZModSupport S true) = 2 * (S.card : ℤ) - ℓ := by
  rw [powerSumOne_def, ← (oneBasedZModEquiv ℓ).symm.sum_comp]
  simp only [seqOfZModSupport_true_apply, oneBasedZMod_symm_oneBasedZModEquiv]
  rw [← Finset.sum_add_sum_compl S,
    Finset.sum_congr rfl (fun x hx ↦ by simp [hx] : ∀ x ∈ S, (if x ∈ S then (1 : ℤ) else -1) = 1),
    Finset.sum_congr rfl (fun x hx ↦ by simp [Finset.mem_compl.mp hx] :
      ∀ x ∈ Sᶜ, (if x ∈ S then (1 : ℤ) else -1) = -1)]
  have hcard : S.card + Sᶜ.card = ℓ := by simp [ZMod.card]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]; omega

/-- First power sum of `seqOfZModSupport S false` equals `ℓ - 2 * |S|`. -/
theorem powerSumOne_seqOfZModSupport_false [NeZero ℓ] (S : Finset (ZMod ℓ)) :
    powerSumOne (seqOfZModSupport S false) = ℓ - 2 * (S.card : ℤ) := by
  have hneg : seqOfZModSupport S false = -seqOfZModSupport S true := by
    funext i; by_cases h : oneBasedZMod i ∈ S <;> simp [h]
  rw [hneg, powerSumOne_def, Pi.neg_def, Finset.sum_neg_distrib, ← powerSumOne_def,
    powerSumOne_seqOfZModSupport_true]; ring

theorem isSeqMultiplier_seqOfZModSupport_orbitUnion [NeZero ℓ] (H : Subgroup (ZMod ℓ)ˣ)
    (reps : Finset (ZMod ℓ)) (posSign : Bool) {t : (ZMod ℓ)ˣ} (ht : t ∈ H) :
    IsSeqMultiplier (seqOfZModSupport (orbitUnion H reps) posSign) t := by
  rw [isSeqMultiplier_iff]; cases posSign
  · rw [supportPos_seqOfZModSupport_false]; exact (isZModMultiplier_orbitUnion H reps ht).compl
  · rw [supportPos_seqOfZModSupport_true]; exact isZModMultiplier_orbitUnion H reps ht

/-- Affine invariance on `ZMod ℓ` of a sign sequence `a` with sequence multiplier `t`. -/
theorem IsSeqMultiplier.exists_zmod_translate [NeZero ℓ] {a : Fin ℓ → ℤ} {t : (ZMod ℓ)ˣ}
    (ht : IsSeqMultiplier a t) (ha : IsSignSeq a) :
    ∃ g : ZMod ℓ, ∀ x : ZMod ℓ,
      a ((oneBasedZModEquiv ℓ).symm x) = a ((oneBasedZModEquiv ℓ).symm ((t : ZMod ℓ) * x - g)) := by
  rcases Finset.isZModMultiplier_iff_forall_mem.mp ht with ⟨g, hg⟩
  refine ⟨g, fun x ↦ ?_⟩
  have hmem := hg x; rw [mem_supportPos_iff, mem_supportPos_iff] at hmem
  rcases ha ((oneBasedZModEquiv ℓ).symm x) with hx1 | hxm1 <;>
    rcases ha ((oneBasedZModEquiv ℓ).symm ((t : ZMod ℓ) * x - g)) with hy1 | hym1 <;>
    first | rw [hx1, hy1] | exact absurd (hmem.mp hx1) (by omega) |
      exact absurd (hmem.mpr hy1) (by omega) | rw [hxm1, hym1]

/-- Multiplier invariance of `PeriodicSeq.paf` for a sign sequence `a`. -/
theorem IsSeqMultiplier.paf_val_mul [NeZero ℓ] {a : Fin ℓ → ℤ} {t : (ZMod ℓ)ˣ}
    (ht : IsSeqMultiplier a t) (ha : IsSignSeq a) (s : ℕ) :
    paf a ((t : ZMod ℓ).val * s) = paf a s := by
  rcases ht.exists_zmod_translate ha with ⟨g, hg⟩
  let f : ZMod ℓ → ℤ := fun x ↦ a ((oneBasedZModEquiv ℓ).symm x)
  have hf : ∀ z : ZMod ℓ, f ((t : ZMod ℓ) * z - g) = f z := fun z ↦ (hg z).symm
  have hpaf_zmod : ∀ u : ℕ, paf a u = ∑ x : ZMod ℓ, f x * f (x + (u : ZMod ℓ)) := fun u ↦ by
    rw [paf_eq_sum_cyclicAdd, ← (oneBasedZModEquiv ℓ).sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcyc : cyclicAdd i u =
        (oneBasedZModEquiv ℓ).symm (oneBasedZModEquiv ℓ i + (u : ZMod ℓ)) :=
      (oneBasedZModEquiv ℓ).injective (by simp [oneBasedZMod_cyclicAdd])
    dsimp only [f]; rw [(oneBasedZModEquiv ℓ).symm_apply_apply i, hcyc]
  rw [hpaf_zmod ((t : ZMod ℓ).val * s), hpaf_zmod s, Nat.cast_mul, ZMod.natCast_zmod_val]
  let aff : ZMod ℓ ≃ ZMod ℓ :=
    { toFun := fun x ↦ (t : ZMod ℓ) * x - g
      invFun := fun y ↦ ((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ) * (y + g)
      left_inv := fun x ↦ by dsimp only; rw [sub_add_cancel, ← mul_assoc, Units.inv_mul, one_mul]
      right_inv := fun y ↦ by
        dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul, add_sub_cancel_right] }
  rw [← aff.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : f (aff x) = f x := hf x
  have h2 : f (aff x + (t : ZMod ℓ) * (s : ZMod ℓ)) = f (x + (s : ZMod ℓ)) := by
    rw [show aff x + (t : ZMod ℓ) * (s : ZMod ℓ) = (t : ZMod ℓ) * (x + (s : ZMod ℓ)) - g by
      simp only [aff, Equiv.coe_fn_mk]; ring, hf]
  rw [h1, h2]

theorem IsSeqMultiplier.paf_inv_val_mul [NeZero ℓ] {a : Fin ℓ → ℤ} {t : (ZMod ℓ)ˣ}
    (ht : IsSeqMultiplier a t) (ha : IsSignSeq a) (s : ℕ) :
    paf a (((t⁻¹ : (ZMod ℓ)ˣ) : ZMod ℓ).val * s) = paf a s :=
  ht.inv.paf_val_mul ha s

end SignSeqAndMultipliers

section LegendrePair

variable {ℓ : ℕ}

/-- Two `{-1, +1}`-sequences `a, b : Fin ℓ → ℤ` of odd length `ℓ` form a Legendre pair if
`paf a s + paf b s = -2` for all `1 ≤ s ≤ (ℓ - 1) / 2`. -/
@[mk_iff]
structure IsLegendrePair (a b : Fin ℓ → ℤ) : Prop where
  /-- The sequence length `ℓ` is odd. -/
  odd_length : Odd ℓ
  /-- The first sequence `a` has entries in `{1, -1}`. -/
  sign_left : IsSignSeq a
  /-- The second sequence `b` has entries in `{1, -1}`. -/
  sign_right : IsSignSeq b
  /-- Complementary periodic autocorrelation `paf a s + paf b s = -2` on `1 ≤ s ≤ (ℓ - 1) / 2`. -/
  paf_add_eq : ∀ s, 1 ≤ s → s ≤ (ℓ - 1) / 2 → paf a s + paf b s = -2

theorem IsLegendrePair.pos_length {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) : 0 < ℓ := by
  rcases h.odd_length with ⟨m, rfl⟩; omega

theorem IsLegendrePair.paf_add_eq_of_lt {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b)
    (s : ℕ) (hs₁ : 1 ≤ s) (hs₂ : s < ℓ) : paf a s + paf b s = -2 := by
  by_cases hle : s ≤ (ℓ - 1) / 2
  · exact h.paf_add_eq s hs₁ hle
  · rcases h.odd_length with ⟨m, rfl⟩
    rw [← paf_sub_self a (le_of_lt hs₂), ← paf_sub_self b (le_of_lt hs₂)]
    exact h.paf_add_eq (2 * m + 1 - s) (by omega) (by omega)

theorem IsLegendrePair.paf_add_eq_of_not_dvd {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b)
    (s : ℕ) (hs : ¬ ℓ ∣ s) : paf a s + paf b s = -2 := by
  rw [← paf_mod a s, ← paf_mod b s]
  exact h.paf_add_eq_of_lt (s % ℓ) (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hs))
    (Nat.mod_lt s h.pos_length)

/-- Sum-of-squares balance identity `powerSumOne a ^ 2 + powerSumOne b ^ 2 = 2`. -/
theorem IsLegendrePair.powerSumOne_sq_add_sq {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    powerSumOne a ^ 2 + powerSumOne b ^ 2 = 2 := by
  rcases h.odd_length with ⟨m, rfl⟩
  rw [← sum_paf_eq_powerSumOne_sq a, ← sum_paf_eq_powerSumOne_sq b, ← Finset.sum_add_distrib,
    Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, h.sign_left.paf_zero_eq, h.sign_right.paf_zero_eq]
  have hrest : ∀ i : Fin (2 * m), paf a (i.val + 1) + paf b (i.val + 1) = -2 := fun i ↦
    h.paf_add_eq_of_lt (i.val + 1) (by omega) (by omega)
  simp only [hrest, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; push_cast; ring

theorem IsLegendrePair.powerSumOne_sq_left {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    powerSumOne a ^ 2 = 1 := by
  have hsum := h.powerSumOne_sq_add_sq
  rcases h.sign_left.odd_powerSumOne h.odd_length with ⟨qa, hqa⟩
  rcases h.sign_right.odd_powerSumOne h.odd_length with ⟨qb, hqb⟩
  have := sq_pos_of_ne_zero (by omega : powerSumOne a ≠ 0)
  have := sq_pos_of_ne_zero (by omega : powerSumOne b ≠ 0)
  omega

theorem IsLegendrePair.powerSumOne_sq_right {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    powerSumOne b ^ 2 = 1 := by linarith [h.powerSumOne_sq_add_sq, h.powerSumOne_sq_left]

theorem IsLegendrePair.powerSumOne_eq_one_or_neg_one_left {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) : powerSumOne a = 1 ∨ powerSumOne a = -1 :=
  sq_eq_one_iff.mp h.powerSumOne_sq_left

theorem IsLegendrePair.powerSumOne_eq_one_or_neg_one_right {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) : powerSumOne b = 1 ∨ powerSumOne b = -1 :=
  sq_eq_one_iff.mp h.powerSumOne_sq_right

theorem isLegendrePair_iff_abs_sum_eq_one {a b : Fin ℓ → ℤ} :
    IsLegendrePair a b ↔ Odd ℓ ∧ IsSignSeq a ∧ IsSignSeq b ∧
      ((powerSumOne a = 1 ∨ powerSumOne a = -1) ∧ (powerSumOne b = 1 ∨ powerSumOne b = -1)) ∧
      ∀ s, 1 ≤ s → s ≤ (ℓ - 1) / 2 → paf a s + paf b s = -2 :=
  ⟨fun h ↦ ⟨h.odd_length, h.sign_left, h.sign_right,
    ⟨h.powerSumOne_eq_one_or_neg_one_left, h.powerSumOne_eq_one_or_neg_one_right⟩, h.paf_add_eq⟩,
   fun ⟨hodd, ha, hb, _, hpaf⟩ ↦ ⟨hodd, ha, hb, hpaf⟩⟩

theorem IsLegendrePair.symm {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) : IsLegendrePair b a :=
  ⟨h.odd_length, h.sign_right, h.sign_left, fun s hs₁ hs₂ ↦
    add_comm (paf b s) (paf a s) ▸ h.paf_add_eq s hs₁ hs₂⟩

theorem IsLegendrePair.neg_left {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    IsLegendrePair (-a) b :=
  ⟨h.odd_length, h.sign_left.neg, h.sign_right, fun s hs₁ hs₂ ↦ by
    rw [paf_neg]; exact h.paf_add_eq s hs₁ hs₂⟩

theorem IsLegendrePair.neg_right {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    IsLegendrePair a (-b) := h.symm.neg_left.symm

theorem IsLegendrePair.shift_left {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) (k : ℕ) :
    IsLegendrePair (shift k a) b :=
  ⟨h.odd_length, h.sign_left.shift k, h.sign_right, fun s hs₁ hs₂ ↦ by
    rw [paf_shift]; exact h.paf_add_eq s hs₁ hs₂⟩

theorem IsLegendrePair.shift_right {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) (k : ℕ) :
    IsLegendrePair a (shift k b) := (h.symm.shift_left k).symm

theorem IsLegendrePair.shiftInt_left {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) (k : ℤ) :
    IsLegendrePair (shiftInt k a) b :=
  ⟨h.odd_length, h.sign_left.shiftInt k, h.sign_right, fun s hs₁ hs₂ ↦ by
    rw [paf_shiftInt]; exact h.paf_add_eq s hs₁ hs₂⟩

theorem IsLegendrePair.shiftInt_right {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) (k : ℤ) :
    IsLegendrePair a (shiftInt k b) := (h.symm.shiftInt_left k).symm

theorem IsLegendrePair.reverse_left {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    IsLegendrePair (reverse a) b :=
  ⟨h.odd_length, h.sign_left.reverse, h.sign_right, fun s hs₁ hs₂ ↦ by
    rw [paf_reverse]; exact h.paf_add_eq s hs₁ hs₂⟩

theorem IsLegendrePair.reverse_right {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    IsLegendrePair a (reverse b) := h.symm.reverse_left.symm

theorem IsLegendrePair.reverse_iter_shift_right {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) (i j : ℕ) : IsLegendrePair a ((reverse^[i]) (shift j b)) := by
  induction i with
  | zero => exact h.shift_right j
  | succ i ih => rw [Function.iterate_succ_apply']; exact ih.reverse_right

/-- Sum-one normalization `(normalizeSumOne a, normalizeSumOne b)` of any Legendre pair is again a
Legendre pair with both row sums equal to `1`. -/
theorem IsLegendrePair.normalizeSumOne {a b : Fin ℓ → ℤ} (h : IsLegendrePair a b) :
    IsLegendrePair (PeriodicSeq.normalizeSumOne a) (PeriodicSeq.normalizeSumOne b) := by
  refine ⟨h.odd_length, fun i ↦ ?_, fun i ↦ ?_, fun s hs₁ hs₂ ↦ ?_⟩
  · rcases h.powerSumOne_eq_one_or_neg_one_left with ha1 | ham1 <;>
      [simpa [normalizeSumOne_apply, ha1] using h.sign_left i;
       simpa [normalizeSumOne_apply, ham1] using h.sign_left.neg i]
  · rcases h.powerSumOne_eq_one_or_neg_one_right with hb1 | hbm1 <;>
      [simpa [normalizeSumOne_apply, hb1] using h.sign_right i;
       simpa [normalizeSumOne_apply, hbm1] using h.sign_right.neg i]
  · rw [paf_normalizeSumOne, paf_normalizeSumOne, h.powerSumOne_sq_left, h.powerSumOne_sq_right,
      one_mul, one_mul]
    exact h.paf_add_eq s hs₁ hs₂

theorem IsLegendrePair.powerSumOne_normalizeSumOne_left {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) : powerSumOne (PeriodicSeq.normalizeSumOne a) = 1 := by
  rw [powerSumOne_normalizeSumOne, h.powerSumOne_sq_left]

theorem IsLegendrePair.powerSumOne_normalizeSumOne_right {a b : Fin ℓ → ℤ}
    (h : IsLegendrePair a b) : powerSumOne (PeriodicSeq.normalizeSumOne b) = 1 := by
  rw [powerSumOne_normalizeSumOne, h.powerSumOne_sq_right]

/-- Concrete length-`1` witness: `(![1], ![1])` is a Legendre pair of length `1`. -/
theorem isLegendrePair_fin_one : IsLegendrePair (![1] : Fin 1 → ℤ) ![1] :=
  ⟨odd_one, fun i ↦ by fin_cases i; exact Or.inl rfl,
    fun i ↦ by fin_cases i; exact Or.inl rfl, fun _ _ _ ↦ by omega⟩

/-- Concrete non-degenerate length-`3` witness: `(![1, 1, -1], ![1, 1, -1])` is a Legendre pair. -/
theorem isLegendrePair_fin_three : IsLegendrePair (![1, 1, -1] : Fin 3 → ℤ) ![1, 1, -1] := by
  have hsign : IsSignSeq (![1, 1, -1] : Fin 3 → ℤ) := fun i ↦ by fin_cases i <;> simp
  refine ⟨⟨1, by omega⟩, hsign, hsign, fun s hs₁ hs₂ ↦ ?_⟩
  obtain rfl : s = 1 := by omega
  decide

/-- Negative length-`3` witness: `(![1, 1, 1], ![1, 1, 1])` is not a Legendre pair. -/
theorem not_isLegendrePair_all_ones_fin_three :
    ¬ IsLegendrePair (![1, 1, 1] : Fin 3 → ℤ) ![1, 1, 1] := by
  intro h; have hpaf := h.paf_add_eq 1 (le_refl 1) (by omega)
  have heval : paf (![1, 1, 1] : Fin 3 → ℤ) 1 = 3 := by decide
  omega

/-- Negative even-length witness: `(![1, -1], ![1, -1])` is not a Legendre pair of length `2`. -/
theorem not_isLegendrePair_fin_two :
    ¬ IsLegendrePair (![1, -1] : Fin 2 → ℤ) ![1, -1] := fun h ↦ by
  rcases h.odd_length with ⟨m, hm⟩; omega

end LegendrePair

section UpstreamBridges

variable {ℓ : ℕ}

/-- `PeriodicSeq.IsSignSeq` coincides with `Combinatorics.IsBinarySeq` on `Fin ℓ → ℤ`. -/
theorem isSignSeq_iff_combinatorics {a : Fin ℓ → ℤ} :
    IsSignSeq a ↔ Combinatorics.IsBinarySeq a := Iff.rfl

private lemma isQuaternarySeq_intCast_iff {a : Fin ℓ → ℤ} :
    Combinatorics.IsQuaternarySeq ((Int.cast : ℤ → ℂ) ∘ a) ↔ IsSignSeq a := by
  refine ⟨fun h k ↦ ?_, fun ha ↦
    (show Combinatorics.IsBinarySeq ((Int.cast : ℤ → ℂ) ∘ a) from fun k ↦ by
      rcases ha k with hk | hk <;> simp [hk]).isQuaternarySeq⟩
  rcases h k with h1 | hi | hm1 | hmi
  · exact Or.inl (by exact_mod_cast (by simpa using h1 : ((a k : ℤ) : ℂ) = ((1 : ℤ) : ℂ)))
  · exact absurd (congrArg Complex.im hi) (by norm_num)
  · exact Or.inr (by exact_mod_cast (by simpa using hm1 : ((a k : ℤ) : ℂ) = ((-1 : ℤ) : ℂ)))
  · exact absurd (congrArg Complex.im hmi) (by norm_num)

/-- Over `ℤ`, `Combinatorics.periodicAutocorr a s` coincides with `PeriodicSeq.paf a s.val`. -/
theorem periodicAutocorr_eq_paf (a : Fin ℓ → ℤ) (s : Fin ℓ) :
    Combinatorics.periodicAutocorr a s = paf a s.val := by
  rw [Combinatorics.periodicAutocorr_eq_sum, paf_eq_sum_cyclicAdd]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [star_trivial, cyclicAdd_def, Fin.add_def]

/-- Under `[NeZero ℓ]`, `PeriodicSeq.IsLegendrePair a b` is equivalent to
`Combinatorics.IsLegendrePair` applied to the complex-cast sequences. -/
theorem isLegendrePair_iff_combinatorics [NeZero ℓ] {a b : Fin ℓ → ℤ} :
    IsLegendrePair a b ↔
      Combinatorics.IsLegendrePair ((Int.cast : ℤ → ℂ) ∘ a) ((Int.cast : ℤ → ℂ) ∘ b) := by
  refine ⟨fun h ↦ ⟨isQuaternarySeq_intCast_iff.mpr h.sign_left,
    isQuaternarySeq_intCast_iff.mpr h.sign_right, fun u hu ↦ ?_⟩, fun h ↦ ?_⟩
  · have hpaf := h.paf_add_eq_of_lt u.val (Nat.pos_of_ne_zero hu) u.isLt
    have hc : ((paf a u.val : ℤ) : ℂ) + ((paf b u.val : ℤ) : ℂ) = -2 := by exact_mod_cast hpaf
    simpa only [Combinatorics.periodicAutocorr_comp_intCast, periodicAutocorr_eq_paf] using hc
  · have ha : IsSignSeq a := isQuaternarySeq_intCast_iff.mp h.1
    have hb : IsSignSeq b := isQuaternarySeq_intCast_iff.mp h.2.1
    have haC : Combinatorics.IsBinarySeq ((Int.cast : ℤ → ℂ) ∘ a) := fun k ↦ by
      rcases ha k with hk | hk <;> simp [hk]
    have hbC : Combinatorics.IsBinarySeq ((Int.cast : ℤ → ℂ) ∘ b) := fun k ↦ by
      rcases hb k with hk | hk <;> simp [hk]
    have hodd := Combinatorics.odd_of_isLegendrePair_of_isBinarySeq
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne ℓ)) haC hbC h
    refine ⟨hodd, ha, hb, fun s hs₁ hs₂ ↦ ?_⟩
    have hℓ := hodd.pos
    let u : Fin ℓ := ⟨s, by omega⟩
    have hu : u.val ≠ 0 := by dsimp only [u]; omega
    have hcorr := h.2.2 u hu
    simp only [Combinatorics.periodicAutocorr_comp_intCast, periodicAutocorr_eq_paf] at hcorr
    exact Int.cast_injective (by simpa [u] using hcorr :
      ((paf a s + paf b s : ℤ) : ℂ) = ((-2 : ℤ) : ℂ))

/-- Transport of `PeriodicSeq.paf` to `PaperLib.ZMod.paf` along `ZMod.finEquiv ℓ`. -/
theorem paf_eq_zmod_paf [NeZero ℓ] {R : Type*} [CommSemiring R] (a : Fin ℓ → R) (s : Fin ℓ) :
    paf a s.val = PaperLib.ZMod.paf (a ∘ (ZMod.finEquiv ℓ).symm) (ZMod.finEquiv ℓ s) := by
  rw [PaperLib.ZMod.paf_apply, ← (ZMod.finEquiv ℓ).toEquiv.sum_comp, paf_eq_sum_cyclicAdd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcyc : i + s = cyclicAdd i s.val := by ext; simp [Fin.add_def, cyclicAdd_val]
  have h1 : (ZMod.finEquiv ℓ).symm ((ZMod.finEquiv ℓ).toEquiv i) = i :=
    (ZMod.finEquiv ℓ).symm_apply_apply i
  have h2 : (ZMod.finEquiv ℓ).symm ((ZMod.finEquiv ℓ).toEquiv i + ZMod.finEquiv ℓ s) =
      cyclicAdd i s.val := by
    rw [← hcyc]
    change (ZMod.finEquiv ℓ).symm (ZMod.finEquiv ℓ i + ZMod.finEquiv ℓ s) = i + s
    rw [← map_add, (ZMod.finEquiv ℓ).symm_apply_apply]
  dsimp only [Function.comp_apply]
  rw [h1, h2]

/-- Transport of `PeriodicSeq.IsLegendrePair` to `PaperLib.ZMod.IsLegendrePair` along
`ZMod.finEquiv ℓ`. -/
theorem isLegendrePair_iff_zmod [NeZero ℓ] {a b : Fin ℓ → ℤ} :
    IsLegendrePair a b ↔
      PaperLib.ZMod.IsLegendrePair (a ∘ (ZMod.finEquiv ℓ).symm)
        (b ∘ (ZMod.finEquiv ℓ).symm) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [PaperLib.ZMod.isLegendrePair_iff, PaperLib.ZMod.isComplementaryPAF_iff]
    refine ⟨fun x ↦ h.sign_left _, fun x ↦ h.sign_right _, fun s hs ↦ ?_⟩
    let u := (ZMod.finEquiv ℓ).symm s
    have hu : u.val ≠ 0 := fun h0 ↦ hs <| by
      have hu0 : u = 0 := Fin.ext h0
      rw [← (ZMod.finEquiv ℓ).apply_symm_apply s]; change ZMod.finEquiv ℓ u = 0
      rw [hu0, map_zero]
    have hsu : s = ZMod.finEquiv ℓ u := ((ZMod.finEquiv ℓ).apply_symm_apply s).symm
    rw [hsu, ← paf_eq_zmod_paf, ← paf_eq_zmod_paf]
    exact h.paf_add_eq_of_lt u.val (Nat.pos_of_ne_zero hu) u.isLt
  · have hℓ := h.odd_length.pos
    have hodd := h.odd_length
    rw [PaperLib.ZMod.isLegendrePair_iff, PaperLib.ZMod.isComplementaryPAF_iff] at h
    have ha : IsSignSeq a := fun i ↦ by
      simpa using h.1 (ZMod.finEquiv ℓ i)
    have hb : IsSignSeq b := fun i ↦ by
      simpa using h.2.1 (ZMod.finEquiv ℓ i)
    refine ⟨hodd, ha, hb, fun s hs₁ hs₂ ↦ ?_⟩
    let u : Fin ℓ := ⟨s, by omega⟩
    have hu : ZMod.finEquiv ℓ u ≠ 0 := fun h0 ↦ by
      have hsub := congrArg (ZMod.finEquiv ℓ).symm h0
      rw [(ZMod.finEquiv ℓ).symm_apply_apply, map_zero] at hsub
      have hval : u.val = 0 := by simpa using congrArg Fin.val hsub
      dsimp only [u] at hval; omega
    have hcomp := h.2.2 (ZMod.finEquiv ℓ u) hu
    rwa [← paf_eq_zmod_paf, ← paf_eq_zmod_paf] at hcomp

end UpstreamBridges

end PeriodicSeq
