module

public import PaperLib.NumberTheory.MulChar.Orthogonality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.NumberTheory.GaussSum

import Mathlib.LinearAlgebra.Projectivization.Cardinality
import TauCeti.FieldTheory.Finite.Four
import TauCeti.GroupTheory.FiniteAbelian.CharacterOrthogonality
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Diagonal Hypersurface Character Sums, Gauss--Jacobi Formulas, and Weil Bounds

Affine and projective diagonal hypersurface solution counts over finite fields, nontrivial torsion
character finsets, balanced zero-sum tuple enumeration, power-fiber character orthogonality, Weil's
Gauss-sum formulas and archimedean error bounds, and the Fermat cubic curve over $\mathbb{F}_4$.

## Main declarations

- `FiniteField.affineDiagonalCount`, `FiniteField.projDiagonalCount`: affine and projective counts.
- `MulChar.nontrivialTorsionFinset`, `MulChar.diagonalTupleFinset`,
  `MulChar.balancedDiagonalTupleFinset`, `Nat.balancedZeroSumCount`,
  `Nat.mul_balancedZeroSumCount_int`: character finsets and balanced zero-sum tuple closed form.
- `MulChar.card_nontrivialTorsionFinset`, `FiniteField.natCard_pow_eq_sum_nontrivialTorsionFinset`:
  torsion character cardinality and power-fiber orthogonality.
- `FiniteField.affineDiagonalCount_zero_eq`, `FiniteField.abs_affineDiagonalCount_zero_sub_le`,
  `FiniteField.affineDiagonalCount_ne_zero_eq`,
  `FiniteField.abs_affineDiagonalCount_ne_zero_sub_le_refined`,
  `FiniteField.abs_affineDiagonalCount_ne_zero_sub_le`: Weil's affine formulas and bounds.
- `FiniteField.card_sub_one_mul_projDiagonalCount`, `FiniteField.projDiagonalCount_eq`,
  `FiniteField.abs_projDiagonalCount_sub_geom_sum_le`,
  `FiniteField.abs_projDiagonalCount_sub_geom_sum_le_div`,
  `FiniteField.projDiagonalCount_eq_geom_sum_of_coprime`: projective Weil bounds and coprime case.
- `GaloisField.affineDiagonalCount_fermatCubic_f4`, `GaloisField.projDiagonalCount_fermatCubic_f4`,
  `GaloisField.abs_projDiagonalCount_fermatCubic_f4_sub`: Fermat cubic witness over $\mathbb{F}_4$.
-/

@[expose] public section

namespace GaloisField
/-- Every `GaloisField p n` carries a `Fintype` structure from its `Finite` instance. -/
noncomputable scoped instance instFintype (p n : ℕ) [Fact p.Prime] :
    Fintype (GaloisField p n) := Fintype.ofFinite _
end GaloisField

namespace FiniteField
section DiagonalCounts
variable {F : Type*} [Field F] {m : ℕ}

/-- Scale invariance of homogeneous diagonal vanishing on `Projectivization.mk`. -/
@[simp] theorem sum_mul_rep_pow_mk_eq_zero_iff (a : Fin m → Fˣ) (d₀ : ℕ) {v : Fin m → F}
    (hv : v ≠ 0) : ∑ j : Fin m, (a j : F) * (Projectivization.mk F v hv).rep j ^ d₀ = 0 ↔
      ∑ j : Fin m, (a j : F) * v j ^ d₀ = 0 := by
  obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  have hrep : ∀ j, (Projectivization.mk F v hv).rep j = (c : F) * v j := fun j ↦ by
    simpa [Units.smul_def] using congr_fun hc.symm j
  simp_rw [hrep, mul_pow]
  rw [show ∑ j : Fin m, (a j : F) * ((c : F) ^ d₀ * v j ^ d₀) =
      (c : F) ^ d₀ * ∑ j : Fin m, (a j : F) * v j ^ d₀ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    mul_eq_zero, or_iff_right (pow_ne_zero d₀ c.ne_zero)]

/-- The affine diagonal solution count $N_{\mathrm{aff}}(a, d, b)$ in $F^m$. -/
noncomputable def affineDiagonalCount (a : Fin m → Fˣ) (d : Fin m → ℕ) (b : F) : ℕ :=
  Nat.card {x : Fin m → F // ∑ j : Fin m, (a j : F) * x j ^ d j = b}

/-- Definitional unfolding of `FiniteField.affineDiagonalCount`. -/
theorem affineDiagonalCount_def (a : Fin m → Fˣ) (d : Fin m → ℕ) (b : F) :
    affineDiagonalCount a d b = Nat.card {x : Fin m → F // ∑ j, (a j : F) * x j ^ d j = b} := rfl

/-- The homogeneous projective diagonal hypersurface point count $N_{\mathrm{proj}}(a, d_0)$. -/
noncomputable def projDiagonalCount (a : Fin m → Fˣ) (d₀ : ℕ) : ℕ :=
  Nat.card {p : Projectivization F (Fin m → F) // ∑ j : Fin m, (a j : F) * p.rep j ^ d₀ = 0}

/-- Definitional unfolding of `FiniteField.projDiagonalCount`. -/
theorem projDiagonalCount_def (a : Fin m → Fˣ) (d₀ : ℕ) : projDiagonalCount a d₀ =
    Nat.card {p : Projectivization F (Fin m → F) // ∑ j, (a j : F) * p.rep j ^ d₀ = 0} := rfl

end DiagonalCounts
end FiniteField

namespace MulChar
section CharacterFinsetDefs
variable (F : Type*) [Field F] [Fintype F]

/-- The finite set $\mathcal{T}_d(F) = \prod_{j=0}^{m-1} \mathcal{C}_{d_j}(F)$. -/
noncomputable def diagonalTupleFinset {m : ℕ} (d : Fin m → ℕ) : Finset (Fin m → MulChar F ℂ) :=
  Fintype.piFinset fun j ↦ nontrivialTorsionFinset F ℂ (d j)

/-- Definitional unfolding of `MulChar.diagonalTupleFinset`. -/
theorem diagonalTupleFinset_def {m : ℕ} (d : Fin m → ℕ) :
    diagonalTupleFinset F d = Fintype.piFinset fun j ↦ nontrivialTorsionFinset F ℂ (d j) := rfl

/-- Finite set $\mathcal{T}^0_d(F)$ of balanced tuples $\chi \in \mathcal{T}_d(F)$. -/
noncomputable def balancedDiagonalTupleFinset {m : ℕ} (d : Fin m → ℕ) :
    Finset (Fin m → MulChar F ℂ) := by
  classical exact (diagonalTupleFinset F d).filter fun χ ↦ ∏ j, χ j = 1

/-- Definitional unfolding of `MulChar.balancedDiagonalTupleFinset`. -/
theorem balancedDiagonalTupleFinset_def [DecidableEq (MulChar F ℂ)] {m : ℕ} (d : Fin m → ℕ) :
    balancedDiagonalTupleFinset F d = (diagonalTupleFinset F d).filter fun χ ↦ ∏ j, χ j = 1 := by
  dsimp only [balancedDiagonalTupleFinset]; congr!

end CharacterFinsetDefs

section CharacterFinsetMem

/-- Membership characterization for `MulChar.nontrivialTorsionFinset`. -/
theorem mem_nontrivialTorsionFinset_iff {F : Type*} [Field F] [Finite F] {d : ℕ}
    {χ : MulChar F ℂ} :
    χ ∈ nontrivialTorsionFinset F ℂ d ↔ χ ^ d = 1 ∧ χ ≠ 1 :=
  mem_nontrivialTorsionFinset

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

/-- Membership characterization for `MulChar.diagonalTupleFinset`. -/
@[simp, grind =] theorem mem_diagonalTupleFinset_iff {d : Fin m → ℕ} {χ : Fin m → MulChar F ℂ} :
    χ ∈ diagonalTupleFinset F d ↔ ∀ j, χ j ^ d j = 1 ∧ χ j ≠ 1 := by simp [diagonalTupleFinset]

/-- Membership characterization for `MulChar.balancedDiagonalTupleFinset`. -/
@[simp, grind =] theorem mem_balancedDiagonalTupleFinset_iff {d : Fin m → ℕ}
    {χ : Fin m → MulChar F ℂ} :
    χ ∈ balancedDiagonalTupleFinset F d ↔ (∀ j, χ j ^ d j = 1 ∧ χ j ≠ 1) ∧ ∏ j, χ j = 1 := by
  classical simp [balancedDiagonalTupleFinset]

end CharacterFinsetMem
end MulChar

namespace Nat

/-- The balanced zero-sum tuple count $M_{\mathrm{diag}}(g, m)$ on $\{1, \dots, g - 1\}^m$. -/
def balancedZeroSumCount (g m : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin m ↦ Finset.Ico 1 g).filter fun u ↦ g ∣ ∑ j, u j).card

/-- Definitional unfolding of `Nat.balancedZeroSumCount`. -/
theorem balancedZeroSumCount_def (g m : ℕ) : balancedZeroSumCount g m =
    ((Fintype.piFinset fun _ : Fin m ↦ Finset.Ico 1 g).filter fun u ↦ g ∣ ∑ j, u j).card := rfl

/-- At `m = 0`, the unique empty tuple has sum `0`, so `balancedZeroSumCount g 0 = 1`. -/
@[simp, grind =] theorem balancedZeroSumCount_zero_right (g : ℕ) :
    balancedZeroSumCount g 0 = 1 := by simp [balancedZeroSumCount]

/-- At `m = 1`, no integer in `[1, g)` is divisible by `g`. -/
@[simp, grind =] theorem balancedZeroSumCount_one_right (g : ℕ) : balancedZeroSumCount g 1 = 0 := by
  rw [balancedZeroSumCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u hu; have hu0 := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp hu) 0)
  rw [Fin.sum_univ_one]; exact Nat.not_dvd_of_pos_of_lt hu0.1 hu0.2

/-- At `g = 0` and positive length, `Finset.Ico 1 0` is empty. -/
@[simp, grind =] theorem balancedZeroSumCount_zero_left_succ (m : ℕ) :
    balancedZeroSumCount 0 (m + 1) = 0 := by simp [balancedZeroSumCount]

/-- At `g = 1` and positive length, `Finset.Ico 1 1` is empty. -/
@[simp, grind =] theorem balancedZeroSumCount_one_left_succ (m : ℕ) :
    balancedZeroSumCount 1 (m + 1) = 0 := by simp [balancedZeroSumCount]

/-- When $g \le 1$, `Nat.balancedZeroSumCount g m` equals `1` if `m = 0` and `0` otherwise. -/
theorem balancedZeroSumCount_of_le_one {g : ℕ} (hg : g ≤ 1) (m : ℕ) :
    balancedZeroSumCount g m = if m = 0 then 1 else 0 := by
  rcases m with _ | m; · simp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hg with rfl | rfl <;> simp

/-- Recurrence $M_{\mathrm{diag}}(g, m + 1) + M_{\mathrm{diag}}(g, m) = (g - 1)^m$. -/
theorem balancedZeroSumCount_add_succ {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m) :
    balancedZeroSumCount g (m + 1) + balancedZeroSumCount g m = (g - 1) ^ m := by
  let S := Fintype.piFinset fun _ : Fin (m + 1) ↦ Finset.Ico 1 g
  let T := Fintype.piFinset fun _ : Fin m ↦ Finset.Ico 1 g
  let T₁ := T.filter fun w ↦ ¬ g ∣ ∑ j, w j; have _ : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  have hpart : (T.filter fun w ↦ g ∣ ∑ j, w j).card + T₁.card = (g - 1) ^ m := by
    simpa [T, Fintype.card_piFinset] using
      Finset.card_filter_add_card_filter_not (s := T) (p := fun w ↦ g ∣ ∑ j, w j)
  suffices hbij : (S.filter fun u ↦ g ∣ ∑ j, u j).card = T₁.card by
    change (S.filter fun u ↦ g ∣ ∑ j, u j).card + (T.filter fun w ↦ g ∣ ∑ j, w j).card =
      (g - 1) ^ m; omega
  refine Finset.card_bij' (fun u _ ↦ Fin.init u) (fun w _ ↦ Fin.snoc w (g - (∑ j, w j) % g))
    (fun u hu ↦ ?_) (fun w hw ↦ ?_) (fun u hu ↦ ?_) (fun _ _ ↦ Fin.init_snoc _ _)
  · simp only [Finset.mem_filter, S, T, T₁, Fintype.mem_piFinset] at hu ⊢
    refine ⟨fun j ↦ hu.1 j.castSucc, fun hdvd ↦ ?_⟩
    rw [Fin.sum_univ_castSucc] at hu; have hlast := Finset.mem_Ico.mp (hu.1 (Fin.last m))
    exact Nat.not_dvd_of_pos_of_lt hlast.1 hlast.2 ((Nat.dvd_add_right hdvd).mp hu.2)
  · simp only [Finset.mem_filter, S, T, T₁, Fintype.mem_piFinset] at hw ⊢
    have hlt : (∑ j, w j) % g < g := Nat.mod_lt _ (by omega)
    have hpos : 0 < (∑ j, w j) % g := Nat.pos_of_ne_zero fun h0 ↦ hw.2 (Nat.dvd_of_mod_eq_zero h0)
    refine ⟨fun j ↦ Fin.lastCases (by rw [Fin.snoc_last, Finset.mem_Ico]; omega)
      (fun i ↦ by rw [Fin.snoc_castSucc]; exact hw.1 i) j, ?_⟩
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have := Nat.div_add_mod (∑ j, w j) g
    have : g * ((∑ j, w j) / g + 1) = g * ((∑ j, w j) / g) + g := Nat.mul_succ _ _
    exact ⟨(∑ j, w j) / g + 1, by omega⟩
  · simp only [Finset.mem_filter, S, Fintype.mem_piFinset] at hu
    have hsum : ∑ j : Fin (m + 1), u j = (∑ j : Fin m, Fin.init u j) + u (Fin.last m) :=
      Fin.sum_univ_castSucc u
    have hlast := Finset.mem_Ico.mp (hu.1 (Fin.last m)); obtain ⟨k, hk⟩ := hu.2; rw [hsum] at hk
    have hmod : (∑ j : Fin m, Fin.init u j) % g = g - u (Fin.last m) := by
      rcases k with _ | k; · omega
      have : g * (k + 1) = g * k + g := Nat.mul_succ g k
      rw [show ∑ j : Fin m, Fin.init u j = (g - u (Fin.last m)) + g * k by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    rw [show g - (∑ j : Fin m, Fin.init u j) % g = u (Fin.last m) by omega]
    exact Fin.snoc_init_self u

/-- Subtracted recurrence $M_{\mathrm{diag}}(g, m + 1) = (g - 1)^m - M_{\mathrm{diag}}(g, m)$. -/
theorem balancedZeroSumCount_eq_sub {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m) :
    balancedZeroSumCount g (m + 1) = (g - 1) ^ m - balancedZeroSumCount g m := by
  have := balancedZeroSumCount_add_succ hg hm; omega

/-- Closed form $g \cdot M_{\mathrm{diag}}(g, m) = (g - 1)^m + (-1)^m (g - 1)$ in $\mathbb{Z}$. -/
theorem mul_balancedZeroSumCount_int {g m : ℕ} (hg : 1 ≤ g) (hm : 1 ≤ m) :
    (g : ℤ) * (balancedZeroSumCount g m : ℤ) =
      ((g : ℤ) - 1) ^ m + (-1 : ℤ) ^ m * ((g : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hcast : (balancedZeroSumCount g (k + 2) : ℤ) + (balancedZeroSumCount g (k + 1) : ℤ) =
        (((g - 1 : ℕ) : ℤ)) ^ (k + 1) :=
      by exact_mod_cast balancedZeroSumCount_add_succ hg (by omega : 1 ≤ k + 1)
    rw [Int.ofNat_sub hg, Int.ofNat_one] at hcast
    rw [show (balancedZeroSumCount g (k + 2) : ℤ) =
      ((g : ℤ) - 1) ^ (k + 1) - (balancedZeroSumCount g (k + 1) : ℤ) by linarith, mul_sub,
      ih (by omega)]; ring

end Nat

namespace MulChar
section PowerFiberAndBalancedCount
variable (F : Type*) [Field F] [Fintype F]

private theorem exists_generator_torsion {d : ℕ} (hd : 0 < d) :
    ∃ χ₀ : MulChar F ℂ, orderOf χ₀ = Nat.gcd d (Fintype.card F - 1) ∧
      ∀ χ : MulChar F ℂ, χ ^ d = 1 ↔ ∃ u < Nat.gcd d (Fintype.card F - 1), χ = χ₀ ^ u := by
  classical
  let q1 := Fintype.card F - 1; let g := Nat.gcd d q1
  have hcard_units : Fintype.card Fˣ = q1 := Fintype.card_units (α := F)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q1 hd
  have _ : NeZero g := ⟨hg_pos.ne'⟩; obtain ⟨ξ, hξ⟩ := IsCyclic.exists_generator (α := Fˣ)
  let ζ := Complex.exp (2 * Real.pi * Complex.I / g)
  have hζ_prim : IsPrimitiveRoot ζ g := Complex.isPrimitiveRoot_exp g hg_pos.ne'
  have hζu_mem : Units.mk0 ζ (hζ_prim.ne_zero hg_pos.ne') ∈ rootsOfUnity (Fintype.card Fˣ) ℂ := by
    rw [mem_rootsOfUnity, hcard_units, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one]
    exact (hζ_prim.pow_eq_one_iff_dvd _).mpr (Nat.gcd_dvd_right d q1)
  let χ₀ : MulChar F ℂ := MulChar.ofRootOfUnity hζu_mem hξ
  have hχ₀_ξ : χ₀ (ξ : F) = ζ := MulChar.ofRootOfUnity_spec hζu_mem hξ
  have hχ₀_ord : orderOf χ₀ = g := (orderOf_eq_iff hg_pos).mpr
    ⟨by rw [MulChar.eq_iff hξ, MulChar.pow_apply_coe, MulChar.one_apply_coe, hχ₀_ξ]
        exact hζ_prim.pow_eq_one,
     fun m hm hm0 hpow ↦ by
       have h1 : (χ₀ ^ m) (ξ : F) = 1 := by rw [hpow, MulChar.one_apply_coe]
       rw [MulChar.pow_apply_coe, hχ₀_ξ] at h1
       exact ((Nat.le_of_dvd hm0 (hζ_prim.dvd_of_pow_eq_one m h1)).trans_lt hm).false⟩
  refine ⟨χ₀, hχ₀_ord, fun χ ↦ ⟨fun hχd ↦ ?_, ?_⟩⟩
  · have hval_d : χ (ξ : F) ^ d = 1 := by rw [← MulChar.pow_apply_coe, hχd, MulChar.one_apply_coe]
    have hval_q1 : χ (ξ : F) ^ q1 = 1 := by
      rw [← hcard_units, ← MulChar.pow_apply_coe, χ.pow_card_eq_one, MulChar.one_apply_coe]
    obtain ⟨u, hu_lt, hu_eq⟩ := hζ_prim.eq_pow_of_pow_eq_one (orderOf_dvd_iff_pow_eq_one.mp <|
      Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hval_d) (orderOf_dvd_of_pow_eq_one hval_q1))
    exact ⟨u, hu_lt, (MulChar.eq_iff hξ _ _).mpr (by rw [MulChar.pow_apply_coe, hχ₀_ξ, hu_eq])⟩
  · rintro ⟨u, _, rfl⟩; obtain ⟨k, hk⟩ := Nat.gcd_dvd_left d q1
    have hχ₀_g : χ₀ ^ g = 1 := hχ₀_ord ▸ pow_orderOf_eq_one χ₀
    rw [← pow_mul, show u * d = g * (u * k) by rw [hk]; ring, pow_mul, hχ₀_g, one_pow]

variable {F} in
private theorem nontrivialTorsionFinset_eq_image [DecidableEq (MulChar F ℂ)] {d : ℕ}
    {χ₀ : MulChar F ℂ} (hord : orderOf χ₀ = Nat.gcd d (Fintype.card F - 1))
    (hiff : ∀ χ : MulChar F ℂ, χ ^ d = 1 ↔ ∃ u < Nat.gcd d (Fintype.card F - 1), χ = χ₀ ^ u) :
    nontrivialTorsionFinset F ℂ d =
      (Finset.Ico 1 (Nat.gcd d (Fintype.card F - 1))).image (fun u ↦ χ₀ ^ u) := by
  ext χ; simp only [mem_nontrivialTorsionFinset_iff, Finset.mem_image, Finset.mem_Ico]
  refine ⟨fun ⟨hd1, hne1⟩ ↦ ?_, fun ⟨u, ⟨hu1, hu2⟩, hχ⟩ ↦ ?_⟩
  · obtain ⟨u, hu_lt, rfl⟩ := (hiff χ).mp hd1
    rcases u with _ | u; · exact (hne1 (pow_zero χ₀)).elim
    exact ⟨u + 1, ⟨by omega, hu_lt⟩, rfl⟩
  · subst hχ; exact ⟨(hiff _).mpr ⟨u, hu2, rfl⟩,
      fun hpow1 ↦ Nat.not_dvd_of_pos_of_lt hu1 hu2 (hord ▸ orderOf_dvd_of_pow_eq_one hpow1)⟩

/-- For $d \ge 1$, $\lvert \mathcal{C}_d(F) \rvert = \gcd(d, \lvert F \rvert - 1) - 1$. -/
theorem card_nontrivialTorsionFinset {d : ℕ} (hd : 0 < d) :
    (nontrivialTorsionFinset F ℂ d).card = Nat.gcd d (Fintype.card F - 1) - 1 := by
  classical
  obtain ⟨χ₀, hord, hiff⟩ := exists_generator_torsion F hd
  rw [nontrivialTorsionFinset_eq_image hord hiff, Finset.card_image_of_injOn
    (fun _ hu₁ _ hu₂ heq ↦ pow_injOn_Iio_orderOf
      (hord.symm ▸ (Finset.mem_Ico.mp hu₁).2) (hord.symm ▸ (Finset.mem_Ico.mp hu₂).2) heq),
    Nat.card_Ico]

/-- For $d_0 \ge 1$ and $g = \gcd(d_0, \lvert F \rvert - 1)$,
$\lvert \mathcal{T}^0_{(d_0, \dots, d_0)}(F) \rvert = M_{\mathrm{diag}}(g, m)$. -/
theorem card_balancedDiagonalTupleFinset_const {m d₀ : ℕ} (hd₀ : 0 < d₀) :
    (balancedDiagonalTupleFinset F (fun _ : Fin m ↦ d₀)).card =
      Nat.balancedZeroSumCount (Nat.gcd d₀ (Fintype.card F - 1)) m := by
  classical
  let g := Nat.gcd d₀ (Fintype.card F - 1)
  obtain ⟨χ₀, hord, hiff⟩ := exists_generator_torsion F hd₀
  have himg := nontrivialTorsionFinset_eq_image hord hiff
  have hinj : Set.InjOn (fun u ↦ χ₀ ^ u) (Finset.Ico 1 g) := fun _ hu₁ _ hu₂ heq ↦
    pow_injOn_Iio_orderOf (hord.symm ▸ (Finset.mem_Ico.mp hu₁).2)
      (hord.symm ▸ (Finset.mem_Ico.mp hu₂).2) heq
  have hmem_img : ∀ {χ : Fin m → MulChar F ℂ},
      χ ∈ balancedDiagonalTupleFinset F (fun _ : Fin m ↦ d₀) →
        ∀ j, ∃ u ∈ Finset.Ico 1 g, χ₀ ^ u = χ j := fun hχ j ↦
    Finset.mem_image.mp
      (himg ▸ mem_nontrivialTorsionFinset_iff.mpr ((mem_balancedDiagonalTupleFinset_iff.mp hχ).1 j))
  have hmk_bal : ∀ {u : Fin m → ℕ}, (∀ j, u j ∈ Finset.Ico 1 g) → g ∣ ∑ j, u j →
      (fun j ↦ χ₀ ^ u j) ∈ balancedDiagonalTupleFinset F (fun _ : Fin m ↦ d₀) := by
    intro u hu1 ⟨k, hk⟩
    refine mem_balancedDiagonalTupleFinset_iff.mpr
      ⟨fun j ↦ mem_nontrivialTorsionFinset_iff.mp (himg.symm ▸ Finset.mem_image_of_mem _ (hu1 j)),
        ?_⟩
    have hχ₀_g : χ₀ ^ g = 1 := by
      change χ₀ ^ d₀.gcd (Fintype.card F - 1) = 1; rw [← hord, pow_orderOf_eq_one]
    rw [Finset.prod_pow_eq_pow_sum, hk, pow_mul, hχ₀_g, one_pow]
  rw [Nat.balancedZeroSumCount_def]
  refine Finset.card_bij' (fun χ hχ j ↦ Classical.choose (hmem_img hχ j)) (fun u _ j ↦ χ₀ ^ u j)
    (fun χ hχ ↦ ?_) (fun _ hu ↦ hmk_bal (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1)
      (Finset.mem_filter.mp hu).2)
    (fun χ hχ ↦ funext fun j ↦ (Classical.choose_spec (hmem_img hχ j)).2) (fun u hu ↦ ?_)
  · have hu_spec := fun j ↦ Classical.choose_spec (hmem_img hχ j)
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ (hu_spec j).1, ?_⟩
    have hprod_eq : χ₀ ^ (∑ j, Classical.choose (hmem_img hχ j)) = 1 := by
      rw [← Finset.prod_pow_eq_pow_sum]
      simpa only [(hu_spec _).2] using (mem_balancedDiagonalTupleFinset_iff.mp hχ).2
    exact hord ▸ orderOf_dvd_of_pow_eq_one hprod_eq
  · have hu1 := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hu).1
    have hχ_mem := hmk_bal hu1 (Finset.mem_filter.mp hu).2
    ext j; exact hinj (Classical.choose_spec (hmem_img hχ_mem j)).1 (hu1 j)
      (Classical.choose_spec (hmem_img hχ_mem j)).2

end PowerFiberAndBalancedCount
end MulChar

namespace FiniteField
section PowerFiber
variable {F : Type*} [Field F]

private theorem sum_units_mulChar_eq_zero [Fintype F] [DecidableEq F] {χ : MulChar F ℂ}
    (hχ : χ ≠ 1) : ∑ u : Fˣ, χ (u : F) = 0 := by
  have htot := MulChar.sum_eq_zero_of_ne_one hχ
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), MulChar.map_zero, zero_add] at htot
  exact (Finset.sum_bij' (fun (u : Fˣ) _ ↦ (u : F))
    (fun x hx ↦ Units.mk0 x (Finset.mem_erase.mp hx).1)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Units.ext rfl) (fun _ hx ↦ Units.val_mk0 (Finset.mem_erase.mp hx).1)
    (fun _ _ ↦ rfl)).trans htot

/-- Power-fiber character orthogonality over $\mathbb{C}$: for every $d \ge 1$ and every $y \in F$,
$\lvert \{x \in F \mid x^d = y\} \rvert = 1 + \sum_{\chi \in \mathcal{C}_d(F)} \chi(y)$. -/
theorem natCard_pow_eq_sum_nontrivialTorsionFinset [Finite F] {d : ℕ} (hd : 0 < d) (y : F) :
    (Nat.card {x : F // x ^ d = y} : ℂ) =
      1 + ∑ χ ∈ MulChar.nontrivialTorsionFinset F ℂ d, χ y := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rcases eq_or_ne y 0 with rfl | hy
  · rw [Nat.card_eq_one_iff_exists.mpr ⟨⟨0, zero_pow hd.ne'⟩,
      fun ⟨_, hx⟩ ↦ Subtype.ext (eq_zero_of_pow_eq_zero hx)⟩, Nat.cast_one,
      Finset.sum_eq_zero fun χ _ ↦ MulChar.map_zero χ, add_zero]
  · let yu : Fˣ := Units.mk0 y hy
    rw [Nat.card_congr (α := {x : F // x ^ d = y}) (β := {u : Fˣ // u ^ d = yu})
      { toFun := fun ⟨x, hx⟩ ↦ ⟨Units.mk0 x (fun h0 ↦ hy (by rw [← hx, h0, zero_pow hd.ne'])),
          Units.ext (by simpa [yu] using hx)⟩
        invFun := fun ⟨u, hu⟩ ↦ ⟨u.val, by simpa [yu] using congrArg Units.val hu⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext (Units.ext rfl) }]
    have hexp_ne : Monoid.exponent Fˣ ≠ 0 := Monoid.exponent_ne_zero_of_finite
    have _ : NeZero (Monoid.exponent Fˣ) := ⟨hexp_ne⟩
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Fˣ) :=
      ⟨⟨_, Complex.isPrimitiveRoot_exp _ hexp_ne⟩, inferInstance⟩
    have hind : ∀ u : Fˣ, ∑ φ : Fˣ →* ℂˣ, (((φ (u ^ d))⁻¹ : ℂˣ) : ℂ) * ((φ yu : ℂˣ) : ℂ) =
        if u ^ d = yu then (Nat.card Fˣ : ℂ) else 0 := fun u ↦ by
      simpa [eq_comm] using CommGroup.sum_inv_mul_monoidHom_apply_eq_ite (M := ℂ) (u ^ d) yu
    have hsum_rhs : (∑ u : Fˣ, ∑ φ : Fˣ →* ℂˣ, (((φ (u ^ d))⁻¹ : ℂˣ) : ℂ) * ((φ yu : ℂˣ) : ℂ)) =
        (1 + ∑ χ ∈ MulChar.nontrivialTorsionFinset F ℂ d, χ y) * (Nat.card Fˣ : ℂ) := by
      let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite _
      rw [Finset.sum_comm, ← MulChar.mulEquivToUnitHom.toEquiv.sum_comp]
      have hχ_sum : ∀ χ : MulChar F ℂ,
          (∑ u : Fˣ, (((MulChar.mulEquivToUnitHom.toEquiv χ (u ^ d))⁻¹ : ℂˣ) : ℂ) *
            ((MulChar.mulEquivToUnitHom.toEquiv χ yu : ℂˣ) : ℂ)) =
            if χ ^ d = 1 then χ y * (Nat.card Fˣ : ℂ) else 0 := fun χ ↦ by
        simp_rw [show ∀ u : Fˣ, (((MulChar.mulEquivToUnitHom.toEquiv χ (u ^ d))⁻¹ : ℂˣ) : ℂ) *
            ((MulChar.mulEquivToUnitHom.toEquiv χ yu : ℂˣ) : ℂ) = χ y * (χ⁻¹ ^ d) (u : F) from
          fun u ↦ by
            simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv,
              MulChar.mulEquivToUnitHom_apply, Units.val_inv_eq_inv_val, MulChar.coe_equivToUnitHom,
              Units.val_pow_eq_pow_val, map_pow, ← inv_pow, MulChar.pow_apply_coe,
              MulChar.inv_apply_eq_inv', yu, Units.val_mk0, mul_comm], ← Finset.mul_sum]
        split_ifs with hχd
        · rw [show χ⁻¹ ^ d = 1 by rw [inv_pow, hχd, inv_one]]; simp [Nat.card_eq_fintype_card]
        · rw [sum_units_mulChar_eq_zero (by rwa [inv_pow, inv_ne_one]), mul_zero]
      simp_rw [hχ_sum]; rw [← Finset.sum_filter, ← Finset.sum_mul]; congr 1
      rw [← Finset.add_sum_erase _ _ (show (1 : MulChar F ℂ) ∈
        Finset.univ.filter (fun χ : MulChar F ℂ ↦ χ ^ d = 1) by simp), MulChar.one_apply hy.isUnit]
      congr 1; exact Finset.sum_congr (by ext; simp [and_comm]) fun _ _ ↦ rfl
    have heq := (Finset.sum_congr rfl fun u _ ↦ hind u).symm.trans hsum_rhs
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype,
      ← Nat.card_eq_fintype_card] at heq
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Nat.card_pos.ne') heq

end PowerFiber

section WeilHelpers

private theorem prod_mulChar_apply_of_ne_zero {F ι : Type*} [Field F] (s : Finset ι)
    (χ : ι → MulChar F ℂ) {x : F} (hx : x ≠ 0) : (∏ i ∈ s, χ i) x = ∏ i ∈ s, χ i x := by
  classical induction s using Finset.induction with
  | empty => exact MulChar.one_apply hx.isUnit
  | insert _ _ his ih => rw [Finset.prod_insert his, Finset.prod_insert his, MulChar.mul_apply, ih]

private theorem addChar_map_sum {ι R M : Type*} [AddCommMonoid R] [CommMonoid M]
    (ψ : AddChar R M) (s : Finset ι) (f : ι → R) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical induction s using Finset.induction with
  | empty => simp
  | insert _ _ his ih => rw [Finset.sum_insert his, Finset.prod_insert his, ψ.map_add_eq_mul, ih]

end WeilHelpers

section WeilBounds

private theorem norm_mulChar_apply_of_ne_zero {F : Type*} [Field F] [Finite F] (χ : MulChar F ℂ)
    {x : F} (hx : x ≠ 0) : ‖χ x‖ = 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have h1 : (χ ^ Fintype.card Fˣ) ((Units.mk0 x hx : Fˣ) : F) = 1 := by
    rw [χ.pow_card_eq_one, MulChar.one_apply_coe]
  rw [MulChar.pow_apply_coe] at h1
  exact Complex.norm_eq_one_of_pow_eq_one h1 Fintype.card_ne_zero

private theorem exists_nontrivial_addChar_complex {F : Type*} [Field F] [Finite F] :
    ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  let p := ringChar F; have hp : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hζ_prim := Complex.isPrimitiveRoot_exp p hp.out.ne_zero
  let ψ := (AddChar.zmodChar p hζ_prim.pow_eq_one).compAddMonoidHom
    (Algebra.trace (ZMod p) F).toAddMonoidHom
  have hψ_prim_zmod := AddChar.zmodChar_primitive_of_primitive_root p hζ_prim
  obtain ⟨x, hx⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero : (1 : F) ≠ 0)
  rw [one_mul] at hx
  exact ⟨ψ, AddChar.ne_one_iff.mpr ⟨x, fun h1 ↦
    hx ((hψ_prim_zmod.zmod_char_eq_one_iff p (Algebra.trace (ZMod p) F x)).mp h1)⟩⟩

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

private theorem norm_prod_mulChar_gaussSum {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {χ : Fin m → MulChar F ℂ} (hχ : ∀ j, χ j ≠ 1) (c : Fin m → F) (hc : ∀ j, c j ≠ 0) :
    ‖∏ j : Fin m, χ j (c j) * gaussSum (χ j) ψ‖ = Real.sqrt (Fintype.card F) ^ m := by
  rw [norm_prod, Finset.prod_congr rfl fun j _ ↦ show
      ‖χ j (c j) * gaussSum (χ j) ψ‖ = Real.sqrt (Fintype.card F) by
    rw [norm_mul, norm_mulChar_apply_of_ne_zero (χ j) (hc j), one_mul,
      TauCeti.norm_gaussSum (hχ j) hψ], Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem norm_sum_prod_mulChar_gaussSum_le {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (S : Finset (Fin m → MulChar F ℂ)) (hS : ∀ χ ∈ S, ∀ j, χ j ≠ 1)
    (c : Fin m → F) (hc : ∀ j, c j ≠ 0) :
    ‖∑ χ ∈ S, ∏ j : Fin m, χ j (c j) * gaussSum (χ j) ψ‖ ≤
      S.card * Real.sqrt (Fintype.card F) ^ m :=
  (norm_sum_le _ _).trans <| le_of_eq <| by
    rw [Finset.sum_congr rfl fun χ hχ ↦ norm_prod_mulChar_gaussSum hψ (hS χ hχ) c hc,
      Finset.sum_const, nsmul_eq_mul]

private theorem sqrt_pow_div_card_eq_rpow (m : ℕ) :
    (1 / (Fintype.card F : ℝ)) * Real.sqrt (Fintype.card F) ^ m =
      (Fintype.card F : ℝ) ^ (((m : ℝ) - 2) / 2) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, one_div,
    ← Real.rpow_neg_one, ← Real.rpow_add hq]; congr 1; ring

private theorem sqrt_pow_div_sqrt_eq_rpow (m : ℕ) :
    (1 / Real.sqrt (Fintype.card F)) * Real.sqrt (Fintype.card F) ^ m =
      (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  have hq : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le, one_div,
    ← Real.rpow_neg hq.le, ← Real.rpow_add hq]; congr 1; ring

private theorem affineDiagonalCount_eq_main_add_sum_diagonalTuple [DecidableEq F] (hm : 0 < m)
    (a : Fin m → Fˣ) {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {ψ : AddChar F ℂ}
    (hψ : ψ.IsPrimitive) (b : F) :
    (affineDiagonalCount a d b : ℂ) = (Fintype.card F : ℂ) ^ (m - 1) +
      ∑ χ ∈ MulChar.diagonalTupleFinset F d, (1 / (Fintype.card F : ℂ)) *
        (∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ) *
          ∑ t ∈ Finset.univ.erase (0 : F), (∏ j : Fin m, χ j)⁻¹ t * ψ (-t * b) := by
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : (affineDiagonalCount a d b : ℂ) = (1 / (Fintype.card F : ℂ)) *
      ∑ t : F, ψ (-t * b) * ∏ j : Fin m, ∑ x : F, ψ (t * ((a j : F) * x ^ d j)) := by
    rw [affineDiagonalCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter,
      Nat.cast_sum]
    have hind : ∀ x : Fin m → F, ((if ∑ j, (a j : F) * x j ^ d j = b then 1 else 0 : ℕ) : ℂ) =
        (1 / (Fintype.card F : ℂ)) *
          ∑ t : F, ψ (-t * b) * ∏ j : Fin m, ψ (t * ((a j : F) * x j ^ d j)) := fun x ↦ by
      have hsum_t : ∑ t : F, ψ (t * ((∑ j, (a j : F) * x j ^ d j) - b)) =
          if ∑ j, (a j : F) * x j ^ d j = b then (Fintype.card F : ℂ) else 0 := by
        split_ifs with hx
        · simp [hx]
        · simpa [AddChar.mulShift_apply, mul_comm] using
            AddChar.sum_eq_zero_of_ne_one (hψ (sub_ne_zero.mpr hx))
      rw [← Finset.sum_congr rfl fun t _ ↦ show ψ (t * ((∑ j, (a j : F) * x j ^ d j) - b)) =
          ψ (-t * b) * ∏ j : Fin m, ψ (t * ((a j : F) * x j ^ d j)) by
        rw [mul_sub, sub_eq_neg_add, neg_mul_eq_neg_mul, ψ.map_add_eq_mul, Finset.mul_sum,
          addChar_map_sum], hsum_t]; split_ifs <;> simp [hq_ne]
    simp_rw [hind, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum, Fintype.prod_sum]
  rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), mul_add, show
    (1 / (Fintype.card F : ℂ)) *
      (ψ (-0 * b) * ∏ j : Fin m, ∑ x : F, ψ (0 * ((a j : F) * x ^ d j))) =
      (Fintype.card F : ℂ) ^ (m - 1) by
    simp only [neg_zero, zero_mul, ψ.map_zero_eq_one, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one, Finset.prod_const, Fintype.card_fin]
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
    field_simp]; congr 1
  have hcoord : ∀ {t : F} (ht : t ≠ 0) (j : Fin m), ∑ x : F, ψ (t * ((a j : F) * x ^ d j)) =
      ∑ χ ∈ MulChar.nontrivialTorsionFinset F ℂ (d j),
        (χ (a j : F))⁻¹ * (χ⁻¹ t * gaussSum χ ψ) := fun {t} ht j ↦ by
    rw [show ∑ x : F, ψ (t * ((a j : F) * x ^ d j)) =
        ∑ y : F, (Nat.card {x : F // x ^ d j = ((a j)⁻¹ : Fˣ) * y} : ℂ) * ψ (t * y) by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : F ↦ (a j : F) * x ^ d j)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_congr rfl (fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]),
        Finset.sum_const, nsmul_eq_mul]
      congr 1; norm_cast; rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ by rw [← h, Units.val_inv_eq_inv_val, inv_mul_cancel_left₀ (a j).ne_zero],
        fun h ↦ by rw [h, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ (a j).ne_zero]⟩]
    simp_rw [natCard_pow_eq_sum_nontrivialTorsionFinset (hd j), add_mul, Finset.sum_add_distrib,
      one_mul]
    rw [show ∑ y : F, ψ (t * y) = 0 by
      simpa [AddChar.mulShift_apply] using AddChar.sum_eq_zero_of_ne_one (hψ ht), zero_add]
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun χ _ ↦ ?_
    simp_rw [show ∀ y : F, χ (((a j)⁻¹ : Fˣ) * y) * ψ (t * y) =
        (χ (a j : F))⁻¹ * (χ y * ψ (t * y)) from fun y ↦ by
      rw [map_mul, Units.val_inv_eq_inv_val, ← MulChar.inv_apply', MulChar.inv_apply_eq_inv',
        mul_assoc], ← Finset.mul_sum]
    congr 1; simpa [gaussSum, AddChar.mulShift_apply] using
      gaussSum_mulShift_eq χ ψ (Units.mk0 t ht)
  have hterm : ∀ t ∈ Finset.univ.erase (0 : F),
      ψ (-t * b) * (∏ j : Fin m, ∑ x : F, ψ (t * ((a j : F) * x ^ d j))) =
        ∑ χ ∈ MulChar.diagonalTupleFinset F d,
          (∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ) *
            ((∏ j : Fin m, χ j)⁻¹ t * ψ (-t * b)) := fun t ht ↦ by
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
    simp_rw [hcoord ht0]
    rw [MulChar.diagonalTupleFinset_def, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [show (∏ j : Fin m, (χ j (a j : F))⁻¹ * ((χ j)⁻¹ t * gaussSum (χ j) ψ)) =
        (∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ) * ∏ j : Fin m, (χ j)⁻¹ t by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun _ _ ↦ by ring,
      show (∏ j : Fin m, (χ j)⁻¹ t) = (∏ j : Fin m, χ j)⁻¹ t by
        simp_rw [MulChar.inv_apply']
        exact (prod_mulChar_apply_of_ne_zero Finset.univ χ (inv_ne_zero ht0)).symm]; ring
  rw [Finset.sum_congr rfl hterm, Finset.mul_sum]
  simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
  simp_rw [← mul_assoc]

/-- **Weil's Exact Gauss-Sum Formula for Homogeneous Affine Diagonal Hypersurfaces ($b = 0$).** -/
theorem affineDiagonalCount_zero_eq (hm : 0 < m) (a : Fin m → Fˣ) {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (affineDiagonalCount a d 0 : ℂ) =
      (Fintype.card F : ℂ) ^ (m - 1) + (((Fintype.card F : ℂ) - 1) / (Fintype.card F : ℂ)) *
        ∑ χ ∈ MulChar.balancedDiagonalTupleFinset F d,
          ∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ := by
  classical
  rw [affineDiagonalCount_eq_main_add_sum_diagonalTuple hm a hd
    (AddChar.IsPrimitive.of_ne_one hψ) 0]; congr 1
  have hunit_sum : ∀ χ : Fin m → MulChar F ℂ,
      (∑ t ∈ Finset.univ.erase (0 : F), (∏ j : Fin m, χ j)⁻¹ t * ψ (-t * 0)) =
        if ∏ j : Fin m, χ j = 1 then ((Fintype.card F : ℂ) - 1) else 0 := fun χ ↦ by
    simp only [mul_zero, ψ.map_zero_eq_one, mul_one]
    split_ifs with hbal
    · rw [hbal, inv_one, Finset.sum_congr rfl
        (fun t ht ↦ MulChar.one_apply (Finset.mem_erase.mp ht).1.isUnit),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        nsmul_eq_mul, mul_one, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
    · have htot := MulChar.sum_eq_zero_of_ne_one (inv_ne_one.mpr hbal)
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), MulChar.map_zero, zero_add] at htot
  simp_rw [hunit_sum]
  rw [MulChar.balancedDiagonalTupleFinset_def, Finset.sum_filter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

/-- **Weil's Archimedean Error Bound for Homogeneous Affine Diagonal Hypersurfaces ($b = 0$).** -/
theorem abs_affineDiagonalCount_zero_sub_le (hm : 0 < m) (a : Fin m → Fˣ) {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) :
    |(affineDiagonalCount a d 0 : ℝ) - (Fintype.card F : ℝ) ^ (m - 1)| ≤
      ((Fintype.card F : ℝ) - 1) * (MulChar.balancedDiagonalTupleFinset F d).card *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 2) / 2) := by
  classical
  obtain ⟨ψ, hψ_ne⟩ := exists_nontrivial_addChar_complex (F := F)
  have hψ_prim := AddChar.IsPrimitive.of_ne_one hψ_ne
  have hnorm_eq := congrArg norm (show
      (((affineDiagonalCount a d 0 : ℝ) - (Fintype.card F : ℝ) ^ (m - 1) : ℝ) : ℂ) =
        (((Fintype.card F : ℂ) - 1) / (Fintype.card F : ℂ)) *
          ∑ χ ∈ MulChar.balancedDiagonalTupleFinset F d,
            ∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ by
    push_cast; linear_combination affineDiagonalCount_zero_eq hm a hd hψ_ne)
  have hq_gt_one : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_div, Complex.norm_natCast,
    show ‖(Fintype.card F : ℂ) - 1‖ = (Fintype.card F : ℝ) - 1 by
      rw [show (Fintype.card F : ℂ) - 1 = (((Fintype.card F : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]] at hnorm_eq
  have hsum_le : ‖∑ χ ∈ MulChar.balancedDiagonalTupleFinset F d,
      ∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ‖ ≤
      (MulChar.balancedDiagonalTupleFinset F d).card * Real.sqrt (Fintype.card F) ^ m := by
    simp_rw [← MulChar.inv_apply_eq_inv', MulChar.inv_apply']
    exact norm_sum_prod_mulChar_gaussSum_le hψ_prim _
      (fun _ hχ j ↦ ((MulChar.mem_balancedDiagonalTupleFinset_iff.mp hχ).1 j).2)
      (fun j ↦ (a j : F)⁻¹) (fun j ↦ inv_ne_zero (a j).ne_zero)
  rw [hnorm_eq, ← sqrt_pow_div_card_eq_rpow]
  exact (mul_le_mul_of_nonneg_left hsum_le (div_nonneg (by linarith) (by linarith))).trans_eq
    (by ring)

/-- **Weil's Exact Gauss-Sum Formula for Inhomogeneous Affine Diagonal Hypersurfaces
($b \in F^\times$).** -/
theorem affineDiagonalCount_ne_zero_eq [DecidableEq (MulChar F ℂ)] (hm : 0 < m) (a : Fin m → Fˣ)
    {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {b : F} (hb : b ≠ 0) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (affineDiagonalCount a d b : ℂ) =
      (Fintype.card F : ℂ) ^ (m - 1) - (1 / (Fintype.card F : ℂ)) *
        (∑ χ ∈ MulChar.balancedDiagonalTupleFinset F d,
          ∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ) +
      ∑ χ ∈ MulChar.diagonalTupleFinset F d \ MulChar.balancedDiagonalTupleFinset F d,
        (1 / gaussSum (∏ j : Fin m, χ j) ψ) *
          ∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ := by
  classical
  have hψ_prim := AddChar.IsPrimitive.of_ne_one hψ
  have hq_ne : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [affineDiagonalCount_eq_main_add_sum_diagonalTuple hm a hd hψ_prim b]
  have hunit_sum : ∀ χ : Fin m → MulChar F ℂ,
      (1 / (Fintype.card F : ℂ)) * (∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ) *
        (∑ t ∈ Finset.univ.erase (0 : F), (∏ j : Fin m, χ j)⁻¹ t * ψ (-t * b)) =
      if ∏ j : Fin m, χ j = 1 then
        -(1 / (Fintype.card F : ℂ)) * (∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ)
      else (1 / gaussSum (∏ j : Fin m, χ j) ψ) *
        (∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ) := fun χ ↦ by
    let χ_tot := ∏ j : Fin m, χ j
    rw [show (∑ t ∈ Finset.univ.erase (0 : F), χ_tot⁻¹ t * ψ (-t * b)) =
        χ_tot b * ∑ u ∈ Finset.univ.erase (0 : F), χ_tot⁻¹ (-u) * ψ u by
      rw [Finset.mul_sum]
      refine Finset.sum_bij' (fun t _ ↦ -t * b) (fun u _ ↦ -u * b⁻¹)
        (fun _ ht ↦ Finset.mem_erase.mpr
          ⟨mul_ne_zero (neg_ne_zero.mpr (Finset.mem_erase.mp ht).1) hb, Finset.mem_univ _⟩)
        (fun _ hu ↦ Finset.mem_erase.mpr
          ⟨mul_ne_zero (neg_ne_zero.mpr (Finset.mem_erase.mp hu).1) (inv_ne_zero hb),
            Finset.mem_univ _⟩)
        (fun _ _ ↦ by field_simp) (fun _ _ ↦ by field_simp) (fun t _ ↦ ?_)
      rw [show -(-t * b) = t * b by ring, ← mul_assoc, show χ_tot b * χ_tot⁻¹ (t * b) = χ_tot⁻¹ t by
        rw [map_mul, ← mul_assoc, mul_comm (χ_tot b), mul_assoc, ← MulChar.mul_apply,
          mul_inv_cancel, MulChar.one_apply hb.isUnit, mul_one]]]
    have hfactor_b : χ_tot b * (∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ) =
        ∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ := by
      rw [show χ_tot b = ∏ j : Fin m, χ j b from prod_mulChar_apply_of_ne_zero Finset.univ χ hb,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by
        rw [map_mul, ← MulChar.inv_apply', MulChar.inv_apply_eq_inv']; ring
    split_ifs with hbal
    · rw [show ∑ u ∈ Finset.univ.erase (0 : F), χ_tot⁻¹ (-u) * ψ u = -1 by
        rw [show χ_tot = 1 from hbal, inv_one, Finset.sum_congr rfl fun _ hu ↦ by
          rw [MulChar.one_apply (neg_ne_zero.mpr (Finset.mem_erase.mp hu).1).isUnit, one_mul]]
        have htot := AddChar.sum_eq_zero_of_ne_one hψ
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), ψ.map_zero_eq_one] at htot
        linear_combination htot]
      linear_combination -(1 / (Fintype.card F : ℂ)) * hfactor_b
    · have hgs_ne : gaussSum χ_tot ψ ≠ 0 := gaussSum_ne_zero_of_nontrivial hq_ne hbal hψ_prim
      have hratio : (1 / (Fintype.card F : ℂ)) * (χ_tot (-1) * gaussSum χ_tot⁻¹ ψ) =
          1 / gaussSum χ_tot ψ := mul_right_cancel₀ hgs_ne <| by
        rw [mul_assoc, show χ_tot (-1) * gaussSum χ_tot⁻¹ ψ = gaussSum χ_tot⁻¹ ψ⁻¹ by
          rw [← mul_gaussSum_inv_eq_gaussSum χ_tot⁻¹ ψ, ← mul_assoc, ← MulChar.mul_apply,
            mul_inv_cancel, MulChar.one_apply isUnit_neg_one, one_mul],
          mul_comm (gaussSum χ_tot⁻¹ ψ⁻¹), gaussSum_mul_gaussSum_eq_card hbal hψ_prim,
          one_div_mul_cancel hq_ne, one_div_mul_cancel hgs_ne]
      rw [show ∑ u ∈ Finset.univ.erase (0 : F), χ_tot⁻¹ (-u) * ψ u =
          χ_tot (-1) * gaussSum χ_tot⁻¹ ψ by
        rw [gaussSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F)), MulChar.map_zero,
          zero_mul, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [show χ_tot (-1) = χ_tot⁻¹ (-1) by rw [MulChar.inv_apply', inv_neg, inv_one],
          show -u = (-1 : F) * u by ring, map_mul, mul_assoc],
        show (1 / (Fintype.card F : ℂ)) *
          (∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ) *
          (χ_tot b * (χ_tot (-1) * gaussSum χ_tot⁻¹ ψ)) =
        ((1 / (Fintype.card F : ℂ)) * (χ_tot (-1) * gaussSum χ_tot⁻¹ ψ)) *
          (χ_tot b * ∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ) by ring, hratio, hfactor_b]
  rw [← Finset.sum_sdiff (show MulChar.balancedDiagonalTupleFinset F d ⊆
    MulChar.diagonalTupleFinset F d by
      rw [MulChar.balancedDiagonalTupleFinset_def]; exact Finset.filter_subset _ _),
    Finset.sum_congr rfl fun χ hχ ↦ (hunit_sum χ).trans
      (ite_eq_left (MulChar.mem_balancedDiagonalTupleFinset_iff.mp hχ).2), ← Finset.mul_sum,
    Finset.sum_congr rfl fun χ hχ ↦ (hunit_sum χ).trans (ite_eq_right fun h1 ↦
      (Finset.mem_sdiff.mp hχ).2 (MulChar.mem_balancedDiagonalTupleFinset_iff.mpr
        ⟨MulChar.mem_diagonalTupleFinset_iff.mp (Finset.mem_sdiff.mp hχ).1, h1⟩))]; ring

/-- **Weil's Refined Archimedean Bound for Inhomogeneous Affine Diagonal Hypersurfaces
($b \in F^\times$).** -/
theorem abs_affineDiagonalCount_ne_zero_sub_le_refined [DecidableEq (MulChar F ℂ)] (hm : 0 < m)
    (a : Fin m → Fˣ) {d : Fin m → ℕ} (hd : ∀ j, 0 < d j) {b : F} (hb : b ≠ 0) :
    |(affineDiagonalCount a d b : ℝ) - (Fintype.card F : ℝ) ^ (m - 1)| ≤
      (MulChar.balancedDiagonalTupleFinset F d).card *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 2) / 2) +
      (MulChar.diagonalTupleFinset F d \ MulChar.balancedDiagonalTupleFinset F d).card *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  obtain ⟨ψ, hψ_ne⟩ := exists_nontrivial_addChar_complex (F := F)
  have hψ_prim := AddChar.IsPrimitive.of_ne_one hψ_ne
  have hnorm_eq := congrArg norm (show
      (((affineDiagonalCount a d b : ℝ) - (Fintype.card F : ℝ) ^ (m - 1) : ℝ) : ℂ) =
        -(1 / (Fintype.card F : ℂ)) *
          (∑ χ ∈ MulChar.balancedDiagonalTupleFinset F d,
            ∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ) +
        ∑ χ ∈ MulChar.diagonalTupleFinset F d \ MulChar.balancedDiagonalTupleFinset F d,
          (1 / gaussSum (∏ j : Fin m, χ j) ψ) *
            ∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ by
    push_cast; linear_combination affineDiagonalCount_ne_zero_eq hm a hd hb hψ_ne)
  rw [Complex.norm_real, Real.norm_eq_abs] at hnorm_eq; rw [hnorm_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_natCast, ← sqrt_pow_div_card_eq_rpow]
    exact (mul_le_mul_of_nonneg_left
      (norm_sum_prod_mulChar_gaussSum_le hψ_prim (MulChar.balancedDiagonalTupleFinset F d)
        (fun _ hχ j ↦ ((MulChar.mem_balancedDiagonalTupleFinset_iff.mp hχ).1 j).2)
        (fun j ↦ b * (a j : F)⁻¹) (fun j ↦ mul_ne_zero hb (inv_ne_zero (a j).ne_zero)))
      (by positivity)).trans_eq (by ring)
  · refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun χ hχ ↦ show ‖(1 / gaussSum (∏ j : Fin m, χ j) ψ) *
        ∏ j : Fin m, χ j (b * (a j : F)⁻¹) * gaussSum (χ j) ψ‖ =
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) by
      have hmem := Finset.mem_sdiff.mp hχ
      have hnot_bal : ∏ j : Fin m, χ j ≠ 1 := fun h1 ↦
        hmem.2 (MulChar.mem_balancedDiagonalTupleFinset_iff.mpr
          ⟨MulChar.mem_diagonalTupleFinset_iff.mp hmem.1, h1⟩)
      rw [norm_mul, norm_div, norm_one, TauCeti.norm_gaussSum hnot_bal hψ_prim,
        norm_prod_mulChar_gaussSum hψ_prim
          (fun j ↦ (MulChar.mem_diagonalTupleFinset_iff.mp hmem.1 j).2)
          (fun j ↦ b * (a j : F)⁻¹) (fun j ↦ mul_ne_zero hb (inv_ne_zero (a j).ne_zero)),
        sqrt_pow_div_sqrt_eq_rpow], Finset.sum_const, nsmul_eq_mul]

/-- **Weil's Product Archimedean Bound for Inhomogeneous Affine Diagonal Hypersurfaces
($b \in F^\times$).** -/
theorem abs_affineDiagonalCount_ne_zero_sub_le (hm : 0 < m) (a : Fin m → Fˣ) {d : Fin m → ℕ}
    (hd : ∀ j, 0 < d j) {b : F} (hb : b ≠ 0) :
    |(affineDiagonalCount a d b : ℝ) - (Fintype.card F : ℝ) ^ (m - 1)| ≤
      (∏ j : Fin m, ((Nat.gcd (d j) (Fintype.card F - 1) - 1 : ℕ) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) := by
  classical
  have href := abs_affineDiagonalCount_ne_zero_sub_le_refined hm a hd hb
  have hrpow_le : (Fintype.card F : ℝ) ^ (((m : ℝ) - 2) / 2) ≤
      (Fintype.card F : ℝ) ^ (((m : ℝ) - 1) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Fintype.card_pos (α := F)) (by linarith)
  have hsub : MulChar.balancedDiagonalTupleFinset F d ⊆ MulChar.diagonalTupleFinset F d := by
    rw [MulChar.balancedDiagonalTupleFinset_def]; exact Finset.filter_subset _ _
  have hcard_sum : ((MulChar.balancedDiagonalTupleFinset F d).card : ℝ) +
      ((MulChar.diagonalTupleFinset F d \ MulChar.balancedDiagonalTupleFinset F d).card : ℝ) =
      ((MulChar.diagonalTupleFinset F d).card : ℝ) := by
    exact_mod_cast (add_comm _ _).trans (Finset.card_sdiff_add_card_eq_card hsub)
  have hcard_prod : ((MulChar.diagonalTupleFinset F d).card : ℝ) =
      ∏ j : Fin m, ((Nat.gcd (d j) (Fintype.card F - 1) - 1 : ℕ) : ℝ) := by
    rw [MulChar.diagonalTupleFinset_def, Fintype.card_piFinset]; push_cast
    exact Finset.prod_congr rfl fun j _ ↦ by rw [MulChar.card_nontrivialTorsionFinset F (hd j)]
  exact (href.trans (add_le_add_left (mul_le_mul_of_nonneg_left hrpow_le (Nat.cast_nonneg _))
    _)).trans_eq (by rw [← add_mul, hcard_sum, hcard_prod])

end WeilBounds

section ProjectiveWeilBounds

private theorem one_le_affineDiagonalCount_zero {F : Type*} [Field F] [Finite F] {m : ℕ}
    (a : Fin m → Fˣ) {d₀ : ℕ} (hd₀ : 0 < d₀) :
    1 ≤ affineDiagonalCount a (fun _ ↦ d₀) 0 := by
  rw [affineDiagonalCount_def]
  have : Nonempty {x : Fin m → F // ∑ j : Fin m, (a j : F) * x j ^ d₀ = 0} :=
    ⟨⟨0, by simp [zero_pow hd₀.ne']⟩⟩
  exact Nat.card_pos

variable {F : Type*} [Field F] [Fintype F] {m : ℕ}

/-- Punctured affine-cone relation: $(q - 1) N_{\mathrm{proj}}(a, d_0) =
N_{\mathrm{aff}}(a, (d_0, \dots, d_0), 0) - 1$. -/
theorem card_sub_one_mul_projDiagonalCount (a : Fin m → Fˣ) {d₀ : ℕ} (hd₀ : 0 < d₀) :
    (Fintype.card F - 1) * projDiagonalCount a d₀ =
      affineDiagonalCount a (fun _ ↦ d₀) 0 - 1 := by
  classical
  let _ : Fintype (Projectivization F (Fin m → F)) := Fintype.ofFinite _
  let P := Finset.univ.filter fun p : Projectivization F (Fin m → F) ↦
    ∑ j : Fin m, (a j : F) * p.rep j ^ d₀ = 0
  let Z := (Finset.univ.filter fun x : Fin m → F ↦
    ∑ j : Fin m, (a j : F) * x j ^ d₀ = 0).erase 0
  rw [affineDiagonalCount_def, projDiagonalCount_def, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    ← Finset.card_erase_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_univ (0 : Fin m → F), by simp [zero_pow hd₀.ne']⟩),
    mul_comm, ← Fintype.card_units (α := F), ← Finset.card_univ (α := Fˣ)]
  change P.card * (Finset.univ : Finset Fˣ).card = Z.card
  rw [show Z = P.biUnion (fun p ↦ Finset.univ.image fun c : Fˣ ↦ c • p.rep) by
    ext x; simp only [Z, P, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_image]
    refine ⟨fun ⟨hx0, hsum⟩ ↦ ?_, fun ⟨p, hp, c, hc⟩ ↦ ?_⟩
    · obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F x hx0
      exact ⟨Projectivization.mk F x hx0, (sum_mul_rep_pow_mk_eq_zero_iff a d₀ hx0).mpr hsum,
        u⁻¹, by rw [← hu, inv_smul_smul]⟩
    · subst hc; refine ⟨smul_ne_zero c.ne_zero p.rep_ne_zero, ?_⟩
      rw [show ∑ j : Fin m, (a j : F) * (c • p.rep) j ^ d₀ =
          (c : F) ^ d₀ * ∑ j : Fin m, (a j : F) * p.rep j ^ d₀ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [Pi.smul_apply, Units.smul_def]; ring, hp, mul_zero], Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun p _ ↦ Finset.card_image_of_injective _ fun _ _ hc ↦ by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp p.rep_ne_zero
      exact Units.ext (mul_right_cancel₀ hj₀ (congr_fun hc j₀)), Finset.sum_const, smul_eq_mul]
  · intro p₁ _ p₂ _ hpne; refine Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hpne ?_
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hx₁
    obtain ⟨c₂, -, heq⟩ := Finset.mem_image.mp hx₂
    rw [← p₁.mk_rep, ← p₂.mk_rep, Projectivization.mk_eq_mk_iff]
    exact ⟨c₁⁻¹ * c₂, by rw [mul_smul, heq, inv_smul_smul]⟩

/-- **Weil's Exact Gauss-Sum Formula for Homogeneous Projective Diagonal Hypersurfaces.** -/
theorem projDiagonalCount_eq (hm : 2 ≤ m) (a : Fin m → Fˣ) {d₀ : ℕ} (hd₀ : 0 < d₀)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    (projDiagonalCount a d₀ : ℂ) =
      (∑ i ∈ Finset.range (m - 1), (Fintype.card F : ℂ) ^ i) + (1 / (Fintype.card F : ℂ)) *
        ∑ χ ∈ MulChar.balancedDiagonalTupleFinset F (fun _ : Fin m ↦ d₀),
          ∏ j : Fin m, (χ j (a j : F))⁻¹ * gaussSum (χ j) ψ := by
  have hq_gt : 1 < Fintype.card F := Fintype.one_lt_card
  apply mul_left_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast hq_gt.ne' : (Fintype.card F : ℂ) ≠ 1))
  have hcone_c := congrArg (Nat.cast : ℕ → ℂ) (card_sub_one_mul_projDiagonalCount a hd₀)
  rw [Nat.cast_mul, Nat.cast_sub hq_gt.le, Nat.cast_sub (one_le_affineDiagonalCount_zero a hd₀),
    Nat.cast_one] at hcone_c
  rw [hcone_c, affineDiagonalCount_zero_eq (by omega) a (fun _ ↦ hd₀) hψ, mul_add,
    show ((Fintype.card F : ℂ) - 1) * (∑ i ∈ Finset.range (m - 1), (Fintype.card F : ℂ) ^ i) =
      (Fintype.card F : ℂ) ^ (m - 1) - 1 by rw [mul_comm, geom_sum_mul]]; ring

/-- **Weil's Riemann-Hypothesis Bound for Projective Diagonal Hypersurfaces.** -/
theorem abs_projDiagonalCount_sub_geom_sum_le (hm : 2 ≤ m) (a : Fin m → Fˣ) {d₀ : ℕ}
    (hd₀ : 0 < d₀) :
    |(projDiagonalCount a d₀ : ℝ) - ∑ i ∈ Finset.range (m - 1), (Fintype.card F : ℝ) ^ i| ≤
      (Nat.balancedZeroSumCount (Nat.gcd d₀ (Fintype.card F - 1)) m : ℝ) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 2) / 2) := by
  have hq_gt : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card (α := F)
  have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have hcone_r := congrArg (Nat.cast : ℕ → ℝ) (card_sub_one_mul_projDiagonalCount a hd₀)
  rw [Nat.cast_mul, Nat.cast_sub Fintype.one_lt_card.le,
    Nat.cast_sub (one_le_affineDiagonalCount_zero a hd₀), Nat.cast_one] at hcone_r
  have hdiff : ((Fintype.card F : ℝ) - 1) *
      |(projDiagonalCount a d₀ : ℝ) - ∑ i ∈ Finset.range (m - 1), (Fintype.card F : ℝ) ^ i| =
      |(affineDiagonalCount a (fun _ ↦ d₀) 0 : ℝ) - (Fintype.card F : ℝ) ^ (m - 1)| := by
    rw [← abs_of_pos hq1_pos, ← abs_mul, mul_sub, hcone_r,
      show ((Fintype.card F : ℝ) - 1) * (∑ i ∈ Finset.range (m - 1), (Fintype.card F : ℝ) ^ i) =
        (Fintype.card F : ℝ) ^ (m - 1) - 1 by rw [mul_comm, geom_sum_mul]]; ring_nf
  have haff := abs_affineDiagonalCount_zero_sub_le (by omega) a (fun _ : Fin m ↦ hd₀)
  rw [MulChar.card_balancedDiagonalTupleFinset_const F hd₀, ← hdiff] at haff
  exact le_of_mul_le_mul_left (by linarith) hq1_pos

/-- Rational closed-form expression of Weil's Riemann-hypothesis bound in terms of
$g = \gcd(d_0, \lvert F \rvert - 1)$. -/
theorem abs_projDiagonalCount_sub_geom_sum_le_div (hm : 2 ≤ m) (a : Fin m → Fˣ) {d₀ : ℕ}
    (hd₀ : 0 < d₀) :
    |(projDiagonalCount a d₀ : ℝ) - ∑ i ∈ Finset.range (m - 1), (Fintype.card F : ℝ) ^ i| ≤
      ((((Nat.gcd d₀ (Fintype.card F - 1) : ℝ) - 1) ^ m +
        (-1 : ℝ) ^ m * ((Nat.gcd d₀ (Fintype.card F - 1) : ℝ) - 1)) /
        (Nat.gcd d₀ (Fintype.card F - 1) : ℝ)) *
        (Fintype.card F : ℝ) ^ (((m : ℝ) - 2) / 2) := by
  let g := Nat.gcd d₀ (Fintype.card F - 1)
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ hd₀
  have hclosed : (g : ℝ) * (Nat.balancedZeroSumCount g m : ℝ) =
      ((g : ℝ) - 1) ^ m + (-1 : ℝ) ^ m * ((g : ℝ) - 1) :=
    by exact_mod_cast Nat.mul_balancedZeroSumCount_int hg_pos (by omega : 1 ≤ m)
  have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast (by omega : g ≠ 0)
  rw [← show (Nat.balancedZeroSumCount g m : ℝ) =
      (((g : ℝ) - 1) ^ m + (-1 : ℝ) ^ m * ((g : ℝ) - 1)) / (g : ℝ) by
    rw [eq_div_iff hg_ne, mul_comm, hclosed]]
  exact abs_projDiagonalCount_sub_geom_sum_le hm a hd₀

/-- Coprime zero-error evaluation: if $\gcd(d_0, \lvert F \rvert - 1) = 1$,
$N_{\mathrm{proj}}(a, d_0) = \sum_{i=0}^{m-2} q^i$. -/
theorem projDiagonalCount_eq_geom_sum_of_coprime (hm : 2 ≤ m) (a : Fin m → Fˣ) {d₀ : ℕ}
    (hd₀ : 0 < d₀) (hcop : Nat.Coprime d₀ (Fintype.card F - 1)) :
    projDiagonalCount a d₀ = ∑ i ∈ Finset.range (m - 1), Fintype.card F ^ i := by
  have hbound := abs_projDiagonalCount_sub_geom_sum_le hm a hd₀
  rw [hcop.gcd_eq_one, Nat.balancedZeroSumCount_of_le_one le_rfl m,
    ite_eq_right (by omega : m ≠ 0), Nat.cast_zero, zero_mul, abs_nonpos_iff, sub_eq_zero] at hbound
  exact_mod_cast hbound

end ProjectiveWeilBounds
end FiniteField

namespace GaloisField
section FermatCubicF4

/-- `GaloisField 2 2` has cardinality $4$. -/
@[simp, grind =] theorem card_f4 : Fintype.card (GaloisField 2 2) = 4 := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 two_ne_zero]; norm_num

/-- For the Fermat cubic ($m = 3$, $d_0 = 3$) over $\mathbb{F}_4$, $M_{\mathrm{diag}}(3, 3) = 2$. -/
theorem balancedZeroSumCount_fermatCubic_f4 :
    Nat.balancedZeroSumCount (Nat.gcd 3 (Fintype.card (GaloisField 2 2) - 1)) 3 = 2 := by
  rw [card_f4]; decide

/-- The affine Fermat cubic cone $x_0^3 + x_1^3 + x_2^3 = 0$ over `GaloisField 2 2` has $28$
solutions. -/
theorem affineDiagonalCount_fermatCubic_f4 :
    FiniteField.affineDiagonalCount
      (fun _ : Fin 3 ↦ (1 : (GaloisField 2 2)ˣ)) (fun _ ↦ 3) 0 = 28 := by
  classical
  let F4 := GaloisField 2 2; have hcard : Fintype.card F4 = 4 := card_f4
  have hnat : Nat.card F4 = 4 := by rw [Nat.card_eq_fintype_card, hcard]
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hnat
  let e : Fin 4 ≃ F4 := TauCeti.finFourEquiv hnat hω
  have hpow3 : ∀ x : F4, x ^ 3 = if x = 0 then 0 else 1 := fun x ↦ by
    split_ifs with hx; · simp [hx]
    simpa [hcard] using FiniteField.pow_card_sub_one_eq_one x hx
  have he0 : ∀ i : Fin 4, e i = 0 ↔ i = 0 := fun i ↦ by
    rw [← show e 0 = 0 by simp [e], e.injective.eq_iff]
  let equivTuple : (Fin 3 → Fin 4) ≃ (Fin 3 → F4) := Equiv.piCongrRight fun _ ↦ e
  have hcond : ∀ u : Fin 3 → Fin 4,
      (∑ j : Fin 3, ((1 : F4ˣ) : F4) * (equivTuple u j) ^ 3 = 0) ↔
        ((Finset.univ.filter fun j : Fin 3 ↦ u j ≠ 0).card % 2 = 0) := fun u ↦ by
    rw [show (∑ j : Fin 3, ((1 : F4ˣ) : F4) * (equivTuple u j) ^ 3) =
        (((Finset.univ.filter fun j : Fin 3 ↦ u j ≠ 0).card : ℕ) : F4) by
      rw [Finset.card_filter]; push_cast; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [one_mul]; rw [hpow3]
      change (if e (u j) = 0 then (0 : F4) else 1) = if u j ≠ 0 then (1 : F4) else 0
      rw [he0]; by_cases huj : u j = 0 <;> simp [huj],
      CharP.cast_eq_zero_iff F4 2, Nat.dvd_iff_mod_eq_zero]
  have hcard_eq : Nat.card {x : Fin 3 → F4 // ∑ j : Fin 3, ((1 : F4ˣ) : F4) * x j ^ 3 = 0} =
      Nat.card {u : Fin 3 → Fin 4 // (Finset.univ.filter fun j : Fin 3 ↦ u j ≠ 0).card % 2 = 0} :=
    Nat.card_congr (Equiv.subtypeEquiv equivTuple.symm fun x ↦ by
      simpa using hcond (equivTuple.symm x))
  rw [FiniteField.affineDiagonalCount_def, hcard_eq, Nat.card_eq_fintype_card]; decide

/-- The projective Fermat cubic curve $X_0^3 + X_1^3 + X_2^3 = 0$ in $\mathbb{P}^2(\mathbb{F}_4)$
has $9$ rational points. -/
theorem projDiagonalCount_fermatCubic_f4 :
    FiniteField.projDiagonalCount (fun _ : Fin 3 ↦ (1 : (GaloisField 2 2)ˣ)) 3 = 9 := by
  have h := FiniteField.card_sub_one_mul_projDiagonalCount
    (fun _ : Fin 3 ↦ (1 : (GaloisField 2 2)ˣ)) (by decide : 0 < 3)
  rw [card_f4, affineDiagonalCount_fermatCubic_f4] at h; omega

/-- Saturation of Weil's Riemann-hypothesis bound by the Fermat cubic curve over $\mathbb{F}_4$. -/
theorem abs_projDiagonalCount_fermatCubic_f4_sub :
    |(FiniteField.projDiagonalCount (fun _ : Fin 3 ↦ (1 : (GaloisField 2 2)ˣ)) 3 : ℝ) -
        ∑ i ∈ Finset.range 2, (Fintype.card (GaloisField 2 2) : ℝ) ^ i| =
      (Nat.balancedZeroSumCount 3 3 : ℝ) *
        (Fintype.card (GaloisField 2 2) : ℝ) ^ (((3 : ℝ) - 2) / 2) := by
  rw [projDiagonalCount_fermatCubic_f4, card_f4, show Nat.balancedZeroSumCount 3 3 = 2 by decide,
    Finset.sum_range_succ, Finset.sum_range_one]; push_cast
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num

end FermatCubicF4
end GaloisField
