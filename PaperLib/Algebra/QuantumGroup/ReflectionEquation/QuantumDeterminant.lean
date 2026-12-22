/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic
public import PaperLib.Algebra.QuantumGroup.ReflectionEquation.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import PaperLib.Algebra.QuantumGroup.ReflectionEquation.PyatovPBW
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Braided Exterior Quantum Determinant for Reflection Matrices

This module develops the Gurevich–Pyatov–Saponov braided exterior Hecke quantum determinant for
$n \times n$ matrices over an associative $R_0$-algebra $A$ at an invertible parameter
$q \in R_0^\times$ (Gurevich, Pyatov, and Saponov, *Lett. Math. Phys.* 41 (1997), 255–264;
Gurevich and Saponov, *Theor. Math. Phys.* 207 (2021), 626–639), establishes functoriality under
$R_0$-algebra homomorphisms, derives explicit polynomial formulas and centrality in the universal
Reflection Equation Algebra $\mathcal{A}(R, n)$ for $n = 0, 1, 2, 3$, and constructs noncommutative
reflection matrix representations over the two-dimensional quantum torus.

## Main declarations

* `ReflectionEquation.permInvCount`, `ReflectionEquation.qExteriorTop`:
  permutation inversion number $\ell(\sigma)$ and canonical top-degree $q$-exterior basis tensor
  $\omega_n = \sum_{\sigma \in S_n} (-q)^{\ell(\sigma)} e_{\sigma(0)} \otimes \dots \otimes
  e_{\sigma(n-1)}$.
* `ReflectionEquation.swapIdx`, `ReflectionEquation.actR`, `ReflectionEquation.actRInv`,
  `ReflectionEquation.actR_sq`, `ReflectionEquation.actR_actRInv`,
  `ReflectionEquation.actRInv_actR`, `ReflectionEquation.actR_qExteriorTop`,
  `ReflectionEquation.actRInv_qExteriorTop`:
  adjacent Hecke $R$-operators $R_{k,k+1}$ and $R_{k,k+1}^{-1}$ on $n$-fold tensors, their Hecke
  quadratic and inverse identities, and the $-q^{-1}$-eigenvalue property on $\omega_n$.
* `ReflectionEquation.actLegOne`, `ReflectionEquation.actBraidedL`,
  `ReflectionEquation.actBraidedProd`, `ReflectionEquation.quantumDet`,
  `ReflectionEquation.quantumDet_one`, `ReflectionEquation.algHom_map_quantumDet`:
  braided matrix copies $L_{\overline{k+1}} = R_{k,k+1} L_{\overline{k}} R_{k,k+1}^{-1}$, ordered
  braided product $L_{\overline{1}} \cdots L_{\overline{n}}$, general-$n$ quantum determinant,
  identity normalization, and $R_0$-algebra functoriality.
* `ReflectionEquation.quantumDet_fin_zero`, `ReflectionEquation.quantumDet_fin_one`,
  `ReflectionEquation.quantumDet_mem_center_fin_one`, `ReflectionEquation.gpsElement2`,
  `ReflectionEquation.quantumDet_fin_two`, `ReflectionEquation.gpsElement2_commute`,
  `ReflectionEquation.gpsElement2_mem_center`, `ReflectionEquation.quantumDet_mem_center_fin_two`,
  `ReflectionEquation.gpsElement2Sub`, `ReflectionEquation.gpsElement3`,
  `ReflectionEquation.quantumDet_fin_three`, `ReflectionEquation.gpsElement3_commute`,
  `ReflectionEquation.gpsElement3_mem_center`,
  `ReflectionEquation.quantumDet_mem_center_fin_three`:
  explicit Gurevich–Pyatov–Saponov formulas and centrality in $\mathcal{A}(R, n)$ for
  $n = 0, 1, 2, 3$.
* `ReflectionEquation.quantumTorusRep3`, `ReflectionEquation.isReflectionMatrix_quantumTorusRep3`,
  `ReflectionEquation.isUnit_cp_quantumTorusRep3`, `ReflectionEquation.isUnit_bp_quantumTorusRep3`,
  `ReflectionEquation.isUnit_schur2_quantumTorusRep3`, `ReflectionEquation.quantumTorusRep2`,
  `ReflectionEquation.isReflectionMatrix_quantumTorusRep2`,
  `ReflectionEquation.isUnit_ap_quantumTorusRep2`:
  noncommutative $3 \times 3$ and $2 \times 2$ reflection matrix representations over
  `QuantumTorus q` with invertible upper-right entries and minors.

## References

* Dmitry V. Talalaev, *RE-algebras, quasi-determinants and the full Toda system*,
  arXiv:2406.07434 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace ReflectionEquation

/-! ### 1. Permutation Inversions, Top `q`-Exterior Vector, and Adjacent Hecke Operators -/

/-- Number of inversions `i < j` with `σ j < σ i` of a permutation `σ : Equiv.Perm (Fin n)`. -/
def permInvCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- Definitional expansion of `ReflectionEquation.permInvCount`. -/
theorem permInvCount_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permInvCount σ =
      ((Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1).card := by
  rfl

/-- The identity permutation has zero inversions. -/
@[simp, grind =]
theorem permInvCount_one {n : ℕ} : permInvCount (1 : Equiv.Perm (Fin n)) = 0 := by
  rw [permInvCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨h1, h2⟩
  exact lt_asymm h1 h2

private theorem adj_swap_lt_iff {n : ℕ} (k : ℕ) (hk : k + 1 < n) (p : Fin n × Fin n)
    (h1 : p ≠ (⟨k, Nat.lt_of_succ_lt hk⟩, ⟨k + 1, hk⟩))
    (h2 : p ≠ (⟨k + 1, hk⟩, ⟨k, Nat.lt_of_succ_lt hk⟩)) :
    let s := Equiv.swap (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin n) ⟨k + 1, hk⟩
    s p.1 < s p.2 ↔ p.1 < p.2 := by
  rcases p with ⟨i, j⟩
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let b : Fin n := ⟨k + 1, hk⟩
  dsimp only
  change (Equiv.swap a b i).val < (Equiv.swap a b j).val ↔ i.val < j.val
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp_all [Fin.ext_iff, Prod.ext_iff, a, b] <;> omega

private theorem permInvCount_mul_adj_swap_of_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k + 1 < n) (hlt : σ ⟨k, Nat.lt_of_succ_lt hk⟩ < σ ⟨k + 1, hk⟩) :
    permInvCount (σ * Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) =
      permInvCount σ + 1 := by
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let b : Fin n := ⟨k + 1, hk⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  have hab : a < b := Nat.lt_succ_self k
  have hba : ¬(b < a) := not_lt.mpr (le_of_lt hab)
  let S₀ := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2 ∧ σ p.2 < σ p.1
  let S₁ := (Finset.univ : Finset (Fin n × Fin n)).filter
    fun p ↦ p.1 < p.2 ∧ (σ * s) p.2 < (σ * s) p.1
  let φ : Fin n × Fin n → Fin n × Fin n := fun p ↦ (s p.1, s p.2)
  have hφ_inv : ∀ p, φ (φ p) = p := fun ⟨i, j⟩ ↦ by simp [φ, s]
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hφ_inv
  have hnot_mem : (a, b) ∉ S₀.image φ := by
    rw [Finset.mem_image]
    rintro ⟨p, hp, hp_eq⟩
    have hpba : p = (b, a) := by
      have := congrArg φ hp_eq
      simpa [hφ_inv, φ, s] using this
    subst hpba
    exact hba (Finset.mem_filter.mp hp).2.1
  have hset : S₁ = insert (a, b) (S₀.image φ) := by
    ext q
    simp only [S₁, S₀, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨hq1, hq2⟩
      by_cases hqab : q = (a, b)
      · exact Or.inl hqab
      · right
        have hqba : q ≠ (b, a) := fun h ↦ by subst h; exact hba hq1
        refine ⟨φ q, ⟨?_, ?_⟩, hφ_inv q⟩
        · exact (adj_swap_lt_iff k hk q hqab hqba).mpr hq1
        · simpa [φ, s, Equiv.Perm.mul_apply] using hq2
    · rintro (rfl | ⟨p, ⟨hp1, hp2⟩, rfl⟩)
      · exact ⟨hab, by simpa [s, Equiv.Perm.mul_apply] using hlt⟩
      · have hpab : p ≠ (a, b) := fun h ↦ by subst h; exact lt_asymm hlt hp2
        have hpba : p ≠ (b, a) := fun h ↦ by subst h; exact hba hp1
        refine ⟨(adj_swap_lt_iff k hk p hpab hpba).mpr hp1, ?_⟩
        simpa [φ, s, Equiv.Perm.mul_apply] using hp2
  change S₁.card = S₀.card + 1
  rw [hset, Finset.card_insert_of_notMem hnot_mem, Finset.card_image_of_injective _ hφ_inj]

private theorem permInvCount_of_adj_swap_lt {n : ℕ} (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k + 1 < n) (hlt : σ ⟨k + 1, hk⟩ < σ ⟨k, Nat.lt_of_succ_lt hk⟩) :
    permInvCount σ =
      permInvCount (σ * Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) + 1 := by
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let b : Fin n := ⟨k + 1, hk⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  have hss : (σ * s) * s = σ := by
    ext x
    simp [s]
  have hlt' : (σ * s) a < (σ * s) b := by
    simpa [s, a, b, Equiv.Perm.mul_apply] using hlt
  have h := permInvCount_mul_adj_swap_of_lt (σ * s) k hk hlt'
  rwa [hss] at h

/-- Canonical top-degree `q`-exterior basis tensor
`ω_n = ∑_σ (-q)^{ℓ(σ)} e_{σ(0)} ⊗ ⋯ ⊗ e_{σ(n-1)}` in `(Fin n → Fin n) → A`. -/
def qExteriorTop {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (n : ℕ) : (Fin n → Fin n) → A :=
  fun idx ↦ ∑ σ : Equiv.Perm (Fin n),
    if (⇑σ) = idx then ((-(q : R₀)) ^ permInvCount σ) • (1 : A) else 0

/-- Definitional expansion of `ReflectionEquation.qExteriorTop`. -/
theorem qExteriorTop_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (n : ℕ) :
    (qExteriorTop q n : (Fin n → Fin n) → A) =
      fun idx ↦ ∑ σ : Equiv.Perm (Fin n),
        if (⇑σ) = idx then ((-(q : R₀)) ^ permInvCount σ) • (1 : A) else 0 := by
  rfl

@[simp, grind =]
theorem qExteriorTop_apply {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (n : ℕ) (idx : Fin n → Fin n) :
    (qExteriorTop q n idx : A) =
      ∑ σ : Equiv.Perm (Fin n),
        if (⇑σ) = idx then ((-(q : R₀)) ^ permInvCount σ) • (1 : A) else 0 := by
  rfl

/-- Evaluation of `qExteriorTop` on a permutation `⇑σ` yields `(-q)^{ℓ(σ)} • 1`. -/
theorem qExteriorTop_coe_perm {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (qExteriorTop q n (⇑σ) : A) = ((-(q : R₀)) ^ permInvCount σ) • (1 : A) := by
  rw [qExteriorTop_apply, Finset.sum_eq_single σ]
  · simp
  · intro τ _ hτ
    exact ite_eq_right_iff.mpr fun h ↦ absurd (DFunLike.coe_fn_eq.mp h) hτ
  · simp

/-- Evaluation of `qExteriorTop` at the ascending multi-index `id` is `1`. -/
theorem qExteriorTop_id {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (n : ℕ) :
    (qExteriorTop q n id : A) = 1 := by
  simpa using qExteriorTop_coe_perm (A := A) q (1 : Equiv.Perm (Fin n))

private theorem qExteriorTop_of_not_injective {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} {idx : Fin n → Fin n} (h : ¬Function.Injective idx) :
    (qExteriorTop q n idx : A) = 0 := by
  rw [qExteriorTop_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ite_eq_right_iff.mpr fun hσ ↦ ?_
  exact absurd (hσ ▸ σ.injective) h

/-- Swap positions `k` and `k + 1` of a multi-index `idx : Fin n → Fin n` for `k + 1 < n`. -/
def swapIdx {n : ℕ} (k : ℕ) (hk : k + 1 < n) (idx : Fin n → Fin n) : Fin n → Fin n :=
  Function.update (Function.update idx ⟨k, Nat.lt_of_succ_lt hk⟩ (idx ⟨k + 1, hk⟩))
    ⟨k + 1, hk⟩ (idx ⟨k, Nat.lt_of_succ_lt hk⟩)

/-- Definitional expansion of `ReflectionEquation.swapIdx`. -/
theorem swapIdx_def {n : ℕ} (k : ℕ) (hk : k + 1 < n) (idx : Fin n → Fin n) :
    swapIdx k hk idx =
      Function.update (Function.update idx ⟨k, Nat.lt_of_succ_lt hk⟩ (idx ⟨k + 1, hk⟩))
        ⟨k + 1, hk⟩ (idx ⟨k, Nat.lt_of_succ_lt hk⟩) := by
  rfl

private theorem swapIdx_eq_comp_swap {n : ℕ} (k : ℕ) (hk : k + 1 < n) (idx : Fin n → Fin n) :
    swapIdx k hk idx = idx ∘ ⇑(Equiv.swap ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩) := by
  funext x
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let b : Fin n := ⟨k + 1, hk⟩
  have hab : a ≠ b := Fin.ne_of_lt (Nat.lt_succ_self k)
  rw [swapIdx_def]
  change Function.update (Function.update idx a (idx b)) b (idx a) x = idx (Equiv.swap a b x)
  by_cases hxb : x = b
  · subst hxb; simp
  · by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa, hxb, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Applying `swapIdx k hk` twice restores the original multi-index. -/
@[simp, grind =]
theorem swapIdx_swapIdx {n : ℕ} (k : ℕ) (hk : k + 1 < n) (idx : Fin n → Fin n) :
    swapIdx k hk (swapIdx k hk idx) = idx := by
  rw [swapIdx_eq_comp_swap, swapIdx_eq_comp_swap]
  funext x
  simp

/-- Adjacent Drinfeld Hecke `R`-operator `R_{k, k+1}` acting on `n`-fold tensors
`T : (Fin n → Fin n) → A` for `k + 1 < n`. -/
def actR {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → A) (idx : Fin n → Fin n) : A :=
  (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ < idx ⟨k + 1, hk⟩ then
    ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • T idx else 0) +
  (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ = idx ⟨k + 1, hk⟩ then
    (q : R₀) • T (swapIdx k hk idx) else T (swapIdx k hk idx))

/-- Definitional expansion of `ReflectionEquation.actR`. -/
theorem actR_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    (actR q k hk : ((Fin n → Fin n) → A) → (Fin n → Fin n) → A) =
      fun T idx ↦
        (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ < idx ⟨k + 1, hk⟩ then
          ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • T idx else 0) +
        (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ = idx ⟨k + 1, hk⟩ then
          (q : R₀) • T (swapIdx k hk idx) else T (swapIdx k hk idx)) := by
  rfl

@[simp, grind =]
theorem actR_apply {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → A) (idx : Fin n → Fin n) :
    actR q k hk T idx =
      (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ < idx ⟨k + 1, hk⟩ then
        ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • T idx else 0) +
      (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ = idx ⟨k + 1, hk⟩ then
        (q : R₀) • T (swapIdx k hk idx) else T (swapIdx k hk idx)) := by
  rfl

/-- Inverse adjacent Drinfeld Hecke `R`-operator `R_{k, k+1}⁻¹ = R_{k, k+1} - (q - q⁻¹) I`
acting on `n`-fold tensors `T : (Fin n → Fin n) → A` for `k + 1 < n`. -/
def actRInv {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → A) (idx : Fin n → Fin n) : A :=
  actR q k hk T idx - ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • T idx

/-- Definitional expansion of `ReflectionEquation.actRInv`. -/
theorem actRInv_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n) :
    (actRInv q k hk : ((Fin n → Fin n) → A) → (Fin n → Fin n) → A) =
      fun T idx ↦ actR q k hk T idx - ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • T idx := by
  rfl

@[simp, grind =]
theorem actRInv_apply {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → A) (idx : Fin n → Fin n) :
    actRInv q k hk T idx = actR q k hk T idx - ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • T idx := by
  rfl

private theorem actR_sub_smul {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n) (r : R₀)
    (U V : (Fin n → Fin n) → A) (idx : Fin n → Fin n) :
    actR q k hk (fun x ↦ U x - r • V x) idx =
      actR q k hk U idx - r • actR q k hk V idx := by
  dsimp only [actR]
  split_ifs <;> simp [smul_sub, smul_add, smul_comm ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) r,
    smul_comm (q : R₀) r] <;> abel

/-- Hecke quadratic relation `R_{k, k+1}² = (q - q⁻¹) R_{k, k+1} + I` on `n`-fold tensors. -/
theorem actR_sq {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → A) (idx : Fin n → Fin n) :
    actR q k hk (actR q k hk T) idx =
      ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • actR q k hk T idx + T idx := by
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let b : Fin n := ⟨k + 1, hk⟩
  have hswap_a : swapIdx k hk idx a = idx b := by simp [swapIdx_eq_comp_swap, a, b]
  have hswap_b : swapIdx k hk idx b = idx a := by simp [swapIdx_eq_comp_swap, a, b]
  rw [actR_apply, actR_apply, actR_apply, hswap_a, hswap_b, swapIdx_swapIdx]
  set lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)
  change (if idx a < idx b then lam • ((if idx a < idx b then lam • T idx else 0) +
      (if idx a = idx b then (q : R₀) • T (swapIdx k hk idx) else T (swapIdx k hk idx))) else 0) +
    (if idx a = idx b then (q : R₀) • ((if idx b < idx a then lam • T (swapIdx k hk idx) else 0) +
      (if idx b = idx a then (q : R₀) • T idx else T idx))
      else (if idx b < idx a then lam • T (swapIdx k hk idx) else 0) +
        (if idx b = idx a then (q : R₀) • T idx else T idx)) =
    lam • ((if idx a < idx b then lam • T idx else 0) +
      (if idx a = idx b then (q : R₀) • T (swapIdx k hk idx) else T (swapIdx k hk idx))) + T idx
  rcases lt_trichotomy (idx a) (idx b) with hlt | heq | hgt
  · have hne : idx a ≠ idx b := ne_of_lt hlt
    have hnot : ¬(idx b < idx a) := not_lt.mpr (le_of_lt hlt)
    simp only [hlt, hne, hne.symm, hnot, ↓reduceIte, zero_add]
  · have hidx : swapIdx k hk idx = idx := by
      funext x
      rw [swapIdx_eq_comp_swap, Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with hxa hxb
      · subst hxa; exact heq.symm
      · subst hxb; exact heq
      · rfl
    have hqq : (q : R₀) * (q : R₀) = lam * (q : R₀) + 1 := by
      dsimp only [lam]; rw [sub_mul, Units.inv_mul]; ring
    simp only [heq, lt_irrefl, ↓reduceIte, zero_add, hidx, smul_smul, hqq, add_smul, one_smul]
  · have hne : idx a ≠ idx b := ne_of_gt hgt
    have hnot : ¬(idx a < idx b) := not_lt.mpr (le_of_lt hgt)
    simp only [hgt, hne, hne.symm, hnot, ↓reduceIte, zero_add]

/-- Right inverse identity `R_{k, k+1} (R_{k, k+1}⁻¹ T) = T` on `n`-fold tensors. -/
@[simp, grind =]
theorem actR_actRInv {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n) (T : (Fin n → Fin n) → A) :
    actR q k hk (actRInv q k hk T) = T := by
  ext idx
  rw [actRInv_def, actR_sub_smul, actR_sq]
  abel

/-- Left inverse identity `R_{k, k+1}⁻¹ (R_{k, k+1} T) = T` on `n`-fold tensors. -/
@[simp, grind =]
theorem actRInv_actR {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n) (T : (Fin n → Fin n) → A) :
    actRInv q k hk (actR q k hk T) = T := by
  ext idx
  rw [actRInv_apply, actR_sq]
  abel

/-- The top `q`-exterior vector `qExteriorTop q n` is a simultaneous `-q⁻¹`-eigenvector of every
adjacent Hecke `R`-operator `actR q k hk`. -/
theorem actR_qExteriorTop {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n) (idx : Fin n → Fin n) :
    actR q k hk (qExteriorTop q n : (Fin n → Fin n) → A) idx =
      (-((q⁻¹ : R₀ˣ) : R₀)) • (qExteriorTop q n idx : A) := by
  let a : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let b : Fin n := ⟨k + 1, hk⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap a b
  have hab : a ≠ b := Fin.ne_of_lt (Nat.lt_succ_self k)
  by_cases hinj : Function.Injective idx
  · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective idx (Finite.injective_iff_bijective.mp hinj)
    have hσ : (⇑σ) = idx := by funext x; rfl
    rw [← hσ]
    have hswap : swapIdx k hk (⇑σ) = ⇑(σ * s) := by
      rw [swapIdx_eq_comp_swap]; rfl
    have hne : σ a ≠ σ b := σ.injective.ne hab
    rw [actR_apply, hswap, qExteriorTop_coe_perm, qExteriorTop_coe_perm]
    change (if σ a < σ b then _ else 0) + (if σ a = σ b then _ else _) = _
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        permInvCount_mul_adj_swap_of_lt σ k hk hlt, smul_smul, smul_smul, ← add_smul]
      congr 1
      ring
    · have hnot : ¬(σ a < σ b) := not_lt.mpr (le_of_lt hgt)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, zero_add,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne,
        permInvCount_of_adj_swap_lt σ k hk hgt, smul_smul]
      congr 1
      calc (-(q : R₀)) ^ permInvCount (σ * s)
          = ((((q⁻¹ : R₀ˣ) : R₀) * (q : R₀)) * (-(q : R₀)) ^ permInvCount (σ * s)) := by
            rw [Units.inv_mul, one_mul]
        _ = (-((q⁻¹ : R₀ˣ) : R₀)) * (-(q : R₀)) ^ (permInvCount (σ * s) + 1) := by ring
  · have hinj' : ¬Function.Injective (swapIdx k hk idx) := by
      rw [swapIdx_eq_comp_swap]
      exact fun h ↦ hinj fun x y hxy ↦
        s.injective (h (by simp [Function.comp_apply, s, a, b, hxy]))
    rw [actR_apply, qExteriorTop_of_not_injective q hinj, qExteriorTop_of_not_injective q hinj']
    simp

/-- The top `q`-exterior vector `qExteriorTop q n` is a simultaneous `-q`-eigenvector of every
inverse adjacent Hecke operator `actRInv q k hk`. -/
theorem actRInv_qExteriorTop {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n) (idx : Fin n → Fin n) :
    actRInv q k hk (qExteriorTop q n : (Fin n → Fin n) → A) idx =
      (-(q : R₀)) • (qExteriorTop q n idx : A) := by
  rw [actRInv_apply, actR_qExteriorTop, ← sub_smul]
  congr 1
  ring

/-! ### 2. Braided Matrix Copies, General-`n` Quantum Determinant, and Functoriality -/

/-- First-tensor-leg matrix action
`(L₁ T)(i₀, i₁, …, i_{n-1}) = ∑_j L_{i₀, j} T(j, i₁, …, i_{n-1})` for `0 < n`. -/
def actLegOne {A : Type*} [Ring A] {n : ℕ} (hn : 0 < n) (L : Matrix (Fin n) (Fin n) A)
    (T : (Fin n → Fin n) → A) (idx : Fin n → Fin n) : A :=
  ∑ j : Fin n, L (idx ⟨0, hn⟩) j * T (Function.update idx ⟨0, hn⟩ j)

/-- Definitional expansion of `ReflectionEquation.actLegOne`. -/
theorem actLegOne_def {A : Type*} [Ring A] {n : ℕ} (hn : 0 < n) (L : Matrix (Fin n) (Fin n) A) :
    actLegOne hn L =
      fun T idx ↦ ∑ j : Fin n, L (idx ⟨0, hn⟩) j * T (Function.update idx ⟨0, hn⟩ j) := by
  rfl

@[simp, grind =]
theorem actLegOne_apply {A : Type*} [Ring A] {n : ℕ} (hn : 0 < n) (L : Matrix (Fin n) (Fin n) A)
    (T : (Fin n → Fin n) → A) (idx : Fin n → Fin n) :
    actLegOne hn L T idx = ∑ j : Fin n, L (idx ⟨0, hn⟩) j * T (Function.update idx ⟨0, hn⟩ j) := by
  rfl

/-- `k`-th braided reflection matrix operator
`L_{\overline{k+1}} = R_{k, k+1} L_{\overline{k}} R_{k, k+1}⁻¹` acting on `n`-fold tensors
`(Fin n → Fin n) → A`. -/
def actBraidedL {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) :
    ℕ → ((Fin n → Fin n) → A) → ((Fin n → Fin n) → A)
  | 0 => if hn : 0 < n then actLegOne hn L else id
  | k + 1 => fun T ↦
      if hk : k + 1 < n then actR q k hk (actBraidedL q L k (actRInv q k hk T)) else T

@[simp, grind =]
theorem actBraidedL_zero {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) :
    actBraidedL q L 0 = if hn : 0 < n then actLegOne hn L else id := by
  rfl

@[simp, grind =]
theorem actBraidedL_succ {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (k : ℕ) (T : (Fin n → Fin n) → A) :
    actBraidedL q L (k + 1) T =
      if hk : k + 1 < n then actR q k hk (actBraidedL q L k (actRInv q k hk T)) else T := by
  rfl

/-- Ordered braided matrix product `L_{\overline{1}} L_{\overline{2}} ⋯ L_{\overline{m}}` acting on
`(Fin n → Fin n) → A`. -/
def actBraidedProd {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (m : ℕ)
    (T : (Fin n → Fin n) → A) : (Fin n → Fin n) → A :=
  (List.range m).foldr (actBraidedL q L) T

/-- Definitional expansion of `ReflectionEquation.actBraidedProd`. -/
theorem actBraidedProd_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) (m : ℕ)
    (T : (Fin n → Fin n) → A) :
    actBraidedProd q L m T = (List.range m).foldr (actBraidedL q L) T := by
  rfl

/-- Gurevich–Pyatov–Saponov braided exterior Hecke quantum determinant
`det_q(L) = q^{-n(n-1)} (L_{\overline{1}} L_{\overline{2}} ⋯ L_{\overline{n}} ω_n)(0, 1, …, n - 1)`
of an `n × n` matrix `L` over an `R₀`-algebra `A` at `q : R₀ˣ`. -/
def quantumDet {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) : A :=
  (((q⁻¹ : R₀ˣ) : R₀) ^ (n * (n - 1))) • actBraidedProd q L n (qExteriorTop q n) id

/-- Definitional expansion of `ReflectionEquation.quantumDet`. -/
theorem quantumDet_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) :
    quantumDet q L =
      (((q⁻¹ : R₀ˣ) : R₀) ^ (n * (n - 1))) • actBraidedProd q L n (qExteriorTop q n) id := by
  rfl

private theorem actBraidedL_one {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) {n : ℕ} (k : ℕ) (T : (Fin n → Fin n) → A) :
    actBraidedL q (1 : Matrix (Fin n) (Fin n) A) k T = T := by
  induction k generalizing T with
  | zero =>
      rw [actBraidedL_zero]
      split_ifs with hn
      · ext idx
        rw [actLegOne_apply, Finset.sum_eq_single (idx ⟨0, hn⟩)]
        · simp [Function.update_eq_self]
        · intro j _ hj; simp [hj.symm]
        · simp
      · rfl
  | succ k ih =>
      rw [actBraidedL_succ]
      split_ifs with hk
      · rw [ih, actR_actRInv]
      · rfl

/-- Normalization of `quantumDet` on the `n × n` identity matrix:
`quantumDet q 1 = q^{-n(n-1)} • 1`. -/
theorem quantumDet_one {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (n : ℕ) :
    quantumDet q (1 : Matrix (Fin n) (Fin n) A) = (((q⁻¹ : R₀ˣ) : R₀) ^ (n * (n - 1))) • 1 := by
  have hfold : ∀ (l : List ℕ) (T : (Fin n → Fin n) → A),
      l.foldr (actBraidedL q (1 : Matrix (Fin n) (Fin n) A)) T = T := by
    intro l T
    induction l with
    | nil => rfl
    | cons k ks ih => rw [List.foldr_cons, ih, actBraidedL_one]
  rw [quantumDet_def, actBraidedProd_def, hfold, qExteriorTop_id]

private theorem map_qExteriorTop {R₀ A B : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] (f : A →ₐ[R₀] B) (q : R₀ˣ) (n : ℕ) :
    f ∘ (qExteriorTop q n : (Fin n → Fin n) → A) = qExteriorTop q n := by
  ext idx
  simp only [Function.comp_apply, qExteriorTop_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs <;> simp

private theorem map_actR {R₀ A B : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] (f : A →ₐ[R₀] B) (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → A) :
    f ∘ actR q k hk T = actR q k hk (f ∘ T) := by
  ext idx
  simp only [Function.comp_apply, actR_apply, map_add]
  congr 1 <;> split_ifs <;> simp

private theorem map_actRInv {R₀ A B : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] (f : A →ₐ[R₀] B) (q : R₀ˣ) {n : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → A) :
    f ∘ actRInv q k hk T = actRInv q k hk (f ∘ T) := by
  ext idx
  simp only [Function.comp_apply, actRInv_apply, map_sub, map_smul]
  exact congrArg (· - ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • f (T idx))
    (congrFun (map_actR f q k hk T) idx)

private theorem map_actBraidedL {R₀ A B : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] (f : A →ₐ[R₀] B) (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A)
    (k : ℕ) (T : (Fin n → Fin n) → A) :
    f ∘ actBraidedL q L k T = actBraidedL q (f.toRingHom.mapMatrix L) k (f ∘ T) := by
  induction k generalizing T with
  | zero =>
      rw [actBraidedL_zero, actBraidedL_zero]
      split_ifs with hn
      · ext idx
        simp [actLegOne_apply, map_sum, map_mul]
      · rfl
  | succ k ih =>
      ext idx
      simp only [Function.comp_apply, actBraidedL_succ]
      split_ifs with hk
      · change (f ∘ actR q k hk (actBraidedL q L k (actRInv q k hk T))) idx = _
        rw [map_actR, ih, map_actRInv]
      · rfl

/-- Functoriality of `quantumDet` along any `R₀`-algebra homomorphism `f : A →ₐ[R₀] B`. -/
theorem algHom_map_quantumDet {R₀ A B : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    [Ring B] [Algebra R₀ B] (f : A →ₐ[R₀] B) (q : R₀ˣ) {n : ℕ} (L : Matrix (Fin n) (Fin n) A) :
    f (quantumDet q L) = quantumDet q (f.toRingHom.mapMatrix L) := by
  have hfold : ∀ (l : List ℕ) (T : (Fin n → Fin n) → A),
      f ∘ l.foldr (actBraidedL q L) T =
        l.foldr (actBraidedL q (f.toRingHom.mapMatrix L)) (f ∘ T) := by
    intro l T
    induction l with
    | nil => rfl
    | cons k ks ih => rw [List.foldr_cons, List.foldr_cons, map_actBraidedL, ih]
  rw [quantumDet_def, quantumDet_def, map_smul, actBraidedProd_def, actBraidedProd_def]
  congr 1
  simpa [map_qExteriorTop] using congrFun (hfold (List.range n) (qExteriorTop q n)) id

/-! ### 3. Polynomial Evaluation Bridge on `NCPoly` -/

section NCPolyBridge

private def actRPoly {n m : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → NCPoly m) (idx : Fin n → Fin n) : NCPoly m :=
  NCPoly.addPoly
    (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ < idx ⟨k + 1, hk⟩ then
      NCPoly.scalePoly LPoly.lam (T idx) else [])
    (if idx ⟨k, Nat.lt_of_succ_lt hk⟩ = idx ⟨k + 1, hk⟩ then
      NCPoly.scalePoly (LPoly.qPow 1) (T (swapIdx k hk idx)) else T (swapIdx k hk idx))

private def actRInvPoly {n m : ℕ} (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → NCPoly m) (idx : Fin n → Fin n) : NCPoly m :=
  NCPoly.subPoly (actRPoly k hk T idx) (NCPoly.scalePoly LPoly.lam (T idx))

private def actLegOnePoly {n m : ℕ} (hn : 0 < n) (idxMat : Fin n → Fin n → Fin m)
    (T : (Fin n → Fin n) → NCPoly m) (idx : Fin n → Fin n) : NCPoly m :=
  (List.finRange n).foldl (fun acc j ↦
    NCPoly.addPoly acc
      (NCPoly.mulPoly (NCPoly.var (idxMat (idx ⟨0, hn⟩) j))
        (T (Function.update idx ⟨0, hn⟩ j)))) []

private def actBraidedLPoly {n m : ℕ} (idxMat : Fin n → Fin n → Fin m) :
    ℕ → ((Fin n → Fin n) → NCPoly m) → ((Fin n → Fin n) → NCPoly m)
  | 0 => if hn : 0 < n then actLegOnePoly hn idxMat else id
  | k + 1 => fun T ↦
      if hk : k + 1 < n then
        actRPoly k hk (actBraidedLPoly idxMat k (actRInvPoly k hk T))
      else T

private def actBraidedProdPoly {n m : ℕ} (idxMat : Fin n → Fin n → Fin m) (r : ℕ)
    (T : (Fin n → Fin n) → NCPoly m) : (Fin n → Fin n) → NCPoly m :=
  (List.range r).foldr (actBraidedLPoly idxMat) T

private theorem eval_actRPoly {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {n m : ℕ} (q : R₀ˣ) (g : Fin m → A) (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → NCPoly m) :
    (fun idx ↦ NCPoly.eval q g (actRPoly k hk T idx)) =
      actR q k hk (fun idx ↦ NCPoly.eval q g (T idx)) := by
  ext idx
  dsimp only [actRPoly, actR]
  rw [NCPoly.eval_addPoly]
  congr 1 <;> split_ifs <;> simp

private theorem eval_actRInvPoly {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {n m : ℕ} (q : R₀ˣ) (g : Fin m → A) (k : ℕ) (hk : k + 1 < n)
    (T : (Fin n → Fin n) → NCPoly m) :
    (fun idx ↦ NCPoly.eval q g (actRInvPoly k hk T idx)) =
      actRInv q k hk (fun idx ↦ NCPoly.eval q g (T idx)) := by
  ext idx
  dsimp only [actRInvPoly, actRInv]
  rw [NCPoly.eval_subPoly, NCPoly.eval_scalePoly, LPoly.eval_lam]
  exact congrArg (· - ((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) • NCPoly.eval q g (T idx))
    (congrFun (eval_actRPoly q g k hk T) idx)

private theorem eval_foldl_addPoly_aux {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {m : ℕ} (q : R₀ˣ) (g : Fin m → A) {α : Type*} (l : List α) (f : α → NCPoly m)
    (acc : NCPoly m) :
    NCPoly.eval q g (l.foldl (fun a x ↦ NCPoly.addPoly a (f x)) acc) =
      NCPoly.eval q g acc + (l.map fun x ↦ NCPoly.eval q g (f x)).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, NCPoly.eval_addPoly]
      abel

private theorem eval_actLegOnePoly {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {n m : ℕ} (hn : 0 < n) (idxMat : Fin n → Fin n → Fin m)
    (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A) (g : Fin m → A)
    (hg : ∀ i j, g (idxMat i j) = L i j) (T : (Fin n → Fin n) → NCPoly m) :
    (fun idx ↦ NCPoly.eval q g (actLegOnePoly hn idxMat T idx)) =
      actLegOne hn L (fun idx ↦ NCPoly.eval q g (T idx)) := by
  ext idx
  rw [actLegOnePoly, eval_foldl_addPoly_aux, NCPoly.eval_nil, zero_add, actLegOne_apply,
    ← List.sum_toFinset _ (List.nodup_finRange n)]
  have huniv : (List.finRange n).toFinset = Finset.univ := by ext j; simp
  rw [huniv]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [hg]

private theorem eval_actBraidedLPoly {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {n m : ℕ} (idxMat : Fin n → Fin n → Fin m)
    (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A) (g : Fin m → A)
    (hg : ∀ i j, g (idxMat i j) = L i j) (k : ℕ) (T : (Fin n → Fin n) → NCPoly m) :
    (fun idx ↦ NCPoly.eval q g (actBraidedLPoly idxMat k T idx)) =
      actBraidedL q L k (fun idx ↦ NCPoly.eval q g (T idx)) := by
  induction k generalizing T with
  | zero =>
      dsimp only [actBraidedLPoly, actBraidedL]
      split_ifs with hn
      · exact eval_actLegOnePoly hn idxMat q L g hg T
      · rfl
  | succ k ih =>
      ext idx
      dsimp only [actBraidedLPoly, actBraidedL]
      split_ifs with hk
      · rw [congrFun (eval_actRPoly q g k hk _) idx, ih, eval_actRInvPoly]
      · rfl

private theorem eval_actBraidedProdPoly {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    {n m : ℕ} (idxMat : Fin n → Fin n → Fin m)
    (q : R₀ˣ) (L : Matrix (Fin n) (Fin n) A) (g : Fin m → A)
    (hg : ∀ i j, g (idxMat i j) = L i j) (r : ℕ) (T : (Fin n → Fin n) → NCPoly m) :
    (fun idx ↦ NCPoly.eval q g (actBraidedProdPoly idxMat r T idx)) =
      actBraidedProd q L r (fun idx ↦ NCPoly.eval q g (T idx)) := by
  rw [actBraidedProdPoly, actBraidedProd_def]
  induction List.range r with
  | nil => rfl
  | cons k ks ih =>
      rw [List.foldr_cons, List.foldr_cons, eval_actBraidedLPoly idxMat q L g hg, ih]

end NCPolyBridge

/-! ### 4. Explicit Formulas and Centrality for `n = 0, 1, 2, 3` -/

/-- The braided exterior quantum determinant of a `0 × 0` matrix is `1`. -/
@[simp, grind =]
theorem quantumDet_fin_zero {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 0) (Fin 0) A) :
    quantumDet q L = 1 := by
  simp [quantumDet_def, actBraidedProd_def]

/-- The braided exterior quantum determinant of a `1 × 1` matrix `L` is its sole entry `L 0 0`. -/
@[simp, grind =]
theorem quantumDet_fin_one {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 1) (Fin 1) A) :
    quantumDet q L = L 0 0 := by
  simp [quantumDet_def, actBraidedProd_def, actBraidedL_zero, actLegOne_apply,
    Finset.univ_unique, Fin.default_eq_zero]

/-- In `REAlgebra q 1`, `quantumDet q (REAlgebra.genMatrix q 1)` lies in the center. -/
theorem quantumDet_mem_center_fin_one {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    quantumDet q (REAlgebra.genMatrix q 1) ∈ Subalgebra.center R₀ (REAlgebra q 1) := by
  rw [quantumDet_fin_one]
  refine REAlgebra.mem_center_of_commute_gen q 1 _ fun i j ↦ ?_
  fin_cases i; fin_cases j; rfl

/-- Gurevich–Pyatov–Saponov quadratic central element
`L₀₀ L₁₁ - L₀₁ L₁₀ - (q - q⁻¹) q⁻¹ L₀₀²` of a `2 × 2` matrix `L`. -/
def gpsElement2 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) : A :=
  L 0 0 * L 1 1 - L 0 1 * L 1 0 -
    (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0)

/-- Definitional expansion of `ReflectionEquation.gpsElement2`. -/
theorem gpsElement2_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) :
    gpsElement2 q L = L 0 0 * L 1 1 - L 0 1 * L 1 0 -
      (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0) := by
  rfl

private def qExteriorTopPoly2 (idx : Fin 2 → Fin 2) : NCPoly4 :=
  match (idx 0).val, (idx 1).val with
  | 0, 1 => [([], LPoly.one)]
  | 1, 0 => [([], LPoly.neg (LPoly.qPow 1))]
  | _, _ => []

open LPoly NCPoly in
private def gpsElement2Poly4 : NCPoly4 :=
  subPoly (subPoly (term2 one 0 1) (term2 one 2 3)) (term2 (mul lam (qPow (-1))) 0 0)

private theorem eval_gpsElement2Poly4 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) :
    NCPoly.eval q (vars2 L) gpsElement2Poly4 = gpsElement2 q L := by
  simp only [gpsElement2Poly4, NCPoly.eval_subPoly, NCPoly.eval_term2, LPoly.eval_one,
    LPoly.eval_mul, LPoly.eval_lam, LPoly.eval_qPow_neg_one, one_smul, gpsElement2_def]
  rfl

private theorem eval_qExteriorTopPoly2 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (g : Fin 4 → A) :
    (fun idx ↦ NCPoly.eval q g (qExteriorTopPoly2 idx)) = qExteriorTop q 2 := by
  ext idx
  have hidx : idx = fun i : Fin 2 ↦ if i = 0 then idx 0 else idx 1 := by
    funext i; fin_cases i <;> rfl
  rcases Fin.exists_fin_two.mp ⟨idx 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨idx 1, rfl⟩ with h1 | h1
  · have hni : ¬Function.Injective idx := fun h ↦ absurd (h (h0.trans h1.symm)) (by decide)
    rw [qExteriorTop_of_not_injective q hni]
    simp [qExteriorTopPoly2, h0, h1]
  · have hid : idx = id := by rw [hidx]; funext i; fin_cases i <;> simp [h0, h1]
    subst hid
    rw [qExteriorTop_id]
    simp [qExteriorTopPoly2]
  · have hsw : idx = ⇑(Equiv.swap (0 : Fin 2) 1) := by
      rw [hidx]; funext i; fin_cases i <;> simp [h0, h1]
    have hinv : permInvCount (Equiv.swap (0 : Fin 2) 1) = 1 := by
      simpa using permInvCount_mul_adj_swap_of_lt (1 : Equiv.Perm (Fin 2)) 0 (by decide) (by decide)
    rw [hsw, qExteriorTop_coe_perm, hinv]
    simp [qExteriorTopPoly2]
  · have hni : ¬Function.Injective idx := fun h ↦ absurd (h (h0.trans h1.symm)) (by decide)
    rw [qExteriorTop_of_not_injective q hni]
    simp [qExteriorTopPoly2, h0, h1]

/-- For every `2 × 2` matrix `L` (even without the Reflection Equation), `quantumDet q L` equals
`gpsElement2 q L`. -/
theorem quantumDet_fin_two {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) :
    quantumDet q L = gpsElement2 q L := by
  have hpoly : NCPoly.subPoly (actBraidedProdPoly idx2 2 qExteriorTopPoly2 id)
      (NCPoly.scalePoly (LPoly.qPow 2) gpsElement2Poly4) = [] := by decide
  have heval : NCPoly.eval q (vars2 L)
      (NCPoly.subPoly (actBraidedProdPoly idx2 2 qExteriorTopPoly2 id)
        (NCPoly.scalePoly (LPoly.qPow 2) gpsElement2Poly4)) = 0 := by
    rw [hpoly]; rfl
  rw [NCPoly.eval_subPoly, NCPoly.eval_scalePoly, LPoly.eval_qPow_two, sub_eq_zero] at heval
  have hprod : NCPoly.eval q (vars2 L) (actBraidedProdPoly idx2 2 qExteriorTopPoly2 id) =
      actBraidedProd q L 2 (qExteriorTop q 2) id := by
    have h := congrFun (eval_actBraidedProdPoly idx2 q L (vars2 L) (vars2_idx2 L) 2
      qExteriorTopPoly2) id
    rwa [eval_qExteriorTopPoly2] at h
  rw [hprod, eval_gpsElement2Poly4] at heval
  have hq : ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = 1 := by
    calc ((q⁻¹ : R₀ˣ) : R₀) ^ 2 * (q : R₀) ^ 2 = (((q⁻¹ : R₀ˣ) : R₀) * (q : R₀)) ^ 2 := by ring
      _ = 1 := by rw [Units.inv_mul, one_pow]
  rw [quantumDet_def, show 2 * (2 - 1) = 2 by rfl, heval, smul_smul, hq, one_smul]

/-- `gpsElement2 q L` commutes with every entry `L i j` of a `2 × 2` reflection matrix `L`. -/
theorem gpsElement2_commute {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 2) (Fin 2) A) (hL : L.IsReflectionMatrix q) (i j : Fin 2) :
    L i j * gpsElement2 q L = gpsElement2 q L * L i j := by
  have hrules := pbw2_rules_of_isPyatovPBW2 q L
    ((Matrix.isReflectionMatrix_fin_two_iff_pbw q L).mp hL)
  have hnorm : ∀ x : Fin 4, NCPoly4.normPoly 3
      (NCPoly4.subPoly (NCPoly4.mulPoly (NCPoly.var x) gpsElement2Poly4)
        (NCPoly4.mulPoly gpsElement2Poly4 (NCPoly.var x))) = [] := by decide
  have h := NCPoly4.eval_eq_zero_of_normPoly q (vars2 L) hrules 3 _ (hnorm (idx2 i j))
  simp only [NCPoly4.subPoly_def, NCPoly4.mulPoly_def, NCPoly4.eval_def, NCPoly.eval_subPoly,
    NCPoly.eval_mulPoly, NCPoly.eval_var, vars2_idx2, sub_eq_zero] at h
  rwa [eval_gpsElement2Poly4] at h

/-- In `REAlgebra q 2`, `gpsElement2 q (REAlgebra.genMatrix q 2)` lies in the center. -/
theorem gpsElement2_mem_center {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    gpsElement2 q (REAlgebra.genMatrix q 2) ∈ Subalgebra.center R₀ (REAlgebra q 2) := by
  refine REAlgebra.mem_center_of_commute_gen q 2 _ fun i j ↦ ?_
  simpa using gpsElement2_commute q (REAlgebra.genMatrix q 2)
    (REAlgebra.isReflectionMatrix_genMatrix q 2) i j

/-- In `REAlgebra q 2`, `quantumDet q (REAlgebra.genMatrix q 2)` lies in the center. -/
theorem quantumDet_mem_center_fin_two {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    quantumDet q (REAlgebra.genMatrix q 2) ∈ Subalgebra.center R₀ (REAlgebra q 2) := by
  rw [quantumDet_fin_two]
  exact gpsElement2_mem_center q

/-- Leading upper-left `2 × 2` Gurevich–Pyatov–Saponov minor
`L₀₀ L₁₁ - L₀₁ L₁₀ - (q - q⁻¹) q⁻¹ L₀₀²` of a `3 × 3` matrix `L`. -/
def gpsElement2Sub {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) : A :=
  L 0 0 * L 1 1 - L 0 1 * L 1 0 -
    (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0)

/-- Definitional expansion of `ReflectionEquation.gpsElement2Sub`. -/
theorem gpsElement2Sub_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    gpsElement2Sub q L = L 0 0 * L 1 1 - L 0 1 * L 1 0 -
      (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) • (L 0 0 * L 0 0) := by
  rfl

/-- Cubic Gurevich–Pyatov–Saponov central element `c₃` of a `3 × 3` reflection matrix `L`. -/
def gpsElement3 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) : A :=
  let lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)
  let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀); let q2 : R₀ := q1 ^ 2; let q3 : R₀ := q1 ^ 3
  gpsElement2Sub q L * (L 2 2 - (lam * q1) • L 1 1 - (lam * q3) • L 0 0) -
    L 0 0 * L 1 2 * L 2 1 - q2 • ((L 1 1 - (lam * q1) • L 0 0) * L 0 2 * L 2 0) +
    q2 • (L 0 1 * L 1 2 * L 2 0) + q1 • (L 0 2 * L 1 0 * L 2 1)

/-- Definitional expansion of `ReflectionEquation.gpsElement3`. -/
theorem gpsElement3_def {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) :
    gpsElement3 q L =
      let lam : R₀ := (q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)
      let q1 : R₀ := ((q⁻¹ : R₀ˣ) : R₀); let q2 : R₀ := q1 ^ 2; let q3 : R₀ := q1 ^ 3
      gpsElement2Sub q L * (L 2 2 - (lam * q1) • L 1 1 - (lam * q3) • L 0 0) -
        L 0 0 * L 1 2 * L 2 1 - q2 • ((L 1 1 - (lam * q1) • L 0 0) * L 0 2 * L 2 0) +
        q2 • (L 0 1 * L 1 2 * L 2 0) + q1 • (L 0 2 * L 1 0 * L 2 1) := by
  rfl

open LPoly NCPoly in
private def gpsElement2SubPoly9 : NCPoly9 :=
  subPoly (subPoly (term2 one 0 1) (term2 one 3 6)) (term2 (mul lam (qPow (-1))) 0 0)

open LPoly NCPoly in
private def gpsElement3RawPoly : NCPoly9 :=
  let lq1 := mul lam (qPow (-1)); let lq3 := mul lam (qPow (-3))
  let d2 := subPoly (subPoly (var 2) (scalePoly lq1 (var 1))) (scalePoly lq3 (var 0))
  addPoly (addPoly (subPoly (subPoly (mulPoly gpsElement2SubPoly9 d2)
    (mulPoly (mulPoly (var 0) (var 4)) (var 7)))
    (scalePoly (qPow (-2)) (mulPoly (mulPoly (subPoly (var 1) (scalePoly lq1 (var 0))) (var 5))
      (var 8))))
    (scalePoly (qPow (-2)) (mulPoly (mulPoly (var 3) (var 4)) (var 8))))
    (scalePoly (qPow (-1)) (mulPoly (mulPoly (var 5) (var 6)) (var 7)))

private def gpsElement3NormPoly : NCPoly9 :=
  [ ([0, 0, 0], [(-6, 1), (-4, -2), (-2, 1)]), ([0, 0, 1], [(-4, 2), (-2, -3), (0, 1)]),
    ([0, 0, 2], [(-2, 1), (0, -1)]), ([0, 1, 1], [(-2, 1), (0, -1)]), ([0, 1, 2], [(0, 1)]),
    ([0, 3, 6], [(-4, -1), (-2, 1)]), ([0, 4, 7], [(0, -1)]),
    ([0, 5, 8], [(-4, -1), (-2, 1)]), ([1, 3, 6], [(-2, -1), (0, 1)]),
    ([1, 5, 8], [(-2, -1)]), ([2, 3, 6], [(0, -1)]), ([3, 4, 8], [(-2, 1)]),
    ([5, 6, 7], [(-1, 1)]) ]

private theorem eval_gpsElement3NormPoly {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) (hL : L.IsReflectionMatrix q) :
    NCPoly.eval q (vars3 L) gpsElement3NormPoly = gpsElement3 q L := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have hnorm : NCPoly9.normPoly 4 (NCPoly9.subPoly gpsElement3NormPoly gpsElement3RawPoly) = [] :=
    by decide
  have heq := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules 4 _ hnorm
  rw [NCPoly9.subPoly_def, NCPoly9.eval_def, NCPoly.eval_subPoly, sub_eq_zero] at heq
  rw [heq]
  simp only [gpsElement3RawPoly, gpsElement2SubPoly9, NCPoly.eval_addPoly,
    NCPoly.eval_subPoly, NCPoly.eval_mulPoly, NCPoly.eval_scalePoly, NCPoly.eval_var,
    NCPoly.eval_term2, LPoly.eval_mul, LPoly.eval_one, LPoly.eval_lam,
    LPoly.eval_qPow_neg_three, LPoly.eval_qPow_neg_two, LPoly.eval_qPow_neg_one, one_smul]
  rfl

private def qExteriorTopPoly3 (idx : Fin 3 → Fin 3) : NCPoly9 :=
  match (idx 0).val, (idx 1).val, (idx 2).val with
  | 0, 1, 2 => [([], LPoly.one)]
  | 0, 2, 1 => [([], LPoly.neg (LPoly.qPow 1))]
  | 1, 0, 2 => [([], LPoly.neg (LPoly.qPow 1))]
  | 1, 2, 0 => [([], LPoly.qPow 2)]
  | 2, 0, 1 => [([], LPoly.qPow 2)]
  | 2, 1, 0 => [([], LPoly.neg (LPoly.qPow 3))]
  | _, _, _ => []

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

private theorem eval_qExteriorTopPoly3 {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (g : Fin 9 → A) :
    (fun idx ↦ NCPoly.eval q g (qExteriorTopPoly3 idx)) = qExteriorTop q 3 := by
  ext idx
  let s0 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs0 : permInvCount s0 = 1 := by
    simpa [s0] using permInvCount_mul_adj_swap_of_lt (1 : Equiv.Perm (Fin 3)) 0 (by decide)
      (by decide)
  have hs1 : permInvCount s1 = 1 := by
    simpa [s1] using permInvCount_mul_adj_swap_of_lt (1 : Equiv.Perm (Fin 3)) 1 (by decide)
      (by decide)
  have hs01 : permInvCount (s0 * s1) = 2 := by
    have hlt : s0 1 < s0 2 := by decide
    simpa [s1, hs0] using permInvCount_mul_adj_swap_of_lt s0 1 (by decide) hlt
  have hs10 : permInvCount (s1 * s0) = 2 := by
    have hlt : s1 0 < s1 1 := by decide
    simpa [s0, hs1] using permInvCount_mul_adj_swap_of_lt s1 0 (by decide) hlt
  have hs010 : permInvCount ((s0 * s1) * s0) = 3 := by
    have hlt : (s0 * s1) 0 < (s0 * s1) 1 := by decide
    simpa [s0, hs01] using permInvCount_mul_adj_swap_of_lt (s0 * s1) 0 (by decide) hlt
  have hidx : idx = fun i : Fin 3 ↦ if i = 0 then idx 0 else if i = 1 then idx 1 else idx 2 := by
    funext i; fin_cases i <;> rfl
  rcases fin3_cases (idx 0) with h0 | h0 | h0 <;>
    rcases fin3_cases (idx 1) with h1 | h1 | h1 <;>
    rcases fin3_cases (idx 2) with h2 | h2 | h2
  all_goals
    try (
      have hni : ¬Function.Injective idx := fun h ↦ absurd (h (h0.trans h1.symm)) (by decide)
      rw [qExteriorTop_of_not_injective q hni]
      simp [qExteriorTopPoly3, h0, h1, h2])
  all_goals
    try (
      have hni : ¬Function.Injective idx := fun h ↦ absurd (h (h0.trans h2.symm)) (by decide)
      rw [qExteriorTop_of_not_injective q hni]
      simp [qExteriorTopPoly3, h0, h1, h2])
  all_goals
    try (
      have hni : ¬Function.Injective idx := fun h ↦ absurd (h (h1.trans h2.symm)) (by decide)
      rw [qExteriorTop_of_not_injective q hni]
      simp [qExteriorTopPoly3, h0, h1, h2])
  · have hlhs : NCPoly.eval q g (qExteriorTopPoly3 idx) = 1 := by
      simp [qExteriorTopPoly3, h0, h1, h2]
    have hp : idx = id := by rw [hidx, h0, h1, h2]; funext i; fin_cases i <;> decide
    rw [hlhs, hp, qExteriorTop_id]
  · have hlhs : NCPoly.eval q g (qExteriorTopPoly3 idx) = (-(q : R₀)) ^ 1 • 1 := by
      simp [qExteriorTopPoly3, h0, h1, h2]
    have hp : idx = ⇑s1 := by rw [hidx, h0, h1, h2]; funext i; fin_cases i <;> decide
    rw [hlhs, hp, qExteriorTop_coe_perm, hs1]
  · have hlhs : NCPoly.eval q g (qExteriorTopPoly3 idx) = (-(q : R₀)) ^ 1 • 1 := by
      simp [qExteriorTopPoly3, h0, h1, h2]
    have hp : idx = ⇑s0 := by rw [hidx, h0, h1, h2]; funext i; fin_cases i <;> decide
    rw [hlhs, hp, qExteriorTop_coe_perm, hs0]
  · have hlhs : NCPoly.eval q g (qExteriorTopPoly3 idx) = (-(q : R₀)) ^ 2 • 1 := by
      simp [qExteriorTopPoly3, h0, h1, h2]
    have hp : idx = ⇑(s0 * s1) := by rw [hidx, h0, h1, h2]; funext i; fin_cases i <;> decide
    rw [hlhs, hp, qExteriorTop_coe_perm, hs01]
  · have hlhs : NCPoly.eval q g (qExteriorTopPoly3 idx) = (-(q : R₀)) ^ 2 • 1 := by
      simp [qExteriorTopPoly3, h0, h1, h2]
    have hp : idx = ⇑(s1 * s0) := by rw [hidx, h0, h1, h2]; funext i; fin_cases i <;> decide
    rw [hlhs, hp, qExteriorTop_coe_perm, hs10]
  · have hlhs : NCPoly.eval q g (qExteriorTopPoly3 idx) = (-(q : R₀)) ^ 3 • 1 := by
      have hp3 : qExteriorTopPoly3 idx = [([], LPoly.neg (LPoly.qPow 3))] := by
        simp [qExteriorTopPoly3, h0, h1, h2]
      rw [hp3, NCPoly.eval_cons, NCPoly.eval_nil, add_zero, NCPoly.evalWord_nil, LPoly.eval_neg,
        show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, LPoly.eval_qPow_nat q 3]
      congr 1; ring
    have hp : idx = ⇑((s0 * s1) * s0) := by rw [hidx, h0, h1, h2]; funext i; fin_cases i <;> decide
    rw [hlhs, hp, qExteriorTop_coe_perm, hs010]

/-- For every `3 × 3` reflection matrix `L`, the braided exterior quantum determinant
`quantumDet q L` equals `gpsElement3 q L`. -/
theorem quantumDet_fin_three {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) (hL : L.IsReflectionMatrix q) :
    quantumDet q L = gpsElement3 q L := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have hnorm : NCPoly9.normPoly 4
      (NCPoly9.subPoly (actBraidedProdPoly idx3 3 qExteriorTopPoly3 id)
        (NCPoly.scalePoly (LPoly.qPow 6) gpsElement3NormPoly)) = [] := by decide
  have heval := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules 4 _ hnorm
  rw [NCPoly9.subPoly_def, NCPoly9.eval_def, NCPoly.eval_subPoly, NCPoly.eval_scalePoly,
    show (6 : ℤ) = ((6 : ℕ) : ℤ) by rfl, LPoly.eval_qPow_nat q 6,
    eval_gpsElement3NormPoly q L hL, sub_eq_zero] at heval
  have hprod : NCPoly.eval q (vars3 L) (actBraidedProdPoly idx3 3 qExteriorTopPoly3 id) =
      actBraidedProd q L 3 (qExteriorTop q 3) id := by
    have h := congrFun (eval_actBraidedProdPoly idx3 q L (vars3 L) (vars3_idx3 L) 3
      qExteriorTopPoly3) id
    rwa [eval_qExteriorTopPoly3] at h
  rw [hprod] at heval
  have hq : ((q⁻¹ : R₀ˣ) : R₀) ^ 6 * (q : R₀) ^ 6 = 1 := by
    calc ((q⁻¹ : R₀ˣ) : R₀) ^ 6 * (q : R₀) ^ 6 = (((q⁻¹ : R₀ˣ) : R₀) * (q : R₀)) ^ 6 := by ring
      _ = 1 := by rw [Units.inv_mul, one_pow]
  rw [quantumDet_def, show 3 * (3 - 1) = 6 by rfl, heval, smul_smul, hq, one_smul]

private def gpsCommPoly (x : Fin 9) : NCPoly9 :=
  NCPoly9.subPoly (NCPoly9.mulPoly (NCPoly.var x) gpsElement3NormPoly)
    (NCPoly9.mulPoly gpsElement3NormPoly (NCPoly.var x))

private def gpsCommFuel : Fin 9 → ℕ
  | 0 => 3 | 1 => 4 | 2 => 4 | 3 => 5 | 4 => 6 | 5 => 8 | 6 => 4 | 7 => 5 | 8 => 6

private theorem gpsComm_norm_0 : NCPoly9.normPoly 3 (gpsCommPoly 0) = [] := by decide

private theorem gpsComm_norm_1 : NCPoly9.normPoly 4 (gpsCommPoly 1) = [] := by decide

private theorem gpsComm_norm_2 : NCPoly9.normPoly 4 (gpsCommPoly 2) = [] := by decide

private theorem gpsComm_norm_3 : NCPoly9.normPoly 5 (gpsCommPoly 3) = [] := by decide

private theorem gpsComm_norm_4 : NCPoly9.normPoly 6 (gpsCommPoly 4) = [] := by decide

private theorem gpsComm_norm_5 : NCPoly9.normPoly 8 (gpsCommPoly 5) = [] := by decide

private theorem gpsComm_norm_6 : NCPoly9.normPoly 4 (gpsCommPoly 6) = [] := by decide

private theorem gpsComm_norm_7 : NCPoly9.normPoly 5 (gpsCommPoly 7) = [] := by decide

private theorem gpsComm_norm_8 : NCPoly9.normPoly 6 (gpsCommPoly 8) = [] := by decide

private theorem gpsElement3_comm_norm (x : Fin 9) :
    NCPoly9.normPoly (gpsCommFuel x) (gpsCommPoly x) = [] := by
  fin_cases x
  · exact gpsComm_norm_0
  · exact gpsComm_norm_1
  · exact gpsComm_norm_2
  · exact gpsComm_norm_3
  · exact gpsComm_norm_4
  · exact gpsComm_norm_5
  · exact gpsComm_norm_6
  · exact gpsComm_norm_7
  · exact gpsComm_norm_8

/-- `gpsElement3 q L` commutes with every entry `L i j` of a `3 × 3` reflection matrix `L`. -/
theorem gpsElement3_commute {R₀ A : Type*} [CommRing R₀] [Ring A] [Algebra R₀ A]
    (q : R₀ˣ) (L : Matrix (Fin 3) (Fin 3) A) (hL : L.IsReflectionMatrix q) (i j : Fin 3) :
    L i j * gpsElement3 q L = gpsElement3 q L * L i j := by
  have hrules := pbw3_rules_of_isPyatovPBW3 q L
    ((Matrix.isReflectionMatrix_fin_three_iff_pbw q L).mp hL)
  have h := NCPoly9.eval_eq_zero_of_normPoly q (vars3 L) hrules (gpsCommFuel (idx3 i j)) _
    (gpsElement3_comm_norm (idx3 i j))
  simp only [gpsCommPoly, NCPoly9.subPoly_def, NCPoly9.mulPoly_def, NCPoly9.eval_def,
    NCPoly.eval_subPoly, NCPoly.eval_mulPoly, NCPoly.eval_var, vars3_idx3,
    eval_gpsElement3NormPoly q L hL, sub_eq_zero] at h
  exact h

/-- In `REAlgebra q 3`, `gpsElement3 q (REAlgebra.genMatrix q 3)` lies in the center. -/
theorem gpsElement3_mem_center {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    gpsElement3 q (REAlgebra.genMatrix q 3) ∈ Subalgebra.center R₀ (REAlgebra q 3) := by
  refine REAlgebra.mem_center_of_commute_gen q 3 _ fun i j ↦ ?_
  simpa using gpsElement3_commute q (REAlgebra.genMatrix q 3)
    (REAlgebra.isReflectionMatrix_genMatrix q 3) i j

/-- In `REAlgebra q 3`, `quantumDet q (REAlgebra.genMatrix q 3)` lies in the center. -/
theorem quantumDet_mem_center_fin_three {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    quantumDet q (REAlgebra.genMatrix q 3) ∈ Subalgebra.center R₀ (REAlgebra q 3) := by
  rw [quantumDet_fin_three q (REAlgebra.genMatrix q 3)
    (REAlgebra.isReflectionMatrix_genMatrix q 3)]
  exact gpsElement3_mem_center q

/-! ### 5. Quantum Torus Reflection Matrix Representations -/

private theorem qt_basis_smul_mul {R₀ : Type*} [CommRing R₀] (q : R₀ˣ)
    (c₁ c₂ : R₀) (a₁ b₁ a₂ b₂ : ℤ) :
    (c₁ • (QuantumTorus.basis a₁ b₁ : QuantumTorus q)) *
      (c₂ • (QuantumTorus.basis a₂ b₂ : QuantumTorus q)) =
      (c₁ * c₂ * ((q ^ (b₁ * a₂) : R₀ˣ) : R₀)) • QuantumTorus.basis (a₁ + a₂) (b₁ + b₂) := by
  rw [smul_mul_assoc, mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul, smul_smul]

/-- Explicit `3 × 3` reflection matrix representation over `QuantumTorus q` with invertible
upper-right entries `L 0 2`, `L 1 2` and `2 × 2` minor `L 0 2 * L 1 1 - q • (L 1 2 * L 0 1)` for
every unit `q : R₀ˣ`. -/
noncomputable def quantumTorusRep3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    Matrix (Fin 3) (Fin 3) (QuantumTorus q) :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 2 => QuantumTorus.basis (-1) 0 | 1, 1 => QuantumTorus.basis 2 0
    | 1, 2 => QuantumTorus.basis 0 1
    | 2, 1 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)
    | 2, 2 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0
    | _, _ => 0

/-- Definitional expansion of `ReflectionEquation.quantumTorusRep3`. -/
theorem quantumTorusRep3_def {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    quantumTorusRep3 q = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 2 => QuantumTorus.basis (-1) 0 | 1, 1 => QuantumTorus.basis 2 0
      | 1, 2 => QuantumTorus.basis 0 1
      | 2, 1 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)
      | 2, 2 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0
      | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem quantumTorusRep3_apply {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) (i j : Fin 3) :
    quantumTorusRep3 q i j = match i.val, j.val with
      | 0, 2 => QuantumTorus.basis (-1) 0 | 1, 1 => QuantumTorus.basis 2 0
      | 1, 2 => QuantumTorus.basis 0 1
      | 2, 1 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)
      | 2, 2 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0
      | _, _ => 0 := by
  rfl

private theorem qt_pbw_bp_l2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    (QuantumTorus.basis 0 1 : QuantumTorus q) * QuantumTorus.basis 2 0 =
      (q : R₀) ^ 2 • (QuantumTorus.basis 2 0 * QuantumTorus.basis 0 1) := by
  rw [QuantumTorus.basis_mul_basis, QuantumTorus.basis_mul_basis, smul_smul]
  simp

private theorem qt_pbw_bp_l3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    (QuantumTorus.basis 0 1 : QuantumTorus q) *
        ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0) =
      ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0) * QuantumTorus.basis 0 1 -
        (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) •
          (QuantumTorus.basis 2 0 * QuantumTorus.basis 0 1) := by
  have hq : (q : R₀) * ((q⁻¹ : R₀ˣ) : R₀) = 1 := Units.mul_inv q
  rw [mul_smul_comm, smul_mul_assoc]
  simp only [QuantumTorus.basis_mul_basis, mul_zero, one_mul, add_zero, zero_add, zpow_zero,
    Units.val_one, one_smul, smul_smul, zpow_two, Units.val_mul, ← sub_smul]
  congr 1
  linear_combination -((q : R₀) * ((q⁻¹ : R₀ˣ) : R₀)) * hq

private theorem qt_pbw_cp_bp {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    (QuantumTorus.basis (-1) 0 : QuantumTorus q) * QuantumTorus.basis 0 1 =
      (q : R₀) • (QuantumTorus.basis 0 1 * QuantumTorus.basis (-1) 0) := by
  rw [QuantumTorus.basis_mul_basis, QuantumTorus.basis_mul_basis, smul_smul]
  simp [Units.mul_inv]

private theorem qt_pbw_bm_l2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • (QuantumTorus.basis 4 (-1) : QuantumTorus q)) *
        QuantumTorus.basis 2 0 =
      ((q⁻¹ : R₀ˣ) : R₀) ^ 2 • (QuantumTorus.basis 2 0 *
        ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1))) := by
  rw [mul_smul_comm, smul_mul_assoc, QuantumTorus.basis_mul_basis, QuantumTorus.basis_mul_basis,
    smul_smul, smul_smul, show (-1 : ℤ) * 2 = -1 + -1 by rfl, zpow_add, zpow_neg_one,
    Units.val_mul, show (0 : ℤ) * 4 = 0 by rfl, zpow_zero, Units.val_one, one_smul]
  congr 1; ring

private theorem qt_pbw_bm_l3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • (QuantumTorus.basis 4 (-1) : QuantumTorus q)) *
        ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0) =
      ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0) *
          ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)) +
        (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀) ^ 3) •
          (QuantumTorus.basis 2 0 *
            ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1))) := by
  have hq : (q : R₀) * ((q⁻¹ : R₀ˣ) : R₀) = 1 := Units.mul_inv q
  rw [qt_basis_smul_mul, qt_basis_smul_mul, mul_smul_comm, QuantumTorus.basis_mul_basis, smul_smul,
    smul_smul, ← add_smul, show (-1 : ℤ) * 2 = -1 + -1 by rfl, zpow_add, zpow_neg_one,
    Units.val_mul, show (0 : ℤ) * 4 = 0 by rfl, zpow_zero, Units.val_one]
  congr 1
  linear_combination ((q⁻¹ : R₀ˣ) : R₀) ^ 6 * hq

private theorem qt_pbw_bm_bp {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • (QuantumTorus.basis 4 (-1) : QuantumTorus q)) *
        QuantumTorus.basis 0 1 =
      QuantumTorus.basis 0 1 * ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)) +
        (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) •
          (QuantumTorus.basis 2 0 * QuantumTorus.basis 2 0) -
        (((q : R₀) - ((q⁻¹ : R₀ˣ) : R₀)) * ((q⁻¹ : R₀ˣ) : R₀)) •
          (QuantumTorus.basis 2 0 * ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0)) := by
  have hq : (q : R₀) * ((q⁻¹ : R₀ˣ) : R₀) = 1 := Units.mul_inv q
  rw [smul_mul_assoc, mul_smul_comm, mul_smul_comm]
  simp only [QuantumTorus.basis_mul_basis, mul_zero, zero_mul, add_zero, zero_add, zpow_zero,
    Units.val_one, one_smul, smul_smul]
  rw [show (-1 : ℤ) + 1 = 0 by rfl, show (1 : ℤ) + (-1) = 0 by rfl, show (2 : ℤ) + 2 = 4 by rfl,
    show (1 : ℤ) * 4 = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, Units.val_pow_eq_pow_val,
    ← add_smul, ← sub_smul]
  congr 1
  linear_combination ((q : R₀) ^ 3 * ((q⁻¹ : R₀ˣ) : R₀) ^ 3 +
    (q : R₀) ^ 2 * ((q⁻¹ : R₀ˣ) : R₀) ^ 2 + (q : R₀) * ((q⁻¹ : R₀ˣ) : R₀) -
    ((q⁻¹ : R₀ˣ) : R₀) ^ 2) * hq

private theorem qt_pbw_bm_cp {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • (QuantumTorus.basis 4 (-1) : QuantumTorus q)) *
        QuantumTorus.basis (-1) 0 =
      (q : R₀) • (QuantumTorus.basis (-1) 0 *
        ((-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1))) := by
  rw [mul_smul_comm, smul_mul_assoc, QuantumTorus.basis_mul_basis, QuantumTorus.basis_mul_basis,
    smul_smul, smul_smul, show (-1 : ℤ) * (-1) = 1 by rfl, zpow_one,
    show (0 : ℤ) * 4 = 0 by rfl, zpow_zero, Units.val_one, one_smul]
  congr 1; ring

/-- `quantumTorusRep3 q` satisfies the quadratic Reflection Equation for every `q : R₀ˣ`. -/
theorem isReflectionMatrix_quantumTorusRep3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    (quantumTorusRep3 q).IsReflectionMatrix q := by
  rw [Matrix.isReflectionMatrix_fin_three_iff_pbw]
  refine ⟨⟨by simp, by simp, by simp⟩,
    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩,
    ⟨by simp,
      by simpa only [quantumTorusRep3_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          zero_mul, mul_zero, smul_zero, sub_zero, add_zero] using qt_pbw_bp_l2 q,
      by simpa only [quantumTorusRep3_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          zero_mul, mul_zero, smul_zero, sub_zero, add_zero] using qt_pbw_bp_l3 q,
      by simp⟩,
    ⟨by simp, by simp, by simp, by simp,
      by simpa only [quantumTorusRep3_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
        using qt_pbw_cp_bp q⟩,
    ⟨by simp, by simp, by simp, by simp, by simp⟩,
    ⟨by simp, by simp,
      by simpa only [quantumTorusRep3_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          zero_mul, mul_zero, smul_zero, sub_zero, add_zero] using qt_pbw_bm_l2 q,
      by simpa only [quantumTorusRep3_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          zero_mul, mul_zero, smul_zero, sub_zero, add_zero] using qt_pbw_bm_l3 q,
      by simp⟩,
    ⟨by simpa only [quantumTorusRep3_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        zero_mul, mul_zero, smul_zero, sub_zero, add_zero, zero_add] using qt_pbw_bm_bp q,
      by simpa only [quantumTorusRep3_apply, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
          zero_mul, mul_zero, smul_zero, sub_zero, add_zero] using qt_pbw_bm_cp q,
      by simp, by simp, by simp, by simp, by simp, by simp⟩⟩

/-- Entry `(0, 2)` of `quantumTorusRep3 q` is a unit in `QuantumTorus q`. -/
theorem isUnit_cp_quantumTorusRep3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    IsUnit (quantumTorusRep3 q 0 2) :=
  ⟨QuantumTorus.basisUnit (-1) 0, by simp⟩

/-- Entry `(1, 2)` of `quantumTorusRep3 q` is a unit in `QuantumTorus q`. -/
theorem isUnit_bp_quantumTorusRep3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    IsUnit (quantumTorusRep3 q 1 2) :=
  ⟨QuantumTorus.basisUnit 0 1, by simp⟩

/-- The upper-right `2 × 2` quantum minor `L 0 2 * L 1 1 - q • (L 1 2 * L 0 1)` of
`quantumTorusRep3 q` is a unit in `QuantumTorus q`. -/
theorem isUnit_schur2_quantumTorusRep3 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    IsUnit (quantumTorusRep3 q 0 2 * quantumTorusRep3 q 1 1 -
      (q : R₀) • (quantumTorusRep3 q 1 2 * quantumTorusRep3 q 0 1)) := by
  have h : quantumTorusRep3 q 0 2 * quantumTorusRep3 q 1 1 -
      (q : R₀) • (quantumTorusRep3 q 1 2 * quantumTorusRep3 q 0 1) =
      QuantumTorus.basis 1 0 := by simp
  rw [h]
  exact ⟨QuantumTorus.basisUnit 1 0, by simp⟩

/-- Explicit `2 × 2` reflection matrix representation over `QuantumTorus q` with invertible
upper-right entry `L 0 1` for every unit `q : R₀ˣ`. -/
noncomputable def quantumTorusRep2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    Matrix (Fin 2) (Fin 2) (QuantumTorus q) :=
  Matrix.of fun i j ↦ match i.val, j.val with
    | 0, 0 => QuantumTorus.basis 2 0 | 0, 1 => QuantumTorus.basis 0 1
    | 1, 0 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)
    | 1, 1 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0
    | _, _ => 0

/-- Definitional expansion of `ReflectionEquation.quantumTorusRep2`. -/
theorem quantumTorusRep2_def {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    quantumTorusRep2 q = Matrix.of fun i j ↦ match i.val, j.val with
      | 0, 0 => QuantumTorus.basis 2 0 | 0, 1 => QuantumTorus.basis 0 1
      | 1, 0 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)
      | 1, 1 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0
      | _, _ => 0 := by
  rfl

@[simp, grind =]
theorem quantumTorusRep2_apply {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) (i j : Fin 2) :
    quantumTorusRep2 q i j = match i.val, j.val with
      | 0, 0 => QuantumTorus.basis 2 0 | 0, 1 => QuantumTorus.basis 0 1
      | 1, 0 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 4)) • QuantumTorus.basis 4 (-1)
      | 1, 1 => (-(((q⁻¹ : R₀ˣ) : R₀) ^ 2)) • QuantumTorus.basis 2 0
      | _, _ => 0 := by
  rfl

/-- `quantumTorusRep2 q` satisfies the quadratic Reflection Equation for every `q : R₀ˣ`. -/
theorem isReflectionMatrix_quantumTorusRep2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    (quantumTorusRep2 q).IsReflectionMatrix q := by
  rw [Matrix.isReflectionMatrix_fin_two_iff_pbw]
  refine ⟨by simp,
    by simpa only [quantumTorusRep2_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      using qt_pbw_bp_l2 q,
    by simpa only [quantumTorusRep2_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      using qt_pbw_bp_l3 q,
    by simpa only [quantumTorusRep2_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      using qt_pbw_bm_l2 q,
    by simpa only [quantumTorusRep2_apply, Fin.isValue, Fin.val_zero, Fin.val_one]
      using qt_pbw_bm_l3 q,
    by simpa only [quantumTorusRep2_apply, Fin.isValue, Fin.val_zero, Fin.val_one, smul_sub,
      add_sub_assoc] using qt_pbw_bm_bp q⟩

/-- Entry `(0, 1)` of `quantumTorusRep2 q` is a unit in `QuantumTorus q`. -/
theorem isUnit_ap_quantumTorusRep2 {R₀ : Type*} [CommRing R₀] (q : R₀ˣ) :
    IsUnit (quantumTorusRep2 q 0 1) :=
  ⟨QuantumTorus.basisUnit 0 1, by simp⟩

end ReflectionEquation
