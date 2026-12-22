module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Combinatorics.Young.Partitions
public import TauCeti.RepresentationTheory.Symmetric.Specht.Character

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.GroupTheory.Perm.Support.Finset.Card
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.RepresentationTheory.Character
import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
import PaperLib.RepresentationTheory.SymmetricGroup.RoichmanRimHook
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.RepresentationTheory.CharacterTable.Values
import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Transposition Ratios and Finite-Range Strict Gaps for Symmetric Group Characters

This module establishes the two non-asymptotic ingredients needed for Roichman's (1996) uniform
character ratio bound:

1. **Sharp transposition character ratio bound** (`PaperLib.Roichman.abs_spechtChar_swap_div_le`,
   `PaperLib.Roichman.abs_spechtChar_div_le_of_support_two`): for every $n \ge 2$, $\mu \vdash n$,
   and transposition $\sigma = (u\,v) \in \mathfrak{S}_n$,
   $$\left|\frac{\chi^\mu(\sigma)}{\chi^\mu(1)}\right|
     \le \max\!\left(\frac{\mu_1}{n}, \frac{(\mu^{\mathsf{T}})_1}{n}\right).$$
2. **Strict character-ratio gap for $n \ge 5$**
   (`PaperLib.Roichman.abs_spechtChar_div_lt_one_of_five_le`):
   for every $n \ge 5$, every non-linear partition $\mu \notin \{(n), (1^n)\}$, and every
   non-identity permutation $\sigma \ne 1$,
   $$\left|\frac{\chi^\mu(\sigma)}{\chi^\mu(1)}\right| < 1.$$
   The proof applies the finite-group character bound and scalar-action equality case
   (`FDRep.norm_char_le_finrank`, `FDRep.exists_apply_eq_smul_of_norm_char_eq_finrank`) to
   `TauCeti.spechtModuleℂ μ`: equality $|\chi^\mu(\sigma)| = \chi^\mu(1)$ forces $\rho(\sigma)$
   to be a scalar multiple of the identity, making $\ker \rho$ a nontrivial normal subgroup of
   $\mathfrak{S}_n$ (as $Z(\mathfrak{S}_n) = 1$ for $n \ge 3$), hence containing $A_n$ by
   simplicity of $A_n$ ($n \ge 5$), contradicting character orthogonality against the trivial and
   sign characters.
3. **Uniform finite-range Roichman constant**
   (`PaperLib.Roichman.exists_pos_roichman_of_lt`): for any
   cutoff $N_0 \in \mathbb{N}$ and $q \in (0, 1)$, there exists $c_0 > 0$ such that Roichman's
   inequality holds with constants $(c_0, q)$ for all $5 \le n < N_0$.

## References

- Y. Roichman, *Upper bound on the characters of the symmetric groups*, Invent. Math. **125**
  (1996), 451–485.
-/

public section

open scoped BigOperators Nat

namespace PaperLib.Roichman

open TauCeti

/-! ### 1. Sharp Transposition Character Ratio Bound -/

private theorem rowLen_zero_le_card (D : YoungDiagram) : D.rowLen 0 ≤ D.card := by
  rw [D.card_eq_sum_range_rowLen le_rfl]
  rcases Nat.eq_zero_or_pos (D.colLen 0) with h0 | hpos
  · have hrow0 : D.rowLen 0 = 0 := by
      by_contra hne
      have hmem : (0, 0) ∈ D := YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
      have := YoungDiagram.mem_iff_lt_colLen.mp hmem
      omega
    omega
  · exact Finset.single_le_sum (f := D.rowLen) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hpos)

private theorem colLen_zero_le_card (D : YoungDiagram) : D.colLen 0 ≤ D.card := by
  simpa [YoungDiagram.rowLen_transpose, YoungDiagram.card_transpose] using
    rowLen_zero_le_card D.transpose

private theorem two_mul_sum_choose_two_rowLen_le (D : YoungDiagram) :
    2 * (∑ i ∈ Finset.range (D.colLen 0), (D.rowLen i).choose 2) ≤
      D.card * (D.rowLen 0 - 1) := by
  calc
    2 * (∑ i ∈ Finset.range (D.colLen 0), (D.rowLen i).choose 2)
      = ∑ i ∈ Finset.range (D.colLen 0), 2 * (D.rowLen i).choose 2 := by
          rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (D.colLen 0), D.rowLen i * (D.rowLen i - 1) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
    _ ≤ ∑ i ∈ Finset.range (D.colLen 0), D.rowLen i * (D.rowLen 0 - 1) := by
          refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
          exact Nat.sub_le_sub_right (D.rowLen_anti 0 i (Nat.zero_le i)) 1
    _ = (∑ i ∈ Finset.range (D.colLen 0), D.rowLen i) * (D.rowLen 0 - 1) := by
          rw [Finset.sum_mul]
    _ = D.card * (D.rowLen 0 - 1) := by
          rw [← D.card_eq_sum_range_rowLen le_rfl]

/-- **Sharp transposition character ratio bound**: for every $n \ge 2$, $\mu \vdash n$, and
distinct $u, v \in \mathrm{Fin}\,n$,
$|\chi^\mu((u\,v)) / \chi^\mu(1)| \le \max(\mu_1 / n, (\mu^{\mathsf{T}})_1 / n)$. -/
theorem abs_spechtChar_swap_div_le {n : ℕ} (hn : 2 ≤ n) (μ : n.Partition)
    {u v : Fin n} (huv : u ≠ v) :
    |(spechtChar μ (Equiv.swap u v) : ℝ) / (spechtChar μ 1 : ℝ)| ≤
      max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
        (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ)) := by
  set D := YoungDiagram.ofPartition μ
  have hDcard : D.card = n := YoungDiagram.card_ofPartition μ
  have hratioQ := spechtChar_swap_div_finrank_spechtModule μ huv
  have hratio : (spechtChar μ (Equiv.swap u v) : ℝ) / (spechtChar μ 1 : ℝ) =
      (D.contentSum : ℝ) / (n.choose 2 : ℝ) := by
    have hq := congrArg (Rat.cast (K := ℝ)) hratioQ
    rw [spechtChar_one]
    push_cast at hq ⊢
    exact hq
  rw [hratio, abs_div]
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos hn
  rw [abs_of_pos hch_pos, div_le_iff₀ hch_pos]
  let A : ℕ := ∑ i ∈ Finset.range (D.colLen 0), (D.rowLen i).choose 2
  let B : ℕ := ∑ j ∈ Finset.range (D.rowLen 0), (D.colLen j).choose 2
  have hcont : D.contentSum = (A : ℤ) - (B : ℤ) := by
    rw [D.contentSum_eq_sum_choose_sub_sum_choose]
    dsimp [A, B]
    push_cast
    rfl
  have hA : 2 * A ≤ n * (D.rowLen 0 - 1) := by
    simpa [hDcard] using two_mul_sum_choose_two_rowLen_le D
  have hB : 2 * B ≤ n * (D.colLen 0 - 1) := by
    have hBt := two_mul_sum_choose_two_rowLen_le D.transpose
    simpa [B, YoungDiagram.rowLen_transpose, YoungDiagram.colLen_transpose,
      YoungDiagram.card_transpose, hDcard] using hBt
  have h2ch : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self _).two_dvd]
  have hrow_le_n : D.rowLen 0 ≤ n := by
    have := rowLen_zero_le_card D; omega
  have hcol_le_n : D.colLen 0 ≤ n := by
    have := colLen_zero_le_card D; omega
  have hfrac_le : ∀ m : ℕ, m ≤ n →
      ((n : ℝ) * ((m - 1 : ℕ) : ℝ)) ≤ ((m : ℝ) / (n : ℝ)) * (2 * (n.choose 2 : ℝ)) := by
    intro m hm
    have h2chR : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have : (2 * n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast h2ch
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at this
      linarith
    rw [h2chR]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simp
    · rw [Nat.cast_sub hmpos, Nat.cast_one]
      have hmR : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have hmul : (m : ℝ) / (n : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) = (m : ℝ) * ((n : ℝ) - 1) := by
        field_simp
      rw [hmul]
      nlinarith
  have hAR : (A : ℝ) ≤ max ((D.rowLen 0 : ℝ) / (n : ℝ)) ((D.colLen 0 : ℝ) / (n : ℝ)) *
      (n.choose 2 : ℝ) := by
    have h1 : 2 * (A : ℝ) ≤ (n : ℝ) * ((D.rowLen 0 - 1 : ℕ) : ℝ) := by exact_mod_cast hA
    have h2 := hfrac_le (D.rowLen 0) hrow_le_n
    have h3 : ((D.rowLen 0 : ℝ) / (n : ℝ)) * (2 * (n.choose 2 : ℝ)) ≤
        max ((D.rowLen 0 : ℝ) / (n : ℝ)) ((D.colLen 0 : ℝ) / (n : ℝ)) * (2 * (n.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    linarith
  have hBR : (B : ℝ) ≤ max ((D.rowLen 0 : ℝ) / (n : ℝ)) ((D.colLen 0 : ℝ) / (n : ℝ)) *
      (n.choose 2 : ℝ) := by
    have h1 : 2 * (B : ℝ) ≤ (n : ℝ) * ((D.colLen 0 - 1 : ℕ) : ℝ) := by exact_mod_cast hB
    have h2 := hfrac_le (D.colLen 0) hcol_le_n
    have h3 : ((D.colLen 0 : ℝ) / (n : ℝ)) * (2 * (n.choose 2 : ℝ)) ≤
        max ((D.rowLen 0 : ℝ) / (n : ℝ)) ((D.colLen 0 : ℝ) / (n : ℝ)) * (2 * (n.choose 2 : ℝ)) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    linarith
  rw [hcont, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, abs_le]
  have hAnn : (0 : ℝ) ≤ (A : ℝ) := Nat.cast_nonneg A
  have hBnn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  constructor <;> linarith

/-- Character ratio bound for every permutation of support size `2`. -/
theorem abs_spechtChar_div_le_of_support_two {n : ℕ} (hn : 2 ≤ n) (μ : n.Partition)
    {σ : Equiv.Perm (Fin n)} (hcard : σ.supportFinset.card = 2) :
    |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
      max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
        (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ)) := by
  obtain ⟨u, v, huv, rfl⟩ := Equiv.Perm.card_supportFinset_eq_two.mp hcard
  exact abs_spechtChar_swap_div_le hn μ huv

/-! ### 2. Strict Character-Ratio Gap for `n ≥ 5` -/

/-- Invertibility of `|S_n|` in `ℂ` for character orthogonality. -/
private noncomputable instance instInvertibleCardPermℂ (n : ℕ) :
    Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

/-- For every `n`, partition `μ ⊢ n`, and permutation `σ`, `|χ^μ(σ) / χ^μ(1)| ≤ 1`. -/
theorem abs_spechtChar_div_le_one {n : ℕ} (μ : n.Partition) (σ : Equiv.Perm (Fin n)) :
    |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤ 1 := by
  have h1pos : (0 : ℝ) < (spechtChar μ 1 : ℝ) := by exact_mod_cast spechtChar_one_pos μ
  rw [abs_div, abs_of_pos h1pos, div_le_one h1pos]
  have hbd := FDRep.norm_char_le_finrank (spechtModuleℂ μ) σ
  rw [character_spechtModuleℂ_intCast, Complex.norm_intCast, finrank_spechtModuleℂ,
    ← Int.cast_natCast (R := ℝ), ← spechtChar_one] at hbd
  exact hbd

/-- **Strict character-ratio gap for $n \ge 5$**: for every $n \ge 5$, every non-linear partition
$\mu \notin \{(n), (1^n)\}$, and every non-identity permutation $\sigma \ne 1$,
$|\chi^\mu(\sigma) / \chi^\mu(1)| < 1$. -/
theorem abs_spechtChar_div_lt_one_of_five_le {n : ℕ} (hn : 5 ≤ n) (μ : n.Partition)
    (h1 : μ ≠ _root_.Nat.Partition.indiscrete n) (h2 : μ ≠ Nat.Partition.ones n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ≠ 1) :
    |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| < 1 := by
  refine lt_of_le_of_ne (abs_spechtChar_div_le_one μ σ) fun heq => ?_
  have h1pos : (0 : ℝ) < (spechtChar μ 1 : ℝ) := by exact_mod_cast spechtChar_one_pos μ
  rw [abs_div, abs_of_pos h1pos, div_eq_one_iff_eq h1pos.ne'] at heq
  have htr_norm : ‖(spechtModuleℂ μ).character σ‖ =
      (Module.finrank ℂ (spechtModuleℂ μ) : ℝ) := by
    rw [character_spechtModuleℂ_intCast, Complex.norm_intCast, heq, spechtChar_one,
      finrank_spechtModuleℂ]
    norm_cast
  obtain ⟨c, hc_pow, hρσ⟩ :=
    FDRep.exists_apply_eq_smul_of_norm_char_eq_finrank (spechtModuleℂ μ) htr_norm
  have hc_ne : c ≠ 0 := by
    intro h0
    have hord : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
    rw [h0, zero_pow hord] at hc_pow
    exact zero_ne_one hc_pow
  -- Let `N` be the kernel of `ρ` as a normal subgroup of `Perm (Fin n)`
  let N : Subgroup (Equiv.Perm (Fin n)) := (Representation.asGroupHom (spechtModuleℂ μ).ρ).ker
  have hmemN : ∀ g : Equiv.Perm (Fin n), g ∈ N ↔ (spechtModuleℂ μ).ρ g = 1 := fun g => by
    simp [N, MonoidHom.mem_ker, Representation.asGroupHom]
  -- `σ` commutes modulo `N` with every permutation, so commutators `[σ, τ]` lie in `N`
  have hcomm_mem : ∀ τ : Equiv.Perm (Fin n), σ * τ * σ⁻¹ * τ⁻¹ ∈ N := fun τ => by
    rw [hmemN, map_mul, map_mul, map_mul]
    have hρσ_inv : (spechtModuleℂ μ).ρ σ⁻¹ = c⁻¹ • 1 := by
      have h1' : (spechtModuleℂ μ).ρ σ * (spechtModuleℂ μ).ρ σ⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel, map_one]
      rw [hρσ] at h1'
      have := congrArg (c⁻¹ • ·) h1'
      simpa [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hc_ne] using this
    rw [hρσ, hρσ_inv]
    simp [smul_smul, ← map_mul, inv_mul_cancel₀ hc_ne]
  -- Since `σ ≠ 1` and `n ≥ 5`, find `τ` not commuting with `σ`
  have hnot_center : ∃ τ : Equiv.Perm (Fin n), σ * τ * σ⁻¹ * τ⁻¹ ≠ 1 := by
    have hex : ∃ a : Fin n, σ a ≠ a := by
      by_contra hall
      push Not at hall
      exact hσ (Equiv.ext hall)
    obtain ⟨a, ha⟩ := hex
    have hcard_pair : ({a, σ a} : Finset (Fin n)).card < Fintype.card (Fin n) := by
      have h1' : ({a, σ a} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      simp only [Fintype.card_fin]
      omega
    obtain ⟨b, _, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_pair
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
    refine ⟨Equiv.swap (σ a) b, fun hcomm => ?_⟩
    have heq' : σ * Equiv.swap (σ a) b = Equiv.swap (σ a) b * σ := by
      have := congrArg (· * Equiv.swap (σ a) b * σ) hcomm
      simpa [mul_assoc] using this
    have hval := congrArg (fun f : Equiv.Perm (Fin n) => f a) heq'
    simp only [Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne ha.symm (Ne.symm hb.1), Equiv.swap_apply_left] at hval
    exact hb.2 hval.symm
  obtain ⟨τ, hτ_ne⟩ := hnot_center
  have hnt : Nontrivial N :=
    ⟨⟨1, N.one_mem⟩, ⟨σ * τ * σ⁻¹ * τ⁻¹, hcomm_mem τ⟩, fun h =>
      hτ_ne (congrArg Subtype.val h).symm⟩
  have hAn_le : alternatingGroup (Fin n) ≤ N :=
    Equiv.Perm.alternatingGroup_le_of_normal (by simpa using hn) hnt
  -- Orthogonality against trivial (`indiscrete n`) and sign (`ones n`) characters
  have horth1 : ∑ g : Equiv.Perm (Fin n), (spechtChar μ g : ℂ) = 0 := by
    have h := FDRep.char_orthonormal (spechtModuleℂ μ)
      (spechtModuleℂ (_root_.Nat.Partition.indiscrete n))
    have hne : ¬ Nonempty (spechtModuleℂ μ ≅ spechtModuleℂ (_root_.Nat.Partition.indiscrete n)) :=
      fun hi => h1 ((spechtModuleℂ_iso_iff _ _).mp hi)
    simp only [hne, ↓reduceIte, character_spechtModuleℂ_intCast, spechtChar_indiscrete,
      Int.cast_one, mul_one] at h
    have hcard_ne : ((Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    exact (mul_eq_zero.mp h).resolve_left hcard_ne
  have horth2 : ∑ g : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign g : ℤ) : ℂ) * (spechtChar μ g : ℂ) = 0 := by
    have h := FDRep.char_orthonormal (spechtModuleℂ μ) (spechtModuleℂ (Nat.Partition.ones n))
    have hne : ¬ Nonempty (spechtModuleℂ μ ≅ spechtModuleℂ (Nat.Partition.ones n)) :=
      fun hi => h2 ((spechtModuleℂ_iso_iff _ _).mp hi)
    simp only [hne, ↓reduceIte, character_spechtModuleℂ_intCast, spechtChar_ones,
      map_inv] at h
    have hinv : ∀ g : Equiv.Perm (Fin n), ((Equiv.Perm.sign g)⁻¹ : ℤˣ) = Equiv.Perm.sign g :=
      fun g => by rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs <;> simp [hs]
    have hcard_ne : ((Nat.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    have hsum0 := (mul_eq_zero.mp h).resolve_left hcard_ne
    simpa only [hinv, mul_comm] using hsum0
  have hsumZ : ∑ g : Equiv.Perm (Fin n),
      (1 + (Equiv.Perm.sign g : ℤ)) * spechtChar μ g = 0 := by
    have hC : ((∑ g : Equiv.Perm (Fin n),
        (1 + (Equiv.Perm.sign g : ℤ)) * spechtChar μ g : ℤ) : ℂ) = 0 := by
      push_cast
      simp_rw [add_mul, one_mul]
      rw [Finset.sum_add_distrib, horth1, horth2, add_zero]
    exact_mod_cast hC
  have hterm_nn : ∀ g : Equiv.Perm (Fin n),
      0 ≤ (1 + (Equiv.Perm.sign g : ℤ)) * spechtChar μ g := fun g => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs
    · have hgA : g ∈ alternatingGroup (Fin n) := Equiv.Perm.mem_alternatingGroup.mpr hs
      have hρg : (spechtModuleℂ μ).ρ g = 1 := (hmemN g).mp (hAn_le hgA)
      have hcg : spechtChar μ g = spechtChar μ 1 := by
        have hcC : (spechtChar μ g : ℂ) = (spechtChar μ 1 : ℂ) := by
          rw [← character_spechtModuleℂ_intCast, ← character_spechtModuleℂ_intCast]
          change LinearMap.trace ℂ (spechtModuleℂ μ) ((spechtModuleℂ μ).ρ g) =
            LinearMap.trace ℂ (spechtModuleℂ μ) ((spechtModuleℂ μ).ρ 1)
          have hρ1 : (spechtModuleℂ μ).ρ 1 = 1 := map_one _
          rw [hρg, hρ1]
        exact_mod_cast hcC
      rw [hs, Units.val_one, hcg]
      have := spechtChar_one_pos μ
      omega
    · rw [hs]
      simp
  have hge : (1 + (Equiv.Perm.sign (1 : Equiv.Perm (Fin n)) : ℤ)) * spechtChar μ 1 ≤
      ∑ g : Equiv.Perm (Fin n), (1 + (Equiv.Perm.sign g : ℤ)) * spechtChar μ g :=
    Finset.single_le_sum (f := fun g : Equiv.Perm (Fin n) =>
      (1 + (Equiv.Perm.sign g : ℤ)) * spechtChar μ g)
      (fun g _ => hterm_nn g) (Finset.mem_univ 1)
  rw [hsumZ, map_one, Units.val_one] at hge
  have := spechtChar_one_pos μ
  omega

/-! ### 3. Uniform Finite-Range Roichman Constant -/

private theorem youngDiagram_eq_of_forall_rowLen_eq {D E : YoungDiagram}
    (h : ∀ i, D.rowLen i = E.rowLen i) : D = E :=
  le_antisymm (YoungDiagram.le_of_forall_rowLen_le fun i => (h i).le)
    (YoungDiagram.le_of_forall_rowLen_le fun i => (h i).ge)

/-- If `μ ⊢ n` with `μ ≠ indiscrete n` and `1 ≤ n`, then `(ofPartition μ).rowLen 0 < n`. -/
theorem rowLen_zero_ofPartition_lt_of_ne_indiscrete {n : ℕ} (hn : 1 ≤ n) {μ : n.Partition}
    (h1 : μ ≠ _root_.Nat.Partition.indiscrete n) :
    (YoungDiagram.ofPartition μ).rowLen 0 < n := by
  have hle : (YoungDiagram.ofPartition μ).rowLen 0 ≤ n := by
    have := rowLen_zero_le_card (YoungDiagram.ofPartition μ)
    rwa [YoungDiagram.card_ofPartition] at this
  refine lt_of_le_of_ne hle fun heq => h1 ?_
  have hcol1 : (YoungDiagram.ofPartition μ).colLen 0 ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hmem1 : (1, 0) ∈ YoungDiagram.ofPartition μ :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hrow1 : 1 ≤ (YoungDiagram.ofPartition μ).rowLen 1 := by
      have := YoungDiagram.mem_iff_lt_rowLen.mp hmem1; omega
    have hsum := (YoungDiagram.ofPartition μ).card_eq_sum_range_rowLen le_rfl
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range ((YoungDiagram.ofPartition μ).colLen 0) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_range]; rcases hx with rfl | rfl <;> omega
    have hge := Finset.sum_le_sum_of_subset hsub (f := (YoungDiagram.ofPartition μ).rowLen)
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ 1), ← hsum, YoungDiagram.card_ofPartition] at hge
    omega
  have hD : YoungDiagram.ofPartition μ =
      YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n) := by
    refine youngDiagram_eq_of_forall_rowLen_eq fun i => ?_
    rcases i with _ | i
    · rw [heq, YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts (by omega),
        Multiset.sort_singleton]
      rfl
    · have h0a : (YoungDiagram.ofPartition μ).rowLen (i + 1) = 0 := by
        by_contra hne
        have hmem : (i + 1, 0) ∈ YoungDiagram.ofPartition μ :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
      have h0b : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).rowLen (i + 1) =
          0 := by
        have hc := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
        by_contra hne
        have hmem : (i + 1, 0) ∈ YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n) :=
          YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
        have := YoungDiagram.mem_iff_lt_colLen.mp hmem
        omega
      rw [h0a, h0b]
  exact YoungDiagram.ofPartition_injective hD

/-- If `μ ⊢ n` with `μ ≠ ones n` and `1 ≤ n`, then `(ofPartition μ).colLen 0 < n`. -/
theorem colLen_zero_ofPartition_lt_of_ne_ones {n : ℕ} (hn : 1 ≤ n) {μ : n.Partition}
    (h2 : μ ≠ Nat.Partition.ones n) :
    (YoungDiagram.ofPartition μ).colLen 0 < n := by
  have hconj : μ.conjugate ≠ _root_.Nat.Partition.indiscrete n := by
    intro h
    apply h2
    have h1 := congrArg Nat.Partition.conjugate h
    rw [Nat.Partition.conjugate_conjugate] at h1
    rw [h1]
    exact YoungDiagram.ofPartition_injective (by
      rw [YoungDiagram.ofPartition_conjugate]
      refine youngDiagram_eq_of_forall_rowLen_eq fun i => ?_
      rw [YoungDiagram.rowLen_transpose]
      have hcol_ones : (YoungDiagram.ofPartition (Nat.Partition.ones n)).colLen 0 = n := by
        rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate]
      by_cases hi : i < n
      · have h1' : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).colLen i = 1 := by
          have hle := YoungDiagram.colLen_ofPartition_indiscrete_le_one n
          have hge :
              1 ≤ (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).colLen i := by
            have hrow0 : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).rowLen 0 =
                n := by
              rw [YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts (by omega),
                Multiset.sort_singleton]; rfl
            have hmem : (0, i) ∈ YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n) :=
              YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
            have := YoungDiagram.mem_iff_lt_colLen.mp hmem
            omega
          have hanti := (YoungDiagram.ofPartition
            (_root_.Nat.Partition.indiscrete n)).colLen_anti 0 i (Nat.zero_le i)
          omega
        have h2' : (YoungDiagram.ofPartition (Nat.Partition.ones n)).rowLen i = 1 := by
          have hle := YoungDiagram.rowLen_ofPartition_ones_le_one n i
          have hmem : (i, 0) ∈ YoungDiagram.ofPartition (Nat.Partition.ones n) :=
            YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
          have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          omega
        rw [h1', h2']
      · have h1' : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).colLen i = 0 := by
          have hrow0 : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).rowLen 0 =
              n := by
            rw [YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts (by omega),
              Multiset.sort_singleton]; rfl
          by_contra hne
          have hmem : (0, i) ∈ YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n) :=
            YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
          have := YoungDiagram.mem_iff_lt_rowLen.mp hmem
          omega
        have h2' : (YoungDiagram.ofPartition (Nat.Partition.ones n)).rowLen i = 0 := by
          by_contra hne
          have hmem : (i, 0) ∈ YoungDiagram.ofPartition (Nat.Partition.ones n) :=
            YoungDiagram.mem_iff_lt_rowLen.mpr (by omega)
          have := YoungDiagram.mem_iff_lt_colLen.mp hmem
          omega
        rw [h1', h2'])
  have hlt := rowLen_zero_ofPartition_lt_of_ne_indiscrete hn hconj
  simpa [YoungDiagram.ofPartition_conjugate, YoungDiagram.rowLen_transpose] using hlt

/-- **Uniform finite-range Roichman bound**: for any cutoff `N₀ : ℕ` and `0 < q < 1`, there exists
`c₀ > 0` such that Roichman's character ratio bound holds with `(c₀, q)` for all `5 ≤ n < N₀`. -/
theorem exists_pos_roichman_of_lt (N₀ : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ⦃n : ℕ⦄, 5 ≤ n → n < N₀ → ∀ (μ : n.Partition) (σ : Equiv.Perm (Fin n)),
        |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
          (max (max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
            (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))) q) ^
            (c₀ * (σ.supportFinset.card : ℝ)) := by
  classical
  let Idx := Σ m : Fin N₀, m.val.Partition × Equiv.Perm (Fin m.val)
  let base : ∀ {n : ℕ}, n.Partition → ℝ := fun {n} μ =>
    max (max (((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ))
      (((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ))) q
  let cand : Idx → ℝ := fun ⟨⟨n, _⟩, μ, σ⟩ =>
    if 5 ≤ n ∧ μ ≠ _root_.Nat.Partition.indiscrete n ∧ μ ≠ Nat.Partition.ones n ∧
        σ ≠ 1 ∧ spechtChar μ σ ≠ 0 then
      Real.log |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| /
        ((σ.supportFinset.card : ℝ) * Real.log (base μ))
    else 1
  have hcand_pos : ∀ x : Idx, 0 < cand x := by
    rintro ⟨⟨n, _⟩, μ, σ⟩
    dsimp [cand]
    split_ifs with h
    · rcases h with ⟨hn5, h1, h2, hσ, hchi⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hratio_pos : 0 < |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| := by
        rw [abs_pos]
        exact div_ne_zero (Int.cast_ne_zero.mpr hchi)
          (Int.cast_ne_zero.mpr (spechtChar_one_pos μ).ne')
      have hratio_lt1 : |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| < 1 :=
        abs_spechtChar_div_lt_one_of_five_le hn5 μ h1 h2 hσ
      have hnum_neg : Real.log |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| < 0 :=
        Real.log_neg hratio_pos hratio_lt1
      have hbase_pos : 0 < base μ := lt_of_lt_of_le hq0 (le_max_right _ _)
      have hrow_lt : ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]
        have hlt := rowLen_zero_ofPartition_lt_of_ne_indiscrete (n := n) (by omega) h1
        exact_mod_cast hlt
      have hcol_lt : ((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ) < 1 := by
        rw [div_lt_one hn_pos]
        have hlt := colLen_zero_ofPartition_lt_of_ne_ones (n := n) (by omega) h2
        exact_mod_cast hlt
      have hbase_lt1 : base μ < 1 := max_lt (max_lt hrow_lt hcol_lt) hq1
      have hlog_neg : Real.log (base μ) < 0 := Real.log_neg hbase_pos hbase_lt1
      have hsupp_pos : (0 : ℝ) < (σ.supportFinset.card : ℝ) := by
        have hne : σ.supportFinset.Nonempty := by
          rw [← Finset.ne_empty_iff_nonempty]
          intro hempty
          exact hσ (Equiv.Perm.supportFinset_eq_empty_iff.mp hempty)
        exact_mod_cast Finset.card_pos.mpr hne
      have hden_neg : (σ.supportFinset.card : ℝ) * Real.log (base μ) < 0 :=
        mul_neg_of_pos_of_neg hsupp_pos hlog_neg
      exact div_pos_of_neg_of_neg hnum_neg hden_neg
    · exact zero_lt_one
  let S : Finset ℝ := insert (1 : ℝ) (Finset.univ.image cand)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  have hc₀_pos : 0 < S.min' hS_ne := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.mp hy' with ⟨x, _, rfl⟩
      exact hcand_pos x
  refine ⟨S.min' hS_ne, hc₀_pos, fun {n} hn5 hnN μ σ => ?_⟩
  set c₀ := S.min' hS_ne
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hbase_pos : 0 < base μ := lt_of_lt_of_le hq0 (le_max_right _ _)
  by_cases h1 : μ = _root_.Nat.Partition.indiscrete n
  · subst h1
    have hrow0 : (YoungDiagram.ofPartition (_root_.Nat.Partition.indiscrete n)).rowLen 0 = n := by
      rw [YoungDiagram.rowLen_ofPartition, _root_.Nat.Partition.indiscrete_parts (by omega),
        Multiset.sort_singleton]; rfl
    have hbase_ge1 : (1 : ℝ) ≤ base (_root_.Nat.Partition.indiscrete n) := by
      refine le_trans ?_ (le_max_left _ _)
      refine le_trans ?_ (le_max_left _ _)
      rw [hrow0, div_self hn_pos.ne']
    have h1le : (1 : ℝ) ≤
        base (_root_.Nat.Partition.indiscrete n) ^ (c₀ * (σ.supportFinset.card : ℝ)) :=
      Real.one_le_rpow hbase_ge1 (mul_nonneg hc₀_pos.le (Nat.cast_nonneg _))
    exact (abs_spechtChar_div_le_one _ σ).trans h1le
  · by_cases h2 : μ = Nat.Partition.ones n
    · subst h2
      have hcol0 : (YoungDiagram.ofPartition (Nat.Partition.ones n)).colLen 0 = n := by
        rw [YoungDiagram.colLen_zero_ofPartition, Nat.Partition.ones_parts, Multiset.card_replicate]
      have hbase_ge1 : (1 : ℝ) ≤ base (Nat.Partition.ones n) := by
        refine le_trans ?_ (le_max_left _ _)
        refine le_trans ?_ (le_max_right _ _)
        rw [hcol0, div_self hn_pos.ne']
      have h1le : (1 : ℝ) ≤ base (Nat.Partition.ones n) ^ (c₀ * (σ.supportFinset.card : ℝ)) :=
        Real.one_le_rpow hbase_ge1 (mul_nonneg hc₀_pos.le (Nat.cast_nonneg _))
      exact (abs_spechtChar_div_le_one _ σ).trans h1le
    · by_cases hσ : σ = 1
      · subst hσ
        simp only [Equiv.Perm.supportFinset_one, Finset.card_empty, Nat.cast_zero, mul_zero,
          Real.rpow_zero]
        exact abs_spechtChar_div_le_one μ 1
      · by_cases hchi : spechtChar μ σ = 0
        · rw [hchi, Int.cast_zero, zero_div, abs_zero]
          exact Real.rpow_nonneg hbase_pos.le _
        · let x : Idx := ⟨⟨n, hnN⟩, (μ, σ)⟩
          have hx_mem : cand x ∈ S :=
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem cand (Finset.mem_univ x))
          have hc₀_le : c₀ ≤ cand x := Finset.min'_le S _ hx_mem
          have hcond : 5 ≤ n ∧ μ ≠ _root_.Nat.Partition.indiscrete n ∧
              μ ≠ Nat.Partition.ones n ∧ σ ≠ 1 ∧ spechtChar μ σ ≠ 0 :=
            ⟨hn5, h1, h2, hσ, hchi⟩
          simp only [x, cand, ite_eq_left hcond] at hc₀_le
          have hrow_lt : ((YoungDiagram.ofPartition μ).rowLen 0 : ℝ) / (n : ℝ) < 1 := by
            rw [div_lt_one hn_pos]
            have hlt := rowLen_zero_ofPartition_lt_of_ne_indiscrete (n := n) (by omega) h1
            exact_mod_cast hlt
          have hcol_lt : ((YoungDiagram.ofPartition μ).colLen 0 : ℝ) / (n : ℝ) < 1 := by
            rw [div_lt_one hn_pos]
            have hlt := colLen_zero_ofPartition_lt_of_ne_ones (n := n) (by omega) h2
            exact_mod_cast hlt
          have hlog_neg : Real.log (base μ) < 0 :=
            Real.log_neg hbase_pos (max_lt (max_lt hrow_lt hcol_lt) hq1)
          have hsupp_pos : (0 : ℝ) < (σ.supportFinset.card : ℝ) := by
            have hne : σ.supportFinset.Nonempty := by
              rw [← Finset.ne_empty_iff_nonempty]
              intro hempty
              exact hσ (Equiv.Perm.supportFinset_eq_empty_iff.mp hempty)
            exact_mod_cast Finset.card_pos.mpr hne
          have hden_neg : (σ.supportFinset.card : ℝ) * Real.log (base μ) < 0 :=
            mul_neg_of_pos_of_neg hsupp_pos hlog_neg
          have hmul : Real.log |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| ≤
              Real.log (base μ) * (c₀ * (σ.supportFinset.card : ℝ)) := by
            have h1' := mul_le_mul_of_nonpos_right hc₀_le hden_neg.le
            rw [div_mul_cancel₀ _ hden_neg.ne] at h1'
            linarith
          have hratio_pos : 0 < |(spechtChar μ σ : ℝ) / (spechtChar μ 1 : ℝ)| := by
            rw [abs_pos]
            exact div_ne_zero (Int.cast_ne_zero.mpr hchi)
              (Int.cast_ne_zero.mpr (spechtChar_one_pos μ).ne')
          rw [Real.rpow_def_of_pos hbase_pos]
          exact (Real.log_le_iff_le_exp hratio_pos).mp hmul

end PaperLib.Roichman
