/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.InformationTheory.Coding.ReedMuller.Projective
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Euclidean Duals of Projective Reed–Muller Codes

This module establishes S{\o}rensen's Euclidean duality theorem for projective Reed–Muller codes
$C_{n,k}^q = \mathrm{RM}_q^P(k, n)$ over a finite field $F = \mathbb{F}_q$ equipped with canonical
leftmost-`1` affine representatives (`ProjectiveReedMuller.stdRep`).

## Main Results

- `ProjectiveReedMuller.dotProduct_one_one_projectivization`:
  $\langle \mathbf{1}, \mathbf{1}\rangle = 1$ in $F$ on $\mathbb{P}^n(F)$ because
  $\lvert \mathbb{P}^n(F)\rvert = 1 + q + \dots + q^n \equiv 1 \pmod{\mathrm{char}(F)}$.
- `ProjectiveReedMuller.sum_monomial_stdRep_eq_zero`:
  $\sum_{P \in \mathbb{P}^n(F)} \mathrm{rep}(P)^e = 0$ for any exponent tuple
  $e \in \mathbb{N}^{n+1}$ with $0 < \sum_j e_j \le n(q - 1)$ and $(q - 1) \mid \sum_j e_j$.
- `ProjectiveReedMuller.one_mem_euclideanDual_code_of_dvd` and
  `ProjectiveReedMuller.one_notMem_code_of_dvd_self`: $\mathbf{1} \in (C_{n,k}^q)^\perp$ and
  $\mathbf{1} \notin C_{n,k}^q$ whenever $1 \le k \le n(q - 1)$ and $(q - 1) \mid k$.
- `ProjectiveReedMuller.euclideanDual_code_of_not_dvd`:
  $(C_{n,k}^q)^\perp = C_{n, n(q-1) - k}^q$ for $1 \le k \le n(q - 1)$ with $(q - 1) \nmid k$.
- `ProjectiveReedMuller.euclideanDual_code_of_dvd`:
  $(C_{n,k}^q)^\perp = \mathrm{span}_F\{\mathbf{1}\} \sqcup C_{n, n(q-1) - k}^q$ for
  $1 \le k \le n(q - 1)$ with $(q - 1) \mid k$.

## References

- A. B. S{\o}rensen, *Projective Reed-Muller codes*, IEEE Trans. Inform. Theory **37** (1991),
  no. 6, 1567–1576.
* Nathan Kaplan, Jon-Lark Kim, *Hulls of Projective Reed-Muller Codes*, arXiv:2406.04757 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProjectiveReedMuller

open scoped BigOperators

section MonomialVanishing

variable {F : Type*} [Field F]

/-- On `ℙ^n(F)` over a finite field `F`, the Euclidean self-inner product of the all-ones vector
`1` equals `1`, since `|ℙ^n(F)| = 1 + q + ... + q^n ≡ 1 (mod char F)`. -/
theorem dotProduct_one_one_projectivization [Finite F] (n : ℕ)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    dotProduct (1 : Projectivization F (Fin (n + 1) → F) → F) 1 = 1 := by
  let _ : Fintype F := Fintype.ofFinite F
  simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [card_projectivization_fin_eq_geom_sum, Finset.sum_range_succ']
  push_cast
  have hcard : (Fintype.card F : F) = 0 := Nat.cast_card_eq_zero F
  simp [hcard]

private def firstPosIdx {m : ℕ} (e : Fin m → ℕ) (he : 0 < ∑ j : Fin m, e j) : Fin m :=
  (Finset.univ.filter fun j ↦ 0 < e j).min' (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hz : ∀ j : Fin m, e j = 0 := by
      intro j
      have hj : j ∉ Finset.univ.filter fun j ↦ 0 < e j := by simp [hemp]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hj
      exact hj
    have hsum0 : ∑ j : Fin m, e j = 0 := Finset.sum_eq_zero fun j _ ↦ hz j
    omega)

private theorem firstPosIdx_pos {m : ℕ} (e : Fin m → ℕ) (he : 0 < ∑ j : Fin m, e j) :
    0 < e (firstPosIdx e he) := by
  have hmem : firstPosIdx e he ∈ Finset.univ.filter fun j ↦ 0 < e j := Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

private theorem eq_zero_of_lt_firstPosIdx {m : ℕ} (e : Fin m → ℕ) (he : 0 < ∑ j : Fin m, e j)
    {j : Fin m} (hj : j < firstPosIdx e he) : e j = 0 := by
  by_contra hne
  have hmem : j ∈ Finset.univ.filter fun l ↦ 0 < e l :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, Nat.pos_of_ne_zero hne⟩
  exact not_lt_of_ge (Finset.min'_le _ j hmem) hj

/-- Any monomial `∏ j, stdRep P j ^ e j` whose total degree satisfies `0 < ∑ j, e j ≤ n(q - 1)`
and `(q - 1) ∣ ∑ j, e j` sums to `0` over `ℙ^n(F)`. -/
theorem sum_monomial_stdRep_eq_zero [Fintype F] [DecidableEq F] {n : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))] (e : Fin (n + 1) → ℕ)
    (he_pos : 0 < ∑ j : Fin (n + 1), e j)
    (he_le : ∑ j : Fin (n + 1), e j ≤ n * (Fintype.card F - 1))
    (he_dvd : (Fintype.card F - 1) ∣ ∑ j : Fin (n + 1), e j) :
    ∑ P : Projectivization F (Fin (n + 1) → F), (∏ j : Fin (n + 1), stdRep P j ^ e j) = 0 := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F - 1 := by omega
  rw [sum_monomial_stdRep_eq]
  let term : Fin (n + 1) → F := fun i ↦
    (∏ j ∈ Finset.univ.filter (· < i), (0 : F) ^ e j) *
      ∏ t : Fin (n - i), (∑ α : F, α ^ e ⟨i + 1 + t, by omega⟩)
  change ∑ i : Fin (n + 1), term i = 0
  let r : Fin (n + 1) := firstPosIdx e he_pos
  have hr_pos : 0 < e r := firstPosIdx_pos e he_pos
  have hr_zero : ∀ j < r, e j = 0 := fun j hj ↦ eq_zero_of_lt_firstPosIdx e he_pos hj
  have hterm_gt : ∀ i : Fin (n + 1), r < i → term i = 0 := by
    intro i hri
    dsimp [term]
    have hmem : r ∈ Finset.univ.filter (· < i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, hri⟩
    have hz : (∏ j ∈ Finset.univ.filter (· < i), (0 : F) ^ e j) = 0 :=
      Finset.prod_eq_zero hmem (zero_pow (Nat.ne_of_gt hr_pos))
    rw [hz, zero_mul]
  have hterm_lt_pred : ∀ i : Fin (n + 1), (i : ℕ) + 1 < (r : ℕ) → term i = 0 := by
    intro i hir
    dsimp [term]
    let t0 : Fin (n - i) := ⟨0, by omega⟩
    have hidx0 : (⟨(i : ℕ) + 1 + (t0 : ℕ), by omega⟩ : Fin (n + 1)) < r := by
      simp only [t0, add_zero]
      exact hir
    have he0 : e ⟨(i : ℕ) + 1 + (t0 : ℕ), by omega⟩ = 0 := hr_zero _ hidx0
    have hsum0 : (∑ α : F, α ^ e ⟨(i : ℕ) + 1 + (t0 : ℕ), by omega⟩) = 0 := by
      rw [he0]
      simp [Nat.cast_card_eq_zero]
    have hprod0 : ∏ t : Fin (n - i), (∑ α : F, α ^ e ⟨i + 1 + t, by omega⟩) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t0) hsum0
    rw [hprod0, mul_zero]
  by_cases hr0 : (r : ℕ) = 0
  · refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0
      dsimp [term]
      have hr_eq0 : r = 0 := Fin.ext hr0
      have he0_pos : 0 < e 0 := by simpa [hr_eq0] using hr_pos
      have htail_lt : ∑ t : Fin n, e ⟨1 + t, by omega⟩ < n * (Fintype.card F - 1) := by
        have hsum_split : ∑ j : Fin (n + 1), e j = e 0 + ∑ t : Fin n, e ⟨1 + t, by omega⟩ := by
          rw [Fin.sum_univ_succ]
          congr 1
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 1; ext; dsimp; omega
        omega
      have hex_lt : ∃ t : Fin n, e ⟨1 + t, by omega⟩ < Fintype.card F - 1 := by
        by_contra hall
        push Not at hall
        have hconst : ∑ _t : Fin n, (Fintype.card F - 1) = n * (Fintype.card F - 1) := by simp
        have hge : ∑ _t : Fin n, (Fintype.card F - 1) ≤ ∑ t : Fin n, e ⟨1 + t, by omega⟩ :=
          Finset.sum_le_sum fun t _ ↦ hall t
        omega
      obtain ⟨t0, ht0⟩ := hex_lt
      have hsum_t0 : (∑ α : F, α ^ e ⟨1 + t0, by omega⟩) = 0 := by
        rw [sum_pow_field_eq_ite]
        exact ite_eq_right_iff.mpr fun h ↦ by
          have := Nat.le_of_dvd h.1 h.2
          omega
      have hprod0 : ∏ t : Fin n, (∑ α : F, α ^ e ⟨1 + t, by omega⟩) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t0) hsum_t0
      change (∏ j ∈ Finset.univ.filter (· < (0 : Fin (n + 1))), (0 : F) ^ e j) *
        (∏ t : Fin n, (∑ α : F, α ^ e ⟨1 + t, by omega⟩)) = 0
      rw [hprod0, mul_zero]
    · have hri : r < i := by
        have : (i : ℕ) ≠ 0 := fun h ↦ hi0 (Fin.ext h)
        change (r : ℕ) < (i : ℕ)
        omega
      exact hterm_gt i hri
  · let s : Fin (n + 1) := ⟨(r : ℕ) - 1, by omega⟩
    have hs_succ : (s : ℕ) + 1 = (r : ℕ) := by dsimp [s]; omega
    have hsr : s < r := by change (s : ℕ) < (r : ℕ); omega
    have hsplit_sum : ∑ i : Fin (n + 1), term i = term s + term r := by
      have huniv : (Finset.univ : Finset (Fin (n + 1))) =
          ({s, r} : Finset (Fin (n + 1))) ∪ (Finset.univ.filter fun i ↦ i ≠ s ∧ i ≠ r) := by
        ext i
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_filter, true_and, true_iff]
        tauto
      have hdisj : Disjoint ({s, r} : Finset (Fin (n + 1)))
          (Finset.univ.filter fun i ↦ i ≠ s ∧ i ≠ r) := by
        rw [Finset.disjoint_left]
        intro i h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter] at h1 h2
        tauto
      rw [huniv, Finset.sum_union hdisj, Finset.sum_pair (ne_of_lt hsr)]
      have hrest : ∑ i ∈ (Finset.univ.filter fun i ↦ i ≠ s ∧ i ≠ r), term i = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        obtain ⟨_, hnes, hner⟩ := Finset.mem_filter.mp hi
        have hne1 : (i : ℕ) ≠ (s : ℕ) := fun h ↦ hnes (Fin.ext h)
        have hne2 : (i : ℕ) ≠ (r : ℕ) := fun h ↦ hner (Fin.ext h)
        rcases lt_or_gt_of_ne hne2 with hir | hri
        · exact hterm_lt_pred i (by omega)
        · exact hterm_gt i hri
      rw [hrest, add_zero]
    rw [hsplit_sum]
    by_cases hall_tail : ∀ t : Fin (n - r),
        0 < e ⟨(r : ℕ) + 1 + (t : ℕ), by omega⟩ ∧
          (Fintype.card F - 1) ∣ e ⟨(r : ℕ) + 1 + (t : ℕ), by omega⟩
    · have hsum_from_r : ∑ j : Fin (n + 1), e j =
          e r + ∑ t : Fin (n - r), e ⟨(r : ℕ) + 1 + (t : ℕ), by omega⟩ := by
        have hsp : (Finset.univ : Finset (Fin (n + 1))) =
            (Finset.univ.filter (· < r)) ∪ ({r} ∪ Finset.univ.filter (r < ·)) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            Finset.mem_singleton, Fin.ext_iff, true_iff]
          omega
        have hd1 : Disjoint (Finset.univ.filter (· < r)) ({r} ∪ Finset.univ.filter (r < ·)) := by
          rw [Finset.disjoint_left]
          intro j h1 h2
          simp only [Finset.mem_filter, Finset.mem_union,
            Finset.mem_singleton, Fin.ext_iff] at h1 h2
          omega
        have hd2 : Disjoint ({r} : Finset (Fin (n + 1))) (Finset.univ.filter (r < ·)) := by simp
        conv_lhs => rw [hsp]
        rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
        have hz : ∑ j ∈ Finset.univ.filter (· < r), e j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ hr_zero j (Finset.mem_filter.mp hj).2
        rw [hz, zero_add]
        congr 1
        refine Finset.sum_bij
          (fun (j : Fin (n + 1)) (hj : j ∈ Finset.univ.filter (r < ·)) ↦
            (⟨(j : ℕ) - ((r : ℕ) + 1), by
              have hgt : (r : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
              omega⟩ : Fin (n - r)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun j₁ hj₁ j₂ hj₂ h ↦ by
            have h1 : (r : ℕ) < (j₁ : ℕ) := (Finset.mem_filter.mp hj₁).2
            have h2 : (r : ℕ) < (j₂ : ℕ) := (Finset.mem_filter.mp hj₂).2
            have hv := congrArg Fin.val h
            dsimp at hv
            ext; omega)
          (fun t _ ↦ ⟨⟨(r : ℕ) + 1 + (t : ℕ), by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (r : ℕ) < _; dsimp; omega⟩,
            by ext; dsimp; omega⟩)
          (fun j hj ↦ by
            have hgt : (r : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
            have hfin :
                (⟨(r : ℕ) + 1 + ((j : ℕ) - ((r : ℕ) + 1)), by omega⟩ : Fin (n + 1)) = j := by
              ext; dsimp; omega
            nth_rw 1 [← hfin])
      have hdvd_tail : (Fintype.card F - 1) ∣
          ∑ t : Fin (n - r), e ⟨(r : ℕ) + 1 + (t : ℕ), by omega⟩ :=
        Finset.dvd_sum fun t _ ↦ (hall_tail t).2
      have hdvd_er : (Fintype.card F - 1) ∣ e r := by
        rw [hsum_from_r] at he_dvd
        exact (Nat.dvd_add_left hdvd_tail).mp he_dvd
      have hprod_r : ∏ t : Fin (n - r), (∑ α : F, α ^ e ⟨r + 1 + t, by omega⟩) =
          (-1 : F) ^ (n - r) := by
        have hfac : ∀ t : Fin (n - r), (∑ α : F, α ^ e ⟨r + 1 + t, by omega⟩) = -1 := by
          intro t
          rw [sum_pow_field_eq_ite]
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hall_tail t) hnot
        simp [hfac]
      have hterm_r : term r = (-1 : F) ^ (n - r) := by
        dsimp [term]
        have hpre : (∏ j ∈ Finset.univ.filter (· < r), (0 : F) ^ e j) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by rw [hr_zero j (Finset.mem_filter.mp hj).2, pow_zero]
        rw [hpre, one_mul, hprod_r]
      have hterm_s : term s = (-1 : F) ^ (n - s) := by
        dsimp [term]
        have hpre : (∏ j ∈ Finset.univ.filter (· < s), (0 : F) ^ e j) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            rw [hr_zero j (lt_trans (Finset.mem_filter.mp hj).2 hsr), pow_zero]
        rw [hpre, one_mul]
        have hfac_s : ∀ t : Fin (n - s), (∑ α : F, α ^ e ⟨s + 1 + t, by omega⟩) = -1 := by
          intro t
          rw [sum_pow_field_eq_ite]
          refine ite_eq_left_iff.mpr fun hnot ↦ absurd ?_ hnot
          rcases eq_or_ne (t : ℕ) 0 with ht0 | htne
          · have hfin : (⟨(s : ℕ) + 1 + (t : ℕ), by omega⟩ : Fin (n + 1)) = r := by
              ext; dsimp; omega
            rw [hfin]
            exact ⟨hr_pos, hdvd_er⟩
          · let t' : Fin (n - r) := ⟨(t : ℕ) - 1, by omega⟩
            have hfin : (⟨(s : ℕ) + 1 + (t : ℕ), by omega⟩ : Fin (n + 1)) =
                ⟨(r : ℕ) + 1 + (t' : ℕ), by omega⟩ := by
              ext; dsimp [t']; omega
            rw [hfin]
            exact hall_tail t'
        simp [hfac_s]
      rw [hterm_s, hterm_r]
      have hns : n - (s : ℕ) = (n - (r : ℕ)) + 1 := by omega
      rw [hns, pow_succ]
      ring
    · push Not at hall_tail
      obtain ⟨t0, ht0⟩ := hall_tail
      have hsum_t0 : (∑ α : F, α ^ e ⟨(r : ℕ) + 1 + (t0 : ℕ), by omega⟩) = 0 := by
        rw [sum_pow_field_eq_ite]
        refine ite_eq_right_iff.mpr fun h ↦ ?_
        exfalso
        obtain ⟨hpos, hdvd⟩ := h
        exact Nat.not_dvd_of_pos_of_lt hpos (lt_of_not_ge fun hge ↦ by omega) hdvd
      have hterm_r0 : term r = 0 := by
        dsimp [term]
        have hp : ∏ t : Fin (n - r), (∑ α : F, α ^ e ⟨r + 1 + t, by omega⟩) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t0) hsum_t0
        rw [hp, mul_zero]
      have hterm_s0 : term s = 0 := by
        dsimp [term]
        let t0' : Fin (n - s) := ⟨(t0 : ℕ) + 1, by omega⟩
        have hfin : (⟨(s : ℕ) + 1 + (t0' : ℕ), by omega⟩ : Fin (n + 1)) =
            ⟨(r : ℕ) + 1 + (t0 : ℕ), by omega⟩ := by
          ext; dsimp [t0']; omega
        have hp : ∏ t : Fin (n - s), (∑ α : F, α ^ e ⟨s + 1 + t, by omega⟩) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ t0') (by rw [hfin]; exact hsum_t0)
        rw [hp, mul_zero]
      rw [hterm_s0, hterm_r0, add_zero]

end MonomialVanishing

/-! ### 2. Orthogonality and S{\o}rensen's Euclidean dual theorem -/

section Duality

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- When `(q - 1) ∣ k` and `k ≤ n(q - 1)`, the all-ones vector `1` is orthogonal to every reduced
monomial basis codeword `projMonomialFun F b` of `code F n k`. -/
theorem dotProduct_one_projMonomialFun_eq_zero {n k : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    {b : Fin (n + 1) → ℕ} (hb : b ∈ reducedHomExponents (Fintype.card F) n k)
    (hkn : k ≤ n * (Fintype.card F - 1))
    (hdvd : (Fintype.card F - 1) ∣ k) :
    dotProduct (1 : Projectivization F (Fin (n + 1) → F) → F) (projMonomialFun F b) = 0 := by
  obtain ⟨_, hpos, hle, hmod⟩ := (mem_reducedHomExponents_iff).mp hb
  have hdvd_b : (Fintype.card F - 1) ∣ ∑ j : Fin (n + 1), b j :=
    Nat.dvd_iff_mod_eq_zero.mpr (hmod.trans (Nat.dvd_iff_mod_eq_zero.mp hdvd))
  simpa [dotProduct, projMonomialFun_apply] using
    sum_monomial_stdRep_eq_zero b hpos (hle.trans hkn) hdvd_b

/-- When `1 ≤ k ≤ n(q - 1)` and `(q - 1) ∣ k`, the all-ones vector `1` belongs to
`(code F n k).euclideanDual`. -/
theorem one_mem_euclideanDual_code_of_dvd {n k : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hk1 : 1 ≤ k) (hkn : k ≤ n * (Fintype.card F - 1))
    (hdvd : (Fintype.card F - 1) ∣ k) :
    (1 : Projectivization F (Fin (n + 1) → F) → F) ∈ (code F n k).euclideanDual := by
  rw [← span_projMonomialFun_eq_code F n hk1, Submodule.mem_euclideanDual_span]
  rintro _ ⟨b, hb, rfl⟩
  rw [dotProduct_comm]
  exact dotProduct_one_projMonomialFun_eq_zero hb hkn hdvd

/-- Whenever `1 ≤ m ≤ n(q - 1)` and `(q - 1) ∣ m`, the all-ones vector `1` does NOT belong to
`code F n m` (since `1 ∈ (code F n m).euclideanDual` while `⟨1, 1⟩ = 1 ≠ 0`). -/
theorem one_notMem_code_of_dvd_self {n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n * (Fintype.card F - 1))
    (hdvd : (Fintype.card F - 1) ∣ m) :
    (1 : Projectivization F (Fin (n + 1) → F) → F) ∉ code F n m := by
  classical
  let _ : Fintype (Projectivization F (Fin (n + 1) → F)) :=
    Fintype.ofEquiv _ (projCellEquiv F n)
  intro hmem
  have hdual := one_mem_euclideanDual_code_of_dvd hm1 hmn hdvd
  have hzero := Submodule.mem_euclideanDual.mp hdual _ hmem
  rw [dotProduct_one_one_projectivization] at hzero
  exact one_ne_zero hzero

/-- Remark 2.8 of Kaplan–Kim: for `1 ≤ k < n(q - 1)` with `(q - 1) ∣ k`, the all-ones vector `1`
does not belong to `code F n (n(q - 1) - k)`. -/
theorem one_notMem_code_of_dvd {n k : ℕ}
    (hkn : k < n * (Fintype.card F - 1))
    (hdvd : (Fintype.card F - 1) ∣ k) :
    (1 : Projectivization F (Fin (n + 1) → F) → F) ∉ code F n (n * (Fintype.card F - 1) - k) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdvd_sub : (Fintype.card F - 1) ∣ n * (Fintype.card F - 1) - k :=
    Nat.dvd_sub (dvd_mul_left _ _) hdvd
  have hm1 : 1 ≤ n * (Fintype.card F - 1) - k := by
    by_contra h0
    have heq : n * (Fintype.card F - 1) - k = 0 := by omega
    omega
  exact one_notMem_code_of_dvd_self hm1 (Nat.sub_le _ _) hdvd_sub

/-- At top order `k = n(q - 1)` (`1 ≤ n`), the all-ones vector `1` does not belong to
`code F n (n(q - 1))`. -/
theorem one_notMem_code_top {n : ℕ}
    (hn : 1 ≤ n) :
    (1 : Projectivization F (Fin (n + 1) → F) → F) ∉ code F n (n * (Fintype.card F - 1)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F - 1 := by omega
  have hm1 : 1 ≤ n * (Fintype.card F - 1) := Nat.mul_pos hn hq1
  exact one_notMem_code_of_dvd_self hm1 le_rfl (dvd_mul_left _ _)

/-- Orthogonality of two reduced monomial evaluations when `k + l ≤ n(q - 1)` and
`(q - 1) ∣ (k + l)`. -/
theorem dotProduct_projMonomialFun_eq_zero {n k l : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    {a b : Fin (n + 1) → ℕ}
    (ha : a ∈ reducedHomExponents (Fintype.card F) n k)
    (hb : b ∈ reducedHomExponents (Fintype.card F) n l)
    (hkl_le : k + l ≤ n * (Fintype.card F - 1))
    (hkl_dvd : (Fintype.card F - 1) ∣ k + l) :
    dotProduct (projMonomialFun F a) (projMonomialFun F b) = 0 := by
  obtain ⟨_, ha_pos, ha_le, ha_mod⟩ := (mem_reducedHomExponents_iff).mp ha
  obtain ⟨_, hb_pos, hb_le, hb_mod⟩ := (mem_reducedHomExponents_iff).mp hb
  have hsum_ab : ∑ j : Fin (n + 1), (a + b) j =
      (∑ j : Fin (n + 1), a j) + ∑ j : Fin (n + 1), b j :=
    Finset.sum_add_distrib
  have hpos_ab : 0 < ∑ j : Fin (n + 1), (a + b) j := by omega
  have hle_ab : ∑ j : Fin (n + 1), (a + b) j ≤ n * (Fintype.card F - 1) := by omega
  have hdvd_ab : (Fintype.card F - 1) ∣ ∑ j : Fin (n + 1), (a + b) j := by
    rw [Nat.dvd_iff_mod_eq_zero, hsum_ab, Nat.add_mod, ha_mod, hb_mod, ← Nat.add_mod]
    exact Nat.dvd_iff_mod_eq_zero.mp hkl_dvd
  have hprod : dotProduct (projMonomialFun F a) (projMonomialFun F b) =
      ∑ P : Projectivization F (Fin (n + 1) → F), (∏ j : Fin (n + 1), stdRep P j ^ (a + b) j) := by
    simp only [dotProduct, projMonomialFun_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  rw [hprod]
  exact sum_monomial_stdRep_eq_zero (a + b) hpos_ab hle_ab hdvd_ab

/-- Inclusion `code F n l ≤ (code F n k).euclideanDual` whenever `1 ≤ k`, `1 ≤ l`,
`k + l ≤ n(q - 1)`, and `(q - 1) ∣ (k + l)`. -/
theorem code_le_euclideanDual_of_add_le {n k l : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hk1 : 1 ≤ k) (hl1 : 1 ≤ l)
    (hkl_le : k + l ≤ n * (Fintype.card F - 1))
    (hkl_dvd : (Fintype.card F - 1) ∣ k + l) :
    code F n l ≤ (code F n k).euclideanDual := by
  rw [← span_projMonomialFun_eq_code F n hl1, Submodule.span_le]
  rintro _ ⟨b, hb, rfl⟩
  rw [SetLike.mem_coe, ← span_projMonomialFun_eq_code F n hk1, Submodule.mem_euclideanDual_span]
  rintro _ ⟨a, ha, rfl⟩
  exact dotProduct_projMonomialFun_eq_zero ha hb hkl_le hkl_dvd

private def residueClassSet (q n r : ℕ) : Finset (Fin (n + 1) → ℕ) :=
  (TauCeti.reducedExponents q (n + 1)).filter fun b ↦ (∑ j, b j) % (q - 1) = r % (q - 1)

omit [DecidableEq F] in
private theorem card_residueClassSet_erase_zero (n r : ℕ)
    [Fintype (Projectivization F (Fin (n + 1) → F))] :
    ((residueClassSet (Fintype.card F) n r).erase 0).card =
      Fintype.card (Projectivization F (Fin (n + 1) → F)) := by
  classical
  let q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hq1 : 1 ≤ q - 1 := by omega
  rw [card_projectivization_fin]
  have hsigma : (∑ i : Fin (n + 1), q ^ (n - i)) =
      Fintype.card (Σ i : Fin (n + 1), (Fin (n - i) → Fin q)) := by
    simp [Fintype.card_sigma]
  rw [hsigma]
  refine Finset.card_bij
    (fun b (hb : b ∈ (residueClassSet q n r).erase 0) ↦
      let hb_ne : b ≠ 0 := (Finset.mem_erase.mp hb).1
      let hsum_pos : 0 < ∑ j : Fin (n + 1), b j := by
        by_contra h0
        apply hb_ne
        ext j
        have hle := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        change b j = 0
        omega
      let i := firstPosIdx b hsum_pos
      ⟨i, fun t ↦ ⟨b ⟨i + 1 + t, by omega⟩, by
        have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).1
        exact (TauCeti.mem_reducedExponents_iff.mp hmem) _⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
    (fun ⟨i, β⟩ _ ↦ ?_)
  · obtain ⟨hb₁_ne, hb₁_mem⟩ := Finset.mem_erase.mp hb₁
    obtain ⟨hb₂_ne, hb₂_mem⟩ := Finset.mem_erase.mp hb₂
    obtain ⟨hb₁_red, hb₁_mod⟩ := Finset.mem_filter.mp hb₁_mem
    obtain ⟨hb₂_red, hb₂_mod⟩ := Finset.mem_filter.mp hb₂_mem
    have hsum₁_pos : 0 < ∑ j : Fin (n + 1), b₁ j := by
      by_contra h0; apply hb₁_ne; ext j
      have hle := Finset.single_le_sum (f := b₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      change b₁ j = 0; omega
    have hsum₂_pos : 0 < ∑ j : Fin (n + 1), b₂ j := by
      by_contra h0; apply hb₂_ne; ext j
      have hle := Finset.single_le_sum (f := b₂) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      change b₂ j = 0; omega
    have hi_eq : firstPosIdx b₁ hsum₁_pos = firstPosIdx b₂ hsum₂_pos := (Sigma.mk.inj heq).1
    set i := firstPosIdx b₁ hsum₁_pos
    have htail_eq : ∀ t : Fin (n - i),
        b₁ ⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩ = b₂ ⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩ := by
      intro t
      have hheq := (Sigma.mk.inj heq).2
      have hfn : (fun t : Fin (n - i) ↦ (⟨b₁ ⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩,
            (TauCeti.mem_reducedExponents_iff.mp hb₁_red) _⟩ : Fin q)) =
          fun t : Fin (n - i) ↦ (⟨b₂ ⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩,
            (TauCeti.mem_reducedExponents_iff.mp hb₂_red) _⟩ : Fin q) := by
        apply eq_of_heq
        refine hheq.trans (Function.hfunext (by rw [hi_eq]) fun t₁ t₂ ht ↦ ?_)
        have hm : n - ↑(firstPosIdx b₂ hsum₂_pos) = n - (i : ℕ) := by rw [hi_eq]
        have ht' : (t₁ : ℕ) = (t₂ : ℕ) := by
          generalize n - ↑(firstPosIdx b₂ hsum₂_pos) = l₁ at t₁ ht hm
          generalize n - (i : ℕ) = l₂ at t₂ ht hm
          subst hm; cases ht; rfl
        have hk_val : (firstPosIdx b₂ hsum₂_pos : ℕ) = (i : ℕ) := congrArg Fin.val hi_eq.symm
        apply heq_of_eq
        ext; dsimp; congr 1; ext; dsimp; omega
      exact congrArg Fin.val (congrFun hfn t)
    ext j
    by_cases hji : j < i
    · rw [eq_zero_of_lt_firstPosIdx b₁ hsum₁_pos hji,
        eq_zero_of_lt_firstPosIdx b₂ hsum₂_pos (hi_eq ▸ hji)]
    · by_cases hjeq : j = i
      · subst hjeq
        have hsum_split : ∀ u : Fin (n + 1) → ℕ, (∀ l < i, u l = 0) →
            ∑ l : Fin (n + 1), u l =
              u i + ∑ t : Fin (n - i), u ⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩ := by
          intro u hu
          have hsp : (Finset.univ : Finset (Fin (n + 1))) =
              (Finset.univ.filter (· < i)) ∪ ({i} ∪ Finset.univ.filter (i < ·)) := by
            ext l
            simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
              Finset.mem_singleton, Fin.ext_iff, true_iff]
            omega
          have hd1 : Disjoint (Finset.univ.filter (· < i)) ({i} ∪ Finset.univ.filter (i < ·)) := by
            rw [Finset.disjoint_left]
            intro l h1 h2
            simp only [Finset.mem_filter, Finset.mem_union,
              Finset.mem_singleton, Fin.ext_iff] at h1 h2
            omega
          have hd2 : Disjoint ({i} : Finset (Fin (n + 1))) (Finset.univ.filter (i < ·)) := by simp
          conv_lhs => rw [hsp]
          rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
          have hz : ∑ l ∈ Finset.univ.filter (· < i), u l = 0 :=
            Finset.sum_eq_zero fun l hl ↦ hu l (Finset.mem_filter.mp hl).2
          rw [hz, zero_add]
          congr 1
          refine Finset.sum_bij
            (fun (l : Fin (n + 1)) (hl : l ∈ Finset.univ.filter (i < ·)) ↦
              (⟨(l : ℕ) - ((i : ℕ) + 1), by
                have hgt : (i : ℕ) < (l : ℕ) := (Finset.mem_filter.mp hl).2
                omega⟩ : Fin (n - i)))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun l₁ hl₁ l₂ hl₂ h ↦ by
              have h1 : (i : ℕ) < (l₁ : ℕ) := (Finset.mem_filter.mp hl₁).2
              have h2 : (i : ℕ) < (l₂ : ℕ) := (Finset.mem_filter.mp hl₂).2
              have hv := congrArg Fin.val h; dsimp at hv; ext; omega)
            (fun t _ ↦ ⟨⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (i : ℕ) < _; dsimp; omega⟩,
              by ext; dsimp; omega⟩)
            (fun l hl ↦ by
              have hgt : (i : ℕ) < (l : ℕ) := (Finset.mem_filter.mp hl).2
              have hfin :
                  (⟨(i : ℕ) + 1 + ((l : ℕ) - ((i : ℕ) + 1)), by omega⟩ : Fin (n + 1)) = l := by
                ext; dsimp; omega
              nth_rw 1 [← hfin])
        have htail_sum : ∑ t : Fin (n - i), b₁ ⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩ =
            ∑ t : Fin (n - i), b₂ ⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩ :=
          Finset.sum_congr rfl fun t _ ↦ htail_eq t
        rw [hsum_split b₁ (fun l hl ↦ eq_zero_of_lt_firstPosIdx b₁ hsum₁_pos hl)] at hb₁_mod
        rw [hsum_split b₂ (fun l hl ↦ eq_zero_of_lt_firstPosIdx b₂ hsum₂_pos (hi_eq ▸ hl)),
          ← htail_sum] at hb₂_mod
        have hpos1 : 0 < b₁ i := firstPosIdx_pos b₁ hsum₁_pos
        have hpos2 : 0 < b₂ i := by
          have := firstPosIdx_pos b₂ hsum₂_pos
          simpa [i, hi_eq] using this
        have hlt1 := (TauCeti.mem_reducedExponents_iff.mp hb₁_red) i
        have hlt2 := (TauCeti.mem_reducedExponents_iff.mp hb₂_red) i
        have hmod12 : b₁ i ≡ b₂ i [MOD q - 1] :=
          Nat.ModEq.add_right_cancel' _ (hb₁_mod.trans hb₂_mod.symm)
        rcases le_total (b₁ i) (b₂ i) with hle | hle
        · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).mp hmod12
          obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hle
          rw [hk', Nat.add_sub_cancel_left] at hd
          rcases d with _ | d
          · simp at hd; omega
          · have hge : q - 1 ≤ (q - 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
            omega
        · obtain ⟨d, hd⟩ := (Nat.modEq_iff_dvd' hle).mp hmod12.symm
          obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le hle
          rw [hk', Nat.add_sub_cancel_left] at hd
          rcases d with _ | d
          · simp at hd; omega
          · have hge : q - 1 ≤ (q - 1) * (d + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos d)
            omega
      · have hgt : i < j := lt_of_le_of_ne (not_lt.mp hji) (Ne.symm hjeq)
        have hfin : (⟨(i : ℕ) + 1 + ((j : ℕ) - ((i : ℕ) + 1)), by omega⟩ : Fin (n + 1)) = j := by
          ext; dsimp; omega
        rw [← hfin]
        exact htail_eq ⟨(j : ℕ) - ((i : ℕ) + 1), by omega⟩
  · let S : ℕ := ∑ t : Fin (n - i), (β t : ℕ)
    let rem : ℕ := (r + (q - 1) - 1 - S % (q - 1)) % (q - 1)
    let a : ℕ := 1 + rem
    have hrem_lt : rem < q - 1 := Nat.mod_lt _ hq1
    have ha_pos : 0 < a := by omega
    have ha_lt : a < q := by omega
    let b : Fin (n + 1) → ℕ := fun j ↦
      if h1 : j < i then 0 else if h2 : j = i then a else
        (β ⟨(j : ℕ) - ((i : ℕ) + 1), by omega⟩ : ℕ)
    have hb_lt : ∀ j, b j < q := by
      intro j
      dsimp [b]
      split_ifs with h1 h2
      · omega
      · exact ha_lt
      · exact (β _).isLt
    have hb_ne : b ≠ 0 := by
      intro h0
      have hbi : b i = a := by simp [b]
      have hi0 := congrFun h0 i
      change b i = 0 at hi0
      omega
    have hsum_b : ∑ j : Fin (n + 1), b j = a + S := by
      have hsp : (Finset.univ : Finset (Fin (n + 1))) =
          (Finset.univ.filter (· < i)) ∪ ({i} ∪ Finset.univ.filter (i < ·)) := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
          Finset.mem_singleton, Fin.ext_iff, true_iff]
        omega
      have hd1 : Disjoint (Finset.univ.filter (· < i)) ({i} ∪ Finset.univ.filter (i < ·)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_singleton, Fin.ext_iff] at h1 h2
        omega
      have hd2 : Disjoint ({i} : Finset (Fin (n + 1))) (Finset.univ.filter (i < ·)) := by simp
      conv_lhs => rw [hsp]
      rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
      have hz : ∑ j ∈ Finset.univ.filter (· < i), b j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by simp [b, (Finset.mem_filter.mp hj).2]
      have hself : b i = a := by simp [b]
      rw [hz, zero_add, hself]
      congr 1
      refine Finset.sum_bij
        (fun (j : Fin (n + 1)) (hj : j ∈ Finset.univ.filter (i < ·)) ↦
          (⟨(j : ℕ) - ((i : ℕ) + 1), by
            have hgt : (i : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hj).2
            omega⟩ : Fin (n - i)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have h1 : (i : ℕ) < (j₁ : ℕ) := (Finset.mem_filter.mp hj₁).2
          have h2 : (i : ℕ) < (j₂ : ℕ) := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h; dsimp at hv; ext; omega)
        (fun t _ ↦ ⟨⟨(i : ℕ) + 1 + (t : ℕ), by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change (i : ℕ) < _; dsimp; omega⟩,
          by ext; dsimp; omega⟩)
        (fun j hj ↦ by
          have hgt : i < j := (Finset.mem_filter.mp hj).2
          have h1 : ¬(j < i) := not_lt_of_gt hgt
          have h2 : j ≠ i := ne_of_gt hgt
          simp [b, h1, h2])
    have ha_mod : (a + S) % (q - 1) = r % (q - 1) := by
      have hS_lt : S % (q - 1) < q - 1 := Nat.mod_lt _ hq1
      have h1 : (a + S) % (q - 1) = (a + S % (q - 1)) % (q - 1) :=
        (Nat.add_mod_mod a S (q - 1)).symm
      rw [h1]
      have hsum_eq : a + S % (q - 1) =
          (r + (q - 1) - 1 - S % (q - 1)) % (q - 1) + (S % (q - 1) + 1) := by
        dsimp [a, rem]; omega
      have hmod_add : ((r + (q - 1) - 1 - S % (q - 1)) % (q - 1) + (S % (q - 1) + 1)) % (q - 1) =
          ((r + (q - 1) - 1 - S % (q - 1)) + (S % (q - 1) + 1)) % (q - 1) :=
        Nat.mod_add_mod _ _ _
      rw [hsum_eq, hmod_add]
      have hcancel : (r + (q - 1) - 1 - S % (q - 1)) + (S % (q - 1) + 1) = r + (q - 1) := by
        omega
      rw [hcancel, Nat.add_mod_right]
    have hb_mem : b ∈ (residueClassSet q n r).erase 0 := by
      refine Finset.mem_erase.mpr ⟨hb_ne, Finset.mem_filter.mpr
        ⟨TauCeti.mem_reducedExponents_iff.mpr hb_lt, ?_⟩⟩
      rw [hsum_b]
      exact ha_mod
    refine ⟨b, hb_mem, ?_⟩
    have hsum_b_pos : 0 < ∑ j : Fin (n + 1), b j := by omega
    have hi_b : firstPosIdx b hsum_b_pos = i := by
      apply le_antisymm
      · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp [b, ha_pos]⟩)
      · by_contra hlt
        push Not at hlt
        have hz : b (firstPosIdx b hsum_b_pos) = 0 := by simp [b, hlt]
        exact absurd hz (Nat.ne_of_gt (firstPosIdx_pos b hsum_b_pos))
    dsimp only
    rcases hp :
      (⟨firstPosIdx b (by
          by_contra h0
          apply (Finset.mem_erase.mp hb_mem).1
          ext j
          have hle := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
          change b j = 0
          omega),
        fun t ↦ ⟨b ⟨↑(firstPosIdx b _) + 1 + ↑t, by omega⟩, by
          have hmem := (Finset.mem_filter.mp (Finset.mem_erase.mp hb_mem).2).1
          exact (TauCeti.mem_reducedExponents_iff.mp hmem) _⟩⟩ :
        Σ k : Fin (n + 1), Fin (n - k) → Fin q) with ⟨k, β'⟩
    have h1 := Sigma.mk.inj hp
    have hk' : k = i := h1.1.symm.trans hi_b
    subst hk'
    congr 1
    refine Function.hfunext (by rw [hi_b]) fun t₁ t₂ ht ↦ ?_
    have hk_val : (firstPosIdx b hsum_b_pos : ℕ) = (k : ℕ) := congrArg Fin.val hi_b
    have hval_eq : (t₁ : ℕ) = (t₂ : ℕ) := (Fin.heq_ext_iff (by omega)).mp ht
    apply heq_of_eq
    have hgt : k < (⟨↑(firstPosIdx b hsum_b_pos) + 1 + (t₁ : ℕ), by omega⟩ : Fin (n + 1)) := by
      change (k : ℕ) < _; dsimp; omega
    have hnot1 : ¬((⟨↑(firstPosIdx b hsum_b_pos) + 1 + (t₁ : ℕ), by omega⟩ : Fin (n + 1)) < k) :=
      not_lt_of_gt hgt
    have hnot2 : (⟨↑(firstPosIdx b hsum_b_pos) + 1 + (t₁ : ℕ), by omega⟩ : Fin (n + 1)) ≠ k :=
      ne_of_gt hgt
    ext
    dsimp only [b]
    split_ifs with h_lt
    · exact absurd h_lt hnot1
    · congr 1; congr 1; ext; dsimp
      have hk_val' :
          (firstPosIdx (fun j ↦ if h1 : j < k then 0 else if h2 : j = k then a else
            (β ⟨(j : ℕ) - ((k : ℕ) + 1), by omega⟩ : ℕ)) hsum_b_pos : ℕ) = (k : ℕ) := hk_val
      omega

private theorem mod_eq_of_add_mod_eq_zero {A B C m : ℕ} (hm : 0 < m)
    (h1 : (A + B) % m = 0) (h2 : (C + B) % m = 0) : A % m = C % m := by
  have hm1 : (A % m + B % m) % m = 0 := by rwa [← Nat.add_mod]
  have hm2 : (C % m + B % m) % m = 0 := by rwa [← Nat.add_mod]
  have hA_lt : A % m < m := Nat.mod_lt A hm
  have hB_lt : B % m < m := Nat.mod_lt B hm
  have hC_lt : C % m < m := Nat.mod_lt C hm
  rcases eq_or_lt_of_le (Nat.zero_le (B % m)) with hB0 | hBpos
  · rw [← hB0, add_zero, Nat.mod_mod] at hm1 hm2
    exact hm1.trans hm2.symm
  · have hdvd1 : m ∣ A % m + B % m := Nat.dvd_iff_mod_eq_zero.mpr hm1
    have hdvd2 : m ∣ C % m + B % m := Nat.dvd_iff_mod_eq_zero.mpr hm2
    have hle1 : m ≤ A % m + B % m := Nat.le_of_dvd (by omega) hdvd1
    have hle2 : m ≤ C % m + B % m := Nat.le_of_dvd (by omega) hdvd2
    have hsub1 : (A % m + B % m - m) % m = 0 := by rwa [← Nat.mod_eq_sub_mod hle1]
    have hsub2 : (C % m + B % m - m) % m = 0 := by rwa [← Nat.mod_eq_sub_mod hle2]
    rw [Nat.mod_eq_of_lt (by omega)] at hsub1 hsub2
    omega

private theorem card_reducedHomExponents_add_compl
    (q n k : ℕ) (hq : 2 ≤ q) (hk1 : 1 ≤ k) (hkn : k ≤ n * (q - 1)) :
    (reducedHomExponents q n k).card + (reducedHomExponents q n (n * (q - 1) - k)).card =
      ((residueClassSet q n k).erase 0).card - (if (q - 1) ∣ k then 1 else 0) := by
  have hq1 : 1 ≤ q - 1 := by omega
  let l := n * (q - 1) - k
  let topVec : Fin (n + 1) → ℕ := fun _ ↦ q - 1
  have htop_sum : ∑ j : Fin (n + 1), topVec j = (n + 1) * (q - 1) := by simp [topVec]
  have htop_ne : topVec ≠ 0 := by
    intro h0
    have := congrFun h0 0
    simp [topVec] at this
    omega
  have hcompl_inj : Set.InjOn (TauCeti.complementExponent q)
      (reducedHomExponents q n l : Set (Fin (n + 1) → ℕ)) := by
    intro a₁ ha₁ a₂ ha₂ h
    have ha₁_lt := (mem_reducedHomExponents_iff.mp ha₁).1
    have ha₂_lt := (mem_reducedHomExponents_iff.mp ha₂).1
    ext j
    have hj := congrFun h j
    simp only [TauCeti.complementExponent_apply] at hj
    have := ha₁_lt j
    have := ha₂_lt j
    omega
  have hcompl_image : (reducedHomExponents q n l).image (TauCeti.complementExponent q) =
      ((residueClassSet q n k).erase 0).filter fun b ↦ k < ∑ j, b j ∧ b ≠ topVec := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, residueClassSet,
      TauCeti.mem_reducedExponents_iff, mem_reducedHomExponents_iff]
    constructor
    · rintro ⟨a, ⟨ha_lt, ha_pos, ha_le, ha_mod⟩, rfl⟩
      have hcb_lt : ∀ j, TauCeti.complementExponent q a j < q := by
        intro j
        rw [TauCeti.complementExponent_apply]
        omega
      have hcb_sum : ∑ j : Fin (n + 1), TauCeti.complementExponent q a j =
          (n + 1) * (q - 1) - ∑ j : Fin (n + 1), a j := by
        simp only [TauCeti.complementExponent_apply]
        rw [Finset.sum_tsub_distrib]
        · simp
        · intro j _
          have := ha_lt j
          omega
      have hstep : n * (q - 1) + (q - 1) = (n + 1) * (q - 1) := by ring
      have hcb_gt_k : k < ∑ j, TauCeti.complementExponent q a j := by omega
      have hcb_ne0 : TauCeti.complementExponent q a ≠ 0 := by
        intro h0
        have hsum0 : ∑ j, TauCeti.complementExponent q a j = 0 := by rw [h0]; simp
        omega
      have hcb_netop : TauCeti.complementExponent q a ≠ topVec := by
        intro htop
        have hsumtop : ∑ j, TauCeti.complementExponent q a j = (n + 1) * (q - 1) := by
          rw [htop]; exact htop_sum
        omega
      have hcb_mod : (∑ j, TauCeti.complementExponent q a j) % (q - 1) = k % (q - 1) := by
        have hadd : (∑ j, TauCeti.complementExponent q a j) + (∑ j, a j) =
            (n + 1) * (q - 1) := by omega
        have hadd_mod : ((∑ j, TauCeti.complementExponent q a j) + (∑ j, a j)) % (q - 1) = 0 := by
          rw [hadd, Nat.mul_mod_left]
        have hkl_add : k + l = n * (q - 1) := by dsimp [l]; omega
        have hkl_mod : (k + l) % (q - 1) = 0 := by rw [hkl_add, Nat.mul_mod_left]
        have h1 : ((∑ j, TauCeti.complementExponent q a j) + l) % (q - 1) = 0 := by
          rw [Nat.add_mod, ← ha_mod, ← Nat.add_mod]
          exact hadd_mod
        exact mod_eq_of_add_mod_eq_zero (by omega) h1 hkl_mod
      exact ⟨⟨hcb_ne0, hcb_lt, hcb_mod⟩, hcb_gt_k, hcb_netop⟩
    · rintro ⟨⟨hb_ne0, hb_lt, hb_mod⟩, hb_gt_k, hb_netop⟩
      refine ⟨TauCeti.complementExponent q b, ?_,
        TauCeti.complementExponent_complementExponent (TauCeti.mem_reducedExponents_iff.mpr hb_lt)⟩
      have ha_lt : ∀ j, TauCeti.complementExponent q b j < q := by
        intro j; rw [TauCeti.complementExponent_apply]; omega
      have ha_sum : ∑ j : Fin (n + 1), TauCeti.complementExponent q b j =
          (n + 1) * (q - 1) - ∑ j : Fin (n + 1), b j := by
        simp only [TauCeti.complementExponent_apply]
        rw [Finset.sum_tsub_distrib]
        · simp
        · intro j _; have := hb_lt j; omega
      have hsum_b_le : ∑ j : Fin (n + 1), b j ≤ (n + 1) * (q - 1) := by
        calc ∑ j : Fin (n + 1), b j
            ≤ ∑ _j : Fin (n + 1), (q - 1) := Finset.sum_le_sum fun j _ ↦ by have := hb_lt j; omega
          _ = (n + 1) * (q - 1) := by simp
      have hsum_b_lt : ∑ j : Fin (n + 1), b j < (n + 1) * (q - 1) := by
        rcases lt_or_eq_of_le hsum_b_le with hlt | heq
        · exact hlt
        · exfalso
          apply hb_netop
          ext j
          by_contra hne
          have hbj_lt : b j < q - 1 := by
            have := hb_lt j
            dsimp [topVec] at hne
            omega
          have hstrict : ∑ i : Fin (n + 1), b i < ∑ _i : Fin (n + 1), (q - 1) :=
            Finset.sum_lt_sum (fun i _ ↦ by have := hb_lt i; omega)
              ⟨j, Finset.mem_univ j, hbj_lt⟩
          simp at hstrict
          omega
      have hstep : n * (q - 1) + (q - 1) = (n + 1) * (q - 1) := by ring
      have ha_pos : 0 < ∑ j, TauCeti.complementExponent q b j := by rw [ha_sum]; omega
      have hk_add_le : k + (q - 1) ≤ ∑ j : Fin (n + 1), b j := by
        have hdvd_diff : (q - 1) ∣ ∑ j : Fin (n + 1), b j - k :=
          (Nat.modEq_iff_dvd' (le_of_lt hb_gt_k)).mp hb_mod.symm
        have hle_diff := Nat.le_of_dvd (by omega) hdvd_diff
        omega
      have ha_le : ∑ j, TauCeti.complementExponent q b j ≤ l := by
        rw [ha_sum]
        dsimp [l]
        omega
      have ha_mod : (∑ j, TauCeti.complementExponent q b j) % (q - 1) = l % (q - 1) := by
        have hadd : (∑ j, TauCeti.complementExponent q b j) + (∑ j, b j) =
            (n + 1) * (q - 1) := by omega
        have hadd_mod : ((∑ j, TauCeti.complementExponent q b j) + (∑ j, b j)) % (q - 1) = 0 := by
          rw [hadd, Nat.mul_mod_left]
        have hkl_add : l + k = n * (q - 1) := by dsimp [l]; omega
        have hkl_mod : (l + k) % (q - 1) = 0 := by rw [hkl_add, Nat.mul_mod_left]
        have h1 : ((∑ j, TauCeti.complementExponent q b j) + k) % (q - 1) = 0 := by
          rw [Nat.add_mod, ← hb_mod, ← Nat.add_mod]
          exact hadd_mod
        exact mod_eq_of_add_mod_eq_zero (by omega) h1 hkl_mod
      exact ⟨ha_lt, ha_pos, ha_le, ha_mod⟩
  have hpart : ((residueClassSet q n k).erase 0).filter (· ≠ topVec) =
      reducedHomExponents q n k ∪
        (reducedHomExponents q n l).image (TauCeti.complementExponent q) := by
    rw [hcompl_image]
    ext b
    simp only [Finset.mem_filter, Finset.mem_erase, residueClassSet,
      TauCeti.mem_reducedExponents_iff, Finset.mem_union, mem_reducedHomExponents_iff]
    constructor
    · rintro ⟨⟨hb_ne0, hb_lt, hb_mod⟩, hb_netop⟩
      have hb_pos : 0 < ∑ j, b j := by
        by_contra h0; apply hb_ne0; ext j
        have := Finset.single_le_sum (f := b) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        change b j = 0; omega
      rcases le_or_gt (∑ j, b j) k with hle | hgt
      · exact Or.inl ⟨hb_lt, hb_pos, hle, hb_mod⟩
      · exact Or.inr ⟨⟨hb_ne0, hb_lt, hb_mod⟩, hgt, hb_netop⟩
    · rintro (⟨hb_lt, hb_pos, _, hb_mod⟩ | ⟨⟨hb_ne0, hb_lt, hb_mod⟩, _, hb_netop⟩)
      · have hb_ne0 : b ≠ 0 := by intro h0; simp [h0] at hb_pos
        have hb_netop : b ≠ topVec := by
          intro htop
          have hstep : n * (q - 1) + (q - 1) = (n + 1) * (q - 1) := by ring
          have : ∑ j, b j = (n + 1) * (q - 1) := by rw [htop]; exact htop_sum
          omega
        exact ⟨⟨hb_ne0, hb_lt, hb_mod⟩, hb_netop⟩
      · exact ⟨⟨hb_ne0, hb_lt, hb_mod⟩, hb_netop⟩
  have hdisj : Disjoint (reducedHomExponents q n k)
      ((reducedHomExponents q n l).image (TauCeti.complementExponent q)) := by
    rw [hcompl_image, Finset.disjoint_left]
    intro b hb1 hb2
    have hle := ((mem_reducedHomExponents_iff).mp hb1).2.2.1
    have hgt := (Finset.mem_filter.mp hb2).2.1
    omega
  have hcard_union : (((residueClassSet q n k).erase 0).filter (· ≠ topVec)).card =
      (reducedHomExponents q n k).card + (reducedHomExponents q n l).card := by
    rw [hpart, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hcompl_inj]
  have htop_mem_iff : topVec ∈ (residueClassSet q n k).erase 0 ↔ (q - 1) ∣ k := by
    simp only [Finset.mem_erase, htop_ne, ne_eq, not_false_eq_true, residueClassSet,
      Finset.mem_filter, TauCeti.mem_reducedExponents_iff, true_and, htop_sum, Nat.mul_mod_left]
    constructor
    · rintro ⟨_, hmod⟩
      exact Nat.dvd_iff_mod_eq_zero.mpr hmod.symm
    · intro hdvd
      refine ⟨fun _ ↦ by dsimp [topVec]; omega, ?_⟩
      exact (Nat.dvd_iff_mod_eq_zero.mp hdvd).symm
  by_cases hdvd : (q - 1) ∣ k
  · have hmem : topVec ∈ (residueClassSet q n k).erase 0 := htop_mem_iff.mpr hdvd
    have herase : ((residueClassSet q n k).erase 0).erase topVec =
        ((residueClassSet q n k).erase 0).filter (· ≠ topVec) := by
      ext b; simp [and_comm]
    rw [← hcard_union, ← herase, Finset.card_erase_of_mem hmem,
      ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h)]
  · have hnot : topVec ∉ (residueClassSet q n k).erase 0 := fun hm ↦ hdvd (htop_mem_iff.mp hm)
    have hfilt : ((residueClassSet q n k).erase 0).filter (· ≠ topVec) =
        (residueClassSet q n k).erase 0 := by
      ext b
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      rintro hb rfl
      exact hnot hb
    rw [← hcard_union, hfilt, ite_eq_right_iff.mpr (fun h ↦ absurd h hdvd), Nat.sub_zero]

/-- **S{\o}rensen's Euclidean dual theorem, Case (i)**: for `1 ≤ k ≤ n(q - 1)` with `(q - 1) ∤ k`,
the Euclidean dual of `code F n k` is `code F n (n(q - 1) - k)`. -/
theorem euclideanDual_code_of_not_dvd {n k : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hk1 : 1 ≤ k) (hkn : k ≤ n * (Fintype.card F - 1))
    (hndvd : ¬((Fintype.card F - 1) ∣ k)) :
    (code F n k).euclideanDual = code F n (n * (Fintype.card F - 1) - k) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let l := n * (Fintype.card F - 1) - k
  have hndvd_l : ¬((Fintype.card F - 1) ∣ l) := by
    intro hdvd_l
    have hdvd_sum : (Fintype.card F - 1) ∣ k + l := by
      have : k + l = n * (Fintype.card F - 1) := by dsimp [l]; omega
      rw [this]; exact dvd_mul_left _ _
    exact hndvd ((Nat.dvd_add_left hdvd_l).mp hdvd_sum)
  have hl1 : 1 ≤ l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    rw [hl0] at hndvd_l
    exact hndvd_l (dvd_zero _)
  have hle : code F n l ≤ (code F n k).euclideanDual :=
    code_le_euclideanDual_of_add_le hk1 hl1 (by dsimp [l]; omega) (by
      have : k + l = n * (Fintype.card F - 1) := by dsimp [l]; omega
      rw [this]; exact dvd_mul_left _ _)
  symm
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hsum_dim := Submodule.finrank_add_finrank_euclideanDual (code F n k)
  rw [finrank_code_eq_card_reducedHomExponents F n hk1] at hsum_dim
  rw [finrank_code_eq_card_reducedHomExponents F n hl1]
  dsimp only [l]
  have hcomb := card_reducedHomExponents_add_compl (Fintype.card F) n k hq hk1 hkn
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hndvd), Nat.sub_zero,
    card_residueClassSet_erase_zero] at hcomb
  omega

/-- **S{\o}rensen's Euclidean dual theorem, Case (ii)**: for `1 ≤ k ≤ n(q - 1)` with `(q - 1) ∣ k`,
the Euclidean dual of `code F n k` is `span_F {1} ⊔ code F n (n(q - 1) - k)`. -/
theorem euclideanDual_code_of_dvd {n k : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hk1 : 1 ≤ k) (hkn : k ≤ n * (Fintype.card F - 1))
    (hdvd : (Fintype.card F - 1) ∣ k) :
    (code F n k).euclideanDual =
      Submodule.span F ({1} : Set (Projectivization F (Fin (n + 1) → F) → F)) ⊔
        code F n (n * (Fintype.card F - 1) - k) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hcardP : 1 ≤ Fintype.card (Projectivization F (Fin (n + 1) → F)) := by
    rw [card_projectivization_fin_eq_geom_sum, Finset.sum_range_succ', pow_zero]
    omega
  let l := n * (Fintype.card F - 1) - k
  have hspan_le : Submodule.span F ({1} : Set (Projectivization F (Fin (n + 1) → F) → F)) ≤
      (code F n k).euclideanDual :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (one_mem_euclideanDual_code_of_dvd hk1 hkn hdvd)
  rcases eq_or_lt_of_le hkn with rfl | hlt
  · have hl0 : n * (Fintype.card F - 1) - n * (Fintype.card F - 1) = 0 := Nat.sub_self _
    rw [hl0, code_zero, sup_idem]
    symm
    apply Submodule.eq_of_le_of_finrank_eq hspan_le
    have hsum_dim :=
      Submodule.finrank_add_finrank_euclideanDual (code F n (n * (Fintype.card F - 1)))
    rw [← code_zero F n, finrank_code_zero F n]
    rw [finrank_code_eq_card_reducedHomExponents F n hk1] at hsum_dim
    have hcomb := card_reducedHomExponents_add_compl (Fintype.card F) n
      (n * (Fintype.card F - 1)) hq hk1 le_rfl
    have hred0 : (reducedHomExponents (Fintype.card F) n 0).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦ by
        have := (mem_reducedHomExponents_iff.mp hb).2; omega)
    rw [Nat.sub_self, hred0, add_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
      card_residueClassSet_erase_zero n (n * (Fintype.card F - 1))] at hcomb
    linarith [Nat.sub_add_cancel hcardP]
  · have hl1 : 1 ≤ l := by
      have hdvd_l : (Fintype.card F - 1) ∣ l := Nat.dvd_sub (dvd_mul_left _ _) hdvd
      by_contra h0
      have hl0 : l = 0 := by omega
      omega
    have hcode_le : code F n l ≤ (code F n k).euclideanDual :=
      code_le_euclideanDual_of_add_le hk1 hl1 (by dsimp [l]; omega) (by
        have : k + l = n * (Fintype.card F - 1) := by dsimp [l]; omega
        rw [this]; exact dvd_mul_left _ _)
    symm
    apply Submodule.eq_of_le_of_finrank_eq (sup_le hspan_le hcode_le)
    have hnot1 : (1 : Projectivization F (Fin (n + 1) → F) → F) ∉ code F n l :=
      one_notMem_code_of_dvd hlt hdvd
    have hdisj : Disjoint
        (Submodule.span F ({1} : Set (Projectivization F (Fin (n + 1) → F) → F)))
        (code F n l) := by
      rw [disjoint_comm, Submodule.disjoint_span_singleton]
      intro hmem
      exact absurd hmem hnot1
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span F ({1} : Set (Projectivization F (Fin (n + 1) → F) → F))) (code F n l)
    rw [hdisj.eq_bot, finrank_bot, add_zero, ← code_zero F n, finrank_code_zero F n,
      code_zero F n] at hmod
    have hsum_dim := Submodule.finrank_add_finrank_euclideanDual (code F n k)
    rw [finrank_code_eq_card_reducedHomExponents F n hk1] at hsum_dim
    rw [finrank_code_eq_card_reducedHomExponents F n hl1] at hmod
    dsimp only [l] at hmod
    have hcomb := card_reducedHomExponents_add_compl (Fintype.card F) n k hq hk1 hkn
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
      card_residueClassSet_erase_zero n k] at hcomb
    linarith [Nat.sub_add_cancel hcardP]

/-- At top order `k = n(q - 1)` (`1 ≤ n`), `(code F n (n(q - 1))).euclideanDual = span_F {1}`. -/
theorem euclideanDual_code_top {n : ℕ}
    [Fintype (Projectivization F (Fin (n + 1) → F))]
    (hn : 1 ≤ n) :
    (code F n (n * (Fintype.card F - 1))).euclideanDual =
      Submodule.span F ({1} : Set (Projectivization F (Fin (n + 1) → F) → F)) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : 1 ≤ Fintype.card F - 1 := by omega
  rw [euclideanDual_code_of_dvd (Nat.mul_pos hn hq1) le_rfl (dvd_mul_left _ _),
    Nat.sub_self, code_zero, sup_idem]

end Duality

end ProjectiveReedMuller
