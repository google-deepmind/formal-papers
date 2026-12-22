/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.InnerProductSpace.FeichtingerPartition.Basic

import PaperLib.Analysis.Matrix.SubisotropicSelection

/-!
# The Bownik–Londner Syndetic Riesz Selector Theorem

Formalization under standard Lean axioms of the quantitative syndetic Riesz selector theorem of
Marcin Bownik and Itay Londner (*On syndetic Riesz sequences*, Israel J. Math. **233** (2019),
no. 1, 113–131), together with its integer-factor formulation, base-case theorems, and
hypothesis-sharpness counterexamples on `ℓ²(ℕ, 𝕜)`.

Given a `B`-Bessel family `u : ι → H` of unit vectors in a Hilbert space `H` over `𝕜`
(`[RCLike 𝕜]`) and `ε ∈ (0, 1)`, Bownik and Londner establish an absolute constant `C > 0` such
that from any finite family of pairwise disjoint blocks `J : Fin K → Finset ι` satisfying
`C * B / ε ^ 4 ≤ (J j).card`, one can select `sel j ∈ J j` so that `fun j ↦ u (sel j)` is a
`(1 - ε, 1 + ε)`-Riesz sequence.

## Main results

- `PaperLib.InnerProductSpace.bownikLondner_selector`: quantitative syndetic Riesz selector theorem
  (Bownik–Londner 2019, Theorem 3.8).
- `PaperLib.InnerProductSpace.bownikLondner_selector_nat_factor`: integer-factor formulation.
- `PaperLib.InnerProductSpace.orthonormal_bownikLondner_selector`,
  `PaperLib.InnerProductSpace.bownikLondner_selector_le_one`: orthonormal and single-block base
  cases.
- `PaperLib.InnerProductSpace.not_bownikLondner_selector_without_disjoint`,
  `PaperLib.InnerProductSpace.not_bownikLondner_selector_without_bessel_dependence`:
  hypothesis-sharpness counterexamples on `lp (fun _ : ℕ ↦ 𝕜) 2`.

## References

- M. Bownik and I. Londner, *On syndetic Riesz sequences*, Israel J. Math. **233** (2019), no. 1,
  113–131, doi:10.1007/s11856-019-1903-5, Theorem 3.8.
- M. Bownik, P. Casazza, A. W. Marcus, and D. Speegle, *Improved bounds in Weaver and Feichtinger
  conjectures*, J. Reine Angew. Math. **749** (2019), 267–293, doi:10.1515/crelle-2016-0032.
- P. Casazza, G. Kutyniok, D. Speegle, and J. Tremain, *A decomposition theorem for frames and the
  Feichtinger Conjecture*, Proc. Amer. Math. Soc. **136** (2008), no. 6, 2043–2053,
  doi:10.1090/s0002-9939-08-09264-2.
* James Tian, *Normalized Orbit Frames and Essential Spectrum, II*, arXiv:2610.19545 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace ENNReal Function lp
open _root_.InnerProductSpace

namespace PaperLib.InnerProductSpace

/-! ### The Bownik–Londner syndetic Riesz selector theorem and integer-factor corollary -/

universe u v w in
/-- **Bownik–Londner Syndetic Riesz Selector Theorem** (Marcin Bownik and Itay Londner, *"On
syndetic Riesz sequences"*, *Israel J. Math.* 233 (2019), no. 1, 113–131, Theorem 3.8): there
exists an absolute constant `C > 0` such that for every scalar field `𝕜` (`[RCLike 𝕜]`), every
complete inner product space `H` over `𝕜`, every unit-norm `B`-Bessel family `u : ι → H` with
`0 < B`, every `ε ∈ (0, 1)`, and every collection of pairwise disjoint finite subsets
`J : Fin K → Finset ι` satisfying `C * B / ε ^ 4 ≤ (J j).card` for all `j : Fin K`, there exists
a selector `sel : Fin K → ι` with `sel j ∈ J j` such that `fun j ↦ u (sel j)` is a
`(1 - ε, 1 + ε)`-Riesz sequence in `H`. -/
theorem bownikLondner_selector :
    ∃ C : ℝ, 0 < C ∧
      ∀ (𝕜 : Type u) {H : Type v} {ι : Type w} [RCLike 𝕜] [NormedAddCommGroup H]
        [InnerProductSpace 𝕜 H] [CompleteSpace H] {u : ι → H} {B ε : ℝ},
        0 < B → 0 < ε → ε < 1 → (∀ i : ι, ‖u i‖ = 1) → IsBesselFamily 𝕜 u B →
        ∀ {K : ℕ} (J : Fin K → Finset ι),
          Pairwise (Disjoint on J) →
          (∀ j : Fin K, C * B / ε ^ 4 ≤ ((J j).card : ℝ)) →
          ∃ sel : Fin K → ι, (∀ j : Fin K, sel j ∈ J j) ∧
            IsRieszSequence 𝕜 (fun j : Fin K ↦ u (sel j)) (1 - ε) (1 + ε) :=
  ⟨1000, by norm_num, fun _ {_} {_} [_] [_] [_] [_] {_} {B ε} hB hε₀ hε₁ hu hBessel {_} J hdisj
    hcard ↦ PaperLib.InnerProductSpace.exists_riesz_selector_of_card_ge
      hB hε₀ hε₁ hu hBessel J hdisj fun j ↦ le_trans (by
        rw [div_le_div_iff₀ (pow_pos hε₀ 3) (pow_pos hε₀ 4)]
        have hε_le : 725 * ε ≤ 1000 := by linarith
        calc 725 * B * ε ^ 4 = (725 * ε) * (B * ε ^ 3) := by ring
          _ ≤ 1000 * (B * ε ^ 3) := mul_le_mul_of_nonneg_right hε_le (by positivity)
          _ = 1000 * B * ε ^ 3 := by ring) (hcard j)⟩

universe u v w in
/-- Integer-factor formulation of `PaperLib.InnerProductSpace.bownikLondner_selector`: for every
`ε ∈ (0, 1)`, there exists a positive integer `Q` (depending only on `ε`) such that for every
scalar field `𝕜` (`[RCLike 𝕜]`), every complete inner product space `H` over `𝕜`, every unit-norm
`B`-Bessel family `u : ι → H` with `0 < B`, and any pairwise disjoint finite subsets
`J : Fin K → Finset ι` satisfying `(Q : ℝ) * B ≤ (J j).card` for all `j : Fin K`, there exists a
selector `sel : Fin K → ι` with `sel j ∈ J j` such that `fun j ↦ u (sel j)` is a
`(1 - ε, 1 + ε)`-Riesz sequence in `H`. -/
theorem bownikLondner_selector_nat_factor {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ (𝕜 : Type u) {H : Type v} {ι : Type w} [RCLike 𝕜] [NormedAddCommGroup H]
        [InnerProductSpace 𝕜 H] [CompleteSpace H] {u : ι → H} {B : ℝ},
        0 < B → (∀ i : ι, ‖u i‖ = 1) → IsBesselFamily 𝕜 u B →
        ∀ {K : ℕ} (J : Fin K → Finset ι),
          Pairwise (Disjoint on J) →
          (∀ j : Fin K, (Q : ℝ) * B ≤ ((J j).card : ℝ)) →
          ∃ sel : Fin K → ι, (∀ j : Fin K, sel j ∈ J j) ∧
            IsRieszSequence 𝕜 (fun j : Fin K ↦ u (sel j)) (1 - ε) (1 + ε) := by
  obtain ⟨C, -, hBL⟩ := bownikLondner_selector.{u, v, w}
  refine ⟨Nat.ceil (C / ε ^ 4) + 1, Nat.succ_pos _,
    fun 𝕜 {H} {ι} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
      {u} {B} hB hu hBessel {K} J hdisj hcard ↦
      hBL 𝕜 hB hε₀ hε₁ hu hBessel J hdisj fun j ↦ ?_⟩
  have hceil : C / ε ^ 4 ≤ ((Nat.ceil (C / ε ^ 4) + 1 : ℕ) : ℝ) :=
    (Nat.le_ceil (C / ε ^ 4)).trans (by exact_mod_cast Nat.le_succ _)
  have hmul : C * B / ε ^ 4 ≤ ((Nat.ceil (C / ε ^ 4) + 1 : ℕ) : ℝ) * B := by
    have heq : C * B / ε ^ 4 = C / ε ^ 4 * B := by ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right hceil hB.le
  exact hmul.trans (hcard j)

/-! ### Base cases under standard Lean axioms -/

/-- Orthonormal base case of the syndetic Riesz selector property: for any orthonormal family
`u : ι → H` in an inner product space over `𝕜`, any `ε ∈ (0, 1)`, and any pairwise disjoint
nonempty finite subsets `J : Fin K → Finset ι` (`1 ≤ (J j).card`), there exists `sel : Fin K → ι`
with `sel j ∈ J j` such that `fun j ↦ u (sel j)` is a `(1 - ε, 1 + ε)`-Riesz sequence. -/
theorem orthonormal_bownikLondner_selector {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ι → H} {ε : ℝ} (hu : Orthonormal 𝕜 u) (hε₀ : 0 < ε)
    (hε₁ : ε < 1) {K : ℕ} (J : Fin K → Finset ι) (hdisj : Pairwise (Disjoint on J))
    (hcard : ∀ j : Fin K, 1 ≤ (J j).card) :
    ∃ sel : Fin K → ι, (∀ j : Fin K, sel j ∈ J j) ∧
      IsRieszSequence 𝕜 (fun j : Fin K ↦ u (sel j)) (1 - ε) (1 + ε) := by
  have hne : ∀ j : Fin K, (J j).Nonempty := fun j ↦
    Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (hcard j))
  choose sel hsel using hne
  have hinj : Function.Injective sel := fun j₁ j₂ heq ↦ by
    by_contra hne_j
    exact Finset.disjoint_left.mp (hdisj hne_j) (hsel j₁) (heq ▸ hsel j₂)
  exact ⟨sel, hsel,
    IsRieszSequence.mono (hu.comp sel hinj).isRieszSequence
      (by linarith) (by linarith) (by linarith)⟩

/-- Single-block base case (`K ≤ 1`) of the syndetic Riesz selector property: for any unit-norm
family `u : ι → H` in an inner product space over `𝕜`, any `C, B > 0`, any `ε ∈ (0, 1)`, and any
`J : Fin K → Finset ι` with `K ≤ 1` and `C * B / ε ^ 4 ≤ (J j).card`, there exists
`sel : Fin K → ι` with `sel j ∈ J j` such that `fun j ↦ u (sel j)` is a `(1 - ε, 1 + ε)`-Riesz
sequence. -/
theorem bownikLondner_selector_le_one {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {u : ι → H} {C B ε : ℝ} {K : ℕ} (hK : K ≤ 1) (hC : 0 < C)
    (hB : 0 < B) (hε₀ : 0 < ε) (hε₁ : ε < 1) (hu : ∀ i : ι, ‖u i‖ = 1) (J : Fin K → Finset ι)
    (hcard : ∀ j : Fin K, C * B / ε ^ 4 ≤ ((J j).card : ℝ)) :
    ∃ sel : Fin K → ι, (∀ j : Fin K, sel j ∈ J j) ∧
      IsRieszSequence 𝕜 (fun j : Fin K ↦ u (sel j)) (1 - ε) (1 + ε) := by
  have hne : ∀ j : Fin K, (J j).Nonempty := fun j ↦ by
    have hpos : (0 : ℝ) < ((J j).card : ℝ) :=
      (div_pos (mul_pos hC hB) (pow_pos hε₀ 4)).trans_le (hcard j)
    exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)
  choose sel hsel using hne
  have horth : Orthonormal 𝕜 (fun j : Fin K ↦ u (sel j)) := by
    rw [orthonormal_iff_ite]
    intro j₁ j₂
    have hj : j₁ = j₂ := Fin.ext (by omega)
    subst hj
    simp [inner_self_eq_norm_sq_to_K, hu (sel j₁)]
  exact ⟨sel, hsel,
    IsRieszSequence.mono horth.isRieszSequence (by linarith) (by linarith) (by linarith)⟩

/-! ### Hypothesis-sharpness counterexamples on `ℓ²(ℕ, 𝕜)` under standard Lean axioms -/

private theorem orthonormal_lp_single_two (𝕜 : Type*) [RCLike 𝕜] :
    Orthonormal 𝕜 (fun n : ℕ ↦ lp.single 2 n (1 : 𝕜)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij]

private theorem not_isRieszSequence_of_eq {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {K : ℕ} {v : Fin K → H} {ε : ℝ} (hε₁ : ε < 1)
    {j₁ j₂ : Fin K} (hj : j₁ ≠ j₂) (hv : v j₁ = v j₂) :
    ¬ IsRieszSequence 𝕜 v (1 - ε) (1 + ε) := by
  classical
  intro hr
  let c : Fin K → 𝕜 := fun j ↦ if j = j₁ then 1 else -1
  have hbound := hr.le_norm_sum_sq {j₁, j₂} c
  rw [Finset.sum_pair hj, Finset.sum_pair hj] at hbound
  simp only [c, ↓reduceIte, hj.symm, one_smul, neg_smul, hv, add_neg_cancel, norm_zero,
    norm_one, norm_neg, one_pow] at hbound
  linarith

/-- Sharpness of `Pairwise (Disjoint on J)` in `PaperLib.InnerProductSpace.bownikLondner_selector`:
on `ℓ²(ℕ, 𝕜)`, for every `C : ℝ` and `ε ∈ (0, 1)`, omitting pairwise disjointness of the blocks `J`
refutes the existence of a `(1 - ε, 1 + ε)`-Riesz selector even for unit-norm `1`-Bessel
families. -/
theorem not_bownikLondner_selector_without_disjoint (𝕜 : Type*) [RCLike 𝕜] (C : ℝ) {ε : ℝ}
    (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ¬ ∀ {u : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2} {K : ℕ} (J : Fin K → Finset ℕ),
      (∀ i : ℕ, ‖u i‖ = 1) → IsBesselFamily 𝕜 u 1 →
      (∀ j : Fin K, C * 1 / ε ^ 4 ≤ ((J j).card : ℝ)) →
      ∃ sel : Fin K → ℕ, (∀ j : Fin K, sel j ∈ J j) ∧
        IsRieszSequence 𝕜 (fun j : Fin K ↦ u (sel j)) (1 - ε) (1 + ε) := by
  intro h
  let N : ℕ := Nat.ceil (C / ε ^ 4) + 1
  let u : ℕ → lp (fun _ : ℕ ↦ 𝕜) 2 := fun n ↦ lp.single 2 n 1
  let J : Fin (N + 1) → Finset ℕ := fun _ ↦ Finset.range N
  have horth : Orthonormal 𝕜 u := orthonormal_lp_single_two 𝕜
  have hcard : ∀ j : Fin (N + 1), C * 1 / ε ^ 4 ≤ ((J j).card : ℝ) := fun j ↦ by
    have hε4 : 0 < ε ^ 4 := pow_pos hε₀ 4
    rw [div_le_iff₀ hε4]
    have hle : C ≤ (N : ℝ) * ε ^ 4 :=
      (div_le_iff₀ hε4).mp ((Nat.le_ceil (C / ε ^ 4)).trans (by exact_mod_cast Nat.le_succ _))
    simpa [J, Finset.card_range] using hle
  obtain ⟨sel, hsel, hr⟩ := h J horth.1 horth.isBesselFamily hcard
  let f : Fin (N + 1) → Fin N := fun j ↦ ⟨sel j, Finset.mem_range.mp (hsel j)⟩
  obtain ⟨j₁, j₂, hj_ne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  exact not_isRieszSequence_of_eq hε₁ hj_ne (congrArg (fun x : Fin N ↦ u x.val) hfeq) hr

universe u w in
/-- Sharpness of the linear Bessel factor `B` in
`PaperLib.InnerProductSpace.bownikLondner_selector`: on `ℓ²(ℕ, 𝕜)`, for every `C : ℝ` and
`ε ∈ (0, 1)`, replacing `C * B / ε ^ 4 ≤ (J j).card` by the `B`-independent bound
`C / ε ^ 4 ≤ (J j).card` fails to guarantee a `(1 - ε, 1 + ε)`-Riesz selector. -/
theorem not_bownikLondner_selector_without_bessel_dependence (𝕜 : Type u) [RCLike 𝕜] (C : ℝ)
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ¬ ∀ {ι : Type w} {u : ι → lp (fun _ : ℕ ↦ 𝕜) 2} {B : ℝ},
      0 < B → (∀ i : ι, ‖u i‖ = 1) → IsBesselFamily 𝕜 u B →
      ∀ {K : ℕ} (J : Fin K → Finset ι),
        Pairwise (Disjoint on J) →
        (∀ j : Fin K, C / ε ^ 4 ≤ ((J j).card : ℝ)) →
        ∃ sel : Fin K → ι, (∀ j : Fin K, sel j ∈ J j) ∧
          IsRieszSequence 𝕜 (fun j : Fin K ↦ u (sel j)) (1 - ε) (1 + ε) := by
  intro h
  let M : ℕ := Nat.ceil (C / ε ^ 4) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  let e₀ : lp (fun _ : ℕ ↦ 𝕜) 2 := lp.single 2 0 1
  let u : ULift.{w} (Fin (2 * M)) → lp (fun _ : ℕ ↦ 𝕜) 2 := fun _ ↦ e₀
  have he₀ : ‖e₀‖ = 1 := (orthonormal_lp_single_two 𝕜).1 0
  have hB_pos : (0 : ℝ) < (2 * M : ℕ) := by exact_mod_cast Nat.mul_pos two_pos hM_pos
  have hBessel : IsBesselFamily 𝕜 u (2 * M : ℕ) := by
    refine isBesselFamily_iff.mpr ⟨hB_pos.le, fun x ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype]
    simp only [u, Finset.sum_const, Finset.card_univ, Fintype.card_ulift, Fintype.card_fin,
      nsmul_eq_mul]
    have hcs : ‖⟪e₀, x⟫_𝕜‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : ‖⟪e₀, x⟫_𝕜‖ ≤ ‖x‖ := by
        simpa [he₀, one_mul] using norm_inner_le_norm (𝕜 := 𝕜) e₀ x
      nlinarith [norm_nonneg ⟪e₀, x⟫_𝕜, norm_nonneg x]
    exact mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg _)
  let emb₀ : Fin M ↪ ULift.{w} (Fin (2 * M)) :=
    ⟨fun k ↦ ULift.up.{w} ⟨k.val, by omega⟩, fun a b hab ↦ Fin.ext (by simpa using hab)⟩
  let emb₁ : Fin M ↪ ULift.{w} (Fin (2 * M)) :=
    ⟨fun k ↦ ULift.up.{w} ⟨M + k.val, by omega⟩, fun a b hab ↦ Fin.ext (by simpa using hab)⟩
  let J : Fin 2 → Finset (ULift.{w} (Fin (2 * M))) := fun j ↦
    if j = 0 then Finset.univ.map emb₀ else Finset.univ.map emb₁
  have hdisj_01 : Disjoint (Finset.univ.map emb₀) (Finset.univ.map emb₁) := by
    rw [Finset.disjoint_left]
    intro z hz₀ hz₁
    rcases Finset.mem_map.mp hz₀ with ⟨a, -, rfl⟩
    rcases Finset.mem_map.mp hz₁ with ⟨b, -, hab⟩
    have hval : M + b.val = a.val := congrArg (fun x : ULift.{w} (Fin (2 * M)) ↦ x.down.val) hab
    omega
  have hdisj : Pairwise (Disjoint on J) := by
    intro j₁ j₂ hj_ne
    fin_cases j₁
    · fin_cases j₂
      · exact (hj_ne rfl).elim
      · simpa [Function.onFun, J] using hdisj_01
    · fin_cases j₂
      · simpa [Function.onFun, J] using hdisj_01.symm
      · exact (hj_ne rfl).elim
  have hcard : ∀ j : Fin 2, C / ε ^ 4 ≤ ((J j).card : ℝ) := fun j ↦ by
    have hJcard : (J j).card = M := by
      by_cases hj : j = 0
      · simp [J, hj]
      · simp [J, hj]
    have hε4 : 0 < ε ^ 4 := pow_pos hε₀ 4
    rw [hJcard, div_le_iff₀ hε4]
    exact (div_le_iff₀ hε4).mp
      ((Nat.le_ceil (C / ε ^ 4)).trans (by exact_mod_cast Nat.le_succ _))
  obtain ⟨sel, -, hr⟩ := h hB_pos (fun _ ↦ he₀) hBessel J hdisj hcard
  exact not_isRieszSequence_of_eq hε₁ (by omega : (0 : Fin 2) ≠ 1) rfl hr

end PaperLib.InnerProductSpace

end
