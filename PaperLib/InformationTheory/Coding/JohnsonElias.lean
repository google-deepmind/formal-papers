module

public import PaperLib.InformationTheory.Coding.KrawtchoukPositivity
public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.NumberTheory.LegendreSymbol.Complex

import Mathlib.Algebra.Order.Chebyshev

/-!
# Johnson, Elias, and Hamming Linear Programming Bounds and Character-Sum Identities

This module develops classical combinatorial and algebraic upper bounds on the sizes of nonlinear
Hamming and constant-weight codes, together with character-sum evaluations of Krawtchouk
polynomials and the Hamming linear programming bound:

1. **Extremal Hamming and constant-weight code sizes**: `TauCeti.maxHammingCodeCard` ($A_q(n, d)$)
   and `TauCeti.maxHammingConstWeightCodeCard` ($A_q(n, d, w)$), their attainment, coordinate and
   alphabet transport, and specializations of the sphere-packing, Gilbert, and Plotkin bounds.
2. **Restricted Johnson bound and even-distance Hamming Johnson bound**: coordinatewise
   nonzero Cauchy–Schwarz pairwise-distance bound (`TauCeti.boundedWeight_sum_hammingDist_le`),
   bounded-weight Johnson inequality (`TauCeti.boundedWeight_johnson_ineq`), restricted Johnson
   bounds (`TauCeti.restricted_johnson_bound`, `TauCeti.restricted_johnson_floor_bound`,
   `TauCeti.maxHammingConstWeightCodeCard_le_restrictedJohnson`), and the even-distance Hamming
   Johnson bound (`TauCeti.maxHammingCodeCard_even_johnson_mul_le`,
   `TauCeti.maxHammingCodeCard_even_johnson_le`).
3. **Elias bound**: ball-intersection averaging (`TauCeti.exists_card_inter_hammingBall_ge`), the
   Elias bound for arbitrary codes (`TauCeti.elias_bound`), and its extremal form
   (`TauCeti.maxHammingCodeCard_elias_le`).
4. **Character-sum Krawtchouk identity and Hamming linear programming bound**: primitive-character
   weight-shell evaluations (`TauCeti.sum_hammingNorm_eq_addChar_dotProduct`,
   `TauCeti.sum_hammingNorm_eq_zmod_pow_dotProduct`,
   `TauCeti.sum_hammingNorm_eq_primitiveChar_to_Complex_dotProduct`), Krawtchouk column-sum
   orthogonality (`TauCeti.sum_krawtchouk_eq_pow_ite`), the linear programming feasibility predicate
   `TauCeti.IsHammingLPFeasible`, boundedness, compactness attainment, and
   `TauCeti.maxHammingCodeCard_le_hammingLPBound`.
5. **Concrete witnesses**: sharp evaluations and separation witnesses for the restricted Johnson,
   even Johnson, Elias, and Hamming LP bounds and Krawtchouk character sums.

## Main declarations

* `TauCeti.maxHammingCodeCard`, `TauCeti.maxHammingCodeCard_def`,
  `TauCeti.maxHammingCodeCard_eq_sup`, `TauCeti.maxHammingCodeCard_eq_sup_nonempty`,
  `TauCeti.card_le_maxHammingCodeCard`, `TauCeti.exists_hammingCode_card_eq_maxHammingCodeCard`,
  `TauCeti.maxHammingCodeCard_pos`, `TauCeti.maxHammingCodeCard_mul_hammingBallVolume_le`,
  `TauCeti.pow_le_maxHammingCodeCard_mul_hammingBallVolume`,
  `TauCeti.maxHammingCodeCard_plotkin_mul_le`, `TauCeti.maxHammingCodeCard_plotkin_le`.
* `TauCeti.maxHammingConstWeightCodeCard`, `TauCeti.maxHammingConstWeightCodeCard_zero_alphabet`,
  `TauCeti.maxHammingConstWeightCodeCard_def`, `TauCeti.card_le_maxHammingConstWeightCodeCard`,
  `TauCeti.exists_hammingConstWeightCode_card_eq`,
  `TauCeti.maxHammingConstWeightCodeCard_pos`.
* `TauCeti.boundedWeight_sum_hammingDist_le`, `TauCeti.boundedWeight_johnson_ineq`,
  `TauCeti.restricted_johnson_bound`, `TauCeti.restricted_johnson_floor_bound`,
  `TauCeti.maxHammingConstWeightCodeCard_le_restrictedJohnson`,
  `TauCeti.maxHammingConstWeightCodeCard_cast_le_restrictedJohnson`,
  `TauCeti.maxHammingCodeCard_even_johnson_mul_le`, `TauCeti.maxHammingCodeCard_even_johnson_le`.
* `TauCeti.exists_card_inter_hammingBall_ge`, `TauCeti.elias_bound`,
  `TauCeti.maxHammingCodeCard_elias_le`.
* `TauCeti.sum_hammingNorm_eq_addChar_dotProduct`,
  `TauCeti.sum_hammingNorm_eq_zmod_pow_dotProduct`,
  `TauCeti.sum_hammingNorm_eq_primitiveChar_to_Complex_dotProduct`,
  `TauCeti.sum_krawtchouk_eq_pow_ite`, `TauCeti.IsHammingLPFeasible`,
  `TauCeti.isHammingLPFeasible_def`, `TauCeti.isHammingLPFeasible_iff`,
  `TauCeti.sum_le_pow_of_isHammingLPFeasible`, `TauCeti.exists_isGreatest_hammingLPObjective`,
  `TauCeti.hammingLPBound`, `TauCeti.hammingLPBound_def`,
  `TauCeti.le_hammingLPBound_of_isHammingLPFeasible`, `TauCeti.exists_sum_eq_hammingLPBound`,
  `TauCeti.hammingLPBound_le_pow`, `TauCeti.maxHammingCodeCard_le_hammingLPBound`.
* `TauCeti.maxHammingConstWeightCodeCard_two_four_four_two`,
  `TauCeti.maxHammingCodeCard_two_four_four`, `TauCeti.maxHammingCodeCard_elias_two_six_four`,
  `TauCeti.hammingLPBound_two_four_three`, `TauCeti.maxHammingCodeCard_two_four_three`.

## References

* Florence J. MacWilliams and Neil J. A. Sloane,
  *The Theory of Error-Correcting Codes*, North-Holland, 1977.
* Selmer M. Johnson, *A new upper bound for error-correcting codes*,
  IEEE Trans. Inform. Theory (1962).
* Philippe Delsarte, *An algebraic approach to the association schemes of coding theory*,
  Philips Res. Rep. Suppl. (1973).
-/

public section

namespace TauCeti

open Finset

/-! ### 1. Extremal Hamming and constant-weight code sizes -/

section ExtremalCodes

/-- The extremal cardinality $A_q(n, d)$ of a code of block length `n` over an alphabet of size
`q` whose distinct codewords have pairwise Hamming distance at least `d`. -/
@[expose]
noncomputable def maxHammingCodeCard (q n d : ℕ) : ℕ :=
  maxPrescribedDistCodeCard q n (Set.Ici d)

/-- Definitional expansion of `TauCeti.maxHammingCodeCard`. -/
theorem maxHammingCodeCard_def (q n d : ℕ) :
    maxHammingCodeCard q n d = maxPrescribedDistCodeCard q n (Set.Ici d) := rfl

/-- Characterization of `maxHammingCodeCard q n d` as the supremum over codes in `Fin n → Fin q`
with pairwise distance at least `d`. -/
theorem maxHammingCodeCard_eq_sup (q n d : ℕ)
    [DecidablePred fun C : Finset (Fin n → Fin q) ↦
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y] :
    maxHammingCodeCard q n d =
      (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y).sup Finset.card := by
  classical
  rw [maxHammingCodeCard_def, maxPrescribedDistCodeCard_def]; congr 1; ext C; simp

/-- Characterization of `maxHammingCodeCard q n d` as the supremum over nonempty codes in
`Fin n → Fin q` with pairwise distance at least `d`. -/
theorem maxHammingCodeCard_eq_sup_nonempty (q n d : ℕ)
    [DecidablePred fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y] :
    maxHammingCodeCard q n d =
      (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
        C.Nonempty ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y).sup Finset.card := by
  classical
  rw [maxHammingCodeCard_eq_sup]
  refine le_antisymm (Finset.sup_le fun C hC ↦ ?_) (Finset.sup_le fun C hC ↦ ?_)
  · rcases C.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact Finset.le_sup (f := Finset.card)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hne, (Finset.mem_filter.mp hC).2⟩)
  · exact Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ C, (Finset.mem_filter.mp hC).2.2⟩)

/-- Every code `C : Finset (ι → α)` with `Fintype.card ι = n`, `Fintype.card α = q`, and
pairwise distance at least `d` satisfies `C.card ≤ maxHammingCodeCard q n d`. -/
theorem card_le_maxHammingCodeCard {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {q n d : ℕ} {C : Finset (ι → α)} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hn : Fintype.card ι = n) (hq : Fintype.card α = q) :
    C.card ≤ maxHammingCodeCard q n d :=
  (isPrescribedDistCode_iff.mpr hC).card_le_maxPrescribedDistCodeCard hn hq

/-- Attainment of `maxHammingCodeCard q n d` by a code in `Fin n → Fin q`. -/
theorem exists_hammingCode_card_eq_maxHammingCodeCard (q n d : ℕ) :
    ∃ C : Finset (Fin n → Fin q),
      (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧ C.card = maxHammingCodeCard q n d := by
  obtain ⟨C, hC, hcard⟩ :=
    exists_isPrescribedDistCode_card_eq_maxPrescribedDistCodeCard q n (Set.Ici d)
  exact ⟨C, fun x hx y hy hne ↦ isPrescribedDistCode_iff.mp hC x hx y hy hne, hcard⟩

/-- Whenever `1 ≤ q`, the extremal cardinality `maxHammingCodeCard q n d` is strictly positive. -/
theorem maxHammingCodeCard_pos {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    0 < maxHammingCodeCard q n d := by
  have : NeZero q := ⟨by omega⟩
  have hsing : ({0} : Finset (Fin n → Fin q)).card ≤ maxHammingCodeCard q n d :=
    card_le_maxHammingCodeCard (fun _ hx _ hy hne ↦ by simp_all)
      (Fintype.card_fin n) (Fintype.card_fin q)
  simp only [Finset.card_singleton] at hsing; omega

/-- Sphere-packing upper bound on `maxHammingCodeCard`. -/
theorem maxHammingCodeCard_mul_hammingBallVolume_le (q n t : ℕ) :
    maxHammingCodeCard q n (2 * t + 1) * hammingBallVolume q n t ≤ q ^ n := by
  obtain ⟨C, hC, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n (2 * t + 1)
  have hsp : (C : Set (Fin n → Fin q)).Subsingleton ∨
      2 * t + 1 ≤ (C : Set (Fin n → Fin q)).hammingMinDist := by
    rcases (C : Set (Fin n → Fin q)).subsingleton_or_nontrivial with hsub | hnt
    · exact Or.inl hsub
    · exact Or.inr ((Set.le_hammingMinDist_iff hnt).mpr hC)
  simpa [hcard, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin] using
    sphere_packing_bound hsp

/-- Gilbert lower bound on `maxHammingCodeCard`: for `1 ≤ q` and `1 ≤ d`,
`q ^ n ≤ maxHammingCodeCard q n d * hammingBallVolume q n (d - 1)`. -/
theorem pow_le_maxHammingCodeCard_mul_hammingBallVolume {q : ℕ} (hq : 1 ≤ q) (n : ℕ)
    {d : ℕ} (hd : 1 ≤ d) :
    q ^ n ≤ maxHammingCodeCard q n d * hammingBallVolume q n (d - 1) := by
  classical
  have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
  obtain ⟨C, -, hsep, -, hpow⟩ := exists_code_gilbert_bound (ι := Fin n) (α := Fin q) hd
  have hcard : Nat.card C ≤ maxHammingCodeCard q n d := by
    simpa [Set.toFinset_card, Nat.card_eq_fintype_card] using card_le_maxHammingCodeCard
      (fun x hx y hy hne ↦ hsep x (Set.mem_toFinset.mp hx) y (Set.mem_toFinset.mp hy) hne)
      (Fintype.card_fin n) (Fintype.card_fin q)
  calc q ^ n = Fintype.card (Fin q) ^ Fintype.card (Fin n) := by simp
    _ ≤ Nat.card C * hammingBallVolume q n (d - 1) := by simpa using hpow
    _ ≤ maxHammingCodeCard q n d * hammingBallVolume q n (d - 1) :=
      Nat.mul_le_mul_right _ hcard

/-- Division-free large-distance $q$-ary Plotkin bound on `maxHammingCodeCard`. -/
theorem maxHammingCodeCard_plotkin_mul_le {q n d : ℕ} (h : (q - 1) * n < q * d) :
    maxHammingCodeCard q n d * (q * d - (q - 1) * n) ≤ q * d := by
  obtain ⟨C, hC, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n d
  rw [← hcard]
  rcases le_or_gt C.card 1 with hle1 | hgt1
  · exact (Nat.mul_le_mul_right _ hle1).trans (by omega)
  · have hd_le := (Set.le_hammingMinDist_iff (Finset.one_lt_card_iff_nontrivial.mp hgt1)).mpr hC
    have hplot := plotkin_mul_le (C : Set (Fin n → Fin q))
    simp only [Fintype.card_fin, SetLike.coe_sort_coe, Nat.card_eq_fintype_card,
      Fintype.card_coe] at hplot
    have hmul : q * d * C.card * (C.card - 1) ≤ n * (q - 1) * C.card ^ 2 :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left q hd_le))).trans hplot
    have hlin : q * d * (C.card - 1) ≤ n * (q - 1) * C.card :=
      Nat.le_of_mul_le_mul_left
        (by calc C.card * (q * d * (C.card - 1)) = q * d * C.card * (C.card - 1) := by ring
              _ ≤ n * (q - 1) * C.card ^ 2 := hmul
              _ = C.card * (n * (q - 1) * C.card) := by ring) (by omega)
    rw [Nat.mul_sub_one, mul_comm n (q - 1)] at hlin
    set X := q * d * C.card; set Y := (q - 1) * n * C.card
    calc C.card * (q * d - (q - 1) * n) = X - Y := by
          rw [Nat.mul_sub_left_distrib, mul_comm C.card (q * d), mul_comm C.card ((q - 1) * n)]
      _ ≤ q * d := by omega

/-- Large-distance $q$-ary Plotkin bound on `maxHammingCodeCard`: whenever `(q - 1) * n < q * d`,
`maxHammingCodeCard q n d ≤ (q * d) / (q * d - (q - 1) * n)`. -/
theorem maxHammingCodeCard_plotkin_le {q n d : ℕ} (h : (q - 1) * n < q * d) :
    maxHammingCodeCard q n d ≤ (q * d) / (q * d - (q - 1) * n) :=
  (Nat.le_div_iff_mul_le (Nat.sub_pos_of_lt h)).mpr (maxHammingCodeCard_plotkin_mul_le h)

/-- The extremal cardinality $A_q(n, d, w)$ of a nonempty constant-weight-`w` code of block
length `n` over an alphabet of size `q` with pairwise distance at least `d` (`0` if `q = 0` or no
such code exists). -/
noncomputable def maxHammingConstWeightCodeCard (q n d w : ℕ) : ℕ := by
  classical
  exact if hq : q = 0 then 0
  else
    let _ : NeZero q := ⟨hq⟩
    (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ (∀ c ∈ C, hammingNorm c = w) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y).sup Finset.card

/-- For a zero-size alphabet, `maxHammingConstWeightCodeCard` vanishes. -/
@[simp]
theorem maxHammingConstWeightCodeCard_zero_alphabet (n d w : ℕ) :
    maxHammingConstWeightCodeCard 0 n d w = 0 := by simp [maxHammingConstWeightCodeCard]

/-- Definitional expansion of `TauCeti.maxHammingConstWeightCodeCard` for `[NeZero q]`. -/
theorem maxHammingConstWeightCodeCard_def (q n d w : ℕ) [NeZero q]
    [DecidablePred fun C : Finset (Fin n → Fin q) ↦
      C.Nonempty ∧ (∀ c ∈ C, hammingNorm c = w) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y] :
    maxHammingConstWeightCodeCard q n d w =
      (Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
        C.Nonempty ∧ (∀ c ∈ C, hammingNorm c = w) ∧
          ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y).sup Finset.card := by
  classical
  unfold maxHammingConstWeightCodeCard
  rw [dite_eq_right_of_eq_false (eq_false (NeZero.ne q))]; congr!

/-- Every constant-weight-`w` code `C : Finset (ι → α)` with `Fintype.card ι = n`,
`Fintype.card α = q`, and pairwise distance at least `d` has cardinality at most
`maxHammingConstWeightCodeCard q n d w`. -/
theorem card_le_maxHammingConstWeightCodeCard {ι α : Type*}
    [Fintype ι] [Fintype α] [Zero α] [DecidableEq α] {q n d w : ℕ} {C : Finset (ι → α)}
    (hw : ∀ c ∈ C, hammingNorm c = w) (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hn : Fintype.card ι = n) (hq : Fintype.card α = q) :
    C.card ≤ maxHammingConstWeightCodeCard q n d w := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  have hq_pos : 0 < q := hq ▸ Fintype.card_pos_iff.mpr ⟨0⟩
  have : NeZero q := ⟨by omega⟩
  let σ₀ := Fintype.equivFinOfCardEq hq
  let σ : α ≃ Fin q := σ₀.trans (Equiv.swap (σ₀ 0) 0)
  let Φ := hammingIsometry (Fintype.equivFinOfCardEq hn).symm (fun _ ↦ σ)
  have hw' : ∀ c' ∈ C.image Φ, hammingNorm c' = w := by
    rintro c' hc'; rcases Finset.mem_image.mp hc' with ⟨c, hc, rfl⟩
    rw [hammingNorm_hammingIsometry _ _ (fun _ ↦ by simp [σ]), hw c hc]
  have hd' : ∀ x' ∈ C.image Φ, ∀ y' ∈ C.image Φ, x' ≠ y' → d ≤ hammingDist x' y' := by
    rintro x' hx' y' hy' hne_xy
    rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
    rw [hammingDist_hammingIsometry]; exact hd x hx y hy (fun hxy ↦ hne_xy (congrArg Φ hxy))
  rw [← card_image_hammingIsometry C (Fintype.equivFinOfCardEq hn).symm (fun _ ↦ σ),
    maxHammingConstWeightCodeCard_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (C.image Φ), hne.image Φ, hw', hd'⟩)

/-- Attainment of `maxHammingConstWeightCodeCard q n d w` in `Fin n → Fin q` for `[NeZero q]`. -/
theorem exists_hammingConstWeightCode_card_eq {q : ℕ} [NeZero q] (n d w : ℕ) :
    ∃ C : Finset (Fin n → Fin q),
      (∀ c ∈ C, hammingNorm c = w) ∧
        (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) ∧
        C.card = maxHammingConstWeightCodeCard q n d w := by
  classical
  let S := Finset.univ.filter fun C : Finset (Fin n → Fin q) ↦
    C.Nonempty ∧ (∀ c ∈ C, hammingNorm c = w) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y
  rcases S.eq_empty_or_nonempty with hS | hS
  · refine ⟨∅, by simp, by simp, ?_⟩
    rw [maxHammingConstWeightCodeCard_def]
    change (∅ : Finset (Finset (Fin n → Fin q))).card = S.sup Finset.card
    rw [hS]; simp
  · obtain ⟨C, hCS, hsup⟩ := Finset.exists_mem_eq_sup S hS Finset.card
    obtain ⟨-, _, hw, hd⟩ := Finset.mem_filter.mp hCS
    exact ⟨C, hw, hd, by rw [maxHammingConstWeightCodeCard_def]; exact hsup.symm⟩

/-- Whenever `1 ≤ q` and `0 < hammingSphereVolume q n w`,
`0 < maxHammingConstWeightCodeCard q n d w`. -/
theorem maxHammingConstWeightCodeCard_pos {q n d w : ℕ} (hq : 1 ≤ q)
    (hsph : 0 < hammingSphereVolume q n w) :
    0 < maxHammingConstWeightCodeCard q n d w := by
  have : NeZero q := ⟨by omega⟩
  have hcard_sph : (hammingSphere (0 : Fin n → Fin q) w).card = hammingSphereVolume q n w := by
    simp [Fintype.card_fin]
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (hcard_sph.symm ▸ hsph)
  have hwt : hammingNorm c = w := by simpa [hammingDist_zero_left] using mem_hammingSphere.mp hc
  have hle : ({c} : Finset (Fin n → Fin q)).card ≤ maxHammingConstWeightCodeCard q n d w :=
    card_le_maxHammingConstWeightCodeCard
      (fun x hx ↦ by simpa [Finset.mem_singleton.mp hx] using hwt)
      (fun _ hx _ hy hne ↦ by simp_all) (Fintype.card_fin n) (Fintype.card_fin q)
  simp only [Finset.card_singleton] at hle; omega

end ExtremalCodes

/-! ### 2. Restricted Johnson bound and even-distance Hamming Johnson bound -/

section JohnsonBounds

private lemma sum_coordNonzeroCount_eq_sum_hammingNorm {ι α : Type*}
    [Fintype ι] [Zero α] [DecidableEq α] (C : Finset (ι → α)) :
    ∑ i : ι, (C.card - coordSymbolCount C i 0) = ∑ x ∈ C, hammingNorm x := by
  have hcoord (i : ι) : C.card - coordSymbolCount C i 0 = (C.filter fun x ↦ x i ≠ 0).card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := C) (fun x : ι → α ↦ x i = 0)
    simp only [← coordSymbolCount_def C i 0, ne_eq] at hpart ⊢; omega
  simp_rw [hcoord, Finset.card_filter, hammingNorm, Finset.card_filter]; exact Finset.sum_comm

private lemma pair_dist_mul_le_sum_hammingDist {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} {d : ℕ} (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    (C.card : ℝ) * ((C.card : ℝ) - 1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) := by
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · simp only [h0, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  · have hpair_nat : C.card * (C.card - 1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := by
      have hrow : ∀ x ∈ C, (C.card - 1) * d ≤ ∑ y ∈ C, hammingDist x y := fun x hx ↦ by
        rw [← Finset.add_sum_erase C _ hx, hammingDist_self, zero_add]
        calc (C.card - 1) * d = ∑ _y ∈ C.erase x, d := by simp [Finset.card_erase_of_mem hx]
          _ ≤ ∑ y ∈ C.erase x, hammingDist x y := Finset.sum_le_sum fun y hy ↦
            hd x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      calc C.card * (C.card - 1) * d = ∑ _x ∈ C, (C.card - 1) * d := by
            simp [Finset.sum_const, mul_assoc]
        _ ≤ ∑ x ∈ C, ∑ y ∈ C, hammingDist x y := Finset.sum_le_sum hrow
    have hcast : (C.card : ℝ) * ((C.card : ℝ) - 1) * d =
        ((C.card * (C.card - 1) * d : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos]; simp
    rw [hcast]; exact_mod_cast hpair_nat

/-- **Coordinatewise nonzero Cauchy–Schwarz distance-sum bound**: for any code `C : Finset (ι → α)`
over an alphabet with `1 < Fintype.card α`, letting `m i = C.card - coordSymbolCount C i 0`,
`(|α| - 1) * ∑_{x, y ∈ C} d_H(x, y) ≤ 2 (|α| - 1) |C| ∑_i m_i - |α| ∑_i m_i^2`. -/
theorem boundedWeight_sum_hammingDist_le {ι α : Type*}
    [Fintype ι] [Fintype α] [Zero α] [DecidableEq α] (hα : 1 < Fintype.card α)
    (C : Finset (ι → α)) :
    ((Fintype.card α : ℝ) - 1) * ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) ≤
      2 * ((Fintype.card α : ℝ) - 1) * (C.card : ℝ) *
          ∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ) -
        (Fintype.card α : ℝ) * ∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ) ^ 2 := by
  have hsum_real : ∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ) =
      ∑ i : ι, ((C.card : ℝ) ^ 2 - ∑ a : α, (coordSymbolCount C i a : ℝ) ^ 2) := by
    have hcast : (∑ x ∈ C, ∑ y ∈ C, (hammingDist x y : ℝ)) =
        ∑ i : ι, ((C.card ^ 2 - ∑ a : α, coordSymbolCount C i a ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast sum_hammingDist_eq_sum_sq_card_sub_sum_coordSymbolCount_sq C
    rw [hcast]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Nat.cast_sub (sum_coordSymbolCount_sq_le_sq_card C i)]; push_cast; rfl
  rw [hsum_real, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let q : ℝ := Fintype.card α; let M : ℝ := C.card
  let c0 : ℝ := coordSymbolCount C i 0; let mi : ℝ := ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ)
  have hmi : mi = M - c0 := by
    simp only [mi, M, c0]; exact_mod_cast Nat.cast_sub (coordSymbolCount_le_card C i 0)
  have hsplit_sum : ∑ a ∈ Finset.univ.erase (0 : α), (coordSymbolCount C i a : ℝ) = mi := by
    have h := sum_coordSymbolCount C i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : α))] at h
    have hR : (coordSymbolCount C i 0 : ℝ) +
        ∑ a ∈ Finset.univ.erase (0 : α), (coordSymbolCount C i a : ℝ) = (C.card : ℝ) := by
      exact_mod_cast h
    linarith [show M = C.card from rfl]
  have hsplit_sq : ∑ a : α, (coordSymbolCount C i a : ℝ) ^ 2 =
      c0 ^ 2 + ∑ a ∈ Finset.univ.erase (0 : α), (coordSymbolCount C i a : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : α))]
  have hcs : mi ^ 2 ≤
      (q - 1) * ∑ a ∈ Finset.univ.erase (0 : α), (coordSymbolCount C i a : ℝ) ^ 2 := by
    have hcard_erase : ((Finset.univ.erase (0 : α)).card : ℝ) = q - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : α)), Finset.card_univ,
        Nat.cast_sub (by omega)]
      simp [q]
    rw [← hsplit_sum, ← hcard_erase]; exact sq_sum_le_card_mul_sum_sq
  change (q - 1) * (M ^ 2 - ∑ a : α, (coordSymbolCount C i a : ℝ) ^ 2) ≤
    2 * (q - 1) * M * mi - q * mi ^ 2
  rw [hsplit_sq, show c0 = M - mi by linarith]; nlinarith

private lemma johnson_quad_bound {ι α : Type*} [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y) :
    ((Fintype.card α : ℝ) - 1) * Fintype.card ι * ((C.card : ℝ) * ((C.card : ℝ) - 1) * d) ≤
      2 * ((Fintype.card α : ℝ) - 1) * Fintype.card ι * (C.card : ℝ) *
          (∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ)) -
        (Fintype.card α : ℝ) * (∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ)) ^ 2 := by
  have hqm1_pos : (0 : ℝ) < (Fintype.card α : ℝ) - 1 := by
    have h1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
    linarith
  have hn_pos : (0 : ℝ) < Fintype.card ι := by positivity
  let S : ℝ := ∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ)
  have hcs : S ^ 2 ≤ (Fintype.card ι : ℝ) *
      ∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ) ^ 2 := by
    simpa [S] using sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun i ↦ ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ))
  have h1 := (mul_le_mul_of_nonneg_left (pair_dist_mul_le_sum_hammingDist hd) hqm1_pos.le).trans
    (boundedWeight_sum_hammingDist_le hα C)
  have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
  change ((Fintype.card α : ℝ) - 1) * Fintype.card ι *
      ((C.card : ℝ) * ((C.card : ℝ) - 1) * d) ≤
    2 * ((Fintype.card α : ℝ) - 1) * Fintype.card ι * (C.card : ℝ) * S -
      (Fintype.card α : ℝ) * S ^ 2
  nlinarith

/-- **Bounded-Weight Johnson inequality**: if `0 < |ι|`, `1 < |α|`, every word in `C` has weight
at most `w ≤ (1 - |α|⁻¹) |ι|`, and distinct words of `C` are at distance at least `d`, then
`|C| * (|C| - 1) * d ≤ |C| ^ 2 * (2 * w - w ^ 2 / ((1 - |α|⁻¹) * |ι|))`. -/
theorem boundedWeight_johnson_ineq {ι α : Type*}
    [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d w : ℕ}
    (hw : ∀ c ∈ C, hammingNorm c ≤ w) (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hwr : (w : ℝ) ≤ (1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι) :
    (C.card : ℝ) * ((C.card : ℝ) - 1) * d ≤
      (C.card : ℝ) ^ 2 *
        (2 * w - (w : ℝ) ^ 2 / ((1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι)) := by
  let q : ℝ := Fintype.card α; let n : ℝ := Fintype.card ι
  let M : ℝ := C.card; let r : ℝ := 1 - q⁻¹
  have hq_pos : 0 < q := by positivity
  have hqm1_pos : 0 < q - 1 := by
    have h1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
    dsimp [q]; linarith
  have hn_pos : 0 < n := by positivity
  have hr_eq : r = (q - 1) / q := by dsimp [r]; field_simp
  let S : ℝ := ∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ)
  have hS_le : S ≤ M * w := by
    have hnat : ∑ i : ι, (C.card - coordSymbolCount C i 0) ≤ C.card * w := by
      rw [sum_coordNonzeroCount_eq_sum_hammingNorm]
      exact (Finset.sum_le_sum fun x hx ↦ hw x hx).trans_eq (by simp)
    dsimp [S, M]; exact_mod_cast hnat
  have hqw : q * (w : ℝ) ≤ (q - 1) * n := by
    have hmul : q * (w : ℝ) ≤ q * (r * n) := mul_le_mul_of_nonneg_left hwr hq_pos.le
    have hqr : q * (r * n) = (q - 1) * n := by rw [hr_eq]; field_simp
    linarith
  have h2 := johnson_quad_bound hι hα hd
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hM_nonneg : 0 ≤ M := Nat.cast_nonneg _
  have hquad : 2 * (q - 1) * n * M * S - q * S ^ 2 ≤
      2 * (q - 1) * n * M * (M * w) - q * (M * w) ^ 2 := by
    have hdiff : (2 * (q - 1) * n * M * (M * w) - q * (M * w) ^ 2) -
        (2 * (q - 1) * n * M * S - q * S ^ 2) =
        (M * w - S) * (2 * (q - 1) * n * M - q * (M * w + S)) := by ring
    linarith [mul_nonneg (sub_nonneg.mpr hS_le)
      (show 0 ≤ 2 * (q - 1) * n * M - q * (M * w + S) by nlinarith)]
  have hcomb : (q - 1) * n * (M * (M - 1) * d) ≤
      (q - 1) * n * (M ^ 2 * (2 * w - (w : ℝ) ^ 2 / (r * n))) := by
    have hrhs : (q - 1) * n * (M ^ 2 * (2 * w - (w : ℝ) ^ 2 / (r * n))) =
        2 * (q - 1) * n * M * (M * w) - q * (M * w) ^ 2 := by rw [hr_eq]; field_simp
    change (q - 1) * n * (M * (M - 1) * d) ≤ 2 * (q - 1) * n * M * S - q * S ^ 2 at h2; linarith
  exact le_of_mul_le_mul_left hcomb (mul_pos hqm1_pos hn_pos)

/-- **Restricted Johnson Bound**: for a constant-weight-`w` code `C : Finset (ι → α)` with
`0 < |ι|`, `1 < |α|`, pairwise distance at least `d`, and positive Johnson denominator
`Δ = d - 2 * w + |α| * w ^ 2 / ((|α| - 1) * |ι|) > 0`, one has `|C| ≤ d / Δ`. -/
theorem restricted_johnson_bound {ι α : Type*}
    [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d w : ℕ}
    (hw : ∀ c ∈ C, hammingNorm c = w) (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hden : 0 < (d : ℝ) - 2 * w + (Fintype.card α : ℝ) * w ^ 2 /
      (((Fintype.card α : ℝ) - 1) * Fintype.card ι)) :
    (C.card : ℝ) ≤ (d : ℝ) / ((d : ℝ) - 2 * w + (Fintype.card α : ℝ) * w ^ 2 /
      (((Fintype.card α : ℝ) - 1) * Fintype.card ι)) := by
  rcases Nat.eq_zero_or_pos C.card with h0 | hM_pos
  · simp only [h0, Nat.cast_zero]; exact div_nonneg (Nat.cast_nonneg d) hden.le
  · let q : ℝ := Fintype.card α; let n : ℝ := Fintype.card ι; let M : ℝ := C.card
    let Δ : ℝ := (d : ℝ) - 2 * w + q * w ^ 2 / ((q - 1) * n)
    have hqm1_pos : 0 < q - 1 := by
      have h1 : (1 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast hα
      dsimp [q]; linarith
    have hn_pos : 0 < n := by positivity
    have hS_eq : ∑ i : ι, ((C.card - coordSymbolCount C i 0 : ℕ) : ℝ) = M * w := by
      have hnat : ∑ i : ι, (C.card - coordSymbolCount C i 0) = C.card * w := by
        rw [sum_coordNonzeroCount_eq_sum_hammingNorm]
        exact (Finset.sum_congr rfl fun x hx ↦ hw x hx).trans (by simp)
      dsimp [M]; exact_mod_cast hnat
    have h2 := johnson_quad_bound hι hα hd; rw [hS_eq] at h2
    have h3 : (q - 1) * n * M * (M * Δ - d) ≤ 0 := by
      have heq : (q - 1) * n * M * (M * Δ - d) = ((q - 1) * n * (M * (M - 1) * d)) -
          (2 * (q - 1) * n * M * (M * w) - q * (M * w) ^ 2) := by
        dsimp [Δ]; field_simp; ring
      linarith
    have h4 := nonpos_of_mul_nonpos_right h3 (mul_pos (mul_pos hqm1_pos hn_pos) (by positivity))
    exact (le_div_iff₀ hden).mpr (by linarith)

/-- Floor form of the Restricted Johnson Bound for constant-weight codes. -/
theorem restricted_johnson_floor_bound {ι α : Type*}
    [Fintype ι] [Fintype α] [Zero α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d w : ℕ}
    (hw : ∀ c ∈ C, hammingNorm c = w) (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hden : 0 < (d : ℝ) - 2 * w + (Fintype.card α : ℝ) * w ^ 2 /
      (((Fintype.card α : ℝ) - 1) * Fintype.card ι)) :
    C.card ≤ Nat.floor ((d : ℝ) / ((d : ℝ) - 2 * w + (Fintype.card α : ℝ) * w ^ 2 /
      (((Fintype.card α : ℝ) - 1) * Fintype.card ι))) :=
  Nat.le_floor (restricted_johnson_bound hι hα hw hd hden)

/-- Real-valued Restricted Johnson Bound on `maxHammingConstWeightCodeCard q n d w`. -/
theorem maxHammingConstWeightCodeCard_cast_le_restrictedJohnson {q n d w : ℕ}
    (hn : 0 < n) (hq : 1 < q)
    (hden : 0 < (d : ℝ) - 2 * w + (q : ℝ) * w ^ 2 / (((q : ℝ) - 1) * n)) :
    (maxHammingConstWeightCodeCard q n d w : ℝ) ≤
      (d : ℝ) / ((d : ℝ) - 2 * w + (q : ℝ) * w ^ 2 / (((q : ℝ) - 1) * n)) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hw, hd, hcard⟩ := exists_hammingConstWeightCode_card_eq (q := q) n d w
  rw [← hcard]
  simpa [Fintype.card_fin] using restricted_johnson_bound (ι := Fin n) (α := Fin q)
    (by simpa using hn) (by simpa using hq) hw hd (by simpa using hden)

/-- Floor form of the Restricted Johnson Bound on `maxHammingConstWeightCodeCard q n d w`. -/
theorem maxHammingConstWeightCodeCard_le_restrictedJohnson {q n d w : ℕ}
    (hn : 0 < n) (hq : 1 < q)
    (hden : 0 < (d : ℝ) - 2 * w + (q : ℝ) * w ^ 2 / (((q : ℝ) - 1) * n)) :
    maxHammingConstWeightCodeCard q n d w ≤
      Nat.floor ((d : ℝ) / ((d : ℝ) - 2 * w + (q : ℝ) * w ^ 2 / (((q : ℝ) - 1) * n))) :=
  Nat.le_floor (maxHammingConstWeightCodeCard_cast_le_restrictedJohnson hn hq hden)

/-- Division-free natural-number **Even-Distance Hamming Johnson Bound**:
`A_q(n, 2t + 2) * (V_q(n, t) * A_q(n, 2t + 2, t + 1) + V_q^\circ(n, t + 1)) ≤
q^n * A_q(n, 2t + 2, t + 1)`. -/
theorem maxHammingCodeCard_even_johnson_mul_le (q n t : ℕ) :
    maxHammingCodeCard q n (2 * t + 2) *
        (hammingBallVolume q n t * maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) +
          hammingSphereVolume q n (t + 1)) ≤
      q ^ n * maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hammingSphereVolume_def]
    · obtain ⟨C, _, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard 0 n (2 * t + 2)
      have hC0 : C = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun x _ ↦ Fin.elim0 (x ⟨0, hn⟩)
      rw [hC0, Finset.card_empty] at hcard; simp [← hcard]
  have : NeZero q := ⟨by omega⟩
  obtain ⟨C, hsep, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n (2 * t + 2)
  let U : Finset (Fin n → Fin q) := C.biUnion fun c ↦ hammingBall c t
  let R : Finset (Fin n → Fin q) := Finset.univ \ U
  have hdisj : (C : Set (Fin n → Fin q)).PairwiseDisjoint fun c ↦ hammingBall c t := by
    rcases (C : Set (Fin n → Fin q)).subsingleton_or_nontrivial with hsub | hnt
    · exact Set.Subsingleton.pairwise hsub _
    · exact pairwiseDisjoint_hammingBall_of_two_mul_add_one_le_hammingMinDist
        (by have hd := (Set.le_hammingMinDist_iff hnt).mpr hsep; omega)
  have hU_card : U.card = C.card * hammingBallVolume q n t := by
    rw [Finset.card_biUnion hdisj]; simp [Fintype.card_fin]
  have hUR : U.card + R.card = q ^ n := by
    have hpart := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
    simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hpart
    rw [← hpart, add_comm]
  let P := (C ×ˢ R).filter fun p ↦ hammingDist p.1 p.2 = t + 1
  have hP_left : P.card = C.card * hammingSphereVolume q n (t + 1) := by
    rw [Finset.card_filter, Finset.sum_product]
    have hterm : ∀ c ∈ C,
        (∑ y ∈ R, if hammingDist c y = t + 1 then 1 else 0) = hammingSphereVolume q n (t + 1) := by
      intro c hc
      have heq : R.filter (fun y ↦ hammingDist c y = t + 1) = hammingSphere c (t + 1) := by
        ext y
        simp only [Finset.mem_filter, R, Finset.mem_sdiff, Finset.mem_univ, true_and,
          mem_hammingSphere, U, Finset.mem_biUnion, mem_hammingBall]
        refine ⟨fun h ↦ h.2, fun hy ↦ ⟨?_, hy⟩⟩
        rintro ⟨c', hc', hyc'⟩
        by_cases hcc' : c' = c
        · subst hcc'; omega
        · have hsep_cc' := hsep c' hc' c hc hcc'
          have htri := hammingDist_triangle c' y c
          rw [hammingDist_comm y c, hy] at htri; omega
      rw [← Finset.card_filter, heq, card_hammingSphere]; simp [Fintype.card_fin]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  let A := maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1)
  have hP_right : P.card ≤ R.card * A := by
    rw [Finset.card_filter, Finset.sum_product_right]
    calc ∑ y ∈ R, ∑ c ∈ C, (if hammingDist c y = t + 1 then 1 else 0)
        ≤ ∑ _y ∈ R, A := Finset.sum_le_sum fun y _ ↦ by
          rw [← Finset.card_filter]
          let Φ : (Fin n → Fin q) ≃ (Fin n → Fin q) :=
            hammingIsometry (Equiv.refl (Fin n)) (fun i ↦ Equiv.swap (y i) 0)
          have hΦy : Φ y = 0 := by ext i; simp [Φ]
          let Cy := (C.filter fun c ↦ hammingDist c y = t + 1).image Φ
          rw [← card_image_hammingIsometry (C.filter fun c ↦ hammingDist c y = t + 1)
            (Equiv.refl (Fin n)) (fun i ↦ Equiv.swap (y i) 0)]
          change Cy.card ≤ A
          refine card_le_maxHammingConstWeightCodeCard (fun z hz ↦ ?_) (fun x hx z hz hxz ↦ ?_)
            (Fintype.card_fin n) (Fintype.card_fin q)
          · rcases Finset.mem_image.mp hz with ⟨c, hc, rfl⟩
            rw [← hammingDist_zero_right, ← hΦy, hammingDist_hammingIsometry]
            exact (Finset.mem_filter.mp hc).2
          · rcases Finset.mem_image.mp hx with ⟨c₁, hc₁, rfl⟩
            rcases Finset.mem_image.mp hz with ⟨c₂, hc₂, rfl⟩
            rw [hammingDist_hammingIsometry]
            exact hsep c₁ (Finset.mem_filter.mp hc₁).1 c₂ (Finset.mem_filter.mp hc₂).1
              (fun h ↦ hxz (congrArg Φ h))
      _ = R.card * A := by simp
  rw [← hcard]
  calc C.card * (hammingBallVolume q n t * A + hammingSphereVolume q n (t + 1))
      = (C.card * hammingBallVolume q n t) * A + C.card * hammingSphereVolume q n (t + 1) := by ring
    _ ≤ U.card * A + R.card * A := by
      rw [← hU_card, ← hP_left]; exact Nat.add_le_add_left hP_right _
    _ = q ^ n * A := by rw [← add_mul, hUR]

/-- **Even-Distance Hamming Johnson Bound**: for `2 ≤ q` and `0 < hammingSphereVolume q n (t + 1)`,
`(A_q(n, 2t + 2) : ℝ) ≤ q^n / (V_q(n, t) + V_q^\circ(n, t + 1) / A_q(n, 2t + 2, t + 1))`. -/
theorem maxHammingCodeCard_even_johnson_le {q n t : ℕ} (hq : 2 ≤ q)
    (hsph : 0 < hammingSphereVolume q n (t + 1)) :
    (maxHammingCodeCard q n (2 * t + 2) : ℝ) ≤
      (q : ℝ) ^ n /
        ((hammingBallVolume q n t : ℝ) +
          (hammingSphereVolume q n (t + 1) : ℝ) /
            (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ)) := by
  have hA_real : (0 : ℝ) < maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) := by
    exact_mod_cast maxHammingConstWeightCodeCard_pos (by omega) hsph
  have hvol : (0 : ℝ) < hammingBallVolume q n t := by exact_mod_cast hammingBallVolume_pos q n t
  have hden_pos : (0 : ℝ) < (hammingBallVolume q n t : ℝ) +
      (hammingSphereVolume q n (t + 1) : ℝ) /
        (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ) := by positivity
  have hmul : (maxHammingCodeCard q n (2 * t + 2) : ℝ) *
      ((hammingBallVolume q n t : ℝ) *
        (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ) +
        (hammingSphereVolume q n (t + 1) : ℝ)) ≤
      (q : ℝ) ^ n * (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ) := by
    exact_mod_cast maxHammingCodeCard_even_johnson_mul_le q n t
  rw [le_div_iff₀ hden_pos]
  refine le_of_mul_le_mul_right ?_ hA_real
  calc (maxHammingCodeCard q n (2 * t + 2) : ℝ) *
        ((hammingBallVolume q n t : ℝ) + (hammingSphereVolume q n (t + 1) : ℝ) /
          (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ)) *
        (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ)
      = (maxHammingCodeCard q n (2 * t + 2) : ℝ) *
          ((hammingBallVolume q n t : ℝ) *
            (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ) +
            (hammingSphereVolume q n (t + 1) : ℝ)) := by field_simp
    _ ≤ (q : ℝ) ^ n * (maxHammingConstWeightCodeCard q n (2 * t + 2) (t + 1) : ℝ) := hmul

end JohnsonBounds

/-! ### 3. The Elias bound -/

section EliasBound

/-- **Ball-intersection averaging**: for any finite code `C : Finset (ι → α)` over a nonempty
finite alphabet `α` and any radius `w`, there exists `x₀ : ι → α` with
`C.card * V_{|α|}(|ι|, w) ≤ |α|^{|ι|} * (C ∩ hammingBall x₀ w).card`. -/
theorem exists_card_inter_hammingBall_ge {ι α : Type*}
    [Fintype ι] [Fintype α] [Nonempty α] [DecidableEq α] (C : Finset (ι → α)) (w : ℕ) :
    ∃ x₀ : ι → α,
      C.card * hammingBallVolume (Fintype.card α) (Fintype.card ι) w ≤
        Fintype.card α ^ Fintype.card ι * (C ∩ hammingBall x₀ w).card := by
  classical
  have hsum : ∑ x : ι → α, (C ∩ hammingBall x w).card =
      C.card * hammingBallVolume (Fintype.card α) (Fintype.card ι) w := by
    have hterm (x : ι → α) :
        (C ∩ hammingBall x w).card = ∑ c ∈ C, if c ∈ hammingBall x w then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1
    simp_rw [hterm]; rw [Finset.sum_comm]
    have hinner (c : ι → α) :
        (∑ x : ι → α, if c ∈ hammingBall x w then (1 : ℕ) else 0) =
          hammingBallVolume (Fintype.card α) (Fintype.card ι) w := by
      have hcomm : (∑ x : ι → α, if c ∈ hammingBall x w then (1 : ℕ) else 0) =
          ∑ x : ι → α, if x ∈ hammingBall c w then 1 else 0 :=
        Finset.sum_congr rfl fun x _ ↦ by simp [mem_hammingBall, hammingDist_comm]
      rw [hcomm, ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        card_hammingBall]
    simp_rw [hinner, Finset.sum_const, smul_eq_mul]
  obtain ⟨x₀, -, hx₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ι → α))
    (fun x ↦ (C ∩ hammingBall x w).card) Finset.univ_nonempty
  refine ⟨x₀, ?_⟩
  calc C.card * hammingBallVolume (Fintype.card α) (Fintype.card ι) w
      = ∑ x : ι → α, (C ∩ hammingBall x w).card := hsum.symm
    _ ≤ ∑ _x : ι → α, (C ∩ hammingBall x₀ w).card := Finset.sum_le_sum hx₀_max
    _ = Fintype.card α ^ Fintype.card ι * (C ∩ hammingBall x₀ w).card := by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_pi]

/-- **The Elias Bound**: for `0 < |ι|`, `1 < |α|`, a code `C : Finset (ι → α)` with pairwise
distance at least `d`, and radius `w ≤ r * |ι|` (where `r = 1 - |α|⁻¹`) satisfying
`0 < w^2 - 2 r |ι| w + r |ι| d`, one has
`|C| ≤ (r |ι| d / (w^2 - 2 r |ι| w + r |ι| d)) * (|α|^{|ι|} / V_{|α|}(|ι|, w))`. -/
theorem elias_bound {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (hι : 0 < Fintype.card ι) (hα : 1 < Fintype.card α) {C : Finset (ι → α)} {d w : ℕ}
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hwr : (w : ℝ) ≤ (1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι)
    (hden : 0 < (w : ℝ) ^ 2 - 2 * (1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι * w +
      (1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι * d) :
    (C.card : ℝ) ≤
      ((1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι * d /
        ((w : ℝ) ^ 2 - 2 * (1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι * w +
          (1 - (Fintype.card α : ℝ)⁻¹) * Fintype.card ι * d)) *
        ((Fintype.card α : ℝ) ^ Fintype.card ι /
          hammingBallVolume (Fintype.card α) (Fintype.card ι) w) := by
  classical
  have : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := exists_card_inter_hammingBall_ge C w
  let q := Fintype.card α; have : NeZero q := ⟨by omega⟩
  let σ₀ : α ≃ Fin q := Fintype.equivFin α
  let Φ := hammingIsometry (Equiv.refl ι) (fun i ↦ σ₀.trans (Equiv.swap (σ₀ (x₀ i)) 0))
  have hΦx₀ : Φ x₀ = 0 := by ext i; simp [Φ]
  let C₀ : Finset (ι → Fin q) := (C ∩ hammingBall x₀ w).image Φ
  have hC₀_wt : ∀ c ∈ C₀, hammingNorm c ≤ w := by
    rintro c hc; rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
    rw [← hammingDist_zero_right, ← hΦx₀, hammingDist_hammingIsometry, hammingDist_comm]
    exact mem_hammingBall.mp (Finset.mem_inter.mp hx).2
  have hC₀_sep : ∀ x ∈ C₀, ∀ y ∈ C₀, x ≠ y → d ≤ hammingDist x y := by
    rintro x hx y hy hne; rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩; rw [hammingDist_hammingIsometry]
    exact hd x' (Finset.mem_inter.mp hx').1 y' (Finset.mem_inter.mp hy').1
      (fun h ↦ hne (congrArg Φ h))
  have hbw := boundedWeight_johnson_ineq (ι := ι) (α := Fin q) hι (by simpa [q] using hα)
    hC₀_wt hC₀_sep (by simpa [q] using hwr)
  let r : ℝ := 1 - (Fintype.card α : ℝ)⁻¹; let n : ℝ := Fintype.card ι
  let D : ℝ := (w : ℝ) ^ 2 - 2 * r * n * w + r * n * d; let K : ℝ := C₀.card
  have hr_pos : 0 < r := by
    have hq1 : (1 : ℝ) < Fintype.card α := by exact_mod_cast hα
    dsimp [r]; rw [sub_pos, inv_lt_one_iff₀]; exact Or.inr hq1
  have hn_pos : 0 < n := by positivity
  have hrn_pos : 0 < r * n := mul_pos hr_pos hn_pos
  have hV_pos : (0 : ℝ) < hammingBallVolume (Fintype.card α) (Fintype.card ι) w := by
    exact_mod_cast hammingBallVolume_pos (Fintype.card α) (Fintype.card ι) w
  have hK_bound : K ≤ r * n * d / D := by
    rcases eq_or_lt_of_le (Nat.cast_nonneg C₀.card : (0 : ℝ) ≤ K) with hK0 | hKpos
    · dsimp [K]; rw [← hK0]; exact div_nonneg (mul_nonneg hrn_pos.le (Nat.cast_nonneg d)) hden.le
    · have hbw' : K * (K - 1) * d ≤ K ^ 2 * (2 * w - (w : ℝ) ^ 2 / (r * n)) := by
        simpa [q, K, r, n] using hbw
      have hmul := mul_le_mul_of_nonneg_left hbw' hrn_pos.le
      have hrearr : K * (K * D - r * n * d) ≤ 0 := by
        have heq : K * (K * D - r * n * d) = r * n * (K * (K - 1) * d) -
            r * n * (K ^ 2 * (2 * w - (w : ℝ) ^ 2 / (r * n))) := by dsimp [D]; field_simp; ring
        linarith
      exact (le_div_iff₀ hden).mpr
        (by linarith [nonpos_of_mul_nonpos_right hrearr (show 0 < K from hKpos)])
  have hx₀_real : (C.card : ℝ) * (hammingBallVolume (Fintype.card α) (Fintype.card ι) w : ℝ) ≤
      (Fintype.card α : ℝ) ^ Fintype.card ι * K := by
    dsimp [K]; rw [card_image_hammingIsometry]; exact_mod_cast hx₀
  have hC_le_K : (C.card : ℝ) ≤ K * ((Fintype.card α : ℝ) ^ Fintype.card ι /
      hammingBallVolume (Fintype.card α) (Fintype.card ι) w) := by
    rw [mul_div_assoc', le_div_iff₀ hV_pos]; linarith
  exact hC_le_K.trans (mul_le_mul_of_nonneg_right hK_bound (by positivity))

/-- Extremal Elias bound on `maxHammingCodeCard q n d`. -/
theorem maxHammingCodeCard_elias_le {q n d w : ℕ} (hn : 0 < n) (hq : 1 < q)
    (hwr : (w : ℝ) ≤ (1 - (q : ℝ)⁻¹) * n)
    (hden : 0 < (w : ℝ) ^ 2 - 2 * (1 - (q : ℝ)⁻¹) * n * w + (1 - (q : ℝ)⁻¹) * n * d) :
    (maxHammingCodeCard q n d : ℝ) ≤
      ((1 - (q : ℝ)⁻¹) * n * d /
        ((w : ℝ) ^ 2 - 2 * (1 - (q : ℝ)⁻¹) * n * w + (1 - (q : ℝ)⁻¹) * n * d)) *
        ((q : ℝ) ^ n / hammingBallVolume q n w) := by
  obtain ⟨C, hsep, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n d
  rw [← hcard]
  simpa [Fintype.card_fin] using elias_bound (ι := Fin n) (α := Fin q)
    (by simpa using hn) (by simpa using hq) hsep (by simpa using hwr) (by simpa using hden)

end EliasBound

/-! ### 4. Character-sum Krawtchouk identity and Hamming linear programming bound -/

section CharacterSumKrawtchouk

/-- **Character-sum Krawtchouk identity**: for any finite commutative ring `R`, primitive additive
character `ψ : AddChar R S` into an integral domain `S`, finite coordinate type `ι`, word
`u : ι → R`, and weight `k : ℕ`, summing `ψ (u ⬝ᵥ v)` over all words `v` of Hamming weight `k`
evaluates to `krawtchouk |R| |ι| k (hammingNorm u)`. -/
theorem sum_hammingNorm_eq_addChar_dotProduct {ι R S : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R] [Fintype R] [DecidableEq R] [CommRing S] [IsDomain S]
    {ψ : AddChar R S} (hψ : ψ.IsPrimitive) (u : ι → R) (k : ℕ) :
    ∑ v ∈ Finset.univ.filter (fun v : ι → R ↦ hammingNorm v = k), ψ (u ⬝ᵥ v) =
      (krawtchouk (Fintype.card R) (Fintype.card ι) k (hammingNorm u) : S) := by
  have hfourier := Submodule.sum_addChar_dotProduct_smul_weightMonomial hψ u
  let φ : MvPolynomial (Fin 2) S →ₐ[S] Polynomial S :=
    MvPolynomial.aeval ![1, (Polynomial.X : Polynomial S)]
  have heval := congrArg (fun P ↦ (φ P).coeff k) hfourier
  have hlhs :
      (φ (∑ v : ι → R, ψ (u ⬝ᵥ v) •
          (MvPolynomial.X 0 ^ (Fintype.card ι - hammingNorm v) *
            MvPolynomial.X 1 ^ hammingNorm v : MvPolynomial (Fin 2) S))).coeff k =
        ∑ v ∈ Finset.univ.filter (fun v : ι → R ↦ hammingNorm v = k), ψ (u ⬝ᵥ v) := by
    simp only [map_sum, map_smul, map_mul, map_pow, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, one_mul, Polynomial.finsetSum_coeff,
      AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow, smul_eq_mul, mul_ite, mul_one,
      mul_zero, φ]
    simp_rw [eq_comm (a := k)]; rw [← Finset.sum_filter]
  have hrhs :
      (φ ((MvPolynomial.X 0 + (Fintype.card R - 1 : MvPolynomial (Fin 2) S) * MvPolynomial.X 1) ^
          (Fintype.card ι - hammingNorm u) *
          (MvPolynomial.X 0 - MvPolynomial.X 1) ^ hammingNorm u)).coeff k =
        (krawtchouk (Fintype.card R) (Fintype.card ι) k (hammingNorm u) : S) := by
    have hmap :
        φ ((MvPolynomial.X 0 + (Fintype.card R - 1 : MvPolynomial (Fin 2) S) * MvPolynomial.X 1) ^
            (Fintype.card ι - hammingNorm u) *
            (MvPolynomial.X 0 - MvPolynomial.X 1) ^ hammingNorm u) =
          Polynomial.map (Int.castRingHom S)
            ((1 + (Fintype.card R - 1 : Polynomial ℤ) * Polynomial.X) ^
              (Fintype.card ι - hammingNorm u) *
              (1 - Polynomial.X) ^ hammingNorm u) := by
      simp [φ, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_sub]
    rw [hmap, Polynomial.coeff_map, coeff_krawtchouk_generating]; rfl
  exact hlhs.symm.trans (heval.trans hrhs)

/-- Specialization of the character-sum Krawtchouk identity to `ZMod q` with any primitive `q`-th
root of unity `ξ : ℂ`. -/
theorem sum_hammingNorm_eq_zmod_pow_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} [NeZero q] {ξ : ℂ} (hξ : IsPrimitiveRoot ξ q) (u : ι → ZMod q) (k : ℕ) :
    ∑ v ∈ Finset.univ.filter (fun v : ι → ZMod q ↦ hammingNorm v = k), ξ ^ (u ⬝ᵥ v).val =
      (krawtchouk q (Fintype.card ι) k (hammingNorm u) : ℂ) := by
  have hψ := AddChar.zmodChar_primitive_of_primitive_root q hξ
  simpa [AddChar.zmodChar_apply, ZMod.card] using sum_hammingNorm_eq_addChar_dotProduct hψ u k

/-- Specialization of the character-sum Krawtchouk identity to any finite field `F` using
`AddChar.FiniteField.primitiveChar_to_Complex`. -/
theorem sum_hammingNorm_eq_primitiveChar_to_Complex_dotProduct {ι F : Type*}
    [Fintype ι] [DecidableEq ι] [Field F] [Fintype F] [DecidableEq F] (u : ι → F) (k : ℕ) :
    ∑ v ∈ Finset.univ.filter (fun v : ι → F ↦ hammingNorm v = k),
        AddChar.FiniteField.primitiveChar_to_Complex F (u ⬝ᵥ v) =
      (krawtchouk (Fintype.card F) (Fintype.card ι) k (hammingNorm u) : ℂ) :=
  sum_hammingNorm_eq_addChar_dotProduct
    (AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F) u k

/-- **Krawtchouk column-sum identity**: for every `q, N : ℕ` and `x ≤ N`,
`∑_{k = 0}^N K_k^{(q, N)}(x) = q ^ N` if `x = 0` and `0` otherwise. -/
theorem sum_krawtchouk_eq_pow_ite (q N : ℕ) {x : ℕ} (hx : x ≤ N) :
    ∑ k ∈ Finset.range (N + 1), krawtchouk q N k x = if x = 0 then (q : ℤ) ^ N else 0 := by
  let P : Polynomial ℤ :=
    (1 + (q - 1 : Polynomial ℤ) * Polynomial.X) ^ (N - x) * (1 - Polynomial.X) ^ x
  have hdeg1 : (1 + (q - 1 : Polynomial ℤ) * Polynomial.X).natDegree ≤ 1 := by
    rw [show (q - 1 : Polynomial ℤ) = Polynomial.C ((q : ℤ) - 1) by simp]
    have hmul : (Polynomial.C ((q : ℤ) - 1) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
    exact (Polynomial.natDegree_add_le _ _).trans (by simpa using hmul)
  have hdeg2 : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp)
  have hdegP : P.natDegree ≤ N := by
    have h1 : P.natDegree ≤ ((1 + (q - 1 : Polynomial ℤ) * Polynomial.X) ^ (N - x)).natDegree +
        ((1 - Polynomial.X : Polynomial ℤ) ^ x).natDegree := Polynomial.natDegree_mul_le
    have h2 : ((1 + (q - 1 : Polynomial ℤ) * Polynomial.X) ^ (N - x)).natDegree ≤ N - x :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (N - x) hdeg1)
    have h3 : ((1 - Polynomial.X : Polynomial ℤ) ^ x).natDegree ≤ x :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left x hdeg2)
    omega
  have heval_sum : P.eval 1 = ∑ k ∈ Finset.range (N + 1), krawtchouk q N k x := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegP)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [P, coeff_krawtchouk_generating]
  rw [← heval_sum]
  simp only [P, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_natCast, mul_one,
    sub_self]
  rw [show (1 : ℤ) + ((q : ℤ) - 1) = (q : ℤ) by ring]
  rcases Nat.eq_zero_or_pos x with rfl | hx_pos
  · simp
  · simp [hx_pos.ne', zero_pow hx_pos.ne']

end CharacterSumKrawtchouk

section HammingLPBound

/-- Feasibility predicate for the Delsarte Hamming linear program of parameters `(q, n, d)`:
a distance-distribution vector `B : Fin (n + 1) → ℝ` satisfies `B 0 = 1`, `B i = 0` for
`1 ≤ i < d`, `0 ≤ B i` for all `i`, and `0 ≤ ∑ i, B i * K_k(i)` for all `k`. -/
@[expose]
def IsHammingLPFeasible (q n d : ℕ) (B : Fin (n + 1) → ℝ) : Prop :=
  B 0 = 1 ∧
    (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧
    (∀ i : Fin (n + 1), 0 ≤ B i) ∧
    (∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ))

/-- Definitional expansion of `TauCeti.IsHammingLPFeasible`. -/
theorem isHammingLPFeasible_def (q n d : ℕ) (B : Fin (n + 1) → ℝ) :
    IsHammingLPFeasible q n d B =
      (B 0 = 1 ∧
        (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ B i) ∧
        (∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ))) := rfl

/-- Equivalence characterization of `TauCeti.IsHammingLPFeasible`. -/
@[grind =]
theorem isHammingLPFeasible_iff {q n d : ℕ} {B : Fin (n + 1) → ℝ} :
    IsHammingLPFeasible q n d B ↔
      B 0 = 1 ∧
        (∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0) ∧
        (∀ i : Fin (n + 1), 0 ≤ B i) ∧
        (∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ)) :=
  Iff.rfl

private lemma isHammingLPFeasible_single_zero {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    IsHammingLPFeasible q n d (fun i : Fin (n + 1) ↦ if i = 0 then (1 : ℝ) else 0) := by
  refine ⟨by simp, fun i hi _ ↦ by simp [show i ≠ 0 from fun h ↦ by simp [h] at hi],
    fun i ↦ by dsimp; split_ifs <;> norm_num, fun k ↦ ?_⟩
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Fin.val_zero]
  rw [krawtchouk_def, Finset.sum_eq_single 0]
  · simp only [pow_zero, one_mul, Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, mul_one,
      Int.cast_mul, Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      linarith
    positivity
  · intro a _ ha0; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero ha0)]; simp
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k.val)) hmem

/-- Every feasible vector `B` for the Hamming linear program satisfies `∑ i, B i ≤ q ^ n`. -/
theorem sum_le_pow_of_isHammingLPFeasible {q n d : ℕ} {B : Fin (n + 1) → ℝ}
    (hB : IsHammingLPFeasible q n d B) :
    ∑ i : Fin (n + 1), B i ≤ (q : ℝ) ^ n := by
  obtain ⟨h0, -, -, hdual⟩ := isHammingLPFeasible_iff.mp hB
  calc ∑ i : Fin (n + 1), B i
      = ∑ i : Fin (n + 1), B i * (krawtchouk q n (0 : Fin (n + 1)).val i.val : ℝ) := by
        simp [krawtchouk_zero]
    _ ≤ ∑ k : Fin (n + 1), ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ) :=
      Finset.single_le_sum (fun k _ ↦ hdual k) (Finset.mem_univ 0)
    _ = ∑ i : Fin (n + 1), B i * ∑ k : Fin (n + 1), (krawtchouk q n k.val i.val : ℝ) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    _ = ∑ i : Fin (n + 1), B i * (if i.val = 0 then (q : ℝ) ^ n else 0) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
      have hcol := sum_krawtchouk_eq_pow_ite q n (Nat.lt_succ_iff.mp i.isLt)
      rw [← Fin.sum_univ_eq_sum_range] at hcol
      have hcast : ((∑ k : Fin (n + 1), krawtchouk q n k.val i.val : ℤ) : ℝ) =
          ((if i.val = 0 then (q : ℤ) ^ n else 0 : ℤ) : ℝ) := by exact_mod_cast hcol
      simpa using hcast
    _ = (q : ℝ) ^ n := by
      have hterm (i : Fin (n + 1)) :
          B i * (if i.val = 0 then (q : ℝ) ^ n else 0) = if i = 0 then (q : ℝ) ^ n else 0 := by
        by_cases hi : i = 0
        · subst hi; simp [h0]
        · simp [hi, Fin.val_ne_zero_iff.mpr hi]
      simp_rw [hterm]; simp

/-- Attainment of the Hamming linear programming maximum by compactness of the feasible polytope
inside `[0, q^n]^{n + 1}` whenever `1 ≤ q`. -/
theorem exists_isGreatest_hammingLPObjective {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    ∃ B : Fin (n + 1) → ℝ, IsHammingLPFeasible q n d B ∧
      IsGreatest ((fun B' : Fin (n + 1) → ℝ ↦ ∑ i, B' i) '' {B' | IsHammingLPFeasible q n d B'})
        (∑ i, B i) := by
  let S : Set (Fin (n + 1) → ℝ) := {B | IsHammingLPFeasible q n d B}
  let K : Set (Fin (n + 1) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) ((q : ℝ) ^ n)
  have hSK : S ⊆ K := fun B hB i _ ↦ ⟨hB.2.2.1 i,
    (Finset.single_le_sum (fun j _ ↦ hB.2.2.1 j) (Finset.mem_univ i)).trans
      (sum_le_pow_of_isHammingLPFeasible hB)⟩
  have hS_closed : IsClosed S := by
    have h0 : IsClosed {B : Fin (n + 1) → ℝ | B 0 = 1} :=
      isClosed_singleton.preimage (continuous_apply 0)
    have h1 : IsClosed {B : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d →
        B i = 0} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_singleton.preimage (continuous_apply i)
    have h2 : IsClosed {B : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 ≤ B i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)
    have h3 : IsClosed {B : Fin (n + 1) → ℝ |
        ∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ)} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun k ↦ ?_
      change IsClosed
        ((fun B : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ)) ⁻¹'
          Set.Ici 0)
      exact isClosed_Ici.preimage (by fun_prop)
    have hSeq : S = {B : Fin (n + 1) → ℝ | B 0 = 1} ∩
        {B : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 1 ≤ i.val → i.val < d → B i = 0} ∩
        {B : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), 0 ≤ B i} ∩
        {B : Fin (n + 1) → ℝ |
          ∀ k : Fin (n + 1), 0 ≤ ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ)} := by
      ext B; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, isHammingLPFeasible_iff]; tauto
    rw [hSeq]; exact ((h0.inter h1).inter h2).inter h3
  have hS_compact : IsCompact S := (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    hS_closed hSK
  have hS_ne : S.Nonempty :=
    ⟨fun i ↦ if i = 0 then (1 : ℝ) else 0, isHammingLPFeasible_single_zero hq n d⟩
  obtain ⟨B, hBS, hBmax⟩ := hS_compact.exists_isMaxOn hS_ne
    (by fun_prop : Continuous fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i).continuousOn
  exact ⟨B, hBS, ⟨B, hBS, rfl⟩, by rintro _ ⟨B', hB', rfl⟩; exact hBmax hB'⟩

/-- The Hamming linear programming upper bound $\mathrm{LP}_q(n, d)$. -/
@[expose]
noncomputable def hammingLPBound (q n d : ℕ) : ℝ :=
  sSup ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) '' {B | IsHammingLPFeasible q n d B})

/-- Definitional expansion of `TauCeti.hammingLPBound`. -/
theorem hammingLPBound_def (q n d : ℕ) :
    hammingLPBound q n d =
      sSup ((fun B : Fin (n + 1) → ℝ ↦ ∑ i, B i) '' {B | IsHammingLPFeasible q n d B}) := rfl

/-- Every feasible vector for the Hamming linear program has sum at most `hammingLPBound q n d`. -/
theorem le_hammingLPBound_of_isHammingLPFeasible {q n d : ℕ} {B : Fin (n + 1) → ℝ}
    (hB : IsHammingLPFeasible q n d B) :
    ∑ i : Fin (n + 1), B i ≤ hammingLPBound q n d := by
  rw [hammingLPBound_def]
  refine le_csSup ⟨(q : ℝ) ^ n, ?_⟩ ⟨B, hB, rfl⟩
  rintro _ ⟨B', hB', rfl⟩; exact sum_le_pow_of_isHammingLPFeasible hB'

/-- When `1 ≤ q`, `hammingLPBound q n d` is attained by a feasible vector `B`. -/
theorem exists_sum_eq_hammingLPBound {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    ∃ B : Fin (n + 1) → ℝ, IsHammingLPFeasible q n d B ∧ ∑ i, B i = hammingLPBound q n d := by
  obtain ⟨B, hB, hmax⟩ := exists_isGreatest_hammingLPObjective hq n d
  exact ⟨B, hB, hmax.csSup_eq.symm⟩

/-- Universal ambient-space upper bound `hammingLPBound q n d ≤ q ^ n` when `1 ≤ q`. -/
theorem hammingLPBound_le_pow {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    hammingLPBound q n d ≤ (q : ℝ) ^ n := by
  obtain ⟨B, hB, hsum⟩ := exists_sum_eq_hammingLPBound hq n d
  exact hsum ▸ sum_le_pow_of_isHammingLPFeasible hB

/-- **Delsarte's Hamming Linear Programming Bound**: for `1 ≤ q`,
`(maxHammingCodeCard q n d : ℝ) ≤ hammingLPBound q n d`. -/
theorem maxHammingCodeCard_le_hammingLPBound {q : ℕ} (hq : 1 ≤ q) (n d : ℕ) :
    (maxHammingCodeCard q n d : ℝ) ≤ hammingLPBound q n d := by
  obtain ⟨C, hsep, hcard⟩ := exists_hammingCode_card_eq_maxHammingCodeCard q n d
  have hC_real : (0 : ℝ) < C.card := by
    exact_mod_cast (hcard.symm ▸ maxHammingCodeCard_pos hq n d)
  let B : Fin (n + 1) → ℝ := fun i ↦ (codeDistCount C i.val : ℝ) / C.card
  have hB : IsHammingLPFeasible q n d B := by
    refine ⟨?_, fun i hi1 hid ↦ ?_, fun i ↦ by dsimp [B]; positivity, fun k ↦ ?_⟩
    · simp [B, codeDistCount_zero, hC_real.ne']
    · have h0 : codeDistCount C i.val = 0 := by
        rw [codeDistCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨x, y⟩ hxy hdist; dsimp only at hdist
        rcases Finset.mem_product.mp hxy with ⟨hx, hy⟩
        have hne : x ≠ y := fun heq ↦ by rw [heq, hammingDist_self] at hdist; omega
        have hle := hsep x hx y hy hne; omega
      simp [B, h0]
    · have hk := sum_codeDistCount_mul_krawtchouk_nonneg C k.val
      simp only [Fintype.card_fin] at hk
      have hkR : (0 : ℝ) ≤ ∑ i ∈ Finset.range (n + 1),
          (codeDistCount C i : ℝ) * (krawtchouk q n k.val i : ℝ) := by exact_mod_cast hk
      have heq : ∑ i : Fin (n + 1), B i * (krawtchouk q n k.val i.val : ℝ) =
          (C.card : ℝ)⁻¹ * ∑ i ∈ Finset.range (n + 1),
            (codeDistCount C i : ℝ) * (krawtchouk q n k.val i : ℝ) := by
        rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [B, div_eq_inv_mul, mul_assoc]
      rw [heq]; exact mul_nonneg (inv_nonneg.mpr hC_real.le) hkR
  have hsum : ∑ i : Fin (n + 1), B i = (C.card : ℝ) := by
    have hsq : ∑ i ∈ Finset.range (n + 1), (codeDistCount C i : ℝ) = (C.card : ℝ) ^ 2 := by
      have h := sum_codeDistCount_eq_sq C; rw [Fintype.card_fin] at h; exact_mod_cast h
    calc ∑ i : Fin (n + 1), B i
        = (∑ i ∈ Finset.range (n + 1), (codeDistCount C i : ℝ)) / C.card := by
          rw [← Fin.sum_univ_eq_sum_range, Finset.sum_div]
      _ = (C.card : ℝ) ^ 2 / C.card := by rw [hsq]
      _ = (C.card : ℝ) := by field_simp
  rw [← hcard, ← hsum]; exact le_hammingLPBound_of_isHammingLPFeasible hB

end HammingLPBound

/-! ### 5. Concrete nontrivial witnesses -/

section Witnesses

/-- **Restricted Johnson witness**: `A_2(4, 4, 2) = 2`, upper-bounded via the restricted Johnson
bound and attained by `{0011, 1100}`. -/
theorem maxHammingConstWeightCodeCard_two_four_four_two :
    maxHammingConstWeightCodeCard 2 4 4 2 = 2 := by
  have hub : maxHammingConstWeightCodeCard 2 4 4 2 ≤ 2 :=
    (maxHammingConstWeightCodeCard_le_restrictedJohnson (q := 2) (n := 4) (d := 4) (w := 2)
      (by norm_num) (by norm_num) (by norm_num)).trans_eq (by norm_num)
  let x₀ : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  let x₁ : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 1 else 0
  have hne : x₀ ≠ x₁ := by decide
  have hlb := card_le_maxHammingConstWeightCodeCard (q := 2) (n := 4) (d := 4) (w := 2)
    (C := ({x₀, x₁} : Finset (Fin 4 → Fin 2)))
    (by decide) (by decide) (Fintype.card_fin 4) (Fintype.card_fin 2)
  rw [Finset.card_pair hne] at hlb; omega

/-- **Even-distance Hamming Johnson witness**: `A_2(4, 4) = 2`, matching the even Johnson bound. -/
theorem maxHammingCodeCard_two_four_four : maxHammingCodeCard 2 4 4 = 2 := by
  have hsph : 0 < hammingSphereVolume 2 4 2 := by rw [hammingSphereVolume_def]; decide
  have h := maxHammingCodeCard_even_johnson_le (q := 2) (n := 4) (t := 1) (by decide) hsph
  have hv1 : hammingBallVolume 2 4 1 = 5 := by rw [hammingBallVolume_def]; decide
  have hs2 : hammingSphereVolume 2 4 2 = 6 := by rw [hammingSphereVolume_def]; decide
  rw [maxHammingConstWeightCodeCard_two_four_four_two, hv1, hs2] at h
  have hub_real : (maxHammingCodeCard 2 4 4 : ℝ) ≤ 2 := h.trans_eq (by norm_num)
  have hub : maxHammingCodeCard 2 4 4 ≤ 2 := by exact_mod_cast hub_real
  have hne : (0 : Fin 4 → Fin 2) ≠ (1 : Fin 4 → Fin 2) := by decide
  have hlb := card_le_maxHammingCodeCard (q := 2) (n := 4) (d := 4)
    (C := ({0, 1} : Finset (Fin 4 → Fin 2))) (by decide) (Fintype.card_fin 4) (Fintype.card_fin 2)
  rw [Finset.card_pair hne] at hlb; omega

/-- **Elias bound witness**: at `q = 2, n = 6, d = 4, w = 2`, `A_2(6, 4) ≤ 96 / 11` and `≤ 8`. -/
theorem maxHammingCodeCard_elias_two_six_four :
    (maxHammingCodeCard 2 6 4 : ℝ) ≤ 96 / 11 ∧ maxHammingCodeCard 2 6 4 ≤ 8 := by
  have h := maxHammingCodeCard_elias_le (q := 2) (n := 6) (d := 4) (w := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hv2 : hammingBallVolume 2 6 2 = 22 := by rw [hammingBallVolume_def]; decide
  rw [hv2] at h
  have hle : (maxHammingCodeCard 2 6 4 : ℝ) ≤ 96 / 11 := h.trans_eq (by norm_num)
  have hlt : (maxHammingCodeCard 2 6 4 : ℝ) < 9 := by linarith
  have hnat : maxHammingCodeCard 2 6 4 < 9 := by exact_mod_cast hlt
  exact ⟨hle, by omega⟩

private lemma krawtchouk_two_four_eval (k i : Fin 5) :
    krawtchouk 2 4 k.val i.val =
      (match k with
      | 0 => ![1, 1, 1, 1, 1]
      | 1 => ![4, 2, 0, -2, -4]
      | 2 => ![6, 0, -2, 0, 6]
      | 3 => ![4, -2, 0, 2, -4]
      | 4 => ![1, -1, 1, -1, 1]) i := by
  fin_cases k <;> fin_cases i <;> rw [krawtchouk_def] <;> decide

/-- **Hamming LP positive and sharp optimality witness**: `hammingLPBound 2 4 3 = 8 / 3`. -/
theorem hammingLPBound_two_four_three : hammingLPBound 2 4 3 = 8 / 3 := by
  let Bstar : Fin 5 → ℝ := ![1, 0, 0, 4 / 3, 1 / 3]
  have hBstar : IsHammingLPFeasible 2 4 3 Bstar := by
    refine ⟨by simp [Bstar], fun i _ _ ↦ ?_, fun i ↦ ?_, fun k ↦ ?_⟩
    · fin_cases i <;> simp_all [Bstar]
    · fin_cases i <;> norm_num [Bstar]
    · simp_rw [krawtchouk_two_four_eval]
      fin_cases k <;> simp [Fin.sum_univ_succ, Bstar] <;> norm_num
  have hlb : 8 / 3 ≤ hammingLPBound 2 4 3 :=
    (by norm_num [Bstar, Fin.sum_univ_five] : ∑ i : Fin 5, Bstar i = 8 / 3) ▸
      le_hammingLPBound_of_isHammingLPFeasible hBstar
  have hub : hammingLPBound 2 4 3 ≤ 8 / 3 := by
    rw [hammingLPBound_def]
    refine csSup_le ⟨∑ i : Fin 5, Bstar i, Bstar, hBstar, rfl⟩ ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨h0, h12, -, hdual⟩ := isHammingLPFeasible_iff.mp hB
    have hB1 : B 1 = 0 := h12 1 (by decide) (by decide)
    have hB2 : B 2 = 0 := h12 2 (by decide) (by decide)
    have hk1 := hdual 1; have hk4 := hdual 4
    simp_rw [krawtchouk_two_four_eval] at hk1 hk4
    simp [Fin.sum_univ_succ, h0, hB1, hB2] at hk1 hk4
    have hsum : ∑ i : Fin 5, B i = 1 + B 3 + B 4 := by
      simp [Fin.sum_univ_succ, h0, hB1, hB2, add_assoc]
    linarith
  exact le_antisymm hub hlb

/-- Exact extremal size `A_2(4, 3) = 2` certified by `maxHammingCodeCard_le_hammingLPBound`. -/
theorem maxHammingCodeCard_two_four_three : maxHammingCodeCard 2 4 3 = 2 := by
  have hlp := maxHammingCodeCard_le_hammingLPBound (by decide : 1 ≤ 2) 4 3
  rw [hammingLPBound_two_four_three] at hlp
  have hnat : maxHammingCodeCard 2 4 3 < 3 := by
    exact_mod_cast (show (maxHammingCodeCard 2 4 3 : ℝ) < 3 by linarith)
  have hne : (0 : Fin 4 → Fin 2) ≠ (1 : Fin 4 → Fin 2) := by decide
  have hlb := card_le_maxHammingCodeCard (q := 2) (n := 4) (d := 3)
    (C := ({0, 1} : Finset (Fin 4 → Fin 2))) (by decide) (Fintype.card_fin 4) (Fintype.card_fin 2)
  rw [Finset.card_pair hne] at hlb; omega

/-- **Hamming LP negative witness**: `![1, 0, 0, 2, 0]` violates `IsHammingLPFeasible 2 4 3` at
`k = 4`. -/
example :
    ¬ IsHammingLPFeasible 2 4 3 (![1, 0, 0, 2, 0] : Fin 5 → ℝ) := by
  intro h
  have hk4 := (isHammingLPFeasible_iff.mp h).2.2.2 4
  simp_rw [krawtchouk_two_four_eval] at hk4
  simp [Fin.sum_univ_succ] at hk4

/-- **Character-sum Krawtchouk witness** on `Fin 2 → ZMod 2` with primitive root `-1 : ℂ`. -/
example :
    ∑ v ∈ Finset.univ.filter (fun v : Fin 2 → ZMod 2 ↦ hammingNorm v = 1),
        (-1 : ℂ) ^ ((fun _ : Fin 2 ↦ (1 : ZMod 2)) ⬝ᵥ v).val =
      (krawtchouk 2 2 1 2 : ℂ) := by
  have hprim : IsPrimitiveRoot (-1 : ℂ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd l with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m, by ring⟩
    · exfalso; rw [pow_add, pow_one, pow_mul] at hl; norm_num at hl
  have hw : hammingNorm (fun _ : Fin 2 ↦ (1 : ZMod 2)) = 2 := by decide
  have h := sum_hammingNorm_eq_zmod_pow_dotProduct (ι := Fin 2) hprim (fun _ ↦ 1) 1
  simpa [hw] using h

end Witnesses

end TauCeti
