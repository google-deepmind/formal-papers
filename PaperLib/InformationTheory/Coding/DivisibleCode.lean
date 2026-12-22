module

public import PaperLib.InformationTheory.Coding.PlotkinGriesmer
public import PaperLib.InformationTheory.Coding.ResidualGriesmer
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import TauCeti.InformationTheory.Coding.Binary.Generators
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Divisible Linear Codes, Binary Self-Orthogonality, and Griesmer Divisibility

Weight divisibility for linear codes, binary Schur-product and residual-weight identities,
characterizations and residual bounds for binary self-orthogonal codes, the binary SO Griesmer
bound, Dodunekov–Manev's low-weight generator theorem, and binary Griesmer divisibility.

## Main declarations

* `TauCeti.LinearCode.IsDivisible`, `TauCeti.LinearCode.isDivisible_def`,
  `TauCeti.LinearCode.isDivisible_iff`, `TauCeti.LinearCode.isDivisible_one`,
  `TauCeti.LinearCode.isDivisible_bot`, `TauCeti.LinearCode.IsDivisible.mono_dvd`,
  `TauCeti.LinearCode.IsDivisible.mono_subcode`, `TauCeti.LinearCode.isDivisible_two_iff_isEven`,
  `TauCeti.LinearCode.isDivisible_four_iff_isDoublyEven`,
  `TauCeti.LinearCode.isDivisible_repetitionCode`,
  `TauCeti.LinearCode.not_isDivisible_top_of_nonempty`.
* `TauCeti.hammingNorm_add_add_two_mul_hammingNorm_mul`, `TauCeti.dotProduct_eq_hammingNorm_mul`,
  `TauCeti.hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul`,
  `TauCeti.two_mul_hammingNorm_domRestrict_zeroCoords_add`,
  `TauCeti.LinearCode.IsDivisible.residualCode_pow_two`,
  `TauCeti.LinearCode.IsDivisible.residualCode_pow_two_sub_one`,
  `TauCeti.LinearCode.IsDivisible.exists_mod_pow_two_succ_of_residual`,
  `TauCeti.finrank_residualCode_add_one_of_lt_two_mul`,
  `TauCeti.le_hammingNorm_of_mem_residualCode_of_odd_bound`.
* `TauCeti.BinaryCode.halfWeightLinearMap`, `TauCeti.BinaryCode.doublyEvenSubcode`,
  `TauCeti.BinaryCode.isEven_residualCode_of_isSelfOrthogonal`,
  `TauCeti.BinaryCode.isSelfOrthogonal_tfae`,
  `TauCeti.BinaryCode.isSelfOrthogonal_iff_even_residual`,
  `TauCeti.BinaryCode.isSelfOrthogonal_iff_forall_isGeneratorMatrix`,
  `TauCeti.BinaryCode.isSelfOrthogonal_iff_exists_isGeneratorMatrix`,
  `TauCeti.BinaryCode.finrank_and_weight_residualCode_of_isSelfOrthogonal`,
  `TauCeti.BinaryCode.griesmerSOBound_le_card`,
  `TauCeti.BinaryCode.griesmerSOBound_le_minSelfOrthogonalCodeLength`,
  `TauCeti.BinaryCode.hammingNorm_ne_card_sub_one_of_isSelfOrthogonal`,
  `TauCeti.BinaryCode.hammingNorm_ne_card_sub_two_of_isSelfOrthogonal`,
  `TauCeti.BinaryCode.isSelfOrthogonal_four_two_witness`,
  `TauCeti.BinaryCode.not_isSelfOrthogonal_three_two_witness`.
* `TauCeti.LinearCode.isDivisible_pow_two_of_span_residual`,
  `TauCeti.LinearCode.span_hammingNorm_le_add_eq_of_card_le_griesmerBound`,
  `TauCeti.LinearCode.exists_basis_hammingNorm_le_of_card_le_griesmerBound`,
  `TauCeti.LinearCode.exists_isGeneratorMatrix_hammingNorm_le_of_card_le_griesmerBound`,
  `TauCeti.LinearCode.isDivisible_pow_two_of_card_eq_griesmerBound`.
-/

public section

namespace TauCeti

open Matrix

/-! ### Divisible linear codes -/
section DivisibleCode
variable {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq R]
namespace LinearCode

/-- A linear code `C` is `Δ`-divisible if every codeword weight is divisible by `Δ`. -/
def IsDivisible (C : LinearCode R ι) (Δ : ℕ) : Prop := ∀ c ∈ C, Δ ∣ hammingNorm c

/-- Definitional expansion of `LinearCode.IsDivisible`. -/
theorem isDivisible_def (C : LinearCode R ι) (Δ : ℕ) :
    C.IsDivisible Δ = (∀ c ∈ C, Δ ∣ hammingNorm c) := (rfl)

@[simp, grind =] theorem isDivisible_iff {C : LinearCode R ι} {Δ : ℕ} :
    C.IsDivisible Δ ↔ ∀ c ∈ C, Δ ∣ hammingNorm c := Iff.rfl

theorem isDivisible_one (C : LinearCode R ι) : C.IsDivisible 1 := fun _ _ ↦ one_dvd _

theorem isDivisible_bot (Δ : ℕ) : (⊥ : LinearCode R ι).IsDivisible Δ := by
  intro c hc; rw [(Submodule.mem_bot R).mp hc, hammingNorm_zero]; exact dvd_zero Δ

/-- Divisibility passes to divisors of `Δ`. -/
theorem IsDivisible.mono_dvd {C : LinearCode R ι} {Δ₁ Δ₂ : ℕ}
    (hC : C.IsDivisible Δ₂) (hdvd : Δ₁ ∣ Δ₂) : C.IsDivisible Δ₁ :=
  fun c hc ↦ dvd_trans hdvd (hC c hc)

/-- Divisibility passes to subcodes. -/
theorem IsDivisible.mono_subcode {C D : LinearCode R ι} {Δ : ℕ}
    (hD : D.IsDivisible Δ) (hCD : C ≤ D) : C.IsDivisible Δ := fun c hc ↦ hD c (hCD hc)

/-- The repetition code on `ι` is `Fintype.card ι`-divisible over any semiring. -/
theorem isDivisible_repetitionCode : IsDivisible (repetitionCode R ι) (Fintype.card ι) := by
  intro c hc; obtain ⟨a, rfl⟩ := (mem_repetitionCode R ι).mp hc
  rw [hammingNorm_const]; split_ifs <;> simp

/-- Over a nontrivial semiring and nonempty coordinates, `⊤` is not `Δ`-divisible for `2 ≤ Δ`. -/
theorem not_isDivisible_top_of_nonempty [Nontrivial R] [Nonempty ι] {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    ¬ (⊤ : LinearCode R ι).IsDivisible Δ := by
  classical
  intro h; obtain ⟨i₀⟩ := ‹Nonempty ι›
  have h1 := h (Pi.single i₀ (1 : R)) Submodule.mem_top
  have hwt : hammingNorm (Pi.single i₀ (1 : R) : ι → R) = 1 := by
    rw [hammingNorm, Finset.card_eq_one]; exact ⟨i₀, by ext j; simp [Pi.single_apply]⟩
  rw [hwt] at h1; have := Nat.le_of_dvd Nat.one_pos h1; omega

end LinearCode

@[grind =] theorem LinearCode.isDivisible_two_iff_isEven {C : LinearCode (ZMod 2) ι} :
    C.IsDivisible 2 ↔ BinaryCode.IsEven C := by
  simp only [LinearCode.isDivisible_iff, BinaryCode.isEven_iff, even_iff_two_dvd]

@[grind =] theorem LinearCode.isDivisible_four_iff_isDoublyEven {C : LinearCode (ZMod 2) ι} :
    C.IsDivisible 4 ↔ BinaryCode.IsDoublyEven C := by
  simp only [LinearCode.isDivisible_iff, BinaryCode.isDoublyEven_iff]

end DivisibleCode

/-! ### Binary Schur-product and residual weight identities -/
section BinarySchurIdentities

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 :=
  (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a

private lemma zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ a = b :=
  (by decide : ∀ a b : ZMod 2, a + b = 0 ↔ a = b) a b

private lemma add_ne_zero_on_zeroCoords {ι : Type*} {c x : ι → ZMod 2}
    (hy0 : (zeroCoords c).domRestrict x ≠ 0) : c + x ≠ 0 := by
  intro h0; apply hy0; funext j
  have hj := congrFun h0 j.val; have hcj : c j.val = 0 := mem_zeroCoords.mp j.property
  simp only [Pi.add_apply, Pi.zero_apply, hcj, zero_add] at hj
  simpa [Set.domRestrict_apply] using hj

variable {ι : Type*} [Fintype ι]

private lemma card_support_inter_eq_hammingNorm_mul (c c' : ι → ZMod 2) :
    (Finset.univ.filter fun i ↦ c i ≠ 0 ∧ c' i ≠ 0).card = hammingNorm (c * c') := by
  rw [hammingNorm]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.mul_apply, mul_ne_zero_iff]

private lemma hammingMinDist_pos_of_ne_bot {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) :
    0 < (C : Set (ι → ZMod 2)).hammingMinDist := by
  rw [Set.hammingMinDist_pos_iff]
  exact Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hC)

private lemma exists_minWeight_of_ne_bot {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) :
    ∃ c ∈ C, c ≠ 0 ∧ hammingNorm c = (C : Set (ι → ZMod 2)).hammingMinDist := by
  have hadd : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
  obtain ⟨c, hc, hc0, hcw⟩ := Set.exists_hammingNorm_eq_hammingMinDist hadd
  rw [Submodule.coe_toAddSubgroup] at hcw; exact ⟨c, hc, hc0, hcw⟩

/-- For binary words, `wt(c + c') + 2 * wt(c * c') = wt(c) + wt(c')`. -/
theorem hammingNorm_add_add_two_mul_hammingNorm_mul (c c' : ι → ZMod 2) :
    hammingNorm (c + c') + 2 * hammingNorm (c * c') = hammingNorm c + hammingNorm c' := by
  rw [← card_support_inter_eq_hammingNorm_mul]
  exact hammingNorm_add_add_two_mul_card_support_inter c c'

/-- The binary dot product equals the Hamming weight of the Schur product modulo `2`. -/
theorem dotProduct_eq_hammingNorm_mul (c c' : ι → ZMod 2) :
    c ⬝ᵥ c' = (hammingNorm (c * c') : ZMod 2) := by
  rw [← card_support_inter_eq_hammingNorm_mul]; exact dotProduct_eq_card_support_inter c c'

/-- Residual weight of `c'` on `zeroCoords c` plus `wt(c * c')` equals `wt(c')`. -/
theorem hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul (c c' : ι → ZMod 2) :
    hammingNorm ((zeroCoords c).domRestrict c') + hammingNorm (c * c') = hammingNorm c' := by
  have hsplit := hammingNorm_eq_domRestrict_add_domRestrict_compl (zeroCoords c) c'
  suffices hcompl : hammingNorm ((zeroCoords c)ᶜ.domRestrict c') = hammingNorm (c * c') by omega
  have h1 : hammingNorm ((zeroCoords c)ᶜ.domRestrict c') =
      (Finset.univ.filter fun j : ↥(zeroCoords c)ᶜ ↦ c' j.val ≠ 0).card := rfl
  rw [h1, ← card_support_inter_eq_hammingNorm_mul]
  refine Finset.card_bij (fun j _ ↦ j.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨mem_zeroCoords.not.mp j.property, hj⟩
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact ⟨⟨i, mem_zeroCoords.not.mpr hi.1⟩, by simp [hi.2], rfl⟩

/-- Twice the residual weight of `c'` on `zeroCoords c` plus `wt(c)` is `wt(c') + wt(c + c')`. -/
theorem two_mul_hammingNorm_domRestrict_zeroCoords_add (c c' : ι → ZMod 2) :
    2 * hammingNorm ((zeroCoords c).domRestrict c') + hammingNorm c =
      hammingNorm c' + hammingNorm (c + c') := by
  have := hammingNorm_add_add_two_mul_hammingNorm_mul c c'
  have := hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul c c'; omega

/-- If `C` is `2 ^ (r + 1)`-divisible and `c ∈ C`, then `residualCode C c` is `2 ^ r`-divisible. -/
theorem LinearCode.IsDivisible.residualCode_pow_two {C : LinearCode (ZMod 2) ι} {r : ℕ}
    (hC : C.IsDivisible (2 ^ (r + 1))) {c : ι → ZMod 2} (hc : c ∈ C) :
    (residualCode C c).IsDivisible (2 ^ r) := by
  intro y hy; obtain ⟨c', hc', hcc'⟩ := mem_residualCode.mp hy
  have heq := two_mul_hammingNorm_domRestrict_zeroCoords_add c c'
  rw [show (zeroCoords c).domRestrict c' = y from funext hcc'] at heq
  have hdvd : 2 ^ (r + 1) ∣ hammingNorm c' + hammingNorm (c + c') :=
    dvd_add (hC c' hc') (hC (c + c') (C.add_mem hc hc'))
  rw [← heq] at hdvd
  have h2mul : 2 * 2 ^ r ∣ 2 * hammingNorm y := by
    rw [← pow_succ']; exact (Nat.dvd_add_left (hC c hc)).mp hdvd
  exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h2mul

/-- For `1 ≤ r`, if `C` is `2 ^ r`-divisible and `c ∈ C`, then `residualCode C c` is
`2 ^ (r - 1)`-divisible. -/
theorem LinearCode.IsDivisible.residualCode_pow_two_sub_one {C : LinearCode (ZMod 2) ι} {r : ℕ}
    (hr : 1 ≤ r) (hC : C.IsDivisible (2 ^ r)) {c : ι → ZMod 2} (hc : c ∈ C) :
    (residualCode C c).IsDivisible (2 ^ (r - 1)) := by
  have hC' : C.IsDivisible (2 ^ (r - 1 + 1)) := by rwa [Nat.sub_add_cancel hr]
  exact hC'.residualCode_pow_two hc

/-- Modular transfer for residual weights: if `C` is `2 ^ r`-divisible, `x, y ∈ C`,
`wt(x) ≡ 2 ^ r (mod 2 ^ (r + 1))`, and `2 ^ r ∣ wt((zeroCoords x).domRestrict y)`, then either
`wt(y) ≡ 2 ^ r (mod 2 ^ (r + 1))` or `wt(x + y) ≡ 2 ^ r (mod 2 ^ (r + 1))`. -/
theorem LinearCode.IsDivisible.exists_mod_pow_two_succ_of_residual {C : LinearCode (ZMod 2) ι}
    {r : ℕ} (hC : C.IsDivisible (2 ^ r)) {x y : ι → ZMod 2} (hx : x ∈ C) (hy : y ∈ C)
    (hxmod : hammingNorm x % 2 ^ (r + 1) = 2 ^ r)
    (hyres : 2 ^ r ∣ hammingNorm ((zeroCoords x).domRestrict y)) :
    hammingNorm y % 2 ^ (r + 1) = 2 ^ r ∨ hammingNorm (x + y) % 2 ^ (r + 1) = 2 ^ r := by
  have heq := two_mul_hammingNorm_domRestrict_zeroCoords_add x y
  obtain ⟨a, ha⟩ := hyres; obtain ⟨b, hb⟩ := hC y hy
  obtain ⟨c, hc⟩ := hC (x + y) (C.add_mem hx hy); obtain ⟨q, hq⟩ := hC x hx
  have hpow : 0 < 2 ^ r := Nat.pow_pos (by decide : 0 < 2)
  have hqodd : q % 2 = 1 := by
    have h1 : (2 ^ r * q) % (2 ^ r * 2) = 2 ^ r := by simpa [pow_succ, hq] using hxmod
    rw [Nat.mul_mod_mul_left] at h1; have h2 := congrArg (· / 2 ^ r) h1
    rwa [Nat.mul_div_cancel_left _ hpow, Nat.div_self hpow] at h2
  have hlin : 2 * a + q = b + c := Nat.eq_of_mul_eq_mul_left hpow <| by
    calc 2 ^ r * (2 * a + q) = 2 * (2 ^ r * a) + 2 ^ r * q := by ring
      _ = 2 * hammingNorm ((zeroCoords x).domRestrict y) + hammingNorm x := by rw [← ha, ← hq]
      _ = hammingNorm y + hammingNorm (x + y) := heq
      _ = 2 ^ r * (b + c) := by rw [hb, hc]; ring
  rcases (by omega : b % 2 = 1 ∨ c % 2 = 1) with hb1 | hc1
  · left; rw [hb, pow_succ, Nat.mul_mod_mul_left, hb1, mul_one]
  · right; rw [hc, pow_succ, Nat.mul_mod_mul_left, hc1, mul_one]

/-- If every nonzero codeword of `C` has weight at least `d` and `c ∈ C` is nonzero with
`hammingNorm c < 2 * d`, then `residualCode C c` has codimension `1` in `C`. -/
theorem finrank_residualCode_add_one_of_lt_two_mul {C : LinearCode (ZMod 2) ι} {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) {c : ι → ZMod 2} (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : hammingNorm c < 2 * d) :
    Module.finrank (ZMod 2) (residualCode C c) + 1 = Module.finrank (ZMod 2) C := by
  have hrn := finrank_puncture_add_finrank_shorten_compl C (zeroCoords c)
  rw [← residualCode_def, finrank_shorten_eq] at hrn
  have hinf :
      ((C : Submodule (ZMod 2) (ι → ZMod 2)) ⊓
        Submodule.pi (zeroCoords c)ᶜᶜ fun _ ↦ (⊥ : Submodule (ZMod 2) (ZMod 2))) =
      Submodule.span (ZMod 2) {c} := by
    apply le_antisymm
    · intro x ⟨hxC, hx0⟩; rw [Submodule.mem_span_singleton]
      by_cases hx : x = 0
      · exact ⟨0, by simp [hx]⟩
      · by_cases hxc : x = c
        · exact ⟨1, by simp [hxc]⟩
        · exfalso
          have hdom0 : (zeroCoords c).domRestrict x = 0 := by
            funext j; simpa [Set.domRestrict_apply] using
              Submodule.mem_pi.mp hx0 j.val (by rw [compl_compl]; exact j.property)
          have heq := two_mul_hammingNorm_domRestrict_zeroCoords_add c x
          rw [hdom0, hammingNorm_zero, mul_zero, zero_add] at heq
          have hcx0 : c + x ≠ 0 := fun hsum ↦ hxc (funext fun i ↦
            ((zmod2_add_eq_zero_iff (c i) (x i)).mp (by simpa using congrFun hsum i)).symm)
          have := hd x hxC hx; have := hd (c + x) (C.add_mem hc hxC) hcx0; omega
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact ⟨hc, Submodule.mem_pi.mpr fun i hi ↦
        (Submodule.mem_bot (ZMod 2)).mpr (mem_zeroCoords.mp (by rwa [compl_compl] at hi))⟩
  rwa [hinf, finrank_span_singleton hc0] at hrn

/-- Odd-weight residual code bound: if nonzero words have weight `≥ d`, odd words have weight
`≥ d'`, and `c ∈ C` has odd weight `w < 2 * d`, then `residualCode C c` has codimension `1` and
every nonzero residual word `y` satisfies `d + d' ≤ w + 2 * wt(y)`. -/
theorem le_hammingNorm_of_mem_residualCode_of_odd_bound {C : LinearCode (ZMod 2) ι} {d d' : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ x ∈ C, Odd (hammingNorm x) → d' ≤ hammingNorm x)
    {c : ι → ZMod 2} (hc : c ∈ C) (hc_odd : Odd (hammingNorm c)) (hw : hammingNorm c < 2 * d) :
    Module.finrank (ZMod 2) (residualCode C c) + 1 = Module.finrank (ZMod 2) C ∧
      ∀ y ∈ residualCode C c, y ≠ 0 →
        d + d' ≤ hammingNorm c + 2 * hammingNorm y ∧
          (d + d' - hammingNorm c) / 2 ≤ hammingNorm y := by
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hc_odd; exact Nat.not_odd_zero hc_odd
  refine ⟨finrank_residualCode_add_one_of_lt_two_mul hd hc hc0 hw, fun y hy hy0 ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_residualCode.mp hy
  have hdom : (zeroCoords c).domRestrict x = y := funext hxy
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [← hdom, h0]; rfl)
  have hcx0 : c + x ≠ 0 := add_ne_zero_on_zeroCoords (by rwa [hdom])
  have heq := two_mul_hammingNorm_domRestrict_zeroCoords_add c x; rw [hdom] at heq
  have := hd x hx hx0; have := hd (c + x) (C.add_mem hc hx) hcx0
  have hsum_odd : Odd (hammingNorm x + hammingNorm (c + x)) := by
    rw [← heq]; obtain ⟨m, hm⟩ := hc_odd; exact ⟨hammingNorm y + m, by omega⟩
  have hcase : Odd (hammingNorm x) ∨ Odd (hammingNorm (c + x)) := by
    by_contra h; push Not at h
    exact (Nat.not_odd_iff_even.mpr (h.1.add h.2)) hsum_odd
  have hbound : d + d' ≤ hammingNorm c + 2 * hammingNorm y := by
    rcases hcase with hodd | hodd
    · have := hd' x hx hodd; omega
    · have := hd' (c + x) (C.add_mem hc hx) hodd; omega
  exact ⟨hbound, by omega⟩

end BinarySchurIdentities

/-! ### Binary self-orthogonal codes, characterizations, and residual bounds -/
section BinarySelfOrthogonal
namespace BinaryCode
variable {ι : Type*} [Fintype ι]

private lemma zmod2_half_add_eq (a b ab m : ℕ) (ha : Even a) (hb : Even b)
    (heq : ab + 2 * m = a + b) :
    ((ab / 2 : ℕ) : ZMod 2) = ((a / 2 : ℕ) : ZMod 2) + ((b / 2 : ℕ) : ZMod 2) + (m : ZMod 2) := by
  obtain ⟨a', ha'⟩ := ha; obtain ⟨b', hb'⟩ := hb; have hm : m ≤ a' + b' := by omega
  rw [show ab = 2 * (a' + b' - m) by omega, show a = 2 * a' by omega, show b = 2 * b' by omega,
    Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide)]
  have hcast : ((a' + b' - m : ℕ) : ZMod 2) + (m : ZMod 2) = (a' : ZMod 2) + (b' : ZMod 2) := by
    rw [← Nat.cast_add, Nat.sub_add_cancel hm, Nat.cast_add]
  have h2m : (m : ZMod 2) + (m : ZMod 2) = 0 := (by decide : ∀ z : ZMod 2, z + z = 0) (m : ZMod 2)
  rw [← hcast, add_assoc, h2m, add_zero]

private lemma griesmerBound_strictMono_right {k d₁ d₂ : ℕ} (hk : 0 < k) (hd : d₁ < d₂) :
    griesmerBound 2 k d₁ < griesmerBound 2 k d₂ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk); rw [Nat.succ_eq_add_one]
  have hstep : griesmerBound 2 (k' + 1) d₁ + 1 ≤ griesmerBound 2 (k' + 1) (d₁ + 1) := by
    rw [griesmerBound_succ (by decide : 1 ≤ 2), griesmerBound_succ (by decide : 1 ≤ 2)]
    have := griesmerBound_mono_right (by omega : (d₁ + 2 - 1) / 2 ≤ (d₁ + 1 + 2 - 1) / 2) 2 k'
    omega
  have := griesmerBound_mono_right (by omega : d₁ + 1 ≤ d₂) 2 (k' + 1); omega

/-- For a self-orthogonal binary linear code `C`, `c ↦ ((wt(c) / 2 : ℕ) : ZMod 2)` is linear. -/
def halfWeightLinearMap (C : LinearCode (ZMod 2) ι) (hC : C.IsSelfOrthogonal) :
    C →ₗ[ZMod 2] ZMod 2 where
  toFun c := ((hammingNorm c.val / 2 : ℕ) : ZMod 2)
  map_add' c c' := by
    have heven := isEven_iff.mp (isEven_of_isSelfOrthogonal hC)
    have hhalf := zmod2_half_add_eq (hammingNorm c.val) (hammingNorm c'.val)
      (hammingNorm (c.val + c'.val)) (hammingNorm (c.val * c'.val))
      (heven c.val c.property) (heven c'.val c'.property)
      (hammingNorm_add_add_two_mul_hammingNorm_mul c.val c'.val)
    have horth : (hammingNorm (c.val * c'.val) : ZMod 2) = 0 := by
      rw [← dotProduct_eq_hammingNorm_mul]
      exact Submodule.isSelfOrthogonal_iff.mp hC c.val c.property c'.val c'.property
    rw [Submodule.coe_add, hhalf, horth, add_zero]
  map_smul' a c := by rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp

/-- Definitional evaluation of `halfWeightLinearMap`. -/
theorem halfWeightLinearMap_def (C : LinearCode (ZMod 2) ι) (hC : C.IsSelfOrthogonal) (c : C) :
    halfWeightLinearMap C hC c = ((hammingNorm c.val / 2 : ℕ) : ZMod 2) := (rfl)

@[simp, grind =] theorem halfWeightLinearMap_apply (C : LinearCode (ZMod 2) ι)
    (hC : C.IsSelfOrthogonal) (c : C) :
    halfWeightLinearMap C hC c = ((hammingNorm c.val / 2 : ℕ) : ZMod 2) := (rfl)

/-- The doubly-even subcode of a self-orthogonal binary linear code `C`. -/
def doublyEvenSubcode (C : LinearCode (ZMod 2) ι) (hC : C.IsSelfOrthogonal) :
    LinearCode (ZMod 2) ι := (LinearMap.ker (halfWeightLinearMap C hC)).map C.subtype

/-- Definitional expansion of `doublyEvenSubcode`. -/
theorem doublyEvenSubcode_def (C : LinearCode (ZMod 2) ι) (hC : C.IsSelfOrthogonal) :
    doublyEvenSubcode C hC = (LinearMap.ker (halfWeightLinearMap C hC)).map C.subtype := (rfl)

@[simp, grind =] theorem mem_doublyEvenSubcode {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) {x : ι → ZMod 2} :
    x ∈ doublyEvenSubcode C hC ↔ x ∈ C ∧ 4 ∣ hammingNorm x := by
  rw [doublyEvenSubcode_def, Submodule.mem_map]; constructor
  · rintro ⟨⟨y, hy⟩, hyker, rfl⟩; refine ⟨hy, ?_⟩
    rw [LinearMap.mem_ker, halfWeightLinearMap_apply, ZMod.natCast_eq_zero_iff] at hyker
    obtain ⟨m, hm⟩ := isEven_iff.mp (isEven_of_isSelfOrthogonal hC) y hy
    simp only [Submodule.coe_subtype]
    rw [show hammingNorm y = 2 * m by omega, Nat.mul_div_cancel_left _ (by decide)] at hyker
    obtain ⟨q, hq⟩ := hyker; exact ⟨q, by omega⟩
  · rintro ⟨hx, ⟨q, hq⟩⟩; refine ⟨⟨x, hx⟩, ?_, rfl⟩
    rw [LinearMap.mem_ker, halfWeightLinearMap_apply, ZMod.natCast_eq_zero_iff,
      show hammingNorm x / 2 = 2 * q by omega]
    exact dvd_mul_right 2 q

/-- `doublyEvenSubcode C hC` is contained in `C`. -/
theorem doublyEvenSubcode_le (C : LinearCode (ZMod 2) ι) (hC : C.IsSelfOrthogonal) :
    doublyEvenSubcode C hC ≤ C := fun _ hx ↦ (mem_doublyEvenSubcode hC).mp hx |>.1

/-- `doublyEvenSubcode C hC` is doubly even. -/
theorem isDoublyEven_doublyEvenSubcode (C : LinearCode (ZMod 2) ι) (hC : C.IsSelfOrthogonal) :
    IsDoublyEven (doublyEvenSubcode C hC) := by
  rw [isDoublyEven_iff]; exact fun _ hx ↦ (mem_doublyEvenSubcode hC).mp hx |>.2

/-- `doublyEvenSubcode C hC` has dimension `finrank C` or `finrank C - 1`. -/
theorem finrank_doublyEvenSubcode (C : LinearCode (ZMod 2) ι) (hC : C.IsSelfOrthogonal) :
    Module.finrank (ZMod 2) (doublyEvenSubcode C hC) = Module.finrank (ZMod 2) C ∨
      Module.finrank (ZMod 2) (doublyEvenSubcode C hC) + 1 = Module.finrank (ZMod 2) C := by
  have hker_dim : Module.finrank (ZMod 2) (doublyEvenSubcode C hC) =
      Module.finrank (ZMod 2) (LinearMap.ker (halfWeightLinearMap C hC)) :=
    Submodule.finrank_map_subtype_eq _ _
  have hrn := (halfWeightLinearMap C hC).finrank_range_add_finrank_ker
  have hle : Module.finrank (ZMod 2) (LinearMap.range (halfWeightLinearMap C hC)) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_self (ZMod 2))
  omega

/-- Every residual code of a binary self-orthogonal code with respect to any `c ∈ C` is even. -/
theorem isEven_residualCode_of_isSelfOrthogonal {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) {c : ι → ZMod 2} (hc : c ∈ C) : IsEven (residualCode C c) := by
  rw [isEven_iff]; intro y hy; obtain ⟨x, hx, hxy⟩ := mem_residualCode.mp hy
  have hsplit := hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul c x
  rw [show (zeroCoords c).domRestrict x = y from funext hxy] at hsplit
  obtain ⟨a, ha⟩ := isEven_iff.mp (isEven_of_isSelfOrthogonal hC) x hx
  have horth : Even (hammingNorm (c * x)) := by
    rw [← ZMod.natCast_eq_zero_iff_even, ← dotProduct_eq_hammingNorm_mul]
    exact Submodule.isSelfOrthogonal_iff.mp hC c hc x hx
  obtain ⟨b, hb⟩ := horth; exact ⟨a - b, by omega⟩

private lemma dotProduct_eq_zero_of_even_subcode_codim_one {C D : LinearCode (ZMod 2) ι}
    (hC : IsEven C) (hD_eq : ∀ x, x ∈ D ↔ x ∈ C ∧ 4 ∣ hammingNorm x)
    (hdim : Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) C ∨
      Module.finrank (ZMod 2) D + 1 = Module.finrank (ZMod 2) C) : C.IsSelfOrthogonal := by
  have hDC : D ≤ C := fun x hx ↦ (hD_eq x).mp hx |>.1
  have hD : IsDoublyEven D := isDoublyEven_iff.mpr fun x hx ↦ (hD_eq x).mp hx |>.2
  rcases hdim with h_eq | h_codim
  · rw [← Submodule.eq_of_le_of_finrank_eq hDC h_eq]; exact hD.isSelfOrthogonal
  · rw [Submodule.isSelfOrthogonal_iff]
    have hnot : ¬ (C ≤ D) := fun hle ↦ by have := Submodule.finrank_mono hle; omega
    obtain ⟨w, hwC, hwD⟩ := not_le_iff_exists_mem_notMem.mp hnot
    have hsup_le : D ⊔ Submodule.span (ZMod 2) {w} ≤ C :=
      sup_le hDC (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwC))
    have hinf_bot : D ⊓ Submodule.span (ZMod 2) {w} = ⊥ := by
      rw [eq_bot_iff]; intro z ⟨hzD, hzw⟩; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hzw
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · simp
      · rw [one_smul] at hzD; exact absurd hzD hwD
    have hC_eq : D ⊔ Submodule.span (ZMod 2) {w} = C := by
      refine Submodule.eq_of_le_of_finrank_eq hsup_le ?_
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq D (Submodule.span (ZMod 2) {w})
      have hw0 : w ≠ 0 := fun h0 ↦ hwD (h0 ▸ D.zero_mem)
      rw [hinf_bot, finrank_bot, add_zero, finrank_span_singleton hw0] at hmod; omega
    have hdecomp (x : ι → ZMod 2) (hx : x ∈ C) : ∃ d ∈ D, ∃ a : ZMod 2, x = d + a • w := by
      rw [← hC_eq, Submodule.mem_sup] at hx; obtain ⟨d, hd, z, hz, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz; exact ⟨d, hd, a, rfl⟩
    have horth_dw (d : ι → ZMod 2) (hd : d ∈ D) : d ⬝ᵥ w = 0 := by
      rw [dotProduct_eq_hammingNorm_mul, ZMod.natCast_eq_zero_iff]
      have hsum := hammingNorm_add_add_two_mul_hammingNorm_mul d w
      have hdwC : d + w ∈ C := C.add_mem (hDC hd) hwC
      have hw_not4 : ¬ (4 ∣ hammingNorm w) := fun h4 ↦ hwD ((hD_eq w).mpr ⟨hwC, h4⟩)
      have hdw_not4 : ¬ (4 ∣ hammingNorm (d + w)) := fun h4 ↦ hwD <| by
        have hdwD : d + w ∈ D := (hD_eq (d + w)).mpr ⟨hdwC, h4⟩
        rw [show w = (d + w) + d from funext fun i ↦
          (by decide : ∀ a b : ZMod 2, b = a + b + a) (d i) (w i)]
        exact D.add_mem hdwD hd
      obtain ⟨k1, hk1⟩ := (hD_eq d).mp hd |>.2
      obtain ⟨k2, hk2⟩ := isEven_iff.mp hC w hwC; obtain ⟨k3, hk3⟩ := isEven_iff.mp hC (d + w) hdwC
      have : k2 % 2 = 1 := by by_contra h; exact hw_not4 ⟨k2 / 2, by omega⟩
      have : k3 % 2 = 1 := by by_contra h; exact hdw_not4 ⟨k3 / 2, by omega⟩
      omega
    intro x hx y hy
    obtain ⟨dx, hdx, ax, rfl⟩ := hdecomp x hx; obtain ⟨dy, hdy, ay, rfl⟩ := hdecomp y hy
    have hdd := Submodule.isSelfOrthogonal_iff.mp hD.isSelfOrthogonal dx hdx dy hdy
    have hdw1 := horth_dw dx hdx
    have hdw2 : w ⬝ᵥ dy = 0 := by rw [dotProduct_comm]; exact horth_dw dy hdy
    have hww : w ⬝ᵥ w = 0 := by
      rw [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even]
      exact isEven_iff.mp hC w hwC
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hdd, hdw1, hdw2, hww, mul_zero, add_zero]

private lemma isSelfOrthogonal_of_forall_even_residual {C : LinearCode (ZMod 2) ι}
    (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hres : ∀ c ∈ C, c ≠ 0 → IsEven (residualCode C c)) : C.IsSelfOrthogonal := by
  have hres_ev (u : ι → ZMod 2) (hu : u ∈ C) (hu0 : u ≠ 0) (v : ι → ZMod 2) (hv : v ∈ C) :
      Even (hammingNorm v - hammingNorm (u * v)) := by
    have hev := isEven_iff.mp (hres u hu hu0) _ (mem_residualCode.mpr ⟨v, hv, fun _ ↦ rfl⟩)
    have hsp := hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul u v
    rwa [show hammingNorm v - hammingNorm (u * v) =
      hammingNorm ((zeroCoords u).domRestrict v) by omega]
  have heven : IsEven C := by
    by_contra hnot; rw [isEven_iff] at hnot; push Not at hnot
    obtain ⟨c₁, hc₁, hc₁_odd⟩ := hnot
    have hc₁0 : c₁ ≠ 0 :=
      fun h0 ↦ by rw [h0, hammingNorm_zero] at hc₁_odd; exact Nat.not_odd_zero hc₁_odd
    have hnot_sub : ¬ (C ≤ Submodule.span (ZMod 2) {c₁}) := fun hle ↦ by
      have := (Submodule.finrank_mono hle).trans (finrank_span_singleton hc₁0).le; omega
    obtain ⟨c₂, hc₂, hc₂_not⟩ := not_le_iff_exists_mem_notMem.mp hnot_sub
    have hc₂0 : c₂ ≠ 0 := fun h0 ↦ hc₂_not (h0 ▸ Submodule.zero_mem _)
    have hmul12 : Odd (hammingNorm (c₁ * c₂)) := by
      obtain ⟨a, ha⟩ := hres_ev c₁ hc₁ hc₁0 c₂ hc₂
      have hsp1 := hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul c₁ c₂
      by_cases hc₂_even : Even (hammingNorm c₂)
      · exfalso; obtain ⟨d, hd⟩ := hres_ev c₂ hc₂ hc₂0 c₁ hc₁
        have hsp2 := hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul c₂ c₁
        have hcomm : hammingNorm (c₁ * c₂) = hammingNorm (c₂ * c₁) := by rw [mul_comm]
        obtain ⟨b, hb⟩ := hc₂_even; obtain ⟨m, hm⟩ := hc₁_odd; omega
      · obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hc₂_even; exact ⟨b - a, by omega⟩
    have hc₁₂0 : c₁ + c₂ ≠ 0 := fun h0 ↦ hc₂_not <| Submodule.mem_span_singleton.mpr ⟨1, by
      ext i; simpa using (zmod2_add_eq_zero_iff (c₁ i) (c₂ i)).mp (by simpa using congrFun h0 i)⟩
    obtain ⟨a, ha⟩ := hres_ev (c₁ + c₂) (C.add_mem hc₁ hc₂) hc₁₂0 c₁ hc₁
    have hsp13 := hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul (c₁ + c₂) c₁
    have hwt_prod : hammingNorm ((c₁ + c₂) * c₁) = hammingNorm c₁ - hammingNorm (c₁ * c₂) := by
      rw [show (c₁ + c₂) * c₁ = c₁ + c₁ * c₂ from funext fun i ↦
        (by decide : ∀ x y : ZMod 2, (x + y) * x = x + x * y) (c₁ i) (c₂ i)]
      have hsum := hammingNorm_add_add_two_mul_hammingNorm_mul c₁ (c₁ * c₂)
      rw [show c₁ * (c₁ * c₂) = c₁ * c₂ from funext fun i ↦
        (by decide : ∀ x y : ZMod 2, x * (x * y) = x * y) (c₁ i) (c₂ i)] at hsum; omega
    obtain ⟨m, hm⟩ := hc₁_odd; obtain ⟨k, hk'⟩ := hmul12; omega
  rw [Submodule.isSelfOrthogonal_iff]; intro x hx y hy
  by_cases hx0 : x = 0
  · simp [hx0]
  · obtain ⟨a, ha⟩ := hres_ev x hx hx0 y hy
    have hsp := hammingNorm_domRestrict_zeroCoords_add_hammingNorm_mul x y
    rw [dotProduct_eq_hammingNorm_mul, ZMod.natCast_eq_zero_iff_even]
    obtain ⟨b, hb⟩ := isEven_iff.mp heven y hy; exact ⟨b - a, by omega⟩

private lemma isSelfOrthogonal_iff_generator_rows {C : LinearCode (ZMod 2) ι} {κ : Type*}
    [Fintype κ] {G : Matrix κ ι (ZMod 2)} (hG : C.IsGeneratorMatrix G) :
    C.IsSelfOrthogonal ↔
      (∀ r, Even (hammingNorm (G.row r))) ∧ (∀ r s, r ≠ s → G.row r ⬝ᵥ G.row s = 0) := by
  have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
  rw [← hgen, Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero]; constructor
  · intro hgram; refine ⟨fun r ↦ ?_, fun r s _ ↦ ?_⟩
    · have hrr : G.row r ⬝ᵥ G.row r = 0 := by
        simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hgram r) r
      rwa [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even] at hrr
    · simpa [Matrix.mul_apply, dotProduct] using congrFun (congrFun hgram r) s
  · rintro ⟨heven, horth⟩; ext r s; rw [Matrix.mul_apply, Matrix.zero_apply]
    change G.row r ⬝ᵥ G.row s = 0
    by_cases hrs : r = s
    · subst hrs; rw [dotProduct_self_eq_hammingNorm, ZMod.natCast_eq_zero_iff_even]; exact heven r
    · exact horth r s hrs

/-- Four-way characterization of binary self-orthogonal linear codes of dimension `k ≥ 2`:
1. `C.IsSelfOrthogonal`; 2. `C` is even and its doubly-even codewords form a subcode of dimension
`k` or `k - 1`; 3. every residual code `residualCode C c` (`c ≠ 0`) is even; 4. every generator
matrix `G` of `C` has even-weight pairwise orthogonal rows. -/
theorem isSelfOrthogonal_tfae {C : LinearCode (ZMod 2) ι} (hk : 2 ≤ Module.finrank (ZMod 2) C) :
    List.TFAE [
      C.IsSelfOrthogonal,
      IsEven C ∧ ∃ D : LinearCode (ZMod 2) ι,
        (∀ x, x ∈ D ↔ x ∈ C ∧ 4 ∣ hammingNorm x) ∧
        (Module.finrank (ZMod 2) D = Module.finrank (ZMod 2) C ∨
          Module.finrank (ZMod 2) D + 1 = Module.finrank (ZMod 2) C),
      ∀ c ∈ C, c ≠ 0 → IsEven (residualCode C c),
      ∀ {κ : Type} [Fintype κ] (G : Matrix κ ι (ZMod 2)), C.IsGeneratorMatrix G →
        (∀ r, Even (hammingNorm (G.row r))) ∧ (∀ r s, r ≠ s → G.row r ⬝ᵥ G.row s = 0)
    ] := by
  tfae_have 1 → 2 := fun hC ↦
    ⟨isEven_of_isSelfOrthogonal hC, doublyEvenSubcode C hC,
      fun _ ↦ mem_doublyEvenSubcode hC, finrank_doublyEvenSubcode C hC⟩
  tfae_have 2 → 1 := fun ⟨hEven, D, hD_eq, hdim⟩ ↦
    dotProduct_eq_zero_of_even_subcode_codim_one hEven hD_eq hdim
  tfae_have 1 → 3 := fun hC c hc _ ↦ isEven_residualCode_of_isSelfOrthogonal hC hc
  tfae_have 3 → 1 := isSelfOrthogonal_of_forall_even_residual hk
  tfae_have 1 → 4 := fun hC κ _ G hG ↦ (isSelfOrthogonal_iff_generator_rows hG).mp hC
  tfae_have 4 → 1 := fun h ↦ by
    obtain ⟨G, hG, _⟩ := LinearCode.exists_isGeneratorMatrix C
    exact (isSelfOrthogonal_iff_generator_rows hG).mpr (h G hG)
  tfae_finish

/-- Equivalence between `C.IsSelfOrthogonal` and all residual codes being even for `k ≥ 2`. -/
theorem isSelfOrthogonal_iff_even_residual {C : LinearCode (ZMod 2) ι}
    (hk : 2 ≤ Module.finrank (ZMod 2) C) :
    C.IsSelfOrthogonal ↔ ∀ c ∈ C, IsEven (residualCode C c) :=
  ⟨fun hC _ hc ↦ isEven_residualCode_of_isSelfOrthogonal hC hc,
    fun h ↦ isSelfOrthogonal_of_forall_even_residual hk fun c hc _ ↦ h c hc⟩

/-- Equivalence between `C.IsSelfOrthogonal` and every generator matrix having even-weight pairwise
orthogonal rows. -/
theorem isSelfOrthogonal_iff_forall_isGeneratorMatrix (C : LinearCode (ZMod 2) ι) :
    C.IsSelfOrthogonal ↔
      ∀ {κ : Type} [Fintype κ] (G : Matrix κ ι (ZMod 2)), C.IsGeneratorMatrix G →
        (∀ r, Even (hammingNorm (G.row r))) ∧ (∀ r s, r ≠ s → G.row r ⬝ᵥ G.row s = 0) := by
  refine ⟨fun hC κ _ G hG ↦ (isSelfOrthogonal_iff_generator_rows hG).mp hC, fun h ↦ ?_⟩
  obtain ⟨G, hG, _⟩ := LinearCode.exists_isGeneratorMatrix C
  exact (isSelfOrthogonal_iff_generator_rows hG).mpr (h G hG)

/-- Equivalence between `C.IsSelfOrthogonal` and existence of a full-row-rank generator matrix with
even-weight pairwise orthogonal rows. -/
theorem isSelfOrthogonal_iff_exists_isGeneratorMatrix (C : LinearCode (ZMod 2) ι) :
    C.IsSelfOrthogonal ↔
      ∃ G : Matrix (Fin (Module.finrank (ZMod 2) C)) ι (ZMod 2), C.IsGeneratorMatrix G ∧
        (∀ r, Even (hammingNorm (G.row r))) ∧ (∀ r s, r ≠ s → G.row r ⬝ᵥ G.row s = 0) := by
  refine ⟨fun hC ↦ ?_, fun ⟨G, hG, hrows⟩ ↦ (isSelfOrthogonal_iff_generator_rows hG).mpr hrows⟩
  obtain ⟨G, hG, _⟩ := LinearCode.exists_isGeneratorMatrix C
  exact ⟨G, hG, (isSelfOrthogonal_iff_generator_rows hG).mp hC⟩

/-- Residual bound for binary self-orthogonal codes: if `C` is self-orthogonal with nonzero weights
at least even `d`, and `c ∈ C` is nonzero with `w < 2 * d` and `Odd (d - w / 2)`, then
`residualCode C c` has codimension `1` and nonzero weights at least `d - w / 2 + 1`. -/
theorem finrank_and_weight_residualCode_of_isSelfOrthogonal {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) {d : ℕ} (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hdeven : Even d) {c : ι → ZMod 2} (hc : c ∈ C) (hc0 : c ≠ 0)
    (hw : hammingNorm c < 2 * d) (hodd : Odd (d - hammingNorm c / 2)) :
    Module.finrank (ZMod 2) (residualCode C c) + 1 = Module.finrank (ZMod 2) C ∧
      ∀ y ∈ residualCode C c, y ≠ 0 → d - hammingNorm c / 2 + 1 ≤ hammingNorm y := by
  refine ⟨finrank_residualCode_add_one_of_lt_two_mul hd hc hc0 hw, fun y hy hy0 ↦ ?_⟩
  obtain ⟨x, hx, hxy⟩ := mem_residualCode.mp hy
  have hdom : (zeroCoords c).domRestrict x = y := funext hxy
  have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by rw [← hdom, h0]; rfl)
  have hcx0 : c + x ≠ 0 := add_ne_zero_on_zeroCoords (by rwa [hdom])
  have heq := two_mul_hammingNorm_domRestrict_zeroCoords_add c x; rw [hdom] at heq
  have := hd x hx hx0; have := hd (c + x) (C.add_mem hc hx) hcx0
  obtain ⟨d', hd'⟩ := hdeven; obtain ⟨w', hw'⟩ := isEven_iff.mp (isEven_of_isSelfOrthogonal hC) c hc
  have hevy : Even (hammingNorm y) :=
    isEven_iff.mp (isEven_residualCode_of_isSelfOrthogonal hC hc) y hy
  have hne : hammingNorm y ≠ d - hammingNorm c / 2 := fun hval ↦
    (Nat.not_odd_iff_even.mpr (hval ▸ hevy)) hodd
  omega

/-- **The Binary Self-Orthogonal Griesmer Bound**: any binary self-orthogonal code `C` of dimension
`k ≥ 2` and minimum distance `d` satisfies `griesmerSOBound k d ≤ Fintype.card ι`. -/
theorem griesmerSOBound_le_card {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) (hk : 2 ≤ Module.finrank (ZMod 2) C) :
    griesmerSOBound (Module.finrank (ZMod 2) C) (C : Set (ι → ZMod 2)).hammingMinDist ≤
      Fintype.card ι := by
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk; omega
  set d := (C : Set (ι → ZMod 2)).hammingMinDist
  have hd_pos : 0 < d := hammingMinDist_pos_of_ne_bot hC_ne
  obtain ⟨c, hc, hc0, hcw⟩ := exists_minWeight_of_ne_bot hC_ne; change hammingNorm c = d at hcw
  obtain ⟨m, hm⟩ : Even d := hcw ▸ isEven_iff.mp (isEven_of_isSelfOrthogonal hC) c hc
  rw [griesmerSOBound_def, show 2 * ((d + 1) / 2) = d by omega]
  split_ifs with hmod4
  · have hd_all : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := fun x hx hx0 ↦
      Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
    have hodd_sub : Odd (d - hammingNorm c / 2) := by
      rw [show d - hammingNorm c / 2 = m by omega, Nat.odd_iff]; omega
    obtain ⟨hdimR, hdR⟩ := finrank_and_weight_residualCode_of_isSelfOrthogonal
      hC hd_all ⟨m, hm⟩ hc hc0 (by omega) hodd_sub
    have hR_ne : residualCode C c ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimR; omega
    obtain ⟨y, hy, hy0, hyw⟩ := exists_minWeight_of_ne_bot hR_ne
    have := hdR y hy hy0
    have hg_R := griesmerBound_le_card hR_ne
    rw [ZMod.card, card_zeroCoords_of_hammingNorm_eq hcw] at hg_R
    rw [hdimR.symm, griesmerBound_succ (by decide : 1 ≤ 2), show (d + 2 - 1) / 2 = d / 2 by omega]
    have hlt_g := griesmerBound_strictMono_right
      (by omega : 0 < Module.finrank (ZMod 2) (residualCode C c))
      (by omega : d / 2 < (residualCode C c : Set (↥(zeroCoords c) → ZMod 2)).hammingMinDist)
    have hd_le_n : d ≤ Fintype.card ι := Set.hammingMinDist_le_card; omega
  · exact griesmerBound_le_card hC_ne

/-- The binary self-orthogonal Griesmer bound lower-bounds `minSelfOrthogonalCodeLength`. -/
theorem griesmerSOBound_le_minSelfOrthogonalCodeLength {k d : ℕ} (hk : 2 ≤ k) (hd : Even d) :
    griesmerSOBound k d ≤ minSelfOrthogonalCodeLength (ZMod 2) k d := by
  set n := minSelfOrthogonalCodeLength (ZMod 2) k d
  obtain ⟨C, hSO, hdim, hdist⟩ := hasSelfOrthogonalCodeParams_iff.mp
    (exists_of_minSelfOrthogonalCodeLength_binary_eq (k := k) (d := d) hd rfl)
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  obtain ⟨c, hc, hc0, hcw⟩ := exists_minWeight_of_ne_bot hC_ne
  set dC := (C : Set (Fin n → ZMod 2)).hammingMinDist
  have hd_le : d ≤ dC := hcw ▸ hdist c hc hc0
  have hcard := griesmerSOBound_le_card hSO (by omega)
  rw [hdim, Fintype.card_fin] at hcard
  refine le_trans ?_ hcard
  have hde : Even dC := hcw ▸ isEven_iff.mp (isEven_of_isSelfOrthogonal hSO) c hc
  rw [griesmerSOBound_of_even hd, griesmerSOBound_of_even hde]
  split_ifs with h1 h2
  · exact Nat.add_le_add_right (griesmerBound_mono_right hd_le 2 k) 1
  · have hlt : d < dC := by obtain ⟨a, ha⟩ := hd; obtain ⟨b, hb⟩ := hde; omega
    exact Nat.succ_le_of_lt (griesmerBound_strictMono_right (by omega) hlt)
  · exact (griesmerBound_mono_right hd_le 2 k).trans (Nat.le_succ _)
  · exact griesmerBound_mono_right hd_le 2 k

/-- A full-length binary self-orthogonal code of dimension `k ≥ 2` cannot contain a codeword of
weight `Fintype.card ι - 1`. -/
theorem hammingNorm_ne_card_sub_one_of_isSelfOrthogonal {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hfull : ∀ i : ι, ∃ x ∈ C, x i ≠ 0) {c : ι → ZMod 2} (hc : c ∈ C) :
    hammingNorm c ≠ Fintype.card ι - 1 := by
  intro hcw; have hle : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
  have hcard_pos : 0 < Fintype.card ι := by
    by_contra h0; have := Fintype.card_eq_zero_iff.mp (by omega : Fintype.card ι = 0)
    have : Module.finrank (ZMod 2) C = 0 := Submodule.finrank_eq_zero.mpr (Subsingleton.elim _ _)
    omega
  have hzero_card : Fintype.card ↥(zeroCoords c) = 1 := by rw [card_zeroCoords, hcw]; omega
  obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ↥(zeroCoords c))
  obtain ⟨x, hx, hxj⟩ := hfull j₀.val
  have hev := isEven_iff.mp (isEven_residualCode_of_isSelfOrthogonal hC hc) _
    (mem_residualCode.mpr ⟨x, hx, fun _ ↦ rfl⟩)
  have hwt1 : hammingNorm ((zeroCoords c).domRestrict x) = 1 := by
    rw [hammingNorm, Finset.card_eq_one]
    have : Subsingleton ↥(zeroCoords c) := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨j₀, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩, fun j _ ↦ Subsingleton.elim j j₀⟩⟩
  change Even (hammingNorm ((zeroCoords c).domRestrict x)) at hev
  rw [hwt1] at hev; exact Nat.not_even_one hev

/-- A projective binary self-orthogonal code of dimension `k ≥ 2` cannot contain a codeword of
weight `Fintype.card ι - 2`. -/
theorem hammingNorm_ne_card_sub_two_of_isSelfOrthogonal {C : LinearCode (ZMod 2) ι}
    (hC : C.IsSelfOrthogonal) (hk : 2 ≤ Module.finrank (ZMod 2) C)
    (hproj : ∀ i j : ι, i ≠ j → ∃ x ∈ C, x i ≠ x j) {c : ι → ZMod 2} (hc : c ∈ C) :
    hammingNorm c ≠ Fintype.card ι - 2 := by
  classical
  intro hcw; have hle : hammingNorm c ≤ Fintype.card ι := hammingNorm_le_card_fintype
  have hn2 : 2 ≤ Fintype.card ι := by
    have := (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card (ZMod 2)); omega
  have hzero_card : (Finset.univ : Finset ↥(zeroCoords c)).card = 2 := by
    rw [Finset.card_univ, card_zeroCoords, hcw]; omega
  obtain ⟨j₁, j₂, hjne, huniv⟩ := Finset.card_eq_two.mp hzero_card
  obtain ⟨x, hx, hxne⟩ := hproj j₁.val j₂.val (fun h ↦ hjne (Subtype.ext h))
  have hev := isEven_iff.mp (isEven_residualCode_of_isSelfOrthogonal hC hc) _
    (mem_residualCode.mpr ⟨x, hx, fun _ ↦ rfl⟩)
  have hwt_sum : hammingNorm ((zeroCoords c).domRestrict x) =
      (if x j₁.val ≠ 0 then 1 else 0) + (if x j₂.val ≠ 0 then 1 else 0) := by
    rw [hammingNorm, Finset.card_filter, huniv, Finset.sum_insert (by simp [hjne]),
      Finset.sum_singleton]; rfl
  change Even (hammingNorm ((zeroCoords c).domRestrict x)) at hev; rw [hwt_sum] at hev
  exact (by decide : ∀ a b : ZMod 2, a ≠ b →
    ¬ Even ((if a ≠ 0 then 1 else 0) + (if b ≠ 0 then 1 else 0))) (x j₁.val) (x j₂.val) hxne hev

/-- Positive non-vacuity and sharpness witness on `[Nontrivial]` `Fin 4 → ZMod 2`: the `[4, 2, 2]_2`
code generated by `(1, 1, 0, 0)` and `(0, 0, 1, 1)` is self-orthogonal and attains
`griesmerSOBound 2 2 = 4`. -/
theorem isSelfOrthogonal_four_two_witness :
    let G : Matrix (Fin 2) (Fin 4) (ZMod 2) :=
      Matrix.of fun r c ↦ if r.val * 2 ≤ c.val ∧ c.val < r.val * 2 + 2 then 1 else 0
    G.generatedBy.IsSelfOrthogonal ∧ Module.finrank (ZMod 2) G.generatedBy = 2 ∧
      griesmerSOBound 2 2 = Fintype.card (Fin 4) := by
  intro G
  have hrow : LinearIndependent (ZMod 2) G.row := by
    rw [Fintype.linearIndependent_iff]; intro a ha r
    have h := congrFun ha ⟨r.val * 2, by omega⟩
    fin_cases r <;> simpa [G, Fin.sum_univ_two] using h
  refine ⟨(Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero G).mpr ?_, ?_, ?_⟩
  · ext r s; fin_cases r <;> fin_cases s <;> decide
  · rw [Matrix.generatedBy_eq_span_rows, finrank_span_eq_card hrow, Fintype.card_fin]
  · simp [griesmerSOBound_def, griesmerBound_def, Finset.sum_range_succ]

/-- Negative non-vacuity witness on `[Nontrivial]` `Fin 3 → ZMod 2`: the `[3, 2, 2]_2` code
generated by `(1, 1, 0)` and `(0, 1, 1)` is even (`2`-divisible) yet not self-orthogonal. -/
theorem not_isSelfOrthogonal_three_two_witness :
    let G : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
      Matrix.of fun r c ↦ if r.val ≤ c.val ∧ c.val ≤ r.val + 1 then 1 else 0
    IsEven G.generatedBy ∧ ¬ G.generatedBy.IsSelfOrthogonal := by
  intro G; refine ⟨?_, ?_⟩
  · rw [isEven_iff_one_mem_euclideanDual, ← Matrix.checkedBy_eq_euclideanDual_generatedBy,
      Matrix.mem_checkedBy_iff]
    ext r; fin_cases r <;> decide
  · rw [Matrix.generatedBy_isSelfOrthogonal_iff_mul_transpose_eq_zero]; intro hgram
    have h01 : (G * G.transpose) 0 1 = 0 := by rw [hgram]; rfl
    revert h01; decide
end BinaryCode
end BinarySelfOrthogonal

/-! ### Divisible row-span criterion, Dodunekov–Manev theorem, and binary Ward Griesmer theorem -/
section GriesmerDivisibility
variable {ι : Type*} [Fintype ι]
namespace LinearCode

/-- If `C` is spanned by `g` with weights divisible by `2 ^ r` (`1 ≤ r`) and every
`residualCode C (g i)` is `2 ^ (r - 1)`-divisible, then `C` is `2 ^ r`-divisible. -/
theorem isDivisible_pow_two_of_span_residual {κ : Type*} {g : κ → ι → ZMod 2}
    {C : LinearCode (ZMod 2) ι} (hspan : Submodule.span (ZMod 2) (Set.range g) = C)
    {r : ℕ} (hr : 1 ≤ r) (hgw : ∀ i, 2 ^ r ∣ hammingNorm (g i))
    (hres : ∀ i, (residualCode C (g i)).IsDivisible (2 ^ (r - 1))) : C.IsDivisible (2 ^ r) := by
  have hstep : ∀ i : κ, ∀ y ∈ C, 2 ^ r ∣ hammingNorm y → 2 ^ r ∣ hammingNorm (g i + y) := by
    intro i y hy hydiv
    have hpow : 2 ^ r = 2 * 2 ^ (r - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hr]
    have h2res : 2 ^ r ∣ 2 * hammingNorm ((zeroCoords (g i)).domRestrict y) := by
      rw [hpow]; exact mul_dvd_mul_left 2 (hres i _ (mem_residualCode.mpr ⟨y, hy, fun _ ↦ rfl⟩))
    have hsum_dvd := dvd_add h2res (hgw i)
    rw [two_mul_hammingNorm_domRestrict_zeroCoords_add (g i) y] at hsum_dvd
    exact (Nat.dvd_add_right hydiv).mp hsum_dvd
  have hadd : ∀ x ∈ Submodule.span (ZMod 2) (Set.range g),
      ∀ y ∈ C, 2 ^ r ∣ hammingNorm y → 2 ^ r ∣ hammingNorm (x + y) := by
    intro x hx; induction hx using Submodule.span_induction with
    | mem z hz => obtain ⟨i, rfl⟩ := hz; exact hstep i
    | zero => intro y _ hydiv; simpa using hydiv
    | add x₁ x₂ _ hx₂ ih₁ ih₂ =>
      intro y hy hydiv; rw [add_assoc]
      exact ih₁ (x₂ + y) (C.add_mem (hspan ▸ hx₂) hy) (ih₂ y hy hydiv)
    | smul a z _ ih =>
      intro y hy hydiv; rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simpa using by
        first | exact hydiv | exact ih y hy hydiv
  intro c hc; rw [← hspan] at hc; simpa using hadd c hc 0 C.zero_mem (by simp)

/-- **Dodunekov–Manev Low-Weight Span Theorem**: if `C` is a nonzero binary linear code of length
`≤ griesmerBound 2 k d + t`, then `C` is spanned by its codewords of weight at most `d + t`. -/
theorem span_hammingNorm_le_add_eq_of_card_le_griesmerBound
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) (t : ℕ)
    (hlen : Fintype.card ι ≤
      griesmerBound 2 (Module.finrank (ZMod 2) C) (C : Set (ι → ZMod 2)).hammingMinDist + t) :
    Submodule.span (ZMod 2)
        {c : ι → ZMod 2 | c ∈ C ∧ hammingNorm c ≤ (C : Set (ι → ZMod 2)).hammingMinDist + t} =
      C := by
  classical
  have : Fintype (ι → ZMod 2) := Pi.instFintype
  set d := (C : Set (ι → ZMod 2)).hammingMinDist
  set V : LinearCode (ZMod 2) ι :=
    Submodule.span (ZMod 2) {c : ι → ZMod 2 | c ∈ C ∧ hammingNorm c ≤ d + t}
  have hVC : V ≤ C := Submodule.span_le.mpr fun _ hx ↦ hx.1
  by_contra hne
  obtain ⟨cmin, hcmin, hcmin0, hcminw⟩ := exists_minWeight_of_ne_bot hC
  have hcminV : cmin ∈ V := Submodule.subset_span ⟨hcmin, by omega⟩
  have hdimV_pos : 0 < Module.finrank (ZMod 2) V := by
    by_contra h0; have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    rw [hVbot, Submodule.mem_bot] at hcminV; exact hcmin0 hcminV
  let V_sub : Submodule (ZMod 2) C := V.comap C.subtype
  have hnot_top : V_sub ≠ ⊤ := fun htop ↦ hne <| by
    have h1 := congrArg (Submodule.map C.subtype) htop
    rwa [Submodule.map_comap_subtype, inf_of_le_right hVC, Submodule.map_subtype_top] at h1
  have : Nontrivial (C ⧸ V_sub) := Submodule.Quotient.nontrivial_iff.mpr hnot_top
  let bq := Module.Basis.ofVectorSpace (ZMod 2) (C ⧸ V_sub)
  have hb_ne : Nonempty (Module.Basis.ofVectorSpaceIndex (ZMod 2) (C ⧸ V_sub)) := by
    by_contra h; rw [not_nonempty_iff] at h
    have hq0 : Module.finrank (ZMod 2) (C ⧸ V_sub) = 0 := by
      rw [Module.finrank_eq_card_basis bq, Fintype.card_eq_zero]
    have : 0 < Module.finrank (ZMod 2) (C ⧸ V_sub) := Module.finrank_pos; omega
  obtain ⟨i₀⟩ := hb_ne; let f : C →ₗ[ZMod 2] ZMod 2 := (bq.coord i₀).comp V_sub.mkQ
  have hf_surj : Function.Surjective f := fun a ↦ by
    obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective V_sub (a • bq i₀); exact ⟨u, by simp [f, hu]⟩
  let H : LinearCode (ZMod 2) ι := (LinearMap.ker f).map C.subtype
  have hHC : H ≤ C := Submodule.map_subtype_le C (LinearMap.ker f)
  have hVH : V ≤ H := fun v hv ↦ Submodule.mem_map.mpr ⟨⟨v, hVC hv⟩, by
    have hv_sub : (⟨v, hVC hv⟩ : C) ∈ V_sub := hv
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero V_sub).mpr hv_sub, map_zero], rfl⟩
  have hdimH : Module.finrank (ZMod 2) H + 1 = Module.finrank (ZMod 2) C := by
    have hrn := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hf_surj, finrank_top, Module.finrank_self] at hrn
    change Module.finrank (ZMod 2) ((LinearMap.ker f).map C.subtype) + 1 = _
    rw [Submodule.finrank_map_subtype_eq]; omega
  have hdimV_le_H := Submodule.finrank_mono hVH
  have hnot_CH : ¬ (C ≤ H) := fun hle ↦ by have := Submodule.finrank_mono hle; omega
  let S : Finset (ι → ZMod 2) := Finset.univ.filter fun x ↦ x ∈ C ∧ x ∉ H
  have hS_ne : S.Nonempty := by
    obtain ⟨x, hxC, hxH⟩ := not_le_iff_exists_mem_notMem.mp hnot_CH
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxC, hxH⟩⟩
  obtain ⟨x, hxS, hx_min⟩ := S.exists_min_image hammingNorm hS_ne
  obtain ⟨_, hxC, hxH⟩ := Finset.mem_filter.mp hxS
  have hx_gt : d + t < hammingNorm x := by
    by_contra hle; push Not at hle; exact hxH (hVH (Submodule.subset_span ⟨hxC, hle⟩))
  have hres_bound : ∀ y ∈ H, y ≠ 0 → (d + 1) / 2 ≤ hammingNorm ((zeroCoords x).domRestrict y) := by
    intro y hyH hy0; have hyC : y ∈ C := hHC hyH
    have hxyH : x + y ∉ H := fun hsum ↦ hxH <| by
      rw [show x = (x + y) + y from funext fun i ↦
        (by decide : ∀ a b : ZMod 2, a = a + b + b) (x i) (y i)]
      exact H.add_mem hsum hyH
    have hwx_le := hx_min (x + y)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.add_mem hxC hyC, hxyH⟩)
    have hdy := Set.hammingMinDist_le_hammingNorm C.zero_mem hyC hy0
    have heq := two_mul_hammingNorm_domRestrict_zeroCoords_add x y; omega
  let φ : H →ₗ[ZMod 2] residualCode C x :=
    { toFun := fun y ↦
        ⟨(zeroCoords x).domRestrict y.val,
          mem_residualCode.mpr ⟨y.val, hHC y.property, fun _ ↦ rfl⟩⟩
      map_add' := fun _ _ ↦ by ext j; simp
      map_smul' := fun _ _ ↦ by ext j; simp }
  have hd_pos : 0 < d := hammingMinDist_pos_of_ne_bot hC
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]; intro y hy; by_contra hy0
    have h1 := hres_bound y.val y.property (fun h0 ↦ hy0 (Subtype.ext h0))
    have hval : (zeroCoords x).domRestrict y.val = 0 := congrArg Subtype.val hy
    rw [hval, hammingNorm_zero] at h1; omega
  let R' : LinearCode (ZMod 2) ↥(zeroCoords x) := (LinearMap.range φ).map (residualCode C x).subtype
  have hdimR' : Module.finrank (ZMod 2) R' = Module.finrank (ZMod 2) H := by
    rw [Submodule.finrank_map_subtype_eq, LinearMap.finrank_range_of_inj hφ_inj]
  have hR'_ne : R' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdimR'; omega
  obtain ⟨z, hz, hz0, hzw⟩ := exists_minWeight_of_ne_bot hR'_ne
  have hdR'_ge : (d + 1) / 2 ≤ (R' : Set (↥(zeroCoords x) → ZMod 2)).hammingMinDist := by
    rw [← hzw]; obtain ⟨w, ⟨y, rfl⟩, rfl⟩ := Submodule.mem_map.mp hz
    exact hres_bound y.val y.property fun h0 ↦
      hz0 (by simp only [Submodule.coe_subtype]; ext j; simp [φ, h0])
  have hg_R' := griesmerBound_le_card hR'_ne; rw [ZMod.card, hdimR', card_zeroCoords] at hg_R'
  have hg_C : griesmerBound 2 (Module.finrank (ZMod 2) C) d =
      d + griesmerBound 2 (Module.finrank (ZMod 2) H) ((d + 1) / 2) := by
    rw [hdimH.symm, griesmerBound_succ (by decide : 1 ≤ 2),
      show (d + 2 - 1) / 2 = (d + 1) / 2 by omega]
  have hmono := griesmerBound_mono_right hdR'_ge 2 (Module.finrank (ZMod 2) H)
  have hwx_le_n : hammingNorm x ≤ Fintype.card ι := hammingNorm_le_card_fintype; omega

/-- **Dodunekov–Manev Low-Weight Basis Theorem**: a nonzero binary linear code of length
`≤ griesmerBound 2 k d + t` admits an `F_2`-basis of codewords with weights in `[d, d + t]`. -/
theorem exists_basis_hammingNorm_le_of_card_le_griesmerBound
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) (t : ℕ)
    (hlen : Fintype.card ι ≤
      griesmerBound 2 (Module.finrank (ZMod 2) C) (C : Set (ι → ZMod 2)).hammingMinDist + t) :
    ∃ b : Module.Basis (Fin (Module.finrank (ZMod 2) C)) (ZMod 2) C,
      ∀ i, (C : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm (b i : ι → ZMod 2) ∧
        hammingNorm (b i : ι → ZMod 2) ≤ (C : Set (ι → ZMod 2)).hammingMinDist + t := by
  classical
  set d := (C : Set (ι → ZMod 2)).hammingMinDist
  let S : Set C := {x : C | hammingNorm (x : ι → ZMod 2) ≤ d + t}
  have hS_span : Submodule.span (ZMod 2) S = ⊤ := by
    have hsp := span_hammingNorm_le_add_eq_of_card_le_griesmerBound hC t hlen
    have himg : C.subtype '' S = {c : ι → ZMod 2 | c ∈ C ∧ hammingNorm c ≤ d + t} := by
      ext c; simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, S]
      exact ⟨fun ⟨a, ha, hle, hac⟩ ↦ hac ▸ ⟨ha, hle⟩, fun ⟨hc, hle⟩ ↦ ⟨c, hc, hle, rfl⟩⟩
    exact Submodule.map_injective_of_injective C.subtype_injective
      (by rw [Submodule.map_span, himg, hsp, Submodule.map_subtype_top])
  obtain ⟨s, _, _, hs_span, hs_li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty (ZMod 2) (Subtype.val : S → C)) (Set.empty_subset Set.univ)
  have hs_span_top : Submodule.span (ZMod 2) (Set.range fun i : s ↦ (i.val : C)) = ⊤ := by
    rw [← hS_span]
    refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.mpr fun x hxS ↦ ?_)
    · rintro _ ⟨i, rfl⟩; exact i.val.property
    · refine Submodule.span_mono ?_ (hs_span ⟨⟨x, hxS⟩, Set.mem_univ _, rfl⟩)
      rintro _ ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  let b₀ : Module.Basis s (ZMod 2) C := Module.Basis.mk hs_li hs_span_top.ge
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀).symm
  let b : Module.Basis (Fin (Module.finrank (ZMod 2) C)) (ZMod 2) C := b₀.reindex e
  refine ⟨b, fun i ↦ ⟨Set.hammingMinDist_le_hammingNorm C.zero_mem (b i).property
    (fun h0 ↦ b.ne_zero i (Subtype.ext h0)), ?_⟩⟩
  rw [Module.Basis.reindex_apply]; change b₀ (e.symm i) ∈ S
  have hmk : (Module.Basis.mk hs_li hs_span_top.ge) (e.symm i) = (e.symm i).val.val :=
    Module.Basis.mk_apply hs_li hs_span_top.ge (e.symm i)
  rw [show b₀ = Module.Basis.mk hs_li hs_span_top.ge from rfl, hmk]; exact (e.symm i).val.property

/-- **Dodunekov–Manev Low-Weight Generator Matrix Theorem**: a nonzero binary linear code of length
`≤ griesmerBound 2 k d + t` admits a `k × n` generator matrix with row weights in `[d, d + t]`. -/
theorem exists_isGeneratorMatrix_hammingNorm_le_of_card_le_griesmerBound
    {C : LinearCode (ZMod 2) ι} (hC : C ≠ ⊥) (t : ℕ)
    (hlen : Fintype.card ι ≤
      griesmerBound 2 (Module.finrank (ZMod 2) C) (C : Set (ι → ZMod 2)).hammingMinDist + t) :
    ∃ G : Matrix (Fin (Module.finrank (ZMod 2) C)) ι (ZMod 2), C.IsGeneratorMatrix G ∧
      ∀ r, (C : Set (ι → ZMod 2)).hammingMinDist ≤ hammingNorm (G.row r) ∧
        hammingNorm (G.row r) ≤ (C : Set (ι → ZMod 2)).hammingMinDist + t := by
  obtain ⟨b, hb⟩ := exists_basis_hammingNorm_le_of_card_le_griesmerBound hC t hlen
  exact ⟨Matrix.of fun r ↦ (b r : ι → ZMod 2), isGeneratorMatrix_of_basis b, fun r ↦ by
    simpa using hb r⟩

private lemma griesmer_residual_eq_of_card_eq {κ : Type*} [Fintype κ]
    {C : LinearCode (ZMod 2) κ} (hC : C ≠ ⊥)
    (hlen : Fintype.card κ =
      griesmerBound 2 (Module.finrank (ZMod 2) C) (C : Set (κ → ZMod 2)).hammingMinDist)
    {c : κ → ZMod 2} (hc : c ∈ C) (hcw : hammingNorm c = (C : Set (κ → ZMod 2)).hammingMinDist)
    {d' : ℕ} (hd' : (C : Set (κ → ZMod 2)).hammingMinDist = 2 * d') (hR : residualCode C c ≠ ⊥) :
    Fintype.card ↥(zeroCoords c) =
        griesmerBound 2 (Module.finrank (ZMod 2) (residualCode C c))
          (residualCode C c : Set (↥(zeroCoords c) → ZMod 2)).hammingMinDist ∧
      (residualCode C c : Set (↥(zeroCoords c) → ZMod 2)).hammingMinDist = d' := by
  set d := (C : Set (κ → ZMod 2)).hammingMinDist
  have hd_pos : 0 < d := hammingMinDist_pos_of_ne_bot hC
  have hc0 : c ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hcw; omega
  have hdimR := finrank_residualCode hc hc0 hcw
  have : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk2 : 2 ≤ Module.finrank (ZMod 2) C := by
    by_contra hlt; have : 0 < Module.finrank (ZMod 2) C := Module.finrank_pos
    rw [show Module.finrank (ZMod 2) C = 1 by omega] at hdimR
    exact hR (Submodule.finrank_eq_zero.mp (by omega))
  have hdR_ge := ceilDiv_hammingMinDist_le_hammingMinDist_residualCode hc hc0 hcw hk2
  rw [ZMod.card, show (d + 2 - 1) / 2 = d' by omega] at hdR_ge
  have hg_R := griesmerBound_le_card hR
  rw [ZMod.card, card_zeroCoords_of_hammingNorm_eq hcw] at hg_R
  have hg_C : griesmerBound 2 (Module.finrank (ZMod 2) C) d =
      d + griesmerBound 2 (Module.finrank (ZMod 2) (residualCode C c)) d' := by
    rw [show Module.finrank (ZMod 2) C = Module.finrank (ZMod 2) (residualCode C c) + 1 by omega,
      griesmerBound_succ (by decide : 1 ≤ 2), show (d + 2 - 1) / 2 = d' by omega]
  have hd_le_n : d ≤ Fintype.card κ := Set.hammingMinDist_le_card
  have hdR_eq : (residualCode C c : Set (↥(zeroCoords c) → ZMod 2)).hammingMinDist = d' := by
    by_contra hne_d'
    have : Nontrivial (residualCode C c) := Submodule.nontrivial_iff_ne_bot.mpr hR
    have hstrict := BinaryCode.griesmerBound_strictMono_right
      (Module.finrank_pos (R := ZMod 2) (M := residualCode C c))
      (by omega : d' < (residualCode C c : Set (↥(zeroCoords c) → ZMod 2)).hammingMinDist)
    omega
  refine ⟨?_, hdR_eq⟩; rw [card_zeroCoords_of_hammingNorm_eq hcw, hdR_eq]; omega

/-- **Binary Ward–Dodunekov–Manev Griesmer Divisibility Theorem**: if `C` is a nonzero binary
Griesmer code (`Fintype.card ι = griesmerBound 2 k d`) and `2 ^ r ∣ d`, then `C` is
`2 ^ r`-divisible. -/
theorem isDivisible_pow_two_of_card_eq_griesmerBound :
    ∀ {r : ℕ} {κ : Type*} [Fintype κ] {C : LinearCode (ZMod 2) κ}, C ≠ ⊥ →
      Fintype.card κ =
        griesmerBound 2 (Module.finrank (ZMod 2) C) (C : Set (κ → ZMod 2)).hammingMinDist →
      2 ^ r ∣ (C : Set (κ → ZMod 2)).hammingMinDist → C.IsDivisible (2 ^ r)
  | 0, κ, _, C, _, _, _ => by rw [pow_zero]; exact isDivisible_one C
  | r + 1, κ, _, C, hC, hlen, hdvd => by
    obtain ⟨G, hG, hGw⟩ :=
      exists_isGeneratorMatrix_hammingNorm_le_of_card_le_griesmerBound hC 0 (by omega)
    have hgen : G.generatedBy = C := (LinearCode.isGeneratorMatrix_def C G).mp hG
    have hspan : Submodule.span (ZMod 2) (Set.range G.row) = C := by
      rw [← Matrix.generatedBy_eq_span_rows, hgen]
    refine isDivisible_pow_two_of_span_residual hspan (by omega) (fun i ↦ ?_) (fun i ↦ ?_)
    · have hi := hGw i
      rwa [show hammingNorm (G.row i) = (C : Set (κ → ZMod 2)).hammingMinDist by omega]
    · by_cases hR : residualCode C (G.row i) = ⊥
      · rw [hR]; exact isDivisible_bot _
      · have hi := hGw i
        have hwi : hammingNorm (G.row i) = (C : Set (κ → ZMod 2)).hammingMinDist := by omega
        have hiC : G.row i ∈ C := by have h := G.row_mem_generatedBy i; rwa [hgen] at h
        obtain ⟨d', hd'⟩ : 2 ∣ (C : Set (κ → ZMod 2)).hammingMinDist :=
          dvd_trans (pow_dvd_pow 2 (by omega : 1 ≤ r + 1)) hdvd
        obtain ⟨hcardZ, hdR_eq⟩ := griesmer_residual_eq_of_card_eq hC hlen hiC hwi hd' hR
        have hdvd_d' : 2 ^ r ∣ d' := by
          rw [pow_succ'] at hdvd; obtain ⟨q, hq⟩ := hdvd
          exact ⟨q, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by rw [← hd', hq, mul_assoc])⟩
        exact isDivisible_pow_two_of_card_eq_griesmerBound hR hcardZ (by rwa [hdR_eq])

end LinearCode
end GriesmerDivisibility
end TauCeti
