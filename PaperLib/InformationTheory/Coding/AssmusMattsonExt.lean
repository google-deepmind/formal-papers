module

public import PaperLib.InformationTheory.Coding.AssmusMattson
public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Tetracode

/-!
# Support Designs and Linear-Code Assmus–Mattson API

This module provides the `TauCeti.LinearCode` support-design and Assmus–Mattson API factored
onto the canonical `Set.supportBlocks` carrier (`PaperLib.InformationTheory.Coding.SupportDesign`)
and the core Assmus–Mattson theorems (`PaperLib.InformationTheory.Coding.AssmusMattson`) under
standard Lean axioms:

- `TauCeti.LinearCode.supportDesign`, `TauCeti.LinearCode.supportDesign_def`,
  `TauCeti.LinearCode.mem_supportDesign_iff`, `TauCeti.LinearCode.card_of_mem_supportDesign`,
  `TauCeti.LinearCode.supportDesign_nonempty_iff`,
  `TauCeti.LinearCode.supportDesign_eq_singleton_univ`: support design at weight `w`.
- `TauCeti.LinearCode.exists_smul_eq_of_wordSupport_eq`,
  `TauCeti.LinearCode.natCard_wordSupport_eq`,
  `TauCeti.LinearCode.card_sub_one_mul_card_filter_disjoint_supportDesign`: scalar-multiple
  uniqueness and $(q - 1)$-to-$1$ counting below $(q - 2) w < (q - 1) d$.
- `TauCeti.LinearCode.finrank_shorten_compl_eq`,
  `TauCeti.LinearCode.weightDistribution_puncture_compl_eq_zero`,
  `TauCeti.LinearCode.weightDistribution_shorten_compl_eq`,
  `TauCeti.LinearCode.weightDistribution_puncture_compl_eq`: invariance of shortened and
  punctured weight distributions.
- `TauCeti.LinearCode.assmusMattson_isTDesign`,
  `TauCeti.LinearCode.assmusMattson_isTDesign_card`,
  `TauCeti.LinearCode.assmusMattson_euclideanDual_isTDesign`,
  `TauCeti.LinearCode.assmusMattson_isTDesign_of_dual_weights_le`,
  `TauCeti.LinearCode.assmusMattson_isOneDesign_of_card_weights_le_two`,
  `TauCeti.LinearCode.assmusMattson_isOneDesign_of_subset_pair`: primal, dual, full-weight,
  and $1$-design forms of the Assmus–Mattson theorem.
- `TauCeti.LinearCode.isBIBD_supportDesign_singleParityCheckCode_fin_four`,
  `TauCeti.LinearCode.isTDesign_supportDesign_tetracode`,
  `TauCeti.LinearCode.not_isTDesign_supportDesign_sharpness`: positive `[Nontrivial]` witnesses
  and sharpness counterexample.

## References

- E. F. Assmus, Jr. and H. F. Mattson, Jr., *New 5-designs*, J. Combin. Theory **6** (1969),
  122–151, doi:10.1016/s0021-9800(69)80115-8.
- A. R. Calderbank, P. Delsarte, and N. J. A. Sloane, *A strengthening of the Assmus–Mattson
  theorem*, IEEE Trans. Inform. Theory **37** (1991), 1261–1268, doi:10.1109/18.133244.
- W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University Press,
  2003, Section 8.4, Theorem 8.4.4, doi:10.1017/cbo9780511807077, ISBN 0-521-78280-5.
- F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland,
  1977, ISBN 0-444-85193-3, Zbl 0369.94008.
* Ziling Heng, Dexiang Li, Jiao Du, Fuling Chen, *A family of projective two-weight linear
  codes*, arXiv:2103.13633 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace TauCeti.LinearCode

open Finset PaperLib.InformationTheory.Coding TauCeti

private lemma wordSupport_eq_hammingSupport {ι α : Type*} [Fintype ι] [Zero α] [DecidableEq α]
    (c : ι → α) : wordSupport c = Function.hammingSupport c := by
  ext i; simp

/-! ### 1. Support Design of a Linear Code -/

section SupportDesign

/-- The support design `supportDesign C w` of a linear code `C` at weight `w`: the finite family
of coordinate supports `wordSupport c` of codewords `c ∈ C` with `hammingNorm c = w`. -/
@[expose] noncomputable def supportDesign {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) (w : ℕ) : Finset (Finset ι) := by
  classical
  exact (Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ hammingNorm c = w).image wordSupport

/-- Definitional expansion of `TauCeti.LinearCode.supportDesign`. -/
theorem supportDesign_def {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] (C : LinearCode F ι) (w : ℕ) :
    supportDesign C w =
      (by classical exact
        (Finset.univ.filter fun c : ι → F ↦ c ∈ C ∧ hammingNorm c = w).image wordSupport) :=
  rfl

private lemma supportDesign_eq_supportBlocks {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) (w : ℕ) :
    supportDesign C w = (C : Set (ι → F)).supportBlocks w := by
  classical
  ext B
  simp only [supportDesign, Set.mem_supportBlocks_iff_hammingNorm, wordSupport_eq_hammingSupport,
    Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc, SetLike.mem_coe]

/-- Membership characterization for `TauCeti.LinearCode.supportDesign`. -/
@[simp]
theorem mem_supportDesign_iff {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] {C : LinearCode F ι} {w : ℕ} {B : Finset ι} :
    B ∈ supportDesign C w ↔ ∃ c ∈ C, hammingNorm c = w ∧ wordSupport c = B := by
  simp only [supportDesign_eq_supportBlocks, Set.mem_supportBlocks_iff_hammingNorm,
    wordSupport_eq_hammingSupport, SetLike.mem_coe]

/-- Every block in `supportDesign C w` has cardinality `w`. -/
theorem card_of_mem_supportDesign {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] {C : LinearCode F ι} {w : ℕ} {B : Finset ι}
    (hB : B ∈ supportDesign C w) : B.card = w :=
  Set.card_of_mem_supportBlocks (supportDesign_eq_supportBlocks C w ▸ hB)

/-- `supportDesign C w` is nonempty iff `C` has at least one codeword of weight `w`. -/
theorem supportDesign_nonempty_iff {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : LinearCode F ι} {w : ℕ} :
    (supportDesign C w).Nonempty ↔ (C : Set (ι → F)).weightDistribution w ≠ 0 := by
  rw [supportDesign_eq_supportBlocks]
  exact Set.supportBlocks_nonempty_iff

/-- If `C` contains a codeword of full weight `Fintype.card ι`, its full-weight support design
is `{Finset.univ}`. -/
theorem supportDesign_eq_singleton_univ {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : LinearCode F ι}
    (hne : (C : Set (ι → F)).weightDistribution (Fintype.card ι) ≠ 0) :
    supportDesign C (Fintype.card ι) = {Finset.univ} := by
  obtain ⟨B₀, hB₀⟩ := supportDesign_nonempty_iff.mpr hne
  have hB₀_univ : B₀ = Finset.univ := Finset.eq_univ_of_card B₀ (card_of_mem_supportDesign hB₀)
  ext B; rw [Finset.mem_singleton]
  exact ⟨fun hB ↦ Finset.eq_univ_of_card B (card_of_mem_supportDesign hB),
    fun h ↦ h ▸ hB₀_univ ▸ hB₀⟩

end SupportDesign

/-! ### 2. Scalar-Multiple Uniqueness and Codeword-to-Support Counting -/

section ScalarUniqueness

/-- If two nonzero codewords `c₁, c₂ ∈ C` have the same coordinate support and
`(q - 2) * wt(c₁) < (q - 1) * d`, then `c₂ = a • c₁` for some nonzero scalar `a : F`. -/
theorem exists_smul_eq_of_wordSupport_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] {C : LinearCode F ι} {d : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) {c₁ c₂ : ι → F}
    (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hc₁0 : c₁ ≠ 0) (hsupp : wordSupport c₁ = wordSupport c₂)
    (hbound : (Fintype.card F - 2) * hammingNorm c₁ < (Fintype.card F - 1) * d) :
    ∃ a : F, a ≠ 0 ∧ c₂ = a • c₁ := by
  classical
  have hpos : 1 ≤ #(Function.hammingSupport c₁) := by
    rw [Function.card_hammingSupport]
    exact hammingNorm_pos_iff.mpr hc₁0
  have hsupp' : Function.hammingSupport c₂ = Function.hammingSupport c₁ := by
    simpa [wordSupport_eq_hammingSupport] using hsupp.symm
  obtain ⟨a, ha⟩ := C.exists_smul_eq_of_hammingSupport_eq hd hpos
    (by simpa [Function.card_hammingSupport] using hbound) hc₂ hc₁ hsupp'
    (by rw [← hsupp', Function.card_hammingSupport])
  have hc₂0 : c₂ ≠ 0 := by
    intro h0
    apply hc₁0
    rw [← Function.hammingSupport_eq_empty_iff, ← hsupp', h0, Function.hammingSupport_zero]
  have ha0 : a ≠ 0 := fun h0 ↦ hc₂0 (by simpa [h0] using ha)
  exact ⟨a, ha0, ha⟩

/-- Below `(q - 2) * w < (q - 1) * d` (`0 < w`), each support `B ∈ supportDesign C w` arises
from `Fintype.card F - 1` codewords of `C`. -/
theorem natCard_wordSupport_eq {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] {C : LinearCode F ι} {d w : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hw0 : 0 < w) {B : Finset ι}
    (hB : B ∈ supportDesign C w)
    (hbound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d) :
    Nat.card {c : ι → F // c ∈ C ∧ wordSupport c = B} = Fintype.card F - 1 := by
  classical
  obtain ⟨c₀, hc₀C, hc₀wt, rfl⟩ := mem_supportDesign_iff.mp hB
  have hc₀0 : c₀ ≠ 0 := hammingNorm_pos_iff.mp (hc₀wt ▸ hw0)
  let φ : Fˣ → {c : ι → F // c ∈ C ∧ wordSupport c = wordSupport c₀} := fun a ↦
    ⟨a.val • c₀, C.smul_mem a.val hc₀C, by ext i; simp [mem_wordSupport, a.ne_zero]⟩
  have hinj : Function.Injective φ := fun a₁ a₂ h ↦ by
    have hsub : (a₁.val - a₂.val) • c₀ = 0 := by
      rw [sub_smul, sub_eq_zero]; exact congrArg Subtype.val h
    exact (smul_eq_zero.mp hsub).elim (fun ha ↦ Units.ext (sub_eq_zero.mp ha))
      (fun hc ↦ absurd hc hc₀0)
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hcC, hcsupp⟩
    obtain ⟨a, ha0, rfl⟩ := exists_smul_eq_of_wordSupport_eq hd hc₀C hcC hc₀0 hcsupp.symm
      (hc₀wt ▸ hbound)
    exact ⟨Units.mk0 a ha0, rfl⟩
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩).symm).trans
    (@Fintype.card_units F _ _ _)

/-- For `0 < w` with `(q - 2) * w < (q - 1) * d` and `T : Finset ι`, `(q - 1)` times the number
of blocks in `supportDesign C w` disjoint from `T` equals
`(shorten C (T : Set ι)ᶜ).weightDistribution w`. -/
theorem card_sub_one_mul_card_filter_disjoint_supportDesign {F ι : Type*} [Field F]
    [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
    {C : LinearCode F ι} {d w : ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (hw0 : 0 < w)
    (hbound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d) (T : Finset ι) :
    (Fintype.card F - 1) * ((supportDesign C w).filter (Disjoint T ·)).card =
      (shorten C (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution w := by
  rw [supportDesign_eq_supportBlocks]
  exact C.card_mul_card_filter_disjoint_supportBlocks hd hw0 hbound T

end ScalarUniqueness

/-! ### 3. Weight-Distribution Invariance of Shortened and Punctured Codes -/

section ShortenInvariance

/-- Shortening `C` outside `T` reduces `finrank` by `T.card` whenever `T.card < d(C⊥)`. -/
theorem finrank_shorten_compl_eq {F ι : Type*} [Field F] [DecidableEq F] [Fintype ι]
    (C : LinearCode F ι) (T : Finset ι)
    (hT : ∀ y ∈ C.euclideanDual, y ≠ 0 → T.card < hammingNorm y) :
    Module.finrank F (shorten C (T : Set ι)ᶜ) = Module.finrank F C - T.card :=
  Submodule.finrank_shorten_compl_eq C T hT

/-- Puncturing `C.euclideanDual` outside `T` has zero weight distribution in positive degrees
strictly below `d(C⊥) - T.card`. -/
theorem weightDistribution_puncture_compl_eq_zero {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] [DecidableEq ι] (C : LinearCode F ι) {d' r : ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (T : Finset ι)
    (hr0 : 0 < r) (hr : r < d' - T.card) :
    (puncture C.euclideanDual (T : Set ι)ᶜ : Set (↥(T : Set ι)ᶜ → F)).weightDistribution r = 0 :=
  Submodule.weightDistribution_puncture_compl_eq_zero C hd' T hr0 hr

/-- **Assmus–Mattson weight-distribution invariance of shortened codes**: if `t < d(C⊥)` and
the nonzero weights of `C` not exceeding `Fintype.card ι - t` lie in `W` with `W.card ≤ d(C⊥) - t`,
then `(shorten C (T : Set ι)ᶜ).weightDistribution w` is independent of `T` (`T.card = t`). -/
theorem weightDistribution_shorten_compl_eq {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t)
    {T₁ T₂ : Finset ι} (hT₁ : T₁.card = t) (hT₂ : T₂.card = t) (w : ℕ) :
    (shorten C (T₁ : Set ι)ᶜ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution w =
      (shorten C (T₂ : Set ι)ᶜ : Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution w := by
  have hW_cover' : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t →
      hammingNorm c ∈ W.erase 0 := fun c hc hc0 hle ↦
    Finset.mem_erase.mpr ⟨(hammingNorm_pos_iff.mpr hc0).ne', hW_cover c hc hc0 hle⟩
  have hW_card' : (W.erase 0).card ≤ d' - t := by
    rw [Finset.erase_eq_of_notMem fun h0 ↦ Nat.not_lt_zero 0 (hW_pos 0 h0)]
    exact hW_card
  exact (C.weightDistribution_shorten_and_puncture_compl_eq
    hd' ht hW_cover' hW_card' hT₁ hT₂).1 w

/-- Under the Assmus–Mattson hypotheses,
`(puncture C.euclideanDual (T : Set ι)ᶜ).weightDistribution w` is independent of `T`
(`T.card = t`). -/
theorem weightDistribution_puncture_compl_eq {F ι : Type*} [Field F] [Finite F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t)
    {T₁ T₂ : Finset ι} (hT₁ : T₁.card = t) (hT₂ : T₂.card = t) (w : ℕ) :
    (puncture C.euclideanDual (T₁ : Set ι)ᶜ : Set (↥(T₁ : Set ι)ᶜ → F)).weightDistribution w =
      (puncture C.euclideanDual (T₂ : Set ι)ᶜ :
        Set (↥(T₂ : Set ι)ᶜ → F)).weightDistribution w := by
  have hW_cover' : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t →
      hammingNorm c ∈ W.erase 0 := fun c hc hc0 hle ↦
    Finset.mem_erase.mpr ⟨(hammingNorm_pos_iff.mpr hc0).ne', hW_cover c hc hc0 hle⟩
  have hW_card' : (W.erase 0).card ≤ d' - t := by
    rw [Finset.erase_eq_of_notMem fun h0 ↦ Nat.not_lt_zero 0 (hW_pos 0 h0)]
    exact hW_card
  exact (C.weightDistribution_shorten_and_puncture_compl_eq
    hd' ht hW_cover' hW_card' hT₁ hT₂).2 w

end ShortenInvariance

/-! ### 4. Main Assmus–Mattson Theorems and Concrete Witnesses -/

section MainTheorems

/-- **Assmus–Mattson Theorem (primal code)**: let `C` be a linear code over a finite field `F` of
minimum distance at least `d` and dual minimum distance at least `d'`. Suppose `t < d'` and the
nonzero weights of `C` not exceeding `Fintype.card ι - t` lie in `W` with `W.card ≤ d' - t`. Then
for every weight `w` of `C` with `t ≤ w ≤ Fintype.card ι - t` and
`(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`, `supportDesign C w` is a `t`-design. -/
theorem assmusMattson_isTDesign {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) {t d d' w : ℕ} {W : Finset ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t) (hw_lo : t ≤ w) (hw_hi : w ≤ Fintype.card ι - t)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign t (Fintype.card ι) w
      ((supportDesign C w).card * w.choose t / (Fintype.card ι).choose t) := by
  have hW_cover' : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t →
      hammingNorm c ∈ W.erase 0 := fun c hc hc0 hle ↦
    Finset.mem_erase.mpr ⟨(hammingNorm_pos_iff.mpr hc0).ne', hW_cover c hc hc0 hle⟩
  have hW_card' : (W.erase 0).card ≤ d' - t := by
    rw [Finset.erase_eq_of_notMem fun h0 ↦ Nat.not_lt_zero 0 (hW_pos 0 h0)]
    exact hW_card
  rw [supportDesign_eq_supportBlocks]
  exact C.assmus_mattson_of_weight_bound
    hd hd' ht hW_cover' hW_card' hw_lo hw_hi hw_bound hw_ne

/-- Full-weight case of the Assmus–Mattson theorem: if `C` contains a codeword of weight
`Fintype.card ι`, its full-weight support design `{Finset.univ}` is a `t`-design for all
`t ≤ Fintype.card ι`. -/
theorem assmusMattson_isTDesign_card {F ι : Type*} [Semiring F] [Fintype F] [DecidableEq F]
    [Fintype ι] [DecidableEq ι] (C : LinearCode F ι) {t : ℕ} (ht : t ≤ Fintype.card ι)
    (hne : (C : Set (ι → F)).weightDistribution (Fintype.card ι) ≠ 0) :
    (supportDesign C (Fintype.card ι)).IsTDesign t (Fintype.card ι) (Fintype.card ι) 1 := by
  rw [supportDesign_eq_singleton_univ hne]
  have hcard1 : ({Finset.univ} : Finset (Finset ι)).card *
      (Fintype.card ι).choose t / (Fintype.card ι).choose t = 1 := by
    rw [Finset.card_singleton, one_mul, Nat.div_self (Nat.choose_pos ht)]
  rw [← hcard1]
  refine Finset.isTDesign_of_card_filter_subset_eq rfl
    (Finset.singleton_nonempty (Finset.univ : Finset ι)) ht
    (fun β hβ ↦ by rw [Finset.mem_singleton.mp hβ, Finset.card_univ])
    fun _ _ _ _ ↦ by simp only [Finset.filter_singleton, Finset.subset_univ, ↓reduceIte]

/-- **Assmus–Mattson Theorem (dual code)**: under the hypotheses of `assmusMattson_isTDesign`,
for every weight `w'` of `C.euclideanDual` with `t ≤ w'` and
`(Fintype.card F - 2) * w' < (Fintype.card F - 1) * d'`, `supportDesign C.euclideanDual w'` is a
`t`-design. -/
theorem assmusMattson_euclideanDual_isTDesign {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d' w' : ℕ} {W : Finset ℕ}
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → d' ≤ hammingNorm y) (ht : t < d')
    (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t → hammingNorm c ∈ W)
    (hW_card : W.card ≤ d' - t) (hw_lo : t ≤ w')
    (hw_bound : (Fintype.card F - 2) * w' < (Fintype.card F - 1) * d')
    (hw_ne : (C.euclideanDual : Set (ι → F)).weightDistribution w' ≠ 0) :
    (supportDesign C.euclideanDual w').IsTDesign t (Fintype.card ι) w'
      ((supportDesign C.euclideanDual w').card * w'.choose t / (Fintype.card ι).choose t) := by
  have hW_cover' : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - t →
      hammingNorm c ∈ W.erase 0 := fun c hc hc0 hle ↦
    Finset.mem_erase.mpr ⟨(hammingNorm_pos_iff.mpr hc0).ne', hW_cover c hc hc0 hle⟩
  have hW_card' : (W.erase 0).card ≤ d' - t := by
    rw [Finset.erase_eq_of_notMem fun h0 ↦ Nat.not_lt_zero 0 (hW_pos 0 h0)]
    exact hW_card
  rw [supportDesign_eq_supportBlocks]
  exact C.assmus_mattson_euclideanDual_of_weight_bound
    hd' ht hW_cover' hW_card' hw_lo hw_bound hw_ne

/-- **Assmus–Mattson Theorem (primal code via dual weights)**: if `t < d` and the nonzero
weights of `C.euclideanDual` not exceeding `Fintype.card ι - t` lie in `W'` with `W'.card ≤ d - t`,
then for every weight `w` of `C` with `t ≤ w` and
`(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`, `supportDesign C w` is a `t`-design. -/
theorem assmusMattson_isTDesign_of_dual_weights_le {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {t d w : ℕ} {W' : Finset ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x) (ht : t < d) (hW'_pos : ∀ u ∈ W', 0 < u)
    (hW'_cover : ∀ y ∈ C.euclideanDual, y ≠ 0 →
      hammingNorm y ≤ Fintype.card ι - t → hammingNorm y ∈ W')
    (hW'_card : W'.card ≤ d - t) (hw_lo : t ≤ w)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign t (Fintype.card ι) w
      ((supportDesign C w).card * w.choose t / (Fintype.card ι).choose t) := by
  have hdual := assmusMattson_euclideanDual_isTDesign C.euclideanDual
    (d' := d) (w' := w) (W := W')
    (fun x hx hx0 ↦ hd x ((Submodule.euclideanDual_euclideanDual C).symm ▸ hx) hx0)
    ht hW'_pos hW'_cover hW'_card hw_lo hw_bound
    (by simpa [Submodule.euclideanDual_euclideanDual] using hw_ne)
  rw [Submodule.euclideanDual_euclideanDual] at hdual
  exact hdual

/-- **Assmus–Mattson `1`-design corollary**: if `C` has dual minimum distance at least `3` and
at most `2` nonzero weights not exceeding `Fintype.card ι - 1`, then `supportDesign C w` is a
`1`-design for every weight `w` with `1 ≤ w ≤ Fintype.card ι - 1` and
`(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`. -/
theorem assmusMattson_isOneDesign_of_card_weights_le_two {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {d w : ℕ} {W : Finset ℕ}
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → 3 ≤ hammingNorm y) (hW_pos : ∀ u ∈ W, 0 < u)
    (hW_cover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - 1 → hammingNorm c ∈ W)
    (hW_card : W.card ≤ 2) (hw_lo : 1 ≤ w) (hw_hi : w ≤ Fintype.card ι - 1)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign 1 (Fintype.card ι) w
      ((supportDesign C w).card * w / Fintype.card ι) := by
  have h := assmusMattson_isTDesign C (t := 1) (d := d) (d' := 3) (w := w) (W := W)
    hd hd' (by decide) hW_pos hW_cover (by omega) hw_lo hw_hi hw_bound hw_ne
  simpa using h

/-- **Assmus–Mattson `1`-design corollary for two-weight codes**: if `C` has dual minimum distance
at least `3` and every nonzero codeword of weight at most `Fintype.card ι - 1` has weight `w₁` or
`w₂`, then `supportDesign C w` is a `1`-design for every weight `w` with
`1 ≤ w ≤ Fintype.card ι - 1` and `(Fintype.card F - 2) * w < (Fintype.card F - 1) * d`. -/
theorem assmusMattson_isOneDesign_of_subset_pair {F ι : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Fintype ι] [DecidableEq ι] (C : LinearCode F ι)
    {d w₁ w₂ w : ℕ} (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hd : ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x)
    (hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → 3 ≤ hammingNorm y)
    (hcover : ∀ c ∈ C, c ≠ 0 → hammingNorm c ≤ Fintype.card ι - 1 →
      hammingNorm c = w₁ ∨ hammingNorm c = w₂)
    (hw_lo : 1 ≤ w) (hw_hi : w ≤ Fintype.card ι - 1)
    (hw_bound : (Fintype.card F - 2) * w < (Fintype.card F - 1) * d)
    (hw_ne : (C : Set (ι → F)).weightDistribution w ≠ 0) :
    (supportDesign C w).IsTDesign 1 (Fintype.card ι) w
      ((supportDesign C w).card * w / Fintype.card ι) := by
  refine assmusMattson_isOneDesign_of_card_weights_le_two C (W := {w₁, w₂}) hd hd' ?_ ?_
    Finset.card_le_two hw_lo hw_hi hw_bound hw_ne
  · intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hw₁
    · exact (Finset.mem_singleton.mp hu') ▸ hw₂
  · intro c hc hc0 hcle; rcases hcover c hc hc0 hcle with h1 | h2
    · exact Finset.mem_insert.mpr (.inl h1)
    · exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr h2))

/-- Positive `[Nontrivial]` witness: the weight-`2` support design of the binary `[4, 3, 2]_2`
single-parity-check code is a `(4, 2, 1)`-BIBD (`2`-design). -/
theorem isBIBD_supportDesign_singleParityCheckCode_fin_four :
    (supportDesign (singleParityCheckCode (ZMod 2) (Fin 4)) 2).IsBIBD 4 2 1 := by
  let C := singleParityCheckCode (ZMod 2) (Fin 4)
  have hd : ∀ x ∈ C, x ≠ 0 → 2 ≤ hammingNorm x := by
    intro x hx hx0; rw [mem_singleParityCheckCode] at hx; revert x hx hx0; decide
  have hd' : ∀ y ∈ C.euclideanDual, y ≠ 0 → 4 ≤ hammingNorm y := by
    intro y hy hy0; rw [euclideanDual_singleParityCheckCode, mem_repetitionCode] at hy
    obtain ⟨a, rfl⟩ := hy; have ha0 : a ≠ 0 := fun ha ↦ hy0 (by simp [ha])
    rw [hammingNorm_const, ite_eq_right (fun ha ↦ absurd ha ha0), Fintype.card_fin]
  have hne : (C : Set (Fin 4 → ZMod 2)).weightDistribution 2 ≠ 0 := by
    refine (Set.weightDistribution_ne_zero_iff (Set.toFinite _)).mpr ⟨![1, 1, 0, 0], ?_, ?_⟩
    · change ![1, 1, 0, 0] ∈ singleParityCheckCode (ZMod 2) (Fin 4)
      rw [mem_singleParityCheckCode]; decide
    · decide
  have hdes := assmusMattson_isTDesign C (t := 2) (d := 2) (d' := 4) (w := 2) (W := {2})
    hd hd' (by decide) (by simp)
    (fun c hc hc0 hcle ↦ by
      have h2 := hd c hc hc0; rw [Fintype.card_fin] at hcle
      exact Finset.mem_singleton.mpr (by omega))
    (by simp) (by decide) (by rw [Fintype.card_fin]) (by simp) hne
  have hc2 : Nat.choose 2 2 = 1 := by decide
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hcard : (supportDesign C 2).card = 6 := by
    have hmul := hdes.card_mul_choose_eq; rw [Fintype.card_fin, hc2, hc4] at hmul
    have hle : (supportDesign C 2).card ≤ 6 :=
      (Finset.card_le_card fun B hB ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ B, card_of_mem_supportDesign hB⟩).trans (by decide)
    have hpos : 0 < (supportDesign C 2).card :=
      Finset.card_pos.mpr (supportDesign_nonempty_iff.mpr hne)
    have hdiv : 6 ∣ (supportDesign C 2).card := ⟨(supportDesign C 2).card * 1 / 6, by omega⟩
    exact le_antisymm hle (Nat.le_of_dvd hpos hdiv)
  rw [Finset.isBIBD_def]; simpa [C, hcard, hc2, hc4] using hdes

/-- Positive `[Nontrivial]` witness: the weight-`3` support design of the ternary `[4, 2, 3]_3`
tetracode is a `1`-`(4, 3, 3)`-design. -/
theorem isTDesign_supportDesign_tetracode :
    (supportDesign tetracode 3).IsTDesign 1 4 3 3 := by
  have hd : ∀ x ∈ tetracode, x ≠ 0 → 3 ≤ hammingNorm x := fun x hx hx0 ↦
    (hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hx hx0).ge
  have hd' : ∀ y ∈ tetracode.euclideanDual, y ≠ 0 → 3 ≤ hammingNorm y := by
    rw [euclideanDual_tetracode]; exact hd
  have hne : (tetracode : Set (Fin 4 → ZMod 3)).weightDistribution 3 ≠ 0 := by
    rw [weightDistribution_tetracode]; decide
  have hdes := assmusMattson_isOneDesign_of_subset_pair tetracode (d := 3) (w₁ := 3) (w₂ := 3)
    (w := 3) (by decide) (by decide) hd hd'
    (fun c hc hc0 _ ↦ .inl (hammingNorm_eq_three_of_mem_tetracode_of_ne_zero hc hc0))
    (by decide) (by rw [Fintype.card_fin]) (by simp) hne
  have hc1 : Nat.choose 4 1 = 4 := by decide
  have hc3 : Nat.choose 3 1 = 3 := by decide
  have hcard : (supportDesign tetracode 3).card = 4 := by
    have hle : (supportDesign tetracode 3).card ≤ 4 :=
      (Finset.card_le_card fun B hB ↦ Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ B, card_of_mem_supportDesign hB⟩).trans (by decide)
    have hmul := hdes.card_mul_choose_eq; rw [Fintype.card_fin, hc1, hc3] at hmul
    have hpos : 0 < (supportDesign tetracode 3).card :=
      Finset.card_pos.mpr (supportDesign_nonempty_iff.mpr hne)
    have hdiv : 4 ∣ (supportDesign tetracode 3).card * 3 :=
      ⟨(supportDesign tetracode 3).card * 3 / 4, by omega⟩
    have hdiv' : 4 ∣ (supportDesign tetracode 3).card :=
      (by decide : Nat.Coprime 4 3).dvd_of_dvd_mul_right hdiv
    exact le_antisymm hle (Nat.le_of_dvd hpos hdiv')
  simpa [hcard] using hdes

/-- Sharpness witness: for the `[4, 2, 2]_2` code spanned by `![1, 1, 0, 0]` and
`![0, 0, 1, 1]` (`d = 2, d' = 2`), the unique nonzero weight `≤ 4 - 2` is `w = 2`
(`W.card = 1 > d' - 2 = 0`), and its weight-`2` support design `{{0, 1}, {2, 3}}` fails to form
a `2`-design. -/
theorem not_isTDesign_supportDesign_sharpness :
    ∃ (C : LinearCode (ZMod 2) (Fin 4)),
      (∀ x ∈ C, x ≠ 0 → 2 ≤ hammingNorm x) ∧
      (∀ y ∈ C.euclideanDual, y ≠ 0 → 2 ≤ hammingNorm y) ∧
      ∀ l : ℕ, ¬ (supportDesign C 2).IsTDesign 2 4 2 l := by
  let C : LinearCode (ZMod 2) (Fin 4) :=
    Submodule.span (ZMod 2) {![1, 1, 0, 0], ![0, 0, 1, 1]}
  refine ⟨C, ?_, ?_, fun l hl ↦ ?_⟩
  · intro x hx hx0; rw [Submodule.mem_span_pair] at hx; obtain ⟨a, b, rfl⟩ := hx
    revert a b hx0; decide
  · intro y hy hy0; rw [Submodule.mem_euclideanDual] at hy
    have hy' : ∀ x ∈ ({![1, 1, 0, 0], ![0, 0, 1, 1]} : Set (Fin 4 → ZMod 2)), x ⬝ᵥ y = 0 :=
      fun x hx ↦ hy x (Submodule.subset_span hx)
    clear hy; revert y hy' hy0; decide
  · have hmem : ({0, 1} : Finset (Fin 4)) ∈ supportDesign C 2 :=
      mem_supportDesign_iff.mpr ⟨![1, 1, 0, 0],
        Submodule.subset_span (Set.mem_insert _ _), by decide, by decide⟩
    have h01 := hl.card_filter_subset_eq (T := {0, 1}) (by decide)
    have h02 := hl.card_filter_subset_eq (T := {0, 2}) (by decide)
    have hpos : 0 < ((supportDesign C 2).filter ({0, 1} ⊆ ·)).card :=
      Finset.card_pos.mpr ⟨{0, 1}, Finset.mem_filter.mpr ⟨hmem, Finset.Subset.rfl⟩⟩
    have h0 : ((supportDesign C 2).filter ({0, 2} ⊆ ·)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro B hB hsub; obtain ⟨c, hcC, hcwt, rfl⟩ := mem_supportDesign_iff.mp hB
      rw [Submodule.mem_span_pair] at hcC; obtain ⟨a, b, rfl⟩ := hcC
      clear hB h01 h02 hpos hl; revert a b hcwt hsub; decide
    omega

end MainTheorems

end TauCeti.LinearCode
