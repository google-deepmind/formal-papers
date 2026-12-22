module

public import PaperLib.InformationTheory.Coding.SeparableCode.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $(w, \delta)$-Cover-Free Codes and Minimum-Distance Constructions

This module develops the combinatorial theory of $(w, \delta)$-cover-free codes on canonical
Hamming spaces `ι → α`, following J. N. Staddon, D. R. Stinson, and R. Wei, "Combinatorial
properties of frameproof and traceability codes", *IEEE Transactions on Information Theory*
47(3):1042–1049 (2001):

1. **Coordinate agreement sets**: defines `PaperLib.Set.coordAgreement` and
   `PaperLib.Finset.coordAgreement` recording the coordinates `i : ι` where a codeword `c` agrees
   with at least one member of a coalition `P`, proves set/finset coercion compatibility, relates
   singleton agreement cardinality to `hammingDist`, and proves the union-bound inequality
   `PaperLib.Finset.card_coordAgreement_le_sum`.
2. **$(w, \delta)$-Cover-free codes**: defines `PaperLib.Set.IsCoverFreeCode` and
   `PaperLib.Finset.IsCoverFreeCode` requiring every `w`-coalition `P ⊆ C` and every outside
   codeword `z ∈ C \ P` to agree on strictly fewer than `(1 - δ) * Fintype.card ι` coordinates,
   with `Finset` and `powersetCard` characterizations, base cases, subcode monotonicity, and
   threshold antitonicity.
3. **Coalition monotonicity, frameproof equivalence, and $w = 1$ minimum-distance threshold**:
   shows that for `1 ≤ w < C.card`, testing coalitions of size `w` is equivalent to testing all
   coalitions of size `1 ≤ |P| ≤ w` (`PaperLib.Finset.isCoverFreeCode_iff_card_le`), establishes
   the exact equivalence `PaperLib.Finset.IsCoverFreeCode C w 0 ↔ PaperLib.Set.IsFrameproofCode C w`
   (`PaperLib.Finset.isCoverFreeCode_zero_iff_isFrameproofCode`), and proves the sharp `w = 1`
   characterization `PaperLib.Finset.IsCoverFreeCode C 1 δ ↔ δ < d(C) / |ι|` together with boundary
   failure at `δ = d(C) / |ι|`.
4. **Minimum-distance sufficiency and weight-one codes**: proves the Staddon–Stinson–Wei
   minimum-distance theorem showing that `|ι| * (1 - 1 / w^2) < d(C)` implies
   `PaperLib.Set.IsCoverFreeCode C w (1 - 1 / w)`
   (`PaperLib.Set.isCoverFreeCode_of_hammingMinDist_gt`), proves that the constant-weight-one code
   `{x : ι → α | hammingNorm x = 1}` is `(w, 0)`-cover-free for every `w : ℕ`
   (`PaperLib.Set.isCoverFreeCode_hammingNorm_eq_one`), and provides concrete positive and negative
   witnesses on `Fin 4 → Fin 3` and `Fin 3 → Fin 2` under standard Lean axioms.

## Main definitions

* `PaperLib.Set.coordAgreement`, `PaperLib.Finset.coordAgreement`: set- and finset-level coordinate
  agreement loci of a word with respect to a coalition.
* `PaperLib.Set.IsCoverFreeCode`, `PaperLib.Finset.IsCoverFreeCode`: $(w, \delta)$-cover-free code
  predicates on `Set (ι → α)` and `Finset (ι → α)`.

## Main results

* `PaperLib.Set.coordAgreement_def`, `PaperLib.Set.mem_coordAgreement_iff`,
  `PaperLib.Set.mem_coordAgreement_iff_coordDescendant`, `PaperLib.Set.coordAgreement_empty`,
  `PaperLib.Set.coordAgreement_singleton`, `PaperLib.Set.coordAgreement_union`,
  `PaperLib.Set.coordAgreement_mono`, `PaperLib.Set.coordAgreement_biUnion`: algebraic API for
  set-level coordinate agreement.
* `PaperLib.Finset.coordAgreement_def`, `PaperLib.Finset.mem_coordAgreement_iff`,
  `PaperLib.Finset.coe_coordAgreement`, `PaperLib.Finset.coordAgreement_empty`,
  `PaperLib.Finset.coordAgreement_singleton_card`, `PaperLib.Finset.coordAgreement_union`,
  `PaperLib.Finset.coordAgreement_mono`, `PaperLib.Finset.card_coordAgreement_le_sum`: algebraic
  API and Hamming-distance union bound for finset-level coordinate agreement.
* `PaperLib.Set.isCoverFreeCode_def`, `PaperLib.Set.isCoverFreeCode_iff`,
  `PaperLib.Finset.isCoverFreeCode_def`, `PaperLib.Finset.isCoverFreeCode_coe`,
  `PaperLib.Finset.isCoverFreeCode_iff`, `PaperLib.Finset.isCoverFreeCode_iff_powersetCard`:
  equivalent formulations of $(w, \delta)$-cover-free codes.
* `PaperLib.Set.isCoverFreeCode_empty`, `PaperLib.Set.isCoverFreeCode_singleton`,
  `PaperLib.Set.IsCoverFreeCode.mono_set`, `PaperLib.Set.IsCoverFreeCode.anti_threshold`,
  `PaperLib.Finset.isCoverFreeCode_empty`, `PaperLib.Finset.isCoverFreeCode_singleton`,
  `PaperLib.Finset.IsCoverFreeCode.mono_set`, `PaperLib.Finset.IsCoverFreeCode.anti_threshold`,
  `PaperLib.Finset.isCoverFreeCode_iff_card_le`, `PaperLib.Finset.IsCoverFreeCode.anti_coalition`:
  structural properties and coalition-size monotonicity.
* `PaperLib.Finset.isCoverFreeCode_zero_iff_isFrameproofCode`,
  `PaperLib.Finset.isCoverFreeCode_one_iff_lt_hammingMinDist_div`,
  `PaperLib.Finset.not_isCoverFreeCode_one_hammingMinDist_div`: specialization at `δ = 0` to
  frameproof codes and exact `w = 1` relative minimum-distance threshold.
* `PaperLib.Set.isCoverFreeCode_of_hammingMinDist_gt`,
  `PaperLib.Finset.isCoverFreeCode_of_hammingMinDist_gt`,
  `PaperLib.Set.isCoverFreeCode_hammingNorm_eq_one`,
  `PaperLib.Set.isFrameproofCode_hammingNorm_eq_one`,
  `PaperLib.Finset.isCoverFreeCode_two_half_ternary_repetition`,
  `PaperLib.Finset.isCoverFreeCode_two_zero_binary_weight_one`,
  `PaperLib.Finset.not_isCoverFreeCode_two_one_third_binary_weight_one`,
  `PaperLib.Finset.not_isCoverFreeCode_two_zero_binary_triple`: Staddon–Stinson–Wei
  minimum-distance construction, weight-one codes, and sharpness witnesses.

## References

* D. R. Stinson and R. Wei, *Combinatorial Properties and Constructions of Traceability Schemes
  and Frameproof Codes*, SIAM J. Discrete Math. 11 (1998), 41–53,
  DOI `10.1137/s0895480196304246`.
* J. N. Staddon, D. R. Stinson, and R. Wei, *Combinatorial properties of frameproof and
  traceability codes*, IEEE Trans. Inform. Theory 47 (2001), no. 3, 1042–1049.
* M. Fernandez, J. Livieratos, and S. Martín, *Frameproof codes, separable codes and $B_2$ codes:
  Bounds and constructions*, Cryptogr. Commun. (2023), DOI `10.1007/s12095-023-00682-y`.
* Mwawi M. Nyirenda, Siaw-Lynn Ng, Keith M. Martin, *A Combinatorial Model of Interference in
  Frequency Hopping Schemes*, arXiv:1508.02570 (2015) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Coordinate agreement sets -/

namespace PaperLib.Set

section CoordAgreement

variable {ι α : Type*}

/-- The *coordinate agreement set* `PaperLib.Set.coordAgreement c P` of a word `c : ι → α` with
respect to a coalition `P : Set (ι → α)` is the set of coordinates `i : ι` where `c i` appears in
the `i`-th coordinate descendant set `PaperLib.Set.coordDescendant P i`. -/
def coordAgreement (c : ι → α) (P : Set (ι → α)) : Set ι :=
  {i : ι | c i ∈ coordDescendant P i}

/-- Definitional equality unfolding `PaperLib.Set.coordAgreement`. -/
theorem coordAgreement_def (c : ι → α) (P : Set (ι → α)) :
    coordAgreement c P = {i : ι | c i ∈ coordDescendant P i} := by
  rfl

/-- Characterization of membership in `PaperLib.Set.coordAgreement c P` via
`PaperLib.Set.coordDescendant`. -/
theorem mem_coordAgreement_iff_coordDescendant {c : ι → α} {P : Set (ι → α)} {i : ι} :
    i ∈ coordAgreement c P ↔ c i ∈ coordDescendant P i :=
  Iff.rfl

/-- A coordinate `i` belongs to `PaperLib.Set.coordAgreement c P` if and only if `c i = y i` for
some word `y ∈ P`. -/
@[grind =]
theorem mem_coordAgreement_iff {c : ι → α} {P : Set (ι → α)} {i : ι} :
    i ∈ coordAgreement c P ↔ ∃ y ∈ P, c i = y i := by
  simp only [coordAgreement_def, Set.mem_ofPred_eq, mem_coordDescendant_iff, eq_comm]

/-- Agreement with the empty coalition is empty. -/
@[simp]
theorem coordAgreement_empty (c : ι → α) : coordAgreement c (∅ : Set (ι → α)) = ∅ := by
  ext i
  simp [mem_coordAgreement_iff]

/-- Agreement of `c` with a singleton coalition `{y}` is `{i : ι | c i = y i}`. -/
@[simp]
theorem coordAgreement_singleton (c y : ι → α) :
    coordAgreement c ({y} : Set (ι → α)) = {i : ι | c i = y i} := by
  ext i
  simp [mem_coordAgreement_iff]

/-- Coordinate agreement distributes over binary coalition unions. -/
theorem coordAgreement_union (c : ι → α) (P₁ P₂ : Set (ι → α)) :
    coordAgreement c (P₁ ∪ P₂) = coordAgreement c P₁ ∪ coordAgreement c P₂ := by
  ext i
  simp [mem_coordAgreement_iff, or_and_right, exists_or]

/-- Coordinate agreement is monotone with respect to coalition inclusion. -/
theorem coordAgreement_mono {c : ι → α} {P₁ P₂ : Set (ι → α)} (h : P₁ ⊆ P₂) :
    coordAgreement c P₁ ⊆ coordAgreement c P₂ := by
  intro i hi
  rcases mem_coordAgreement_iff.mp hi with ⟨y, hy, hcy⟩
  exact mem_coordAgreement_iff.mpr ⟨y, h hy, hcy⟩

/-- Coordinate agreement distributes over bounded indexed coalition unions. -/
theorem coordAgreement_biUnion {κ : Type*} (c : ι → α) (S : Set κ) (P : κ → Set (ι → α)) :
    coordAgreement c (⋃ k ∈ S, P k) = ⋃ k ∈ S, coordAgreement c (P k) := by
  ext i
  simp only [mem_coordAgreement_iff, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨y, ⟨k, hk, hyP⟩, hcy⟩
    exact ⟨k, hk, y, hyP, hcy⟩
  · rintro ⟨k, hk, y, hyP, hcy⟩
    exact ⟨y, ⟨k, hk, hyP⟩, hcy⟩

end CoordAgreement

end PaperLib.Set

namespace PaperLib.Finset

section CoordAgreement

variable {ι α : Type*}

/-- Finite *coordinate agreement set* `PaperLib.Finset.coordAgreement c P` of a word `c : ι → α`
with a finite coalition `P : Finset (ι → α)` over a finite index type `ι`. -/
def coordAgreement [Fintype ι] [DecidableEq α] (c : ι → α) (P : Finset (ι → α)) : Finset ι :=
  Finset.univ.filter fun i ↦ ∃ y ∈ P, c i = y i

/-- Definitional equality unfolding `PaperLib.Finset.coordAgreement`. -/
theorem coordAgreement_def [Fintype ι] [DecidableEq α] (c : ι → α) (P : Finset (ι → α)) :
    coordAgreement c P = Finset.univ.filter fun i ↦ ∃ y ∈ P, c i = y i := by
  rfl

/-- A coordinate `i` belongs to `PaperLib.Finset.coordAgreement c P` if and only if `c i = y i` for
some `y ∈ P`. -/
@[grind =]
theorem mem_coordAgreement_iff [Fintype ι] [DecidableEq α]
    {c : ι → α} {P : Finset (ι → α)} {i : ι} :
    i ∈ coordAgreement c P ↔ ∃ y ∈ P, c i = y i := by
  simp [coordAgreement_def]

/-- Coercing `PaperLib.Finset.coordAgreement c P` to `Set ι` recovers
`PaperLib.Set.coordAgreement c ↑P`. -/
@[simp, norm_cast]
theorem coe_coordAgreement [Fintype ι] [DecidableEq α] (c : ι → α) (P : Finset (ι → α)) :
    (coordAgreement c P : Set ι) = PaperLib.Set.coordAgreement c (P : Set (ι → α)) := by
  ext i
  simp [mem_coordAgreement_iff, PaperLib.Set.mem_coordAgreement_iff]

/-- Finite coordinate agreement with the empty coalition is empty. -/
@[simp]
theorem coordAgreement_empty [Fintype ι] [DecidableEq α] (c : ι → α) :
    coordAgreement c (∅ : Finset (ι → α)) = ∅ := by
  ext i
  simp [mem_coordAgreement_iff]

/-- The number of coordinates where `c` agrees with `{y}` equals
`Fintype.card ι - hammingDist c y`. -/
theorem coordAgreement_singleton_card [Fintype ι] [DecidableEq α] (c y : ι → α) :
    (coordAgreement c {y}).card = Fintype.card ι - hammingDist c y := by
  have hfilter : coordAgreement c {y} = Finset.univ.filter fun i : ι ↦ c i = y i := by
    ext i
    simp [mem_coordAgreement_iff]
  have hsum :
      (Finset.univ.filter fun i : ι ↦ c i = y i).card +
        (Finset.univ.filter fun i : ι ↦ c i ≠ y i).card = Fintype.card ι := by
    simpa using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
        (fun i : ι ↦ c i = y i))
  rw [hfilter, hammingDist]
  omega

/-- Finite coordinate agreement distributes over binary coalition unions. -/
theorem coordAgreement_union [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (c : ι → α) (P₁ P₂ : Finset (ι → α)) :
    coordAgreement c (P₁ ∪ P₂) = coordAgreement c P₁ ∪ coordAgreement c P₂ := by
  ext i
  simp [mem_coordAgreement_iff, or_and_right, exists_or]

/-- Finite coordinate agreement is monotone with respect to coalition inclusion. -/
theorem coordAgreement_mono [Fintype ι] [DecidableEq α]
    {c : ι → α} {P₁ P₂ : Finset (ι → α)} (h : P₁ ⊆ P₂) :
    coordAgreement c P₁ ⊆ coordAgreement c P₂ := by
  intro i hi
  rcases mem_coordAgreement_iff.mp hi with ⟨y, hy, hcy⟩
  exact mem_coordAgreement_iff.mpr ⟨y, h hy, hcy⟩

/-- Union bound on coordinate agreement: the number of coordinates on which `c` agrees with a
finite coalition `P` is at most `∑ y ∈ P, (Fintype.card ι - hammingDist c y)`. -/
theorem card_coordAgreement_le_sum [Fintype ι] [DecidableEq α]
    (c : ι → α) (P : Finset (ι → α)) :
    (coordAgreement c P).card ≤ ∑ y ∈ P, (Fintype.card ι - hammingDist c y) := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hbi : coordAgreement c P = P.biUnion fun y ↦ coordAgreement c {y} := by
    ext i
    simp [mem_coordAgreement_iff]
  calc
    (coordAgreement c P).card = (P.biUnion fun y ↦ coordAgreement c {y}).card := by rw [hbi]
    _ ≤ ∑ y ∈ P, (coordAgreement c {y}).card := Finset.card_biUnion_le
    _ = ∑ y ∈ P, (Fintype.card ι - hammingDist c y) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      exact coordAgreement_singleton_card c y

end CoordAgreement

end PaperLib.Finset

/-! ### 2. $(w, \delta)$-Cover-free codes -/

namespace PaperLib.Set

section CoverFreeCode

variable {ι α : Type*}

/-- A code `C : Set (ι → α)` over a finite coordinate set `ι` is a *$(w, \delta)$-cover-free code*
if for every finite `w`-element coalition `P ⊆ C` and every outside codeword `z ∈ C \ P`, the
number of coordinates at which `z` agrees with some member of `P` is strictly less than
`(1 - δ) * Fintype.card ι`. -/
def IsCoverFreeCode [Fintype ι] (C : Set (ι → α)) (w : ℕ) (δ : ℝ) : Prop :=
  ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → P.ncard = w →
    ∀ ⦃z : ι → α⦄, z ∈ C → z ∉ P →
      ((coordAgreement z P).ncard : ℝ) < (1 - δ) * Fintype.card ι

/-- Definitional equality unfolding `PaperLib.Set.IsCoverFreeCode`. -/
theorem isCoverFreeCode_def [Fintype ι] (C : Set (ι → α)) (w : ℕ) (δ : ℝ) :
    IsCoverFreeCode C w δ =
      (∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → P.ncard = w →
        ∀ ⦃z : ι → α⦄, z ∈ C → z ∉ P →
          ((coordAgreement z P).ncard : ℝ) < (1 - δ) * Fintype.card ι) := by
  rfl

/-- Logical characterization of `PaperLib.Set.IsCoverFreeCode`. -/
@[grind =]
theorem isCoverFreeCode_iff [Fintype ι] {C : Set (ι → α)} {w : ℕ} {δ : ℝ} :
    IsCoverFreeCode C w δ ↔
      ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → P.ncard = w →
        ∀ ⦃z : ι → α⦄, z ∈ C → z ∉ P →
          ((coordAgreement z P).ncard : ℝ) < (1 - δ) * Fintype.card ι :=
  Iff.rfl

/-- The empty code is $(w, \delta)$-cover-free for all `w` and `δ`. -/
@[simp]
theorem isCoverFreeCode_empty [Fintype ι] (w : ℕ) (δ : ℝ) :
    IsCoverFreeCode (∅ : Set (ι → α)) w δ := by
  rw [isCoverFreeCode_iff]
  intro _ _ _ _ _ hz
  exact False.elim hz

/-- Every singleton code `{c}` is $(w, \delta)$-cover-free whenever `1 ≤ w`. -/
theorem isCoverFreeCode_singleton [Fintype ι] (c : ι → α) {w : ℕ} (hw : 1 ≤ w) (δ : ℝ) :
    IsCoverFreeCode ({c} : Set (ι → α)) w δ := by
  rw [isCoverFreeCode_iff]
  intro P hP _ hcard z hz hzP
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : P.ncard ≠ 0)
  have hxc : x = c := Set.mem_singleton_iff.mp (hP hx)
  have hzc : z = c := Set.mem_singleton_iff.mp hz
  exact (hzP (hzc.trans hxc.symm ▸ hx)).elim

/-- Any subcode of a $(w, \delta)$-cover-free code is $(w, \delta)$-cover-free. -/
theorem IsCoverFreeCode.mono_set [Fintype ι] {C₁ C₂ : Set (ι → α)} {w : ℕ} {δ : ℝ}
    (hC₂ : IsCoverFreeCode C₂ w δ) (h : C₁ ⊆ C₂) : IsCoverFreeCode C₁ w δ := by
  rw [isCoverFreeCode_iff] at hC₂ ⊢
  exact fun _ hP hfin hcard _ hz hzP ↦ hC₂ (hP.trans h) hfin hcard (h hz) hzP

/-- Decreasing the threshold parameter preserves the cover-free property: if `δ₁ ≤ δ₂`, every
$(w, \delta₂)$-cover-free code is $(w, \delta₁)$-cover-free. -/
theorem IsCoverFreeCode.anti_threshold [Fintype ι] {C : Set (ι → α)} {w : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (hC : IsCoverFreeCode C w δ₂) : IsCoverFreeCode C w δ₁ := by
  rw [isCoverFreeCode_iff] at hC ⊢
  intro P hP hfin hcard z hz hzP
  refine (hC hP hfin hcard hz hzP).trans_le ?_
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

end CoverFreeCode

end PaperLib.Set

namespace PaperLib.Finset

section CoverFreeCode

variable {ι α : Type*}

/-- A finite code `C : Finset (ι → α)` is a *$(w, \delta)$-cover-free code* if its underlying set
of codewords `(C : Set (ι → α))` is $(w, \delta)$-cover-free. -/
def IsCoverFreeCode [Fintype ι] (C : Finset (ι → α)) (w : ℕ) (δ : ℝ) : Prop :=
  PaperLib.Set.IsCoverFreeCode (C : Set (ι → α)) w δ

/-- Definitional equality unfolding `PaperLib.Finset.IsCoverFreeCode`. -/
theorem isCoverFreeCode_def [Fintype ι] (C : Finset (ι → α)) (w : ℕ) (δ : ℝ) :
    IsCoverFreeCode C w δ = PaperLib.Set.IsCoverFreeCode (C : Set (ι → α)) w δ := by
  rfl

/-- Coercion equivalence between `PaperLib.Set.IsCoverFreeCode` and
`PaperLib.Finset.IsCoverFreeCode`. -/
@[simp]
theorem isCoverFreeCode_coe [Fintype ι] {C : Finset (ι → α)} {w : ℕ} {δ : ℝ} :
    PaperLib.Set.IsCoverFreeCode (C : Set (ι → α)) w δ ↔ IsCoverFreeCode C w δ :=
  Iff.rfl

/-- Characterization of `PaperLib.Finset.IsCoverFreeCode` via `Finset` coalitions of cardinality
`w`. -/
theorem isCoverFreeCode_iff [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} {w : ℕ} {δ : ℝ} :
    IsCoverFreeCode C w δ ↔
      ∀ P ⊆ C, P.card = w → ∀ z ∈ C, z ∉ P →
        ((coordAgreement z P).card : ℝ) < (1 - δ) * Fintype.card ι := by
  rw [isCoverFreeCode_def, PaperLib.Set.isCoverFreeCode_iff]
  refine ⟨fun hC P hPC hcard z hzC hzP ↦ ?_, fun hC P hPC hfin hcard z hzC hzP ↦ ?_⟩
  · have h := hC (Finset.coe_subset.mpr hPC) P.finite_toSet
      (by simpa using hcard) hzC (by simpa using hzP)
    rwa [← coe_coordAgreement, Set.ncard_coe_finset] at h
  · let P₀ : Finset (ι → α) := hfin.toFinset
    have hP₀ : (P₀ : Set (ι → α)) = P := hfin.coe_toFinset
    have hP₀C : P₀ ⊆ C := Finset.coe_subset.mp (hP₀.symm ▸ hPC)
    have hP₀card : P₀.card = w := by rw [← Set.ncard_coe_finset, hP₀, hcard]
    have hzP₀ : z ∉ P₀ := fun hz ↦ hzP (hP₀ ▸ hz)
    have h := hC P₀ hP₀C hP₀card z hzC hzP₀
    rwa [← hP₀, ← coe_coordAgreement, Set.ncard_coe_finset]

/-- Characterization of `PaperLib.Finset.IsCoverFreeCode` quantifying over `C.powersetCard w` and
`C \ P`. -/
theorem isCoverFreeCode_iff_powersetCard [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} {w : ℕ} {δ : ℝ} :
    IsCoverFreeCode C w δ ↔
      ∀ P ∈ C.powersetCard w, ∀ z ∈ C \ P,
        ((coordAgreement z P).card : ℝ) < (1 - δ) * Fintype.card ι := by
  rw [isCoverFreeCode_iff]
  simp only [Finset.mem_powersetCard, Finset.mem_sdiff, and_imp]

/-- The empty `Finset` code is $(w, \delta)$-cover-free for all `w` and `δ`. -/
@[simp]
theorem isCoverFreeCode_empty [Fintype ι] (w : ℕ) (δ : ℝ) :
    IsCoverFreeCode (∅ : Finset (ι → α)) w δ := by
  rw [isCoverFreeCode_def, Finset.coe_empty]
  exact PaperLib.Set.isCoverFreeCode_empty w δ

/-- Every singleton `Finset` code `{c}` is $(w, \delta)$-cover-free whenever `1 ≤ w`. -/
theorem isCoverFreeCode_singleton [Fintype ι] (c : ι → α) {w : ℕ} (hw : 1 ≤ w) (δ : ℝ) :
    IsCoverFreeCode ({c} : Finset (ι → α)) w δ := by
  rw [isCoverFreeCode_def, Finset.coe_singleton]
  exact PaperLib.Set.isCoverFreeCode_singleton c hw δ

/-- Any finite subcode of a $(w, \delta)$-cover-free code is $(w, \delta)$-cover-free. -/
theorem IsCoverFreeCode.mono_set [Fintype ι] {C₁ C₂ : Finset (ι → α)} {w : ℕ} {δ : ℝ}
    (hC₂ : IsCoverFreeCode C₂ w δ) (h : C₁ ⊆ C₂) : IsCoverFreeCode C₁ w δ :=
  PaperLib.Set.IsCoverFreeCode.mono_set hC₂ (Finset.coe_subset.mpr h)

/-- Decreasing the threshold preserves `PaperLib.Finset.IsCoverFreeCode`. -/
theorem IsCoverFreeCode.anti_threshold [Fintype ι] {C : Finset (ι → α)} {w : ℕ} {δ₁ δ₂ : ℝ}
    (hδ : δ₁ ≤ δ₂) (hC : IsCoverFreeCode C w δ₂) : IsCoverFreeCode C w δ₁ :=
  PaperLib.Set.IsCoverFreeCode.anti_threshold hδ hC

/-! ### 3. Coalition monotonicity, frameproof equivalence, and $w = 1$ threshold -/

/-- When `1 ≤ w` and `w < C.card`, a finite code `C` is $(w, \delta)$-cover-free if and only if
the agreement bound holds for all nonempty coalitions `P ⊆ C` of size at most `w`. -/
theorem isCoverFreeCode_iff_card_le [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} {w : ℕ} {δ : ℝ} (hw : 1 ≤ w) (hcard : w < C.card) :
    IsCoverFreeCode C w δ ↔
      ∀ P ⊆ C, 1 ≤ P.card → P.card ≤ w → ∀ z ∈ C, z ∉ P →
        ((coordAgreement z P).card : ℝ) < (1 - δ) * Fintype.card ι := by
  rw [isCoverFreeCode_iff]
  refine ⟨fun hC P hPC _ hPle z hzC hzP ↦ ?_, fun hC P hPC hPw z hzC hzP ↦ ?_⟩
  · have hsub : P ⊆ C.erase z := Finset.subset_erase.mpr ⟨hPC, hzP⟩
    have herase : w ≤ (C.erase z).card := by
      rw [Finset.card_erase_of_mem hzC]
      omega
    obtain ⟨P', hPP', hP'erase, hP'card⟩ := Finset.exists_subsuperset_card_eq hsub hPle herase
    have hP'C : P' ⊆ C := hP'erase.trans (Finset.erase_subset z C)
    have hzP' : z ∉ P' := fun hz ↦ Finset.notMem_erase z C (hP'erase hz)
    have hmono : (coordAgreement z P).card ≤ (coordAgreement z P').card :=
      Finset.card_le_card (coordAgreement_mono hPP')
    exact (Nat.cast_le.mpr hmono).trans_lt (hC P' hP'C hP'card z hzC hzP')
  · exact hC P hPC (hPw ▸ hw) (hPw ▸ le_rfl) z hzC hzP

/-- Coalition-size monotonicity: if `1 ≤ w₁ ≤ w₂` and `w₂ < C.card`, every $(w₂, \delta)$-cover-free
code `C` is also $(w₁, \delta)$-cover-free. -/
theorem IsCoverFreeCode.anti_coalition [Fintype ι] {C : Finset (ι → α)} {w₁ w₂ : ℕ} {δ : ℝ}
    (hw₁ : 1 ≤ w₁) (hw : w₁ ≤ w₂) (hcard : w₂ < C.card) (hC : IsCoverFreeCode C w₂ δ) :
    IsCoverFreeCode C w₁ δ := by
  classical
  rw [isCoverFreeCode_iff_card_le hw₁ (lt_of_le_of_lt hw hcard)]
  rw [isCoverFreeCode_iff_card_le (hw₁.trans hw) hcard] at hC
  exact fun P hPC h1 hle z hzC hzP ↦ hC P hPC h1 (hle.trans hw) z hzC hzP

/-- For `1 ≤ w < C.card`, a finite code `C` is $(w, 0)$-cover-free if and only if it is a
$w$-frameproof code. -/
theorem isCoverFreeCode_zero_iff_isFrameproofCode [Fintype ι]
    {C : Finset (ι → α)} {w : ℕ} (hw : 1 ≤ w) (hcard : w < C.card) :
    IsCoverFreeCode C w 0 ↔ PaperLib.Set.IsFrameproofCode (C : Set (ι → α)) w := by
  classical
  rw [isCoverFreeCode_iff_card_le hw hcard, PaperLib.Set.isFrameproofCode_iff_finset]
  refine ⟨fun hC P hPC h1 hle z hzC hzP ↦ ?_, fun hC P hPC h1 hle z hzC hzP ↦ ?_⟩
  · have hlt : ((coordAgreement z P).card : ℝ) < (1 - 0) * Fintype.card ι :=
      hC P (Finset.coe_subset.mp hPC) h1 hle z hzC hzP
    rw [sub_zero, one_mul, Nat.cast_lt] at hlt
    by_contra! hall
    have huniv : coordAgreement z P = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun i ↦ mem_coordAgreement_iff.mpr (hall i)
    rw [huniv, Finset.card_univ] at hlt
    exact lt_irrefl _ hlt
  · obtain ⟨i, hi⟩ := hC P (Finset.coe_subset.mp hPC) h1 hle z hzC hzP
    have hi' : i ∉ coordAgreement z P := by
      rw [mem_coordAgreement_iff]
      rintro ⟨y, hy, hzy⟩
      exact hi y hy hzy
    have hlt : (coordAgreement z P).card < Fintype.card ι := by
      rw [← Finset.card_univ]
      exact Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.subset_univ _, fun heq ↦ hi' (heq ▸ Finset.mem_univ i)⟩)
    simpa only [sub_zero, one_mul, Nat.cast_lt] using hlt

/-- Exact `w = 1` characterization: a finite code `C` with `2 ≤ C.card` is $(1, \delta)$-cover-free
if and only if `δ` is strictly less than the relative minimum Hamming distance
`((C : Set (ι → α)).hammingMinDist : ℝ) / Fintype.card ι`. -/
theorem isCoverFreeCode_one_iff_lt_hammingMinDist_div [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} {δ : ℝ} (hC : 2 ≤ C.card) :
    IsCoverFreeCode C 1 δ ↔
      δ < ((C : Set (ι → α)).hammingMinDist : ℝ) / Fintype.card ι := by
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp (by omega : 1 < C.card)
  have hnt : (C : Set (ι → α)).Nontrivial := ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy₀
  have hι : Nonempty ι := ⟨i₀⟩
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hpair : ∀ z y : ι → α,
      (((coordAgreement z {y}).card : ℝ) < (1 - δ) * Fintype.card ι) ↔
        δ < (hammingDist z y : ℝ) / Fintype.card ι := by
    intro z y
    rw [coordAgreement_singleton_card, Nat.cast_sub hammingDist_le_card_fintype, lt_div_iff₀ hn]
    constructor <;> intro h <;> linarith
  rw [isCoverFreeCode_iff]
  refine ⟨fun h ↦ ?_, fun hδ P hPC hPcard z hzC hzP ↦ ?_⟩
  · obtain ⟨z, hzC, y, hyC, hzy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
    have hyP : ({y} : Finset (ι → α)) ⊆ C := Finset.singleton_subset_iff.mpr hyC
    have hznot : z ∉ ({y} : Finset (ι → α)) := Finset.notMem_singleton.mpr hzy
    have hlt := (hpair z y).mp (h {y} hyP (Finset.card_singleton y) z hzC hznot)
    rwa [hdist] at hlt
  · obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hPcard
    have hyC : y ∈ C := Finset.singleton_subset_iff.mp hPC
    have hzy : z ≠ y := Finset.notMem_singleton.mp hzP
    have hle : (C : Set (ι → α)).hammingMinDist ≤ hammingDist z y :=
      Set.hammingMinDist_le hzC hyC hzy
    exact (hpair z y).mpr
      (hδ.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr hle) hn.le))

/-- Sharpness of the `w = 1` threshold: no finite code `C` with `2 ≤ C.card` is
$(1, d(C) / |ι|)$-cover-free. -/
theorem not_isCoverFreeCode_one_hammingMinDist_div [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} (hC : 2 ≤ C.card) :
    ¬ IsCoverFreeCode C 1 (((C : Set (ι → α)).hammingMinDist : ℝ) / Fintype.card ι) := by
  rw [isCoverFreeCode_one_iff_lt_hammingMinDist_div hC]
  exact lt_irrefl _

end CoverFreeCode

end PaperLib.Finset

/-! ### 4. Staddon–Stinson–Wei minimum-distance theorem, weight-one codes, and witnesses -/

namespace PaperLib.Set

section MinimumDistanceAndWeightOne

variable {ι α : Type*}

/-- Staddon–Stinson–Wei minimum-distance criterion: if `1 ≤ w` and a code `C : Set (ι → α)`
satisfies `(Fintype.card ι : ℝ) * (1 - 1 / (w : ℝ) ^ 2) < C.hammingMinDist`, then `C` is a
`(w, 1 - 1 / w)`-cover-free code. -/
theorem isCoverFreeCode_of_hammingMinDist_gt [Fintype ι] [DecidableEq α]
    {C : Set (ι → α)} {w : ℕ} (hw : 1 ≤ w)
    (hd : (Fintype.card ι : ℝ) * (1 - 1 / (w : ℝ) ^ 2) < (C.hammingMinDist : ℝ)) :
    IsCoverFreeCode C w (1 - 1 / (w : ℝ)) := by
  rw [isCoverFreeCode_iff]
  intro P hPC hfin hcard z hzC hzP
  let P₀ : Finset (ι → α) := hfin.toFinset
  have hP₀ : (P₀ : Set (ι → α)) = P := hfin.coe_toFinset
  have hP₀card : P₀.card = w := by rw [← Set.ncard_coe_finset, hP₀, hcard]
  have hP₀ne : P₀.Nonempty := Finset.card_pos.mp (by omega)
  have hagree : (coordAgreement z P).ncard = (PaperLib.Finset.coordAgreement z P₀).card := by
    rw [← hP₀, ← PaperLib.Finset.coe_coordAgreement, Set.ncard_coe_finset]
  have hsum_le :
      ((coordAgreement z P).ncard : ℝ) ≤
        ∑ y ∈ P₀, ((Fintype.card ι - hammingDist z y : ℕ) : ℝ) := by
    rw [hagree]
    exact_mod_cast PaperLib.Finset.card_coordAgreement_le_sum z P₀
  have hterm_lt :
      ∀ y ∈ P₀,
        ((Fintype.card ι - hammingDist z y : ℕ) : ℝ) < (Fintype.card ι : ℝ) / (w : ℝ) ^ 2 := by
    intro y hy₀
    have hyP : y ∈ P := hfin.mem_toFinset.mp hy₀
    have hzy : z ≠ y := fun h ↦ hzP (h ▸ hyP)
    have hd_le : (C.hammingMinDist : ℝ) ≤ (hammingDist z y : ℝ) :=
      Nat.cast_le.mpr (Set.hammingMinDist_le hzC (hPC hyP) hzy)
    rw [Nat.cast_sub hammingDist_le_card_fintype]
    have hsub :
        (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) * (1 - 1 / (w : ℝ) ^ 2) =
          (Fintype.card ι : ℝ) / (w : ℝ) ^ 2 := by
      ring
    linarith
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    ((coordAgreement z P).ncard : ℝ)
      ≤ ∑ y ∈ P₀, ((Fintype.card ι - hammingDist z y : ℕ) : ℝ) := hsum_le
    _ < ∑ _y ∈ P₀, (Fintype.card ι : ℝ) / (w : ℝ) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hP₀ne hterm_lt
    _ = (P₀.card : ℝ) * ((Fintype.card ι : ℝ) / (w : ℝ) ^ 2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ = (w : ℝ) * ((Fintype.card ι : ℝ) / (w : ℝ) ^ 2) := by rw [hP₀card]
    _ = (1 - (1 - 1 / (w : ℝ))) * Fintype.card ι := by
      field_simp [hw0]
      ring

private lemma exists_unique_coord_of_hammingNorm_eq_one [Fintype ι] [Zero α] [DecidableEq α]
    {z : ι → α} (hz : hammingNorm z = 1) :
    ∃ i₀ : ι, z i₀ ≠ 0 ∧ ∀ j : ι, z j ≠ 0 ↔ j = i₀ := by
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hz
  have hmem : ∀ j : ι, z j ≠ 0 ↔ j = i₀ := by
    intro j
    have hj := Finset.ext_iff.mp hi₀ j
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using hj
  exact ⟨i₀, (hmem i₀).mpr rfl, hmem⟩

/-- The constant-weight-one code `{x : ι → α | hammingNorm x = 1}` is $(w, 0)$-cover-free for
every coalition size `w : ℕ`. -/
theorem isCoverFreeCode_hammingNorm_eq_one [Fintype ι] [Zero α] [DecidableEq α] (w : ℕ) :
    IsCoverFreeCode {x : ι → α | hammingNorm x = 1} w 0 := by
  let _ : DecidableEq ι := Classical.decEq ι
  rw [isCoverFreeCode_iff]
  intro P hPC _ _ z hzC hzP
  obtain ⟨i₀, hzi₀, hzsupp⟩ := exists_unique_coord_of_hammingNorm_eq_one hzC
  have hi₀_notMem : i₀ ∉ coordAgreement z P := by
    rw [mem_coordAgreement_iff]
    rintro ⟨y, hyP, hzy⟩
    obtain ⟨i₁, -, hysupp⟩ := exists_unique_coord_of_hammingNorm_eq_one (hPC hyP)
    have hi₀₁ : i₀ = i₁ := (hysupp i₀).mp (hzy ▸ hzi₀)
    have hyz : y = z := by
      funext j
      by_cases hj : j = i₀
      · subst hj
        exact hzy.symm
      · have hzj : z j = 0 := not_not.mp (mt (hzsupp j).mp hj)
        have hyj : y j = 0 := not_not.mp (mt (hysupp j).mp (hi₀₁ ▸ hj))
        exact hyj.trans hzj.symm
    exact hzP (hyz ▸ hyP)
  have hsub : coordAgreement z P ⊆ (Finset.univ.erase i₀ : Set ι) := by
    intro j hj
    exact Finset.mem_coe.mpr
      (Finset.mem_erase.mpr ⟨fun hji ↦ hi₀_notMem (hji ▸ hj), Finset.mem_univ j⟩)
  have hle : (coordAgreement z P).ncard ≤ (Finset.univ.erase i₀).card := by
    simpa only [Set.ncard_coe_finset] using
      Set.ncard_le_ncard hsub (Finset.univ.erase i₀).finite_toSet
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  have hlt : (coordAgreement z P).ncard < Fintype.card ι := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ] at hle
    omega
  simpa only [sub_zero, one_mul, Nat.cast_lt] using hlt

/-- The constant-weight-one code `{x : ι → α | hammingNorm x = 1}` is $w$-frameproof for every
`w : ℕ`. -/
theorem isFrameproofCode_hammingNorm_eq_one [Fintype ι] [Zero α] [DecidableEq α] (w : ℕ) :
    IsFrameproofCode {x : ι → α | hammingNorm x = 1} w := by
  rw [isFrameproofCode_iff]
  intro P hPC hfin _ _ z hzC hzP
  have hlt := isCoverFreeCode_iff.mp (isCoverFreeCode_hammingNorm_eq_one (ι := ι) (α := α) P.ncard)
    hPC hfin rfl hzC hzP
  rw [sub_zero, one_mul, Nat.cast_lt] at hlt
  by_contra! hall
  have huniv : coordAgreement z P = Set.univ :=
    Set.eq_univ_of_forall fun i ↦ mem_coordAgreement_iff_coordDescendant.mpr (hall i)
  rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card] at hlt
  exact lt_irrefl _ hlt

end MinimumDistanceAndWeightOne

end PaperLib.Set

namespace PaperLib.Finset

section MinimumDistanceAndWitnesses

/-- Finite-code formulation of the Staddon–Stinson–Wei minimum-distance criterion: if `1 ≤ w` and
`(Fintype.card ι : ℝ) * (1 - 1 / (w : ℝ) ^ 2) < ((C : Set (ι → α)).hammingMinDist : ℝ)`, then
`C` is `(w, 1 - 1 / w)`-cover-free. -/
theorem isCoverFreeCode_of_hammingMinDist_gt {ι α : Type*} [Fintype ι] [DecidableEq α]
    {C : Finset (ι → α)} {w : ℕ} (hw : 1 ≤ w)
    (hd :
      (Fintype.card ι : ℝ) * (1 - 1 / (w : ℝ) ^ 2) <
        ((C : Set (ι → α)).hammingMinDist : ℝ)) :
    IsCoverFreeCode C w (1 - 1 / (w : ℝ)) :=
  PaperLib.Set.isCoverFreeCode_of_hammingMinDist_gt hw hd

/-- Positive witness for the Staddon–Stinson–Wei minimum-distance criterion at `w = 2`: the
ternary length-`4` repetition code `{![0, 0, 0, 0], ![1, 1, 1, 1], ![2, 2, 2, 2]}` of size `3`
has minimum distance `4 > 4 * (1 - 1 / 2 ^ 2)` and is `(2, 1 / 2)`-cover-free. -/
theorem isCoverFreeCode_two_half_ternary_repetition :
    IsCoverFreeCode
      ({(![0, 0, 0, 0] : Fin 4 → Fin 3), ![1, 1, 1, 1], ![2, 2, 2, 2]} :
        Finset (Fin 4 → Fin 3)) 2 (1 / 2) := by
  let C : Finset (Fin 4 → Fin 3) := {![0, 0, 0, 0], ![1, 1, 1, 1], ![2, 2, 2, 2]}
  have hnt : (C : Set (Fin 4 → Fin 3)).Nontrivial :=
    ⟨![0, 0, 0, 0], by simp [C], ![1, 1, 1, 1], by simp [C], by decide⟩
  have hd4 : 4 ≤ (C : Set (Fin 4 → Fin 3)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    simp only [C, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact (hxy rfl).elim | decide
  have hd_gt :
      (Fintype.card (Fin 4) : ℝ) * (1 - 1 / (2 : ℝ) ^ 2) <
        ((C : Set (Fin 4 → Fin 3)).hammingMinDist : ℝ) := by
    have hd_real : (4 : ℝ) ≤ ((C : Set (Fin 4 → Fin 3)).hammingMinDist : ℝ) :=
      Nat.cast_le.mpr hd4
    rw [Fintype.card_fin]
    linarith
  have hcfc := isCoverFreeCode_of_hammingMinDist_gt (C := C) (w := 2) (by omega) hd_gt
  convert hcfc using 1
  norm_num

/-- Positive weight-one witness: the `3`-codeword binary weight-one code
`{![1, 0, 0], ![0, 1, 0], ![0, 0, 1]} ⊆ Fin 3 → Fin 2` is `(2, 0)`-cover-free. -/
theorem isCoverFreeCode_two_zero_binary_weight_one :
    IsCoverFreeCode
      ({(![1, 0, 0] : Fin 3 → Fin 2), ![0, 1, 0], ![0, 0, 1]} :
        Finset (Fin 3 → Fin 2)) 2 0 := by
  let C : Finset (Fin 3 → Fin 2) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
  have hsub : (C : Set (Fin 3 → Fin 2)) ⊆ {x : Fin 3 → Fin 2 | hammingNorm x = 1} := by
    have hdec : ∀ x ∈ C, hammingNorm x = 1 := by decide
    intro x hx
    exact hdec x hx
  exact (PaperLib.Set.isCoverFreeCode_hammingNorm_eq_one 2).mono_set hsub

/-- Threshold sharpness for the binary weight-one code on `Fin 3 → Fin 2`:
`{![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}` is `(2, 0)`-cover-free yet fails to be
`(2, 1 / 3)`-cover-free, since `![1, 0, 0]` agrees with `{![0, 1, 0], ![0, 0, 1]}` on two of the
three coordinates. -/
theorem not_isCoverFreeCode_two_one_third_binary_weight_one :
    ¬ IsCoverFreeCode
      ({(![1, 0, 0] : Fin 3 → Fin 2), ![0, 1, 0], ![0, 0, 1]} :
        Finset (Fin 3 → Fin 2)) 2 (1 / 3) := by
  let C : Finset (Fin 3 → Fin 2) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1]}
  let P : Finset (Fin 3 → Fin 2) := {![0, 1, 0], ![0, 0, 1]}
  let z : Fin 3 → Fin 2 := ![1, 0, 0]
  rw [isCoverFreeCode_iff]
  intro hC
  have hPC : P ⊆ C := by decide
  have hPcard : P.card = 2 := by decide
  have hzC : z ∈ C := by decide
  have hzP : z ∉ P := by decide
  have hagree : (coordAgreement z P).card = 2 := by decide
  have hlt := hC P hPC hPcard z hzC hzP
  rw [hagree, Fintype.card_fin] at hlt
  linarith

/-- Negative witness on `Fin 3 → Fin 2`: the `3`-codeword binary code
`{![0, 0, 0], ![0, 0, 1], ![0, 1, 0]}` is not `(2, 0)`-cover-free, because the coalition
`{![0, 0, 1], ![0, 1, 0]}` agrees with `![0, 0, 0]` on all three coordinates. -/
theorem not_isCoverFreeCode_two_zero_binary_triple :
    ¬ IsCoverFreeCode
      ({(![0, 0, 0] : Fin 3 → Fin 2), ![0, 0, 1], ![0, 1, 0]} :
        Finset (Fin 3 → Fin 2)) 2 0 := by
  let C : Finset (Fin 3 → Fin 2) := {![0, 0, 0], ![0, 0, 1], ![0, 1, 0]}
  let P : Finset (Fin 3 → Fin 2) := {![0, 0, 1], ![0, 1, 0]}
  let z : Fin 3 → Fin 2 := ![0, 0, 0]
  rw [isCoverFreeCode_iff]
  intro hC
  have hPC : P ⊆ C := by decide
  have hPcard : P.card = 2 := by decide
  have hzC : z ∈ C := by decide
  have hzP : z ∉ P := by decide
  have hagree : (coordAgreement z P).card = 3 := by decide
  have hlt := hC P hPC hPcard z hzC hzP
  rw [hagree, Fintype.card_fin] at hlt
  linarith

end MinimumDistanceAndWitnesses

end PaperLib.Finset
