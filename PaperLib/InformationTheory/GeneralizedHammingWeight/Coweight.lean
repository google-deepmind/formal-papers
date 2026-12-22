module

public import PaperLib.InformationTheory.GeneralizedHammingWeight.WeiDuality

import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Generalized Coweights, Threshold Profiles, and Scaled Dual Duality

This module develops the coordinate cosupport $\mathrm{Cosupp}(\mathcal{D})$ of a linear subcode
$\mathcal{D}$, the generalized coweight hierarchy $M_1(\mathcal{C}) > M_2(\mathcal{C}) > \dots >
M_k(\mathcal{C})$ of a linear code $\mathcal{C}$ over an arbitrary field, the coweight threshold
function $E_{\mathcal{C}}(e) = \max_{|T| = e} \dim_F(\mathcal{C}_{\iota \setminus T})$, scaled
Euclidean duals $\mathcal{C}^{\perp, v}$, Wei-type duality for coweight sets, one-step codimension
interlacing, and extremal coweight characterizations.

## Main declarations

* `InformationTheory.wordCosupport`, `InformationTheory.wordCoweight`,
  `InformationTheory.subcodeCosupport`, `InformationTheory.subcodeCosupport_def`,
  `InformationTheory.mem_subcodeCosupport`: word cosupport and coweight together with the
  coordinate cosupport $\mathrm{Cosupp}(\mathcal{D}) = \{i \in \iota \mid \forall c \in
  \mathcal{D},\ c_i = 0\}$ of a linear code $\mathcal{D}$.
* `InformationTheory.generalizedCoweight`, `InformationTheory.generalizedCoweight_def`,
  `InformationTheory.generalizedHammingWeight_add_generalizedCoweight`,
  `InformationTheory.generalizedCoweight_strictAntiOn`: the $s$-th generalized coweight
  $M_s(\mathcal{C})$, its complementarity $d_s(\mathcal{C}) + M_s(\mathcal{C}) = |\iota|$, and
  strict antitonicity.
* `InformationTheory.coweightFinset`, `InformationTheory.coweightSet`,
  `InformationTheory.coweightThreshold`,
  `InformationTheory.le_coweightThreshold_iff_le_generalizedCoweight`,
  `InformationTheory.coweightThreshold_eq_card_filter`,
  `InformationTheory.coweightThreshold_sub_succ`: the coweight profile
  $\{M_1(\mathcal{C}), \dots, M_k(\mathcal{C})\}$ and its threshold counting function.
* `InformationTheory.scaledDual`, `InformationTheory.coweightThreshold_sub_scaledDual`,
  `InformationTheory.coweightFinset_scaledDual`, `InformationTheory.coweightFinset_euclideanDual`:
  scaled Euclidean duals and Wei-type duality for generalized coweight profiles.
* `InformationTheory.generalizedCoweight_interlace`,
  `InformationTheory.generalizedCoweight_finrank_eq_zero_of_one_mem`,
  `InformationTheory.generalizedCoweight_finrank_sub_one_eq_one`: codimension-one interlacing and
  extremal coweight formulas for codes containing the all-ones word.

## References

* Eliseo Sarmiento-Rosales, José Alberto Guzmán-Vega, Juan Carlos Jiménez-Cervantes,
  *Generalized Hamming Weights of AJ-Gorenstein One-Point Codes*, arXiv:2608.29508 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open TauCeti

namespace InformationTheory

/-! ### Coordinate cosupport of words and linear subcodes -/

section SubcodeCosupport

variable {R F ι : Type*}

/-- Coordinate cosupport $\mathrm{cosupp}(c) = \{i \in \iota \mid c_i = 0\}$ of a word
$c : \iota \to R$. -/
def wordCosupport [Zero R] (c : ι → R) : Set ι :=
  {i : ι | c i = 0}

/-- Defining equation for `wordCosupport`. -/
theorem wordCosupport_def [Zero R] (c : ι → R) :
    wordCosupport c = {i : ι | c i = 0} := by
  rfl

/-- Coordinate `i` belongs to `wordCosupport c` iff `c i = 0`. -/
@[simp, grind =]
theorem mem_wordCosupport [Zero R] {c : ι → R} {i : ι} :
    i ∈ wordCosupport c ↔ c i = 0 := by
  rfl

/-- `wordCosupport c` is the complement of `Function.support c`. -/
theorem wordCosupport_eq_compl_support [Zero R] (c : ι → R) :
    wordCosupport c = (Function.support c)ᶜ := by
  ext i; simp

/-- The coweight $\mathrm{cowt}(c) = |\mathrm{cosupp}(c)|$ of a word $c : \iota \to R$. -/
noncomputable def wordCoweight [Zero R] (c : ι → R) : ℕ :=
  (wordCosupport c).ncard

/-- Defining equation for `wordCoweight`. -/
theorem wordCoweight_def [Zero R] (c : ι → R) :
    wordCoweight c = (wordCosupport c).ncard := by
  rfl

/-- Complementarity $|\mathrm{supp}(c)| + \mathrm{cowt}(c) = \mathrm{Nat.card}\, \iota$ for any
word $c : \iota \to R$ on a finite index type. -/
theorem ncard_support_add_wordCoweight [Zero R] [Finite ι] (c : ι → R) :
    (Function.support c).ncard + wordCoweight c = Nat.card ι := by
  rw [wordCoweight_def, wordCosupport_eq_compl_support]
  exact Set.ncard_add_ncard_compl _

/-- Coordinate cosupport $\mathrm{Cosupp}(D) = \{i \in \iota \mid \forall c \in D,\ c_i = 0\}$ of a
linear code $D \le (\iota \to R)$. -/
def subcodeCosupport [Semiring R] (D : LinearCode R ι) : Set ι :=
  {i : ι | ∀ c ∈ D, c i = 0}

/-- Defining equation for `subcodeCosupport`. -/
theorem subcodeCosupport_def [Semiring R] (D : LinearCode R ι) :
    subcodeCosupport D = {i : ι | ∀ c ∈ D, c i = 0} := by
  rfl

/-- Coordinate `i` belongs to `subcodeCosupport D` iff every codeword in `D` vanishes at `i`. -/
@[simp, grind =]
theorem mem_subcodeCosupport [Semiring R] {D : LinearCode R ι} {i : ι} :
    i ∈ subcodeCosupport D ↔ ∀ c ∈ D, c i = 0 := by
  rfl

/-- The cosupport of a subcode is the intersection of the word cosupports of its codewords. -/
theorem subcodeCosupport_eq_biInter [Semiring R] (D : LinearCode R ι) :
    subcodeCosupport D = ⋂ c ∈ D, wordCosupport c := by
  ext i
  simp

/-- The cosupport of a subcode is the complement of its coordinate support. -/
theorem subcodeCosupport_eq_compl_subcodeSupport [Semiring R] (D : LinearCode R ι) :
    subcodeCosupport D = (subcodeSupport D)ᶜ := by
  ext i
  simp

/-- The coordinate support of a subcode is the complement of its cosupport. -/
theorem subcodeSupport_eq_compl_subcodeCosupport [Semiring R] (D : LinearCode R ι) :
    subcodeSupport D = (subcodeCosupport D)ᶜ := by
  ext i
  simp

/-- The cardinalities of the support and cosupport of a subcode sum to `Nat.card ι`. -/
theorem ncard_subcodeSupport_add_ncard_subcodeCosupport [Semiring R] [Finite ι]
    (D : LinearCode R ι) :
    (subcodeSupport D).ncard + (subcodeCosupport D).ncard = Nat.card ι := by
  rw [subcodeCosupport_eq_compl_subcodeSupport]
  exact Set.ncard_add_ncard_compl _

/-- The zero subcode has full coordinate cosupport. -/
@[simp, grind =]
theorem subcodeCosupport_bot [Semiring R] :
    subcodeCosupport (⊥ : LinearCode R ι) = Set.univ := by
  ext i
  simp

/-- Over a nontrivial semiring, the full word space has empty coordinate cosupport. -/
@[simp, grind =]
theorem subcodeCosupport_top [Semiring R] [Nontrivial R] :
    subcodeCosupport (⊤ : LinearCode R ι) = ∅ := by
  ext i
  simp only [mem_subcodeCosupport, Submodule.mem_top, forall_true_left, Set.mem_empty_iff_false,
    iff_false, not_forall]
  classical
  exact ⟨Pi.single i 1, by simp⟩

/-- Coordinate cosupport is antitone with respect to subcode inclusion. -/
theorem subcodeCosupport_anti [Semiring R] {C D : LinearCode R ι} (hCD : C ≤ D) :
    subcodeCosupport D ⊆ subcodeCosupport C :=
  fun _ hi c hc ↦ hi c (hCD hc)

/-- The cosupport of a sum of two linear codes is the intersection of their cosupports. -/
@[simp, grind =]
theorem subcodeCosupport_sup [Semiring R] (C D : LinearCode R ι) :
    subcodeCosupport (C ⊔ D) = subcodeCosupport C ∩ subcodeCosupport D := by
  ext i
  simp only [mem_subcodeCosupport, Set.mem_inter_iff]
  constructor
  · intro h
    exact ⟨fun c hc ↦ h c (Submodule.mem_sup_left hc),
      fun d hd ↦ h d (Submodule.mem_sup_right hd)⟩
  · rintro ⟨hC, hD⟩ x hx
    rcases Submodule.mem_sup.mp hx with ⟨c, hc, d, hd, rfl⟩
    simp [hC c hc, hD d hd]

/-- `S ⊆ subcodeCosupport D` holds iff every codeword of `D` vanishes on `S`. -/
theorem subset_subcodeCosupport_iff [Semiring R] {D : LinearCode R ι} {S : Set ι} :
    S ⊆ subcodeCosupport D ↔ ∀ c ∈ D, ∀ i ∈ S, c i = 0 :=
  ⟨fun h c hc _ hiS ↦ h hiS c hc, fun h _ hiS c hc ↦ h c hc _ hiS⟩

/-- If `D ≤ C` vanishes on `S`, then `finrank F D ≤ finrank F (shorten C Sᶜ)`. -/
theorem finrank_le_finrank_shorten_compl_of_subset_subcodeCosupport [Field F] [Finite ι]
    {C D : LinearCode F ι} {S : Set ι} (hDC : D ≤ C) (hcosupp : S ⊆ subcodeCosupport D) :
    Module.finrank F D ≤ Module.finrank F (shorten C Sᶜ) := by
  refine finrank_le_finrank_shorten_of_subcodeSupport_subset hDC ?_
  rw [subcodeSupport_eq_compl_subcodeCosupport]
  exact Set.compl_subset_compl.mpr hcosupp

/-- If `r ≤ Module.finrank F (shorten C Sᶜ)`, then `C` contains an `r`-dimensional subcode `D`
vanishing everywhere on `S`. -/
theorem exists_subcode_finrank_eq_and_subset_subcodeCosupport [Field F] [Finite ι]
    (C : LinearCode F ι) {S : Set ι} {r : ℕ} (hr : r ≤ Module.finrank F (shorten C Sᶜ)) :
    ∃ D : LinearCode F ι, D ≤ C ∧ Module.finrank F D = r ∧ S ⊆ subcodeCosupport D := by
  obtain ⟨D, hDC, hdim, hsupp⟩ := exists_subcode_finrank_eq_and_subcodeSupport_subset C hr
  refine ⟨D, hDC, hdim, ?_⟩
  rw [subcodeSupport_eq_compl_subcodeCosupport] at hsupp
  exact Set.compl_subset_compl.mp hsupp

end SubcodeCosupport

/-! ### Generalized coweights, coweight sets, and threshold profiles -/

section GeneralizedCoweight

variable {F ι : Type*} [Field F]

/-- The $s$-th generalized coweight $M_s(C)$ of a linear code $C \le (\iota \to F)$, defined as
the maximum cosupport cardinality over all $s$-dimensional subcodes $D \le C$. -/
noncomputable def generalizedCoweight (C : LinearCode F ι) (s : ℕ) : ℕ :=
  sSup {w : ℕ | ∃ D : LinearCode F ι,
    D ≤ C ∧ Module.finrank F D = s ∧ (subcodeCosupport D).ncard = w}

/-- Defining equation for `generalizedCoweight`. -/
theorem generalizedCoweight_def (C : LinearCode F ι) (s : ℕ) :
    generalizedCoweight C s =
      sSup {w : ℕ | ∃ D : LinearCode F ι,
        D ≤ C ∧ Module.finrank F D = s ∧ (subcodeCosupport D).ncard = w} := by
  rfl

private lemma bddAbove_cosupport_ncard [Finite ι] (C : LinearCode F ι) (s : ℕ) :
    BddAbove {w : ℕ | ∃ D : LinearCode F ι,
      D ≤ C ∧ Module.finrank F D = s ∧ (subcodeCosupport D).ncard = w} := by
  let _ := Fintype.ofFinite ι
  refine ⟨Fintype.card ι, ?_⟩
  rintro w ⟨D, _, _, rfl⟩
  simpa using Set.ncard_le_ncard (Set.subset_univ (subcodeCosupport D))

/-- The 0-th generalized coweight of any linear code equals `Fintype.card ι`. -/
@[simp, grind =]
theorem generalizedCoweight_zero [Fintype ι] (C : LinearCode F ι) :
    generalizedCoweight C 0 = Fintype.card ι := by
  rw [generalizedCoweight_def]
  refine le_antisymm (csSup_le ⟨Fintype.card ι, ⊥, bot_le, by simp, by simp⟩ ?_)
    (le_csSup (bddAbove_cosupport_ncard C 0) ⟨⊥, bot_le, by simp, by simp⟩)
  rintro w ⟨D, _, _, rfl⟩
  simpa using Set.ncard_le_ncard (Set.subset_univ (subcodeCosupport D))

/-- Every `s`-dimensional subcode `D ≤ C` lower-bounds `generalizedCoweight C s` by its cosupport
size. -/
theorem ncard_subcodeCosupport_le_generalizedCoweight [Finite ι] {C D : LinearCode F ι} {s : ℕ}
    (hDC : D ≤ C) (hdim : Module.finrank F D = s) :
    (subcodeCosupport D).ncard ≤ generalizedCoweight C s := by
  rw [generalizedCoweight_def]
  exact le_csSup (bddAbove_cosupport_ncard C s) ⟨D, hDC, hdim, rfl⟩

/-- When `s ≤ Module.finrank F C`, some `s`-dimensional subcode `D ≤ C` attains
`generalizedCoweight C s`. -/
theorem exists_subcode_ncard_subcodeCosupport_eq [Finite ι] (C : LinearCode F ι) {s : ℕ}
    (hs : s ≤ Module.finrank F C) :
    ∃ D : LinearCode F ι,
      D ≤ C ∧ Module.finrank F D = s ∧
        (subcodeCosupport D).ncard = generalizedCoweight C s := by
  rw [generalizedCoweight_def]
  obtain ⟨D₀, hD₀C, hdim₀⟩ := exists_subcode_finrank_eq C hs
  exact Nat.sSup_mem
    (s := {w : ℕ | ∃ D : LinearCode F ι,
      D ≤ C ∧ Module.finrank F D = s ∧ (subcodeCosupport D).ncard = w})
    ⟨(subcodeCosupport D₀).ncard, D₀, hD₀C, hdim₀, rfl⟩
    (bddAbove_cosupport_ncard C s)

/-- Upper-bound characterization of `generalizedCoweight C s`. -/
theorem generalizedCoweight_le_iff [Finite ι] {C : LinearCode F ι} {s m : ℕ} :
    generalizedCoweight C s ≤ m ↔
      ∀ D : LinearCode F ι, D ≤ C → Module.finrank F D = s → (subcodeCosupport D).ncard ≤ m := by
  refine ⟨fun hm D hDC hdim ↦ (ncard_subcodeCosupport_le_generalizedCoweight hDC hdim).trans hm,
    fun h ↦ ?_⟩
  rw [generalizedCoweight_def]
  by_cases hne : {w : ℕ | ∃ D : LinearCode F ι,
      D ≤ C ∧ Module.finrank F D = s ∧ (subcodeCosupport D).ncard = w}.Nonempty
  · exact csSup_le hne fun w ⟨D, hDC, hdim, hw⟩ ↦ hw ▸ h D hDC hdim
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- Complementarity of generalized Hamming weights and generalized coweights:
$d_s(C) + M_s(C) = |\iota|$ for every $s \le \mathrm{finrank}_F(C)$. -/
theorem generalizedHammingWeight_add_generalizedCoweight [Fintype ι] (C : LinearCode F ι)
    {s : ℕ} (hs : s ≤ Module.finrank F C) :
    generalizedHammingWeight C s + generalizedCoweight C s = Fintype.card ι := by
  obtain ⟨D₁, hD₁C, hdim₁, hsupp₁⟩ := exists_subcode_ncard_subcodeSupport_eq C hs
  obtain ⟨D₂, hD₂C, hdim₂, hcosupp₂⟩ := exists_subcode_ncard_subcodeCosupport_eq C hs
  have hsum₁ := ncard_subcodeSupport_add_ncard_subcodeCosupport D₁
  have hsum₂ := ncard_subcodeSupport_add_ncard_subcodeCosupport D₂
  rw [Nat.card_eq_fintype_card] at hsum₁ hsum₂
  have hle₁ := ncard_subcodeCosupport_le_generalizedCoweight hD₁C hdim₁
  have hle₂ := generalizedHammingWeight_le_ncard_subcodeSupport hD₂C hdim₂
  omega

/-- Subtracted form $M_s(C) = |\iota| - d_s(C)$ for $s \le \mathrm{finrank}_F(C)$. -/
theorem generalizedCoweight_eq_card_sub_generalizedHammingWeight [Fintype ι] (C : LinearCode F ι)
    {s : ℕ} (hs : s ≤ Module.finrank F C) :
    generalizedCoweight C s = Fintype.card ι - generalizedHammingWeight C s := by
  have h := generalizedHammingWeight_add_generalizedCoweight C hs
  omega

/-- One-step strict decrease of generalized coweights: $M_{s+1}(C) + 1 \le M_s(C)$ whenever
$s + 1 \le \mathrm{finrank}_F(C)$. -/
theorem generalizedCoweight_succ_add_one_le [Finite ι] (C : LinearCode F ι) {s : ℕ}
    (hs : s + 1 ≤ Module.finrank F C) :
    generalizedCoweight C (s + 1) + 1 ≤ generalizedCoweight C s := by
  let _ := Fintype.ofFinite ι
  have hlt := generalizedHammingWeight_lt_succ C hs
  have hcard := generalizedHammingWeight_le_card C hs
  have h1 := generalizedHammingWeight_add_generalizedCoweight C
    (by omega : s ≤ Module.finrank F C)
  have h2 := generalizedHammingWeight_add_generalizedCoweight C hs
  omega

/-- Strict antitonicity of `generalizedCoweight C` across $1 \le s < t \le \mathrm{finrank}_F(C)$:
$M_t(C) < M_s(C)$. -/
theorem generalizedCoweight_strictAntiOn [Finite ι] (C : LinearCode F ι) {s t : ℕ}
    (hs1 : 1 ≤ s) (hst : s < t) (ht : t ≤ Module.finrank F C) :
    generalizedCoweight C t < generalizedCoweight C s := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hstep := generalizedCoweight_succ_add_one_le C ht
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hst) with rfl | hlt
    · omega
    · have hprev := ih hlt (by omega)
      omega

/-- The top generalized coweight $M_k(C)$ equals $|\mathrm{Cosupp}(C)|$. -/
theorem generalizedCoweight_finrank_eq_ncard_subcodeCosupport [Finite ι] (C : LinearCode F ι) :
    generalizedCoweight C (Module.finrank F C) = (subcodeCosupport C).ncard := by
  refine le_antisymm ?_ (ncard_subcodeCosupport_le_generalizedCoweight le_rfl rfl)
  rw [generalizedCoweight_le_iff]
  intro D hDC hdim
  rw [Submodule.eq_of_le_of_finrank_eq hDC hdim]

/-- The finite set $\{M_s(C) \mid 1 \le s \le \mathrm{finrank}_F(C)\}$ of generalized coweights
of $C$. -/
noncomputable def coweightFinset (C : LinearCode F ι) : Finset ℕ :=
  (Finset.Icc 1 (Module.finrank F C)).image (generalizedCoweight C)

/-- Defining equation for `coweightFinset`. -/
theorem coweightFinset_def (C : LinearCode F ι) :
    coweightFinset C = (Finset.Icc 1 (Module.finrank F C)).image (generalizedCoweight C) := by
  rfl

/-- Set coercion $\{M_s(C) \mid 1 \le s \le \mathrm{finrank}_F(C)\}$ of `coweightFinset C`. -/
noncomputable def coweightSet (C : LinearCode F ι) : Set ℕ :=
  (coweightFinset C : Set ℕ)

/-- Defining equation for `coweightSet`. -/
theorem coweightSet_def (C : LinearCode F ι) :
    coweightSet C = (coweightFinset C : Set ℕ) := by
  rfl

/-- Membership in `coweightFinset C`. -/
@[simp, grind =]
theorem mem_coweightFinset {C : LinearCode F ι} {m : ℕ} :
    m ∈ coweightFinset C ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ Module.finrank F C ∧ generalizedCoweight C s = m := by
  simp [coweightFinset_def, and_assoc]

/-- Membership in `coweightSet C`. -/
@[simp, grind =]
theorem mem_coweightSet {C : LinearCode F ι} {m : ℕ} :
    m ∈ coweightSet C ↔
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ Module.finrank F C ∧ generalizedCoweight C s = m := by
  simp [coweightSet_def]

/-- Every generalized coweight in `coweightFinset C` is strictly less than `Fintype.card ι`. -/
theorem coweightFinset_subset_range [Fintype ι] (C : LinearCode F ι) :
    coweightFinset C ⊆ Finset.range (Fintype.card ι) := by
  intro m hm
  rcases mem_coweightFinset.mp hm with ⟨s, hs1, hsk, rfl⟩
  rw [Finset.mem_range]
  have hd1 := one_le_generalizedHammingWeight C hs1 hsk
  have hsum := generalizedHammingWeight_add_generalizedCoweight C hsk
  omega

/-- `coweightFinset C` has cardinality equal to `Module.finrank F C`. -/
@[simp, grind =]
theorem card_coweightFinset [Finite ι] (C : LinearCode F ι) :
    (coweightFinset C).card = Module.finrank F C := by
  rw [coweightFinset_def, Finset.card_image_of_injOn]
  · simp
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_Icc] at hs ht
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact absurd hst (generalizedCoweight_strictAntiOn C hs.1 hlt ht.2).ne'
    · rfl
    · exact absurd hst (generalizedCoweight_strictAntiOn C ht.1 hgt hs.2).ne

/-- The coweight threshold function $E_C(e) = \max_{|T| = e} \dim_F(C_{\iota \setminus T})$
measuring the largest dimension of a subcode of $C$ vanishing on $e$ coordinates. -/
noncomputable def coweightThreshold [Fintype ι] (C : LinearCode F ι) (e : ℕ) : ℕ := by
  classical
  exact ((Finset.univ : Finset ι).powersetCard e).sup
    fun T : Finset ι ↦ Module.finrank F (shorten C (T : Set ι)ᶜ)

/-- Defining equation for `coweightThreshold`. -/
theorem coweightThreshold_def [Fintype ι] (C : LinearCode F ι) (e : ℕ) :
    coweightThreshold C e =
      ((Finset.univ : Finset ι).powersetCard e).sup
        fun T : Finset ι ↦ Module.finrank F (shorten C (T : Set ι)ᶜ) := by
  unfold coweightThreshold
  congr!

/-- Shortening characterization of `r ≤ coweightThreshold C e` for `e ≤ Fintype.card ι`. -/
theorem le_coweightThreshold_iff [Fintype ι] (C : LinearCode F ι) {r e : ℕ}
    (he : e ≤ Fintype.card ι) :
    r ≤ coweightThreshold C e ↔
      ∃ T : Set ι, T.ncard = e ∧ r ≤ Module.finrank F (shorten C Tᶜ) := by
  classical
  have hne : ((Finset.univ : Finset ι).powersetCard e).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using he)
  obtain ⟨T₀, hT₀, hsup⟩ :=
    Finset.exists_mem_eq_sup ((Finset.univ : Finset ι).powersetCard e) hne
      (fun T : Finset ι ↦ Module.finrank F (shorten C (T : Set ι)ᶜ))
  have hdef : coweightThreshold C e =
      ((Finset.univ : Finset ι).powersetCard e).sup
        (fun T : Finset ι ↦ Module.finrank F (shorten C (T : Set ι)ᶜ)) := by
    unfold coweightThreshold
    congr!
  constructor
  · intro hr
    rw [hdef, hsup] at hr
    exact ⟨(T₀ : Set ι), by simpa using (Finset.mem_powersetCard.mp hT₀).2, hr⟩
  · rintro ⟨T, hTcard, hrT⟩
    let U : Finset ι := T.toFinset
    have hUmem : U ∈ (Finset.univ : Finset ι).powersetCard e := by
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ U, ?_⟩
      rwa [← Set.ncard_eq_toFinset_card' T]
    have hUT : (U : Set ι) = T := Set.coe_toFinset T
    rw [hdef]
    refine hrT.trans ?_
    rw [← hUT]
    exact Finset.le_sup
      (f := fun V : Finset ι ↦ Module.finrank F (shorten C (V : Set ι)ᶜ)) hUmem

private lemma coweightThreshold_le_finrank [Fintype ι] (C : LinearCode F ι) {e : ℕ}
    (he : e ≤ Fintype.card ι) :
    coweightThreshold C e ≤ Module.finrank F C := by
  rcases (le_coweightThreshold_iff C he).mp le_rfl with ⟨T, _, hle⟩
  exact hle.trans (finrank_shorten_le C Tᶜ)

/-- Galois correspondence between `coweightThreshold` and `generalizedCoweight`: for
`r ≤ Module.finrank F C` and `e ≤ Fintype.card ι`, one has `r ≤ E_C(e)` if and only if
`e ≤ M_r(C)`. -/
theorem le_coweightThreshold_iff_le_generalizedCoweight [Fintype ι] (C : LinearCode F ι)
    {r e : ℕ} (hr : r ≤ Module.finrank F C) (he : e ≤ Fintype.card ι) :
    r ≤ coweightThreshold C e ↔ e ≤ generalizedCoweight C r := by
  classical
  rw [le_coweightThreshold_iff C he]
  constructor
  · rintro ⟨T, hTcard, hrT⟩
    obtain ⟨D, hDC, hdim, hcosupp⟩ := exists_subcode_finrank_eq_and_subset_subcodeCosupport C hrT
    calc
      e = T.ncard := hTcard.symm
      _ ≤ (subcodeCosupport D).ncard := Set.ncard_le_ncard hcosupp
      _ ≤ generalizedCoweight C r := ncard_subcodeCosupport_le_generalizedCoweight hDC hdim
  · intro her
    obtain ⟨D, hDC, hdim, hcosupp⟩ := exists_subcode_ncard_subcodeCosupport_eq C hr
    let U : Finset ι := (subcodeCosupport D).toFinset
    have heU : e ≤ U.card := by
      rwa [← Set.ncard_eq_toFinset_card' (subcodeCosupport D), hcosupp]
    obtain ⟨T, hTU, hTcard⟩ := Finset.exists_subset_card_eq heU
    refine ⟨(T : Set ι), by simpa using hTcard, ?_⟩
    rw [← hdim]
    exact finrank_le_finrank_shorten_compl_of_subset_subcodeCosupport hDC
      fun i hi ↦ Set.mem_toFinset.mp (hTU (Finset.mem_coe.mp hi))

/-- `coweightThreshold C e` equals the number of generalized coweights in `coweightFinset C`
that are at least `e`, whenever `e ≤ Fintype.card ι`. -/
theorem coweightThreshold_eq_card_filter [Fintype ι] (C : LinearCode F ι) {e : ℕ}
    (he : e ≤ Fintype.card ι) :
    coweightThreshold C e = ((coweightFinset C).filter (e ≤ ·)).card := by
  have hk : coweightThreshold C e ≤ Module.finrank F C := coweightThreshold_le_finrank C he
  have hfilter : (coweightFinset C).filter (e ≤ ·) =
      (Finset.Icc 1 (coweightThreshold C e)).image (generalizedCoweight C) := by
    ext m
    simp only [Finset.mem_filter, mem_coweightFinset, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨s, hs1, hsk, rfl⟩, hem⟩
      refine ⟨s, ⟨hs1, ?_⟩, rfl⟩
      exact (le_coweightThreshold_iff_le_generalizedCoweight C hsk he).mpr hem
    · rintro ⟨s, ⟨hs1, hse⟩, rfl⟩
      have hsk : s ≤ Module.finrank F C := hse.trans hk
      exact ⟨⟨s, hs1, hsk, rfl⟩,
        (le_coweightThreshold_iff_le_generalizedCoweight C hsk he).mp hse⟩
  rw [hfilter, Finset.card_image_of_injOn]
  · simp
  · intro s hs t ht hst
    rw [Finset.mem_coe, Finset.mem_Icc] at hs ht
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · exact absurd hst (generalizedCoweight_strictAntiOn C hs.1 hlt (ht.2.trans hk)).ne'
    · rfl
    · exact absurd hst (generalizedCoweight_strictAntiOn C ht.1 hgt (hs.2.trans hk)).ne

private lemma coweightThreshold_succ_le [Fintype ι] (C : LinearCode F ι) {e : ℕ}
    (he : e < Fintype.card ι) :
    coweightThreshold C (e + 1) ≤ coweightThreshold C e := by
  rw [coweightThreshold_eq_card_filter C he.le, coweightThreshold_eq_card_filter C he]
  exact Finset.card_le_card fun m hm ↦ by
    rw [Finset.mem_filter] at hm ⊢
    exact ⟨hm.1, by omega⟩

/-- One-step difference of `coweightThreshold C`: for `e < Fintype.card ι`,
`coweightThreshold C e - coweightThreshold C (e + 1)` is `1` if `e ∈ coweightFinset C` and `0`
otherwise. -/
theorem coweightThreshold_sub_succ [Fintype ι] (C : LinearCode F ι) {e : ℕ}
    (he : e < Fintype.card ι) :
    coweightThreshold C e - coweightThreshold C (e + 1) =
      if e ∈ coweightFinset C then 1 else 0 := by
  rw [coweightThreshold_eq_card_filter C he.le, coweightThreshold_eq_card_filter C he]
  split_ifs with hem
  · have hsplit : (coweightFinset C).filter (e ≤ ·) =
        insert e ((coweightFinset C).filter (e + 1 ≤ ·)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hm, hle⟩
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hm, hlt⟩
      · rintro (rfl | ⟨hm, hle⟩)
        · exact ⟨hem, le_rfl⟩
        · exact ⟨hm, by omega⟩
    have hnot : e ∉ (coweightFinset C).filter (e + 1 ≤ ·) := by simp
    rw [hsplit, Finset.card_insert_of_notMem hnot]
    exact Nat.add_sub_self_left _ 1
  · have heq : (coweightFinset C).filter (e ≤ ·) =
        (coweightFinset C).filter (e + 1 ≤ ·) := by
      ext m
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hm, hle⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, hle⟩ ↦ ⟨hm, by omega⟩⟩
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact absurd hm hem
      · exact hlt
    rw [heq, Nat.sub_self]

end GeneralizedCoweight

/-! ### Scaled Euclidean duals and coweight duality -/

section ScaledDual

variable {R ι : Type*} [CommSemiring R] [Fintype ι]

/-- The scaled Euclidean dual of a linear code $C$ with respect to coordinate units
$v : \iota \to R^{\times}$, defined as the image of $C^{\perp}$ under coordinatewise rescaling
by $v^{-1}$. -/
def scaledDual (C : LinearCode R ι) (v : ι → Rˣ) : LinearCode R ι :=
  (Submodule.euclideanDual C).map (monomialEquiv v⁻¹ (Equiv.refl ι)).toLinearMap

/-- Defining equation for `scaledDual`. -/
theorem scaledDual_def (C : LinearCode R ι) (v : ι → Rˣ) :
    scaledDual C v =
      (Submodule.euclideanDual C).map (monomialEquiv v⁻¹ (Equiv.refl ι)).toLinearMap := by
  rfl

/-- Scaling by the trivial unit vector `1` recovers the standard Euclidean dual. -/
@[simp, grind =]
theorem scaledDual_one (C : LinearCode R ι) :
    scaledDual C (1 : ι → Rˣ) = Submodule.euclideanDual C := by
  rw [scaledDual_def, inv_one, monomialEquiv_one]
  ext y
  simp

/-- Membership in `scaledDual C v` is orthogonality with respect to the $v$-weighted inner
product $\sum_i v_i c_i y_i = 0$. -/
@[simp, grind =]
theorem mem_scaledDual_iff {C : LinearCode R ι} {v : ι → Rˣ} {y : ι → R} :
    y ∈ scaledDual C v ↔ ∀ c ∈ C, ∑ i : ι, (v i : R) * c i * y i = 0 := by
  rw [scaledDual_def, Submodule.mem_map_equiv, Submodule.mem_euclideanDual]
  constructor
  · intro h c hc
    have hc0 := h c hc
    simp only [dotProduct, monomialEquiv_symm_apply, Pi.inv_apply, inv_inv,
      Equiv.refl_apply] at hc0
    convert hc0 using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · intro h c hc
    have hc0 := h c hc
    simp only [dotProduct, monomialEquiv_symm_apply, Pi.inv_apply, inv_inv,
      Equiv.refl_apply]
    convert hc0 using 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

end ScaledDual

section ScaledDualField

variable {F ι : Type*} [Field F] [Fintype ι]

/-- The dimension of `scaledDual C v` equals `Fintype.card ι - Module.finrank F C`. -/
@[simp]
theorem finrank_scaledDual (C : LinearCode F ι) (v : ι → Fˣ) :
    Module.finrank F (scaledDual C v) = Fintype.card ι - Module.finrank F C := by
  rw [scaledDual_def, LinearEquiv.finrank_map_eq]
  have h := Submodule.finrank_add_finrank_euclideanDual C
  omega

private lemma finrank_shorten_scaledDual (C : LinearCode F ι) (v : ι → Fˣ) (T : Set ι) :
    Module.finrank F (shorten (scaledDual C v) T) =
      Module.finrank F (shorten (Submodule.euclideanDual C) T) := by
  classical
  let vT : ↥T → Fˣ := fun j ↦ v j.val
  let e : (↥T → F) ≃ₗ[F] (↥T → F) := monomialEquiv vT⁻¹ (Equiv.refl ↥T)
  have hmap : shorten (scaledDual C v) T =
      (shorten (Submodule.euclideanDual C) T).map e.toLinearMap := by
    ext y
    rw [Submodule.mem_map_equiv, mem_shorten_iff_extend_mem, mem_shorten_iff_extend_mem,
      scaledDual_def, Submodule.mem_map_equiv]
    suffices h : (monomialEquiv v⁻¹ (Equiv.refl ι)).symm (Subtype.val.extend y 0) =
        Subtype.val.extend (e.symm y) 0 by
      rw [h]
    ext i
    simp only [e, vT, monomialEquiv_symm_apply, Pi.inv_apply, inv_inv, Equiv.refl_apply]
    by_cases hi : i ∈ T
    · have h1 : Function.extend Subtype.val y 0 i = y ⟨i, hi⟩ :=
        Subtype.val_injective.extend_apply y 0 ⟨i, hi⟩
      have h2 : Function.extend Subtype.val (e.symm y) 0 i = e.symm y ⟨i, hi⟩ :=
        Subtype.val_injective.extend_apply (e.symm y) 0 ⟨i, hi⟩
      rw [h1, h2]
      simp [e, vT]
    · rw [Function.extend_val_apply' hi, Function.extend_val_apply' hi]
      simp
  rw [hmap, LinearEquiv.finrank_map_eq]

/-- Dimension difference between `shorten C Tᶜ` and `shorten (scaledDual C v) T`:
$(\dim_F C_{T^c}) - (\dim_F (C^{\perp, v})_T) = \dim_F C - |T|$. -/
theorem finrank_shorten_compl_sub_scaledDual (C : LinearCode F ι) (v : ι → Fˣ) (T : Set ι) :
    (Module.finrank F (shorten C Tᶜ) : ℤ) -
      Module.finrank F (shorten (scaledDual C v) T) =
        (Module.finrank F C : ℤ) - T.ncard := by
  classical
  rw [finrank_shorten_scaledDual]
  have hrn := finrank_shorten_add_finrank_puncture_compl C Tᶜ
  rw [compl_compl] at hrn
  have hdual := Submodule.finrank_add_finrank_euclideanDual (puncture C T)
  rw [euclideanDual_puncture T C] at hdual
  have hcard : T.ncard = Fintype.card ↥T := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  omega

/-- Threshold duality identity relating `coweightThreshold C e` and
`coweightThreshold (scaledDual C v) (Fintype.card ι - e)`. -/
theorem coweightThreshold_sub_scaledDual (C : LinearCode F ι) (v : ι → Fˣ) {e : ℕ}
    (he : e ≤ Fintype.card ι) :
    (coweightThreshold C e : ℤ) -
      coweightThreshold (scaledDual C v) (Fintype.card ι - e) =
        (Module.finrank F C : ℤ) - e := by
  have he' : Fintype.card ι - e ≤ Fintype.card ι := Nat.sub_le _ _
  have h1 : (coweightThreshold C e : ℤ) -
      coweightThreshold (scaledDual C v) (Fintype.card ι - e) ≤
        (Module.finrank F C : ℤ) - e := by
    rcases (le_coweightThreshold_iff C he).mp le_rfl with ⟨T, hTcard, hle⟩
    have hsum := Set.ncard_add_ncard_compl T
    rw [Nat.card_eq_fintype_card] at hsum
    have hTc : Tᶜ.ncard = Fintype.card ι - e := by omega
    have hdual_le : Module.finrank F (shorten (scaledDual C v) T) ≤
        coweightThreshold (scaledDual C v) (Fintype.card ι - e) := by
      by_contra hbad
      push Not at hbad
      have hcc : coweightThreshold (scaledDual C v) (Fintype.card ι - e) + 1 ≤
          Module.finrank F (shorten (scaledDual C v) Tᶜᶜ) := by
        rw [compl_compl]
        omega
      have hex : coweightThreshold (scaledDual C v) (Fintype.card ι - e) + 1 ≤
          coweightThreshold (scaledDual C v) (Fintype.card ι - e) :=
        (le_coweightThreshold_iff (scaledDual C v) he').mpr ⟨Tᶜ, hTc, hcc⟩
      omega
    have hp := finrank_shorten_compl_sub_scaledDual C v T
    rw [hTcard] at hp
    omega
  have h2 : (Module.finrank F C : ℤ) - e ≤
      (coweightThreshold C e : ℤ) -
        coweightThreshold (scaledDual C v) (Fintype.card ι - e) := by
    rcases (le_coweightThreshold_iff (scaledDual C v) he').mp le_rfl with ⟨U, hUcard, hle⟩
    have hsum := Set.ncard_add_ncard_compl U
    rw [Nat.card_eq_fintype_card] at hsum
    have hUc : Uᶜ.ncard = e := by omega
    have hprim_le : Module.finrank F (shorten C U) ≤ coweightThreshold C e := by
      by_contra hbad
      push Not at hbad
      have hcc : coweightThreshold C e + 1 ≤ Module.finrank F (shorten C Uᶜᶜ) := by
        rw [compl_compl]
        omega
      have hex : coweightThreshold C e + 1 ≤ coweightThreshold C e :=
        (le_coweightThreshold_iff C he).mpr ⟨Uᶜ, hUc, hcc⟩
      omega
    have hp := finrank_shorten_compl_sub_scaledDual C v Uᶜ
    have hcomp : Module.finrank F (shorten C Uᶜᶜ) = Module.finrank F (shorten C U) := by
      rw [compl_compl]
    rw [hcomp, hUc] at hp
    omega
  exact le_antisymm h1 h2

/-- **Wei-type duality for generalized coweights under scaled duality**:
$\mathrm{coweightFinset}(C^{\perp, v}) = \{0, \dots, n - 1\} \setminus \{n - 1 - m \mid m \in
\mathrm{coweightFinset}(C)\}$. -/
theorem coweightFinset_scaledDual (C : LinearCode F ι) (v : ι → Fˣ) :
    coweightFinset (scaledDual C v) =
      Finset.range (Fintype.card ι) \
        (coweightFinset C).image (fun m ↦ Fintype.card ι - 1 - m) := by
  ext m
  simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_image]
  constructor
  · intro hm
    have hm_lt : m < Fintype.card ι := Finset.mem_range.mp (coweightFinset_subset_range _ hm)
    refine ⟨hm_lt, ?_⟩
    rintro ⟨c, hc, hcm⟩
    have he_lt : Fintype.card ι - 1 - m < Fintype.card ι := by omega
    have hsub1 := coweightThreshold_sub_succ (scaledDual C v) hm_lt
    have hsub2 := coweightThreshold_sub_succ C he_lt
    have hle1 := coweightThreshold_succ_le (scaledDual C v) hm_lt
    have hle2 := coweightThreshold_succ_le C he_lt
    have hd1 := coweightThreshold_sub_scaledDual C v
      (by omega : Fintype.card ι - 1 - m ≤ Fintype.card ι)
    have hd2 := coweightThreshold_sub_scaledDual C v
      (by omega : Fintype.card ι - 1 - m + 1 ≤ Fintype.card ι)
    have heq1 : Fintype.card ι - (Fintype.card ι - 1 - m) = m + 1 := by omega
    have heq2 : Fintype.card ι - (Fintype.card ι - 1 - m + 1) = m := by omega
    rw [heq1] at hd1
    rw [heq2] at hd2
    have hc_lt : c < Fintype.card ι := Finset.mem_range.mp (coweightFinset_subset_range C hc)
    have hce : Fintype.card ι - 1 - m = c := by omega
    have hc_mem : Fintype.card ι - 1 - m ∈ coweightFinset C := hce.symm ▸ hc
    have hsub1' : coweightThreshold (scaledDual C v) m -
        coweightThreshold (scaledDual C v) (m + 1) = 1 := by simpa [hm] using hsub1
    have hsub2' : coweightThreshold C (Fintype.card ι - 1 - m) -
        coweightThreshold C (Fintype.card ι - 1 - m + 1) = 1 := by simpa [hc_mem] using hsub2
    omega
  · rintro ⟨hm_lt, hnot⟩
    have he_lt : Fintype.card ι - 1 - m < Fintype.card ι := by omega
    have hsub1 := coweightThreshold_sub_succ (scaledDual C v) hm_lt
    have hsub2 := coweightThreshold_sub_succ C he_lt
    have hle1 := coweightThreshold_succ_le (scaledDual C v) hm_lt
    have hle2 := coweightThreshold_succ_le C he_lt
    have hd1 := coweightThreshold_sub_scaledDual C v
      (by omega : Fintype.card ι - 1 - m ≤ Fintype.card ι)
    have hd2 := coweightThreshold_sub_scaledDual C v
      (by omega : Fintype.card ι - 1 - m + 1 ≤ Fintype.card ι)
    have heq1 : Fintype.card ι - (Fintype.card ι - 1 - m) = m + 1 := by omega
    have heq2 : Fintype.card ι - (Fintype.card ι - 1 - m + 1) = m := by omega
    rw [heq1] at hd1
    rw [heq2] at hd2
    have hc_not : Fintype.card ι - 1 - m ∉ coweightFinset C := fun hmem ↦
      hnot ⟨Fintype.card ι - 1 - m, hmem, by omega⟩
    by_contra hm_not
    have hsub1' : coweightThreshold (scaledDual C v) m -
        coweightThreshold (scaledDual C v) (m + 1) = 0 := by simpa [hm_not] using hsub1
    have hsub2' : coweightThreshold C (Fintype.card ι - 1 - m) -
        coweightThreshold C (Fintype.card ι - 1 - m + 1) = 0 := by simpa [hc_not] using hsub2
    omega

/-- Wei-type duality for generalized coweights of the standard Euclidean dual:
$\mathrm{coweightFinset}(C^{\perp}) = \{0, \dots, n - 1\} \setminus \{n - 1 - m \mid m \in
\mathrm{coweightFinset}(C)\}$. -/
theorem coweightFinset_euclideanDual (C : LinearCode F ι) :
    coweightFinset (Submodule.euclideanDual C) =
      Finset.range (Fintype.card ι) \
        (coweightFinset C).image (fun m ↦ Fintype.card ι - 1 - m) := by
  rw [← scaledDual_one C, coweightFinset_scaledDual]

end ScaledDualField

/-! ### Interlacing, extremal coweights, and non-vacuity / sharpness witnesses -/

section ExtremalAndWitnesses

variable {F ι : Type*} [Field F]

/-- Codimension-one interlacing of generalized coweights: if $C \le B$ with
$\dim_F B = \dim_F C + 1$ and $1 \le s \le \dim_F C$, then
$M_{s+1}(B) \le M_s(C) \le M_s(B)$. -/
theorem generalizedCoweight_interlace [Finite ι] {C B : LinearCode F ι} (hCB : C ≤ B)
    (hdim : Module.finrank F B = Module.finrank F C + 1) {s : ℕ}
    (hs1 : 1 ≤ s) (hs : s ≤ Module.finrank F C) :
    generalizedCoweight B (s + 1) ≤ generalizedCoweight C s ∧
      generalizedCoweight C s ≤ generalizedCoweight B s := by
  constructor
  · have hs1_B : s + 1 ≤ Module.finrank F B := by omega
    obtain ⟨D, hDB, hDdim, hDcosupp⟩ := exists_subcode_ncard_subcodeCosupport_eq B hs1_B
    by_cases hDC : D ≤ C
    · have hs1_C : s + 1 ≤ Module.finrank F C := by
        simpa [hDdim] using Submodule.finrank_mono hDC
      have hlt := generalizedCoweight_strictAntiOn C hs1 (Nat.lt_succ_self s) hs1_C
      exact hDcosupp ▸ (ncard_subcodeCosupport_le_generalizedCoweight hDC hDdim).trans hlt.le
    · have hC_lt : C < (D ⊔ C : LinearCode F ι) := lt_of_le_of_ne le_sup_right fun heq ↦
        hDC (le_sup_left.trans heq.symm.le)
      have hC_lt_dim : Module.finrank F C < Module.finrank F (↥(D ⊔ C)) :=
        Submodule.finrank_lt_finrank_of_lt hC_lt
      have hsup_le : Module.finrank F (↥(D ⊔ C)) ≤ Module.finrank F B :=
        Submodule.finrank_mono (sup_le hDB hCB)
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq D C
      have hinf_dim : Module.finrank F (↥(D ⊓ C)) = s := by omega
      calc
        generalizedCoweight B (s + 1) = (subcodeCosupport D).ncard := hDcosupp.symm
        _ ≤ (subcodeCosupport (D ⊓ C)).ncard :=
          Set.ncard_le_ncard (subcodeCosupport_anti inf_le_left)
        _ ≤ generalizedCoweight C s :=
          ncard_subcodeCosupport_le_generalizedCoweight inf_le_right hinf_dim
  · obtain ⟨D, hDC, hDdim, hDcosupp⟩ := exists_subcode_ncard_subcodeCosupport_eq C hs
    exact hDcosupp ▸ ncard_subcodeCosupport_le_generalizedCoweight (hDC.trans hCB) hDdim

/-- If a linear code $C$ contains the all-ones word $\mathbf{1}$, then its top generalized
coweight vanishes: $M_k(C) = 0$. -/
theorem generalizedCoweight_finrank_eq_zero_of_one_mem [Finite ι] {C : LinearCode F ι}
    (h1 : (fun _ : ι ↦ (1 : F)) ∈ C) :
    generalizedCoweight C (Module.finrank F C) = 0 := by
  rw [generalizedCoweight_finrank_eq_ncard_subcodeCosupport]
  have hemp : subcodeCosupport C = ∅ := by
    ext i
    simp only [mem_subcodeCosupport, Set.mem_empty_iff_false, iff_false, not_forall]
    exact ⟨fun _ ↦ 1, h1, one_ne_zero⟩
  simp [hemp]

/-- If a linear code $C$ of dimension $k \ge 2$ contains the all-ones word $\mathbf{1}$ and no two
distinct coordinates induce linearly dependent evaluation functionals on $C$, then
$M_{k-1}(C) = 1$. -/
theorem generalizedCoweight_finrank_sub_one_eq_one [Finite ι] {C : LinearCode F ι}
    (h1 : (fun _ : ι ↦ (1 : F)) ∈ C) (hk : 2 ≤ Module.finrank F C)
    (hindep : ∀ i j : ι, i ≠ j →
      LinearIndependent F
        (fun b : Fin 2 ↦ (LinearMap.proj (if b = 0 then i else j) : (ι → F) →ₗ[F] F).comp
          C.subtype)) :
    generalizedCoweight C (Module.finrank F C - 1) = 1 := by
  let _ := Fintype.ofFinite ι
  have hk_card : Module.finrank F C ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  apply le_antisymm
  · rw [generalizedCoweight_le_iff]
    intro D hDC hDdim
    rw [Set.ncard_le_one]
    intro i hi j hj
    by_contra hij
    let f₀ : C →ₗ[F] F := (LinearMap.proj i).comp C.subtype
    let f₁ : C →ₗ[F] F := (LinearMap.proj j).comp C.subtype
    let D' : Submodule F C := D.comap C.subtype
    have hD'map : D'.map C.subtype = D := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr hDC]
    have hD'dim : Module.finrank F D' = Module.finrank F C - 1 := by
      rw [← Submodule.finrank_map_subtype_eq C D', hD'map, hDdim]
    let v₁ : C := ⟨fun _ : ι ↦ (1 : F), h1⟩
    have hv₁_notMem : v₁ ∉ D' := by
      intro hv₁
      have hmem : (fun _ : ι ↦ (1 : F)) ∈ D := by
        rw [← hD'map]
        exact ⟨v₁, hv₁, rfl⟩
      exact one_ne_zero (hi (fun _ ↦ 1) hmem)
    have hinf_bot : D' ⊓ Submodule.span F ({v₁} : Set C) = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rcases Submodule.mem_span_singleton.mp hu.2 with ⟨a, rfl⟩
      by_cases ha : a = 0
      · simp [ha]
      · exfalso
        exact hv₁_notMem ((D'.smul_mem_iff ha).mp hu.1)
    have hv₁_ne : v₁ ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg Subtype.val h) hne.some)
    have hspan_dim : Module.finrank F (Submodule.span F ({v₁} : Set C)) = 1 :=
      finrank_span_singleton hv₁_ne
    have hsup_dim : Module.finrank F (↥(D' ⊔ Submodule.span F ({v₁} : Set C))) =
        Module.finrank F C := by
      have hgrass := Submodule.finrank_sup_add_finrank_inf_eq D' (Submodule.span F ({v₁} : Set C))
      rw [hinf_bot, finrank_bot, add_zero, hD'dim, hspan_dim] at hgrass
      omega
    have hsup_top : D' ⊔ Submodule.span F ({v₁} : Set C) = ⊤ :=
      Submodule.eq_top_of_finrank_eq hsup_dim
    have hker_le : D' ⊔ Submodule.span F ({v₁} : Set C) ≤ LinearMap.ker (f₀ - f₁) := by
      refine sup_le (fun u hu ↦ ?_) (by simp [Submodule.span_singleton_le_iff_mem, f₀, f₁, v₁])
      have huD : u.val ∈ D := by
        rw [← hD'map]
        exact ⟨u, hu, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply]
      simp [f₀, f₁, hi u.val huD, hj u.val huD]
    have hf_eq : f₀ = f₁ := by
      ext u
      have hu : u ∈ LinearMap.ker (f₀ - f₁) := hker_le (hsup_top ▸ Submodule.mem_top)
      exact sub_eq_zero.mp (LinearMap.mem_ker.mp hu)
    have hli := Fintype.linearIndependent_iff.mp (hindep i j hij)
      (fun b : Fin 2 ↦ if b = 0 then (1 : F) else -1)
    have hsum : ∑ b : Fin 2, (if b = 0 then (1 : F) else -1) •
        ((LinearMap.proj (if b = 0 then i else j) : (ι → F) →ₗ[F] F).comp C.subtype) = 0 := by
      rw [Fin.sum_univ_two]
      change (1 : F) • f₀ + (-1 : F) • f₁ = 0
      rw [hf_eq, ← add_smul, add_neg_cancel, zero_smul]
    have h0 := hli hsum 0
    simp at h0
  · obtain ⟨i₀⟩ := hne
    let φ₀ : C →ₗ[F] F := (LinearMap.proj i₀).comp C.subtype
    let v₁ : C := ⟨fun _ : ι ↦ (1 : F), h1⟩
    have hrange_top : LinearMap.range φ₀ = ⊤ := eq_top_iff.mpr fun a _ ↦
      ⟨a • v₁, by simp [φ₀, v₁]⟩
    have hker_dim : Module.finrank F (LinearMap.ker φ₀) = Module.finrank F C - 1 := by
      have hrn := φ₀.finrank_range_add_finrank_ker
      rw [hrange_top, finrank_top, Module.finrank_self] at hrn
      omega
    let D₀ : LinearCode F ι := (LinearMap.ker φ₀).map C.subtype
    have hD₀C : D₀ ≤ C := Submodule.map_subtype_le C _
    have hD₀dim : Module.finrank F D₀ = Module.finrank F C - 1 := by
      rwa [Submodule.finrank_map_subtype_eq]
    have hi₀_mem : i₀ ∈ subcodeCosupport D₀ := by
      rintro c ⟨u, hu, rfl⟩
      simpa [φ₀] using LinearMap.mem_ker.mp hu
    have hpos : 1 ≤ (subcodeCosupport D₀).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos).mpr ⟨i₀, hi₀_mem⟩)
    exact hpos.trans (ncard_subcodeCosupport_le_generalizedCoweight hD₀C hD₀dim)

/-! ### Non-vacuity and sharpness witnesses on `ZMod 2` -/

local instance instFactPrimeTwoCoweight : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete non-vacuity witness on `Fin 3 → ZMod 2` for `generalizedCoweight_interlace`,
`generalizedCoweight_finrank_eq_zero_of_one_mem`, and `coweightFinset_euclideanDual`:
for the `[3, 1, 3]` repetition code $C$ and `[3, 2, 2]` single parity-check code $B$,
one has $M_1(C) = 0$, $M_1(B) = 1$, $M_2(B) = 0$, and $C \le \{x \in (\mathbb{Z}/2\mathbb{Z})^3
\mid x_0 = x_1\}$ interlacing in codimension one. -/
theorem generalizedCoweight_repetitionCode_singleParityCheckCode_fin_three :
    generalizedCoweight (repetitionCode (ZMod 2) (Fin 3)) 1 = 0 ∧
      generalizedCoweight (singleParityCheckCode (ZMod 2) (Fin 3)) 1 = 1 ∧
      generalizedCoweight (singleParityCheckCode (ZMod 2) (Fin 3)) 2 = 0 ∧
      repetitionCode (ZMod 2) (Fin 3) ≤
        LinearMap.ker ((LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0) -
          (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 1)) := by
  have hC_mds : IsMDS (repetitionCode (ZMod 2) (Fin 3)) := isMDS_repetitionCode
  have hB_mds : IsMDS (singleParityCheckCode (ZMod 2) (Fin 3)) :=
    isMDS_singleParityCheckCode (by decide)
  have hC1 : generalizedCoweight (repetitionCode (ZMod 2) (Fin 3)) 1 = 0 := by
    have hd1 : generalizedHammingWeight (repetitionCode (ZMod 2) (Fin 3)) 1 = 3 := by
      simpa using generalizedHammingWeight_eq_of_isMDS hC_mds le_rfl (by simp)
    have hsum := generalizedHammingWeight_add_generalizedCoweight
      (repetitionCode (ZMod 2) (Fin 3)) (by simp : 1 ≤ Module.finrank _ _)
    rw [Fintype.card_fin, hd1] at hsum
    omega
  have hB1 : generalizedCoweight (singleParityCheckCode (ZMod 2) (Fin 3)) 1 = 1 := by
    have hd1 : generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 1 = 2 := by
      simpa using generalizedHammingWeight_eq_of_isMDS hB_mds le_rfl (by simp)
    have hsum := generalizedHammingWeight_add_generalizedCoweight
      (singleParityCheckCode (ZMod 2) (Fin 3)) (by simp : 1 ≤ Module.finrank _ _)
    rw [Fintype.card_fin, hd1] at hsum
    omega
  have hB2 : generalizedCoweight (singleParityCheckCode (ZMod 2) (Fin 3)) 2 = 0 := by
    have hd2 : generalizedHammingWeight (singleParityCheckCode (ZMod 2) (Fin 3)) 2 = 3 := by
      simpa using generalizedHammingWeight_eq_of_isMDS hB_mds (by decide) (by simp)
    have hsum := generalizedHammingWeight_add_generalizedCoweight
      (singleParityCheckCode (ZMod 2) (Fin 3)) (by simp : 2 ≤ Module.finrank _ _)
    rw [Fintype.card_fin, hd2] at hsum
    omega
  have hle : repetitionCode (ZMod 2) (Fin 3) ≤
      LinearMap.ker ((LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0) -
        (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 1)) := by
    intro c hc
    rcases (mem_repetitionCode (ZMod 2) (Fin 3)).mp hc with ⟨a, rfl⟩
    simp
  exact ⟨hC1, hB1, hB2, hle⟩

/-- Sharpness witness on `Fin 3 → ZMod 2` for `generalizedCoweight_finrank_sub_one_eq_one`:
the 2-dimensional binary code
$C = \{c : \mathrm{Fin}\, 3 \to \mathbb{Z}/2\mathbb{Z} \mid c_0 = c_1\}$
contains the all-ones word $\mathbf{1}$ and has dimension $2$, yet its coordinate functionals at
$0$ and $1$ coincide on $C$ and $M_{\dim C - 1}(C) = M_1(C) = 2 \neq 1$. -/
theorem generalizedCoweight_finrank_sub_one_sharpness_fin_three :
    ∃ C : LinearCode (ZMod 2) (Fin 3),
      (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ C ∧
        Module.finrank (ZMod 2) C = 2 ∧
        generalizedCoweight C (Module.finrank (ZMod 2) C - 1) ≠ 1 := by
  let φ : (Fin 3 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 0) -
      (LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin 3 ↦ ZMod 2) 1)
  let C : LinearCode (ZMod 2) (Fin 3) := LinearMap.ker φ
  have h1 : (fun _ : Fin 3 ↦ (1 : ZMod 2)) ∈ C := by
    simp [C, φ]
  have hrange : LinearMap.range φ = ⊤ := eq_top_iff.mpr fun a _ ↦
    ⟨Pi.single 0 a, by simp [φ]⟩
  have hfin : Module.finrank (ZMod 2) C = 2 := by
    have hrn := φ.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at hrn
    dsimp only [C]
    omega
  let e₂ : Fin 3 → ZMod 2 := Pi.single 2 1
  have he₂_mem : e₂ ∈ C := by
    simp [C, φ, e₂]
  have he₂_ne : e₂ ≠ 0 := by
    intro h0
    have := congrFun h0 2
    simp [e₂] at this
  let D : LinearCode (ZMod 2) (Fin 3) := Submodule.span (ZMod 2) ({e₂} : Set (Fin 3 → ZMod 2))
  have hDC : D ≤ C := by simpa [D, Submodule.span_singleton_le_iff_mem] using he₂_mem
  have hDdim : Module.finrank (ZMod 2) D = 1 := finrank_span_singleton he₂_ne
  have hsub : ({0, 1} : Set (Fin 3)) ⊆ subcodeCosupport D := by
    intro i hi c hc
    rcases Submodule.mem_span_singleton.mp hc with ⟨a, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi
    rcases hi with rfl | rfl <;> simp [e₂]
  have hncard : ({0, 1} : Set (Fin 3)).ncard = 2 := by
    rw [Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
  have hge : 2 ≤ generalizedCoweight C 1 := by
    calc
      2 = ({0, 1} : Set (Fin 3)).ncard := hncard.symm
      _ ≤ (subcodeCosupport D).ncard := Set.ncard_le_ncard hsub
      _ ≤ generalizedCoweight C 1 := ncard_subcodeCosupport_le_generalizedCoweight hDC hDdim
  refine ⟨C, h1, hfin, ?_⟩
  rw [hfin]
  change generalizedCoweight C 1 ≠ 1
  omega

/-- Concrete non-vacuity witness on `Fin 4 → ZMod 2` for
`generalizedCoweight_finrank_sub_one_eq_one`: the `[4, 3, 2]` single parity-check code contains
the all-ones word $\mathbf{1}$, has dimension $3 \ge 2$, and has pairwise linearly independent
coordinate functionals, achieving $M_2(C) = 1$ and $M_3(C) = 0$. -/
theorem generalizedCoweight_singleParityCheckCode_fin_four_witness :
    (fun _ : Fin 4 ↦ (1 : ZMod 2)) ∈ singleParityCheckCode (ZMod 2) (Fin 4) ∧
      Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 4)) = 3 ∧
      generalizedCoweight (singleParityCheckCode (ZMod 2) (Fin 4))
        (Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 4)) - 1) = 1 ∧
      generalizedCoweight (singleParityCheckCode (ZMod 2) (Fin 4))
        (Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 4))) = 0 := by
  have h1 : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ∈ singleParityCheckCode (ZMod 2) (Fin 4) := by
    rw [mem_singleParityCheckCode, Fin.sum_univ_four]
    decide
  have hfin : Module.finrank (ZMod 2) (singleParityCheckCode (ZMod 2) (Fin 4)) = 3 := by simp
  have hindep : ∀ i j : Fin 4, i ≠ j →
      LinearIndependent (ZMod 2)
        (fun b : Fin 2 ↦ (LinearMap.proj (if b = 0 then i else j) :
          (Fin 4 → ZMod 2) →ₗ[ZMod 2] ZMod 2).comp
          (singleParityCheckCode (ZMod 2) (Fin 4)).subtype) := by
    intro i j hij
    let k : Fin 4 := if i ≠ 0 ∧ j ≠ 0 then 0 else if i ≠ 1 ∧ j ≠ 1 then 1 else 2
    have hki : k ≠ i := by fin_cases i <;> fin_cases j <;> simp_all [k]
    have hkj : k ≠ j := by fin_cases i <;> fin_cases j <;> simp_all [k]
    let ci : Fin 4 → ZMod 2 := Pi.single i 1 + Pi.single k 1
    let cj : Fin 4 → ZMod 2 := Pi.single j 1 + Pi.single k 1
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    have hci_mem : ci ∈ singleParityCheckCode (ZMod 2) (Fin 4) := by
      rw [mem_singleParityCheckCode]
      simpa [ci, Finset.sum_add_distrib] using htwo
    have hcj_mem : cj ∈ singleParityCheckCode (ZMod 2) (Fin 4) := by
      rw [mem_singleParityCheckCode]
      simpa [cj, Finset.sum_add_distrib] using htwo
    rw [Fintype.linearIndependent_iff]
    intro g hg b
    have hval_i := LinearMap.congr_fun hg ⟨ci, hci_mem⟩
    have hval_j := LinearMap.congr_fun hg ⟨cj, hcj_mem⟩
    rw [Fin.sum_univ_two] at hval_i hval_j
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.coe_comp,
      Function.comp_apply, LinearMap.proj_apply, smul_eq_mul, ↓reduceIte,
      one_ne_zero] at hval_i hval_j
    fin_cases b
    · simpa [ci, hij.symm, hki.symm, hkj.symm] using hval_i
    · simpa [cj, hij, hki.symm, hkj.symm] using hval_j
  exact ⟨h1, hfin,
    generalizedCoweight_finrank_sub_one_eq_one h1 (by omega) hindep,
    generalizedCoweight_finrank_eq_zero_of_one_mem h1⟩

end ExtremalAndWitnesses

end InformationTheory
