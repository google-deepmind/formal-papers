module

public import PaperLib.Combinatorics.Words.Morphic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dumont–Thomas Numeration Systems for Natural Numbers

Classical Dumont–Thomas numeration theory (Dumont–Thomas 1989) for substitutions on finite
alphabets, built on `WordMorphism` (`PaperLib.Combinatorics.Words.Morphic`).

## Main declarations

* `WordMorphism.IsNonErasing`, `WordMorphism.IsGrowingLetter`, `WordMorphism.IsSubstitution`,
  `WordMorphism.IsPrimitive`, `WordMorphism.IsUniform`, `WordMorphism.maxImageLen`:
  non-erasing, growing-letter, substitution, primitivity, and uniformity predicates together with
  the maximum letter-image length and strict length growth for prefix/suffix-prolongable iterates.
* `WordMorphism.IsAdmissibleSeq`, `WordMorphism.IsLetterAdmissibleSeq`,
  `WordMorphism.admissibleWord`, `WordMorphism.admissibleLengthSum`:
  admissible and `a`-admissible sequences `(m_i, a_i)_{i = 0, ..., k - 1}` over `A^* × A`, their
  expanded words `η^{k-1}(m_{k-1}) ⋯ η^0(m_0)`, and length sums `∑ |η^j(m_j)|`.
* `WordMorphism.admissibleLengthSum_lt`:
  strict domination `∑_{j=0}^{k-1} |η^j(m_j)| < |η^{k-1}(m_{k-1} a_{k-1})|`.
* `WordMorphism.eq_of_isLetterAdmissibleSeq_sum_eq`:
  uniqueness of `b`-admissible sequences of fixed length with a given expanded length sum.
* `WordMorphism.exists_prefix_decomp_pow`:
  prefix recursion splitting a proper prefix of `η^ℓ(a)` along `η(a)`.
* `WordMorphism.expandRight`, `WordMorphism.IsRightFixed`,
  `WordMorphism.IsSubstitution.existsUnique_dumontThomas`:
  right-infinite substitution action and the Dumont–Thomas representation theorem for `n ≥ 1`.

## References

* Sébastien Labbé, Jana Lepšová, *Dumont-Thomas complement numeration systems for $\mathbb{Z}$*,
  arXiv:2302.14481 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace WordMorphism

section SubstitutionDefs

variable {α : Type u}

/-- A word morphism `η : WordMorphism α` is non-erasing if `η(a) ≠ []` for every letter `a`. -/
def IsNonErasing (η : WordMorphism α) : Prop :=
  ∀ a : α, η.mapLetter a ≠ []

theorem isNonErasing_def (η : WordMorphism α) :
    η.IsNonErasing = (∀ a : α, η.mapLetter a ≠ []) := by rw [IsNonErasing]

/-- Characterization of `WordMorphism.IsNonErasing`. -/
@[simp, grind =]
theorem isNonErasing_iff {η : WordMorphism α} :
    η.IsNonErasing ↔ ∀ a : α, η.mapLetter a ≠ [] := Iff.rfl

/-- Every letter image under a non-erasing morphism has length at least `1`. -/
theorem IsNonErasing.length_mapLetter_pos {η : WordMorphism α} (hη : η.IsNonErasing) (a : α) :
    0 < (η.mapLetter a).length :=
  List.length_pos_of_ne_nil (hη a)

/-- Expanding a finite word under a non-erasing morphism does not decrease length. -/
theorem IsNonErasing.length_le_expand {η : WordMorphism α} (hη : η.IsNonErasing)
    (w : List α) : w.length ≤ (η.expand w).length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    have ha := hη.length_mapLetter_pos a
    simp only [expand_cons, List.length_append, List.length_cons]
    omega

/-- Expanding a nonempty word under a non-erasing morphism yields a nonempty word. -/
theorem IsNonErasing.expand_ne_nil_of_ne_nil {η : WordMorphism α} (hη : η.IsNonErasing)
    {w : List α} (hw : w ≠ []) : η.expand w ≠ [] := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a _ => simp [hη a]

/-- Powers of a non-erasing morphism are non-erasing. -/
theorem IsNonErasing.pow {η : WordMorphism α} (hη : η.IsNonErasing) (k : ℕ) :
    (η.pow k).IsNonErasing := by
  induction k with
  | zero => intro a; simp
  | succ k ih =>
    intro a
    rw [pow_succ, comp_mapLetter]
    exact hη.expand_ne_nil_of_ne_nil (ih a)

/-- Reversal preserves non-erasingness. -/
theorem IsNonErasing.reverse {η : WordMorphism α} (hη : η.IsNonErasing) :
    η.reverse.IsNonErasing := fun a ↦ by
  simp [hη a]

/-- Iterated words of a non-erasing morphism are nonempty and have monotone lengths. -/
theorem IsNonErasing.length_iterWord_pos {η : WordMorphism α} (hη : η.IsNonErasing)
    (a : α) (k : ℕ) : 0 < (η.iterWord a k).length := by
  rw [iterWord_eq_mapLetter_pow]
  exact (hη.pow k).length_mapLetter_pos a

/-- Monotonicity of iterated word lengths for a non-erasing morphism. -/
theorem IsNonErasing.length_iterWord_mono {η : WordMorphism α} (hη : η.IsNonErasing) (a : α) :
    Monotone (fun k ↦ (η.iterWord a k).length) := by
  intro j k hjk
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    dsimp only
    rw [iterWord_succ]
    exact ih.trans (hη.length_le_expand _)

/-- A letter `a : α` is growing under `η` if `|η^k(a)|` tends to `+∞`. -/
def IsGrowingLetter (η : WordMorphism α) (a : α) : Prop :=
  ∀ n : ℕ, ∃ k : ℕ, n < (η.iterWord a k).length

theorem isGrowingLetter_def (η : WordMorphism α) (a : α) :
    η.IsGrowingLetter a = ∀ n : ℕ, ∃ k : ℕ, n < (η.iterWord a k).length := by
  rw [IsGrowingLetter]

/-- Characterization of `WordMorphism.IsGrowingLetter`. -/
@[simp, grind =]
theorem isGrowingLetter_iff {η : WordMorphism α} {a : α} :
    η.IsGrowingLetter a ↔ ∀ n : ℕ, ∃ k : ℕ, n < (η.iterWord a k).length := Iff.rfl

/-- Prolongability splits into prefix-fixedness `[a] <+: η(a)` and growingness of `a`. -/
theorem isProlongable_iff_prefix_and_isGrowingLetter {η : WordMorphism α} {a : α} :
    η.IsProlongable a ↔ [a] <+: η.mapLetter a ∧ η.IsGrowingLetter a := Iff.rfl

/-- If `a` is growing for a non-erasing morphism `η` and `[a] <+: η^p(a)` with `0 < p`,
then `|η^p(a)| ≥ 2` and `ℓ ↦ |η^{pℓ}(a)|` is strictly increasing. -/
theorem IsNonErasing.two_le_length_pow_of_prefix_of_growing {η : WordMorphism α}
    (hη : η.IsNonErasing) {a : α} (ha : η.IsGrowingLetter a) {p : ℕ} (hp : 0 < p)
    (hpref : [a] <+: (η.pow p).mapLetter a) :
    2 ≤ ((η.pow p).mapLetter a).length := by
  rcases hpref with ⟨t, ht⟩
  rcases t with _ | ⟨b, t'⟩
  · have ht' : (η.pow p).mapLetter a = [a] := ht.symm.trans (List.append_nil [a])
    have hfix : ∀ k : ℕ, (η.pow (p * k)).mapLetter a = [a] := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.mul_succ, pow_add, comp_mapLetter, ht', expand_singleton, ih]
    obtain ⟨k, hk⟩ := ha 1
    have hle := hη.length_iterWord_mono a (Nat.le_mul_of_pos_left k hp)
    dsimp only at hle
    simp only [iterWord_eq_mapLetter_pow] at hk hle
    rw [hfix k] at hle
    simp only [List.length_singleton] at hle
    omega
  · rw [← ht]; simp

/-- Strict monotonicity of `ℓ ↦ |η^{pℓ}(a)|` when `η` is non-erasing, `a` is growing, `0 < p`,
and `[a] <+: η^p(a)`. -/
theorem IsNonErasing.strictMono_length_iterWord_pow_of_prefix {η : WordMorphism α}
    (hη : η.IsNonErasing) {a : α} (ha : η.IsGrowingLetter a) {p : ℕ} (hp : 0 < p)
    (hpref : [a] <+: (η.pow p).mapLetter a) :
    StrictMono (fun ℓ ↦ (η.iterWord a (p * ℓ)).length) := by
  have h2 : 2 ≤ ((η.pow p).mapLetter a).length :=
    hη.two_le_length_pow_of_prefix_of_growing ha hp hpref
  rcases hpref with ⟨t, ht⟩
  have htne : t ≠ [] := by
    intro hnil
    rw [hnil, List.append_nil] at ht
    rw [← ht] at h2
    simp at h2
  refine strictMono_nat_of_lt_succ fun ℓ ↦ ?_
  have hstep : η.iterWord a (p * (ℓ + 1)) =
      η.iterWord a (p * ℓ) ++ (η.pow (p * ℓ)).expand t := by
    rw [iterWord_eq_mapLetter_pow, Nat.mul_succ, pow_add, comp_mapLetter, ← ht, expand_append,
      expand_singleton, iterWord_eq_mapLetter_pow]
  have hpos : 0 < ((η.pow (p * ℓ)).expand t).length :=
    List.length_pos_of_ne_nil ((hη.pow (p * ℓ)).expand_ne_nil_of_ne_nil htne)
  rw [hstep, List.length_append]
  omega

/-- Growingness of `a` passes to `η^p` for every `p > 0` when `η` is non-erasing. -/
theorem IsNonErasing.isGrowingLetter_pow {η : WordMorphism α} (hη : η.IsNonErasing)
    {a : α} (ha : η.IsGrowingLetter a) {p : ℕ} (hp : 0 < p) :
    (η.pow p).IsGrowingLetter a := fun n ↦ by
  obtain ⟨k, hk⟩ := ha n
  refine ⟨k, hk.trans_le ?_⟩
  rw [iterWord_eq_mapLetter_pow, iterWord_eq_mapLetter_pow, ← pow_mul,
    ← iterWord_eq_mapLetter_pow, ← iterWord_eq_mapLetter_pow]
  exact hη.length_iterWord_mono a (Nat.le_mul_of_pos_left k hp)

private lemma iterWord_reverse_eq_reverse_iterWord (η : WordMorphism α) (a : α) (k : ℕ) :
    η.reverse.iterWord a k = (η.iterWord a k).reverse := by
  rw [iterWord_def, show [a] = [a].reverse from rfl, expand_pow_reverse, ← iterWord_def]

/-- Reversal preserves growing letters. -/
theorem IsGrowingLetter.reverse {η : WordMorphism α} {a : α} (ha : η.IsGrowingLetter a) :
    η.reverse.IsGrowingLetter a := fun n ↦ by
  obtain ⟨k, hk⟩ := ha n
  refine ⟨k, ?_⟩
  rwa [iterWord_reverse_eq_reverse_iterWord, List.length_reverse]

/-- Symmetric length bound `|η^p(b)| ≥ 2` when `[b] <:+ η^p(b)` and `b` is growing. -/
theorem IsNonErasing.two_le_length_pow_of_suffix_of_growing {η : WordMorphism α}
    (hη : η.IsNonErasing) {b : α} (hb : η.IsGrowingLetter b) {p : ℕ} (hp : 0 < p)
    (hsuf : [b] <:+ (η.pow p).mapLetter b) :
    2 ≤ ((η.pow p).mapLetter b).length := by
  have hpref : [b] <+: (η.reverse.pow p).mapLetter b := by
    rw [← iterWord_eq_mapLetter_pow, iterWord_reverse_eq_reverse_iterWord,
      iterWord_eq_mapLetter_pow]
    exact hsuf.reverse
  have hrev := hη.reverse.two_le_length_pow_of_prefix_of_growing hb.reverse hp hpref
  rwa [← iterWord_eq_mapLetter_pow, iterWord_reverse_eq_reverse_iterWord, List.length_reverse,
    iterWord_eq_mapLetter_pow] at hrev

/-- Strict monotonicity of `ℓ ↦ |η^{pℓ}(b)|` when `[b] <:+ η^p(b)` and `b` is growing. -/
theorem IsNonErasing.strictMono_length_iterWord_pow_of_suffix {η : WordMorphism α}
    (hη : η.IsNonErasing) {b : α} (hb : η.IsGrowingLetter b) {p : ℕ} (hp : 0 < p)
    (hsuf : [b] <:+ (η.pow p).mapLetter b) :
    StrictMono (fun ℓ ↦ (η.iterWord b (p * ℓ)).length) := by
  have hpref : [b] <+: (η.reverse.pow p).mapLetter b := by
    rw [← iterWord_eq_mapLetter_pow, iterWord_reverse_eq_reverse_iterWord,
      iterWord_eq_mapLetter_pow]
    exact hsuf.reverse
  have hrev := hη.reverse.strictMono_length_iterWord_pow_of_prefix hb.reverse hp hpref
  simpa only [iterWord_reverse_eq_reverse_iterWord, List.length_reverse] using hrev

/-- A word morphism `η` is a substitution if every letter image is nonempty and some letter is
growing. -/
structure IsSubstitution (η : WordMorphism α) : Prop where
  /-- Every letter maps to a nonempty word. -/
  nonErasing : η.IsNonErasing
  /-- At least one letter has unbounded iterated word length. -/
  exists_growing : ∃ a : α, η.IsGrowingLetter a

theorem isSubstitution_def (η : WordMorphism α) :
    η.IsSubstitution ↔ η.IsNonErasing ∧ ∃ a : α, η.IsGrowingLetter a :=
  ⟨fun h ↦ ⟨h.nonErasing, h.exists_growing⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `WordMorphism.IsSubstitution`. -/
@[simp, grind =]
theorem isSubstitution_iff {η : WordMorphism α} :
    η.IsSubstitution ↔ η.IsNonErasing ∧ ∃ a : α, η.IsGrowingLetter a :=
  isSubstitution_def η

/-- Any substitution acts on a nonempty alphabet. -/
theorem IsSubstitution.nonempty {η : WordMorphism α} (hη : η.IsSubstitution) : Nonempty α :=
  let ⟨a, _⟩ := hη.exists_growing; ⟨a⟩

/-- Positive powers of a substitution are substitutions. -/
theorem IsSubstitution.pow {η : WordMorphism α} (hη : η.IsSubstitution) {p : ℕ} (hp : 0 < p) :
    (η.pow p).IsSubstitution :=
  let ⟨a, ha⟩ := hη.exists_growing
  ⟨hη.nonErasing.pow p, a, hη.nonErasing.isGrowingLetter_pow ha hp⟩

/-- Reversal preserves the substitution property. -/
theorem IsSubstitution.reverse {η : WordMorphism α} (hη : η.IsSubstitution) :
    η.reverse.IsSubstitution :=
  let ⟨a, ha⟩ := hη.exists_growing
  ⟨hη.nonErasing.reverse, a, ha.reverse⟩

/-- A word morphism `η` is primitive if some iterate `η^k` contains every letter in the image of
every letter. -/
def IsPrimitive (η : WordMorphism α) : Prop :=
  ∃ k : ℕ, ∀ a b : α, a ∈ (η.pow k).mapLetter b

theorem isPrimitive_def (η : WordMorphism α) :
    η.IsPrimitive = ∃ k : ℕ, ∀ a b : α, a ∈ (η.pow k).mapLetter b := by rw [IsPrimitive]

/-- Characterization of `WordMorphism.IsPrimitive`. -/
@[simp, grind =]
theorem isPrimitive_iff {η : WordMorphism α} :
    η.IsPrimitive ↔ ∃ k : ℕ, ∀ a b : α, a ∈ (η.pow k).mapLetter b := Iff.rfl

/-- A word morphism `η` is `d`-uniform if every letter maps to a word of length `d`. -/
def IsUniform (η : WordMorphism α) (d : ℕ) : Prop :=
  ∀ a : α, (η.mapLetter a).length = d

theorem isUniform_def (η : WordMorphism α) (d : ℕ) :
    η.IsUniform d = ∀ a : α, (η.mapLetter a).length = d := by rw [IsUniform]

/-- Characterization of `WordMorphism.IsUniform`. -/
@[simp, grind =]
theorem isUniform_iff {η : WordMorphism α} {d : ℕ} :
    η.IsUniform d ↔ ∀ a : α, (η.mapLetter a).length = d := Iff.rfl

/-- Every `TauCeti.UniformMorphism k α` induces a `k`-uniform `WordMorphism`. -/
theorem isUniform_ofUniformMorphism {k : ℕ} (ψ : TauCeti.UniformMorphism k α) :
    (ofUniformMorphism ψ).IsUniform k := fun a ↦ by
  simp [ψ.length_wordBlock]

/-- Expanding a word under a `d`-uniform morphism multiplies length by `d`. -/
theorem IsUniform.length_expand {η : WordMorphism α} {d : ℕ} (hd : η.IsUniform d)
    (w : List α) : (η.expand w).length = d * w.length := by
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [expand_cons, List.length_append, hd a, ih, List.length_cons]
    ring

/-- Iterated words under a `d`-uniform morphism have length `d ^ k`. -/
theorem IsUniform.length_iterWord {η : WordMorphism α} {d : ℕ} (hd : η.IsUniform d)
    (a : α) (k : ℕ) : (η.iterWord a k).length = d ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterWord_succ, hd.length_expand, ih, pow_succ']

/-- Under a `d`-uniform morphism with `2 ≤ d`, every letter is growing. -/
theorem IsUniform.isGrowingLetter {η : WordMorphism α} {d : ℕ} (hd : η.IsUniform d)
    (hd2 : 2 ≤ d) (a : α) : η.IsGrowingLetter a := fun n ↦
  ⟨n, by rw [hd.length_iterWord]; exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hd2 n)⟩

/-- Any `d`-uniform morphism on a nonempty alphabet with `2 ≤ d` is a substitution. -/
theorem IsUniform.isSubstitution [Nonempty α] {η : WordMorphism α} {d : ℕ}
    (hd : η.IsUniform d) (hd2 : 2 ≤ d) : η.IsSubstitution :=
  ⟨fun a ↦ List.ne_nil_of_length_pos (by rw [hd a]; omega),
    Classical.arbitrary α, hd.isGrowingLetter hd2 _⟩

/-- Maximum length `max_{c ∈ A} |η(c)|` of single-letter images over a finite alphabet `α`. -/
def maxImageLen [Fintype α] (η : WordMorphism α) : ℕ :=
  Finset.univ.sup fun c : α ↦ (η.mapLetter c).length

theorem maxImageLen_def [Fintype α] (η : WordMorphism α) :
    η.maxImageLen = Finset.univ.sup fun c : α ↦ (η.mapLetter c).length := by rw [maxImageLen]

/-- Every letter image has length at most `η.maxImageLen`. -/
theorem length_mapLetter_le_maxImageLen [Fintype α] (η : WordMorphism α) (a : α) :
    (η.mapLetter a).length ≤ η.maxImageLen :=
  Finset.le_sup (f := fun c : α ↦ (η.mapLetter c).length) (Finset.mem_univ a)

/-- Any substitution over a finite alphabet has `2 ≤ η.maxImageLen`. -/
theorem IsSubstitution.two_le_maxImageLen [Fintype α] {η : WordMorphism α}
    (hη : η.IsSubstitution) : 2 ≤ η.maxImageLen := by
  by_contra! hlt
  have hlen1 : ∀ c : α, (η.mapLetter c).length = 1 := fun c ↦ by
    have hpos := hη.nonErasing.length_mapLetter_pos c
    have hle := η.length_mapLetter_le_maxImageLen c
    omega
  have hunif : η.IsUniform 1 := hlen1
  obtain ⟨a, ha⟩ := hη.exists_growing
  obtain ⟨k, hk⟩ := ha 1
  rw [hunif.length_iterWord, one_pow] at hk
  omega

end SubstitutionDefs

section AdmissibleSequences

variable {α : Type u}

/-- A finite sequence `(m_i, a_i)_{i = 0, ..., k - 1}` in `List α × α` is admissible with respect
to `η` if `m_{i-1} a_{i-1}` is a prefix of `η(a_i)` for all `1 ≤ i < k`. -/
def IsAdmissibleSeq (η : WordMorphism α) {k : ℕ} (seq : Fin k → List α × α) : Prop :=
  ∀ i : Fin k, ∀ h : i.val + 1 < k,
    (seq i).1 ++ [(seq i).2] <+: η.mapLetter (seq ⟨i.val + 1, h⟩).2

theorem isAdmissibleSeq_def (η : WordMorphism α) {k : ℕ} (seq : Fin k → List α × α) :
    η.IsAdmissibleSeq seq =
      ∀ i : Fin k, ∀ h : i.val + 1 < k,
        (seq i).1 ++ [(seq i).2] <+: η.mapLetter (seq ⟨i.val + 1, h⟩).2 := by rw [IsAdmissibleSeq]

/-- Characterization of `WordMorphism.IsAdmissibleSeq`. -/
@[simp, grind =]
theorem isAdmissibleSeq_iff {η : WordMorphism α} {k : ℕ} {seq : Fin k → List α × α} :
    η.IsAdmissibleSeq seq ↔
      ∀ i : Fin k, ∀ h : i.val + 1 < k,
        (seq i).1 ++ [(seq i).2] <+: η.mapLetter (seq ⟨i.val + 1, h⟩).2 := Iff.rfl

/-- A sequence `(m_i, a_i)_{i = 0, ..., k - 1}` is `a`-admissible if it is admissible and, when
`k > 0`, `m_{k-1} a_{k-1}` is a prefix of `η(a)`. -/
def IsLetterAdmissibleSeq (η : WordMorphism α) (a : α) {k : ℕ}
    (seq : Fin k → List α × α) : Prop :=
  η.IsAdmissibleSeq seq ∧
    ∀ hk : 0 < k,
      (seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).1 ++
        [(seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).2] <+: η.mapLetter a

theorem isLetterAdmissibleSeq_def (η : WordMorphism α) (a : α) {k : ℕ}
    (seq : Fin k → List α × α) :
    η.IsLetterAdmissibleSeq a seq =
      (η.IsAdmissibleSeq seq ∧
        ∀ hk : 0 < k,
          (seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).1 ++
            [(seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).2] <+: η.mapLetter a) := by
  rw [IsLetterAdmissibleSeq]

/-- Characterization of `WordMorphism.IsLetterAdmissibleSeq`. -/
@[simp, grind =]
theorem isLetterAdmissibleSeq_iff {η : WordMorphism α} {a : α} {k : ℕ}
    {seq : Fin k → List α × α} :
    η.IsLetterAdmissibleSeq a seq ↔
      η.IsAdmissibleSeq seq ∧
        ∀ hk : 0 < k,
          (seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).1 ++
            [(seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).2] <+: η.mapLetter a :=
  Iff.rfl

/-- Any `a`-admissible sequence is admissible. -/
theorem IsLetterAdmissibleSeq.isAdmissibleSeq {η : WordMorphism α} {a : α} {k : ℕ}
    {seq : Fin k → List α × α} (h : η.IsLetterAdmissibleSeq a seq) :
    η.IsAdmissibleSeq seq := h.1

/-- Restriction of an `a`-admissible sequence of length `k + 1` to the bottom `k` positions is
`a_k`-admissible. -/
theorem IsLetterAdmissibleSeq.init {η : WordMorphism α} {a : α} {k : ℕ}
    {seq : Fin (k + 1) → List α × α} (h : η.IsLetterAdmissibleSeq a seq) :
    η.IsLetterAdmissibleSeq (seq ⟨k, Nat.lt_succ_self k⟩).2
      (fun i : Fin k ↦ seq i.castSucc) := by
  refine ⟨fun i hi ↦ ?_, fun hk ↦ ?_⟩
  · exact h.1 i.castSucc (Nat.lt_succ_of_lt hi)
  · have hlt : k - 1 + 1 < k + 1 := by omega
    have hstep := h.1 ⟨k - 1, by omega⟩ hlt
    have hidx : (⟨k - 1 + 1, hlt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := by
      ext; simp; omega
    rwa [hidx] at hstep

/-- Splitting an `a`-admissible sequence of length `k₁ + k₂` at `k₁` yields an `a`-admissible top
block and an `a_{k₁}`-admissible bottom block. -/
theorem IsLetterAdmissibleSeq.top_shift {η : WordMorphism α} {a : α} {k₁ k₂ : ℕ}
    {seq : Fin (k₁ + k₂) → List α × α} (h : η.IsLetterAdmissibleSeq a seq) :
    η.IsLetterAdmissibleSeq a (fun j : Fin k₂ ↦ seq ⟨k₁ + j.val, by omega⟩) := by
  refine ⟨fun j hj ↦ ?_, fun hk ↦ ?_⟩
  · have hlt : k₁ + j.val + 1 < k₁ + k₂ := by omega
    have hstep := h.1 ⟨k₁ + j.val, by omega⟩ hlt
    have hidx : (⟨k₁ + (j.val + 1), by omega⟩ : Fin (k₁ + k₂)) =
        ⟨(⟨k₁ + j.val, by omega⟩ : Fin (k₁ + k₂)).val + 1, hlt⟩ := by
      ext; simp [Nat.add_assoc]
    change (seq ⟨k₁ + j.val, by omega⟩).1 ++ [(seq ⟨k₁ + j.val, by omega⟩).2] <+:
      η.mapLetter (seq ⟨k₁ + (j.val + 1), by omega⟩).2
    rwa [hidx]
  · have hpos : 0 < k₁ + k₂ := by omega
    have htop := h.2 hpos
    have hidx : (⟨k₁ + (k₂ - 1), by omega⟩ : Fin (k₁ + k₂)) =
        ⟨k₁ + k₂ - 1, Nat.sub_lt hpos Nat.zero_lt_one⟩ := by
      ext; simp; omega
    change (seq ⟨k₁ + (k₂ - 1), by omega⟩).1 ++ [(seq ⟨k₁ + (k₂ - 1), by omega⟩).2] <+:
      η.mapLetter a
    rwa [hidx]

/-- Bottom slice of length `k₁` of an `a`-admissible sequence of length `k₁ + k₂` (when `k₂ > 0`)
is `(seq ⟨k₁, _⟩).2`-admissible. -/
theorem IsLetterAdmissibleSeq.bot_take {η : WordMorphism α} {a : α} {k₁ k₂ : ℕ}
    (hk₂ : 0 < k₂) {seq : Fin (k₁ + k₂) → List α × α} (h : η.IsLetterAdmissibleSeq a seq) :
    η.IsLetterAdmissibleSeq (seq ⟨k₁, by omega⟩).2 (fun j : Fin k₁ ↦ seq ⟨j.val, by omega⟩) := by
  refine ⟨fun j hj ↦ ?_, fun hk₁ ↦ ?_⟩
  · exact h.1 ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
      (Nat.lt_of_lt_of_le hj (Nat.le_add_right _ _))
  · have hlt : k₁ - 1 + 1 < k₁ + k₂ := by omega
    have hstep := h.1 ⟨k₁ - 1, by omega⟩ hlt
    have hidx : (⟨k₁ - 1 + 1, hlt⟩ : Fin (k₁ + k₂)) = ⟨k₁, by omega⟩ := by
      ext; simp; omega
    rwa [hidx] at hstep

/-- Restricting an admissible sequence to any lower prefix `Fin m` (`m ≤ k`) keeps admissibility. -/
theorem IsAdmissibleSeq.take_le {η : WordMorphism α} {k m : ℕ} (hm : m ≤ k)
    {seq : Fin k → List α × α} (h : η.IsAdmissibleSeq seq) :
    η.IsAdmissibleSeq (fun j : Fin m ↦ seq ⟨j.val, j.isLt.trans_le hm⟩) :=
  fun j hj ↦ by simpa using h ⟨j.val, j.isLt.trans_le hm⟩ (hj.trans_le hm)

/-- The concatenated expansion `η^{k-1}(m_{k-1}) ⋯ η^0(m_0)` of an admissible sequence. -/
def admissibleWord (η : WordMorphism α) {k : ℕ} (seq : Fin k → List α × α) : List α :=
  (List.finRange k).reverse.flatMap fun j ↦ (η.pow j.val).expand (seq j).1

theorem admissibleWord_def (η : WordMorphism α) {k : ℕ} (seq : Fin k → List α × α) :
    η.admissibleWord seq =
      (List.finRange k).reverse.flatMap fun j ↦ (η.pow j.val).expand (seq j).1 := by
  rw [admissibleWord]

@[simp]
theorem admissibleWord_zero (η : WordMorphism α) (seq : Fin 0 → List α × α) :
    η.admissibleWord seq = [] := by simp [admissibleWord_def]

theorem admissibleWord_succ (η : WordMorphism α) {k : ℕ} (seq : Fin (k + 1) → List α × α) :
    η.admissibleWord seq =
      (η.pow k).expand (seq ⟨k, Nat.lt_succ_self k⟩).1 ++
        η.admissibleWord (fun i : Fin k ↦ seq i.castSucc) := by
  simp only [admissibleWord_def, List.finRange_succ_last, List.reverse_append,
    List.reverse_singleton, List.singleton_append, List.flatMap_cons, ← List.map_reverse,
    List.flatMap_map]
  rfl

theorem admissibleWord_one (η : WordMorphism α) (seq : Fin 1 → List α × α) :
    η.admissibleWord seq = (seq 0).1 := by
  rw [admissibleWord_succ, admissibleWord_zero, List.append_nil, pow_zero, expand_id]
  rfl

theorem admissibleWord_add (η : WordMorphism α) {k₁ k₂ : ℕ} (seq : Fin (k₁ + k₂) → List α × α) :
    η.admissibleWord seq =
      (η.pow k₁).expand (η.admissibleWord (fun j : Fin k₂ ↦ seq ⟨k₁ + j.val, by omega⟩)) ++
        η.admissibleWord (fun j : Fin k₁ ↦ seq ⟨j.val, by omega⟩) := by
  induction k₂ with
  | zero => simp
  | succ k₂ ih =>
    have hsucc := admissibleWord_succ η (fun j : Fin (k₁ + k₂ + 1) ↦ seq ⟨j.val, by omega⟩)
    have htop := admissibleWord_succ η (fun j : Fin (k₂ + 1) ↦ seq ⟨k₁ + j.val, by omega⟩)
    have ih' := ih (fun j : Fin (k₁ + k₂) ↦ seq ⟨j.val, by omega⟩)
    change η.admissibleWord (fun j : Fin (k₁ + k₂ + 1) ↦ seq ⟨j.val, by omega⟩) = _
    have hidx : (⟨(⟨k₁ + k₂, Nat.lt_succ_self (k₁ + k₂)⟩ : Fin (k₁ + k₂ + 1)).val,
        by omega⟩ : Fin (k₁ + (k₂ + 1))) =
          ⟨k₁ + (⟨k₂, Nat.lt_succ_self k₂⟩ : Fin (k₂ + 1)).val, by omega⟩ := rfl
    have hcast : (fun i : Fin (k₁ + k₂) ↦ seq ⟨i.castSucc.val, by omega⟩) =
        fun j : Fin (k₁ + k₂) ↦ seq ⟨j.val, by omega⟩ := rfl
    have hpow : η.pow (k₁ + k₂) = (η.pow k₁).comp (η.pow k₂) := pow_add η k₁ k₂
    rw [hsucc, htop, expand_append, List.append_assoc, hcast, ih', hidx, hpow, expand_comp]
    rfl

/-- The sum `∑_{j=0}^{k-1} |η^j(m_j)|` of the expanded lengths in `seq`. -/
def admissibleLengthSum (η : WordMorphism α) {k : ℕ} (seq : Fin k → List α × α) : ℕ :=
  ∑ j : Fin k, ((η.pow j.val).expand (seq j).1).length

theorem admissibleLengthSum_def (η : WordMorphism α) {k : ℕ} (seq : Fin k → List α × α) :
    η.admissibleLengthSum seq =
      ∑ j : Fin k, ((η.pow j.val).expand (seq j).1).length := by
  rw [admissibleLengthSum]

@[simp]
theorem admissibleLengthSum_zero (η : WordMorphism α) (seq : Fin 0 → List α × α) :
    η.admissibleLengthSum seq = 0 := by simp [admissibleLengthSum_def]

theorem admissibleLengthSum_one (η : WordMorphism α) (seq : Fin 1 → List α × α) :
    η.admissibleLengthSum seq = (seq 0).1.length := by
  simp [admissibleLengthSum_def, pow_zero]

theorem admissibleLengthSum_succ (η : WordMorphism α) {k : ℕ} (seq : Fin (k + 1) → List α × α) :
    η.admissibleLengthSum seq =
      ((η.pow k).expand (seq ⟨k, Nat.lt_succ_self k⟩).1).length +
        η.admissibleLengthSum (fun i : Fin k ↦ seq i.castSucc) := by
  rw [admissibleLengthSum_def, Fin.sum_univ_castSucc, add_comm]
  rfl

/-- The length of `η.admissibleWord seq` equals `η.admissibleLengthSum seq`. -/
@[simp]
theorem length_admissibleWord (η : WordMorphism α) {k : ℕ} (seq : Fin k → List α × α) :
    (η.admissibleWord seq).length = η.admissibleLengthSum seq := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [admissibleWord_succ, List.length_append, ih, admissibleLengthSum_succ]

/-- For an `a`-admissible sequence of positive length `k`, `admissibleWord seq ++ [a₀]` is a prefix
of `η^k(a)`. -/
theorem admissibleWord_prefix_iterWord (η : WordMorphism α) {a : α} {k : ℕ}
    (hk : 0 < k) {seq : Fin k → List α × α} (h : η.IsLetterAdmissibleSeq a seq) :
    η.admissibleWord seq ++ [(seq ⟨0, hk⟩).2] <+: η.iterWord a k := by
  induction k generalizing a with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k ih =>
    rw [admissibleWord_succ, List.append_assoc]
    cases k with
    | zero =>
      simp only [admissibleWord_zero, List.nil_append, pow_zero, expand_id]
      rw [iterWord_one]
      simpa using h.2 Nat.zero_lt_one
    | succ k =>
      have hkpos : 0 < k + 1 := Nat.succ_pos k
      have ih_pref := ih hkpos h.init
      have htop : (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1 ++
          [(seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2] <+: η.mapLetter a :=
        h.2 (Nat.succ_pos (k + 1))
      have hgoal : η.iterWord a (k + 2) = (η.pow (k + 1)).expand (η.mapLetter a) := by
        rw [iterWord_eq_mapLetter_pow, show k + 2 = (k + 1) + 1 from rfl,
          mapLetter_pow_succ_right]
      have h1 : (η.pow (k + 1)).expand (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1 ++
          η.iterWord (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2 (k + 1) <+:
            η.iterWord a (k + 2) := by
        have hlexp := (η.pow (k + 1)).expand_prefix_of_prefix htop
        rw [expand_append, expand_singleton, ← iterWord_eq_mapLetter_pow, ← hgoal] at hlexp
        exact hlexp
      exact ((List.prefix_append_right_inj _).2 ih_pref).trans h1

/-- Strict length domination for admissible sequences: for a morphism `η` and an admissible
sequence `(m_i, a_i)_{i = 0, ..., k - 1}` (`k > 0`),
`∑_{j=0}^{k-1} |η^j(m_j)| < |η^{k-1}(m_{k-1} a_{k-1})|`. -/
theorem admissibleLengthSum_lt (η : WordMorphism α)
    {k : ℕ} (hk : 0 < k) {seq : Fin k → List α × α} (h : η.IsAdmissibleSeq seq) :
    η.admissibleLengthSum seq <
      ((η.pow (k - 1)).expand
        ((seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).1 ++
          [(seq ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).2])).length := by
  induction k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      simp [admissibleLengthSum_one, pow_zero]
    | succ k =>
      have hkpos : 0 < k + 1 := Nat.succ_pos k
      have hinit : η.IsAdmissibleSeq (fun i : Fin (k + 1) ↦ seq i.castSucc) :=
        fun i hi ↦ h i.castSucc (Nat.lt_succ_of_lt hi)
      have hlt := ih hkpos hinit
      have hstep : (seq ⟨k, by omega⟩).1 ++ [(seq ⟨k, by omega⟩).2] <+:
          η.mapLetter (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2 :=
        h ⟨k, by omega⟩ (Nat.lt_succ_self (k + 1))
      have hle : ((η.pow k).expand ((seq ⟨k, by omega⟩).1 ++ [(seq ⟨k, by omega⟩).2])).length ≤
          ((η.pow (k + 1)).mapLetter (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2).length := by
        rw [mapLetter_pow_succ_right]
        exact ((η.pow k).expand_prefix_of_prefix hstep).length_le
      have hlt' : η.admissibleLengthSum (fun i : Fin (k + 1) ↦ seq i.castSucc) <
          ((η.pow (k + 1)).mapLetter (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2).length :=
        hlt.trans_le hle
      have hidx : (⟨k + 1 + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : Fin (k + 2)) =
          ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := Fin.ext (by simp)
      have hrhs : ((η.pow (k + 1 + 1 - 1)).expand
          ((seq ⟨k + 1 + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).1 ++
            [(seq ⟨k + 1 + 1 - 1, Nat.sub_lt hk Nat.zero_lt_one⟩).2])).length =
          ((η.pow (k + 1)).expand (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1).length +
            ((η.pow (k + 1)).mapLetter
              (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2).length := by
        rw [hidx, Nat.add_sub_cancel, expand_append, List.length_append, expand_singleton]
      rw [admissibleLengthSum_succ, hrhs]
      omega

/-- Prefix-slice variant of `admissibleLengthSum_lt` for the `k` index (`Fin (k + 1)`). -/
theorem admissibleLengthSum_lt_succ (η : WordMorphism α)
    {k : ℕ} {seq : Fin (k + 1) → List α × α} (h : η.IsAdmissibleSeq seq) :
    η.admissibleLengthSum seq <
      ((η.pow k).expand ((seq ⟨k, Nat.lt_succ_self k⟩).1 ++
        [(seq ⟨k, Nat.lt_succ_self k⟩).2])).length :=
  η.admissibleLengthSum_lt (Nat.succ_pos k) h

/-- For an `a`-admissible sequence of length `k`, `admissibleLengthSum seq < |η^k(a)|`. -/
theorem admissibleLengthSum_lt_iterWord (η : WordMorphism α)
    {a : α} {k : ℕ} (hk : 0 < k) {seq : Fin k → List α × α}
    (h : η.IsLetterAdmissibleSeq a seq) :
    η.admissibleLengthSum seq < (η.iterWord a k).length := by
  have hpref := admissibleWord_prefix_iterWord η hk h
  have hle := hpref.length_le
  rw [List.length_append, List.length_singleton, length_admissibleWord] at hle
  omega

/-- Comparing two prefixes `m₁ ++ [a₁]` and `m₂ ++ [a₂]` of the same word with `|m₁| = |m₂|`. -/
private lemma eq_of_prefix_append_singleton_length_eq {w m₁ m₂ : List α} {a₁ a₂ : α}
    (h₁ : m₁ ++ [a₁] <+: w) (h₂ : m₂ ++ [a₂] <+: w) (hlen : m₁.length = m₂.length) :
    m₁ = m₂ ∧ a₁ = a₂ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  have hlen12 : (m₁ ++ [a₁]).length = (m₂ ++ [a₂]).length := by simp [hlen]
  have hcomb : (m₁ ++ [a₁]) ++ t₁ = (m₂ ++ [a₂]) ++ t₂ := ht₁.trans ht₂.symm
  have heq : m₁ ++ [a₁] = m₂ ++ [a₂] := (List.append_inj hcomb hlen12).1
  have hinj := List.append_inj heq hlen
  exact ⟨hinj.1, (List.cons.inj hinj.2).1⟩

/-- Strict prefix relation `m₁ ++ [a₁] <+: m₂` from `|m₁| < |m₂|`. -/
private lemma prefix_of_prefix_append_singleton_lt {w m₁ m₂ : List α} {a₁ a₂ : α}
    (h₁ : m₁ ++ [a₁] <+: w) (h₂ : m₂ ++ [a₂] <+: w) (hlt : m₁.length < m₂.length) :
    m₁ ++ [a₁] <+: m₂ := by
  rcases h₁ with ⟨t₁, ht₁⟩
  rcases h₂ with ⟨t₂, ht₂⟩
  have hw1 : m₁ ++ [a₁] = w.take (m₁.length + 1) := by
    have ht := congrArg (List.take (m₁ ++ [a₁]).length) ht₁
    rw [List.take_left] at ht
    simpa using ht
  have hw2 : m₂ = w.take m₂.length := by
    have := congrArg (List.take m₂.length) ht₂
    rwa [List.append_assoc, List.take_left] at this
  have htake : (w.take m₂.length).take (m₁.length + 1) = w.take (m₁.length + 1) := by
    rw [List.take_take, Nat.min_eq_left hlt]
  rw [hw1, hw2, ← htake]
  exact List.take_prefix (m₁.length + 1) (w.take m₂.length)

/-- Uniqueness of letter-admissible sequences by expanded length: two `b`-admissible sequences of
length `k` with the same expanded length sum must coincide. -/
theorem eq_of_isLetterAdmissibleSeq_sum_eq (η : WordMorphism α)
    {b : α} {k : ℕ} {seq₁ seq₂ : Fin k → List α × α}
    (h₁ : η.IsLetterAdmissibleSeq b seq₁) (h₂ : η.IsLetterAdmissibleSeq b seq₂)
    (hsum : η.admissibleLengthSum seq₁ = η.admissibleLengthSum seq₂) :
    seq₁ = seq₂ := by
  induction k generalizing b with
  | zero => exact funext fun i ↦ Fin.elim0 i
  | succ k ih =>
    let top₁ := seq₁ ⟨k, Nat.lt_succ_self k⟩
    let top₂ := seq₂ ⟨k, Nat.lt_succ_self k⟩
    have htop₁ : top₁.1 ++ [top₁.2] <+: η.mapLetter b := h₁.2 (Nat.succ_pos k)
    have htop₂ : top₂.1 ++ [top₂.2] <+: η.mapLetter b := h₂.2 (Nat.succ_pos k)
    have hlen_eq : top₁.1.length = top₂.1.length := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hpref : top₁.1 ++ [top₁.2] <+: top₂.1 :=
          prefix_of_prefix_append_singleton_lt htop₁ htop₂ hlt
        have hlt_top : η.admissibleLengthSum seq₁ < η.admissibleLengthSum seq₂ := by
          have h1 := η.admissibleLengthSum_lt_succ h₁.1
          have h2 : ((η.pow k).expand (top₁.1 ++ [top₁.2])).length ≤
              ((η.pow k).expand top₂.1).length :=
            ((η.pow k).expand_prefix_of_prefix hpref).length_le
          have h3 : ((η.pow k).expand top₂.1).length ≤ η.admissibleLengthSum seq₂ := by
            rw [admissibleLengthSum_succ]
            exact Nat.le_add_right _ _
          exact h1.trans_le (h2.trans h3)
        omega
      · have hpref : top₂.1 ++ [top₂.2] <+: top₁.1 :=
          prefix_of_prefix_append_singleton_lt htop₂ htop₁ hlt
        have hlt_top : η.admissibleLengthSum seq₂ < η.admissibleLengthSum seq₁ := by
          have h1 := η.admissibleLengthSum_lt_succ h₂.1
          have h2 : ((η.pow k).expand (top₂.1 ++ [top₂.2])).length ≤
              ((η.pow k).expand top₁.1).length :=
            ((η.pow k).expand_prefix_of_prefix hpref).length_le
          have h3 : ((η.pow k).expand top₁.1).length ≤ η.admissibleLengthSum seq₁ := by
            rw [admissibleLengthSum_succ]
            exact Nat.le_add_right _ _
          exact h1.trans_le (h2.trans h3)
        omega
    obtain ⟨hm_eq, ha_eq⟩ := eq_of_prefix_append_singleton_length_eq htop₁ htop₂ hlen_eq
    have hinit_sum :
        η.admissibleLengthSum (fun i : Fin k ↦ seq₁ i.castSucc) =
          η.admissibleLengthSum (fun i : Fin k ↦ seq₂ i.castSucc) := by
      rw [admissibleLengthSum_succ, admissibleLengthSum_succ] at hsum
      have htop_len : ((η.pow k).expand (seq₁ ⟨k, Nat.lt_succ_self k⟩).1).length =
          ((η.pow k).expand (seq₂ ⟨k, Nat.lt_succ_self k⟩).1).length := by
        change ((η.pow k).expand top₁.1).length = ((η.pow k).expand top₂.1).length
        rw [hm_eq]
      omega
    have hinit2 : η.IsLetterAdmissibleSeq top₁.2 (fun i : Fin k ↦ seq₂ i.castSucc) :=
      ha_eq ▸ h₂.init
    have hinit_eq := ih h₁.init hinit2 hinit_sum
    funext i
    cases i using Fin.lastCases with
    | last => exact Prod.ext hm_eq ha_eq
    | cast j => exact congrFun hinit_eq j

/-- Prefix recursion for iterated letter images: every proper prefix `m` of `η^ℓ(a)` (`ℓ ≥ 1`)
splits as `η^{ℓ-1}(m') ++ m''` where `m' a' <+: η(a)` and `m''` is a proper prefix of
`η^{ℓ-1}(a')`. -/
theorem exists_prefix_decomp_pow (η : WordMorphism α)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a : α} {m : List α}
    (hm : m <+: η.iterWord a ℓ) (hmlt : m.length < (η.iterWord a ℓ).length) :
    ∃ (m' : List α) (a' : α) (m'' : List α),
      m' ++ [a'] <+: η.mapLetter a ∧
        m'' <+: η.iterWord a' (ℓ - 1) ∧
        m''.length < (η.iterWord a' (ℓ - 1)).length ∧
        m = (η.pow (ℓ - 1)).expand m' ++ m'' := by
  have hdecomp : η.iterWord a ℓ = (η.pow (ℓ - 1)).expand (η.mapLetter a) := by
    rw [iterWord_eq_mapLetter_pow]
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, mapLetter_pow_succ_right]
  have hex : ∃ idx : Fin (η.mapLetter a).length,
      ((η.pow (ℓ - 1)).expand ((η.mapLetter a).take idx.val)).length ≤ m.length ∧
        m.length < ((η.pow (ℓ - 1)).expand ((η.mapLetter a).take (idx.val + 1))).length := by
    let F : ℕ → ℕ := fun t ↦ ((η.pow (ℓ - 1)).expand ((η.mapLetter a).take t)).length
    have hF0 : F 0 ≤ m.length := by simp [F]
    have hFn : m.length < F (η.mapLetter a).length := by
      simpa [F, List.take_length, hdecomp] using hmlt
    have hmax : ∃ t ≤ (η.mapLetter a).length, F t ≤ m.length ∧
        ∀ s ≤ (η.mapLetter a).length, F s ≤ m.length → s ≤ t := by
      let S := (Finset.range ((η.mapLetter a).length + 1)).filter fun t ↦ F t ≤ m.length
      have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), hF0⟩
      set t := S.max' ⟨0, h0S⟩
      have htmem := Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0S⟩)
      rw [Finset.mem_range] at htmem
      refine ⟨t, by omega, htmem.2, fun s hs hFs ↦ ?_⟩
      exact Finset.le_max' S s (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hFs⟩)
    obtain ⟨t, htle, hFt, htmax⟩ := hmax
    have htlt : t < (η.mapLetter a).length := by
      by_contra! hge
      have heq : t = (η.mapLetter a).length := le_antisymm htle hge
      rw [heq] at hFt
      omega
    refine ⟨⟨t, htlt⟩, hFt, ?_⟩
    by_contra! hle
    have := htmax (t + 1) (by omega) hle
    omega
  obtain ⟨⟨t, htlt⟩, hle_lo, hlt_hi⟩ := hex
  let m' := (η.mapLetter a).take t
  let a' := (η.mapLetter a)[t]'htlt
  have htake_succ : (η.mapLetter a).take (t + 1) = m' ++ [a'] := by
    rw [List.take_add_one, List.getElem?_eq_getElem htlt, Option.toList_some]
  have hpref' : m' ++ [a'] <+: η.mapLetter a := by
    rw [← htake_succ]; exact List.take_prefix _ _
  have hm'_pref : (η.pow (ℓ - 1)).expand m' <+: m := by
    have hexp_pref : (η.pow (ℓ - 1)).expand m' <+: η.iterWord a ℓ := by
      rw [hdecomp]
      exact (η.pow (ℓ - 1)).expand_prefix_of_prefix (List.take_prefix t (η.mapLetter a))
    rcases hexp_pref with ⟨s₁, hs₁⟩
    rcases hm with ⟨s₂, hs₂⟩
    have htake1 : (η.pow (ℓ - 1)).expand m' = (η.iterWord a ℓ).take
        ((η.pow (ℓ - 1)).expand m').length := by
      have := congrArg (List.take ((η.pow (ℓ - 1)).expand m').length) hs₁
      rwa [List.take_left] at this
    have htake2 : m = (η.iterWord a ℓ).take m.length := by
      have := congrArg (List.take m.length) hs₂
      rwa [List.take_left] at this
    have hmin : ((η.iterWord a ℓ).take m.length).take ((η.pow (ℓ - 1)).expand m').length =
        (η.iterWord a ℓ).take ((η.pow (ℓ - 1)).expand m').length := by
      rw [List.take_take, Nat.min_eq_left hle_lo]
    rw [htake1, htake2, ← hmin]
    exact List.take_prefix _ _
  let m'' := m.drop ((η.pow (ℓ - 1)).expand m').length
  have hm_eq : m = (η.pow (ℓ - 1)).expand m' ++ m'' := by
    rcases hm'_pref with ⟨s, hs⟩
    have htake : (η.pow (ℓ - 1)).expand m' = m.take ((η.pow (ℓ - 1)).expand m').length := by
      have := congrArg (List.take ((η.pow (ℓ - 1)).expand m').length) hs
      rwa [List.take_left] at this
    conv_lhs => rw [← List.take_append_drop ((η.pow (ℓ - 1)).expand m').length m, ← htake]
  have hlen_hi : ((η.pow (ℓ - 1)).expand (m' ++ [a'])).length =
      ((η.pow (ℓ - 1)).expand m').length + (η.iterWord a' (ℓ - 1)).length := by
    rw [expand_append, expand_singleton, List.length_append, iterWord_eq_mapLetter_pow]
  have hm''_lt : m''.length < (η.iterWord a' (ℓ - 1)).length := by
    have hm'_le : ((η.pow (ℓ - 1)).expand m').length ≤ m.length := hle_lo
    have hlt_hi' : m.length < ((η.pow (ℓ - 1)).expand (m' ++ [a'])).length := by
      simpa [htake_succ, m'] using hlt_hi
    rw [List.length_drop]
    change m.length - ((η.pow (ℓ - 1)).expand m').length < (η.iterWord a' (ℓ - 1)).length
    omega
  have hm''_pref : m'' <+: η.iterWord a' (ℓ - 1) := by
    have hcomb : (η.pow (ℓ - 1)).expand m' ++ m'' <+:
        (η.pow (ℓ - 1)).expand m' ++ η.iterWord a' (ℓ - 1) := by
      have htot : (η.pow (ℓ - 1)).expand (m' ++ [a']) <+: η.iterWord a ℓ := by
        rw [hdecomp]
        exact (η.pow (ℓ - 1)).expand_prefix_of_prefix hpref'
      rw [expand_append, expand_singleton, ← iterWord_eq_mapLetter_pow] at htot
      rcases hm with ⟨s₁, hs₁⟩
      rcases htot with ⟨s₂, hs₂⟩
      have htake1 : m = (η.iterWord a ℓ).take m.length := by
        have := congrArg (List.take m.length) hs₁
        rwa [List.take_left] at this
      have hlen_tot : ((η.pow (ℓ - 1)).expand m' ++ η.iterWord a' (ℓ - 1)).length =
          ((η.pow (ℓ - 1)).expand (m' ++ [a'])).length := by
        rw [expand_append, expand_singleton, ← iterWord_eq_mapLetter_pow]
      have htake2 : (η.pow (ℓ - 1)).expand m' ++ η.iterWord a' (ℓ - 1) =
          (η.iterWord a ℓ).take ((η.pow (ℓ - 1)).expand (m' ++ [a'])).length := by
        have ht := congrArg (List.take
          ((η.pow (ℓ - 1)).expand m' ++ η.iterWord a' (ℓ - 1)).length) hs₂
        rw [List.take_left] at ht
        simpa [hlen_tot] using ht
      have hle_m : m.length ≤ ((η.pow (ℓ - 1)).expand (m' ++ [a'])).length := by
        have hlt_hi' : m.length < ((η.pow (ℓ - 1)).expand (m' ++ [a'])).length := by
          simpa [htake_succ] using hlt_hi
        exact hlt_hi'.le
      have hmin : ((η.iterWord a ℓ).take
          ((η.pow (ℓ - 1)).expand (m' ++ [a'])).length).take m.length =
          (η.iterWord a ℓ).take m.length := by
        rw [List.take_take, Nat.min_eq_left hle_m]
      rw [← hm_eq, htake1, htake2, ← hmin]
      exact List.take_prefix _ _
    exact (List.prefix_append_right_inj _).1 hcomb
  exact ⟨m', a', m'', hpref', hm''_pref, hm''_lt, hm_eq⟩

end AdmissibleSequences

section RightFixedAndTheorem

variable {α : Type u}

/-- Action of a non-erasing word morphism `η` on a right-infinite word `u : ℕ → α`, defined at
index `n` as the `n`-th letter of `η(u_0 ⋯ u_n)`. -/
def expandRight (η : WordMorphism α) (hη : η.IsNonErasing) (u : ℕ → α) (n : ℕ) : α :=
  (η.expand (List.infPrefix u (n + 1)))[n]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (by simpa [List.length_infPrefix] using hη.length_le_expand (List.infPrefix u (n + 1))))

theorem expandRight_def (η : WordMorphism α) (hη : η.IsNonErasing) (u : ℕ → α) (n : ℕ) :
    η.expandRight hη u n = (η.expand (List.infPrefix u (n + 1)))[n]'(Nat.lt_of_lt_of_le
      (Nat.lt_succ_self n)
      (by simpa [List.length_infPrefix] using hη.length_le_expand (List.infPrefix u (n + 1)))) := by
  rw [expandRight]

/-- Prefix invariance of `WordMorphism.expandRight` across all prefix lengths `m`. -/
theorem infPrefix_expandRight_length_expand (η : WordMorphism α) (hη : η.IsNonErasing)
    (u : ℕ → α) (m : ℕ) :
    List.infPrefix (η.expandRight hη u) (η.expand (List.infPrefix u m)).length =
      η.expand (List.infPrefix u m) := by
  refine List.ext_getElem (by simp) fun n hn _ ↦ ?_
  rw [List.getElem_infPrefix, expandRight_def]
  rw [List.length_infPrefix] at hn
  have hle : m ≤ n + 1 ∨ n + 1 ≤ m := le_total m (n + 1)
  rcases hle with hmn | hnm
  · have hpref := η.expand_prefix_of_prefix (List.infPrefix_prefix_of_le (w := u) hmn)
    exact (hpref.getElem hn).symm
  · have hpref := η.expand_prefix_of_prefix (List.infPrefix_prefix_of_le (w := u) hnm)
    have hn' : n < (η.expand (List.infPrefix u (n + 1))).length :=
      Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
        (by simpa [List.length_infPrefix] using hη.length_le_expand (List.infPrefix u (n + 1)))
    exact hpref.getElem hn'

/-- Composition law `expandRight` for morphism powers. -/
theorem expandRight_pow_add (η : WordMorphism α) (hη : η.IsNonErasing) (p q : ℕ)
    (u : ℕ → α) :
    (η.pow p).expandRight (hη.pow p) ((η.pow q).expandRight (hη.pow q) u) =
      (η.pow (p + q)).expandRight (hη.pow (p + q)) u := by
  funext n
  have hlen : n < ((η.pow (p + q)).expand (List.infPrefix u (n + 1))).length :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
      (by simpa [List.length_infPrefix] using
        (hη.pow (p + q)).length_le_expand (List.infPrefix u (n + 1)))
  have hexpq : List.infPrefix ((η.pow q).expandRight (hη.pow q) u)
      ((η.pow q).expand (List.infPrefix u (n + 1))).length =
      (η.pow q).expand (List.infPrefix u (n + 1)) :=
    infPrefix_expandRight_length_expand (η.pow q) (hη.pow q) u (n + 1)
  have hmin : n + 1 ≤ ((η.pow q).expand (List.infPrefix u (n + 1))).length := by
    simpa [List.length_infPrefix] using (hη.pow q).length_le_expand (List.infPrefix u (n + 1))
  have hpref : List.infPrefix ((η.pow q).expandRight (hη.pow q) u) (n + 1) <+:
      (η.pow q).expand (List.infPrefix u (n + 1)) := by
    rw [← hexpq]
    exact List.infPrefix_prefix_of_le hmin
  have hpref' := (η.pow p).expand_prefix_of_prefix hpref
  rw [← expand_comp, ← pow_add] at hpref'
  have hle_exp : n + 1 ≤
      ((η.pow p).expand (List.infPrefix ((η.pow q).expandRight (hη.pow q) u) (n + 1))).length := by
    have h1 := (hη.pow p).length_le_expand
      (List.infPrefix ((η.pow q).expandRight (hη.pow q) u) (n + 1))
    rwa [List.length_infPrefix] at h1
  have hn₁ : n < ((η.pow p).expand (List.infPrefix ((η.pow q).expandRight (hη.pow q) u)
      (n + 1))).length := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle_exp
  rw [expandRight_def, expandRight_def]
  exact hpref'.getElem hn₁

/-- A right-infinite word `u : ℕ → α` is fixed by `η` if `η` is non-erasing and `η(u) = u`. -/
def IsRightFixed (η : WordMorphism α) (u : ℕ → α) : Prop :=
  ∃ hη : η.IsNonErasing, η.expandRight hη u = u

theorem isRightFixed_def (η : WordMorphism α) (u : ℕ → α) :
    η.IsRightFixed u = ∃ hη : η.IsNonErasing, η.expandRight hη u = u := by rw [IsRightFixed]

/-- Characterization of `WordMorphism.IsRightFixed` via finite prefixes. -/
theorem isRightFixed_iff {η : WordMorphism α} {u : ℕ → α} :
    η.IsRightFixed u ↔
      η.IsNonErasing ∧ ∀ m : ℕ,
        List.infPrefix u (η.expand (List.infPrefix u m)).length = η.expand (List.infPrefix u m) :=
  ⟨fun ⟨hη, hu⟩ ↦ ⟨hη, fun m ↦ by simpa [hu] using infPrefix_expandRight_length_expand η hη u m⟩,
    fun ⟨hη, hall⟩ ↦ ⟨hη, funext fun n ↦ by
      have hn : n < (η.expand (List.infPrefix u (n + 1))).length :=
        Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
          (by simpa [List.length_infPrefix] using hη.length_le_expand (List.infPrefix u (n + 1)))
      have hget := congrArg (·[n]?) (hall (n + 1))
      simp only [List.length_infPrefix, hn, List.getElem?_eq_getElem, List.getElem_infPrefix,
        Option.some.injEq] at hget
      exact hget.symm⟩⟩

/-- For a non-erasing prolongable morphism `η` at `a`, `η.fixedPoint ha` is a right-infinite fixed
point of `η`. -/
theorem isRightFixed_fixedPoint {η : WordMorphism α} (hη : η.IsNonErasing) {a : α}
    (ha : η.IsProlongable a) : η.IsRightFixed (η.fixedPoint ha) := by
  refine isRightFixed_iff.2 ⟨hη, fun m ↦ ?_⟩
  obtain ⟨k, hk⟩ := ha.2 m
  have hpref : List.infPrefix (η.fixedPoint ha) m <+: η.iterWord a k := by
    rw [← infPrefix_fixedPoint_iterWord ha k]
    exact List.infPrefix_prefix_of_le hk.le
  have hexp : η.expand (List.infPrefix (η.fixedPoint ha) m) <+: η.iterWord a (k + 1) := by
    rw [iterWord_succ]
    exact η.expand_prefix_of_prefix hpref
  rw [← infPrefix_fixedPoint_iterWord ha (k + 1)] at hexp
  rcases hexp with ⟨t, ht⟩
  have hlen : (η.expand (List.infPrefix (η.fixedPoint ha) m)).length ≤
      (η.iterWord a (k + 1)).length := by
    have := congrArg List.length ht
    rw [List.length_append, List.length_infPrefix] at this
    omega
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [List.length_infPrefix] at hi
  rw [List.getElem_infPrefix]
  have hi2 : i < (η.iterWord a (k + 1)).length := lt_of_lt_of_le hi hlen
  have hget := congrArg (·[i]?) ht
  rw [List.getElem?_append_left hi, List.getElem?_eq_getElem hi] at hget
  simp only [List.getElem?_infPrefix, hi2, ↓reduceIte, Option.some.injEq] at hget
  exact hget.symm

/-- Every finite iterate `η^k(u 0)` is a prefix of a right-infinite fixed point `u` of `η`. -/
theorem IsRightFixed.infPrefix_iterWord {η : WordMorphism α} {u : ℕ → α}
    (hu : η.IsRightFixed u) (k : ℕ) :
    List.infPrefix u (η.iterWord (u 0) k).length = η.iterWord (u 0) k := by
  obtain ⟨hη, hall⟩ := isRightFixed_iff.1 hu
  induction k with
  | zero => simp [List.infPrefix_one]
  | succ k ih =>
    have h1 := hall (η.iterWord (u 0) k).length
    rw [ih, ← iterWord_succ] at h1
    exact h1

/-- Dumont–Thomas representation theorem for `ℕ`: for a substitution `η`, a right-infinite fixed
point `u = η(u)` with growing initial letter `a = u 0`, and every integer `n ≥ 1`, there exists
a unique `k` and a unique `a`-admissible sequence `(m_i, a_i)_{i = 0, ..., k}` with `m_k ≠ []`
and `u_0 ⋯ u_{n-1} = η^k(m_k) ⋯ η^0(m_0)`. -/
theorem IsSubstitution.existsUnique_dumontThomas {η : WordMorphism α} (hη : η.IsSubstitution)
    {a : α} (ha : η.IsGrowingLetter a) {u : ℕ → α} (hu : η.IsRightFixed u) (hu0 : u 0 = a)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃! p : Σ k : ℕ, Fin (k + 1) → List α × α,
      η.IsLetterAdmissibleSeq a p.2 ∧
        (p.2 ⟨p.1, Nat.lt_succ_self p.1⟩).1 ≠ [] ∧
        List.infPrefix u n = η.admissibleWord p.2 := by
  have hpref1 : [a] <+: η.mapLetter a := by
    have h1 := hu.infPrefix_iterWord 1
    rw [hu0, iterWord_one] at h1
    have hle : 1 ≤ (η.mapLetter a).length := hη.nonErasing.length_mapLetter_pos a
    have h1pref : List.infPrefix u 1 <+: η.mapLetter a := by
      rw [← h1]
      exact List.infPrefix_prefix_of_le hle
    simpa [List.infPrefix_one, hu0] using h1pref
  have hmono : StrictMono (fun k ↦ (η.iterWord a k).length) := by
    simpa using hη.nonErasing.strictMono_length_iterWord_pow_of_prefix ha Nat.zero_lt_one
      (by simpa using hpref1)
  have hex : ∃ k : ℕ, (η.iterWord a k).length ≤ n ∧ n < (η.iterWord a (k + 1)).length := by
    obtain ⟨K, hK⟩ := ha n
    let S := (Finset.range (K + 1)).filter fun k ↦ (η.iterWord a k).length ≤ n
    have h0S : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos K), by simpa using hn⟩
    set k := S.max' ⟨0, h0S⟩
    have hkmem := Finset.mem_filter.1 (Finset.max'_mem S ⟨0, h0S⟩)
    have hk_lt_K : k < K := by
      by_contra! hge
      have hlen : (η.iterWord a K).length ≤ (η.iterWord a k).length := hmono.monotone hge
      have hle_n : (η.iterWord a K).length ≤ n := hlen.trans hkmem.2
      omega
    refine ⟨k, hkmem.2, ?_⟩
    by_contra! hle
    have hleK : k + 1 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle⟩
    have := Finset.le_max' S (k + 1) hleK
    omega
  obtain ⟨k, hk_le, hk_lt⟩ := hex
  have build : ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ b : α, ∀ m : List α,
      m <+: η.iterWord b ℓ → m.length < (η.iterWord b ℓ).length →
      ∃ seq : Fin ℓ → List α × α, η.IsLetterAdmissibleSeq b seq ∧ m = η.admissibleWord seq := by
    intro ℓ
    induction ℓ with
    | zero => intro h; omega
    | succ ℓ ih =>
      intro _ b m hm hmlt
      obtain ⟨m', a', m'', hma, hm'', hm''lt, hmeq⟩ :=
        η.exists_prefix_decomp_pow (Nat.succ_pos ℓ) hm hmlt
      cases ℓ with
      | zero =>
        simp only [Nat.succ_sub_one, iterWord_zero, List.length_singleton, Nat.lt_one_iff,
          List.length_eq_zero_iff] at hm''lt
        subst hm''lt
        simp only [Nat.succ_sub_one, pow_zero, expand_id, List.append_nil] at hmeq
        refine ⟨fun _ ↦ (m', a'), ⟨fun i hi ↦ by omega, fun _ ↦ hma⟩, ?_⟩
        simp [admissibleWord_one, hmeq]
      | succ ℓ =>
        obtain ⟨tail, htail_adm, htail_eq⟩ := ih (Nat.succ_pos ℓ) a' m'' hm'' hm''lt
        let seq : Fin (ℓ + 2) → List α × α := Fin.snoc tail (m', a')
        have hadm : η.IsLetterAdmissibleSeq b seq := by
          refine ⟨fun i hi ↦ ?_, fun _ ↦ ?_⟩
          · cases i using Fin.lastCases with
            | last => simp at hi
            | cast j =>
              by_cases hj : j.val + 1 < ℓ + 1
              · have h1 := htail_adm.1 j hj
                have hcast1 : seq j.castSucc = tail j := by
                  dsimp only [seq]; exact Fin.snoc_castSucc _ _ j
                have hcast2 : seq ⟨j.castSucc.val + 1, hi⟩ = tail ⟨j.val + 1, hj⟩ := by
                  dsimp only [seq]
                  have hmk : (⟨j.castSucc.val + 1, hi⟩ : Fin (ℓ + 2)) =
                      (⟨j.val + 1, hj⟩ : Fin (ℓ + 1)).castSucc := rfl
                  rw [hmk, Fin.snoc_castSucc]
                rwa [hcast1, hcast2]
              · have hjlast : j.val = ℓ := by omega
                have htop := htail_adm.2 (Nat.succ_pos ℓ)
                have hidx1 : (⟨j.castSucc.val + 1, hi⟩ : Fin (ℓ + 2)) = Fin.last (ℓ + 1) := by
                  ext; simp [hjlast]
                have hidx0 : j = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by ext; exact hjlast
                have hcast0 : seq j.castSucc = tail ⟨ℓ, Nat.lt_succ_self ℓ⟩ := by
                  dsimp only [seq]; rw [Fin.snoc_castSucc, hidx0]
                have hlast' : seq ⟨j.castSucc.val + 1, hi⟩ = (m', a') := by
                  dsimp only [seq]; rw [hidx1, Fin.snoc_last]
                rw [hcast0, hlast']
                simpa using htop
          · have hlast' : seq (Fin.last (ℓ + 1)) = (m', a') := by
              dsimp only [seq]; exact Fin.snoc_last _ _
            change (seq (Fin.last (ℓ + 1))).1 ++ [(seq (Fin.last (ℓ + 1))).2] <+: η.mapLetter b
            rw [hlast']
            exact hma
        refine ⟨seq, hadm, ?_⟩
        have hlast : seq ⟨ℓ + 1, Nat.lt_succ_self (ℓ + 1)⟩ = (m', a') := by
          dsimp only [seq]; exact Fin.snoc_last _ _
        have hcast : (fun i : Fin (ℓ + 1) ↦ seq i.castSucc) = tail :=
          funext fun i ↦ by dsimp only [seq]; exact Fin.snoc_castSucc _ _ i
        rw [admissibleWord_succ, hlast, hcast, hmeq, htail_eq, Nat.succ_sub_one]
  have hm_pref : List.infPrefix u n <+: η.iterWord a (k + 1) := by
    have h1 := hu.infPrefix_iterWord (k + 1)
    rw [hu0] at h1
    rw [← h1]
    exact List.infPrefix_prefix_of_le hk_lt.le
  obtain ⟨seq, hseq_adm, hseq_eq⟩ :=
    build (k + 1) (Nat.succ_pos k) a (List.infPrefix u n) hm_pref (by simpa using hk_lt)
  have hseq_ne : (seq ⟨k, Nat.lt_succ_self k⟩).1 ≠ [] := by
    intro hnil
    have hlt_k : η.admissibleLengthSum seq < (η.iterWord a k).length := by
      cases k with
      | zero =>
        have hnil0 : (seq 0).1 = [] := by simpa using hnil
        rw [admissibleLengthSum_one, hnil0]
        simp [iterWord_zero]
      | succ k =>
        have hsum_init : η.admissibleLengthSum seq =
            η.admissibleLengthSum (fun i : Fin (k + 1) ↦ seq i.castSucc) := by
          rw [admissibleLengthSum_succ, hnil, expand_nil, List.length_nil, zero_add]
        rw [hsum_init]
        refine η.admissibleLengthSum_lt_iterWord (Nat.succ_pos k) ⟨hseq_adm.init.1, fun _ ↦ ?_⟩
        have hstep := hseq_adm.1 ⟨k, by omega⟩ (Nat.lt_succ_self (k + 1))
        have htop : (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).1 ++
            [(seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2] <+: η.mapLetter a :=
          hseq_adm.2 (Nat.succ_pos (k + 1))
        rw [hnil, List.nil_append] at htop
        rcases htop with ⟨t₁, ht₁⟩
        rcases hpref1 with ⟨t₂, ht₂⟩
        have h0 : (seq ⟨k + 1, Nat.lt_succ_self (k + 1)⟩).2 = a := by
          have := congrArg List.head? (ht₁.trans ht₂.symm)
          simpa using this
        have hidx : ((fun i : Fin (k + 1) ↦ seq i.castSucc)
            ⟨Nat.succ k - 1, Nat.sub_lt (Nat.succ_pos k) Nat.zero_lt_one⟩) =
            seq ⟨k, by omega⟩ := rfl
        rw [hidx, ← h0]
        exact hstep
    have hlen_n : n = η.admissibleLengthSum seq := by
      simpa [length_admissibleWord] using congrArg List.length hseq_eq
    omega
  refine ⟨⟨k, seq⟩, ⟨hseq_adm, hseq_ne, hseq_eq⟩, ?_⟩
  rintro ⟨k', seq'⟩ ⟨hseq'_adm, hseq'_ne, hseq'_eq⟩
  have hsum_eq' : n = η.admissibleLengthSum seq' := by
    simpa [length_admissibleWord] using congrArg List.length hseq'_eq
  have hlt_k' : n < (η.iterWord a (k' + 1)).length := by
    rw [hsum_eq']
    exact η.admissibleLengthSum_lt_iterWord (Nat.succ_pos k') hseq'_adm
  have hle_k' : (η.iterWord a k').length ≤ n := by
    obtain ⟨c, t, htop⟩ : ∃ c t, (seq' ⟨k', Nat.lt_succ_self k'⟩).1 = c :: t :=
      List.exists_cons_of_ne_nil hseq'_ne
    have hc_pref : [c] <+: (seq' ⟨k', Nat.lt_succ_self k'⟩).1 := ⟨t, by simp [htop]⟩
    have hm_pref_map : [c] <+: η.mapLetter a :=
      hc_pref.trans ((List.prefix_append _ _).trans (hseq'_adm.2 (Nat.succ_pos k')))
    have hc_eq : c = a := by
      rcases hm_pref_map with ⟨t₁, ht₁⟩
      rcases hpref1 with ⟨t₂, ht₂⟩
      have := congrArg List.head? (ht₁.trans ht₂.symm)
      simpa using this
    subst c
    have hexp_pref : η.iterWord a k' <+: (η.pow k').expand (seq' ⟨k', Nat.lt_succ_self k'⟩).1 := by
      rw [iterWord_def]
      exact (η.pow k').expand_prefix_of_prefix hc_pref
    have hle1 : (η.iterWord a k').length ≤
        ((η.pow k').expand (seq' ⟨k', Nat.lt_succ_self k'⟩).1).length := hexp_pref.length_le
    have hle2 : ((η.pow k').expand (seq' ⟨k', Nat.lt_succ_self k'⟩).1).length ≤
        η.admissibleLengthSum seq' := by
      rw [admissibleLengthSum_succ]
      exact Nat.le_add_right _ _
    omega
  have hk_eq : k' = k := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (η.iterWord a (k' + 1)).length ≤ (η.iterWord a k).length := hmono.monotone hlt
      omega
    · have : (η.iterWord a (k + 1)).length ≤ (η.iterWord a k').length := hmono.monotone hlt
      omega
  subst hk_eq
  have hsum_eq : η.admissibleLengthSum seq' = η.admissibleLengthSum seq := by
    have hlen₁ := congrArg List.length hseq'_eq
    have hlen₂ := congrArg List.length hseq_eq
    simp only [length_admissibleWord] at hlen₁ hlen₂
    omega
  have hseq_final : seq' = seq :=
    η.eq_of_isLetterAdmissibleSeq_sum_eq hseq'_adm hseq_adm hsum_eq
  subst hseq_final
  rfl

end RightFixedAndTheorem

section Witnesses

/-- The Fibonacci word morphism is a substitution. -/
theorem isSubstitution_fibonacci : fibonacci.IsSubstitution :=
  ⟨fun b ↦ by cases b <;> simp, false, isProlongable_fibonacci.2⟩

/-- The letter `false` is growing under `WordMorphism.fibonacci`. -/
theorem isGrowingLetter_fibonacci_false : fibonacci.IsGrowingLetter false :=
  isProlongable_fibonacci.2

/-- Length-`1` Fibonacci admissible witness for `n = 1`. -/
theorem dumontThomas_fibonacci_one :
    let seq : Fin 1 → List Bool × Bool := fun _ ↦ ([false], true)
    fibonacci.IsLetterAdmissibleSeq false seq ∧
      fibonacci.admissibleWord seq = [false] ∧
      fibonacci.admissibleLengthSum seq = 1 := by
  refine ⟨⟨fun _ h ↦ by omega, fun _ ↦ ⟨[], rfl⟩⟩, ?_, by simp [admissibleLengthSum_one]⟩
  simp [admissibleWord_one]

/-- Length-`2` Fibonacci admissible witness for `n = 2`. -/
theorem dumontThomas_fibonacci_two :
    let seq : Fin 2 → List Bool × Bool := ![([], false), ([false], true)]
    fibonacci.IsLetterAdmissibleSeq false seq ∧
      fibonacci.admissibleWord seq = [false, true] ∧
      fibonacci.admissibleLengthSum seq = 2 := by
  refine ⟨⟨fun i h ↦ ?_, fun _ ↦ ⟨[], rfl⟩⟩, ?_, ?_⟩
  · fin_cases i
    · exact ⟨[], rfl⟩
    · simp at h
  · simp [admissibleWord_succ, pow_one, expand_cons]
  · simp [admissibleLengthSum_def]

end Witnesses

end WordMorphism
