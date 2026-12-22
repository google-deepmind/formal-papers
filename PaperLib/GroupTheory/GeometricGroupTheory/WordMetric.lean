module

public import PaperLib.Algebra.Divisibility.Defs
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Geometry.Group.WordMetric

/-!
# Subset Word Lengths, Word Spheres, and Group Word Metrics

This module develops combinatorial and metric foundations of monoid subset word lengths, word
spheres, and left-invariant group word metrics:
- **Monoid subset words, word lengths, geodesic words, and word spheres**: `Monoid.IsWordOver`,
  `Monoid.setWordLength`, `Monoid.setWordLength_eq_wordLength`, `Monoid.IsGeodesicWord`,
  nontrivial witnesses over `Monoid.natZeroOneGenSet`, `Monoid.finsetWordsOfLength`,
  `Monoid.wordsProdOfLength`, and `Monoid.wordSphere`.
- **Symmetric generating sets, group word lengths, and Mathlib generator bridge**:
  `Group.IsSymmetricGeneratingSet`, `Group.symmUnit`, `Group.wordLength`, and
  `Group.Generators.wordLength_eq_groupWordLength` bridging Mathlib's
  `Group.Generators.wordLength` to `Group.wordLength`.
- **Group word metrics, discrete geodesics, and quasi-isometry invariance**: `Group.wordDist`,
  `Group.WithWordDist`, `Group.metricSpaceWithWordDist`, discrete isometric word geodesics, finite
  closed balls, and $(K, 0)$-quasi-isometry across mutually word-bounded generating sets.

## Main declarations

- `Monoid.IsWordOver`, `Monoid.setWordLength`, `Monoid.setWordLength_eq_wordLength`,
  `Monoid.IsGeodesicWord`, `Monoid.natZeroOneGenSet`,
  `Monoid.isGeodesicWord_natZeroOneGenSet_one`, `Monoid.not_isGeodesicWord_natZeroOneGenSet_zero`,
  `Monoid.finsetWordsOfLength`, `Monoid.wordsProdOfLength`, `Monoid.wordSphere`,
  `Monoid.mem_wordSphere_iff`.
- `Group.IsSymmetricGeneratingSet`, `Group.symmUnit`, `Group.wordLength`,
  `Group.Generators.wordLength_eq_groupWordLength`, `Group.exists_wordLength_le_mul_wordLength`.
- `Group.wordDist`, `Group.WithWordDist`, `Group.metricSpaceWithWordDist`,
  `Group.exists_isometric_geodesic_withWordDist`, `Group.wordDist_le_mul_of_subset_symmUnit_pow`,
  `Group.isQuasiIsometry_withWordDist_of_bounded`,
  `Group.isQuasiIsometric_withWordDist_of_bounded`.
-/

@[expose] public section

open scoped Pointwise

namespace Monoid

section SubsetWords
variable {M : Type*} [Monoid M]

/-- A list $w$ in a monoid $M$ is a word over $S \subseteq M$ representing $x \in M$ if every entry
of $w$ belongs to $S$ and $\prod w = x$. -/
def IsWordOver (S : Set M) (w : List M) (x : M) : Prop := (∀ a ∈ w, a ∈ S) ∧ w.prod = x

/-- Definitional unfolding of `Monoid.IsWordOver`. -/
lemma isWordOver_def (S : Set M) (w : List M) (x : M) :
    IsWordOver S w x = ((∀ a ∈ w, a ∈ S) ∧ w.prod = x) := rfl

/-- Logical characterization of `Monoid.IsWordOver`. -/
@[simp, grind =] lemma isWordOver_iff {S : Set M} {w : List M} {x : M} :
    IsWordOver S w x ↔ (∀ a ∈ w, a ∈ S) ∧ w.prod = x := Iff.rfl

/-- The empty word represents $1 \in M$ over any subset $S \subseteq M$. -/
lemma IsWordOver.nil (S : Set M) : IsWordOver S [] 1 :=
  ⟨fun _ ha ↦ (List.not_mem_nil ha).elim, List.prod_nil⟩

/-- A singleton word `[s]` with $s \in S$ represents $s$ over $S$. -/
lemma IsWordOver.singleton {S : Set M} {s : M} (hs : s ∈ S) : IsWordOver S [s] s :=
  ⟨fun _ ha ↦ (List.mem_singleton.mp ha) ▸ hs, List.prod_singleton⟩

/-- Prepending $s \in S$ to a word over $S$ representing $x$ represents $s x$. -/
lemma IsWordOver.cons {S : Set M} {s : M} (hs : s ∈ S) {w : List M} {x : M}
    (hw : IsWordOver S w x) : IsWordOver S (s :: w) (s * x) :=
  ⟨fun a ha ↦ (List.mem_cons.mp ha).elim (· ▸ hs) (hw.1 a), by rw [List.prod_cons, hw.2]⟩

/-- Concatenating words over $S$ representing $x$ and $y$ gives a word over $S$ representing
$x y$. -/
lemma IsWordOver.append {S : Set M} {w₁ w₂ : List M} {x y : M}
    (h₁ : IsWordOver S w₁ x) (h₂ : IsWordOver S w₂ y) : IsWordOver S (w₁ ++ w₂) (x * y) :=
  ⟨fun a ha ↦ (List.mem_append.mp ha).elim (h₁.1 a) (h₂.1 a),
    by rw [List.prod_append, h₁.2, h₂.2]⟩

/-- Monotonicity of `Monoid.IsWordOver` in the generating subset. -/
lemma IsWordOver.mono {S T : Set M} (hST : S ⊆ T) {w : List M} {x : M} (hw : IsWordOver S w x) :
    IsWordOver T w x := ⟨fun a ha ↦ hST (hw.1 a ha), hw.2⟩

/-- Every element represented by a word over $S$ lies in `Submonoid.closure S`. -/
lemma IsWordOver.mem_closure {S : Set M} {w : List M} {x : M} (hw : IsWordOver S w x) :
    x ∈ Submonoid.closure S :=
  hw.2 ▸ Submonoid.list_prod_mem _ fun a ha ↦ Submonoid.subset_closure (hw.1 a ha)

/-- An element $x \in M$ lies in `Submonoid.closure S` iff it is represented by a word over $S$. -/
theorem mem_closure_iff_exists_isWordOver {S : Set M} {x : M} :
    x ∈ Submonoid.closure S ↔ ∃ w : List M, IsWordOver S w x := by
  refine ⟨fun hx ↦ ?_, fun ⟨_, hw⟩ ↦ hw.mem_closure⟩
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact ⟨[y], IsWordOver.singleton hy⟩
  | one => exact ⟨[], IsWordOver.nil S⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    obtain ⟨w₁, hw₁⟩ := ih₁; obtain ⟨w₂, hw₂⟩ := ih₂; exact ⟨w₁ ++ w₂, hw₁.append hw₂⟩

/-- An element $x \in M$ lies in $S^n$ iff $x$ is represented by a length-$n$ word over $S$. -/
theorem mem_pow_iff_exists_isWordOver {S : Set M} {n : ℕ} {x : M} :
    x ∈ S ^ n ↔ ∃ w : List M, IsWordOver S w x ∧ w.length = n := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Set.mem_one]
    refine ⟨fun hx ↦ ⟨[], hx ▸ IsWordOver.nil S, rfl⟩, fun ⟨w, hw, hlen⟩ ↦ ?_⟩
    rw [List.eq_nil_of_length_eq_zero hlen] at hw; simpa using hw.2.symm
  | succ n ih =>
    rw [pow_succ']; refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, y, hy, rfl⟩; obtain ⟨w, hw, hlen⟩ := ih.mp hy
      exact ⟨s :: w, hw.cons hs, by simp [hlen]⟩
    · rintro ⟨w, hw, hlen⟩; cases w with
      | nil => simp at hlen
      | cons s w' =>
        exact ⟨s, hw.1 s List.mem_cons_self, w'.prod,
          ih.mpr ⟨w', ⟨fun a ha ↦ hw.1 a (List.mem_cons_of_mem s ha), rfl⟩, Nat.succ.inj hlen⟩,
          by simpa using hw.2⟩

/-- The monoid subset word length $\ell_S^{\mathrm{mon}}(x) \in \mathbb{N}$ of $x \in M$ over
$S \subseteq M$, defaulting to $0$ when $x \notin \langle S \rangle_{\mathrm{mon}}$. -/
noncomputable def setWordLength (S : Set M) (x : M) : ℕ :=
  sInf {n : ℕ | ∃ w : List M, IsWordOver S w x ∧ w.length = n}

/-- Definitional unfolding of `Monoid.setWordLength`. -/
lemma setWordLength_def (S : Set M) (x : M) :
    setWordLength S x = sInf {n : ℕ | ∃ w : List M, IsWordOver S w x ∧ w.length = n} := rfl

/-- Subset word length over $S$ coincides with `Monoid.wordLength` along `Subtype.val : S → M`. -/
theorem setWordLength_eq_wordLength (S : Set M) (x : M) :
    setWordLength S x = Monoid.wordLength (Subtype.val : S → M) x := by
  rw [setWordLength_def, wordLength_def]; congr 1; ext n; constructor
  · rintro ⟨w, ⟨hwS, hprod⟩, hlen⟩; refine ⟨w.pmap Subtype.mk hwS, ?_, by simp [hlen]⟩
    rw [isWordRep_iff, List.map_pmap, List.pmap_eq_map, List.map_id', hprod]
  · rintro ⟨u, hu, hlen⟩
    refine ⟨u.map Subtype.val, ⟨?_, (isWordRep_iff _ _ _).mp hu⟩, by simp [hlen]⟩
    rintro a ha; rcases List.mem_map.mp ha with ⟨s, _, rfl⟩; exact s.property

/-- Every word over $S$ representing $x$ has length at least `Monoid.setWordLength S x`. -/
lemma setWordLength_le_length {S : Set M} {w : List M} {x : M} (hw : IsWordOver S w x) :
    setWordLength S x ≤ w.length := Nat.sInf_le ⟨w, hw, rfl⟩

/-- The identity element $1 \in M$ has monoid subset word length $0$. -/
@[simp, grind =] lemma setWordLength_one (S : Set M) : setWordLength S 1 = 0 :=
  Nat.le_zero.mp (setWordLength_le_length (IsWordOver.nil S))

/-- Outside `Submonoid.closure S`, `Monoid.setWordLength S x` takes the default value $0$. -/
lemma setWordLength_eq_zero_of_notMem_closure {S : Set M} {x : M}
    (hx : x ∉ Submonoid.closure S) : setWordLength S x = 0 := by
  have hempty : {n : ℕ | ∃ w : List M, IsWordOver S w x ∧ w.length = n} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨w, hw, _⟩ ↦ hx hw.mem_closure
  rw [setWordLength_def, hempty, Nat.sInf_empty]

/-- Every $x \in \langle S \rangle_{\mathrm{mon}}$ is represented by a word over $S$ of length
`Monoid.setWordLength S x`. -/
theorem exists_isWordOver_length_eq_setWordLength {S : Set M} {x : M}
    (hx : x ∈ Submonoid.closure S) :
    ∃ w : List M, IsWordOver S w x ∧ w.length = setWordLength S x :=
  let ⟨w₀, hw₀⟩ := mem_closure_iff_exists_isWordOver.mp hx
  Nat.sInf_mem (s := {n : ℕ | ∃ w : List M, IsWordOver S w x ∧ w.length = n})
    ⟨w₀.length, w₀, hw₀, rfl⟩

/-- For $x \in \langle S \rangle_{\mathrm{mon}}$, $\ell_S^{\mathrm{mon}}(x) = 0$ holds iff
$x = 1$. -/
lemma setWordLength_eq_zero_iff_of_mem_closure {S : Set M} {x : M}
    (hx : x ∈ Submonoid.closure S) : setWordLength S x = 0 ↔ x = 1 := by
  refine ⟨fun h0 ↦ ?_, fun hx1 ↦ hx1 ▸ setWordLength_one S⟩
  obtain ⟨w, hw, hlen⟩ := exists_isWordOver_length_eq_setWordLength hx
  rw [List.eq_nil_of_length_eq_zero (hlen.trans h0)] at hw; simpa using hw.2.symm

/-- Every generator $s \in S$ satisfies `Monoid.setWordLength S s ≤ 1`. -/
lemma setWordLength_le_one_of_mem {S : Set M} {s : M} (hs : s ∈ S) : setWordLength S s ≤ 1 :=
  setWordLength_le_length (IsWordOver.singleton hs)

/-- Subadditivity of `Monoid.setWordLength` on `Submonoid.closure S`. -/
theorem setWordLength_mul_le {S : Set M} {x y : M}
    (hx : x ∈ Submonoid.closure S) (hy : y ∈ Submonoid.closure S) :
    setWordLength S (x * y) ≤ setWordLength S x + setWordLength S y := by
  obtain ⟨w₁, hw₁, hlen₁⟩ := exists_isWordOver_length_eq_setWordLength hx
  obtain ⟨w₂, hw₂, hlen₂⟩ := exists_isWordOver_length_eq_setWordLength hy
  exact (setWordLength_le_length (hw₁.append hw₂)).trans_eq (by simp [hlen₁, hlen₂])

/-- Global subadditivity of `Monoid.setWordLength` when `Submonoid.closure S = ⊤`. -/
lemma setWordLength_mul_le_of_closure_eq_top {S : Set M} (hS : Submonoid.closure S = ⊤)
    (x y : M) : setWordLength S (x * y) ≤ setWordLength S x + setWordLength S y :=
  setWordLength_mul_le (hS ▸ Submonoid.mem_top x) (hS ▸ Submonoid.mem_top y)

/-- A word $w$ in $M$ is geodesic over $S \subseteq M$ if $w \in S^*$ and
$|w| = \ell_S^{\mathrm{mon}}(\prod w)$. -/
def IsGeodesicWord (S : Set M) (w : List M) : Prop :=
  (∀ a ∈ w, a ∈ S) ∧ w.length = setWordLength S w.prod

/-- Definitional unfolding of `Monoid.IsGeodesicWord`. -/
lemma isGeodesicWord_def (S : Set M) (w : List M) :
    IsGeodesicWord S w = ((∀ a ∈ w, a ∈ S) ∧ w.length = setWordLength S w.prod) := rfl

/-- Logical characterization of `Monoid.IsGeodesicWord`. -/
@[simp, grind =] lemma isGeodesicWord_iff {S : Set M} {w : List M} :
    IsGeodesicWord S w ↔ (∀ a ∈ w, a ∈ S) ∧ w.length = setWordLength S w.prod := Iff.rfl

/-- The empty word is geodesic over any subset $S \subseteq M$. -/
lemma IsGeodesicWord.nil (S : Set M) : IsGeodesicWord S [] :=
  ⟨fun _ ha ↦ (List.not_mem_nil ha).elim, by simp⟩

end SubsetWords

section GeodesicWitnesses

/-- The two-element generating set $\{0, 1\}$ on `Multiplicative ℕ`. -/
def natZeroOneGenSet : Set (Multiplicative ℕ) :=
  {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1}

/-- Definitional unfolding of `Monoid.natZeroOneGenSet`. -/
lemma natZeroOneGenSet_def :
    natZeroOneGenSet = {Multiplicative.ofAdd 0, Multiplicative.ofAdd 1} := rfl

/-- Membership criterion for `Monoid.natZeroOneGenSet`. -/
@[simp, grind =] lemma mem_natZeroOneGenSet {x : Multiplicative ℕ} :
    x ∈ natZeroOneGenSet ↔ x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 := by
  simp [natZeroOneGenSet_def]

/-- Finiteness of `Monoid.natZeroOneGenSet`. -/
lemma finite_natZeroOneGenSet : natZeroOneGenSet.Finite := by
  rw [natZeroOneGenSet_def]; exact (Set.finite_singleton _).insert _

/-- Positive witness: `[Multiplicative.ofAdd 1]` is a geodesic word over
`Monoid.natZeroOneGenSet` in the nontrivial monoid `Multiplicative ℕ`. -/
theorem isGeodesicWord_natZeroOneGenSet_one :
    IsGeodesicWord natZeroOneGenSet [Multiplicative.ofAdd 1] := by
  refine ⟨by simp, ?_⟩
  rw [List.length_singleton, List.prod_singleton]
  refine le_antisymm ?_ (setWordLength_le_one_of_mem (by simp))
  by_contra! hlt
  have h0 : setWordLength natZeroOneGenSet (Multiplicative.ofAdd 1) = 0 := Nat.lt_one_iff.mp hlt
  have hcl : Multiplicative.ofAdd 1 ∈ Submonoid.closure natZeroOneGenSet :=
    Submonoid.subset_closure (by simp)
  have heq := (setWordLength_eq_zero_iff_of_mem_closure hcl).mp h0
  exact one_ne_zero (Multiplicative.ofAdd.injective (heq.trans ofAdd_zero.symm))

/-- Negative witness: `[Multiplicative.ofAdd 0]` is not a geodesic word over
`Monoid.natZeroOneGenSet` in the nontrivial monoid `Multiplicative ℕ`. -/
theorem not_isGeodesicWord_natZeroOneGenSet_zero :
    ¬ IsGeodesicWord natZeroOneGenSet [Multiplicative.ofAdd 0] := fun h ↦ by
  have hlen := h.2
  rw [List.length_singleton, List.prod_singleton, ofAdd_zero, setWordLength_one] at hlen
  exact one_ne_zero hlen

end GeodesicWitnesses

section WordSphere

/-- The finite set $O^n$ of all lists of length $n$ with entries in a finite set $O$. -/
def finsetWordsOfLength {α : Type*} (O : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (O ×ˢ finsetWordsOfLength O n).map
      ⟨fun p ↦ p.1 :: p.2, fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

/-- Membership in `Monoid.finsetWordsOfLength O n` holds iff all entries lie in $O$ and
`w.length = n`. -/
@[simp, grind =] lemma mem_finsetWordsOfLength {α : Type*} {O : Finset α} {n : ℕ} {w : List α} :
    w ∈ finsetWordsOfLength O n ↔ (∀ s ∈ w, s ∈ O) ∧ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [finsetWordsOfLength, Finset.mem_singleton, List.length_eq_zero_iff]
    exact ⟨by rintro rfl; simp, fun h ↦ h.2⟩
  | succ n ih =>
    cases w with
    | nil => simp [finsetWordsOfLength]
    | cons a l =>
      rw [finsetWordsOfLength, Finset.mem_map]; refine ⟨?_, ?_⟩
      · rintro ⟨⟨s, w'⟩, hsw, h⟩; injection h with hs hw; subst hs hw
        rw [Finset.mem_product, ih] at hsw
        exact ⟨fun x hx ↦ (List.mem_cons.mp hx).elim (· ▸ hsw.1) (hsw.2.1 _),
          by rw [List.length_cons, hsw.2.2]⟩
      · rintro ⟨hl, hlen⟩
        exact ⟨(a, l), Finset.mem_product.mpr ⟨hl a List.mem_cons_self,
          ih.mpr ⟨fun x hx ↦ hl x (List.mem_cons_of_mem a hx), Nat.succ.inj hlen⟩⟩, rfl⟩

variable {M : Type*} [Monoid M] [DecidableEq M]

/-- The finite set $\Pi(O^n)$ of products of length-$n$ words over $O \subseteq M$. -/
def wordsProdOfLength (O : Finset M) (n : ℕ) : Finset M :=
  (finsetWordsOfLength O n).image List.prod

/-- Definitional unfolding of `Monoid.wordsProdOfLength`. -/
lemma wordsProdOfLength_def (O : Finset M) (n : ℕ) :
    wordsProdOfLength O n = (finsetWordsOfLength O n).image List.prod := rfl

/-- Membership in `Monoid.wordsProdOfLength O n` holds iff $g$ is represented by a length-$n$
word over $O$. -/
@[simp] lemma mem_wordsProdOfLength_iff {O : Finset M} {n : ℕ} {g : M} :
    g ∈ wordsProdOfLength O n ↔ ∃ w : List M, IsWordOver (O : Set M) w g ∧ w.length = n := by
  simp only [wordsProdOfLength_def, Finset.mem_image, mem_finsetWordsOfLength, isWordOver_iff,
    Finset.mem_coe]
  exact ⟨fun ⟨w, ⟨hw, hlen⟩, hprod⟩ ↦ ⟨w, ⟨hw, hprod⟩, hlen⟩,
    fun ⟨w, ⟨hw, hprod⟩, hlen⟩ ↦ ⟨w, ⟨hw, hlen⟩, hprod⟩⟩

/-- The word sphere $\Sigma_O(n)$ of radius $n$ over a finite subset $O \subseteq M$. -/
def wordSphere (O : Finset M) (n : ℕ) : Finset M :=
  wordsProdOfLength O n \ (Finset.range n).biUnion (wordsProdOfLength O)

/-- Definitional unfolding of `Monoid.wordSphere`. -/
lemma wordSphere_def (O : Finset M) (n : ℕ) :
    wordSphere O n = wordsProdOfLength O n \ (Finset.range n).biUnion (wordsProdOfLength O) := rfl

/-- Membership in `Monoid.wordSphere O n` holds iff $g \in \langle O \rangle_{\mathrm{mon}}$ and
$\ell_O^{\mathrm{mon}}(g) = n$. -/
@[simp, grind =] theorem mem_wordSphere_iff {O : Finset M} {n : ℕ} {g : M} :
    g ∈ wordSphere O n ↔ g ∈ Submonoid.closure (O : Set M) ∧ setWordLength (O : Set M) g = n := by
  simp only [wordSphere_def, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_range,
    mem_wordsProdOfLength_iff, not_exists, not_and]
  refine ⟨?_, fun ⟨hcl, heq⟩ ↦ heq ▸ ⟨exists_isWordOver_length_eq_setWordLength hcl,
    fun m hm _ hw hlen ↦ hm.not_ge (hlen ▸ setWordLength_le_length hw)⟩⟩
  rintro ⟨⟨w, hw, rfl⟩, hmin⟩; have hcl := hw.mem_closure
  refine ⟨hcl, le_antisymm (setWordLength_le_length hw) ?_⟩; by_contra! hlt
  obtain ⟨w₀, hw₀, hlen₀⟩ := exists_isWordOver_length_eq_setWordLength hcl
  exact hmin (setWordLength (O : Set M) g) hlt w₀ hw₀ hlen₀

end WordSphere

end Monoid

namespace Group

section SymmetricGeneratingSet
variable {G : Type*} [Group G]

/-- A subset $S \subseteq G$ of a group $G$ is a symmetric generating set if $S^{-1} = S$ and
$\langle S \rangle = G$. -/
def IsSymmetricGeneratingSet (S : Set G) : Prop := S⁻¹ = S ∧ Subgroup.closure S = ⊤

/-- Definitional unfolding of `Group.IsSymmetricGeneratingSet`. -/
lemma isSymmetricGeneratingSet_def (S : Set G) :
    IsSymmetricGeneratingSet S = (S⁻¹ = S ∧ Subgroup.closure S = ⊤) := rfl

/-- Logical characterization of `Group.IsSymmetricGeneratingSet`. -/
@[simp, grind =] lemma isSymmetricGeneratingSet_iff {S : Set G} :
    IsSymmetricGeneratingSet S ↔ S⁻¹ = S ∧ Subgroup.closure S = ⊤ := Iff.rfl

/-- Symmetry $S^{-1} = S$ of a symmetric generating set. -/
lemma IsSymmetricGeneratingSet.inv_eq {S : Set G} (hS : IsSymmetricGeneratingSet S) : S⁻¹ = S :=
  hS.1

/-- Inversion closure of a symmetric generating set. -/
lemma IsSymmetricGeneratingSet.inv_mem {S : Set G} (hS : IsSymmetricGeneratingSet S)
    {s : G} (hs : s ∈ S) : s⁻¹ ∈ S := hS.inv_eq ▸ Set.inv_mem_inv.mpr hs

/-- Subgroup generation `Subgroup.closure S = ⊤` of a symmetric generating set. -/
lemma IsSymmetricGeneratingSet.closure_eq_top {S : Set G} (hS : IsSymmetricGeneratingSet S) :
    Subgroup.closure S = ⊤ := hS.2

/-- The ambient set `Set.univ` is a symmetric generating set of any group $G$. -/
theorem IsSymmetricGeneratingSet.univ : IsSymmetricGeneratingSet (Set.univ : Set G) :=
  ⟨Set.inv_univ, Subgroup.closure_univ⟩

/-- Symmetric generating sets are preserved under multiplicative group isomorphisms. -/
theorem IsSymmetricGeneratingSet.image_mulEquiv {S : Set G} (hS : IsSymmetricGeneratingSet S)
    {H : Type*} [Group H] (e : G ≃* H) : IsSymmetricGeneratingSet (e '' S) := by
  refine ⟨?_, eq_top_iff.mpr fun y _ ↦ ?_⟩
  · ext y; simp only [Set.mem_inv, Set.mem_image]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x⁻¹, hS.inv_mem hx, by rw [map_inv, hxy, inv_inv]⟩,
      fun ⟨x, hx, hy⟩ ↦ ⟨x⁻¹, hS.inv_mem hx, by rw [map_inv, hy]⟩⟩
  · have hmap : ∀ x ∈ Subgroup.closure S, e x ∈ Subgroup.closure (e '' S) := fun x hx ↦ by
      induction hx using Subgroup.closure_induction with
      | mem z hz => exact Subgroup.subset_closure ⟨z, hz, rfl⟩
      | one => rw [map_one]; exact Subgroup.one_mem _
      | mul _ _ _ _ ih₁ ih₂ => rw [map_mul]; exact Subgroup.mul_mem _ ih₁ ih₂
      | inv _ _ ih => rw [map_inv]; exact Subgroup.inv_mem _ ih
    simpa only [e.apply_symm_apply] using hmap (e.symm y) (hS.closure_eq_top ▸ Subgroup.mem_top _)

/-- In any nontrivial group, the empty set is not a symmetric generating set. -/
theorem not_isSymmetricGeneratingSet_empty [Nontrivial G] :
    ¬ IsSymmetricGeneratingSet (∅ : Set G) := fun ⟨_, htop⟩ ↦ by
  rw [Subgroup.closure_empty] at htop; obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (Subgroup.mem_bot.mp (htop ▸ Subgroup.mem_top g))

/-- Standard finite symmetric generating set $\{\pm 1\}$ of `Multiplicative ℤ`. -/
def intSymmetricGenSet : Set (Multiplicative ℤ) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)}

/-- Definitional unfolding of `Group.intSymmetricGenSet`. -/
lemma intSymmetricGenSet_def :
    intSymmetricGenSet = {Multiplicative.ofAdd 1, Multiplicative.ofAdd (-1)} := rfl

/-- Membership criterion for `Group.intSymmetricGenSet`. -/
@[simp, grind =] lemma mem_intSymmetricGenSet {x : Multiplicative ℤ} :
    x ∈ intSymmetricGenSet ↔ x = Multiplicative.ofAdd 1 ∨ x = Multiplicative.ofAdd (-1) := by
  simp [intSymmetricGenSet_def]

/-- Finiteness of `Group.intSymmetricGenSet`. -/
theorem intSymmetricGenSet_finite : intSymmetricGenSet.Finite := by
  rw [intSymmetricGenSet_def]; exact (Set.finite_singleton _).insert _

/-- Positive witness: `Group.intSymmetricGenSet` is a symmetric generating set of
`Multiplicative ℤ`. -/
theorem isSymmetricGeneratingSet_intSymmetricGenSet :
    IsSymmetricGeneratingSet intSymmetricGenSet := by
  refine ⟨?_, eq_top_iff.mpr fun x _ ↦ ?_⟩
  · ext x; simp only [Set.mem_inv, mem_intSymmetricGenSet]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [← inv_inv x, h1, ← ofAdd_neg]))
        (fun h1 ↦ Or.inl (by rw [← inv_inv x, h1, ← ofAdd_neg, neg_neg])),
      fun h ↦ h.elim (fun h1 ↦ Or.inr (by rw [h1, ← ofAdd_neg]))
        (fun h1 ↦ Or.inl (by rw [h1, ← ofAdd_neg, neg_neg]))⟩
  · have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure intSymmetricGenSet :=
      Subgroup.subset_closure (by simp)
    have hpow : (Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd x = x := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    exact hpow ▸ Subgroup.zpow_mem _ h1 (Multiplicative.toAdd x)

end SymmetricGeneratingSet

section SymmUnitAndWordLength
variable {G : Type*} [Group G]

/-- Unital symmetrization $\widetilde{A} = A \cup A^{-1} \cup \{1\}$ of a subset $A \subseteq G$. -/
def symmUnit (A : Set G) : Set G := A ∪ A⁻¹ ∪ {1}

/-- Definitional unfolding of `Group.symmUnit`. -/
lemma symmUnit_def (A : Set G) : symmUnit A = A ∪ A⁻¹ ∪ {1} := rfl

/-- Membership criterion for `Group.symmUnit A`. -/
@[simp, grind =] lemma mem_symmUnit_iff {A : Set G} {g : G} :
    g ∈ symmUnit A ↔ g ∈ A ∨ g⁻¹ ∈ A ∨ g = 1 := by
  simp only [symmUnit_def, Set.mem_union, Set.mem_inv, Set.mem_singleton_iff, or_assoc]

/-- The identity element $1 \in G$ lies in `Group.symmUnit A`. -/
lemma one_mem_symmUnit (A : Set G) : (1 : G) ∈ symmUnit A := by simp

/-- Every subset $A \subseteq G$ is contained in `Group.symmUnit A`. -/
lemma subset_symmUnit (A : Set G) : A ⊆ symmUnit A := fun _ hg ↦ mem_symmUnit_iff.mpr (Or.inl hg)

/-- Inversion closure of `Group.symmUnit A`. -/
lemma inv_mem_symmUnit_of_mem {A : Set G} {g : G} (hg : g ∈ symmUnit A) : g⁻¹ ∈ symmUnit A := by
  rcases mem_symmUnit_iff.mp hg with hA | hinv | rfl
  · exact mem_symmUnit_iff.mpr (Or.inr (Or.inl (by simpa using hA)))
  · exact mem_symmUnit_iff.mpr (Or.inl hinv)
  · simp

/-- Pointwise inversion fixes `Group.symmUnit A`. -/
@[simp] lemma inv_symmUnit (A : Set G) : (symmUnit A)⁻¹ = symmUnit A := by
  ext g; exact ⟨fun hg ↦ by simpa using inv_mem_symmUnit_of_mem (Set.mem_inv.mp hg),
    fun hg ↦ Set.mem_inv.mpr (inv_mem_symmUnit_of_mem hg)⟩

/-- Pointwise powers of `Group.symmUnit A` form an increasing filtration for $m \le n$. -/
theorem symmUnit_pow_mono {A : Set G} {m n : ℕ} (hmn : m ≤ n) :
    symmUnit A ^ m ⊆ symmUnit A ^ n :=
  Set.pow_subset_pow_right (one_mem_symmUnit A) hmn

/-- For any subset $A \subseteq G$, `Submonoid.closure (symmUnit A)` and `Subgroup.closure A` have
the same carrier set. -/
theorem submonoid_closure_symmUnit_eq_subgroup_closure (A : Set G) :
    (Submonoid.closure (symmUnit A) : Set G) = (Subgroup.closure A : Set G) := by
  apply Set.Subset.antisymm
  · intro g hg; induction hg using Submonoid.closure_induction with
    | mem x hx =>
      rcases mem_symmUnit_iff.mp hx with hA | hinv | rfl
      · exact Subgroup.subset_closure hA
      · exact inv_inv x ▸ Subgroup.inv_mem _ (Subgroup.subset_closure hinv)
      · exact Subgroup.one_mem _
    | one => exact Subgroup.one_mem _
    | mul _ _ _ _ ih₁ ih₂ => exact Subgroup.mul_mem _ ih₁ ih₂
  · let H : Subgroup G :=
      { Submonoid.closure (symmUnit A) with
        inv_mem' := fun {x} hx ↦ by
          induction hx using Submonoid.closure_induction with
          | mem y hy => exact Submonoid.subset_closure (inv_mem_symmUnit_of_mem hy)
          | one => rw [inv_one]; exact Submonoid.one_mem _
          | mul _ _ _ _ ihy ihz => rw [mul_inv_rev]; exact Submonoid.mul_mem _ ihz ihy }
    exact (Subgroup.closure_le H).mpr fun _ ha ↦ Submonoid.subset_closure (subset_symmUnit A ha)

/-- The subgroup generated by `Group.symmUnit A` equals `Subgroup.closure A`. -/
@[simp] theorem closure_symmUnit_eq_closure (A : Set G) :
    Subgroup.closure (symmUnit A) = Subgroup.closure A := by
  refine le_antisymm ((Subgroup.closure_le _).mpr fun g hg ↦ ?_)
    (Subgroup.closure_mono (subset_symmUnit A))
  rw [← submonoid_closure_symmUnit_eq_subgroup_closure]; exact Submonoid.subset_closure hg

/-- An element $g \in G$ lies in `Subgroup.closure A` iff $g \in \widetilde{A}^k$ for some
$k \in \mathbb{N}$. -/
theorem mem_closure_iff_exists_mem_symmUnit_pow {A : Set G} {g : G} :
    g ∈ Subgroup.closure A ↔ ∃ k : ℕ, g ∈ symmUnit A ^ k := by
  rw [← SetLike.mem_coe, ← submonoid_closure_symmUnit_eq_subgroup_closure, SetLike.mem_coe,
    Monoid.mem_closure_iff_exists_isWordOver]
  exact ⟨fun ⟨w, hw⟩ ↦ ⟨w.length, Monoid.mem_pow_iff_exists_isWordOver.mpr ⟨w, hw, rfl⟩⟩,
    fun ⟨_, hk⟩ ↦ let ⟨w, hw, _⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hk; ⟨w, hw⟩⟩

/-- The group word length $|g|_A \in \mathbb{N}$ of $g \in G$ with respect to $A \subseteq G$,
defined as `Monoid.setWordLength (symmUnit A) g`. -/
noncomputable def wordLength (A : Set G) (g : G) : ℕ := Monoid.setWordLength (symmUnit A) g

/-- Definitional unfolding of `Group.wordLength`. -/
lemma wordLength_def (A : Set G) (g : G) : wordLength A g = Monoid.setWordLength (symmUnit A) g :=
  rfl

/-- The identity element $1 \in G$ has group word length $|1|_A = 0$. -/
@[simp, grind =] lemma wordLength_one (A : Set G) : wordLength A (1 : G) = 0 :=
  Monoid.setWordLength_one (symmUnit A)

private lemma wordLength_inv_le (A : Set G) (g : G) : wordLength A g⁻¹ ≤ wordLength A g := by
  by_cases hg : g ∈ Subgroup.closure A
  · have hg' : g ∈ Submonoid.closure (symmUnit A) := by
      rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hg'
    have hw_inv : Monoid.IsWordOver (symmUnit A) (w.reverse.map Inv.inv) g⁻¹ := by
      refine ⟨fun x hx ↦ ?_, by rw [List.map_reverse, ← List.prod_inv_reverse, hw.2]⟩
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact inv_mem_symmUnit_of_mem (hw.1 a (List.mem_reverse.mp ha))
    exact (Monoid.setWordLength_le_length hw_inv).trans_eq (by simp [hlen, wordLength_def])
  · have hginv : g⁻¹ ∉ Submonoid.closure (symmUnit A) := by
      rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, SetLike.mem_coe,
        inv_mem_iff]
    rw [wordLength_def, Monoid.setWordLength_eq_zero_of_notMem_closure hginv]; exact Nat.zero_le _

/-- Group word length is invariant under inversion: $|g^{-1}|_A = |g|_A$. -/
@[simp, grind =] theorem wordLength_inv (A : Set G) (g : G) : wordLength A g⁻¹ = wordLength A g :=
  le_antisymm (wordLength_inv_le A g) (by simpa only [inv_inv] using wordLength_inv_le A g⁻¹)

/-- Every element $g \in \widetilde{A}^k$ satisfies $|g|_A \le k$. -/
lemma wordLength_le_of_mem_symmUnit_pow {A : Set G} {k : ℕ} {g : G} (hg : g ∈ symmUnit A ^ k) :
    wordLength A g ≤ k := by
  obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hg
  exact hlen ▸ Monoid.setWordLength_le_length hw

/-- Every element $g \in \langle A \rangle$ lies in $\widetilde{A}^{|g|_A}$. -/
theorem mem_symmUnit_pow_wordLength_of_mem_closure {A : Set G} {g : G}
    (hg : g ∈ Subgroup.closure A) : g ∈ symmUnit A ^ wordLength A g := by
  have hg' : g ∈ Submonoid.closure (symmUnit A) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  exact Monoid.mem_pow_iff_exists_isWordOver.mpr
    (Monoid.exists_isWordOver_length_eq_setWordLength hg')

/-- When $\langle A \rangle = G$, every element $g \in G$ lies in $\widetilde{A}^{|g|_A}$. -/
theorem mem_symmUnit_pow_wordLength {A : Set G} (hA : Subgroup.closure A = ⊤) (g : G) :
    g ∈ symmUnit A ^ wordLength A g :=
  mem_symmUnit_pow_wordLength_of_mem_closure (hA ▸ Subgroup.mem_top g)

/-- If $g \in \langle A \rangle$ and $|g|_A \le k$, then $g \in \widetilde{A}^k$. -/
theorem mem_symmUnit_pow_of_wordLength_le {A : Set G} {g : G} {k : ℕ}
    (hg : g ∈ Subgroup.closure A) (hk : wordLength A g ≤ k) : g ∈ symmUnit A ^ k :=
  symmUnit_pow_mono hk (mem_symmUnit_pow_wordLength_of_mem_closure hg)

/-- For $g \in \langle A \rangle$, $|g|_A = 0$ holds if and only if $g = 1$. -/
theorem wordLength_eq_zero_iff {A : Set G} {g : G} (hg : g ∈ Subgroup.closure A) :
    wordLength A g = 0 ↔ g = 1 := by
  apply Monoid.setWordLength_eq_zero_iff_of_mem_closure
  rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]

/-- Every generator $a \in A$ satisfies $|a|_A \le 1$. -/
lemma wordLength_le_one_of_mem {A : Set G} {a : G} (ha : a ∈ A) : wordLength A a ≤ 1 :=
  Monoid.setWordLength_le_one_of_mem (subset_symmUnit A ha)

/-- Subadditivity of `Group.wordLength` on `Subgroup.closure A`. -/
theorem wordLength_mul_le_of_mem_closure {A : Set G} {g h : G}
    (hg : g ∈ Subgroup.closure A) (hh : h ∈ Subgroup.closure A) :
    wordLength A (g * h) ≤ wordLength A g + wordLength A h := by
  have hg' : g ∈ Submonoid.closure (symmUnit A) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  have hh' : h ∈ Submonoid.closure (symmUnit A) := by
    rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
  exact Monoid.setWordLength_mul_le hg' hh'

/-- Global subadditivity of `Group.wordLength` when $\langle A \rangle = G$. -/
theorem wordLength_mul_le {A : Set G} (hA : Subgroup.closure A = ⊤) (g h : G) :
    wordLength A (g * h) ≤ wordLength A g + wordLength A h :=
  wordLength_mul_le_of_mem_closure (hA ▸ Subgroup.mem_top g) (hA ▸ Subgroup.mem_top h)

private lemma isWordOver_symmUnit_range_of_wordProd {ι : Type*} (P : Generators G ι) :
    ∀ l : List (ι × Bool),
      Monoid.IsWordOver (symmUnit (Set.range P.val))
        (l.map fun p ↦ cond p.2 (P.val p.1) (P.val p.1)⁻¹) (P.wordProd l)
  | [] => by simp
  | (i, b) :: l => by
    rw [List.map_cons, P.wordProd_cons]
    refine (isWordOver_symmUnit_range_of_wordProd P l).cons ?_
    cases b
    · exact inv_mem_symmUnit_of_mem (subset_symmUnit _ ⟨i, rfl⟩)
    · exact subset_symmUnit _ ⟨i, rfl⟩

private lemma exists_wordProd_of_forall_mem_symmUnit_range {ι : Type*} (P : Generators G ι) :
    ∀ {w : List G}, (∀ a ∈ w, a ∈ symmUnit (Set.range P.val)) →
      ∃ l : List (ι × Bool), l.length ≤ w.length ∧ P.wordProd l = w.prod
  | [], _ => ⟨[], le_rfl, P.wordProd_nil⟩
  | a :: w, hw => by
    obtain ⟨l, hlen, hprod⟩ := exists_wordProd_of_forall_mem_symmUnit_range P
      (fun x hx ↦ hw x (List.mem_cons_of_mem a hx))
    rcases mem_symmUnit_iff.mp (hw a List.mem_cons_self) with ⟨i, rfl⟩ | ⟨i, hi⟩ | rfl
    · exact ⟨(i, true) :: l, Nat.succ_le_succ hlen,
        by rw [P.wordProd_cons, Bool.cond_true, hprod, List.prod_cons]⟩
    · refine ⟨(i, false) :: l, Nat.succ_le_succ hlen, ?_⟩
      rw [P.wordProd_cons, Bool.cond_false, hi, inv_inv, hprod, List.prod_cons]
    · exact ⟨l, hlen.trans (Nat.le_succ _), by rw [hprod, List.prod_cons, one_mul]⟩

/-- For any generating family `P : Group.Generators G ι`, Mathlib's `P.wordLength g` coincides
with `Group.wordLength (Set.range P.val) g`. -/
theorem Generators.wordLength_eq_groupWordLength {ι : Type*} (P : Generators G ι) (g : G) :
    P.wordLength g = Group.wordLength (Set.range P.val) g := by
  apply le_antisymm
  · have hcl : g ∈ Submonoid.closure (symmUnit (Set.range P.val)) := by
      rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, P.closure_eq_top]
      trivial
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
    obtain ⟨l, hl_len, hl_prod⟩ := exists_wordProd_of_forall_mem_symmUnit_range P hw.1
    exact (P.wordLength_le_iff g).mpr ⟨l, hl_len.trans_eq hlen, hl_prod.trans hw.2⟩
  · obtain ⟨l, hl_len, rfl⟩ := (P.wordLength_le_iff g).mp le_rfl
    exact (Monoid.setWordLength_le_length
      (isWordOver_symmUnit_range_of_wordProd P l)).trans ((List.length_map _).le.trans hl_len)

/-- For any symmetric subset $S \subseteq G$ ($S^{-1} = S$), $|g|_S = \ell_S^{\mathrm{mon}}(g)$ for
every $g \in G$. -/
theorem wordLength_eq_setWordLength_of_symm {S : Set G} (hSymm : S⁻¹ = S) (g : G) :
    wordLength S g = Monoid.setWordLength S g := by
  classical
  have hcl_sub : (Submonoid.closure S : Set G) = (Subgroup.closure S : Set G) := by
    rw [← Subgroup.coe_toSubmonoid, Subgroup.closure_toSubmonoid, hSymm, Set.union_self]
  by_cases hg : g ∈ Subgroup.closure S
  · have hgS : g ∈ Submonoid.closure S := by rwa [← SetLike.mem_coe, hcl_sub]
    have hgU : g ∈ Submonoid.closure (symmUnit S) := by
      rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
    obtain ⟨w₀, hw₀, hlen₀⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hgS
    refine le_antisymm (hlen₀ ▸ Monoid.setWordLength_le_length (hw₀.mono (subset_symmUnit S))) ?_
    obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hgU
    have hw' : Monoid.IsWordOver S (w.filter (· != 1)) g := by
      refine ⟨fun a ha ↦ ?_, (List.prod_filter_bne_one w).trans hw.2⟩
      obtain ⟨haw, hne⟩ := List.mem_filter.mp ha
      rcases mem_symmUnit_iff.mp (hw.1 a haw) with hS | hinv | rfl
      · exact hS
      · have haS : a⁻¹⁻¹ ∈ S⁻¹ := Set.inv_mem_inv.mpr hinv; rwa [inv_inv, hSymm] at haS
      · exact absurd rfl (bne_iff_ne.mp hne)
    exact (Monoid.setWordLength_le_length hw').trans ((List.length_filter_le _ w).trans hlen.le)
  · have hgS : g ∉ Submonoid.closure S := by rwa [← SetLike.mem_coe, hcl_sub]
    have hgU : g ∉ Submonoid.closure (symmUnit S) := by
      rwa [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure]
    rw [wordLength_def, Monoid.setWordLength_eq_zero_of_notMem_closure hgU,
      Monoid.setWordLength_eq_zero_of_notMem_closure hgS]

private lemma finite_pow_of_finite {S : Set G} (hS : S.Finite) : ∀ r : ℕ, (S ^ r).Finite
  | 0 => by rw [pow_zero]; exact Set.finite_one
  | r + 1 => by rw [pow_succ]; exact (finite_pow_of_finite hS r).mul hS

/-- When $A \subseteq G$ is a finite generating set of $G$, every closed word-length ball
$\{g \in G : |g|_A \le r\}$ ($r \in \mathbb{N}$) is finite. -/
theorem finite_setOf_wordLength_le {A : Set G} (hA : Subgroup.closure A = ⊤) (hAFin : A.Finite)
    (r : ℕ) : {g : G | wordLength A g ≤ r}.Finite := by
  have heq : {g : G | wordLength A g ≤ r} = symmUnit A ^ r := Set.ext fun g ↦
    ⟨fun hg ↦ mem_symmUnit_pow_of_wordLength_le (hA ▸ Subgroup.mem_top g) hg,
      wordLength_le_of_mem_symmUnit_pow⟩
  exact heq ▸ finite_pow_of_finite ((hAFin.union hAFin.inv).union (Set.finite_singleton 1)) r

private lemma symmUnit_pow_subset_of_subset_symmUnit_pow {A B : Set G} {m : ℕ}
    (hBA : B ⊆ symmUnit A ^ m) : ∀ r : ℕ, symmUnit B ^ r ⊆ symmUnit A ^ (max m 1 * r) := by
  have hsub : symmUnit B ⊆ symmUnit A ^ max m 1 := fun s hs ↦ by
    rcases mem_symmUnit_iff.mp hs with hB | hinv | rfl
    · exact symmUnit_pow_mono (le_max_left m 1) (hBA hB)
    · refine mem_symmUnit_pow_of_wordLength_le
        (inv_mem_iff.mp (mem_closure_iff_exists_mem_symmUnit_pow.mpr ⟨m, hBA hinv⟩)) ?_
      rw [← wordLength_inv]
      exact (wordLength_le_of_mem_symmUnit_pow (hBA hinv)).trans (le_max_left m 1)
    · exact symmUnit_pow_mono (Nat.zero_le _) (by simp [pow_zero])
  intro r; induction r with
  | zero => simp
  | succ r ih => rw [pow_succ, Nat.mul_succ, pow_add]; exact Set.mul_subset_mul ih hsub

private lemma wordLength_le_mul_of_subset_symmUnit_pow {A B : Set G} {m : ℕ}
    (hgenB : Subgroup.closure B = ⊤) (hBA : B ⊆ symmUnit A ^ m) (g : G) :
    wordLength A g ≤ max m 1 * wordLength B g :=
  wordLength_le_of_mem_symmUnit_pow (symmUnit_pow_subset_of_subset_symmUnit_pow hBA
    (wordLength B g) (mem_symmUnit_pow_wordLength hgenB g))

/-- If $A$ is a finite generating set of $G$ and $B$ generates $G$, there exists $K > 0$ in
$\mathbb{N}$ such that $|g|_B \le K |g|_A$ for all $g \in G$. -/
theorem exists_wordLength_le_mul_wordLength {A B : Set G}
    (hA : Subgroup.closure A = ⊤) (hAFin : A.Finite) (hB : Subgroup.closure B = ⊤) :
    ∃ K : ℕ, 0 < K ∧ ∀ g : G, wordLength B g ≤ K * wordLength A g := by
  classical
  let K : ℕ := max (hAFin.toFinset.sup (wordLength B)) 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAB : A ⊆ symmUnit B ^ K := fun a ha ↦
    mem_symmUnit_pow_of_wordLength_le (hB ▸ Subgroup.mem_top a)
      ((Finset.le_sup (f := wordLength B) (hAFin.mem_toFinset.mpr ha)).trans (le_max_left _ _))
  exact ⟨K, hK_pos, fun g ↦ by
    simpa only [Nat.max_eq_left hK_pos] using wordLength_le_mul_of_subset_symmUnit_pow hA hAB g⟩

end SymmUnitAndWordLength

section WithWordDistCarrier
variable {G : Type*}

/-- Type copy of a carrier $G$ carrying the left-invariant word metric `Group.wordDist A`. -/
@[ext] structure WithWordDist (A : Set G) where
  /-- Wraps an element $g \in G$ in `Group.WithWordDist A`. -/
  ofGroup ::
  /-- Extracts the underlying element of $G$. -/
  toGroup : G

/-- Unwrapping a wrapped element in `Group.WithWordDist A` recovers the element. -/
@[simp] lemma WithWordDist.toGroup_ofGroup {A : Set G} (g : G) :
    (WithWordDist.ofGroup (A := A) g).toGroup = g := rfl

/-- Re-wrapping `x.toGroup` in `Group.WithWordDist A` recovers `x`. -/
@[simp] lemma WithWordDist.ofGroup_toGroup {A : Set G} (x : WithWordDist A) :
    WithWordDist.ofGroup x.toGroup = x := rfl

/-- `Group.WithWordDist A` is inhabited by the wrapped identity element $1 \in G$. -/
instance instInhabitedWithWordDist (A : Set G) [One G] : Inhabited (WithWordDist A) :=
  ⟨.ofGroup 1⟩

/-- `Group.WithWordDist A` inherits nontriviality from $G$. -/
instance instNontrivialWithWordDist (A : Set G) [Nontrivial G] : Nontrivial (WithWordDist A) := by
  obtain ⟨g₁, g₂, hne⟩ := exists_pair_ne G
  exact ⟨.ofGroup g₁, .ofGroup g₂, fun h ↦ hne (congrArg WithWordDist.toGroup h)⟩

end WithWordDistCarrier

section WordDistAndMetric
variable {G : Type*} [Group G]

/-- The left-invariant group word distance $d_A(x, y) = |x^{-1} y|_A \in \mathbb{R}$ associated to a
subset $A \subseteq G$. -/
noncomputable def wordDist (A : Set G) (x y : G) : ℝ := (wordLength A (x⁻¹ * y) : ℝ)

/-- Definitional unfolding of `Group.wordDist`. -/
lemma wordDist_def (A : Set G) (x y : G) : wordDist A x y = (wordLength A (x⁻¹ * y) : ℝ) := rfl

/-- Self-distance under `Group.wordDist` vanishes. -/
@[simp, grind =] lemma wordDist_self (A : Set G) (x : G) : wordDist A x x = 0 := by
  simp [wordDist_def]

/-- Nonnegativity of `Group.wordDist`. -/
lemma wordDist_nonneg (A : Set G) (x y : G) : 0 ≤ wordDist A x y := Nat.cast_nonneg _

/-- Symmetry of `Group.wordDist`. -/
lemma wordDist_comm (A : Set G) (x y : G) : wordDist A x y = wordDist A y x := by
  rw [wordDist_def, wordDist_def, ← wordLength_inv A (x⁻¹ * y), mul_inv_rev, inv_inv]

/-- Left-multiplication invariance of `Group.wordDist`. -/
@[simp, grind =] lemma wordDist_mul_left (A : Set G) (z x y : G) :
    wordDist A (z * x) (z * y) = wordDist A x y := by
  rw [wordDist_def, wordDist_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- Triangle inequality for `Group.wordDist` when $\langle A \rangle = G$. -/
theorem wordDist_triangle {A : Set G} (hA : Subgroup.closure A = ⊤) (x y z : G) :
    wordDist A x z ≤ wordDist A x y + wordDist A y z := by
  rw [wordDist_def, wordDist_def, wordDist_def]
  have hmul : x⁻¹ * z = (x⁻¹ * y) * (y⁻¹ * z) := by simp [mul_assoc]
  exact_mod_cast (hmul ▸ wordLength_mul_le hA (x⁻¹ * y) (y⁻¹ * z))

/-- If $\langle B \rangle = G$ and $B \subseteq \widetilde{A}^m$, then
$d_A(x, y) \le \max(m, 1) d_B(x, y)$ for all $x, y \in G$. -/
theorem wordDist_le_mul_of_subset_symmUnit_pow {A B : Set G} {m : ℕ}
    (hgenB : Subgroup.closure B = ⊤) (hBA : B ⊆ symmUnit A ^ m) (x y : G) :
    wordDist A x y ≤ (max m 1 : ℕ) * wordDist B x y := by
  rw [wordDist_def, wordDist_def]
  exact_mod_cast wordLength_le_mul_of_subset_symmUnit_pow hgenB hBA (x⁻¹ * y)

/-- Explicit `MetricSpace` structure on `Group.WithWordDist A` induced by a generating subset
$A \subseteq G$ satisfying $\langle A \rangle = G$. -/
@[instance_reducible]
noncomputable def metricSpaceWithWordDist {A : Set G} (hA : Subgroup.closure A = ⊤) :
    MetricSpace (WithWordDist A) where
  dist x y := wordDist A x.toGroup y.toGroup
  dist_self x := wordDist_self A x.toGroup
  dist_comm x y := wordDist_comm A x.toGroup y.toGroup
  dist_triangle x y z := wordDist_triangle hA x.toGroup y.toGroup z.toGroup
  eq_of_dist_eq_zero {x y} h := by
    rw [wordDist_def, Nat.cast_eq_zero] at h
    exact WithWordDist.ext
      (inv_mul_eq_one.mp ((wordLength_eq_zero_iff (hA ▸ Subgroup.mem_top _)).mp h))

/-- Typeclass `MetricSpace` instance on `Group.WithWordDist A` under
`[Fact (Subgroup.closure A = ⊤)]`. -/
noncomputable instance instMetricSpaceWithWordDist {A : Set G}
    [hA : Fact (Subgroup.closure A = ⊤)] : MetricSpace (WithWordDist A) :=
  metricSpaceWithWordDist hA.out

/-- Distance in `Group.WithWordDist A` evaluates `Group.wordDist A` on underlying group
elements. -/
@[simp, grind =] lemma dist_withWordDist {A : Set G} [Fact (Subgroup.closure A = ⊤)]
    (x y : WithWordDist A) : dist x y = wordDist A x.toGroup y.toGroup := rfl

/-- Discrete isometric word geodesics in `Group.WithWordDist A`: partial products of a minimal word
over $\widetilde{A}$ for $x^{-1} y$ trace an isometric discrete geodesic from $x$ to $y$. -/
theorem exists_isometric_geodesic_withWordDist {A : Set G} [hA : Fact (Subgroup.closure A = ⊤)]
    (x y : WithWordDist A) :
    ∃ γ : ℕ → WithWordDist A, γ 0 = x ∧ γ (wordLength A (x.toGroup⁻¹ * y.toGroup)) = y ∧
      ∀ i ≤ wordLength A (x.toGroup⁻¹ * y.toGroup),
        ∀ j ≤ wordLength A (x.toGroup⁻¹ * y.toGroup), dist (γ i) (γ j) = |(i : ℝ) - (j : ℝ)| := by
  set n := wordLength A (x.toGroup⁻¹ * y.toGroup)
  have hcl : x.toGroup⁻¹ * y.toGroup ∈ Submonoid.closure (symmUnit A) := by
    rw [← SetLike.mem_coe, submonoid_closure_symmUnit_eq_subgroup_closure, hA.out]; trivial
  obtain ⟨w, hw, hlen⟩ := Monoid.exists_isWordOver_length_eq_setWordLength hcl
  have hlen' : w.length = n := hlen
  let γ : ℕ → WithWordDist A := fun i ↦ .ofGroup (x.toGroup * (w.take i).prod)
  have hγ0 : γ 0 = x := by ext; simp [γ]
  have hγn : γ n = y := by
    ext; change x.toGroup * (w.take n).prod = y.toGroup
    rw [← hlen', List.take_length, hw.2, mul_inv_cancel_left]
  have hstep_le : ∀ {i j : ℕ}, i ≤ j → j ≤ n →
      wordLength A ((γ i).toGroup⁻¹ * (γ j).toGroup) ≤ j - i := fun {i j} hij hjn ↦ by
    let sub := (w.drop i).take (j - i)
    have htake : w.take j = w.take i ++ sub := by
      have hij_eq : j = i + (j - i) := (Nat.add_sub_of_le hij).symm; rw [hij_eq, List.take_add]
    have hrel : (γ i).toGroup⁻¹ * (γ j).toGroup = sub.prod := by
      simp only [γ, mul_inv_rev, mul_assoc, inv_mul_cancel_left, htake, List.prod_append]
    have hsub_len : sub.length = j - i := by rw [List.length_take, List.length_drop, hlen']; omega
    rw [hrel]; exact hsub_len ▸ Monoid.setWordLength_le_length
      ⟨fun a ha ↦ hw.1 a (List.mem_of_mem_drop (List.mem_of_mem_take ha)), rfl⟩
  have hstep_eq : ∀ {i j : ℕ}, i ≤ j → j ≤ n → dist (γ i) (γ j) = (j : ℝ) - (i : ℝ) :=
    fun {i j} hij hjn ↦ by
      have hle_ij := hstep_le hij hjn
      have hle_0i := hstep_le (Nat.zero_le i) (hij.trans hjn)
      have hle_jn := hstep_le hjn le_rfl
      have heq_nat : wordLength A ((γ i).toGroup⁻¹ * (γ j).toGroup) = j - i := by
        apply le_antisymm hle_ij
        have hprod : x.toGroup⁻¹ * y.toGroup = ((γ 0).toGroup⁻¹ * (γ i).toGroup) *
            (((γ i).toGroup⁻¹ * (γ j).toGroup) * ((γ j).toGroup⁻¹ * (γ n).toGroup)) := by
          rw [hγ0, hγn]; simp [mul_assoc]
        have h1 := hprod ▸ wordLength_mul_le hA.out ((γ 0).toGroup⁻¹ * (γ i).toGroup)
          (((γ i).toGroup⁻¹ * (γ j).toGroup) * ((γ j).toGroup⁻¹ * (γ n).toGroup))
        have h2 := wordLength_mul_le hA.out ((γ i).toGroup⁻¹ * (γ j).toGroup)
          ((γ j).toGroup⁻¹ * (γ n).toGroup)
        omega
      rw [dist_withWordDist, wordDist_def, heq_nat, Nat.cast_sub hij]
  refine ⟨γ, hγ0, hγn, fun i hi j hj ↦ ?_⟩
  rcases le_total i j with hij | hji
  · rw [hstep_eq hij hj, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
  · rw [dist_comm, hstep_eq hji hi, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]

/-- Suppose $\langle A \rangle = \langle B \rangle = G$, $B \subseteq \widetilde{A}^m$, and
$A \subseteq \widetilde{B}^n$. Setting $K = \max(\max(m, n), 1)$, the identity map
`(G, d_B) → (G, d_A)` on `Group.WithWordDist` is a $(K, 0)$-quasi-isometry. -/
theorem isQuasiIsometry_withWordDist_of_bounded {A B : Set G} {m n : ℕ}
    [hA : Fact (Subgroup.closure A = ⊤)] [hB : Fact (Subgroup.closure B = ⊤)]
    (hBA : B ⊆ symmUnit A ^ m) (hAB : A ⊆ symmUnit B ^ n) :
    Metric.IsQuasiIsometry ((max (max m n) 1 : ℕ) : ℝ) 0
      (fun x : WithWordDist B ↦ WithWordDist.ofGroup (A := A) x.toGroup) := by
  let K_nat : ℕ := max (max m n) 1
  have hK1 : (1 : ℝ) ≤ (K_nat : ℝ) := Nat.one_le_cast.mpr (le_max_right (max m n) 1)
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := zero_lt_one.trans_le hK1
  have hmK : ((max m 1 : ℕ) : ℝ) ≤ (K_nat : ℝ) :=
    Nat.cast_le.mpr (max_le ((le_max_left m n).trans (le_max_left _ 1)) (le_max_right _ 1))
  have hnK : ((max n 1 : ℕ) : ℝ) ≤ (K_nat : ℝ) :=
    Nat.cast_le.mpr (max_le ((le_max_right m n).trans (le_max_left _ 1)) (le_max_right _ 1))
  refine Metric.isQuasiIsometry_iff.mpr ⟨Metric.isQuasiIsometricEmbedding_iff.mpr
    ⟨hK1, le_rfl, fun x x' ↦ ?_⟩, fun y ↦ ⟨.ofGroup y.toGroup, by simp⟩⟩
  simp only [dist_withWordDist, sub_zero, add_zero]
  have hhi : wordDist A x.toGroup x'.toGroup ≤ (K_nat : ℝ) * wordDist B x.toGroup x'.toGroup :=
    (wordDist_le_mul_of_subset_symmUnit_pow hB.out hBA x.toGroup x'.toGroup).trans
      (mul_le_mul_of_nonneg_right hmK (wordDist_nonneg B _ _))
  have hrev : wordDist B x.toGroup x'.toGroup ≤ (K_nat : ℝ) * wordDist A x.toGroup x'.toGroup :=
    (wordDist_le_mul_of_subset_symmUnit_pow hA.out hAB x.toGroup x'.toGroup).trans
      (mul_le_mul_of_nonneg_right hnK (wordDist_nonneg A _ _))
  refine ⟨?_, hhi⟩
  calc (K_nat : ℝ)⁻¹ * wordDist B x.toGroup x'.toGroup
      ≤ (K_nat : ℝ)⁻¹ * ((K_nat : ℝ) * wordDist A x.toGroup x'.toGroup) :=
        mul_le_mul_of_nonneg_left hrev (inv_nonneg.mpr hK_pos.le)
    _ = wordDist A x.toGroup x'.toGroup := inv_mul_cancel_left₀ hK_pos.ne' _

/-- Mutually word-bounded generating sets $A, B \subseteq G$ induce quasi-isometric word-metric
spaces `Group.WithWordDist B` and `Group.WithWordDist A`. -/
theorem isQuasiIsometric_withWordDist_of_bounded {A B : Set G} {m n : ℕ}
    [Fact (Subgroup.closure A = ⊤)] [Fact (Subgroup.closure B = ⊤)]
    (hBA : B ⊆ symmUnit A ^ m) (hAB : A ⊆ symmUnit B ^ n) :
    Metric.IsQuasiIsometric (WithWordDist B) (WithWordDist A) :=
  (isQuasiIsometry_withWordDist_of_bounded hBA hAB).isQuasiIsometric

end WordDistAndMetric

end Group

end
