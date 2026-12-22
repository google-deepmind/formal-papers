module

public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Analysis.Subadditive
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy
public import TauCeti.Dynamics.SymbolicDynamics.Basic

import TauCeti.Dynamics.SymbolicDynamics.Shift
import TauCeti.Topology.UniformSpace.DiscreteUniformity

/-!
# Word Complexity, Fekete Submultiplicativity, and Topological Entropy of Subshifts

This module develops the word-complexity and Bowen--Dinaburg topological cover entropy theory of
one-sided shift-invariant configuration sets and subshifts over finite discrete alphabets.

Given any configuration set `X ⊆ ℕ → A`, the prefix block set `prefixBlocks X n` records all
length-`n` prefixes `i : Fin n ↦ x i` of configurations `x ∈ X`, and `wordComplexity X n` denotes
its cardinality. Under shift invariance `MapsTo (shift 1) X X`, `wordComplexity X` is
submultiplicative, so Fekete's lemma (`Subadditive.tendsto_lim`) yields convergence of
`Real.log (wordComplexity X n) / n` to its infimum over `n ≥ 1` whenever `X` is nonempty.
Equipping `A` with its discrete uniformity identifies `Dynamics.coverMincard` for the time-`0`
coordinate entourage `TauCeti.agreeOn {0}` with `wordComplexity X n` and identifies
`Dynamics.coverEntropy (shift 1) X` with the exponential growth rate of `wordComplexity X`.

## Main declarations

* `SymbolicDynamics.FullShift.iterate_shift_one` and
  `SymbolicDynamics.FullShift.Subshift.iterate_restrictShift_one`: the `n`-fold iterate of the unit
  left shift `shift 1` (resp. `Subshift.restrictShift 1`) equals `shift n` (resp.
  `Subshift.restrictShift n`).
* `SymbolicDynamics.FullShift.prefixBlocks`: the set of length-`n` prefix blocks `Fin n → A`
  occurring at the origin in `X ⊆ ℕ → A`, together with the canonical equivalence
  `SymbolicDynamics.FullShift.prefixBlocksEquivLanguageOn` onto `LanguageOn X (Finset.range n)`.
* `SymbolicDynamics.FullShift.wordComplexity` and
  `SymbolicDynamics.FullShift.Subshift.wordComplexity`: the word complexity function `p_X(n)` on
  configuration sets and subshifts, its monotonicity, closure invariance, submultiplicativity
  (`wordComplexity_add_le_mul`, `submultiplicative_wordComplexity`), and Fekete convergence
  (`log_wordComplexity_subadditive`, `tendsto_log_wordComplexity_div`).
* `SymbolicDynamics.FullShift.coverMincard_shift_agreeOn_singleton_zero`: exact identity equating
  `Dynamics.coverMincard (shift 1) X (TauCeti.agreeOn {0}) n` with `wordComplexity X n`.
* `SymbolicDynamics.FullShift.coverEntropy_shift_eq_expGrowthSup_wordComplexity`,
  `SymbolicDynamics.FullShift.coverEntropy_shift_eq_sInf_log_wordComplexity`, and
  `SymbolicDynamics.FullShift.tendsto_log_wordComplexity_div_coverEntropy`: Bowen--Dinaburg
  topological cover entropy formulas via word complexity and full-shift entropy
  `Real.log (Fintype.card A)`.
* `SymbolicDynamics.FullShift.Subshift.exists_wordComplexity_le_of_factor` and
  `SymbolicDynamics.FullShift.Subshift.coverEntropy_le_of_factor`: word-complexity domination and
  topological entropy monotonicity along surjective continuous shift-equivariant factor maps
  between subshifts.
* `SymbolicDynamics.FullShift.wordComplexity_sunnySideUpSubshift`,
  `SymbolicDynamics.FullShift.coverEntropy_sunnySideUpSubshift`,
  `SymbolicDynamics.FullShift.coverEntropy_fullShift_bool`, and
  `SymbolicDynamics.FullShift.coverEntropy_fullShift_bool_pos`: concrete separation between
  infinite zero-entropy subshifts (`p_X(n) = n + 1`, entropy `0`) and positive-entropy full shifts
  (`p(n) = 2^n`, entropy `log 2 > 0`).

## References

* Vicente Saavedra-Araya, *Distribution of integers with digit restrictions via Markov chains*,
  arXiv:2411.07418 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Set UniformSpace
open scoped ENNReal Topology Uniformity

namespace SymbolicDynamics.FullShift

/-! ### 1. Unit shift iteration and prefix blocks -/

section PrefixBlocks

variable {A : Type*}

/-- On `ℕ → A`, the `n`-fold iterate of the unit left shift `shift 1` coincides with `shift n`. -/
@[simp]
theorem iterate_shift_one (n : ℕ) (x : ℕ → A) :
    (shift (1 : ℕ))^[n] x = shift n x := by
  rw [shift_iterate, smul_eq_mul, mul_one]

/-- If `X ⊆ ℕ → A` is invariant under the unit left shift `shift 1`, then `X` is invariant under
`shift k` for every `k : ℕ`. -/
theorem mapsTo_shift_of_mapsTo_one {X : Set (ℕ → A)} (hinv : MapsTo (shift (1 : ℕ)) X X)
    (k : ℕ) : MapsTo (shift k) X X := by
  simpa [shift_iterate] using hinv.iterate k

/-- The set `P_n(X)` of length-`n` prefix blocks of a configuration set `X ⊆ ℕ → A`, consisting
of all words `i : Fin n ↦ x i.1` for `x ∈ X`. -/
def prefixBlocks (X : Set (ℕ → A)) (n : ℕ) : Set (Fin n → A) :=
  (fun x (i : Fin n) ↦ x i.val) '' X

/-- Definitional expansion of `prefixBlocks`. -/
theorem prefixBlocks_def (X : Set (ℕ → A)) (n : ℕ) :
    prefixBlocks X n = (fun x (i : Fin n) ↦ x i.val) '' X := rfl

/-- Membership characterization for `prefixBlocks X n`. -/
@[simp, grind =]
theorem mem_prefixBlocks_iff {X : Set (ℕ → A)} {n : ℕ} {w : Fin n → A} :
    w ∈ prefixBlocks X n ↔ ∃ x ∈ X, (fun i : Fin n ↦ x i.val) = w := Iff.rfl

/-- The empty configuration set has no length-`n` prefix blocks. -/
@[simp]
theorem prefixBlocks_empty (n : ℕ) : prefixBlocks (∅ : Set (ℕ → A)) n = ∅ :=
  image_empty _

/-- `prefixBlocks X n` is nonempty if and only if `X` is nonempty. -/
@[simp]
theorem prefixBlocks_nonempty_iff {X : Set (ℕ → A)} {n : ℕ} :
    (prefixBlocks X n).Nonempty ↔ X.Nonempty :=
  image_nonempty

/-- Inclusion of configuration sets induces inclusion of length-`n` prefix block sets. -/
theorem prefixBlocks_mono {X Y : Set (ℕ → A)} (hXY : X ⊆ Y) (n : ℕ) :
    prefixBlocks X n ⊆ prefixBlocks Y n :=
  image_mono hXY

/-- Over a nonempty alphabet, the length-`n` prefix blocks of `univ : Set (ℕ → A)` exhaust all
words `Fin n → A`. -/
@[simp]
theorem prefixBlocks_univ [Nonempty A] (n : ℕ) :
    prefixBlocks (univ : Set (ℕ → A)) n = univ := by
  ext w
  simp only [mem_prefixBlocks_iff, mem_univ, true_and, iff_true]
  classical
  let a₀ : A := Classical.arbitrary A
  exact ⟨fun k ↦ if hk : k < n then w ⟨k, hk⟩ else a₀, funext fun i ↦ dite_eq_left i.isLt⟩

/-- Under unit shift invariance `MapsTo (shift 1) X X`, a length-`n` block belongs to
`prefixBlocks X n` if and only if it occurs at some position `k : ℕ` in some configuration of
`X`. -/
theorem mem_prefixBlocks_iff_exists_shift_of_mapsTo {X : Set (ℕ → A)}
    (hinv : MapsTo (shift (1 : ℕ)) X X) {n : ℕ} {w : Fin n → A} :
    w ∈ prefixBlocks X n ↔ ∃ x ∈ X, ∃ k : ℕ, (fun i : Fin n ↦ x (k + i.val)) = w := by
  refine ⟨fun ⟨x, hx, hxw⟩ ↦ ⟨x, hx, 0, by simpa using hxw⟩, ?_⟩
  rintro ⟨x, hx, k, rfl⟩
  exact ⟨shift k x, mapsTo_shift_of_mapsTo_one hinv k hx, rfl⟩

/-- The **word complexity function** `p_X(n)` of a configuration set `X ⊆ ℕ → A`, defined as the
cardinality `Nat.card (prefixBlocks X n)` of the set of length-`n` prefix blocks of `X`. -/
def wordComplexity (X : Set (ℕ → A)) (n : ℕ) : ℕ :=
  Nat.card (prefixBlocks X n)

/-- Definitional expansion of `wordComplexity`. -/
theorem wordComplexity_def (X : Set (ℕ → A)) (n : ℕ) :
    wordComplexity X n = Nat.card (prefixBlocks X n) := rfl

/-- The word complexity of the empty configuration set is `0`. -/
@[simp]
theorem wordComplexity_empty (n : ℕ) : wordComplexity (∅ : Set (ℕ → A)) n = 0 := by
  simp [wordComplexity]

/-- For any nonempty configuration set `X ⊆ ℕ → A`, there is a unique length-`0` prefix block, so
`wordComplexity X 0 = 1`. -/
@[simp]
theorem wordComplexity_zero {X : Set (ℕ → A)} (hX : X.Nonempty) :
    wordComplexity X 0 = 1 := by
  rcases hX with ⟨x, hx⟩
  have : Unique (prefixBlocks X 0) :=
    { default := ⟨fun i ↦ x i.val, ⟨x, hx, rfl⟩⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext (Subsingleton.elim _ _) }
  exact Nat.card_unique

end PrefixBlocks

/-! ### 2. Subshift iteration, `Subshift.wordComplexity`, and `LanguageOn` bijection -/

section SubshiftAndLanguageBridge

/-- On a subshift `X : Subshift A ℕ`, the `n`-fold iterate of `X.restrictShift 1` coincides with
`X.restrictShift n`. -/
@[simp]
theorem Subshift.iterate_restrictShift_one {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℕ) (n : ℕ) (x : X) :
    (X.restrictShift 1)^[n] x = X.restrictShift n x := by
  apply Subtype.ext
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Subshift.coe_restrictShift, ih,
      Subshift.coe_restrictShift, Subshift.coe_restrictShift, ← shift_add, add_comm]

/-- The word complexity function of a one-sided subshift `X : Subshift A ℕ`. -/
def Subshift.wordComplexity {A : Type*} [TopologicalSpace A] (X : Subshift A ℕ) (n : ℕ) : ℕ :=
  SymbolicDynamics.FullShift.wordComplexity (X : Set (ℕ → A)) n

/-- `X.wordComplexity n` agrees with the ambient `wordComplexity` of `(X : Set (ℕ → A))`. -/
@[simp, grind =]
theorem Subshift.wordComplexity_eq {A : Type*} [TopologicalSpace A]
    (X : Subshift A ℕ) (n : ℕ) :
    X.wordComplexity n = SymbolicDynamics.FullShift.wordComplexity (X : Set (ℕ → A)) n := rfl

/-- The word complexity of the empty subshift `⊥` is identically `0`. -/
theorem Subshift.wordComplexity_bot {A : Type*} [TopologicalSpace A] (n : ℕ) :
    (⊥ : Subshift A ℕ).wordComplexity n = 0 := by
  simp

section LanguageBridge

variable {A : Type*} [Inhabited A]

/-- Pad a length-`n` word `w : Fin n → A` outside `Finset.range n` by `default : A` to form a
finite pattern supported on `Finset.range n`. -/
def patternOfPrefixBlock {n : ℕ} (w : Fin n → A) : Pattern A ℕ where
  config k := if hk : k < n then w ⟨k, hk⟩ else default
  support := Finset.range n
  condition k hk := dite_eq_right (by simpa [Finset.mem_range] using hk)

/-- Definitional expansion of `patternOfPrefixBlock`. -/
theorem patternOfPrefixBlock_def {n : ℕ} (w : Fin n → A) :
    patternOfPrefixBlock w =
      ⟨fun k ↦ if hk : k < n then w ⟨k, hk⟩ else default, Finset.range n,
        fun k hk ↦ dite_eq_right (by simpa [Finset.mem_range] using hk)⟩ := rfl

/-- The support of `patternOfPrefixBlock w` is `Finset.range n`. -/
@[simp, grind =]
theorem patternOfPrefixBlock_support {n : ℕ} (w : Fin n → A) :
    (patternOfPrefixBlock w).support = Finset.range n := rfl

/-- On indices `k < n`, `patternOfPrefixBlock w` agrees with `w ⟨k, hk⟩`. -/
@[simp]
theorem patternOfPrefixBlock_config_lt {n : ℕ} (w : Fin n → A) {k : ℕ} (hk : k < n) :
    (patternOfPrefixBlock w).config k = w ⟨k, hk⟩ :=
  dite_eq_left hk

private theorem patternOfPrefixBlock_eq_fromConfig (x : ℕ → A) (n : ℕ) :
    patternOfPrefixBlock (fun i : Fin n ↦ x i.val) = Pattern.fromConfig x (Finset.range n) := by
  refine Pattern.ext_of_support (by simp) fun k hk ↦ ?_
  rw [patternOfPrefixBlock_config_lt _ (Finset.mem_range.mp hk),
    Pattern.fromConfig_config_of_mem x (Finset.range n) hk]

/-- Canonical bijection between the length-`n` prefix blocks `prefixBlocks X n` and the
`Finset.range n`-language `LanguageOn X (Finset.range n)` when `A` has a basepoint. -/
def prefixBlocksEquivLanguageOn (X : Set (ℕ → A)) (n : ℕ) :
    prefixBlocks X n ≃ LanguageOn X (Finset.range n) where
  toFun w := ⟨patternOfPrefixBlock w.val, by
    rcases w.property with ⟨x, hx, hxw⟩
    exact ⟨x, hx, hxw ▸ (patternOfPrefixBlock_eq_fromConfig x n).symm⟩⟩
  invFun p := ⟨fun i ↦ p.val.config i.val, by
    rcases p.property with ⟨x, hx, hxp⟩
    exact ⟨x, hx, funext fun i ↦ hxp ▸
      (Pattern.fromConfig_config_of_mem x (Finset.range n) (Finset.mem_range.mpr i.isLt)).symm⟩⟩
  left_inv w := Subtype.ext <| funext fun i ↦ patternOfPrefixBlock_config_lt w.val i.isLt
  right_inv p := by
    apply Subtype.ext
    rcases p.property with ⟨x, _, hxp⟩
    have hsupp : p.val.support = Finset.range n :=
        hxp ▸ Pattern.fromConfig_support x (Finset.range n)
    exact Pattern.ext_of_support hsupp.symm fun _ hk ↦
      patternOfPrefixBlock_config_lt _ (Finset.mem_range.mp hk)

/-- Forward evaluation of `prefixBlocksEquivLanguageOn X n`. -/
@[simp]
theorem prefixBlocksEquivLanguageOn_apply (X : Set (ℕ → A)) (n : ℕ) (w : prefixBlocks X n) :
    (prefixBlocksEquivLanguageOn X n w : Pattern A ℕ) = patternOfPrefixBlock w.val := rfl

/-- Inverse coordinate evaluation of `prefixBlocksEquivLanguageOn X n`. -/
@[simp]
theorem prefixBlocksEquivLanguageOn_symm_apply (X : Set (ℕ → A)) (n : ℕ)
    (p : LanguageOn X (Finset.range n)) (i : Fin n) :
    ((prefixBlocksEquivLanguageOn X n).symm p : Fin n → A) i = p.val.config i.val := rfl

/-- Over an inhabited alphabet, `wordComplexity X n` coincides with the cardinality of
`LanguageOn X (Finset.range n)`. -/
theorem wordComplexity_eq_card_languageOn (X : Set (ℕ → A)) (n : ℕ) :
    wordComplexity X n = Nat.card (LanguageOn X (Finset.range n)) :=
  Nat.card_congr (prefixBlocksEquivLanguageOn X n)

end LanguageBridge

end SubshiftAndLanguageBridge

/-! ### 3. Closure invariance, bounds, submultiplicativity, and Fekete's lemma -/

section ClosureInvariance

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A]

/-- Taking the topological closure in `ℕ → A` over a discrete alphabet does not change the set of
length-`n` prefix blocks. -/
@[simp]
theorem prefixBlocks_closure (X : Set (ℕ → A)) (n : ℕ) :
    prefixBlocks (closure X) n = prefixBlocks X n := by
  refine Subset.antisymm ?_ (prefixBlocks_mono subset_closure n)
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx_cyl, hxX⟩ := mem_closure_iff.mp hz (cylinder (Finset.range n) z)
    (isOpen_cylinder (Finset.range n) z) fun _ _ ↦ rfl
  exact ⟨x, hxX, funext fun i ↦ hx_cyl i.val (Finset.mem_range.mpr i.isLt)⟩

/-- Taking the topological closure in `ℕ → A` over a discrete alphabet preserves word complexity
for every `n : ℕ`. -/
@[simp]
theorem wordComplexity_closure (X : Set (ℕ → A)) (n : ℕ) :
    wordComplexity (closure X) n = wordComplexity X n := by
  rw [wordComplexity, prefixBlocks_closure, wordComplexity]

end ClosureInvariance

section FintypeBounds

variable {A : Type*} [Fintype A]

/-- Over a `Fintype` alphabet `A`, `wordComplexity X n ≤ Fintype.card A ^ n` for every subset
`X ⊆ ℕ → A` and every `n : ℕ`. -/
theorem wordComplexity_le_card_pow (X : Set (ℕ → A)) (n : ℕ) :
    wordComplexity X n ≤ Fintype.card A ^ n := by
  have hle : Nat.card (prefixBlocks X n) ≤ Nat.card (Fin n → A) :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  simpa [wordComplexity, Nat.card_eq_fintype_card, Fintype.card_fin] using hle

/-- Over a nonempty `Fintype` alphabet `A`, the full shift `univ : Set (ℕ → A)` has word
complexity `Fintype.card A ^ n`. -/
@[simp]
theorem wordComplexity_univ [Nonempty A] (n : ℕ) :
    wordComplexity (univ : Set (ℕ → A)) n = Fintype.card A ^ n := by
  rw [wordComplexity, prefixBlocks_univ, Nat.card_coe_set_eq, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end FintypeBounds

section FiniteComplexityAndFekete

variable {A : Type*} [Finite A]

/-- Over a finite alphabet `A`, every nonempty configuration set `X ⊆ ℕ → A` satisfies
`1 ≤ wordComplexity X n` for all `n : ℕ`. -/
theorem one_le_wordComplexity {X : Set (ℕ → A)} (hX : X.Nonempty) (n : ℕ) :
    1 ≤ wordComplexity X n := by
  have : Nonempty (prefixBlocks X n) := (prefixBlocks_nonempty_iff.mpr hX).to_subtype
  exact Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'

/-- Over a finite alphabet `A`, `wordComplexity X n = 0` if and only if `X = ∅`. -/
@[simp]
theorem wordComplexity_eq_zero_iff {X : Set (ℕ → A)} {n : ℕ} :
    wordComplexity X n = 0 ↔ X = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ wordComplexity_empty n⟩
  by_contra hne
  have := one_le_wordComplexity (ne_empty_iff_nonempty.mp hne) n
  omega

/-- Over a finite alphabet `A`, `0 < wordComplexity X n` if and only if `X` is nonempty. -/
theorem wordComplexity_pos_iff {X : Set (ℕ → A)} {n : ℕ} :
    0 < wordComplexity X n ↔ X.Nonempty := by
  rw [Nat.pos_iff_ne_zero, ne_eq, wordComplexity_eq_zero_iff, ← ne_empty_iff_nonempty]

/-- Monotonicity of word complexity with respect to set inclusion `X ⊆ Y`. -/
theorem wordComplexity_mono_set {X Y : Set (ℕ → A)} (hXY : X ⊆ Y) (n : ℕ) :
    wordComplexity X n ≤ wordComplexity Y n :=
  Nat.card_mono (toFinite _) (prefixBlocks_mono hXY n)

/-- Word complexity is nondecreasing in the block length `n` for every subset `X ⊆ ℕ → A` over a
finite alphabet `A`. -/
theorem wordComplexity_le_succ (X : Set (ℕ → A)) (n : ℕ) :
    wordComplexity X n ≤ wordComplexity X (n + 1) := by
  let res : prefixBlocks X (n + 1) → prefixBlocks X n := fun w ↦
    ⟨fun i ↦ w.val i.castSucc, by
      rcases w.property with ⟨x, hx, hxw⟩
      exact ⟨x, hx, funext fun i ↦ congrFun hxw i.castSucc⟩⟩
  exact Nat.card_le_card_of_surjective res fun ⟨_, x, hx, hxw⟩ ↦
    ⟨⟨fun i ↦ x i.val, ⟨x, hx, rfl⟩⟩, Subtype.ext hxw⟩

/-- `wordComplexity X` is monotone on `ℕ` for every subset `X ⊆ ℕ → A` over a finite alphabet. -/
theorem wordComplexity_monotone (X : Set (ℕ → A)) :
    Monotone (wordComplexity X) :=
  monotone_nat_of_le_succ (wordComplexity_le_succ X)

/-- **Submultiplicativity of word complexity**: if `X ⊆ ℕ → A` is invariant under the unit left
shift `shift 1`, then `wordComplexity X (m + n) ≤ wordComplexity X m * wordComplexity X n` for all
`m, n : ℕ`. -/
theorem wordComplexity_add_le_mul {X : Set (ℕ → A)} (hinv : MapsTo (shift (1 : ℕ)) X X)
    (m n : ℕ) : wordComplexity X (m + n) ≤ wordComplexity X m * wordComplexity X n := by
  let split : prefixBlocks X (m + n) → prefixBlocks X m × prefixBlocks X n := fun w ↦
    (⟨fun i ↦ w.val ⟨i.val, by omega⟩, by
        rcases w.property with ⟨x, hx, hxw⟩
        exact ⟨x, hx, funext fun i ↦ congrFun hxw ⟨i.val, by omega⟩⟩⟩,
     ⟨fun j ↦ w.val ⟨m + j.val, by omega⟩, by
        rcases w.property with ⟨x, hx, hxw⟩
        exact ⟨shift m x, mapsTo_shift_of_mapsTo_one hinv m hx,
          funext fun j ↦ congrFun hxw ⟨m + j.val, by omega⟩⟩⟩)
  have hinj : Injective split := fun w₁ w₂ h12 ↦ by
    have hfst := congrArg (Subtype.val ∘ Prod.fst) h12
    have hsnd := congrArg (Subtype.val ∘ Prod.snd) h12
    refine Subtype.ext (funext fun ⟨k, hk⟩ ↦ ?_)
    by_cases hkm : k < m
    · exact congrFun hfst ⟨k, hkm⟩
    · have hval : w₁.val ⟨m + (k - m), by omega⟩ = w₂.val ⟨m + (k - m), by omega⟩ :=
        congrFun hsnd ⟨k - m, by omega⟩
      have hfin : (⟨m + (k - m), by omega⟩ : Fin (m + n)) = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      rwa [hfin] at hval
  exact (Nat.card_le_card_of_injective split hinj).trans_eq (Nat.card_prod _ _)

/-- Real-valued `Submultiplicative` formulation of `wordComplexity_add_le_mul`. -/
theorem submultiplicative_wordComplexity {X : Set (ℕ → A)} (hinv : MapsTo (shift (1 : ℕ)) X X) :
    Submultiplicative (fun n : ℕ ↦ (wordComplexity X n : ℝ)) := fun m n ↦ by
  dsimp only
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (wordComplexity_add_le_mul hinv m n)

/-- For a nonempty configuration set `X ⊆ ℕ → A` over a finite alphabet,
`0 ≤ Real.log (wordComplexity X n)` for all `n : ℕ`. -/
theorem log_wordComplexity_nonneg {X : Set (ℕ → A)} (hX : X.Nonempty) (n : ℕ) :
    0 ≤ Real.log (wordComplexity X n) :=
  Real.log_nonneg (by exact_mod_cast one_le_wordComplexity hX n)

/-- **Subadditivity of logarithmic word complexity**: for a nonempty `shift 1`-invariant subset
`X ⊆ ℕ → A` over a finite alphabet, `n ↦ Real.log (wordComplexity X n)` is subadditive. -/
theorem log_wordComplexity_subadditive {X : Set (ℕ → A)} (hX : X.Nonempty)
    (hinv : MapsTo (shift (1 : ℕ)) X X) :
    Subadditive (fun n : ℕ ↦ Real.log (wordComplexity X n)) := fun m n ↦ by
  have hm : (0 : ℝ) < wordComplexity X m := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_wordComplexity hX m)
  have hn : (0 : ℝ) < wordComplexity X n := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_wordComplexity hX n)
  have hmn : (0 : ℝ) < wordComplexity X (m + n) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_wordComplexity hX (m + n))
  have hmul : (wordComplexity X (m + n) : ℝ) ≤ (wordComplexity X m : ℝ) * wordComplexity X n := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (wordComplexity_add_le_mul hinv m n)
  exact (Real.log_le_log hmn hmul).trans_eq (Real.log_mul hm.ne' hn.ne')

private theorem bddBelow_range_log_wordComplexity_div {X : Set (ℕ → A)} (hX : X.Nonempty) :
    BddBelow (range fun n : ℕ ↦ Real.log (wordComplexity X n) / n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact div_nonneg (log_wordComplexity_nonneg hX n) (Nat.cast_nonneg n)

private theorem bddBelow_image_log_wordComplexity_div {X : Set (ℕ → A)} (hX : X.Nonempty) :
    BddBelow ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1) :=
  (bddBelow_range_log_wordComplexity_div hX).mono (image_subset_range _ _)

/-- **Fekete's lemma for word complexity**: for a nonempty `shift 1`-invariant configuration set
`X ⊆ ℕ → A` over a finite alphabet, `Real.log (wordComplexity X n) / n` converges as `n → ∞` to
`sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Set.Ici 1)`. -/
theorem tendsto_log_wordComplexity_div {X : Set (ℕ → A)} (hX : X.Nonempty)
    (hinv : MapsTo (shift (1 : ℕ)) X X) :
    Tendsto (fun n : ℕ ↦ Real.log (wordComplexity X n) / n) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1))) := by
  have hsub := log_wordComplexity_subadditive hX hinv
  have hlim : hsub.lim = sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1) := by
    rw [Subadditive.lim]
  simpa [hlim] using hsub.tendsto_lim (bddBelow_range_log_wordComplexity_div hX)

/-- The Fekete infimum `inf_{n ≥ 1} (log p_X(n) / n)` is nonnegative whenever `X` is nonempty. -/
theorem sInf_log_wordComplexity_div_nonneg {X : Set (ℕ → A)} (hX : X.Nonempty) :
    0 ≤ sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1) := by
  refine le_csInf (nonempty_Ici.image _) ?_
  rintro _ ⟨n, _, rfl⟩
  exact div_nonneg (log_wordComplexity_nonneg hX n) (Nat.cast_nonneg n)

end FiniteComplexityAndFekete

section FeketeUpperBound

variable {A : Type*} [Fintype A]

/-- Over a `Fintype` alphabet `A`, any nonempty configuration set `X ⊆ ℕ → A` implies
`1 ≤ Fintype.card A` (hence `Real.log (Fintype.card A)` is evaluated at a positive integer) and
satisfies `sInf ((fun n ↦ Real.log (wordComplexity X n) / n) '' Ici 1) ≤ Real.log (Fintype.card A)`.
-/
theorem sInf_log_wordComplexity_div_le_log_card {X : Set (ℕ → A)} (hX : X.Nonempty) :
    sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1) ≤
      Real.log (Fintype.card A) := by
  have hp1_pos : (0 : ℝ) < wordComplexity X 1 := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_wordComplexity hX 1)
  have hle1 : (wordComplexity X 1 : ℝ) ≤ Fintype.card A := by
    simpa using (Nat.cast_le (α := ℝ)).mpr (wordComplexity_le_card_pow X 1)
  calc
    sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1)
        ≤ Real.log (wordComplexity X 1) / (1 : ℕ) :=
      csInf_le (bddBelow_image_log_wordComplexity_div hX) ⟨1, mem_Ici.mpr le_rfl, rfl⟩
    _ = Real.log (wordComplexity X 1) := by simp
    _ ≤ Real.log (Fintype.card A) := Real.log_le_log hp1_pos hle1

end FeketeUpperBound

/-! ### 4. Bowen--Dinaburg topological cover entropy via word complexity -/

section CoverMincard

variable {A : Type*}

private theorem mem_dynEntourage_shift_agreeOn_singleton_zero_iff {n : ℕ} {z x : ℕ → A} :
    (z, x) ∈ Dynamics.dynEntourage (shift (1 : ℕ))
        (TauCeti.agreeOn ({0} : Set ℕ) : SetRel (ℕ → A) (ℕ → A)) n ↔
      (fun i : Fin n ↦ z i.val) = (fun i : Fin n ↦ x i.val) := by
  rw [Dynamics.mem_dynEntourage, funext_iff]
  refine ⟨fun h i ↦ ?_, fun h k hk ↦ ?_⟩
  · simpa [TauCeti.mem_agreeOn, shift_iterate] using h i.val i.isLt
  · simpa [TauCeti.mem_agreeOn, shift_iterate] using h ⟨k, hk⟩

/-- **Time-`0` cover cardinality equals word complexity**: for any configuration set `X ⊆ ℕ → A`
over a finite alphabet and every `n : ℕ`, the minimum cardinality of a
`(TauCeti.agreeOn {0}, n)`-dynamical cover of `X` under `shift 1` equals `wordComplexity X n`. -/
theorem coverMincard_shift_agreeOn_singleton_zero [Finite A] (X : Set (ℕ → A)) (n : ℕ) :
    Dynamics.coverMincard (shift (1 : ℕ)) X
      (TauCeti.agreeOn ({0} : Set ℕ) : SetRel (ℕ → A) (ℕ → A)) n =
      (wordComplexity X n : ℕ∞) := by
  classical
  cases nonempty_fintype A
  apply le_antisymm
  · choose rep hrep using fun w : prefixBlocks X n ↦ w.property
    let s₀ : Finset (ℕ → A) := Finset.univ.image rep
    have hcov : Dynamics.IsDynCoverOf (shift (1 : ℕ)) X
        (TauCeti.agreeOn ({0} : Set ℕ) : SetRel (ℕ → A) (ℕ → A)) n s₀ := fun x hx ↦
      let w : prefixBlocks X n := ⟨fun i ↦ x i.val, ⟨x, hx, rfl⟩⟩
      ⟨rep w, Finset.mem_coe.mpr (Finset.mem_image_of_mem rep (Finset.mem_univ w)),
        mem_dynEntourage_shift_agreeOn_singleton_zero_iff.mpr (hrep w).2.symm⟩
    calc
      Dynamics.coverMincard (shift (1 : ℕ)) X
          (TauCeti.agreeOn ({0} : Set ℕ) : SetRel (ℕ → A) (ℕ → A)) n
          ≤ (s₀.card : ℕ∞) := hcov.coverMincard_le_card
      _ ≤ ((Finset.univ : Finset (prefixBlocks X n)).card : ℕ∞) :=
        WithTop.coe_le_coe.mpr Finset.card_image_le
      _ = (wordComplexity X n : ℕ∞) := by
        rw [Finset.card_univ, ← Nat.card_eq_fintype_card, wordComplexity]
  · refine le_iInf₂ fun (s : Finset (ℕ → A)) hs ↦ WithTop.coe_le_coe.mpr ?_
    have hsub : prefixBlocks X n ⊆ (fun z (i : Fin n) ↦ z i.val) '' (s : Set (ℕ → A)) := by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨z, hzs, hzx⟩ := hs hx
      exact ⟨z, hzs, (mem_dynEntourage_shift_agreeOn_singleton_zero_iff.mp hzx).symm⟩
    exact (Nat.card_mono (s.finite_toSet.image _) hsub).trans <|
      (Nat.card_image_le s.finite_toSet).trans_eq <|
        (Nat.card_coe_set_eq (s : Set (ℕ → A))).trans (Set.ncard_coe_finset s)

end CoverMincard

section CoverEntropyBridge

variable {A : Type*} [UniformSpace A] [DiscreteUniformity A] [Finite A]

private theorem tendsto_nat_add_div_ereal (K : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + K : ℕ) : EReal) / n) atTop (𝓝 1) := by
  have hreal : Tendsto (fun n : ℕ ↦ ((n : ℝ) + (K : ℝ)) / (n : ℝ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 + (K : ℝ) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at h0
    refine h0.congr' ((eventually_gt_atTop 0).mono fun n hn ↦ ?_)
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp only
    rw [add_div, div_self hn']
  simpa [EReal.coe_div, Nat.cast_add] using EReal.tendsto_coe.mpr hreal

/-- **Bowen--Dinaburg cover entropy as exponential growth of word complexity**: for every subset
`X ⊆ ℕ → A` over a finite discrete uniform alphabet (covering both `X = ∅` and `X.Nonempty`),
`Dynamics.coverEntropy (shift 1) X` equals
`ExpGrowth.expGrowthSup (fun n ↦ (wordComplexity X n : ℝ≥0∞))`. -/
theorem coverEntropy_shift_eq_expGrowthSup_wordComplexity (X : Set (ℕ → A)) :
    Dynamics.coverEntropy (shift (1 : ℕ)) X =
      ExpGrowth.expGrowthSup (fun n : ℕ ↦ (wordComplexity X n : ℝ≥0∞)) := by
  have hU₀_eq : Dynamics.coverEntropyEntourage (shift (1 : ℕ)) X
        (TauCeti.agreeOn ({0} : Set ℕ) : SetRel (ℕ → A) (ℕ → A)) =
      ExpGrowth.expGrowthSup (fun n : ℕ ↦ (wordComplexity X n : ℝ≥0∞)) := by
    simp [Dynamics.coverEntropyEntourage, coverMincard_shift_agreeOn_singleton_zero]
  rw [Dynamics.coverEntropy_eq_iSup_basis Pi.hasBasis_uniformity_of_discreteUniformity]
  apply le_antisymm
  · refine iSup₂_le fun S hS ↦ ?_
    obtain ⟨c, hc⟩ := hS.bddAbove
    let K : ℕ := c + 1
    have hdyn : ∀ n : ℕ,
        Dynamics.dynEntourage (shift (1 : ℕ))
            (TauCeti.agreeOn ({0} : Set ℕ) : SetRel (ℕ → A) (ℕ → A)) (n + K) ⊆
          Dynamics.dynEntourage (shift (1 : ℕ))
            (TauCeti.agreeOn S : SetRel (ℕ → A) (ℕ → A)) n := fun n p hp ↦ by
      rw [Dynamics.mem_dynEntourage] at hp ⊢
      refine fun k hk i hi ↦ ?_
      have hiK : i < K := Nat.lt_succ_of_le (hc hi)
      simpa [TauCeti.mem_agreeOn, shift_iterate, shift_apply] using hp (k + i) (by omega)
    have hcard : ∀ n : ℕ,
        (Dynamics.coverMincard (shift (1 : ℕ)) X
          (TauCeti.agreeOn S : SetRel (ℕ → A) (ℕ → A)) n).toENNReal ≤
          (wordComplexity X (n + K) : ℝ≥0∞) := fun n ↦ by
      have hcov_mono : Dynamics.coverMincard (shift (1 : ℕ)) X
            (TauCeti.agreeOn S : SetRel (ℕ → A) (ℕ → A)) n ≤
          Dynamics.coverMincard (shift (1 : ℕ)) X
            (TauCeti.agreeOn ({0} : Set ℕ) : SetRel (ℕ → A) (ℕ → A)) (n + K) :=
        biInf_mono fun s hs ↦ hs.mono_entourage (hdyn n)
      rw [coverMincard_shift_agreeOn_singleton_zero] at hcov_mono
      simpa using ENat.toENNReal_mono hcov_mono
    have hmono : Monotone (fun n : ℕ ↦ (wordComplexity X n : ℝ≥0∞)) :=
      fun _ _ hmn ↦ Nat.cast_le.mpr (wordComplexity_monotone X hmn)
    calc
      Dynamics.coverEntropyEntourage (shift (1 : ℕ)) X
            (TauCeti.agreeOn S : SetRel (ℕ → A) (ℕ → A))
          ≤ ExpGrowth.expGrowthSup (fun n : ℕ ↦ (wordComplexity X (n + K) : ℝ≥0∞)) :=
        ExpGrowth.expGrowthSup_monotone hcard
      _ = (1 : EReal) * ExpGrowth.expGrowthSup (fun n : ℕ ↦ (wordComplexity X n : ℝ≥0∞)) :=
        hmono.expGrowthSup_comp (v := fun n ↦ n + K) (tendsto_nat_add_div_ereal K)
          one_ne_zero (EReal.coe_ne_top 1)
      _ = ExpGrowth.expGrowthSup (fun n : ℕ ↦ (wordComplexity X n : ℝ≥0∞)) := one_mul _
  · rw [← hU₀_eq]
    exact le_iSup₂_of_le ({0} : Set ℕ) (Set.finite_singleton 0) le_rfl

/-- **Bowen--Dinaburg topological cover entropy via Fekete infimum**: for a nonempty
`shift 1`-invariant configuration set `X ⊆ ℕ → A` over a finite discrete uniform alphabet,
`Dynamics.coverEntropy (shift 1) X` equals the real Fekete limit
`sInf ((fun n ↦ Real.log (wordComplexity X n) / n) '' Ici 1)` coerced to `EReal`. -/
theorem coverEntropy_shift_eq_sInf_log_wordComplexity {X : Set (ℕ → A)} (hX : X.Nonempty)
    (hinv : MapsTo (shift (1 : ℕ)) X X) :
    Dynamics.coverEntropy (shift (1 : ℕ)) X =
      ((sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1) : ℝ) : EReal) := by
  rw [coverEntropy_shift_eq_expGrowthSup_wordComplexity]
  have htend_ereal : Tendsto
      (fun n : ℕ ↦ ((Real.log (wordComplexity X n) / n : ℝ) : EReal)) atTop
      (𝓝 ((sInf ((fun n : ℕ ↦ Real.log (wordComplexity X n) / n) '' Ici 1) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (tendsto_log_wordComplexity_div hX hinv)
  have hev : (fun n : ℕ ↦ ENNReal.log (wordComplexity X n : ℝ≥0∞) / (n : EReal)) =ᶠ[atTop]
      (fun n : ℕ ↦ ((Real.log (wordComplexity X n) / n : ℝ) : EReal)) := by
    refine (eventually_ge_atTop 1).mono fun n _ ↦ ?_
    have hm1 : 1 ≤ wordComplexity X n := one_le_wordComplexity hX n
    have hm0 : (wordComplexity X n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmt : (wordComplexity X n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    dsimp only
    rw [ENNReal.log_pos_real hm0 hmt, ENNReal.toReal_natCast, EReal.coe_div, EReal.coe_natCast]
  exact (htend_ereal.congr' hev.symm).limsup_eq

/-- For a nonempty `shift 1`-invariant configuration set `X ⊆ ℕ → A`, the sequence
`((Real.log (wordComplexity X n) / n : ℝ) : EReal)` converges to
`Dynamics.coverEntropy (shift 1) X`. -/
theorem tendsto_log_wordComplexity_div_coverEntropy {X : Set (ℕ → A)} (hX : X.Nonempty)
    (hinv : MapsTo (shift (1 : ℕ)) X X) :
    Tendsto (fun n : ℕ ↦ ((Real.log (wordComplexity X n) / n : ℝ) : EReal)) atTop
      (𝓝 (Dynamics.coverEntropy (shift (1 : ℕ)) X)) := by
  rw [coverEntropy_shift_eq_sInf_log_wordComplexity hX hinv]
  exact EReal.tendsto_coe.mpr (tendsto_log_wordComplexity_div hX hinv)

end CoverEntropyBridge

section FullShiftEntropy

variable {A : Type*} [UniformSpace A] [DiscreteUniformity A] [Fintype A] [Nonempty A]

/-- Over a nonempty finite discrete uniform alphabet `A`, the Bowen--Dinaburg topological cover
entropy of the full shift `univ : Set (ℕ → A)` equals `Real.log (Fintype.card A)`. -/
@[simp]
theorem coverEntropy_shift_univ :
    Dynamics.coverEntropy (shift (1 : ℕ)) (univ : Set (ℕ → A)) =
      ((Real.log (Fintype.card A) : ℝ) : EReal) := by
  rw [coverEntropy_shift_eq_expGrowthSup_wordComplexity]
  have hpow : (fun n : ℕ ↦ (wordComplexity (univ : Set (ℕ → A)) n : ℝ≥0∞)) =
      fun n : ℕ ↦ ((Fintype.card A : ℝ≥0∞) ^ n) := funext fun n ↦ by simp [wordComplexity_univ]
  rw [hpow, ExpGrowth.expGrowthSup_pow]
  have hc0 : (Fintype.card A : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [ENNReal.log_pos_real hc0 (ENNReal.natCast_ne_top _), ENNReal.toReal_natCast]

end FullShiftEntropy

/-! ### 5. Factor inequality for word complexity and topological entropy -/

namespace Subshift

section FactorInequality

/-- **Word-complexity bound under a factor map**: if `Φ : X → Y` is a surjective continuous
shift-equivariant map from a one-sided subshift over a finite discrete alphabet into a subshift
over a discrete alphabet, then there exists `R : ℕ` such that
`Y.wordComplexity n ≤ X.wordComplexity (n + R)` for all `n : ℕ`. -/
theorem exists_wordComplexity_le_of_factor {A B : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B]
    {X : Subshift A ℕ} {Y : Subshift B ℕ} (Φ : X → Y)
    (hcont : Continuous Φ) (hsurj : Surjective Φ)
    (hequiv : ∀ x : X, Φ (X.restrictShift 1 x) = Y.restrictShift 1 (Φ x)) :
    ∃ R : ℕ, ∀ n : ℕ, Y.wordComplexity n ≤ X.wordComplexity (n + R) := by
  rcases (Y : Set (ℕ → B)).eq_empty_or_nonempty with hYempty | hYne
  · exact ⟨0, fun n ↦ by simp [Subshift.wordComplexity_eq, hYempty]⟩
  · have hXne : (X : Set (ℕ → A)).Nonempty := by
      rcases hYne with ⟨y, hy⟩
      obtain ⟨x, _⟩ := hsurj ⟨y, hy⟩
      exact ⟨x.val, x.property⟩
    have hcont0 : Continuous (fun x : X ↦ (Φ x : ℕ → B) 0) :=
      (continuous_apply 0).comp (continuous_subtypeVal.comp hcont)
    have hlocal : ∀ x : X, ∃ U : Finset ℕ,
        ∀ z : X, (∀ i ∈ U, (z : ℕ → A) i = (x : ℕ → A) i) →
          (Φ z : ℕ → B) 0 = (Φ x : ℕ → B) 0 := fun x ↦ by
      obtain ⟨W, hWopen, hWpre⟩ :=
        isOpen_induced_iff.mp ((isOpen_discrete {(Φ x : ℕ → B) 0}).preimage hcont0)
      have hxW : (x : ℕ → A) ∈ W := by
        have hxpre : x ∈ Subtype.val ⁻¹' W := by rw [hWpre]; rfl
        exact hxpre
      obtain ⟨U, u, hu, hUsub⟩ := isOpen_pi_iff.mp hWopen (x : ℕ → A) hxW
      refine ⟨U, fun z hz ↦ ?_⟩
      have hzW : (z : ℕ → A) ∈ W := hUsub fun i hi ↦ by
        rw [hz i (Finset.mem_coe.mp hi)]
        exact (hu i hi).2
      have hzpre : z ∈ (fun z : X ↦ (Φ z : ℕ → B) 0) ⁻¹' {(Φ x : ℕ → B) 0} := by
        rw [← hWpre]
        exact hzW
      exact hzpre
    choose U hU using hlocal
    let V : X → Set X := fun x ↦ Subtype.val ⁻¹' cylinder (U x) (x : ℕ → A)
    have hVopen : ∀ x : X, IsOpen (V x) := fun x ↦
      (isOpen_cylinder (U x) (x : ℕ → A)).preimage continuous_subtypeVal
    obtain ⟨F, hFcov⟩ := isCompact_univ.elim_finite_subcover V hVopen
      (fun x _ ↦ mem_iUnion.mpr ⟨x, fun _ _ ↦ rfl⟩)
    let W : Finset ℕ := F.biUnion U
    let R : ℕ := W.sup id + 1
    have hR0 : ∀ x₁ x₂ : X, (∀ i < R, (x₁ : ℕ → A) i = (x₂ : ℕ → A) i) →
        (Φ x₁ : ℕ → B) 0 = (Φ x₂ : ℕ → B) 0 := fun x₁ x₂ h12 ↦ by
      obtain ⟨x₀, hx₀F, hx₁V⟩ := mem_iUnion₂.mp (hFcov (mem_univ x₁))
      have hsub : U x₀ ⊆ W := Finset.subset_biUnion_of_mem U hx₀F
      have hx₂U : ∀ i ∈ U x₀, (x₂ : ℕ → A) i = (x₀ : ℕ → A) i := fun i hi ↦
        (h12 i (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hsub hi)))).symm.trans (hx₁V i hi)
      exact (hU x₀ x₁ hx₁V).trans (hU x₀ x₂ hx₂U).symm
    have hequiv_iter : ∀ (k : ℕ) (x : X),
        Φ (X.restrictShift k x) = Y.restrictShift k (Φ x) := fun k x ↦ by
      rw [← Subshift.iterate_restrictShift_one X k x,
        ← Subshift.iterate_restrictShift_one Y k (Φ x)]
      exact (Function.Semiconj.iterate_right hequiv k).eq x
    refine ⟨R, fun n ↦ ?_⟩
    rcases n.eq_zero_or_pos with rfl | _
    · rw [Subshift.wordComplexity_eq, Subshift.wordComplexity_eq, wordComplexity_zero hYne,
        zero_add]
      exact one_le_wordComplexity hXne R
    · have hdet : ∀ x₁ x₂ : X,
          (fun i : Fin (n + R) ↦ x₁.val i.val) = (fun i : Fin (n + R) ↦ x₂.val i.val) →
            (fun j : Fin n ↦ (Φ x₁).val j.val) = (fun j : Fin n ↦ (Φ x₂).val j.val) :=
        fun x₁ x₂ h12 ↦ funext fun ⟨k, hk⟩ ↦ by
          have hk0 : (Φ (X.restrictShift k x₁) : ℕ → B) 0 =
              (Φ (X.restrictShift k x₂) : ℕ → B) 0 :=
            hR0 (X.restrictShift k x₁) (X.restrictShift k x₂) fun i hi ↦
              congrFun h12 ⟨k + i, by omega⟩
          simpa [hequiv_iter k, Subshift.coe_restrictShift, shift_apply] using hk0
      choose preX hpreX using fun w : prefixBlocks (X : Set (ℕ → A)) (n + R) ↦ w.property
      let proj : prefixBlocks (X : Set (ℕ → A)) (n + R) → prefixBlocks (Y : Set (ℕ → B)) n :=
        fun w ↦ ⟨fun j ↦ (Φ ⟨preX w, (hpreX w).1⟩).val j.val,
          ⟨(Φ ⟨preX w, (hpreX w).1⟩).val, (Φ ⟨preX w, (hpreX w).1⟩).property, rfl⟩⟩
      refine Nat.card_le_card_of_surjective proj ?_
      rintro ⟨_, y, hy, rfl⟩
      obtain ⟨x, hxΦ⟩ := hsurj ⟨y, hy⟩
      let w : prefixBlocks (X : Set (ℕ → A)) (n + R) :=
          ⟨fun i ↦ x.val i.val, ⟨x.val, x.property, rfl⟩⟩
      refine ⟨w, Subtype.ext ?_⟩
      change (fun j : Fin n ↦ (Φ ⟨preX w, (hpreX w).1⟩).val j.val) = (fun j : Fin n ↦ y j.val)
      rw [hdet ⟨preX w, (hpreX w).1⟩ x (hpreX w).2, hxΦ]

/-- **Topological cover entropy inequality under a factor map**: if `Φ : X → Y` is a surjective
continuous shift-equivariant factor map between one-sided subshifts over finite discrete uniform
alphabets, then `Dynamics.coverEntropy (shift 1) Y ≤ Dynamics.coverEntropy (shift 1) X`. -/
theorem coverEntropy_le_of_factor {A B : Type*}
    [UniformSpace A] [DiscreteUniformity A] [Finite A]
    [UniformSpace B] [DiscreteUniformity B] [Finite B]
    {X : Subshift A ℕ} {Y : Subshift B ℕ} (Φ : X → Y)
    (hcont : Continuous Φ) (hsurj : Surjective Φ)
    (hequiv : ∀ x : X, Φ (X.restrictShift 1 x) = Y.restrictShift 1 (Φ x)) :
    Dynamics.coverEntropy (shift (1 : ℕ)) (Y : Set (ℕ → B)) ≤
      Dynamics.coverEntropy (shift (1 : ℕ)) (X : Set (ℕ → A)) := by
  obtain ⟨R, hR⟩ := exists_wordComplexity_le_of_factor Φ hcont hsurj hequiv
  rw [coverEntropy_shift_eq_expGrowthSup_wordComplexity (Y : Set (ℕ → B)),
    coverEntropy_shift_eq_expGrowthSup_wordComplexity (X : Set (ℕ → A))]
  have hle : ∀ n : ℕ, (Y.wordComplexity n : ℝ≥0∞) ≤ (X.wordComplexity (n + R) : ℝ≥0∞) :=
    fun n ↦ Nat.cast_le.mpr (hR n)
  have hmono : Monotone (fun n : ℕ ↦ (X.wordComplexity n : ℝ≥0∞)) :=
    fun _ _ hmn ↦ Nat.cast_le.mpr (wordComplexity_monotone (X : Set (ℕ → A)) hmn)
  calc
    ExpGrowth.expGrowthSup (fun n : ℕ ↦ (Y.wordComplexity n : ℝ≥0∞))
        ≤ ExpGrowth.expGrowthSup (fun n : ℕ ↦ (X.wordComplexity (n + R) : ℝ≥0∞)) :=
      ExpGrowth.expGrowthSup_monotone hle
    _ = (1 : EReal) * ExpGrowth.expGrowthSup (fun n : ℕ ↦ (X.wordComplexity n : ℝ≥0∞)) :=
      hmono.expGrowthSup_comp (v := fun n ↦ n + R) (tendsto_nat_add_div_ereal R)
        one_ne_zero (EReal.coe_ne_top 1)
    _ = ExpGrowth.expGrowthSup (fun n : ℕ ↦ (X.wordComplexity n : ℝ≥0∞)) := one_mul _

end FactorInequality

end Subshift

/-! ### 6. Concrete entropy separation witnesses on `ℕ → Bool` -/

section ConcreteWitnesses

/-- The all-`false` sequence belongs to `sunnySideUpSubshift`. -/
theorem const_false_mem_sunnySideUpSubshift :
    (fun _ : ℕ ↦ false) ∈ sunnySideUpSubshift := by
  rw [mem_sunnySideUpSubshift_iff]
  intro _ _ _ ⟨h, _⟩
  exact Bool.false_ne_true h

/-- Every length-`n` prefix block of `sunnySideUpSubshift` has at most one `true` coordinate, and
conversely every word in `Fin n → Bool` with at most one `true` coordinate occurs in
`sunnySideUpSubshift`. -/
theorem prefixBlocks_sunnySideUpSubshift (n : ℕ) :
    prefixBlocks (sunnySideUpSubshift : Set (ℕ → Bool)) n =
      {w : Fin n → Bool | ∀ i j : Fin n, i ≠ j → ¬ (w i = true ∧ w j = true)} := by
  ext w
  simp only [mem_prefixBlocks_iff, Set.mem_ofPred_eq]
  refine ⟨?_, fun hw ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩ i j hij htrue
    exact mem_sunnySideUpSubshift_iff.mp hx i.val j.val (fun h ↦ hij (Fin.ext h)) htrue
  · classical
    by_cases hex : ∃ i : Fin n, w i = true
    · obtain ⟨i₀, hi₀⟩ := hex
      refine ⟨fun k ↦ decide (k = i₀.val), single_true_mem_sunnySideUpSubshift i₀.val,
        funext fun j ↦ ?_⟩
      by_cases hji : j = i₀
      · subst hji; simp [hi₀]
      · have hjf : w j = false := Bool.eq_false_iff.mpr fun hwj ↦ hw j i₀ hji ⟨hwj, hi₀⟩
        have hjne : j.val ≠ i₀.val := fun h ↦ hji (Fin.ext h)
        simp [hjne, hjf]
    · push Not at hex
      exact ⟨fun _ ↦ false, const_false_mem_sunnySideUpSubshift,
        funext fun j ↦ by simpa using (hex j).symm⟩

/-- Explicit bijection between `Option (Fin n)` and the length-`n` prefix blocks of
`sunnySideUpSubshift`, sending `none` to the all-`false` word and `some i` to the word with a
single `true` at position `i`. -/
def optionFinEquivPrefixBlocksSunnySideUp (n : ℕ) :
    Option (Fin n) ≃ prefixBlocks (sunnySideUpSubshift : Set (ℕ → Bool)) n where
  toFun o := ⟨fun j ↦ match o with | none => false | some i => decide (j = i), by
    rw [prefixBlocks_sunnySideUpSubshift]
    intro j₁ j₂ hne ⟨h₁, h₂⟩
    cases o with
    | none => exact Bool.false_ne_true h₁
    | some i => exact hne ((of_decide_eq_true h₁).trans (of_decide_eq_true h₂).symm)⟩
  invFun w := if h : ∃ i : Fin n, w.val i = true then some (Classical.choose h) else none
  left_inv o := by
    cases o with
    | none => simp
    | some i =>
      have hex : ∃ j : Fin n, decide (j = i) = true := ⟨i, by simp⟩
      dsimp only
      rw [dite_eq_left hex]
      exact congrArg some (of_decide_eq_true (Classical.choose_spec hex))
  right_inv w := by
    have hw := (prefixBlocks_sunnySideUpSubshift n).subset w.property
    refine Subtype.ext (funext fun j ↦ ?_)
    dsimp only
    by_cases hex : ∃ i : Fin n, w.val i = true
    · rw [dite_eq_left hex]
      have hi₀ : w.val (Classical.choose hex) = true := Classical.choose_spec hex
      by_cases hji : j = Classical.choose hex
      · simp [hji, hi₀]
      · simp [hji, Bool.eq_false_iff.mpr fun hwj ↦ hw j (Classical.choose hex) hji ⟨hwj, hi₀⟩]
    · rw [dite_eq_right hex]; push Not at hex; simpa using (hex j).symm

/-- Under `optionFinEquivPrefixBlocksSunnySideUp n`, `none` maps to the all-`false` block. -/
@[simp]
theorem optionFinEquivPrefixBlocksSunnySideUp_apply_none (n : ℕ) (j : Fin n) :
    (optionFinEquivPrefixBlocksSunnySideUp n none : Fin n → Bool) j = false := rfl

/-- Under `optionFinEquivPrefixBlocksSunnySideUp n`, `some i` maps to the indicator block of `i`. -/
@[simp]
theorem optionFinEquivPrefixBlocksSunnySideUp_apply_some (n : ℕ) (i j : Fin n) :
    (optionFinEquivPrefixBlocksSunnySideUp n (some i) : Fin n → Bool) j = decide (j = i) := rfl

/-- The inverse of `optionFinEquivPrefixBlocksSunnySideUp n` extracts the unique `true` coordinate,
if one exists. -/
@[simp]
theorem optionFinEquivPrefixBlocksSunnySideUp_symm_apply (n : ℕ)
    (w : prefixBlocks (sunnySideUpSubshift : Set (ℕ → Bool)) n) :
    (optionFinEquivPrefixBlocksSunnySideUp n).symm w =
      if h : ∃ i : Fin n, w.val i = true then some (Classical.choose h) else none := rfl

/-- **Word complexity of the sunny-side-up subshift**: `sunnySideUpSubshift` has linear word
complexity `p(n) = n + 1` for every `n : ℕ`. -/
@[simp]
theorem wordComplexity_sunnySideUpSubshift (n : ℕ) :
    wordComplexity (sunnySideUpSubshift : Set (ℕ → Bool)) n = n + 1 := by
  rw [wordComplexity, ← Nat.card_congr (optionFinEquivPrefixBlocksSunnySideUp n),
    Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- **Zero topological entropy of the sunny-side-up subshift**: despite being infinite,
`sunnySideUpSubshift` has Bowen--Dinaburg topological cover entropy `0`. -/
@[simp]
theorem coverEntropy_sunnySideUpSubshift :
    Dynamics.coverEntropy (shift (1 : ℕ)) (sunnySideUpSubshift : Set (ℕ → Bool)) = 0 := by
  have hne : (sunnySideUpSubshift : Set (ℕ → Bool)).Nonempty :=
    ⟨_, const_false_mem_sunnySideUpSubshift⟩
  refine le_antisymm ?_ (Dynamics.coverEntropy_nonneg (shift (1 : ℕ)) hne)
  rw [coverEntropy_shift_eq_sInf_log_wordComplexity hne (sunnySideUpSubshift.mapsTo 1)]
  refine EReal.coe_nonpos.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  have hm1 : 1 ≤ m := by
    have hpos : (0 : ℝ) < 4 / ε := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.cast_pos.mp (hpos.trans hm)).ne'
  refine (csInf_le (bddBelow_image_log_wordComplexity_div hne)
    ⟨m ^ 2, mem_Ici.mpr (Nat.one_le_pow 2 m hm1), rfl⟩).trans ?_
  dsimp only
  rw [wordComplexity_sunnySideUpSubshift]
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < m := by positivity
  have hlog_le : Real.log ((m ^ 2 + 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
    have hle : ((m ^ 2 + 1 : ℕ) : ℝ) ≤ (2 * (m : ℝ)) ^ 2 := by push_cast; nlinarith
    have hpow : Real.log ((2 * (m : ℝ)) ^ 2) = 2 * Real.log (2 * (m : ℝ)) := by
      rw [Real.log_pow]; ring
    linarith [Real.log_le_log (by positivity) hle, hpow,
      Real.log_le_sub_one_of_pos (show 0 < 2 * (m : ℝ) by positivity)]
  calc
    Real.log ((m ^ 2 + 1 : ℕ) : ℝ) / ((m ^ 2 : ℕ) : ℝ)
        ≤ (4 * (m : ℝ)) / ((m : ℝ) ^ 2) := by
      rw [Nat.cast_pow]
      exact div_le_div_of_nonneg_right hlog_le (by positivity)
    _ = 4 / (m : ℝ) := by field_simp
    _ ≤ ε := by
      rw [div_le_iff₀ hm_pos]
      linarith [(div_lt_iff₀ hε).mp hm]

/-- The binary full shift `univ : Set (ℕ → Bool)` has Bowen--Dinaburg topological cover entropy
`Real.log 2`. -/
theorem coverEntropy_fullShift_bool :
    Dynamics.coverEntropy (shift (1 : ℕ)) (univ : Set (ℕ → Bool)) =
      ((Real.log 2 : ℝ) : EReal) := by
  simp

/-- The binary full shift `univ : Set (ℕ → Bool)` has strictly positive topological cover entropy,
separating positive-entropy shifts from infinite zero-entropy subshifts such as
`sunnySideUpSubshift`. -/
theorem coverEntropy_fullShift_bool_pos :
    0 < Dynamics.coverEntropy (shift (1 : ℕ)) (univ : Set (ℕ → Bool)) := by
  rw [coverEntropy_fullShift_bool]
  exact EReal.coe_pos.mpr (Real.log_pos (by norm_num))

/-- Non-vacuity and separation witness: on `ℕ → Bool`, there exist both a nonempty proper infinite
subshift of zero topological entropy and a subshift of strictly positive topological entropy. -/
theorem exists_subshift_entropy_zero_and_pos :
    ∃ X Y : Subshift Bool ℕ, ⊥ < X ∧ ⊥ < Y ∧
      Dynamics.coverEntropy (shift (1 : ℕ)) (X : Set (ℕ → Bool)) = 0 ∧
      0 < Dynamics.coverEntropy (shift (1 : ℕ)) (Y : Set (ℕ → Bool)) :=
  ⟨sunnySideUpSubshift, ⊤, bot_lt_sunnySideUpSubshift,
    bot_lt_iff_ne_bot.mpr (Subshift.coe_nonempty.mp ⟨fun _ ↦ false, mem_univ _⟩),
    coverEntropy_sunnySideUpSubshift, coverEntropy_fullShift_bool_pos⟩

end ConcreteWitnesses

end SymbolicDynamics.FullShift
