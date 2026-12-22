module

public import PaperLib.InformationTheory.Coding.Insdel
public import PaperLib.InformationTheory.Coding.VarshamovTenengolts
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Deletion Codes, Insdel Equivalence, and Unconditional Single-Deletion Bounds

This module formalizes $k$-deletion codes over an arbitrary alphabet
(`PaperLib.Set.IsDeletionCode`), proves Levenshtein's longest-common-subsequence characterization
and equivalence between $k$-deletion codes and $k$-insdel-correcting codes
(`PaperLib.Set.isDeletionCode_iff_lcsLength`, `PaperLib.Set.isDeletionCode_iff_isInsdelCorrecting`),
establishes that every binary Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is a $1$-deletion and
$1$-insdel-correcting code (`PaperLib.isDeletionCode_vtCode`, `PaperLib.isInsdelCorrecting_vtCode`),
derives the unconditional $k = 1$ pigeonhole and logarithmic lower bounds under standard Lean
axioms (`PaperLib.Set.exists_isDeletionCode_one_card_ge`,
`PaperLib.Set.exists_isDeletionCode_one_log_bound`), and establishes the $n \le k$ subsingleton
collapse and $k = n$ sharpness counterexample (`PaperLib.Set.card_le_one_of_isDeletionCode_of_le`,
`PaperLib.Set.not_exists_isDeletionCode_self_card_ge_two_pow_div`).

## Main definitions

* `PaperLib.Set.IsDeletionCode`: $k$-deletion codes $C \subseteq \alpha^n$ in which no two
  distinct codewords share a common subsequence of length $n - k$.
* `PaperLib.Set.maxDeletionCodeCard`: maximum cardinality of a $k$-deletion code of block length
  $n$ over an alphabet $\alpha$.

## Main results

* `PaperLib.Set.isDeletionCode_empty`, `PaperLib.Set.isDeletionCode_singleton`,
  `PaperLib.Set.IsDeletionCode.subset`, `PaperLib.Set.isDeletionCode_zero`,
  `PaperLib.Set.IsDeletionCode.mono`, `PaperLib.Set.isDeletionCode_preimage_comp_of_injective`,
  `PaperLib.Set.isDeletionCode_image_comp_of_injective`: structural closure and alphabet-transport
  properties of $k$-deletion codes.
* `PaperLib.Set.isDeletionCode_iff_lcsLength`, `PaperLib.Set.isDeletionCode_iff_insdelDist`,
  `PaperLib.Set.IsDeletionCode.isInsdelCorrecting`,
  `PaperLib.Set.isDeletionCode_iff_isInsdelCorrecting`: Levenshtein's LCS, insdel-distance, and
  $k$-insdel-correcting characterizations for $k \le n$.
* `PaperLib.Set.IsDeletionCode.ncard_le_pow_sub`, `PaperLib.Set.maxDeletionCodeCard_le_pow_sub`,
  `PaperLib.Set.maxDeletionCodeCard_zero`, `PaperLib.Set.maxDeletionCodeCard_of_le`,
  `PaperLib.Set.maxDeletionCodeCard_congr`, `PaperLib.Set.maxDeletionCodeCard_anti`,
  `PaperLib.Set.maxDeletionCodeCard_eq_sup_card`: prefix bound, boundary values, alphabet
  invariance, antitonicity, and finite-supremum formula for `maxDeletionCodeCard`.
* `PaperLib.isDeletionCode_vtCode`, `PaperLib.isInsdelCorrecting_vtCode`: every
  Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is a $1$-deletion and $1$-insdel-correcting code.
* `PaperLib.Set.exists_isDeletionCode_one_card_ge`,
  `PaperLib.Set.exists_isDeletionCode_one_log_bound`: unconditional $k = 1$ binary deletion code
  existence bounds $|C| \ge 2^n / (n + 1)$ and $|C| \ge \frac{1}{2} 2^n \log n / n^2$ proved under
  standard Lean axioms.
* `PaperLib.Set.card_le_one_of_isDeletionCode_of_le`,
  `PaperLib.Set.not_exists_isDeletionCode_self_card_ge_two_pow_div`: subsingleton collapse
  $|C| \le 1$ when $n \le k$ and sharpness of $k < n$.

## References

* N. Alon, G. Bourla, B. Graham, X. He, and N. Kravitz, *Logarithmically Larger Deletion Codes of
  All Distances*, IEEE Trans. Inform. Theory **70**(1) (2024), 125–130,
  doi:10.1109/tit.2023.3304565.
* V. I. Levenshteĭn, *Binary codes capable of correcting deletions, insertions, and reversals*,
  Soviet Physics Doklady **10** (1965), 707–710, Zbl 0149.15905.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, 1977, ISBN 0-444-85193-3, Zbl 0369.94008.
* R. M. Roth, *Introduction to Coding Theory*, Cambridge University Press, 2006,
  ISBN 0-521-84504-1, doi:10.1017/cbo9780511808968.
* Andrew D. Lin, *Lower Bounds for all List-Decodable Deletion Codes*, arXiv:2609.26650 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset List

namespace PaperLib

/-! ### Deletion codes and Levenshtein's insdel equivalence -/

section DeletionCodes

namespace Set

variable {n : ℕ} {α : Type*}

/-- A block code $C \subseteq \alpha^n$ is a *$k$-deletion code* if no two distinct codewords
$c, c' \in C$ share a common subsequence $y \in \alpha^*$ of length $n - k$. -/
@[expose]
def IsDeletionCode (C : _root_.Set (Fin n → α)) (k : ℕ) : Prop :=
  ∀ c ∈ C, ∀ c' ∈ C, ∀ y : _root_.List α,
    y.length = n - k → y <+ _root_.List.ofFn c → y <+ _root_.List.ofFn c' → c = c'

/-- The empty code is a $k$-deletion code for every $k$. -/
theorem isDeletionCode_empty (α : Type*) (n k : ℕ) :
    IsDeletionCode (∅ : _root_.Set (Fin n → α)) k :=
  fun _ hc ↦ hc.elim

/-- Every singleton code $\{c\}$ is a $k$-deletion code for every $k$. -/
theorem isDeletionCode_singleton (c : Fin n → α) (k : ℕ) :
    IsDeletionCode ({c} : _root_.Set (Fin n → α)) k :=
  fun _ hc₁ _ hc₂ _ _ _ _ ↦ hc₁.trans hc₂.symm

/-- Subcodes of $k$-deletion codes remain $k$-deletion codes. -/
theorem IsDeletionCode.subset {C₁ C₂ : _root_.Set (Fin n → α)} {k : ℕ} (hsub : C₁ ⊆ C₂)
    (h : IsDeletionCode C₂ k) : IsDeletionCode C₁ k :=
  fun c hc c' hc' y hlen h₁ h₂ ↦ h c (hsub hc) c' (hsub hc') y hlen h₁ h₂

/-- Every code $C \subseteq \alpha^n$ is a $0$-deletion code. -/
@[simp]
theorem isDeletionCode_zero (C : _root_.Set (Fin n → α)) : IsDeletionCode C 0 := by
  intro c _ c' _ y hlen h₁ h₂
  rw [Nat.sub_zero] at hlen
  have heq₁ : y = _root_.List.ofFn c :=
    h₁.eq_of_length (hlen.trans (_root_.List.length_ofFn (f := c)).symm)
  have heq₂ : y = _root_.List.ofFn c' :=
    h₂.eq_of_length (hlen.trans (_root_.List.length_ofFn (f := c')).symm)
  exact _root_.List.ofFn_inj.mp (heq₁.symm.trans heq₂)

/-- Monotonicity of deletion codes in the deletion radius: if $k_1 \le k_2$ and $C$ is a
$k_2$-deletion code, then $C$ is a $k_1$-deletion code. -/
theorem IsDeletionCode.mono {C : _root_.Set (Fin n → α)} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (h : IsDeletionCode C k₂) : IsDeletionCode C k₁ := by
  intro c hc c' hc' y hlen h₁ h₂
  refine h c hc c' hc' (y.take (n - k₂)) ?_
    ((_root_.List.take_sublist (n - k₂) y).trans h₁)
    ((_root_.List.take_sublist (n - k₂) y).trans h₂)
  rw [_root_.List.length_take, hlen]
  omega

private lemma ofFn_comp {n : ℕ} {α β : Type*} (f : α → β) (c : Fin n → α) :
    _root_.List.ofFn (f ∘ c) = (_root_.List.ofFn c).map f :=
  _root_.List.ext_getElem (by simp) fun _ _ _ ↦ by simp

/-- Pullback of a $k$-deletion code along an injective alphabet map $f : \alpha \to \beta$. -/
theorem isDeletionCode_preimage_comp_of_injective {β : Type*} {f : α → β}
    (hf : Function.Injective f) {C : _root_.Set (Fin n → β)} {k : ℕ} (hC : IsDeletionCode C k) :
    IsDeletionCode ((fun c : Fin n → α ↦ f ∘ c) ⁻¹' C) k := by
  intro c hc c' hc' y hlen h₁ h₂
  have hmap : f ∘ c = f ∘ c' :=
    hC (f ∘ c) hc (f ∘ c') hc' (y.map f) (by simp [hlen])
      (by rw [ofFn_comp]; exact h₁.map f)
      (by rw [ofFn_comp]; exact h₂.map f)
  exact funext fun i ↦ hf (congrFun hmap i)

/-- Pushforward of a $k$-deletion code along an injective alphabet map $f : \alpha \to \beta$. -/
theorem isDeletionCode_image_comp_of_injective {β : Type*} {f : α → β}
    (hf : Function.Injective f) {C : _root_.Set (Fin n → α)} {k : ℕ} (hC : IsDeletionCode C k) :
    IsDeletionCode ((fun c : Fin n → α ↦ f ∘ c) '' C) k := by
  rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩ y hlen h₁ h₂
  rw [ofFn_comp] at h₁ h₂
  obtain ⟨z, hz, rfl⟩ := _root_.List.sublist_map_iff.mp h₁
  obtain ⟨z', hz', hzz'⟩ := _root_.List.sublist_map_iff.mp h₂
  have hzeq : z' = z := _root_.List.map_injective_iff.mpr hf hzz'.symm
  rw [_root_.List.length_map] at hlen
  exact congrArg (f ∘ ·) (hC c hc c' hc' z hlen hz (hzeq ▸ hz'))

/-- **Levenshtein's LCS characterization of $k$-deletion codes**: for $k \le n$, a code
$C \subseteq \alpha^n$ is a $k$-deletion code if and only if
$\mathrm{LCS}(c, c') + k + 1 \le n$ for all distinct codewords $c, c' \in C$. -/
theorem isDeletionCode_iff_lcsLength [DecidableEq α] {C : _root_.Set (Fin n → α)} {k : ℕ}
    (hkn : k ≤ n) :
    IsDeletionCode C k ↔
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        _root_.List.lcsLength (_root_.List.ofFn c) (_root_.List.ofFn c') + k + 1 ≤ n := by
  constructor
  · intro hC c hc c' hc' hne
    by_contra hgt
    obtain ⟨w, hw₁, hw₂, hlen⟩ :=
      _root_.List.exists_sublist_length_eq_lcsLength
        (_root_.List.ofFn c) (_root_.List.ofFn c')
    have htake_len : (w.take (n - k)).length = n - k := by
      rw [_root_.List.length_take]
      omega
    exact hne (hC c hc c' hc' (w.take (n - k)) htake_len
      ((_root_.List.take_sublist (n - k) w).trans hw₁)
      ((_root_.List.take_sublist (n - k) w).trans hw₂))
  · intro hlcs c hc c' hc' y hlen h₁ h₂
    by_contra hne
    have hle := _root_.List.length_le_lcsLength_of_sublist h₁ h₂
    have hbound := hlcs c hc c' hc' hne
    omega

/-- **Insdel-distance characterization of $k$-deletion codes**: for $k \le n$, a code
$C \subseteq \alpha^n$ is a $k$-deletion code if and only if every pair of distinct codewords
satisfies $\mathrm{ID}(c, c') \ge 2 k + 2$. -/
theorem isDeletionCode_iff_insdelDist [DecidableEq α] {C : _root_.Set (Fin n → α)} {k : ℕ}
    (hkn : k ≤ n) :
    IsDeletionCode C k ↔
      ∀ c ∈ C, ∀ c' ∈ C, c ≠ c' →
        2 * k + 2 ≤ PaperLib.List.insdelDist (_root_.List.ofFn c) (_root_.List.ofFn c') := by
  rw [isDeletionCode_iff_lcsLength hkn]
  refine forall₂_congr fun c _ ↦ forall₂_congr fun c' _ ↦ imp_congr_right fun _ ↦ ?_
  have hid :=
    PaperLib.List.insdelDist_add_two_mul_lcsLength (_root_.List.ofFn c) (_root_.List.ofFn c')
  rw [_root_.List.length_ofFn, _root_.List.length_ofFn] at hid
  omega

/-- Every $k$-deletion code $C \subseteq \alpha^n$ is $k$-insdel-correcting. -/
theorem IsDeletionCode.isInsdelCorrecting {C : _root_.Set (Fin n → α)} {k : ℕ}
    (hC : IsDeletionCode C k) : PaperLib.Set.IsInsdelCorrecting C k := by
  classical
  rcases le_or_gt k n with hkn | hnk
  · exact PaperLib.Set.isInsdelCorrecting_iff_lcsLength.mpr
      ((isDeletionCode_iff_lcsLength hkn).mp hC)
  · intro c hc c' hc' _ _ _
    exact hC c hc c' hc' [] (by simp; omega)
      (_root_.List.nil_sublist _) (_root_.List.nil_sublist _)

/-- **Levenshtein's equivalence**: for $k \le n$, a code $C \subseteq \alpha^n$ is a $k$-deletion
code if and only if $C$ is $k$-insdel-correcting. -/
theorem isDeletionCode_iff_isInsdelCorrecting {C : _root_.Set (Fin n → α)} {k : ℕ} (hkn : k ≤ n) :
    IsDeletionCode C k ↔ PaperLib.Set.IsInsdelCorrecting C k := by
  classical
  exact (isDeletionCode_iff_lcsLength hkn).trans
    PaperLib.Set.isInsdelCorrecting_iff_lcsLength.symm

/-- Prefix projection bound: for a finite alphabet $\alpha$, every $k$-deletion code
$C \subseteq \alpha^n$ satisfies $|C| \le |\alpha|^{n - k}$. -/
theorem IsDeletionCode.ncard_le_pow_sub [Fintype α] {C : _root_.Set (Fin n → α)} {k : ℕ}
    (hC : IsDeletionCode C k) :
    C.ncard ≤ Fintype.card α ^ (n - k) := by
  let pref : (Fin n → α) → (Fin (n - k) → α) := fun c i ↦ c (Fin.castLE (Nat.sub_le n k) i)
  have hpref_sub : ∀ c : Fin n → α, _root_.List.ofFn (pref c) <+ _root_.List.ofFn c := by
    intro c
    have htake : _root_.List.ofFn (pref c) = (_root_.List.ofFn c).take (n - k) := by
      refine _root_.List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
      simp [pref]
    exact htake ▸ _root_.List.take_sublist (n - k) (_root_.List.ofFn c)
  have hinj : _root_.Set.InjOn pref C := by
    intro c hc c' hc' heq
    refine hC c hc c' hc' (_root_.List.ofFn (pref c)) (_root_.List.length_ofFn)
      (hpref_sub c) (heq ▸ hpref_sub c')
  calc C.ncard
      = (pref '' C).ncard := hinj.ncard_image.symm
    _ ≤ (_root_.Set.univ : _root_.Set (Fin (n - k) → α)).ncard :=
        _root_.Set.ncard_le_ncard (_root_.Set.subset_univ _) (_root_.Set.toFinite _)
    _ = Fintype.card α ^ (n - k) := by simp [_root_.Set.ncard_univ]

/-- Prefix projection bound for finite $k$-deletion codes: `#C ≤ Fintype.card α ^ (n - k)`. -/
theorem IsDeletionCode.card_le_pow_sub [Fintype α] {C : Finset (Fin n → α)} {k : ℕ}
    (hC : IsDeletionCode (C : _root_.Set (Fin n → α)) k) :
    #C ≤ Fintype.card α ^ (n - k) := by
  simpa [_root_.Set.ncard_coe_finset] using hC.ncard_le_pow_sub

/-- Maximum cardinality of a $k$-deletion code of block length $n$ over an alphabet $\alpha$. -/
@[expose]
noncomputable def maxDeletionCodeCard (α : Type*) (n k : ℕ) : ℕ :=
  sSup {M : ℕ | ∃ C : _root_.Set (Fin n → α), IsDeletionCode C k ∧ C.ncard = M}

/-- Definitional unfolding of `PaperLib.Set.maxDeletionCodeCard`. -/
theorem maxDeletionCodeCard_def (α : Type*) (n k : ℕ) :
    maxDeletionCodeCard α n k =
      sSup {M : ℕ | ∃ C : _root_.Set (Fin n → α), IsDeletionCode C k ∧ C.ncard = M} :=
  rfl

private lemma maxDeletionCodeCard_set_nonempty (α : Type*) (n k : ℕ) :
    {M : ℕ | ∃ C : _root_.Set (Fin n → α), IsDeletionCode C k ∧ C.ncard = M}.Nonempty :=
  ⟨0, ∅, isDeletionCode_empty α n k, _root_.Set.ncard_empty _⟩

private lemma maxDeletionCodeCard_set_bddAbove (α : Type*) [Finite α] (n k : ℕ) :
    BddAbove {M : ℕ | ∃ C : _root_.Set (Fin n → α), IsDeletionCode C k ∧ C.ncard = M} := by
  refine ⟨Nat.card (Fin n → α), ?_⟩
  rintro M ⟨C, _, rfl⟩
  calc C.ncard
      ≤ (_root_.Set.univ : _root_.Set (Fin n → α)).ncard :=
        _root_.Set.ncard_le_ncard (_root_.Set.subset_univ C) (_root_.Set.toFinite _)
    _ = Nat.card (Fin n → α) := _root_.Set.ncard_univ _

/-- Every $k$-deletion code $C \subseteq \alpha^n$ has `Set.ncard` at most
`maxDeletionCodeCard α n k`. -/
theorem IsDeletionCode.ncard_le_maxDeletionCodeCard [Finite α] {C : _root_.Set (Fin n → α)}
    {k : ℕ} (hC : IsDeletionCode C k) :
    C.ncard ≤ maxDeletionCodeCard α n k :=
  le_csSup (maxDeletionCodeCard_set_bddAbove α n k) ⟨C, hC, rfl⟩

/-- Every finite $k$-deletion code $C \subseteq \alpha^n$ has cardinality at most
`maxDeletionCodeCard α n k`. -/
theorem IsDeletionCode.card_le_maxDeletionCodeCard [Finite α] {C : Finset (Fin n → α)} {k : ℕ}
    (hC : IsDeletionCode (C : _root_.Set (Fin n → α)) k) :
    #C ≤ maxDeletionCodeCard α n k := by
  simpa [_root_.Set.ncard_coe_finset] using hC.ncard_le_maxDeletionCodeCard

/-- Existence of an optimal $k$-deletion code $C \subseteq \alpha^n$ attaining
`maxDeletionCodeCard α n k`. -/
theorem exists_isDeletionCode_ncard_eq_maxDeletionCodeCard (α : Type*) [Finite α] (n k : ℕ) :
    ∃ C : _root_.Set (Fin n → α), IsDeletionCode C k ∧ C.ncard = maxDeletionCodeCard α n k :=
  Nat.sSup_mem (maxDeletionCodeCard_set_nonempty α n k) (maxDeletionCodeCard_set_bddAbove α n k)

/-- Existence of an optimal finite $k$-deletion code attaining `maxDeletionCodeCard α n k`. -/
theorem exists_isDeletionCode_card_eq_maxDeletionCodeCard (α : Type*) [Finite α] (n k : ℕ) :
    ∃ C : Finset (Fin n → α),
      IsDeletionCode (C : _root_.Set (Fin n → α)) k ∧ #C = maxDeletionCodeCard α n k := by
  obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_ncard_eq_maxDeletionCodeCard α n k
  have hfin : C.Finite := _root_.Set.toFinite C
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · simpa [_root_.Set.Finite.coe_toFinset] using hC
  · rwa [← _root_.Set.ncard_eq_toFinset_card C hfin]

/-- Finite-supremum formula for `PaperLib.Set.maxDeletionCodeCard` over a `Fintype` alphabet. -/
theorem maxDeletionCodeCard_eq_sup_card (α : Type*) [Fintype α] (n k : ℕ) :
    maxDeletionCodeCard α n k =
      @Finset.sup ℕ (Finset (Fin n → α)) _ _
        (@Finset.filter (Finset (Fin n → α))
          (fun C ↦ IsDeletionCode (C : _root_.Set (Fin n → α)) k)
          (Classical.decPred _) Finset.univ)
        Finset.card := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_card_eq_maxDeletionCodeCard α n k
    rw [← hcard]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ C, hC⟩)
  · exact Finset.sup_le fun C hC ↦ (Finset.mem_filter.mp hC).2.card_le_maxDeletionCodeCard

private lemma maxDeletionCodeCard_le_of_injective {α β : Type*} [Finite α] [Finite β]
    {f : α → β} (hf : Function.Injective f) (n k : ℕ) :
    maxDeletionCodeCard α n k ≤ maxDeletionCodeCard β n k := by
  obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_ncard_eq_maxDeletionCodeCard α n k
  have hinj : Function.Injective (fun c : Fin n → α ↦ f ∘ c) :=
    fun c₁ c₂ h ↦ funext fun i ↦ hf (congrFun h i)
  have himg : IsDeletionCode ((fun c : Fin n → α ↦ f ∘ c) '' C) k :=
    isDeletionCode_image_comp_of_injective hf hC
  rw [← hcard, ← _root_.Set.ncard_image_of_injective C hinj]
  exact himg.ncard_le_maxDeletionCodeCard

/-- Alphabet-equivalence invariance of `PaperLib.Set.maxDeletionCodeCard`. -/
theorem maxDeletionCodeCard_congr {β : Type*} [Finite α] [Finite β] (e : α ≃ β) (n k : ℕ) :
    maxDeletionCodeCard α n k = maxDeletionCodeCard β n k :=
  le_antisymm (maxDeletionCodeCard_le_of_injective e.injective n k)
    (maxDeletionCodeCard_le_of_injective e.symm.injective n k)

/-- Antitonicity of `PaperLib.Set.maxDeletionCodeCard` in the deletion radius $k$. -/
theorem maxDeletionCodeCard_anti (α : Type*) [Finite α] (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    maxDeletionCodeCard α n k₂ ≤ maxDeletionCodeCard α n k₁ := by
  obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_ncard_eq_maxDeletionCodeCard α n k₂
  exact hcard ▸ (hC.mono hk).ncard_le_maxDeletionCodeCard

/-- Prefix projection bound for `PaperLib.Set.maxDeletionCodeCard`:
`maxDeletionCodeCard α n k ≤ Fintype.card α ^ (n - k)`. -/
theorem maxDeletionCodeCard_le_pow_sub [Fintype α] (n k : ℕ) :
    maxDeletionCodeCard α n k ≤ Fintype.card α ^ (n - k) := by
  obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_ncard_eq_maxDeletionCodeCard α n k
  exact hcard ▸ hC.ncard_le_pow_sub

/-- Boundary value at $k = 0$: `maxDeletionCodeCard α n 0 = Fintype.card α ^ n`. -/
theorem maxDeletionCodeCard_zero [Fintype α] (n : ℕ) :
    maxDeletionCodeCard α n 0 = Fintype.card α ^ n := by
  refine le_antisymm (by simpa using maxDeletionCodeCard_le_pow_sub (α := α) n 0) ?_
  have h :=
    (isDeletionCode_zero (_root_.Set.univ : _root_.Set (Fin n → α))).ncard_le_maxDeletionCodeCard
  simpa [_root_.Set.ncard_univ] using h

/-- Boundary value for $n \le k$ over a nonempty finite alphabet:
`maxDeletionCodeCard α n k = 1`. -/
theorem maxDeletionCodeCard_of_le [Finite α] [Nonempty α] {n k : ℕ} (hnk : n ≤ k) :
    maxDeletionCodeCard α n k = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_card_eq_maxDeletionCodeCard α n k
    rw [← hcard, Finset.card_le_one]
    intro c hc c' hc'
    exact hC c hc c' hc' [] (by simp; omega)
      (_root_.List.nil_sublist _) (_root_.List.nil_sublist _)
  · let c₀ : Fin n → α := fun _ ↦ Classical.arbitrary α
    have h := (isDeletionCode_singleton c₀ k).ncard_le_maxDeletionCodeCard
    simpa [_root_.Set.ncard_singleton] using h

end Set

end DeletionCodes

/-! ### Varshamov–Tenengolts single-deletion codes and unconditional $k = 1$ bounds -/

section VarshamovTenengoltsDeletion

private lemma orderEmb_succ_eq_succAbove' {m : ℕ} (ι : Fin m ↪o Fin (m + 1)) :
    ∃ d : Fin (m + 1), ∀ i : Fin m, ι i = d.succAbove i := by
  classical
  let s : Finset (Fin (m + 1)) := Finset.univ.map ι.toEmbedding
  have hscard : s.card = m := by simp [s]
  have hcompl : (Finset.univ \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hscard, Nat.add_sub_cancel_left]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hcompl
  refine ⟨d, fun i ↦ ?_⟩
  have hmem : ∀ j : Fin m, ι j ∈ ({d}ᶜ : Finset (Fin (m + 1))) := by
    intro j
    rw [Finset.mem_compl, Finset.mem_singleton]
    intro h
    have h1 : d ∈ s := h ▸ Finset.mem_map_of_mem ι.toEmbedding (Finset.mem_univ j)
    have h2 : d ∈ Finset.univ \ s := hd ▸ Finset.mem_singleton_self d
    exact (Finset.mem_sdiff.mp h2).2 h1
  have hcard_c : ({d}ᶜ : Finset (Fin (m + 1))).card = m := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton, Nat.add_sub_cancel]
  have heq := Finset.orderEmbOfFin_unique hcard_c hmem ι.strictMono
  have hi := congrFun heq i
  rw [Finset.orderEmbOfFin_compl_singleton_eq_succAboveOrderEmb, Fin.succAboveOrderEmb_apply] at hi
  exact hi

private lemma exists_ofFn_deleteAt_of_sublist {m : ℕ} {α : Type*}
    {x : Fin (m + 1) → α} {y : _root_.List α} (hlen : y.length = m)
    (hsub : y <+ _root_.List.ofFn x) :
    ∃ d : Fin (m + 1), y = _root_.List.ofFn (TauCeti.deleteAt x d) := by
  obtain ⟨e, he⟩ := _root_.List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let ι : Fin m ↪o Fin (m + 1) :=
    (Fin.castOrderIso hlen.symm).toOrderEmbedding.trans
      (e.trans (Fin.castOrderIso (_root_.List.length_ofFn (f := x))).toOrderEmbedding)
  obtain ⟨d, hd⟩ := orderEmb_succ_eq_succAbove' ι
  refine ⟨d, _root_.List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_⟩
  have hget := he ⟨i, hi₁⟩
  rw [_root_.List.get_eq_getElem, _root_.List.get_eq_getElem, _root_.List.getElem_ofFn] at hget
  rw [_root_.List.getElem_ofFn]
  have hidx : (⟨(e ⟨i, hi₁⟩).val,
      Nat.lt_of_lt_of_eq (e ⟨i, hi₁⟩).isLt (_root_.List.length_ofFn (f := x))⟩ : Fin (m + 1)) =
      ι ⟨i, hlen ▸ hi₁⟩ :=
    Fin.ext rfl
  exact hget.trans (congrArg x (hidx.trans (hd ⟨i, hlen ▸ hi₁⟩)))

/-- Every classical Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is a $1$-deletion code. -/
theorem isDeletionCode_vtCode (n : ℕ) (a : ZMod (n + 1)) :
    PaperLib.Set.IsDeletionCode (TauCeti.vtCode n a) 1 := by
  intro c hc c' hc' y hlen h₁ h₂
  cases n with
  | zero => exact Subsingleton.elim c c'
  | succ m =>
    rw [Nat.add_sub_cancel] at hlen
    obtain ⟨d₁, hd₁⟩ := exists_ofFn_deleteAt_of_sublist hlen h₁
    obtain ⟨d₂, hd₂⟩ := exists_ofFn_deleteAt_of_sublist hlen h₂
    have hdel : TauCeti.deleteAt c d₁ = TauCeti.deleteAt c' d₂ :=
      _root_.List.ofFn_inj.mp (hd₁.symm.trans hd₂)
    exact TauCeti.vtCode_single_deletion_unique hc hc' hdel

/-- Every classical Varshamov–Tenengolts code $\mathrm{VT}_n(a)$ is $1$-insdel-correcting. -/
theorem isInsdelCorrecting_vtCode (n : ℕ) (a : ZMod (n + 1)) :
    PaperLib.Set.IsInsdelCorrecting (TauCeti.vtCode n a) 1 :=
  (isDeletionCode_vtCode n a).isInsdelCorrecting

namespace Set

private def boolToZMod2Bit (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private lemma boolToZMod2Bit_injective : Function.Injective boolToZMod2Bit := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂ <;> simp_all [boolToZMod2Bit]

private def boolToZMod2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  boolToZMod2Bit ∘ x

private def vtBoolFinset (n : ℕ) (a : ZMod (n + 1)) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun x : Fin n → Bool ↦
    (TauCeti.vtSyndrome 1 (boolToZMod2 x) : ZMod (n + 1)) = a

private lemma isDeletionCode_vtBoolFinset (n : ℕ) (a : ZMod (n + 1)) :
    IsDeletionCode (vtBoolFinset n a : _root_.Set (Fin n → Bool)) 1 := by
  have hEq : (vtBoolFinset n a : _root_.Set (Fin n → Bool)) =
      (fun c : Fin n → Bool ↦ boolToZMod2Bit ∘ c) ⁻¹' TauCeti.vtCode n a := by
    ext c
    rw [Finset.mem_coe, vtBoolFinset, Finset.mem_filter, _root_.Set.mem_preimage,
      TauCeti.mem_vtCode_iff]
    simp [boolToZMod2]
  rw [hEq]
  exact isDeletionCode_preimage_comp_of_injective boolToZMod2Bit_injective
    (PaperLib.isDeletionCode_vtCode n a)

/-- **Unconditional $k = 1$ pigeonhole bound**: for every block length $n \in \mathbb{N}$, there
exists a binary $1$-deletion code $C \subseteq \{0, 1\}^n$ of cardinality at least
$2^n / (n + 1)$. -/
theorem exists_isDeletionCode_one_card_ge (n : ℕ) :
    ∃ C : Finset (Fin n → Bool),
      IsDeletionCode (C : _root_.Set (Fin n → Bool)) 1 ∧
        (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (#C : ℝ) := by
  have hsum : (∑ a : ZMod (n + 1), #(vtBoolFinset n a)) = 2 ^ n := by
    have hfib := Finset.sum_card_fiberwise_eq_card_filter
      (s := (Finset.univ : Finset (Fin n → Bool)))
      (t := (Finset.univ : Finset (ZMod (n + 1))))
      (g := fun x : Fin n → Bool ↦ (TauCeti.vtSyndrome 1 (boolToZMod2 x) : ZMod (n + 1)))
    simpa [vtBoolFinset, Fintype.card_pi, Fintype.card_bool] using hfib
  by_contra! hlt
  have hlt' : ∀ a ∈ (Finset.univ : Finset (ZMod (n + 1))),
      (#(vtBoolFinset n a) : ℝ) < (2 : ℝ) ^ n / ((n : ℝ) + 1) :=
    fun a _ ↦ hlt (vtBoolFinset n a) (isDeletionCode_vtBoolFinset n a)
  have hsum_lt := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty hlt'
  have hsum_lhs : (∑ a : ZMod (n + 1), (#(vtBoolFinset n a) : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast hsum
  have hn_pos : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsum_rhs : (∑ _a : ZMod (n + 1), (2 : ℝ) ^ n / ((n : ℝ) + 1)) = (2 : ℝ) ^ n := by
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_div_cancel₀ _ hn_pos]
  linarith

/-- **Unconditional $k = 1$ Alon–Bourla–Graham–He–Kravitz logarithmic lower bound**: for every
block length $n \ge 1$, there exists a binary $1$-deletion code $C \subseteq \{0, 1\}^n$ satisfying
$|C| \ge \frac{1}{2} \frac{2^n \log n}{n^2}$. -/
theorem exists_isDeletionCode_one_log_bound (n : ℕ) (hn : 1 ≤ n) :
    ∃ C : Finset (Fin n → Bool),
      IsDeletionCode (C : _root_.Set (Fin n → Bool)) 1 ∧
        (1 / 2 : ℝ) * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤ (#C : ℝ) := by
  obtain ⟨C, hC, hcard⟩ := exists_isDeletionCode_one_card_ge n
  refine ⟨C, hC, le_trans ?_ hcard⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos hn_pos
    linarith
  have hstep1 :
      (1 / 2 : ℝ) * ((2 : ℝ) ^ n * Real.log (n : ℝ) / (n : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * ((2 : ℝ) ^ n * (n : ℝ) / (n : ℝ) ^ 2) := by
    gcongr
  have hstep2 :
      (1 / 2 : ℝ) * ((2 : ℝ) ^ n * (n : ℝ) / (n : ℝ) ^ 2) =
        (2 : ℝ) ^ n / (2 * (n : ℝ)) := by
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hstep3 : (2 : ℝ) ^ n / (2 * (n : ℝ)) ≤ (2 : ℝ) ^ n / ((n : ℝ) + 1) := by
    have hadd_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hadd_le : (n : ℝ) + 1 ≤ 2 * (n : ℝ) := by linarith
    exact div_le_div_of_nonneg_left (by positivity) hadd_pos hadd_le
  linarith

/-! ### Degeneracy for $n \le k$ and $k = n$ sharpness counterexample -/

/-- Whenever $n \le k$, every finite $k$-deletion code $C \subseteq \alpha^n$ has cardinality at
most $1$, because the empty word $[]$ of length $0 = n - k$ is a common subsequence of every pair
of codewords. -/
theorem card_le_one_of_isDeletionCode_of_le {n k : ℕ} {α : Type*} (hnk : n ≤ k)
    {C : Finset (Fin n → α)} (hC : IsDeletionCode (C : _root_.Set (Fin n → α)) k) :
    #C ≤ 1 := by
  rw [Finset.card_le_one]
  intro c hc c' hc'
  exact hC c hc c' hc' [] (by simp; omega)
    (_root_.List.nil_sublist _) (_root_.List.nil_sublist _)

private lemma add_one_lt_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 1 < 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    calc m + 1 + 1 ≤ (m + 1) + (m + 1) := by omega
      _ < 2 ^ m + 2 ^ m := Nat.add_lt_add ih ih
      _ = 2 ^ (m + 1) := by ring

/-- **Sharpness counterexample at $k = n$**: for every $n \ge 2$, when the deletion radius $k$ is
allowed to equal the block length $n$, no binary $n$-deletion code $C \subseteq \{0, 1\}^n$ can
have cardinality at least $2^n / (n + 1) > 1$. -/
theorem not_exists_isDeletionCode_self_card_ge_two_pow_div {n : ℕ} (hn : 2 ≤ n) :
    ¬ ∃ C : Finset (Fin n → Bool),
      IsDeletionCode (C : _root_.Set (Fin n → Bool)) n ∧
        (2 : ℝ) ^ n / ((n : ℝ) + 1) ≤ (#C : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  have hle1 : (#C : ℝ) ≤ 1 := by
    exact_mod_cast card_le_one_of_isDeletionCode_of_le le_rfl hC
  have hlt_nat : n + 1 < 2 ^ n := add_one_lt_two_pow hn
  have hlt_real : (n : ℝ) + 1 < (2 : ℝ) ^ n := by exact_mod_cast hlt_nat
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hgt1 : (1 : ℝ) < (2 : ℝ) ^ n / ((n : ℝ) + 1) := ( one_lt_div hpos ).mpr hlt_real
  linarith

end Set

end VarshamovTenengoltsDeletion

end PaperLib
