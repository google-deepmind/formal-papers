module

public import PaperLib.Combinatorics.Additive.Sidon

/-!
# Frameproof Codes, $\overline{t}$-Separable Codes, and $q$-ary $B_2$ Codes

This module develops the combinatorial foundations of $t$-frameproof codes, $\overline{t}$-separable
codes, and $q$-ary $B_2$ codes on canonical Hamming spaces `ι → α` and `ι → Fin q`:

1. **Coordinate descendant sets**: defines `PaperLib.Set.coordDescendant` projecting a set of words
   `S : Set (ι → α)` onto its `i`-th coordinate symbol set, together with membership, empty,
   singleton, pair, union, range, and monotonicity lemmas.
2. **$t$-Frameproof codes**: defines `PaperLib.Set.IsFrameproofCode` for coalitions of size
   `1 ≤ |P| ≤ t`, proves finite-subset (`PaperLib.Set.isFrameproofCode_iff_finset`) and
   `Fin t`-tuple (`PaperLib.Set.isFrameproofCode_iff_tuple`) characterizations, and establishes
   base cases and monotonicity.
3. **$\overline{t}$-Separable codes**: defines `PaperLib.Set.IsSeparableCode` requiring distinct
   nonempty coalitions of size at most `t` to have distinct coordinate descendant profiles, proves
   finite-subset (`PaperLib.Set.isSeparableCode_iff_finset`) and indexed-embedding
   (`PaperLib.Set.isSeparableCode_iff_indexed`) characterizations, and establishes base cases and
   monotonicity.
4. **Cheng–Miao hierarchy**: proves that every $t$-frameproof code is $\overline{t}$-separable
   (`PaperLib.Set.IsFrameproofCode.isSeparableCode`) and every $\overline{t}$-separable code with
   `2 ≤ t` is $(t - 1)$-frameproof (`PaperLib.Set.IsSeparableCode.isFrameproofCode_sub_one`).
5. **Blackburn's partition bound**: proves `PaperLib.Finset.card_le_sum_pow_of_isFrameproofCode`
   for an arbitrary `Fin t`-indexed coordinate cover and specializes to the balanced modular
   partition on `Fin n → α` to obtain `PaperLib.Finset.card_le_mul_pow_ceil_of_isFrameproofCode`
   ($|C| \le t \cdot q^{\lceil n / t \rceil}$).
6. **$q$-ary $B_2$ codes and binary $\overline{2}$-separability**: defines the real codeword
   embedding `PaperLib.InformationTheory.realCodeword` and `PaperLib.Set.IsB2Code` via
   `Set.IsAddSidon`, proves characterizations by `ℕ`-addition, `ℤ`-differences, and ordered index
   pairs, shows that every $q$-ary $B_2$ code is $\overline{2}$-separable
   (`PaperLib.Set.IsB2Code.isSeparableCode_two`), and proves the exact equivalence
   `PaperLib.Set.isB2Code_iff_isSeparableCode_two` in the binary case `q = 2`.
7. **Domain-authentic witnesses and sharpness**: certifies on `Fin 2 → Fin 2` that
   `{![0, 0], ![0, 1], ![1, 0]}` is a $B_2$ and $\overline{2}$-separable ($1$-frameproof) code
   that fails to be $2$-frameproof, and certifies on `Fin 1 → Fin 3` that `Set.univ` is
   $\overline{2}$-separable yet fails to be a $B_2$ code.

## Main definitions

* `PaperLib.Set.coordDescendant`: the `i`-th coordinate descendant symbol set `{c i | c ∈ S}`.
* `PaperLib.Set.IsFrameproofCode`: $t$-frameproof code predicate on `Set (ι → α)`.
* `PaperLib.Set.IsSeparableCode`: $\overline{t}$-separable code predicate on `Set (ι → α)`.
* `PaperLib.InformationTheory.realCodeword`: coordinatewise embedding of `ι → Fin q` into `ι → ℝ`.
* `PaperLib.Set.IsB2Code`: $q$-ary $B_2$ (additive Sidon) code predicate on `Set (ι → Fin q)`.

## Main results

* `PaperLib.Set.isFrameproofCode_iff_finset`, `PaperLib.Set.isFrameproofCode_iff_tuple`:
  finite-subset and `Fin t`-tuple characterizations of $t$-frameproof codes.
* `PaperLib.Set.isSeparableCode_iff_finset`, `PaperLib.Set.isSeparableCode_iff_indexed`:
  finite-subset and indexed-embedding characterizations of $\overline{t}$-separable codes.
* `PaperLib.Set.IsFrameproofCode.isSeparableCode`,
  `PaperLib.Set.IsSeparableCode.isFrameproofCode_sub_one`: Cheng–Miao hierarchy relating
  $t$-frameproof and $\overline{t}$-separable codes.
* `PaperLib.Finset.card_le_sum_pow_of_isFrameproofCode`,
  `PaperLib.Finset.card_le_mul_pow_ceil_of_isFrameproofCode`: Blackburn's partition cardinality
  bounds for $t$-frameproof codes.
* `PaperLib.Set.isB2Code_iff_nat_add`, `PaperLib.Set.isB2Code_iff_int_sub`,
  `PaperLib.Set.isB2Code_iff_ordered_pairs`: additive Sidon characterizations of $q$-ary $B_2$
  codes.
* `PaperLib.Set.IsB2Code.isSeparableCode_two`, `PaperLib.Set.isB2Code_iff_isSeparableCode_two`:
  general $B_2 \Rightarrow \overline{2}$-separable implication and binary equivalence.
* `PaperLib.Set.isB2Code_binary_corner_triple`,
  `PaperLib.Set.isSeparableCode_two_binary_corner_triple`,
  `PaperLib.Set.isFrameproofCode_one_binary_corner_triple`,
  `PaperLib.Set.not_isFrameproofCode_two_binary_corner_triple`,
  `PaperLib.Set.isSeparableCode_two_univ_fin_one_fin_three`,
  `PaperLib.Set.not_isB2Code_univ_fin_one_fin_three`: concrete witnesses and hierarchy sharpness.

## References

* D. R. Stinson and R. Wei, *Combinatorial Properties and Constructions of Traceability Schemes
  and Frameproof Codes*, SIAM J. Discrete Math. 11 (1998), 41–53,
  DOI `10.1137/s0895480196304246`.
* S. R. Blackburn, *Frameproof Codes*, SIAM J. Discrete Math. 16 (2003), 499–510.
* M. Cheng and Y. Miao, *On Anti-Collusion Codes and Detection Algorithms for Multimedia
  Fingerprinting*, IEEE Trans. Inform. Theory 57 (2011), 4843–4851.
* X. Wang, *Improved upper bounds for parent-identifying set systems and separable codes*,
  Des. Codes Cryptogr. 88 (2020), DOI `10.1007/s10623-020-00809-9`.
* M. Fernandez, J. Livieratos, and S. Martín, *Frameproof codes, separable codes and $B_2$ codes:
  Bounds and constructions*, Cryptogr. Commun. (2023), DOI `10.1007/s12095-023-00682-y`.
* Stefano Della Fiore, Marco Dalai, *A note on $\overline{2}$-separable codes and $B_2$ codes*,
  arXiv:2106.13196 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Set

/-! ### 1. Coordinate descendant sets -/

section CoordDescendant

variable {ι α : Type*}

/-- The *`i`-th coordinate descendant set* of a set of words `S : Set (ι → α)` is the set of
symbols `{c i | c ∈ S}` occurring at coordinate `i`. -/
def coordDescendant (S : Set (ι → α)) (i : ι) : Set α :=
  (fun c ↦ c i) '' S

/-- Definitional equality unfolding `PaperLib.Set.coordDescendant`. -/
theorem coordDescendant_def (S : Set (ι → α)) (i : ι) :
    coordDescendant S i = (fun c ↦ c i) '' S := by
  rfl

/-- A symbol `a` belongs to `coordDescendant S i` if and only if `c i = a` for some `c ∈ S`. -/
@[grind =]
theorem mem_coordDescendant_iff {S : Set (ι → α)} {i : ι} {a : α} :
    a ∈ coordDescendant S i ↔ ∃ c ∈ S, c i = a :=
  Iff.rfl

/-- The `i`-th coordinate descendant set of the empty code is empty. -/
@[simp]
theorem coordDescendant_empty (i : ι) : coordDescendant (∅ : Set (ι → α)) i = ∅ :=
  Set.image_empty _

/-- The `i`-th coordinate descendant set of a singleton `{c}` is `{c i}`. -/
@[simp]
theorem coordDescendant_singleton (c : ι → α) (i : ι) :
    coordDescendant ({c} : Set (ι → α)) i = {c i} :=
  Set.image_singleton

/-- The `i`-th coordinate descendant set of a pair `{c₁, c₂}` is `{c₁ i, c₂ i}`. -/
theorem coordDescendant_pair (c₁ c₂ : ι → α) (i : ι) :
    coordDescendant ({c₁, c₂} : Set (ι → α)) i = {c₁ i, c₂ i} := by
  rw [coordDescendant_def, Set.image_insert_eq, Set.image_singleton]

/-- Coordinate descendant sets commute with binary unions. -/
theorem coordDescendant_union (S₁ S₂ : Set (ι → α)) (i : ι) :
    coordDescendant (S₁ ∪ S₂) i = coordDescendant S₁ i ∪ coordDescendant S₂ i :=
  Set.image_union _ _ _

/-- Coordinate descendant sets are monotone under code inclusion. -/
theorem coordDescendant_mono {S₁ S₂ : Set (ι → α)} (h : S₁ ⊆ S₂) (i : ι) :
    coordDescendant S₁ i ⊆ coordDescendant S₂ i :=
  Set.image_mono h

/-- The `i`-th coordinate descendant set of `Set.range f` is `Set.range (fun r ↦ f r i)`. -/
@[simp]
theorem coordDescendant_range {κ : Type*} (f : κ → ι → α) (i : ι) :
    coordDescendant (Set.range f) i = Set.range (fun r ↦ f r i) :=
  (Set.range_comp (fun c : ι → α ↦ c i) f).symm

end CoordDescendant

/-! ### 2. $t$-Frameproof codes -/

section Frameproof

variable {ι α : Type*}

/-- A code `C : Set (ι → α)` is a *$t$-frameproof code* if for every finite nonempty coalition
`P ⊆ C` of cardinality `1 ≤ P.ncard ≤ t` and every other codeword `c ∈ C \ P`, there exists a
coordinate `i : ι` at which `c i` does not appear in `coordDescendant P i`. -/
def IsFrameproofCode (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ t →
    ∀ ⦃c : ι → α⦄, c ∈ C → c ∉ P → ∃ i : ι, c i ∉ coordDescendant P i

/-- Definitional equality unfolding `PaperLib.Set.IsFrameproofCode`. -/
theorem isFrameproofCode_def (C : Set (ι → α)) (t : ℕ) :
    IsFrameproofCode C t =
      (∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ t →
        ∀ ⦃c : ι → α⦄, c ∈ C → c ∉ P → ∃ i : ι, c i ∉ coordDescendant P i) := by
  rfl

/-- Logical characterization of `PaperLib.Set.IsFrameproofCode`. -/
@[grind =]
theorem isFrameproofCode_iff {C : Set (ι → α)} {t : ℕ} :
    IsFrameproofCode C t ↔
      ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ t →
        ∀ ⦃c : ι → α⦄, c ∈ C → c ∉ P → ∃ i : ι, c i ∉ coordDescendant P i :=
  Iff.rfl

/-- Characterization of `PaperLib.Set.IsFrameproofCode` via `Finset` coalitions `P` with
`1 ≤ P.card ≤ t`. -/
theorem isFrameproofCode_iff_finset {C : Set (ι → α)} {t : ℕ} :
    IsFrameproofCode C t ↔
      ∀ P : Finset (ι → α), (P : Set (ι → α)) ⊆ C → 1 ≤ P.card → P.card ≤ t →
        ∀ c ∈ C, c ∉ P → ∃ i : ι, ∀ x ∈ P, c i ≠ x i := by
  rw [isFrameproofCode_def]
  refine ⟨fun hC P hPC h1 ht c hc hcP ↦ ?_, fun hC P hPC hfin h1 ht c hc hcP ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hC hPC P.finite_toSet (by simpa using h1) (by simpa using ht) hc
      (by simpa using hcP)
    exact ⟨i, fun x hx hci ↦ hi ⟨x, hx, hci.symm⟩⟩
  · let F := hfin.toFinset
    have hFP : (F : Set (ι → α)) = P := hfin.coe_toFinset
    have hcard : F.card = P.ncard := by rw [← Set.ncard_coe_finset, hFP]
    obtain ⟨i, hi⟩ := hC F (hFP.symm ▸ hPC) (hcard.symm ▸ h1) (hcard.symm ▸ ht) c hc
      (by simpa [F] using hcP)
    exact ⟨i, fun ⟨x, hx, hxi⟩ ↦ hi x (hfin.mem_toFinset.mpr hx) hxi.symm⟩

/-- For `1 ≤ t`, a code `C` is $t$-frameproof if and only if for every `t`-tuple `w : Fin t → ι → α`
of codewords in `C` and every codeword `c ∈ C` distinct from all `w r`, some coordinate `i`
separates `c i` from every `w r i`. -/
theorem isFrameproofCode_iff_tuple {C : Set (ι → α)} {t : ℕ} (ht : 1 ≤ t) :
    IsFrameproofCode C t ↔
      ∀ w : Fin t → ι → α, (∀ r, w r ∈ C) →
        ∀ c ∈ C, (∀ r, c ≠ w r) → ∃ i : ι, ∀ r, c i ≠ w r i := by
  classical
  rw [isFrameproofCode_iff_finset]
  refine ⟨fun hC w hw c hc hcw ↦ ?_, fun hC P hPC h1 hle c hc hcP ↦ ?_⟩
  · let P : Finset (ι → α) := Finset.univ.image w
    have hPC : (P : Set (ι → α)) ⊆ C := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨r, -, rfl⟩
      exact hw r
    have hne : P.Nonempty := ⟨w ⟨0, ht⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
    have hle : P.card ≤ t := Finset.card_image_le.trans_eq (by simp)
    have hcP : c ∉ P := by
      rintro hx
      rcases Finset.mem_image.mp hx with ⟨r, -, rfl⟩
      exact hcw r rfl
    obtain ⟨i, hi⟩ := hC P hPC (Finset.one_le_card.mpr hne) hle c hc hcP
    exact ⟨i, fun r ↦ hi (w r) (Finset.mem_image_of_mem w (Finset.mem_univ r))⟩
  · let e : Fin P.card ≃ P := P.equivFin.symm
    let p₀ : P := e ⟨0, h1⟩
    let w : Fin t → ι → α := fun r ↦ if hr : r.val < P.card then (e ⟨r.val, hr⟩).val else p₀.val
    have hwP : ∀ r : Fin t, w r ∈ P := by
      intro r
      dsimp only [w]
      split_ifs with hr
      · exact (e ⟨r.val, hr⟩).property
      · exact p₀.property
    have hwC : ∀ r : Fin t, w r ∈ C := fun r ↦ hPC (hwP r)
    have hcw : ∀ r : Fin t, c ≠ w r := by
      intro r hcr
      exact hcP (hcr ▸ hwP r)
    obtain ⟨i, hi⟩ := hC w hwC c hc hcw
    refine ⟨i, fun x hx ↦ ?_⟩
    let k : Fin P.card := e.symm ⟨x, hx⟩
    let r : Fin t := ⟨k.val, lt_of_lt_of_le k.isLt hle⟩
    have hwr : w r = x := by
      have hk : (e k).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
      simpa [w, r, k.isLt] using hk
    exact hwr ▸ hi r

/-- The empty code is $t$-frameproof for every `t`. -/
@[simp]
theorem isFrameproofCode_empty (t : ℕ) : IsFrameproofCode (∅ : Set (ι → α)) t := by
  intro P hP _ h1
  rw [Set.subset_empty_iff.mp hP, Set.ncard_empty] at h1
  omega

/-- Every singleton code `{c}` is $t$-frameproof for every `t`. -/
@[simp]
theorem isFrameproofCode_singleton (c : ι → α) (t : ℕ) :
    IsFrameproofCode ({c} : Set (ι → α)) t := by
  intro P hP _ h1 _ c' hc' hc'P
  have hne : P.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x, hx⟩ := hne
  have hxc : x = c := Set.mem_singleton_iff.mp (hP hx)
  have hc'c : c' = c := Set.mem_singleton_iff.mp hc'
  exact (hc'P (hc'c.trans hxc.symm ▸ hx)).elim

/-- Any subcode of a $t$-frameproof code is $t$-frameproof. -/
theorem IsFrameproofCode.mono_set {C₁ C₂ : Set (ι → α)} {t : ℕ}
    (hC₂ : IsFrameproofCode C₂ t) (h : C₁ ⊆ C₂) : IsFrameproofCode C₁ t :=
  fun _ hP hfin h1 ht _ hc hcP ↦ hC₂ (hP.trans h) hfin h1 ht (h hc) hcP

/-- Every $t₂$-frameproof code is $t₁$-frameproof whenever `t₁ ≤ t₂`. -/
theorem IsFrameproofCode.anti_param {C : Set (ι → α)} {t₁ t₂ : ℕ}
    (hC : IsFrameproofCode C t₂) (ht : t₁ ≤ t₂) : IsFrameproofCode C t₁ :=
  fun _ hP hfin h1 hle _ hc hcP ↦ hC hP hfin h1 (hle.trans ht) hc hcP

/-- Every code `C : Set (ι → α)` is $1$-frameproof. -/
@[simp]
theorem isFrameproofCode_one (C : Set (ι → α)) : IsFrameproofCode C 1 := by
  rw [isFrameproofCode_iff_tuple le_rfl]
  intro w _ c _ hcw
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hcw 0)
  exact ⟨i, fun r ↦ Subsingleton.elim r 0 ▸ hi⟩

end Frameproof

/-! ### 3. $\overline{t}$-Separable codes -/

section Separable

variable {ι α : Type*}

/-- A code `C : Set (ι → α)` is a *$\overline{t}$-separable code* if any two distinct finite
nonempty coalitions `C₁, C₂ ⊆ C` of cardinalities `1 ≤ C₁.ncard ≤ t` and `1 ≤ C₂.ncard ≤ t` have
distinct coordinate descendant sets at some coordinate `i : ι`. -/
def IsSeparableCode (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∀ ⦃C₁ C₂ : Set (ι → α)⦄, C₁ ⊆ C → C₂ ⊆ C → C₁.Finite → C₂.Finite →
    1 ≤ C₁.ncard → C₁.ncard ≤ t → 1 ≤ C₂.ncard → C₂.ncard ≤ t →
    C₁ ≠ C₂ → ∃ i : ι, coordDescendant C₁ i ≠ coordDescendant C₂ i

/-- Definitional equality unfolding `PaperLib.Set.IsSeparableCode`. -/
theorem isSeparableCode_def (C : Set (ι → α)) (t : ℕ) :
    IsSeparableCode C t =
      (∀ ⦃C₁ C₂ : Set (ι → α)⦄, C₁ ⊆ C → C₂ ⊆ C → C₁.Finite → C₂.Finite →
        1 ≤ C₁.ncard → C₁.ncard ≤ t → 1 ≤ C₂.ncard → C₂.ncard ≤ t →
        C₁ ≠ C₂ → ∃ i : ι, coordDescendant C₁ i ≠ coordDescendant C₂ i) := by
  rfl

/-- Logical characterization of `PaperLib.Set.IsSeparableCode`. -/
@[grind =]
theorem isSeparableCode_iff {C : Set (ι → α)} {t : ℕ} :
    IsSeparableCode C t ↔
      ∀ ⦃C₁ C₂ : Set (ι → α)⦄, C₁ ⊆ C → C₂ ⊆ C → C₁.Finite → C₂.Finite →
        1 ≤ C₁.ncard → C₁.ncard ≤ t → 1 ≤ C₂.ncard → C₂.ncard ≤ t →
        C₁ ≠ C₂ → ∃ i : ι, coordDescendant C₁ i ≠ coordDescendant C₂ i :=
  Iff.rfl

/-- Characterization of `PaperLib.Set.IsSeparableCode` via `Finset` coalitions `C₁, C₂`. -/
theorem isSeparableCode_iff_finset {C : Set (ι → α)} {t : ℕ} :
    IsSeparableCode C t ↔
      ∀ C₁ C₂ : Finset (ι → α),
        (C₁ : Set (ι → α)) ⊆ C → (C₂ : Set (ι → α)) ⊆ C →
        1 ≤ C₁.card → C₁.card ≤ t → 1 ≤ C₂.card → C₂.card ≤ t →
        C₁ ≠ C₂ →
        ∃ i : ι,
          coordDescendant (C₁ : Set (ι → α)) i ≠ coordDescendant (C₂ : Set (ι → α)) i := by
  rw [isSeparableCode_def]
  refine ⟨fun hC C₁ C₂ h₁ h₂ hc₁ h₁t hc₂ h₂t hne ↦ ?_,
    fun hC C₁ C₂ h₁ h₂ hf₁ hf₂ hc₁ h₁t hc₂ h₂t hne ↦ ?_⟩
  · exact hC h₁ h₂ C₁.finite_toSet C₂.finite_toSet
      (by simpa using hc₁) (by simpa using h₁t) (by simpa using hc₂) (by simpa using h₂t)
      (Finset.coe_inj.not.mpr hne)
  · let F₁ := hf₁.toFinset
    let F₂ := hf₂.toFinset
    have hF₁ : (F₁ : Set (ι → α)) = C₁ := hf₁.coe_toFinset
    have hF₂ : (F₂ : Set (ι → α)) = C₂ := hf₂.coe_toFinset
    have hcard₁ : F₁.card = C₁.ncard := by rw [← Set.ncard_coe_finset, hF₁]
    have hcard₂ : F₂.card = C₂.ncard := by rw [← Set.ncard_coe_finset, hF₂]
    have hneF : F₁ ≠ F₂ := fun h ↦ hne (hF₁.symm.trans ((Finset.coe_inj.mpr h).trans hF₂))
    simpa only [hF₁, hF₂] using hC F₁ F₂ (hF₁.symm ▸ h₁) (hF₂.symm ▸ h₂)
      (hcard₁.symm ▸ hc₁) (hcard₁.symm ▸ h₁t) (hcard₂.symm ▸ hc₂) (hcard₂.symm ▸ h₂t) hneF

/-- Characterization of `PaperLib.Set.IsSeparableCode` via injective indexed subcodes
`u : Fin k ↪ (ι → α)` and `v : Fin m ↪ (ι → α)` with `1 ≤ k ≤ t`, `1 ≤ m ≤ t`, and
`Set.range u ≠ Set.range v`. -/
theorem isSeparableCode_iff_indexed {C : Set (ι → α)} {t : ℕ} :
    IsSeparableCode C t ↔
      ∀ ⦃k m : ℕ⦄, 1 ≤ k → k ≤ t → 1 ≤ m → m ≤ t →
        ∀ (u : Fin k ↪ ι → α) (v : Fin m ↪ ι → α),
          Set.range u ⊆ C → Set.range v ⊆ C → Set.range u ≠ Set.range v →
          ∃ i : ι, coordDescendant (Set.range u) i ≠ coordDescendant (Set.range v) i := by
  rw [isSeparableCode_iff_finset]
  refine ⟨fun hC k m hk₁ hkt hm₁ hmt u v hu hv huv ↦ ?_,
    fun hC C₁ C₂ h₁ h₂ hc₁ h₁t hc₂ h₂t hne ↦ ?_⟩
  · let F₁ : Finset (ι → α) := Finset.univ.map u
    let F₂ : Finset (ι → α) := Finset.univ.map v
    have hF₁ : (F₁ : Set (ι → α)) = Set.range u := by simp [F₁]
    have hF₂ : (F₂ : Set (ι → α)) = Set.range v := by simp [F₂]
    have hc₁ : F₁.card = k := by simp [F₁]
    have hc₂ : F₂.card = m := by simp [F₂]
    have hneF : F₁ ≠ F₂ := fun h ↦ huv (hF₁.symm.trans ((Finset.coe_inj.mpr h).trans hF₂))
    simpa only [hF₁, hF₂] using hC F₁ F₂ (hF₁.symm ▸ hu) (hF₂.symm ▸ hv)
      (hc₁.symm ▸ hk₁) (hc₁.symm ▸ hkt) (hc₂.symm ▸ hm₁) (hc₂.symm ▸ hmt) hneF
  · let e₁ : Fin C₁.card ≃ C₁ := C₁.equivFin.symm
    let e₂ : Fin C₂.card ≃ C₂ := C₂.equivFin.symm
    let u : Fin C₁.card ↪ ι → α := ⟨fun r ↦ (e₁ r).val, fun _ _ h ↦ e₁.injective (Subtype.ext h)⟩
    let v : Fin C₂.card ↪ ι → α := ⟨fun s ↦ (e₂ s).val, fun _ _ h ↦ e₂.injective (Subtype.ext h)⟩
    have hu : Set.range u = (C₁ : Set (ι → α)) := by
      ext x
      simp only [u, Set.mem_range, Finset.mem_coe]
      exact ⟨by rintro ⟨r, rfl⟩; exact (e₁ r).property,
        fun hx ↦ ⟨e₁.symm ⟨x, hx⟩, congrArg Subtype.val (e₁.apply_symm_apply ⟨x, hx⟩)⟩⟩
    have hv : Set.range v = (C₂ : Set (ι → α)) := by
      ext x
      simp only [v, Set.mem_range, Finset.mem_coe]
      exact ⟨by rintro ⟨s, rfl⟩; exact (e₂ s).property,
        fun hx ↦ ⟨e₂.symm ⟨x, hx⟩, congrArg Subtype.val (e₂.apply_symm_apply ⟨x, hx⟩)⟩⟩
    have huv : Set.range u ≠ Set.range v := by
      rw [hu, hv]
      exact Finset.coe_inj.not.mpr hne
    simpa only [hu, hv] using hC hc₁ h₁t hc₂ h₂t u v (hu ▸ h₁) (hv ▸ h₂) huv

/-- The empty code is $\overline{t}$-separable for every `t`. -/
@[simp]
theorem isSeparableCode_empty (t : ℕ) : IsSeparableCode (∅ : Set (ι → α)) t := by
  intro C₁ _ h₁ _ _ _ hc₁
  rw [Set.subset_empty_iff.mp h₁, Set.ncard_empty] at hc₁
  omega

/-- Every singleton code `{c}` is $\overline{t}$-separable for every `t`. -/
@[simp]
theorem isSeparableCode_singleton (c : ι → α) (t : ℕ) :
    IsSeparableCode ({c} : Set (ι → α)) t := by
  intro C₁ C₂ h₁ h₂ _ _ hc₁ _ hc₂ _ hne
  have hC₁ : C₁ = {c} := Set.Subset.antisymm h₁
    (Set.singleton_subset_iff.mpr (by
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : C₁.ncard ≠ 0)
      exact Set.mem_singleton_iff.mp (h₁ hx) ▸ hx))
  have hC₂ : C₂ = {c} := Set.Subset.antisymm h₂
    (Set.singleton_subset_iff.mpr (by
      obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (by omega : C₂.ncard ≠ 0)
      exact Set.mem_singleton_iff.mp (h₂ hx) ▸ hx))
  exact (hne (hC₁.trans hC₂.symm)).elim

/-- Any subcode of a $\overline{t}$-separable code is $\overline{t}$-separable. -/
theorem IsSeparableCode.mono_set {C₁ C₂ : Set (ι → α)} {t : ℕ}
    (hC₂ : IsSeparableCode C₂ t) (h : C₁ ⊆ C₂) : IsSeparableCode C₁ t :=
  fun _ _ h₁ h₂ hf₁ hf₂ hc₁ h₁t hc₂ h₂t hne ↦
    hC₂ (h₁.trans h) (h₂.trans h) hf₁ hf₂ hc₁ h₁t hc₂ h₂t hne

/-- Every $\overline{t₂}$-separable code is $\overline{t₁}$-separable whenever `t₁ ≤ t₂`. -/
theorem IsSeparableCode.anti_param {C : Set (ι → α)} {t₁ t₂ : ℕ}
    (hC : IsSeparableCode C t₂) (ht : t₁ ≤ t₂) : IsSeparableCode C t₁ :=
  fun _ _ h₁ h₂ hf₁ hf₂ hc₁ h₁t hc₂ h₂t hne ↦
    hC h₁ h₂ hf₁ hf₂ hc₁ (h₁t.trans ht) hc₂ (h₂t.trans ht) hne

/-! ### 4. Cheng–Miao hierarchy -/

/-- Cheng–Miao hierarchy (first implication): every $t$-frameproof code is
$\overline{t}$-separable. -/
theorem IsFrameproofCode.isSeparableCode {C : Set (ι → α)} {t : ℕ}
    (hC : IsFrameproofCode C t) : IsSeparableCode C t := by
  intro C₁ C₂ h₁ h₂ hf₁ hf₂ hc₁ h₁t hc₂ h₂t hne
  by_cases hsub : C₁ ⊆ C₂
  · have hnot : ¬ C₂ ⊆ C₁ := fun h₂₁ ↦ hne (Set.Subset.antisymm hsub h₂₁)
    obtain ⟨c, hcC₂, hcC₁⟩ := Set.not_subset.mp hnot
    obtain ⟨i, hi⟩ := hC h₁ hf₁ hc₁ h₁t (h₂ hcC₂) hcC₁
    exact ⟨i, fun heq ↦ hi (heq.symm ▸ ⟨c, hcC₂, rfl⟩)⟩
  · obtain ⟨c, hcC₁, hcC₂⟩ := Set.not_subset.mp hsub
    obtain ⟨i, hi⟩ := hC h₂ hf₂ hc₂ h₂t (h₁ hcC₁) hcC₂
    exact ⟨i, fun heq ↦ hi (heq ▸ ⟨c, hcC₁, rfl⟩)⟩

/-- Every code `C : Set (ι → α)` is $\overline{1}$-separable. -/
@[simp]
theorem isSeparableCode_one (C : Set (ι → α)) : IsSeparableCode C 1 :=
  (isFrameproofCode_one C).isSeparableCode

/-- Cheng–Miao hierarchy (second implication): for `2 ≤ t`, every $\overline{t}$-separable code is
$(t - 1)$-frameproof. -/
theorem IsSeparableCode.isFrameproofCode_sub_one {C : Set (ι → α)} {t : ℕ} (ht : 2 ≤ t)
    (hC : IsSeparableCode C t) : IsFrameproofCode C (t - 1) := by
  have ht1 : 1 ≤ t - 1 := Nat.le_sub_one_of_lt ht
  rw [isFrameproofCode_iff_tuple ht1]
  intro w hw c hc hcw
  classical
  let P : Finset (ι → α) := Finset.univ.image w
  let Q : Finset (ι → α) := insert c P
  have hPC : (P : Set (ι → α)) ⊆ C := by
    intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨r, -, rfl⟩
    exact hw r
  have hcP : c ∉ P := by
    rintro hx
    rcases Finset.mem_image.mp hx with ⟨r, -, rfl⟩
    exact hcw r rfl
  have hQC : (Q : Set (ι → α)) ⊆ C := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hc hPC
  have hneP : P.Nonempty := ⟨w ⟨0, ht1⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
  have hPcard_le : P.card ≤ t - 1 := Finset.card_image_le.trans_eq (by simp)
  have hQcard : Q.card = P.card + 1 := Finset.card_insert_of_notMem hcP
  have hPQ : P ≠ Q := fun h ↦ hcP (h ▸ Finset.mem_insert_self c P)
  obtain ⟨i, hi⟩ := (isSeparableCode_iff_finset.mp hC) P Q hPC hQC
    (Finset.one_le_card.mpr hneP) (hPcard_le.trans (Nat.sub_le t 1))
    (by omega) (by omega) hPQ
  refine ⟨i, fun r hcr ↦ hi ?_⟩
  have hmem : c i ∈ coordDescendant (P : Set (ι → α)) i :=
    ⟨w r, Finset.mem_image_of_mem w (Finset.mem_univ r), hcr.symm⟩
  rw [Finset.coe_insert, ← Set.singleton_union, coordDescendant_union, coordDescendant_singleton,
    Set.singleton_union, Set.insert_eq_of_mem hmem]

end Separable

end PaperLib.Set

/-! ### 5. Blackburn's partition bound -/

namespace PaperLib.Finset

section Blackburn

variable {ι α : Type*} [Fintype α]

/-- Blackburn's coordinate-partition bound for $t$-frameproof codes: if `1 ≤ t` and the coordinate
blocks `B : Fin t → Finset ι` cover `ι`, then any finite $t$-frameproof code `C : Finset (ι → α)`
satisfies `C.card ≤ ∑ r : Fin t, Fintype.card α ^ (B r).card`. -/
theorem card_le_sum_pow_of_isFrameproofCode {t : ℕ} (ht : 1 ≤ t) (B : Fin t → Finset ι)
    (hB : ∀ i : ι, ∃ r : Fin t, i ∈ B r) (C : Finset (ι → α))
    (hC : PaperLib.Set.IsFrameproofCode (C : Set (ι → α)) t) :
    C.card ≤ ∑ r : Fin t, Fintype.card α ^ (B r).card := by
  classical
  let U : Fin t → Finset (ι → α) := fun r ↦
    C.filter fun c ↦ ∀ c' ∈ C, (∀ i ∈ B r, c' i = c i) → c' = c
  have hcov : C ⊆ Finset.univ.biUnion U := by
    intro c hc
    by_contra hcU
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hcU
    have hex : ∀ r : Fin t, ∃ c' ∈ C, (∀ i ∈ B r, c' i = c i) ∧ c' ≠ c := by
      intro r
      have hr := hcU r
      simp only [U, Finset.mem_filter, hc, true_and] at hr
      push Not at hr
      rcases hr with ⟨c', hc'C, hc'B, hc'c⟩
      exact ⟨c', hc'C, hc'B, hc'c⟩
    choose w hwC hwB hwc using hex
    obtain ⟨i, hi⟩ := (PaperLib.Set.isFrameproofCode_iff_tuple ht).mp hC w
      (fun r ↦ hwC r) c hc (fun r ↦ (hwc r).symm)
    obtain ⟨r, hr⟩ := hB i
    exact hi r (hwB r i hr).symm
  have hUcard : ∀ r : Fin t, (U r).card ≤ Fintype.card α ^ (B r).card := by
    intro r
    let f : (ι → α) → (B r → α) := fun c j ↦ c j.val
    have hinj : Set.InjOn f (U r : Set (ι → α)) := by
      intro c₁ hc₁ c₂ hc₂ hfc
      simp only [Finset.mem_coe, U, Finset.mem_filter] at hc₁ hc₂
      exact (hc₁.2 c₂ hc₂.1 (fun i hi ↦ (congrFun hfc ⟨i, hi⟩).symm)).symm
    calc
      (U r).card = ((U r).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (B r → α)).card := Finset.card_le_univ _
      _ = Fintype.card α ^ (B r).card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]
  calc
    C.card ≤ (Finset.univ.biUnion U).card := Finset.card_le_card hcov
    _ ≤ ∑ r : Fin t, (U r).card := Finset.card_biUnion_le
    _ ≤ ∑ r : Fin t, Fintype.card α ^ (B r).card := Finset.sum_le_sum fun r _ ↦ hUcard r

/-- Blackburn's ceiling bound for $t$-frameproof codes of length `n`: for `1 ≤ t`, every finite
$t$-frameproof code `C : Finset (Fin n → α)` satisfies
`C.card ≤ t * Fintype.card α ^ ((n + t - 1) / t)`. -/
theorem card_le_mul_pow_ceil_of_isFrameproofCode {n t : ℕ} (ht : 1 ≤ t)
    (C : Finset (Fin n → α)) (hC : PaperLib.Set.IsFrameproofCode (C : Set (Fin n → α)) t) :
    C.card ≤ t * Fintype.card α ^ ((n + t - 1) / t) := by
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hα0 | hαpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα0
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have hdiv : (0 + t - 1) / t = 0 := Nat.div_eq_of_lt (by omega)
      rw [hα0, hdiv, pow_zero, mul_one]
      exact (Finset.card_le_univ C).trans (by simp [ht])
    · have : IsEmpty (Fin n → α) := ⟨fun c ↦ isEmptyElim (c ⟨0, hn⟩)⟩
      rw [Finset.eq_empty_of_isEmpty C, Finset.card_empty]
      exact Nat.zero_le _
  · let B : Fin t → Finset (Fin n) := fun r ↦ Finset.univ.filter fun i : Fin n ↦ i.val % t = r.val
    have hcov : ∀ i : Fin n, ∃ r : Fin t, i ∈ B r := fun i ↦
      ⟨⟨i.val % t, Nat.mod_lt i.val ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have hBcard : ∀ r : Fin t, (B r).card ≤ (n + t - 1) / t := by
      intro r
      let g : Fin n → ℕ := fun i ↦ i.val / t
      have hmaps : Set.MapsTo g (B r : Set (Fin n)) (Finset.range ((n + t - 1) / t)) := by
        intro i hi
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        rw [Finset.mem_coe, Finset.mem_range]
        have hlt : t * (i.val / t) < n := by
          have hdiv := Nat.div_add_mod i.val t
          omega
        have hmul : (i.val / t + 1) * t ≤ n + t - 1 := by
          have : t * (i.val / t) + t ≤ n + t - 1 := by omega
          linarith
        exact Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le ht).mpr hmul)
      have hinj : Set.InjOn g (B r : Set (Fin n)) := by
        intro i hi j hj hij
        simp only [Finset.mem_coe, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        dsimp only [g] at hij
        apply Fin.ext
        rw [← Nat.div_add_mod i.val t, ← Nat.div_add_mod j.val t, hij, hi, hj]
      exact (Finset.card_le_card_of_injOn g hmaps hinj).trans_eq (Finset.card_range _)
    calc
      C.card ≤ ∑ r : Fin t, Fintype.card α ^ (B r).card :=
        card_le_sum_pow_of_isFrameproofCode ht B hcov C hC
      _ ≤ ∑ _r : Fin t, Fintype.card α ^ ((n + t - 1) / t) :=
        Finset.sum_le_sum fun r _ ↦ Nat.pow_le_pow_right hαpos (hBcard r)
      _ = t * Fintype.card α ^ ((n + t - 1) / t) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

end Blackburn

end PaperLib.Finset

/-! ### 6. $q$-ary $B_2$ codes and binary $\overline{2}$-separability -/

namespace PaperLib.InformationTheory

/-- Coordinatewise embedding of a $q$-ary codeword `c : ι → Fin q` into `ι → ℝ` via integer
symbol values `{0, 1, …, q - 1}`. -/
def realCodeword {ι : Type*} {q : ℕ} (c : ι → Fin q) : ι → ℝ :=
  fun i ↦ ((c i : ℕ) : ℝ)

/-- Definitional equality unfolding `PaperLib.InformationTheory.realCodeword`. -/
theorem realCodeword_def {ι : Type*} {q : ℕ} (c : ι → Fin q) :
    realCodeword c = fun i ↦ ((c i : ℕ) : ℝ) := by
  rfl

/-- Coordinate evaluation of `PaperLib.InformationTheory.realCodeword`. -/
@[simp, grind =]
theorem realCodeword_apply {ι : Type*} {q : ℕ} (c : ι → Fin q) (i : ι) :
    realCodeword c i = ((c i : ℕ) : ℝ) := by
  rfl

/-- The real codeword embedding `PaperLib.InformationTheory.realCodeword` is injective. -/
theorem realCodeword_injective {ι : Type*} {q : ℕ} :
    Function.Injective (realCodeword (ι := ι) (q := q)) := by
  intro c₁ c₂ h
  funext i
  exact Fin.ext (Nat.cast_injective (congrFun h i))

end PaperLib.InformationTheory

namespace PaperLib.Set

section B2Code

variable {ι : Type*}

/-- A $q$-ary code `C : Set (ι → Fin q)` is a *$B_2$ code* if its image under
`PaperLib.InformationTheory.realCodeword` is an additive Sidon set in `ι → ℝ`, i.e., all pairwise
real sums of codewords in `C` are distinct up to permuting the two summands. -/
def IsB2Code {q : ℕ} (C : Set (ι → Fin q)) : Prop :=
  Set.IsAddSidon (PaperLib.InformationTheory.realCodeword '' C)

/-- Definitional equality unfolding `PaperLib.Set.IsB2Code`. -/
theorem isB2Code_def {q : ℕ} (C : Set (ι → Fin q)) :
    IsB2Code C = Set.IsAddSidon (PaperLib.InformationTheory.realCodeword '' C) := by
  rfl

/-- Logical characterization of `PaperLib.Set.IsB2Code` by pairwise real codeword sums. -/
@[grind =]
theorem isB2Code_iff {q : ℕ} {C : Set (ι → Fin q)} :
    IsB2Code C ↔
      ∀ ⦃a⦄, a ∈ C → ∀ ⦃b⦄, b ∈ C → ∀ ⦃c⦄, c ∈ C → ∀ ⦃d⦄, d ∈ C →
        PaperLib.InformationTheory.realCodeword a + PaperLib.InformationTheory.realCodeword b =
          PaperLib.InformationTheory.realCodeword c + PaperLib.InformationTheory.realCodeword d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  rw [isB2Code_def, Set.isAddSidon_iff]
  simp only [Set.forall_mem_image, PaperLib.InformationTheory.realCodeword_injective.eq_iff]

/-- Characterization of `PaperLib.Set.IsB2Code` via coordinatewise `ℕ`-addition of symbol values. -/
theorem isB2Code_iff_nat_add {q : ℕ} {C : Set (ι → Fin q)} :
    IsB2Code C ↔
      ∀ ⦃a⦄, a ∈ C → ∀ ⦃b⦄, b ∈ C → ∀ ⦃c⦄, c ∈ C → ∀ ⦃d⦄, d ∈ C →
        (∀ i : ι, (a i : ℕ) + (b i : ℕ) = (c i : ℕ) + (d i : ℕ)) →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hsum : ∀ a b c d : ι → Fin q,
      PaperLib.InformationTheory.realCodeword a + PaperLib.InformationTheory.realCodeword b =
        PaperLib.InformationTheory.realCodeword c + PaperLib.InformationTheory.realCodeword d ↔
      ∀ i : ι, (a i : ℕ) + (b i : ℕ) = (c i : ℕ) + (d i : ℕ) := by
    intro a b c d
    simp only [funext_iff, Pi.add_apply, PaperLib.InformationTheory.realCodeword_apply,
      ← Nat.cast_add, Nat.cast_inj]
  simp only [isB2Code_iff, hsum]

/-- Characterization of `PaperLib.Set.IsB2Code` via uniqueness of nonzero coordinatewise
`ℤ`-differences. -/
theorem isB2Code_iff_int_sub {q : ℕ} {C : Set (ι → Fin q)} :
    IsB2Code C ↔
      ∀ ⦃a⦄, a ∈ C → ∀ ⦃b⦄, b ∈ C → ∀ ⦃c⦄, c ∈ C → ∀ ⦃d⦄, d ∈ C →
        a ≠ b → (∀ i : ι, (a i : ℤ) - (b i : ℤ) = (c i : ℤ) - (d i : ℤ)) →
        a = c ∧ b = d := by
  rw [isB2Code_def, Set.isAddSidon_iff_sub_eq_sub]
  have hdiff : ∀ a b c d : ι → Fin q,
      PaperLib.InformationTheory.realCodeword a - PaperLib.InformationTheory.realCodeword b =
        PaperLib.InformationTheory.realCodeword c - PaperLib.InformationTheory.realCodeword d ↔
      ∀ i : ι, (a i : ℤ) - (b i : ℤ) = (c i : ℤ) - (d i : ℤ) := by
    intro a b c d
    simp only [funext_iff, Pi.sub_apply, PaperLib.InformationTheory.realCodeword_apply]
    refine forall_congr' fun i ↦ ?_
    rw [← Int.cast_natCast (a i : ℕ), ← Int.cast_natCast (b i : ℕ),
      ← Int.cast_natCast (c i : ℕ), ← Int.cast_natCast (d i : ℕ),
      ← Int.cast_sub, ← Int.cast_sub, Int.cast_inj]
  simp only [Set.forall_mem_image, PaperLib.InformationTheory.realCodeword_injective.ne_iff,
    PaperLib.InformationTheory.realCodeword_injective.eq_iff, hdiff]

/-- Characterization of `PaperLib.Set.IsB2Code` for an indexed code `c : Fin M ↪ (ι → Fin q)` with
`Set.range c = C` via injectivity of sums `realCodeword (c i) + realCodeword (c j)` on ordered
index pairs `i ≤ j`. -/
theorem isB2Code_iff_ordered_pairs {q M : ℕ} {C : Set (ι → Fin q)}
    (c : Fin M ↪ ι → Fin q) (hc : Set.range c = C) :
    IsB2Code C ↔
      ∀ i₁ j₁ i₂ j₂ : Fin M, i₁ ≤ j₁ → i₂ ≤ j₂ →
        PaperLib.InformationTheory.realCodeword (c i₁) +
            PaperLib.InformationTheory.realCodeword (c j₁) =
          PaperLib.InformationTheory.realCodeword (c i₂) +
            PaperLib.InformationTheory.realCodeword (c j₂) →
        i₁ = i₂ ∧ j₁ = j₂ := by
  subst hc
  rw [isB2Code_iff]
  simp only [Set.forall_mem_range, c.injective.eq_iff]
  refine ⟨fun hC i₁ j₁ i₂ j₂ h₁ h₂ hsum ↦ ?_, fun hord i₁ j₁ i₂ j₂ hsum ↦ ?_⟩
  · rcases hC i₁ j₁ i₂ j₂ hsum with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exact ⟨le_antisymm h₁ h₂, (le_antisymm h₁ h₂).symm⟩
  · rcases le_total i₁ j₁ with h₁ | h₁ <;> rcases le_total i₂ j₂ with h₂ | h₂
    · exact Or.inl (hord i₁ j₁ i₂ j₂ h₁ h₂ hsum)
    · rw [add_comm (PaperLib.InformationTheory.realCodeword (c i₂))] at hsum
      exact Or.inr (hord i₁ j₁ j₂ i₂ h₁ h₂ hsum)
    · rw [add_comm (PaperLib.InformationTheory.realCodeword (c i₁))] at hsum
      obtain ⟨rfl, rfl⟩ := hord j₁ i₁ i₂ j₂ h₁ h₂ hsum
      exact Or.inr ⟨rfl, rfl⟩
    · rw [add_comm (PaperLib.InformationTheory.realCodeword (c i₁)),
        add_comm (PaperLib.InformationTheory.realCodeword (c i₂))] at hsum
      obtain ⟨rfl, rfl⟩ := hord j₁ i₁ j₂ i₂ h₁ h₂ hsum
      exact Or.inl ⟨rfl, rfl⟩

/-- The empty $q$-ary code is a $B_2$ code. -/
@[simp]
theorem isB2Code_empty {q : ℕ} : IsB2Code (∅ : Set (ι → Fin q)) := by
  rw [isB2Code_def, Set.image_empty]
  exact Set.isAddSidon_empty

/-- Every singleton $q$-ary code `{c}` is a $B_2$ code. -/
@[simp]
theorem isB2Code_singleton {q : ℕ} (c : ι → Fin q) : IsB2Code ({c} : Set (ι → Fin q)) := by
  rw [isB2Code_def, Set.image_singleton]
  exact Set.isAddSidon_singleton _

/-- Any subcode of a $q$-ary $B_2$ code is a $B_2$ code. -/
theorem IsB2Code.mono {q : ℕ} {C₁ C₂ : Set (ι → Fin q)} (hC₂ : IsB2Code C₂) (h : C₁ ⊆ C₂) :
    IsB2Code C₁ :=
  Set.IsAddSidon.mono (Set.image_mono h) hC₂

private lemma exists_pair_of_ncard_le_two {β : Type*} {S : Set β}
    (h1 : 1 ≤ S.ncard) (h2 : S.ncard ≤ 2) : ∃ x ∈ S, ∃ y ∈ S, S = {x, y} := by
  have hcases : S.ncard = 1 ∨ S.ncard = 2 := by omega
  rcases hcases with hc1 | hc2
  · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hc1
    exact ⟨x, Set.mem_singleton x, x, Set.mem_singleton x, (Set.pair_eq_singleton x).symm⟩
  · obtain ⟨x, y, -, rfl⟩ := Set.ncard_eq_two.mp hc2
    exact ⟨x, Set.mem_insert x {y}, y, Set.mem_insert_of_mem x (Set.mem_singleton y), rfl⟩

private lemma fin_two_pair_eq_of_add_eq :
    ∀ x y z w : Fin 2, (x : ℕ) + (y : ℕ) = (z : ℕ) + (w : ℕ) →
      (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  decide

/-- Every $q$-ary $B_2$ code is $\overline{2}$-separable. -/
theorem IsB2Code.isSeparableCode_two {q : ℕ} {C : Set (ι → Fin q)} (hC : IsB2Code C) :
    IsSeparableCode C 2 := by
  intro C₁ C₂ h₁ h₂ _ _ hc₁ h₁t hc₂ h₂t hne
  obtain ⟨a, ha₁, b, hb₁, rfl⟩ := exists_pair_of_ncard_le_two hc₁ h₁t
  obtain ⟨c, hc₂', d, hd₂, rfl⟩ := exists_pair_of_ncard_le_two hc₂ h₂t
  by_contra! hall
  have hsum : ∀ i : ι, (a i : ℕ) + (b i : ℕ) = (c i : ℕ) + (d i : ℕ) := by
    intro i
    have hi := hall i
    rw [coordDescendant_pair, coordDescendant_pair, Set.pair_eq_pair_iff] at hi
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  have heq : ({a, b} : Set (ι → Fin q)) = {c, d} :=
    Set.pair_eq_pair_iff.mpr
      (isB2Code_iff_nat_add.mp hC (h₁ ha₁) (h₁ hb₁) (h₂ hc₂') (h₂ hd₂) hsum)
  exact hne heq

/-- Over the binary alphabet `Fin 2`, a code `C : Set (ι → Fin 2)` is a $B_2$ code if and only if
it is $\overline{2}$-separable. -/
theorem isB2Code_iff_isSeparableCode_two {C : Set (ι → Fin 2)} :
    IsB2Code C ↔ IsSeparableCode C 2 := by
  refine ⟨IsB2Code.isSeparableCode_two, fun hC ↦ isB2Code_iff_nat_add.mpr ?_⟩
  intro a ha b hb c hc d hd hsum
  rw [← Set.pair_eq_pair_iff]
  by_contra hne
  have hsub₁ : ({a, b} : Set (ι → Fin 2)) ⊆ C := Set.pair_subset ha hb
  have hsub₂ : ({c, d} : Set (ι → Fin 2)) ⊆ C := Set.pair_subset hc hd
  have hfin₁ : ({a, b} : Set (ι → Fin 2)).Finite := (Set.finite_singleton b).insert a
  have hfin₂ : ({c, d} : Set (ι → Fin 2)).Finite := (Set.finite_singleton d).insert c
  have h1₁ : 1 ≤ ({a, b} : Set (ι → Fin 2)).ncard := Set.one_le_ncard_insert a {b}
  have h1₂ : 1 ≤ ({c, d} : Set (ι → Fin 2)).ncard := Set.one_le_ncard_insert c {d}
  have hle₁ : ({a, b} : Set (ι → Fin 2)).ncard ≤ 2 :=
    (Set.ncard_insert_le a {b}).trans (by simp)
  have hle₂ : ({c, d} : Set (ι → Fin 2)).ncard ≤ 2 :=
    (Set.ncard_insert_le c {d}).trans (by simp)
  obtain ⟨i, hi⟩ := hC hsub₁ hsub₂ hfin₁ hfin₂ h1₁ hle₁ h1₂ hle₂ hne
  apply hi
  rw [coordDescendant_pair, coordDescendant_pair, Set.pair_eq_pair_iff]
  exact fin_two_pair_eq_of_add_eq (a i) (b i) (c i) (d i) (hsum i)

end B2Code

/-! ### 7. Domain-authentic witnesses and hierarchy sharpness -/

section Witnesses

/-- The $3$-codeword binary code `{![0, 0], ![0, 1], ![1, 0]} ⊆ Fin 2 → Fin 2` is a $B_2$ code. -/
theorem isB2Code_binary_corner_triple :
    IsB2Code ({(![0, 0] : Fin 2 → Fin 2), ![0, 1], ![1, 0]} : Set (Fin 2 → Fin 2)) := by
  let S : Finset (Fin 2 → Fin 2) := {![0, 0], ![0, 1], ![1, 0]}
  have hcoe : (S : Set (Fin 2 → Fin 2)) = {![0, 0], ![0, 1], ![1, 0]} := by
    simp [S]
  rw [← hcoe, isB2Code_iff_nat_add]
  have hdec : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      (∀ i : Fin 2, (a i : ℕ) + (b i : ℕ) = (c i : ℕ) + (d i : ℕ)) →
      (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
    decide
  intro a ha b hb c hc d hd hsum
  exact hdec a ha b hb c hc d hd hsum

/-- The $3$-codeword binary code `{![0, 0], ![0, 1], ![1, 0]} ⊆ Fin 2 → Fin 2` is
$\overline{2}$-separable. -/
theorem isSeparableCode_two_binary_corner_triple :
    IsSeparableCode ({(![0, 0] : Fin 2 → Fin 2), ![0, 1], ![1, 0]} : Set (Fin 2 → Fin 2)) 2 :=
  isB2Code_binary_corner_triple.isSeparableCode_two

/-- The $3$-codeword binary code `{![0, 0], ![0, 1], ![1, 0]} ⊆ Fin 2 → Fin 2` is
$1$-frameproof. -/
theorem isFrameproofCode_one_binary_corner_triple :
    IsFrameproofCode ({(![0, 0] : Fin 2 → Fin 2), ![0, 1], ![1, 0]} : Set (Fin 2 → Fin 2)) 1 :=
  isFrameproofCode_one _

/-- Sharpness of the Cheng–Miao hierarchy: `{![0, 0], ![0, 1], ![1, 0]} ⊆ Fin 2 → Fin 2` is
$\overline{2}$-separable (and $B_2$) yet is not $2$-frameproof, since the coalition
`{![0, 1], ![1, 0]}` covers `![0, 0]` on both coordinates. -/
theorem not_isFrameproofCode_two_binary_corner_triple :
    ¬ IsFrameproofCode ({(![0, 0] : Fin 2 → Fin 2), ![0, 1], ![1, 0]} : Set (Fin 2 → Fin 2)) 2 := by
  rw [isFrameproofCode_iff_tuple (by omega)]
  push Not
  refine ⟨![![0, 1], ![1, 0]], ?_, ![0, 0], Set.mem_insert _ _, ?_, ?_⟩
  · intro r
    fin_cases r <;> simp
  · intro r
    fin_cases r <;> decide
  · intro i
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

/-- The full ternary length-$1$ code `Set.univ : Set (Fin 1 → Fin 3)` is
$\overline{2}$-separable. -/
theorem isSeparableCode_two_univ_fin_one_fin_three :
    IsSeparableCode (Set.univ : Set (Fin 1 → Fin 3)) 2 := by
  intro C₁ C₂ _ _ _ _ _ _ _ _ hne
  refine ⟨0, fun heq ↦ hne ?_⟩
  ext c
  have h1 : c ∈ C₁ ↔ c 0 ∈ coordDescendant C₁ 0 :=
    ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨x, hx, hx0⟩ ↦ by
      have hxc : x = c := funext fun i ↦ Subsingleton.elim i 0 ▸ hx0
      exact hxc ▸ hx⟩
  have h2 : c ∈ C₂ ↔ c 0 ∈ coordDescendant C₂ 0 :=
    ⟨fun hc ↦ ⟨c, hc, rfl⟩, fun ⟨x, hx, hx0⟩ ↦ by
      have hxc : x = c := funext fun i ↦ Subsingleton.elim i 0 ▸ hx0
      exact hxc ▸ hx⟩
  rw [h1, h2, heq]

/-- Sharpness of the binary hypothesis in `PaperLib.Set.isB2Code_iff_isSeparableCode_two`: the full
ternary length-$1$ code `Set.univ : Set (Fin 1 → Fin 3)` is $\overline{2}$-separable yet is not a
$B_2$ code, since `0 + 2 = 1 + 1`. -/
theorem not_isB2Code_univ_fin_one_fin_three :
    ¬ IsB2Code (Set.univ : Set (Fin 1 → Fin 3)) := by
  rw [isB2Code_iff_nat_add]
  intro h
  have hcol := h (Set.mem_univ (![0] : Fin 1 → Fin 3)) (Set.mem_univ (![2] : Fin 1 → Fin 3))
    (Set.mem_univ (![1] : Fin 1 → Fin 3)) (Set.mem_univ (![1] : Fin 1 → Fin 3))
    (fun i ↦ by fin_cases i; rfl)
  rcases hcol with ⟨h01, -⟩ | ⟨h01, -⟩ <;>
    exact absurd (congrFun h01 0) (by decide)

end Witnesses

end PaperLib.Set
