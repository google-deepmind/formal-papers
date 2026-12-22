module

public import PaperLib.InformationTheory.Coding.SeparableCode.Basic
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound

/-!
# Descendant Boxes, Symmetry Invariance, Asymptotic Rate Bounds, and Gibbs Equality

Combinatorial, symmetry, asymptotic-rate, and Gibbs-equality theory for $t$-frameproof codes,
$\overline{t}$-separable codes, exact $t$-separable codes, and $q$-ary $B_2$ codes:
1. **Descendant boxes, $t = 0$ base cases, and exact $t$-separability**: defines
   `PaperLib.Set.descendantBox`, proves union commutation for `PaperLib.Set.coordDescendant`,
   characterizes `PaperLib.Set.IsFrameproofCode` and `PaperLib.Set.IsSeparableCode` via
   `PaperLib.Set.descendantBox`, establishes the $t = 0$ base cases, and defines
   `PaperLib.Set.IsExactSeparableCode`.
2. **Hierarchy and alphabet-size sharpness witnesses**: proves that `Set.univ : Set (Fin 2 → Fin 2)`
   is neither exact $2$-separable nor $\overline{2}$-separable, and constructs for every `3 ≤ q`
   the length-$1$ three-word code `PaperLib.InformationTheory.lengthOneTripleCode` that is
   $\overline{t}$-separable for every `t` yet fails to be a $B_2$ code.
3. **Coordinate-alphabet symmetry, Boneh–Shaw criterion, and `[Fintype ι]` Blackburn bound**:
   defines `PaperLib.InformationTheory.codeSymmetryEquiv`, proves invariance of
   `PaperLib.Set.IsFrameproofCode` and `PaperLib.Set.IsSeparableCode` under its set image, proves
   the Boneh–Shaw coordinate-agreement criterion, and transfers Blackburn's ceiling bound to
   `[Fintype ι]` coordinate types.
4. **Asymptotic Blackburn $1 / t$ and Cheng–Miao $1 / (t - 1)$ rate bounds**: proves asymptotic
   `Filter.limsup` upper bounds on `PaperLib.InformationTheory.codeRate` and
   `PaperLib.InformationTheory.setCodeRate`.
5. **Gibbs equality characterizations**: characterizes equality in coordinate-tuple Shannon entropy
   subadditivity (`PaperLib.InformationTheory.pmfShannonEntropyReal_pi_eq_sum_iff`) and in
   constrained maximum Shannon entropy
   (`PaperLib.InformationTheory.pmfShannonEntropyReal_eq_constrainedMaxEntropy_iff`).

## Main definitions

* `PaperLib.Set.descendantBox`: Cartesian product of coordinate descendant symbol sets.
* `PaperLib.Set.IsExactSeparableCode`: exact $t$-separable code predicate on `Set (ι → α)`.
* `PaperLib.InformationTheory.lengthOneTripleCode`: length-$1$ three-word $q$-ary code (`3 ≤ q`).
* `PaperLib.InformationTheory.codeSymmetryEquiv`: monomial coordinate-alphabet code equivalence.

## Main results

* `PaperLib.Set.descendantBox_def`, `PaperLib.Set.mem_descendantBox_iff`,
  `PaperLib.Set.subset_descendantBox`, `PaperLib.Set.coordDescendant_iUnion`,
  `PaperLib.Set.descendantBox_eq_iff`, `PaperLib.Set.isFrameproofCode_iff_descendantBox`,
  `PaperLib.Set.isSeparableCode_iff_descendantBox`, `PaperLib.Set.isFrameproofCode_zero`,
  `PaperLib.Set.isSeparableCode_zero`, `PaperLib.Set.isExactSeparableCode_def`,
  `PaperLib.Set.isExactSeparableCode_iff`, `PaperLib.Set.IsSeparableCode.isExactSeparableCode`.
* `PaperLib.Set.not_isExactSeparableCode_two_univ_fin_two_fin_two`,
  `PaperLib.Set.not_isSeparableCode_two_univ_fin_two_fin_two`,
  `PaperLib.InformationTheory.lengthOneTripleCode_def`,
  `PaperLib.InformationTheory.isSeparableCode_lengthOneTripleCode`,
  `PaperLib.InformationTheory.not_isB2Code_lengthOneTripleCode`.
* `PaperLib.InformationTheory.codeSymmetryEquiv_def`,
  `PaperLib.InformationTheory.codeSymmetryEquiv_apply`,
  `PaperLib.InformationTheory.codeSymmetryEquiv_symm_apply`,
  `PaperLib.Set.isFrameproofCode_image_codeSymmetryEquiv_iff`,
  `PaperLib.Set.isSeparableCode_image_codeSymmetryEquiv_iff`,
  `PaperLib.Set.isFrameproofCode_of_card_eq_le`,
  `PaperLib.Set.isSeparableCode_of_card_eq_le`,
  `PaperLib.Finset.card_le_mul_pow_ceil_fintype_of_isFrameproofCode`.
* `PaperLib.InformationTheory.limsup_codeRate_le_inv_of_isFrameproofCode`,
  `PaperLib.InformationTheory.limsup_setCodeRate_le_inv_of_isFrameproofCode`,
  `PaperLib.InformationTheory.limsup_codeRate_le_inv_sub_one_of_isSeparableCode`,
  `PaperLib.InformationTheory.limsup_setCodeRate_le_inv_sub_one_of_isSeparableCode`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_pi_eq_sum_iff`,
  `PaperLib.InformationTheory.pmfShannonEntropyReal_eq_constrainedMaxEntropy_iff`.

## References

* D. R. Stinson and R. Wei, *Combinatorial Properties and Constructions of Traceability Schemes
  and Frameproof Codes*, SIAM J. Discrete Math. 11 (1998), 41–53,
  DOI `10.1137/s0895480196304246`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006, DOI `10.1002/047174882x`, ISBN `978-0-471-24195-9`.
* X. Wang, *Improved upper bounds for parent-identifying set systems and separable codes*,
  Des. Codes Cryptogr. 88 (2020), DOI `10.1007/s10623-020-00809-9`.
* M. Fernandez, J. Livieratos, and S. Martín, *Frameproof codes, separable codes and $B_2$ codes:
  Bounds and constructions*, Cryptogr. Commun. (2023), DOI `10.1007/s12095-023-00682-y`.
* Stefano Della Fiore, Marco Dalai, *A note on $\overline{2}$-separable codes and $B_2$ codes*,
  arXiv:2106.13196 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal NNReal

/-! ### 1. Descendant boxes, $t = 0$ base cases, and exact $t$-separability -/

namespace PaperLib.Set

section DescendantBoxAndExact

variable {ι α : Type*}

/-- The *descendant box* (or feasible descendant set) of a set of words `S : Set (ι → α)` is the
Cartesian product `{w | ∀ i : ι, w i ∈ coordDescendant S i}` of its coordinate descendant symbol
sets. -/
def descendantBox (S : Set (ι → α)) : Set (ι → α) :=
  {w | ∀ i : ι, w i ∈ coordDescendant S i}

/-- Definitional equality unfolding `PaperLib.Set.descendantBox`. -/
theorem descendantBox_def (S : Set (ι → α)) :
    descendantBox S = {w | ∀ i : ι, w i ∈ coordDescendant S i} := by
  rfl

/-- A word `w` belongs to `descendantBox S` if and only if `w i ∈ coordDescendant S i` at every
coordinate `i : ι`. -/
@[grind =]
theorem mem_descendantBox_iff {S : Set (ι → α)} {w : ι → α} :
    w ∈ descendantBox S ↔ ∀ i : ι, w i ∈ coordDescendant S i :=
  Iff.rfl

/-- Every set of words is contained in its descendant box. -/
theorem subset_descendantBox (S : Set (ι → α)) : S ⊆ descendantBox S :=
  fun c hc _ ↦ mem_coordDescendant_iff.mpr ⟨c, hc, rfl⟩

/-- Coordinate descendant projection commutes with indexed unions. -/
theorem coordDescendant_iUnion {κ : Type*} (S : κ → Set (ι → α)) (i : ι) :
    coordDescendant (⋃ k, S k) i = ⋃ k, coordDescendant (S k) i := by
  ext a
  simp only [mem_coordDescendant_iff, _root_.Set.mem_iUnion]
  exact ⟨fun ⟨c, ⟨k, hk⟩, hci⟩ ↦ ⟨k, c, hk, hci⟩, fun ⟨k, c, hk, hci⟩ ↦ ⟨c, ⟨k, hk⟩, hci⟩⟩

/-- Two sets of words `S₁, S₂ : Set (ι → α)` have equal descendant boxes if and only if they have
equal coordinate descendant symbol sets at every coordinate `i : ι`. -/
theorem descendantBox_eq_iff {S₁ S₂ : Set (ι → α)} :
    descendantBox S₁ = descendantBox S₂ ↔
      ∀ i : ι, coordDescendant S₁ i = coordDescendant S₂ i := by
  refine ⟨fun h i ↦ _root_.Set.Subset.antisymm ?_ ?_, fun h ↦ ?_⟩
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_coordDescendant_iff.mp ha
    exact mem_descendantBox_iff.mp (h ▸ subset_descendantBox S₁ hc) i
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := mem_coordDescendant_iff.mp ha
    exact mem_descendantBox_iff.mp (h.symm ▸ subset_descendantBox S₂ hc) i
  · ext w
    simp only [mem_descendantBox_iff, h]

/-- Descendant-box characterization of `PaperLib.Set.IsFrameproofCode`: a code `C` is
$t$-frameproof if and only if `descendantBox P ∩ C = P` for every finite nonempty coalition
`P ⊆ C` with `1 ≤ P.ncard ≤ t`. -/
theorem isFrameproofCode_iff_descendantBox {C : Set (ι → α)} {t : ℕ} :
    IsFrameproofCode C t ↔
      ∀ ⦃P : Set (ι → α)⦄, P ⊆ C → P.Finite → 1 ≤ P.ncard → P.ncard ≤ t →
        descendantBox P ∩ C = P := by
  rw [isFrameproofCode_iff]
  refine ⟨fun hC P hPC hfin h1 ht ↦
      _root_.Set.Subset.antisymm ?_ (_root_.Set.subset_inter (subset_descendantBox P) hPC),
    fun hbox P hPC hfin h1 ht c hcC hcP ↦ ?_⟩
  · rintro c ⟨hc_box, hcC⟩
    by_contra hcP
    obtain ⟨i, hi⟩ := hC hPC hfin h1 ht hcC hcP
    exact hi (mem_descendantBox_iff.mp hc_box i)
  · have hc_not_box : c ∉ descendantBox P := fun hc_box ↦
      hcP (hbox hPC hfin h1 ht ▸ ⟨hc_box, hcC⟩)
    rw [mem_descendantBox_iff] at hc_not_box
    push Not at hc_not_box
    exact hc_not_box

/-- Descendant-box characterization of `PaperLib.Set.IsSeparableCode`: a code `C` is
$\overline{t}$-separable if and only if distinct finite nonempty coalitions `C₁, C₂ ⊆ C` of size
at most `t` have distinct descendant boxes. -/
theorem isSeparableCode_iff_descendantBox {C : Set (ι → α)} {t : ℕ} :
    IsSeparableCode C t ↔
      ∀ ⦃C₁ C₂ : Set (ι → α)⦄, C₁ ⊆ C → C₂ ⊆ C → C₁.Finite → C₂.Finite →
        1 ≤ C₁.ncard → C₁.ncard ≤ t → 1 ≤ C₂.ncard → C₂.ncard ≤ t →
        C₁ ≠ C₂ → descendantBox C₁ ≠ descendantBox C₂ := by
  have hne_iff : ∀ S₁ S₂ : Set (ι → α),
      (∃ i : ι, coordDescendant S₁ i ≠ coordDescendant S₂ i) ↔
        descendantBox S₁ ≠ descendantBox S₂ := fun S₁ S₂ ↦ by
    rw [ne_eq, descendantBox_eq_iff]
    push Not
    rfl
  simp only [isSeparableCode_iff, hne_iff]

/-- Every code `C : Set (ι → α)` is vacuously $0$-frameproof. -/
@[simp]
theorem isFrameproofCode_zero (C : Set (ι → α)) : IsFrameproofCode C 0 := by
  rw [isFrameproofCode_iff]
  intro P _ _ h1 h0
  omega

/-- Every code `C : Set (ι → α)` is vacuously $\overline{0}$-separable. -/
@[simp]
theorem isSeparableCode_zero (C : Set (ι → α)) : IsSeparableCode C 0 :=
  (isFrameproofCode_zero C).isSeparableCode

/-- A code `C : Set (ι → α)` is an *exact $t$-separable code* if any two distinct finite subsets
`C₁, C₂ ⊆ C` of exact cardinality `C₁.ncard = t` and `C₂.ncard = t` have distinct coordinate
descendant sets at some coordinate `i : ι`. -/
def IsExactSeparableCode (C : Set (ι → α)) (t : ℕ) : Prop :=
  ∀ ⦃C₁ C₂ : Set (ι → α)⦄, C₁ ⊆ C → C₂ ⊆ C → C₁.Finite → C₂.Finite →
    C₁.ncard = t → C₂.ncard = t →
    C₁ ≠ C₂ → ∃ i : ι, coordDescendant C₁ i ≠ coordDescendant C₂ i

/-- Definitional equality unfolding `PaperLib.Set.IsExactSeparableCode`. -/
theorem isExactSeparableCode_def (C : Set (ι → α)) (t : ℕ) :
    IsExactSeparableCode C t =
      (∀ ⦃C₁ C₂ : Set (ι → α)⦄, C₁ ⊆ C → C₂ ⊆ C → C₁.Finite → C₂.Finite →
        C₁.ncard = t → C₂.ncard = t →
        C₁ ≠ C₂ → ∃ i : ι, coordDescendant C₁ i ≠ coordDescendant C₂ i) := by
  rfl

/-- Logical characterization of `PaperLib.Set.IsExactSeparableCode`. -/
@[grind =]
theorem isExactSeparableCode_iff {C : Set (ι → α)} {t : ℕ} :
    IsExactSeparableCode C t ↔
      ∀ ⦃C₁ C₂ : Set (ι → α)⦄, C₁ ⊆ C → C₂ ⊆ C → C₁.Finite → C₂.Finite →
        C₁.ncard = t → C₂.ncard = t →
        C₁ ≠ C₂ → ∃ i : ι, coordDescendant C₁ i ≠ coordDescendant C₂ i :=
  Iff.rfl

/-- For `1 ≤ t`, every $\overline{t}$-separable code is exact $t$-separable. -/
theorem IsSeparableCode.isExactSeparableCode {C : Set (ι → α)} {t : ℕ} (ht : 1 ≤ t)
    (hC : IsSeparableCode C t) : IsExactSeparableCode C t := by
  rw [isExactSeparableCode_iff]
  exact fun _ _ h₁ h₂ hf₁ hf₂ hc₁ hc₂ hne ↦ isSeparableCode_iff.mp hC h₁ h₂ hf₁ hf₂
    (hc₁.symm ▸ ht) hc₁.le (hc₂.symm ▸ ht) hc₂.le hne

end DescendantBoxAndExact

/-! ### 2. Hierarchy and alphabet-size sharpness witnesses -/

section BinarySquareWitness

/-- Sharpness of the Cheng–Miao hierarchy: the full binary square
`Set.univ : Set (Fin 2 → Fin 2)` is not exact $2$-separable, since the disjoint size-$2$ coalitions
`{![0, 0], ![1, 1]}` and `{![0, 1], ![1, 0]}` induce `{0, 1}` on both coordinates. -/
theorem not_isExactSeparableCode_two_univ_fin_two_fin_two :
    ¬ IsExactSeparableCode (Set.univ : Set (Fin 2 → Fin 2)) 2 := by
  rw [isExactSeparableCode_iff]
  intro h
  let C₁ : Set (Fin 2 → Fin 2) := {![0, 0], ![1, 1]}
  let C₂ : Set (Fin 2 → Fin 2) := {![0, 1], ![1, 0]}
  have hc₁ : C₁.ncard = 2 := _root_.Set.ncard_pair (ne_of_apply_ne (fun f ↦ f 0) (by decide))
  have hc₂ : C₂.ncard = 2 := _root_.Set.ncard_pair (ne_of_apply_ne (fun f ↦ f 0) (by decide))
  have hne : C₁ ≠ C₂ := fun heq ↦ by
    have hmem : (![0, 0] : Fin 2 → Fin 2) ∈ C₂ := heq ▸ _root_.Set.mem_insert _ _
    rcases _root_.Set.mem_insert_iff.mp hmem with h01 | h10
    · exact absurd (congrFun h01 1) (by decide)
    · exact absurd (congrFun (_root_.Set.mem_singleton_iff.mp h10) 0) (by decide)
  obtain ⟨i, hi⟩ := h (_root_.Set.subset_univ C₁) (_root_.Set.subset_univ C₂) C₁.toFinite
    C₂.toFinite hc₁ hc₂ hne
  apply hi
  dsimp only [C₁, C₂]
  rw [coordDescendant_pair, coordDescendant_pair]
  fin_cases i <;> [rfl; exact _root_.Set.pair_comm 0 1]

/-- Sharpness of the Cheng–Miao hierarchy: the full binary square
`Set.univ : Set (Fin 2 → Fin 2)` is $1$-frameproof yet is not $\overline{2}$-separable. -/
theorem not_isSeparableCode_two_univ_fin_two_fin_two :
    ¬ IsSeparableCode (Set.univ : Set (Fin 2 → Fin 2)) 2 :=
  fun h ↦ not_isExactSeparableCode_two_univ_fin_two_fin_two (h.isExactSeparableCode (by omega))

end BinarySquareWitness

end PaperLib.Set

namespace PaperLib.InformationTheory

section LengthOneTriple

/-- The $3$-word length-$1$ $q$-ary code `{![0], ![1], ![2]} ⊆ Fin 1 → Fin q` for `3 ≤ q`,
witnessing that $\overline{t}$-separability does not imply the $B_2$ property for any `q ≥ 3`. -/
def lengthOneTripleCode {q : ℕ} (hq : 3 ≤ q) : Set (Fin 1 → Fin q) :=
  {![⟨0, by omega⟩], ![⟨1, by omega⟩], ![⟨2, by omega⟩]}

/-- Definitional equality unfolding `PaperLib.InformationTheory.lengthOneTripleCode`. -/
theorem lengthOneTripleCode_def {q : ℕ} (hq : 3 ≤ q) :
    lengthOneTripleCode hq = {![⟨0, by omega⟩], ![⟨1, by omega⟩], ![⟨2, by omega⟩]} := by
  rfl

/-- For every `3 ≤ q` and every `t : ℕ`, `PaperLib.InformationTheory.lengthOneTripleCode hq` is
$\overline{t}$-separable. -/
theorem isSeparableCode_lengthOneTripleCode {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    PaperLib.Set.IsSeparableCode (lengthOneTripleCode hq) t := by
  rw [PaperLib.Set.isSeparableCode_iff]
  intro C₁ C₂ _ _ _ _ _ _ _ _ hne
  refine ⟨0, fun heq ↦ hne ?_⟩
  ext c
  have hmem : ∀ S : Set (Fin 1 → Fin q), c ∈ S ↔ c 0 ∈ PaperLib.Set.coordDescendant S 0 :=
    fun S ↦
      ⟨fun hc ↦ PaperLib.Set.mem_coordDescendant_iff.mpr ⟨c, hc, rfl⟩, fun h ↦ by
        obtain ⟨x, hx, hx0⟩ := PaperLib.Set.mem_coordDescendant_iff.mp h
        exact (funext fun i ↦ Subsingleton.elim i 0 ▸ hx0 : x = c) ▸ hx⟩
  rw [hmem C₁, hmem C₂, heq]

/-- For every `3 ≤ q`, `PaperLib.InformationTheory.lengthOneTripleCode hq` is not a $B_2$ code,
since `0 + 2 = 1 + 1`. -/
theorem not_isB2Code_lengthOneTripleCode {q : ℕ} (hq : 3 ≤ q) :
    ¬ PaperLib.Set.IsB2Code (lengthOneTripleCode hq) := by
  rw [PaperLib.Set.isB2Code_iff_nat_add]
  intro h
  let c₀ : Fin 1 → Fin q := ![⟨0, by omega⟩]
  let c₁ : Fin 1 → Fin q := ![⟨1, by omega⟩]
  let c₂ : Fin 1 → Fin q := ![⟨2, by omega⟩]
  have hc₀ : c₀ ∈ lengthOneTripleCode hq := by rw [lengthOneTripleCode_def]; simp [c₀]
  have hc₁ : c₁ ∈ lengthOneTripleCode hq := by rw [lengthOneTripleCode_def]; simp [c₁]
  have hc₂ : c₂ ∈ lengthOneTripleCode hq := by rw [lengthOneTripleCode_def]; simp [c₂]
  have hsum : ∀ i : Fin 1, (c₀ i : ℕ) + (c₂ i : ℕ) = (c₁ i : ℕ) + (c₁ i : ℕ) := fun i ↦ by
    fin_cases i
    simp [c₀, c₁, c₂]
  rcases h hc₀ hc₂ hc₁ hc₁ hsum with ⟨h01, -⟩ | ⟨h01, -⟩ <;>
    exact absurd (congrArg Fin.val (congrFun h01 0)) (by simp [c₀, c₁])

end LengthOneTriple

/-! ### 3. Coordinate-alphabet symmetry, Boneh–Shaw criterion, and `[Fintype ι]` Blackburn bound -/

section CodeSymmetry

/-- Monomial-type coordinate-alphabet equivalence `(ι → α) ≃ (ι' → α')` induced by a coordinate
bijection `π : ι' ≃ ι` and coordinatewise alphabet bijections `τ : ι → α ≃ α'`. -/
def codeSymmetryEquiv {ι ι' α α' : Type*} (π : ι' ≃ ι) (τ : ι → α ≃ α') :
    (ι → α) ≃ (ι' → α') where
  toFun c i' := τ (π i') (c (π i'))
  invFun c' i := (τ i).symm (c' (π.symm i))
  left_inv c := by funext i; simp
  right_inv c' := by funext i'; simp

/-- Definitional equality unfolding `PaperLib.InformationTheory.codeSymmetryEquiv` on words. -/
theorem codeSymmetryEquiv_def {ι ι' α α' : Type*} (π : ι' ≃ ι) (τ : ι → α ≃ α') :
    (codeSymmetryEquiv π τ : (ι → α) → (ι' → α')) = fun c i' ↦ τ (π i') (c (π i')) := by
  rfl

/-- Coordinate evaluation of `PaperLib.InformationTheory.codeSymmetryEquiv`. -/
@[simp, grind =]
theorem codeSymmetryEquiv_apply {ι ι' α α' : Type*} (π : ι' ≃ ι)
    (τ : ι → α ≃ α') (c : ι → α) (i' : ι') :
    codeSymmetryEquiv π τ c i' = τ (π i') (c (π i')) := by
  rfl

/-- Coordinate evaluation of `(PaperLib.InformationTheory.codeSymmetryEquiv π τ).symm`. -/
@[simp, grind =]
theorem codeSymmetryEquiv_symm_apply {ι ι' α α' : Type*} (π : ι' ≃ ι)
    (τ : ι → α ≃ α') (c' : ι' → α') (i : ι) :
    (codeSymmetryEquiv π τ).symm c' i = (τ i).symm (c' (π.symm i)) := by
  rfl

end CodeSymmetry

end PaperLib.InformationTheory

namespace PaperLib.Set

section SymmetryAndHamming

private lemma coordDescendant_image_codeSymmetryEquiv {ι ι' α α' : Type*}
    (π : ι' ≃ ι) (τ : ι → α ≃ α') (S : Set (ι → α)) (i' : ι') :
    coordDescendant (PaperLib.InformationTheory.codeSymmetryEquiv π τ '' S) i' =
      τ (π i') '' coordDescendant S (π i') := by
  ext b
  simp only [mem_coordDescendant_iff, _root_.Set.mem_image, exists_exists_and_eq_and,
    PaperLib.InformationTheory.codeSymmetryEquiv_apply]

private lemma image_codeSymmetryEquiv_inv {ι ι' α α' : Type*}
    (π : ι' ≃ ι) (τ : ι → α ≃ α') (C : Set (ι → α)) :
    PaperLib.InformationTheory.codeSymmetryEquiv π.symm (fun i' ↦ (τ (π i')).symm) ''
        (PaperLib.InformationTheory.codeSymmetryEquiv π τ '' C) = C := by
  ext c
  simp only [_root_.Set.mem_image, exists_exists_and_eq_and]
  refine ⟨fun ⟨x, hx, hxc⟩ ↦ ?_, fun hc ↦ ⟨c, hc, by funext i; simp⟩⟩
  exact (funext fun i ↦ by simpa using congrFun hxc i : x = c) ▸ hx

private lemma isFrameproofCode_image_codeSymmetryEquiv {ι ι' α α' : Type*}
    (π : ι' ≃ ι) (τ : ι → α ≃ α') {C : Set (ι → α)} {t : ℕ} (hC : IsFrameproofCode C t) :
    IsFrameproofCode (PaperLib.InformationTheory.codeSymmetryEquiv π τ '' C) t := by
  let T := PaperLib.InformationTheory.codeSymmetryEquiv π τ
  rw [isFrameproofCode_iff]
  intro P' hP'C hP'fin h1 ht c' hc'C hc'P'
  obtain ⟨c, hcC, rfl⟩ := hc'C
  let P : Set (ι → α) := T.symm '' P'
  have hP_img : T '' P = P' := T.image_symm_image P'
  have hPC : P ⊆ C := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hzC, rfl⟩ := hP'C hy
    exact (T.symm_apply_apply z).symm ▸ hzC
  have hncard : P.ncard = P'.ncard := _root_.Set.ncard_image_of_injective P' T.symm.injective
  have hcP : c ∉ P := fun hc ↦ hc'P' (hP_img ▸ _root_.Set.mem_image_of_mem T hc)
  obtain ⟨i, hi⟩ := isFrameproofCode_iff.mp hC hPC (hP'fin.image _)
    (hncard ▸ h1) (hncard ▸ ht) hcC hcP
  refine ⟨π.symm i, ?_⟩
  rw [← hP_img, coordDescendant_image_codeSymmetryEquiv, _root_.Set.mem_image_equiv]
  simpa [T] using hi

/-- Coordinate-alphabet symmetry invariance for $t$-frameproof codes: the image of `C` under
`PaperLib.InformationTheory.codeSymmetryEquiv π τ` is $t$-frameproof if and only if `C` is
$t$-frameproof. -/
@[simp]
theorem isFrameproofCode_image_codeSymmetryEquiv_iff {ι ι' α α' : Type*}
    (π : ι' ≃ ι) (τ : ι → α ≃ α') {C : Set (ι → α)} {t : ℕ} :
    IsFrameproofCode (PaperLib.InformationTheory.codeSymmetryEquiv π τ '' C) t ↔
      IsFrameproofCode C t :=
  ⟨fun h ↦ image_codeSymmetryEquiv_inv π τ C ▸
    isFrameproofCode_image_codeSymmetryEquiv π.symm (fun i' ↦ (τ (π i')).symm) h,
    isFrameproofCode_image_codeSymmetryEquiv π τ⟩

private lemma isSeparableCode_image_codeSymmetryEquiv {ι ι' α α' : Type*}
    (π : ι' ≃ ι) (τ : ι → α ≃ α') {C : Set (ι → α)} {t : ℕ} (hC : IsSeparableCode C t) :
    IsSeparableCode (PaperLib.InformationTheory.codeSymmetryEquiv π τ '' C) t := by
  let T := PaperLib.InformationTheory.codeSymmetryEquiv π τ
  rw [isSeparableCode_iff]
  intro C₁' C₂' h₁' h₂' hf₁' hf₂' hc₁' h₁t' hc₂' h₂t' hne'
  let C₁ : Set (ι → α) := T.symm '' C₁'
  let C₂ : Set (ι → α) := T.symm '' C₂'
  have hC₁_img : T '' C₁ = C₁' := T.image_symm_image C₁'
  have hC₂_img : T '' C₂ = C₂' := T.image_symm_image C₂'
  have h₁ : C₁ ⊆ C := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hzC, rfl⟩ := h₁' hy
    exact (T.symm_apply_apply z).symm ▸ hzC
  have h₂ : C₂ ⊆ C := by
    rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hzC, rfl⟩ := h₂' hy
    exact (T.symm_apply_apply z).symm ▸ hzC
  have hn₁ : C₁.ncard = C₁'.ncard := _root_.Set.ncard_image_of_injective C₁' T.symm.injective
  have hn₂ : C₂.ncard = C₂'.ncard := _root_.Set.ncard_image_of_injective C₂' T.symm.injective
  have hne : C₁ ≠ C₂ := fun h ↦ hne' (hC₁_img.symm.trans ((congrArg (T '' ·) h).trans hC₂_img))
  obtain ⟨i, hi⟩ := isSeparableCode_iff.mp hC h₁ h₂ (hf₁'.image _) (hf₂'.image _)
    (hn₁ ▸ hc₁') (hn₁ ▸ h₁t') (hn₂ ▸ hc₂') (hn₂ ▸ h₂t') hne
  refine ⟨π.symm i, fun heq ↦ hi ?_⟩
  rw [← hC₁_img, ← hC₂_img, coordDescendant_image_codeSymmetryEquiv,
    coordDescendant_image_codeSymmetryEquiv, π.apply_symm_apply] at heq
  exact _root_.Set.image_injective.mpr (τ i).injective heq

/-- Coordinate-alphabet symmetry invariance for $\overline{t}$-separable codes: the image of `C`
under `PaperLib.InformationTheory.codeSymmetryEquiv π τ` is $\overline{t}$-separable if and only
if `C` is $\overline{t}$-separable. -/
@[simp]
theorem isSeparableCode_image_codeSymmetryEquiv_iff {ι ι' α α' : Type*}
    (π : ι' ≃ ι) (τ : ι → α ≃ α') {C : Set (ι → α)} {t : ℕ} :
    IsSeparableCode (PaperLib.InformationTheory.codeSymmetryEquiv π τ '' C) t ↔
      IsSeparableCode C t :=
  ⟨fun h ↦ image_codeSymmetryEquiv_inv π τ C ▸
    isSeparableCode_image_codeSymmetryEquiv π.symm (fun i' ↦ (τ (π i')).symm) h,
    isSeparableCode_image_codeSymmetryEquiv π τ⟩

/-- Boneh–Shaw coordinate-agreement sufficient condition for $t$-frameproof codes: on a finite
coordinate set `ι`, if `1 ≤ t`, `t * a < Fintype.card ι`, and any two distinct codewords
`x, y ∈ C` agree on at most `a` coordinates, then `C` is $t$-frameproof. -/
theorem isFrameproofCode_of_card_eq_le {ι α : Type*} [Fintype ι] {C : Set (ι → α)} {t a : ℕ}
    (ht : 1 ≤ t) (hta : t * a < Fintype.card ι)
    (hag : ∀ ⦃x : ι → α⦄, x ∈ C → ∀ ⦃y : ι → α⦄, y ∈ C → x ≠ y →
      {i : ι | x i = y i}.ncard ≤ a) :
    IsFrameproofCode C t := by
  classical
  rw [isFrameproofCode_iff_tuple ht]
  intro w hw c hc hcw
  by_contra! hall
  let A : Fin t → Finset ι := fun r ↦ Finset.univ.filter fun i : ι ↦ c i = w r i
  have hcov : (Finset.univ : Finset ι) ⊆ Finset.univ.biUnion A := fun i _ ↦ by
    obtain ⟨r, hr⟩ := hall i
    exact Finset.mem_biUnion.mpr
      ⟨r, Finset.mem_univ r, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hr⟩⟩
  have hA_le : ∀ r : Fin t, (A r).card ≤ a := fun r ↦ by
    have hcoe : (A r : Set ι) = {i : ι | c i = w r i} := by ext i; simp [A]
    rw [← _root_.Set.ncard_coe_finset, hcoe]
    exact hag hc (hw r) (hcw r)
  have hcard : Fintype.card ι ≤ t * a :=
    calc
      Fintype.card ι = (Finset.univ : Finset ι).card := Finset.card_univ.symm
      _ ≤ (Finset.univ.biUnion A).card := Finset.card_le_card hcov
      _ ≤ ∑ r : Fin t, (A r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r : Fin t, a := Finset.sum_le_sum fun r _ ↦ hA_le r
      _ = t * a := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hta.not_ge hcard

/-- Boneh–Shaw coordinate-agreement sufficient condition for $\overline{t}$-separable codes: on a
finite coordinate set `ι`, if `1 ≤ t`, `t * a < Fintype.card ι`, and any two distinct codewords
`x, y ∈ C` agree on at most `a` coordinates, then `C` is $\overline{t}$-separable. -/
theorem isSeparableCode_of_card_eq_le {ι α : Type*} [Fintype ι] {C : Set (ι → α)} {t a : ℕ}
    (ht : 1 ≤ t) (hta : t * a < Fintype.card ι)
    (hag : ∀ ⦃x : ι → α⦄, x ∈ C → ∀ ⦃y : ι → α⦄, y ∈ C → x ≠ y →
      {i : ι | x i = y i}.ncard ≤ a) :
    IsSeparableCode C t :=
  (isFrameproofCode_of_card_eq_le ht hta hag).isSeparableCode

end SymmetryAndHamming

end PaperLib.Set

namespace PaperLib.Finset

/-- Blackburn's uniform ceiling bound for $t$-frameproof codes over arbitrary finite coordinate
and alphabet types: for `1 ≤ t`, every finite $t$-frameproof code `C : Finset (ι → α)` satisfies
`C.card ≤ t * Fintype.card α ^ ((Fintype.card ι + t - 1) / t)`. -/
theorem card_le_mul_pow_ceil_fintype_of_isFrameproofCode {ι α : Type*} [Fintype ι] [Fintype α]
    {t : ℕ} (ht : 1 ≤ t) (C : Finset (ι → α))
    (hC : PaperLib.Set.IsFrameproofCode (C : Set (ι → α)) t) :
    C.card ≤ t * Fintype.card α ^ ((Fintype.card ι + t - 1) / t) := by
  let π : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let T : (ι → α) ≃ (Fin (Fintype.card ι) → α) :=
    PaperLib.InformationTheory.codeSymmetryEquiv π (fun _ ↦ Equiv.refl α)
  let C' : Finset (Fin (Fintype.card ι) → α) := C.map T.toEmbedding
  have hC' : PaperLib.Set.IsFrameproofCode (C' : Set (Fin (Fintype.card ι) → α)) t := by
    rw [_root_.Finset.coe_map, Equiv.coe_toEmbedding]
    exact (PaperLib.Set.isFrameproofCode_image_codeSymmetryEquiv_iff π
      (fun _ ↦ Equiv.refl α)).mpr hC
  simpa [C'] using card_le_mul_pow_ceil_of_isFrameproofCode ht C' hC'

end PaperLib.Finset

/-! ### 4. Asymptotic Blackburn $1 / t$ and Cheng–Miao $1 / (t - 1)$ rate bounds -/

namespace PaperLib.InformationTheory

open _root_.InformationTheory

section AsymptoticRateBounds

/-- Asymptotic Blackburn rate bound (`Finset` form): for alphabet size `2 ≤ q` and coalition size
`1 ≤ t`, any family `C : ∀ n : ℕ, Finset (Fin n → Fin q)` of $t$-frameproof codes satisfies
`Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤ 1 / t`. -/
theorem limsup_codeRate_le_inv_of_isFrameproofCode {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hC : ∀ n : ℕ, PaperLib.Set.IsFrameproofCode (C n : Set (Fin n → Fin q)) t) :
    Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤ 1 / (t : ℝ) := by
  refine limsup_codeRate_le_of_eventually hq fun ε hε ↦ ?_
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have ht1 : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr ht
  set K : ℝ := Real.logb q t + 1
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (Real.logb_nonneg hq1 ht1) zero_lt_one
  rw [Filter.eventually_atTop]
  refine ⟨⌈K / ε⌉₊ + 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rcases (C n).eq_empty_or_nonempty with hemp | hne
  · rw [hemp, codeRate_empty]
    positivity
  · have hcard_nat : (C n).card ≤ t * q ^ ((n + t - 1) / t) := by
      simpa using PaperLib.Finset.card_le_mul_pow_ceil_of_isFrameproofCode ht (C n) (hC n)
    have hcard_r : ((C n).card : ℝ) ≤ (t : ℝ) * (q : ℝ) ^ ((n + t - 1) / t) := by
      exact_mod_cast hcard_nat
    have hlog_le := Real.logb_le_logb_of_le hq1 (Nat.cast_pos.mpr hne.card_pos) hcard_r
    rw [Real.logb_mul ht_pos.ne' (pow_pos (by linarith) _).ne', Real.logb_pow,
      Real.logb_self_eq_one hq1, mul_one] at hlog_le
    have hceil_le : (((n + t - 1) / t : ℕ) : ℝ) ≤ (n : ℝ) / (t : ℝ) + 1 := by
      have hmul_nat : ((n + t - 1) / t) * t ≤ n + t :=
        (Nat.div_mul_le_self (n + t - 1) t).trans (by omega)
      have hmul_r : (((n + t - 1) / t : ℕ) : ℝ) * (t : ℝ) ≤ (n : ℝ) + (t : ℝ) := by
        exact_mod_cast hmul_nat
      exact ((le_div_iff₀ ht_pos).mpr hmul_r).trans_eq (by rw [add_div, div_self ht_pos.ne'])
    have hnum_le : Real.logb q ((C n).card : ℝ) ≤ (n : ℝ) / (t : ℝ) + K := by
      dsimp only [K]
      linarith
    have hK_div_le : K / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_pos]
      have hn_cast : (⌈K / ε⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
      have hlt : K / ε < n := by linarith [Nat.le_ceil (K / ε)]
      linarith [(div_lt_iff₀ hε).mp hlt, mul_comm (n : ℝ) ε]
    rw [codeRate_def]
    have hdiv_n := div_le_div_of_nonneg_right hnum_le hn_pos.le
    have hrhs : ((n : ℝ) / (t : ℝ) + K) / (n : ℝ) = 1 / (t : ℝ) + K / (n : ℝ) := by
      rw [add_div, div_div, mul_comm (t : ℝ) (n : ℝ), ← div_div, div_self hn_pos.ne']
    linarith

/-- Asymptotic Blackburn rate bound (`Set` form): for alphabet size `2 ≤ q` and coalition size
`1 ≤ t`, any family `C : ∀ n : ℕ, Set (Fin n → Fin q)` of $t$-frameproof codes satisfies
`Filter.limsup (fun n ↦ setCodeRate q (C n)) Filter.atTop ≤ 1 / t`. -/
theorem limsup_setCodeRate_le_inv_of_isFrameproofCode {q t : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (C : ∀ n : ℕ, Set (Fin n → Fin q)) (hC : ∀ n : ℕ, PaperLib.Set.IsFrameproofCode (C n) t) :
    Filter.limsup (fun n ↦ setCodeRate q (C n)) Filter.atTop ≤ 1 / (t : ℝ) := by
  let C' : ∀ n : ℕ, Finset (Fin n → Fin q) := fun n ↦ (C n).toFinite.toFinset
  have hrate : (fun n ↦ setCodeRate q (C n)) = fun n ↦ codeRate q (C' n) :=
    funext fun n ↦ by rw [← (C n).toFinite.coe_toFinset, setCodeRate_coe]
  rw [hrate]
  exact limsup_codeRate_le_inv_of_isFrameproofCode hq ht C' fun n ↦ by simpa [C'] using hC n

/-- Asymptotic Cheng–Miao rate bound (`Finset` form): for alphabet size `2 ≤ q` and coalition size
`2 ≤ t`, any family `C : ∀ n : ℕ, Finset (Fin n → Fin q)` of $\overline{t}$-separable codes
satisfies `Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤ 1 / (t - 1)`. -/
theorem limsup_codeRate_le_inv_sub_one_of_isSeparableCode {q t : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (C : ∀ n : ℕ, Finset (Fin n → Fin q))
    (hC : ∀ n : ℕ, PaperLib.Set.IsSeparableCode (C n : Set (Fin n → Fin q)) t) :
    Filter.limsup (fun n ↦ codeRate q (C n)) Filter.atTop ≤ 1 / ((t : ℝ) - 1) := by
  have hbound := limsup_codeRate_le_inv_of_isFrameproofCode hq (by omega : 1 ≤ t - 1) C
    fun n ↦ (hC n).isFrameproofCode_sub_one ht
  rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hbound

/-- Asymptotic Cheng–Miao rate bound (`Set` form): for alphabet size `2 ≤ q` and coalition size
`2 ≤ t`, any family `C : ∀ n : ℕ, Set (Fin n → Fin q)` of $\overline{t}$-separable codes satisfies
`Filter.limsup (fun n ↦ setCodeRate q (C n)) Filter.atTop ≤ 1 / (t - 1)`. -/
theorem limsup_setCodeRate_le_inv_sub_one_of_isSeparableCode {q t : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (C : ∀ n : ℕ, Set (Fin n → Fin q)) (hC : ∀ n : ℕ, PaperLib.Set.IsSeparableCode (C n) t) :
    Filter.limsup (fun n ↦ setCodeRate q (C n)) Filter.atTop ≤ 1 / ((t : ℝ) - 1) := by
  have hbound := limsup_setCodeRate_le_inv_of_isFrameproofCode hq (by omega : 1 ≤ t - 1) C
    fun n ↦ (hC n).isFrameproofCode_sub_one ht
  rwa [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hbound

end AsymptoticRateBounds

/-! ### 5. Gibbs equality characterizations for tuple subadditivity and constrained max entropy -/

section GibbsEquality

/-- **Equality in coordinate-tuple Shannon entropy subadditivity**: for a `PMF` `p` on a finite
product `∀ i : ι, X i`, the joint entropy equals the sum of marginal entropies if and only if `p`
factors as the product of its coordinate marginals `p.map (fun w ↦ w i)`. -/
theorem pmfShannonEntropyReal_pi_eq_sum_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (p : _root_.PMF (∀ i : ι, X i)) :
    pmfShannonEntropyReal p = (∑ i : ι, pmfShannonEntropyReal (p.map fun z ↦ z i)) ↔
      ∀ z : ∀ i : ι, X i, p z = ∏ i : ι, p.map (fun w ↦ w i) (z i) := by
  classical
  let pm : ∀ i : ι, _root_.PMF (X i) := fun i ↦ p.map fun w ↦ w i
  have hr_sum : ∑ z : ∀ i : ι, X i, ∏ i : ι, pm i (z i) = 1 := by
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    have hts := (pm i).tsum_coe
    rwa [tsum_fintype] at hts
  let r : _root_.PMF (∀ i : ι, X i) := _root_.PMF.ofFintype (fun z ↦ ∏ i : ι, pm i (z i)) hr_sum
  have hr_apply : ∀ z : ∀ i : ι, X i, r z = ∏ i : ι, pm i (z i) := fun _ ↦ rfl
  have hsub : p.support ⊆ r.support := fun z hz ↦ by
    rw [_root_.PMF.mem_support_iff, hr_apply]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ ((pm i).mem_support_iff (z i)).mp
      ((_root_.PMF.mem_support_map_iff (fun w : ∀ j, X j ↦ w i) p (z i)).mpr ⟨z, hz, rfl⟩)
  have hcross_sum : (∑ z : ∀ i : ι, X i, -(p z).toReal * Real.log (r z).toReal) =
      ∑ i : ι, pmfShannonEntropyReal (pm i) := by
    have hpoint : ∀ z : ∀ i : ι, X i, -(p z).toReal * Real.log (r z).toReal =
        ∑ i : ι, -(p z).toReal * Real.log (pm i (z i)).toReal := fun z ↦ by
      by_cases hpz : p z = 0
      · simp [hpz]
      · have hz_supp : z ∈ p.support := (p.mem_support_iff z).mpr hpz
        have hpm_ne : ∀ i : ι, pm i (z i) ≠ 0 := fun i ↦ ((pm i).mem_support_iff (z i)).mp
          ((_root_.PMF.mem_support_map_iff (fun w : ∀ j, X j ↦ w i) p (z i)).mpr ⟨z, hz_supp, rfl⟩)
        have hpm_tr_ne : ∀ i : ι, (pm i (z i)).toReal ≠ 0 := fun i ↦
          (ENNReal.toReal_pos (hpm_ne i) ((pm i).apply_ne_top (z i))).ne'
        rw [hr_apply, ENNReal.toReal_prod, Real.log_prod fun i _ ↦ hpm_tr_ne i, Finset.mul_sum]
    simp_rw [hpoint]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun z : ∀ j, X j ↦ z i)
      (fun z _ ↦ Finset.mem_univ (z i)), pmfShannonEntropyReal_def]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hcongr : (∑ z ∈ Finset.univ.filter (fun z : ∀ j, X j ↦ z i = u),
        -(p z).toReal * Real.log (pm i (z i)).toReal) =
        (∑ z ∈ Finset.univ.filter (fun z : ∀ j, X j ↦ z i = u), (p z).toReal) *
          (-Real.log (pm i u).toReal) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun z hz ↦ by rw [(Finset.mem_filter.mp hz).2]; ring
    have hfiber : (∑ z ∈ Finset.univ.filter (fun z : ∀ j, X j ↦ z i = u), (p z).toReal) =
        (pm i u).toReal := by
      have hmap : pm i u = ∑ z ∈ Finset.univ.filter (fun z : ∀ j, X j ↦ z i = u), p z := by
        dsimp only [pm]
        rw [_root_.PMF.map_apply, tsum_fintype, Finset.sum_filter]
        exact Finset.sum_congr rfl fun z _ ↦ by
          by_cases hzu : z i = u <;> [simp [hzu]; simp [hzu, Ne.symm hzu]]
      rw [hmap, ENNReal.toReal_sum fun z _ ↦ p.apply_ne_top z]
    rw [hcongr, hfiber, Real.negMulLog_def]
    ring
  have hcross : pmfCrossEntropy p r = ENNReal.ofReal (∑ i : ι, pmfShannonEntropyReal (pm i)) := by
    rw [pmfCrossEntropy_fintype hsub, hcross_sum]
  have hp_fin : pmfShannonEntropy p ≠ ∞ :=
    pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
  have hsum_nn : 0 ≤ ∑ i : ι, pmfShannonEntropyReal (pm i) :=
    Finset.sum_nonneg fun i _ ↦ pmfShannonEntropyReal_nonneg (pm i)
  have hreal_iff : pmfShannonEntropyReal p = (∑ i : ι, pmfShannonEntropyReal (pm i)) ↔
      pmfCrossEntropy p r = pmfShannonEntropy p := by
    rw [hcross, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
    refine ⟨fun h ↦ by rw [h], fun h ↦ ?_⟩
    have htr := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_ofReal hsum_nn,
      ENNReal.toReal_ofReal (pmfShannonEntropyReal_nonneg p), eq_comm] at htr
  rw [hreal_iff, pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin, _root_.PMF.ext_iff]
  rfl

/-- **Equality in constrained maximum discrete Shannon entropy**: on a finite alphabet `D` with
`2 ≤ Fintype.card D`, for `(Fintype.card D : ℝ)⁻¹ ≤ α₀ ≤ 1` and `α₀ ≤ (p z₀).toReal`,
`pmfShannonEntropyReal p = constrainedMaxEntropy (Fintype.card D) α₀` holds if and only if `p`
assigns mass `α₀` to `z₀` and `(1 - α₀) / (Fintype.card D - 1)` to every `z ≠ z₀`. -/
theorem pmfShannonEntropyReal_eq_constrainedMaxEntropy_iff {D : Type*} [Fintype D] [DecidableEq D]
    (hd : 2 ≤ Fintype.card D) (z₀ : D) {α₀ : ℝ}
    (hα_low : (Fintype.card D : ℝ)⁻¹ ≤ α₀) (hα_hi : α₀ ≤ 1)
    (p : _root_.PMF D) (hp : α₀ ≤ (p z₀).toReal) :
    pmfShannonEntropyReal p = constrainedMaxEntropy (Fintype.card D) α₀ ↔
      ∀ z : D, (p z).toReal = if z = z₀ then α₀ else (1 - α₀) / ((Fintype.card D : ℝ) - 1) := by
  set d := Fintype.card D
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ d by exact_mod_cast hd]
  have hα_pos : 0 < α₀ := lt_of_lt_of_le (inv_pos.mpr hd_pos) hα_low
  have hp_sum1 : ∑ z : D, (p z).toReal = 1 := by
    have hts := p.tsum_coe
    rw [tsum_fintype] at hts
    rw [← ENNReal.toReal_sum fun z _ ↦ p.apply_ne_top z, hts, ENNReal.toReal_one]
  let qf : D → ℝ := fun z ↦ if z = z₀ then α₀ else (1 - α₀) / ((d : ℝ) - 1)
  have hqf_nn : ∀ z : D, 0 ≤ qf z := fun z ↦ by
    dsimp only [qf]
    split_ifs <;> [exact hα_pos.le; exact div_nonneg (sub_nonneg.mpr hα_hi) hd1_pos.le]
  have hqf_sum1 : ∑ z : D, qf z = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
    have hcongr : (∑ z ∈ Finset.univ.erase z₀, qf z) =
        ∑ _z ∈ Finset.univ.erase z₀, (1 - α₀) / ((d : ℝ) - 1) :=
      Finset.sum_congr rfl fun z hz ↦ by simp [qf, Finset.ne_of_mem_erase hz]
    rw [show qf z₀ = α₀ by simp [qf], hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, mul_div_cancel₀ _ hd1_pos.ne']
    ring
  have hqf_ofReal_sum : ∑ z : D, ENNReal.ofReal (qf z) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ ↦ hqf_nn z, hqf_sum1, ENNReal.ofReal_one]
  let q : _root_.PMF D := _root_.PMF.ofFintype (fun z ↦ ENNReal.ofReal (qf z)) hqf_ofReal_sum
  have hq_toReal : ∀ z : D, (q z).toReal = qf z := fun z ↦ ENNReal.toReal_ofReal (hqf_nn z)
  have hp_eq_q_iff : (∀ z : D, (p z).toReal = qf z) ↔ p = q := by
    rw [_root_.PMF.ext_iff]
    refine forall_congr' fun z ↦ ?_
    rw [← hq_toReal z]
    exact ⟨fun h ↦ by
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top z), h,
        ENNReal.ofReal_toReal (q.apply_ne_top z)], fun h ↦ congrArg ENNReal.toReal h⟩
  have hHq : pmfShannonEntropyReal q = constrainedMaxEntropy d α₀ := by
    rw [pmfShannonEntropyReal_def]
    simp_rw [hq_toReal]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
    have hcongr : ∑ z ∈ Finset.univ.erase z₀, Real.negMulLog (qf z) =
        ∑ _z ∈ Finset.univ.erase z₀, Real.negMulLog ((1 - α₀) / ((d : ℝ) - 1)) :=
      Finset.sum_congr rfl fun z hz ↦ by simp [qf, Finset.ne_of_mem_erase hz]
    rw [show qf z₀ = α₀ by simp [qf], hcongr, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ z₀), Finset.card_univ,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, constrainedMaxEntropy_def]
    rcases eq_or_lt_of_le (sub_nonneg.mpr hα_hi) with h1α0 | h1α_pos
    · simp [show 1 - α₀ = 0 from h1α0.symm]
    · simp only [Real.negMulLog_def]
      rw [Real.log_div h1α_pos.ne' hd1_pos.ne']
      field_simp [hd1_pos.ne']
      ring
  change pmfShannonEntropyReal p = constrainedMaxEntropy d α₀ ↔ ∀ z : D, (p z).toReal = qf z
  rw [hp_eq_q_iff]
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h, hHq]⟩
  rcases eq_or_lt_of_le hα_hi with rfl | hα_lt
  · rw [← hp_eq_q_iff]
    have hpz1 : (p z₀).toReal = 1 :=
      le_antisymm (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one z₀)) hp
    have hsum := hp_sum1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀), hpz1] at hsum
    have hz0 : ∀ z ∈ Finset.univ.erase z₀, (p z).toReal = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp (by linarith)
    intro z
    by_cases hzz : z = z₀
    · subst hzz
      simp [qf, hpz1]
    · simp [qf, hzz, hz0 z (Finset.mem_erase.mpr ⟨hzz, Finset.mem_univ z⟩)]
  · have h1α_pos : 0 < 1 - α₀ := sub_pos.mpr hα_lt
    have hqf_pos : ∀ z : D, 0 < qf z := fun z ↦ by
      dsimp only [qf]
      split_ifs <;> [exact hα_pos; exact div_pos h1α_pos hd1_pos]
    have hsub : p.support ⊆ q.support := fun z _ ↦ by
      rw [_root_.PMF.mem_support_iff]
      intro hqz
      have htr := hq_toReal z
      rw [hqz, ENNReal.toReal_zero] at htr
      exact (hqf_pos z).ne htr
    set S : ℝ := ∑ z : D, -(p z).toReal * Real.log (q z).toReal
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun z _ ↦ by
      have hle1 : (q z).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one z)
      have hpos : 0 ≤ (q z).toReal := ENNReal.toReal_nonneg
      nlinarith [ENNReal.toReal_nonneg (a := p z), Real.log_nonpos hpos hle1]
    have hcross_eq : pmfCrossEntropy p q = ENNReal.ofReal S := pmfCrossEntropy_fintype hsub
    have hS_exp : S = -(p z₀).toReal * Real.log α₀ -
        (1 - (p z₀).toReal) * Real.log ((1 - α₀) / ((d : ℝ) - 1)) := by
      dsimp only [S]
      simp_rw [hq_toReal]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)]
      have hcongr : ∑ z ∈ Finset.univ.erase z₀, -(p z).toReal * Real.log (qf z) =
          -(∑ z ∈ Finset.univ.erase z₀, (p z).toReal) *
            Real.log ((1 - α₀) / ((d : ℝ) - 1)) := by
        rw [neg_mul, Finset.sum_mul]
        simp_rw [neg_mul]
        rw [Finset.sum_neg_distrib]
        exact congrArg Neg.neg
          (Finset.sum_congr rfl fun z hz ↦ by simp [qf, Finset.ne_of_mem_erase hz])
      have hp_erase : ∑ z ∈ Finset.univ.erase z₀, (p z).toReal = 1 - (p z₀).toReal := by
        have hs := hp_sum1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z₀)] at hs
        linarith
      rw [show qf z₀ = α₀ by simp [qf], hcongr, hp_erase]
      ring
    have hcme : constrainedMaxEntropy d α₀ =
        -α₀ * Real.log α₀ - (1 - α₀) * Real.log ((1 - α₀) / ((d : ℝ) - 1)) := by
      rw [constrainedMaxEntropy_def]
      simp only [Real.negMulLog_def]
      rw [Real.log_div h1α_pos.ne' hd1_pos.ne']
      ring
    have hdiv_le : (1 - α₀) / ((d : ℝ) - 1) ≤ α₀ :=
      (div_le_iff₀ hd1_pos).mpr (by linarith [(inv_le_iff_one_le_mul₀' hd_pos).mp hα_low])
    have hS_le : S ≤ constrainedMaxEntropy d α₀ := by
      linarith [mul_nonneg (sub_nonneg.mpr hp)
        (sub_nonneg.mpr (Real.log_le_log (div_pos h1α_pos hd1_pos) hdiv_le))]
    have hgibbs := pmfShannonEntropy_le_pmfCrossEntropy p q
    rw [pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, hcross_eq] at hgibbs
    have hHp_le_S : pmfShannonEntropyReal p ≤ S := (ENNReal.ofReal_le_ofReal_iff hS_nn).mp hgibbs
    have hS_eq : S = pmfShannonEntropyReal p := le_antisymm (hS_le.trans_eq heq.symm) hHp_le_S
    have hp_fin : pmfShannonEntropy p ≠ ∞ :=
      pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal p ▸ ENNReal.ofReal_ne_top
    refine (pmfCrossEntropy_eq_pmfShannonEntropy_iff hp_fin).mp ?_
    rw [hcross_eq, pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal, hS_eq]

end GibbsEquality

end PaperLib.InformationTheory
