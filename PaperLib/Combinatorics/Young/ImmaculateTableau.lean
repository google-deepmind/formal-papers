module

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fintype.Perm

/-!
# Composition Diagrams and Standard Immaculate Tableaux

This module develops composition diagrams $\mathrm{cd}(\alpha)$ (`Composition.compDiagram`) and
standard immaculate tableaux $\mathrm{SIT}(\alpha)$ (`StandardImmaculateTableau`) for compositions
$\alpha \vDash n$, together with the canonical row-reading source tableau $\mathscr{T}_\alpha$
(`StandardImmaculateTableau.source`), injective reading permutations
(`StandardImmaculateTableau.permToSource`), and `[Nontrivial]` witnesses.

## Main declarations

- `Composition.compRowBoxes`, `Composition.compDiagram`, `Composition.card_compDiagram`,
  `Composition.sourceEquiv`: composition diagrams $\mathrm{cd}(\alpha)$ and the canonical row-wise
  bijection $\mathrm{cd}(\alpha) \simeq \mathrm{Fin}\, n$.
- `Composition.IsRowStrictMono`, `Composition.IsFirstColStrictMono`,
  `Composition.IsStandardImmaculateFilling`: monotonicity and standard immaculate filling
  predicates on $\mathrm{cd}(\alpha) \to \mathrm{Fin}\, n$, together with nontrivial positive and
  negative witnesses.
- `StandardImmaculateTableau`, `StandardImmaculateTableau.instDecidableEq`,
  `StandardImmaculateTableau.instFintype`, `StandardImmaculateTableau.toEquiv`,
  `StandardImmaculateTableau.entry`, `StandardImmaculateTableau.source`,
  `StandardImmaculateTableau.permToSource`, `StandardImmaculateTableau.permToSource_injective`,
  `StandardImmaculateTableau.card_pos`, `StandardImmaculateTableau.card_le_factorial`,
  `StandardImmaculateTableau.exists_nontrivial`:
  standard immaculate tableaux $\mathrm{SIT}(\alpha)$, the source tableau $\mathscr{T}_\alpha$,
  reading permutations in $\mathrm{Sym}(\mathrm{Fin}\, n)$, enumeration bounds, and an explicit
  `[Nontrivial]` witness on $\alpha = (2, 1) \vDash 3$.
-/

@[expose] public section

section StandardImmaculateTableaux

variable {n : ℕ}

namespace Composition

/-- The boxes in row $i$ from the top ($0 \le i < \ell(\alpha)$) of the composition diagram
$\mathrm{cd}(\alpha)$ of $\alpha \vDash n$: the $\alpha_i$ boxes $(i, j)$ for $0 \le j < \alpha_i$
(with $\alpha_i = 0$ for $i \ge \ell(\alpha)$). -/
def compRowBoxes (α : Composition n) (i : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (α.blocks.getD i 0)).image (i, ·)

/-- Definitional unfolding of `Composition.compRowBoxes`. -/
theorem compRowBoxes_def (α : Composition n) (i : ℕ) :
    α.compRowBoxes i = (Finset.range (α.blocks.getD i 0)).image (i, ·) :=
  rfl

/-- The composition diagram $\mathrm{cd}(\alpha)$ of a composition
$\alpha = (\alpha_0, \dots, \alpha_{k-1}) \vDash n$: the left-justified array of $n$ boxes in
$\mathbb{N} \times \mathbb{N}$ where row $i$ from the top ($0 \le i < k$) consists of the
$\alpha_i$ boxes $(i, j)$ for $0 \le j < \alpha_i$. -/
def compDiagram (α : Composition n) : Finset (ℕ × ℕ) :=
  (Finset.range α.length).biUnion α.compRowBoxes

/-- Definitional unfolding of `Composition.compDiagram`. -/
theorem compDiagram_def (α : Composition n) :
    α.compDiagram = (Finset.range α.length).biUnion α.compRowBoxes :=
  rfl

/-- A pair $p \in \mathbb{N} \times \mathbb{N}$ belongs to row $i$ of $\mathrm{cd}(\alpha)$ if and
only if $p_1 = i$ and $p_2 < \alpha_i$ (with $\alpha_i := 0$ for $i \ge \ell(\alpha)$). -/
@[simp, grind =]
theorem mem_compRowBoxes_iff (α : Composition n) (i : ℕ) (p : ℕ × ℕ) :
    p ∈ α.compRowBoxes i ↔ p.1 = i ∧ p.2 < α.blocks.getD i 0 := by
  rcases p with ⟨r, c⟩
  simp only [compRowBoxes, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨j, hj, rfl, rfl⟩
    exact ⟨rfl, hj⟩
  · rintro ⟨rfl, hc⟩
    exact ⟨c, hc, rfl, rfl⟩

/-- A box $(r, c) \in \mathbb{N} \times \mathbb{N}$ belongs to $\mathrm{cd}(\alpha)$ if and only
if $r < \ell(\alpha)$ and $c < \alpha_r$. -/
@[simp, grind =]
theorem mem_compDiagram_iff (α : Composition n) (p : ℕ × ℕ) :
    p ∈ α.compDiagram ↔ p.1 < α.length ∧ p.2 < α.blocks.getD p.1 0 := by
  simp only [compDiagram, Finset.mem_biUnion, Finset.mem_range, mem_compRowBoxes_iff]
  constructor
  · rintro ⟨i, hi, rfl, hp₂⟩
    exact ⟨hi, hp₂⟩
  · rintro ⟨hp₁, hp₂⟩
    exact ⟨p.1, hp₁, rfl, hp₂⟩

private lemma getD_blocks_eq_blocksFun (α : Composition n) (i : Fin α.length) :
    α.blocks.getD i.val 0 = α.blocksFun i := by
  have hi : i.val < α.blocks.length := i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rfl

/-- Every row $i < \ell(\alpha)$ of a composition diagram $\mathrm{cd}(\alpha)$ contains its
first-column box $(i, 0)$. -/
theorem firstCol_mem_compDiagram (α : Composition n) {i : ℕ} (hi : i < α.length) :
    (i, 0) ∈ α.compDiagram := by
  rw [mem_compDiagram_iff]
  refine ⟨hi, ?_⟩
  rw [α.getD_blocks_eq_blocksFun ⟨i, hi⟩]
  exact α.one_le_blocksFun ⟨i, hi⟩

/-- If $(i, j) \in \mathrm{cd}(\alpha)$, then the first-column box $(i, 0)$ in the same row belongs
to $\mathrm{cd}(\alpha)$. -/
theorem firstCol_mem_of_mem_compDiagram (α : Composition n) {i j : ℕ}
    (h : (i, j) ∈ α.compDiagram) : (i, 0) ∈ α.compDiagram :=
  α.firstCol_mem_compDiagram ((α.mem_compDiagram_iff (i, j)).mp h).1

/-- Row $i$ of $\mathrm{cd}(\alpha)$ contains $\alpha_i$ boxes (or $0$ for
$i \ge \ell(\alpha)$). -/
@[simp, grind =]
theorem card_compRowBoxes (α : Composition n) (i : ℕ) :
    (α.compRowBoxes i).card = α.blocks.getD i 0 := by
  rw [compRowBoxes_def]
  have hinj : Function.Injective (fun j : ℕ ↦ (i, j)) := fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

private lemma sum_range_getD_eq_sum (L : List ℕ) :
    ∑ i ∈ Finset.range L.length, L.getD i 0 = L.sum := by
  induction L with
  | nil => simp
  | cons a as ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm]
    exact congr_arg (a + ·) ih

/-- The composition diagram $\mathrm{cd}(\alpha)$ of $\alpha \vDash n$ has exactly $n$ boxes. -/
@[simp, grind =]
theorem card_compDiagram (α : Composition n) : α.compDiagram.card = n := by
  rw [compDiagram_def]
  rw [Finset.card_biUnion]
  · simp_rw [card_compRowBoxes]
    rw [Composition.length, sum_range_getD_eq_sum, α.blocks_sum]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hpi hpj ↦ ?_
    rw [mem_compRowBoxes_iff] at hpi hpj
    exact hij (hpi.1.symm.trans hpj.1)

/-- The bijection $\mathrm{cd}(\alpha) \simeq \mathrm{Fin}\, n$ underlying the source tableau
$\mathscr{T}_\alpha$, filling $\mathrm{cd}(\alpha)$ from left to right along each row and from top
to bottom across rows. -/
noncomputable def sourceEquiv (α : Composition n) : α.compDiagram ≃ Fin n where
  toFun p :=
    let hp := (α.mem_compDiagram_iff p.val).mp p.property
    α.embedding ⟨p.val.1, hp.1⟩
      ⟨p.val.2, by rw [← α.getD_blocks_eq_blocksFun ⟨p.val.1, hp.1⟩]; exact hp.2⟩
  invFun k :=
    ⟨((α.index k : ℕ), (α.invEmbedding k : ℕ)),
      (α.mem_compDiagram_iff _).mpr ⟨(α.index k).isLt, by
        rw [α.getD_blocks_eq_blocksFun (α.index k)]; exact (α.invEmbedding k).isLt⟩⟩
  left_inv p := by
    rcases p with ⟨⟨i, j⟩, hp⟩
    have hp' := (α.mem_compDiagram_iff (i, j)).mp hp
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Fin.val (α.index_embedding ⟨i, hp'.1⟩ _)
    · exact α.invEmbedding_comp ⟨i, hp'.1⟩ _
  right_inv k := α.embedding_comp_inv k

/-- Definitional unfolding of `Composition.sourceEquiv` on a box $p \in \mathrm{cd}(\alpha)$. -/
theorem sourceEquiv_def (α : Composition n) (p : α.compDiagram) :
    α.sourceEquiv p =
      let hp := (α.mem_compDiagram_iff p.val).mp p.property
      α.embedding ⟨p.val.1, hp.1⟩
        ⟨p.val.2, by rw [← α.getD_blocks_eq_blocksFun ⟨p.val.1, hp.1⟩]; exact hp.2⟩ :=
  rfl

/-- Evaluating `Composition.sourceEquiv` on $\alpha$ at $p = (i, j) \in \mathrm{cd}(\alpha)$ yields
$\bigl(\sum_{r < i} \alpha_r\bigr) + j$. -/
@[simp, grind =]
theorem sourceEquiv_apply (α : Composition n) (p : α.compDiagram) :
    (α.sourceEquiv p : ℕ) = α.sizeUpTo p.val.1 + p.val.2 := by
  simp [sourceEquiv]

/-- Applying the inverse `Equiv.symm` of `Composition.sourceEquiv` on $\alpha$ to
$k \in \mathrm{Fin}\, n$ returns the box $(\mathrm{index}(k), \mathrm{invEmbedding}(k)) \in
\mathrm{cd}(\alpha)$. -/
@[simp, grind =]
theorem sourceEquiv_symm_apply (α : Composition n) (k : Fin n) :
    (α.sourceEquiv.symm k : ℕ × ℕ) = ((α.index k : ℕ), (α.invEmbedding k : ℕ)) :=
  rfl

/-- Strict order characterization of `Composition.sourceEquiv`: $p_1$ precedes $p_2$ under
`Composition.sourceEquiv` on $\alpha$ if and only if $p_1$ lies in an earlier row than $p_2$, or in
the same row and strictly to the left. -/
theorem sourceEquiv_lt_sourceEquiv_iff (α : Composition n) (p₁ p₂ : α.compDiagram) :
    α.sourceEquiv p₁ < α.sourceEquiv p₂ ↔
      p₁.val.1 < p₂.val.1 ∨ (p₁.val.1 = p₂.val.1 ∧ p₁.val.2 < p₂.val.2) := by
  have hp₁ := (α.mem_compDiagram_iff p₁.val).mp p₁.property
  have hp₂ := (α.mem_compDiagram_iff p₂.val).mp p₂.property
  have hb₁ : α.blocks.getD p₁.val.1 0 = α.blocks[p₁.val.1]'hp₁.1 :=
    α.getD_blocks_eq_blocksFun ⟨p₁.val.1, hp₁.1⟩
  have hb₂ : α.blocks.getD p₂.val.1 0 = α.blocks[p₂.val.1]'hp₂.1 :=
    α.getD_blocks_eq_blocksFun ⟨p₂.val.1, hp₂.1⟩
  rw [Fin.lt_def, sourceEquiv_apply, sourceEquiv_apply]
  rcases lt_trichotomy p₁.val.1 p₂.val.1 with hlt | heq | hgt
  · have hsucc : α.sizeUpTo (p₁.val.1 + 1) = α.sizeUpTo p₁.val.1 + α.blocks[p₁.val.1]'hp₁.1 :=
      α.sizeUpTo_succ hp₁.1
    have hmono : α.sizeUpTo (p₁.val.1 + 1) ≤ α.sizeUpTo p₂.val.1 :=
      α.monotone_sizeUpTo (Nat.succ_le_of_lt hlt)
    omega
  · rw [heq]
    omega
  · have hsucc : α.sizeUpTo (p₂.val.1 + 1) = α.sizeUpTo p₂.val.1 + α.blocks[p₂.val.1]'hp₂.1 :=
      α.sizeUpTo_succ hp₂.1
    have hmono : α.sizeUpTo (p₂.val.1 + 1) ≤ α.sizeUpTo p₁.val.1 :=
      α.monotone_sizeUpTo (Nat.succ_le_of_lt hgt)
    omega

/-- Weak order characterization of `Composition.sourceEquiv`: $p_1$ weakly precedes $p_2$ under
`Composition.sourceEquiv` on $\alpha$ if and only if $p_1$ lies in an earlier row than $p_2$, or in
the same row and weakly to the left. -/
theorem sourceEquiv_le_sourceEquiv_iff (α : Composition n) (p₁ p₂ : α.compDiagram) :
    α.sourceEquiv p₁ ≤ α.sourceEquiv p₂ ↔
      p₁.val.1 < p₂.val.1 ∨ (p₁.val.1 = p₂.val.1 ∧ p₁.val.2 ≤ p₂.val.2) := by
  rw [← not_lt, sourceEquiv_lt_sourceEquiv_iff]
  omega

/-- A filling $f : \mathrm{cd}(\alpha) \to \mathrm{Fin}\, n$ is strictly increasing along each row
from left to right if whenever $(i, j_1), (i, j_2) \in \mathrm{cd}(\alpha)$ with $j_1 < j_2$, we
have $f(i, j_1) < f(i, j_2)$. -/
def IsRowStrictMono (α : Composition n) (f : α.compDiagram → Fin n) : Prop :=
  ∀ (i j₁ j₂ : ℕ) (h₁ : (i, j₁) ∈ α.compDiagram) (h₂ : (i, j₂) ∈ α.compDiagram),
    j₁ < j₂ → f ⟨(i, j₁), h₁⟩ < f ⟨(i, j₂), h₂⟩

/-- A filling $f : \mathrm{cd}(\alpha) \to \mathrm{Fin}\, n$ is strictly increasing down the first
column from top to bottom if whenever $(i_1, 0), (i_2, 0) \in \mathrm{cd}(\alpha)$ with $i_1 <
i_2$, we have $f(i_1, 0) < f(i_2, 0)$. -/
def IsFirstColStrictMono (α : Composition n) (f : α.compDiagram → Fin n) : Prop :=
  ∀ (i₁ i₂ : ℕ) (h₁ : (i₁, 0) ∈ α.compDiagram) (h₂ : (i₂, 0) ∈ α.compDiagram),
    i₁ < i₂ → f ⟨(i₁, 0), h₁⟩ < f ⟨(i₂, 0), h₂⟩

/-- A function $f : \mathrm{cd}(\alpha) \to \mathrm{Fin}\, n$ is a standard immaculate filling of
shape $\alpha \vDash n$ if it is bijective, strictly increasing along each row from left to right,
and strictly increasing down the first column from top to bottom. -/
def IsStandardImmaculateFilling (α : Composition n) (f : α.compDiagram → Fin n) : Prop :=
  Function.Bijective f ∧ IsRowStrictMono α f ∧ IsFirstColStrictMono α f

/-- Defining equivalence for `Composition.IsRowStrictMono`. -/
@[simp, grind =]
theorem isRowStrictMono_iff (α : Composition n) (f : α.compDiagram → Fin n) :
    IsRowStrictMono α f ↔
      ∀ (i j₁ j₂ : ℕ) (h₁ : (i, j₁) ∈ α.compDiagram) (h₂ : (i, j₂) ∈ α.compDiagram),
        j₁ < j₂ → f ⟨(i, j₁), h₁⟩ < f ⟨(i, j₂), h₂⟩ :=
  Iff.rfl

/-- Defining equivalence for `Composition.IsFirstColStrictMono`. -/
@[simp, grind =]
theorem isFirstColStrictMono_iff (α : Composition n) (f : α.compDiagram → Fin n) :
    IsFirstColStrictMono α f ↔
      ∀ (i₁ i₂ : ℕ) (h₁ : (i₁, 0) ∈ α.compDiagram) (h₂ : (i₂, 0) ∈ α.compDiagram),
        i₁ < i₂ → f ⟨(i₁, 0), h₁⟩ < f ⟨(i₂, 0), h₂⟩ :=
  Iff.rfl

/-- Defining equivalence for `Composition.IsStandardImmaculateFilling`. -/
@[simp, grind =]
theorem isStandardImmaculateFilling_iff (α : Composition n) (f : α.compDiagram → Fin n) :
    IsStandardImmaculateFilling α f ↔
      Function.Bijective f ∧ IsRowStrictMono α f ∧ IsFirstColStrictMono α f :=
  Iff.rfl

/-- Decidability of `Composition.IsRowStrictMono` for a composition $\alpha$ and filling $f$. -/
instance instDecidablePredIsRowStrictMono (α : Composition n) :
    DecidablePred (IsRowStrictMono α) := fun f ↦
  decidable_of_iff
    (∀ p₁ : α.compDiagram, ∀ p₂ : α.compDiagram,
      p₁.val.1 = p₂.val.1 → p₁.val.2 < p₂.val.2 → f p₁ < f p₂)
    ⟨fun h i j₁ j₂ h₁ h₂ hj ↦ h ⟨(i, j₁), h₁⟩ ⟨(i, j₂), h₂⟩ rfl hj,
      fun h ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ hi hj ↦ by subst hi; exact h i₁ j₁ j₂ h₁ h₂ hj⟩

/-- Decidability of `Composition.IsFirstColStrictMono` for a composition $\alpha$ and filling
$f$. -/
instance instDecidablePredIsFirstColStrictMono (α : Composition n) :
    DecidablePred (IsFirstColStrictMono α) := fun f ↦
  decidable_of_iff
    (∀ p₁ : α.compDiagram, ∀ p₂ : α.compDiagram,
      p₁.val.2 = 0 → p₂.val.2 = 0 → p₁.val.1 < p₂.val.1 → f p₁ < f p₂)
    ⟨fun h i₁ i₂ h₁ h₂ hi ↦ h ⟨(i₁, 0), h₁⟩ ⟨(i₂, 0), h₂⟩ rfl rfl hi,
      fun h ⟨⟨i₁, j₁⟩, h₁⟩ ⟨⟨i₂, j₂⟩, h₂⟩ hj₁ hj₂ hi ↦ by
        subst hj₁; subst hj₂; exact h i₁ i₂ h₁ h₂ hi⟩

/-- Decidability of `Composition.IsStandardImmaculateFilling` for a composition $\alpha$ and
filling $f$. -/
instance instDecidablePredIsStandardImmaculateFilling (α : Composition n) :
    DecidablePred (IsStandardImmaculateFilling α) := fun f ↦
  inferInstanceAs
    (Decidable (Function.Bijective f ∧ IsRowStrictMono α f ∧ IsFirstColStrictMono α f))

end Composition

/-- A standard immaculate tableau $\mathscr{T} \in \mathrm{SIT}(\alpha)$ of composition shape
$\alpha \vDash n$ is a bijective filling of the composition diagram $\mathrm{cd}(\alpha)$ with
$\mathrm{Fin}\, n$ (representing $\{0, \dots, n - 1\}$) whose entries increase strictly from left
to right along each row and from top to bottom down the first column. -/
@[ext]
structure StandardImmaculateTableau (α : Composition n) where
  /-- The underlying filling function $\mathrm{cd}(\alpha) \to \mathrm{Fin}\, n$. -/
  toFun : α.compDiagram → Fin n
  /-- The filling is a bijection between $\mathrm{cd}(\alpha)$ and $\mathrm{Fin}\, n$. -/
  bijective' : Function.Bijective toFun
  /-- Entries in each row increase strictly from left to right. -/
  row_strictMono' : α.IsRowStrictMono toFun
  /-- Entries in the first column increase strictly from top to bottom. -/
  firstCol_strictMono' : α.IsFirstColStrictMono toFun

namespace StandardImmaculateTableau

variable {α : Composition n}

/-- Decidable equality on `StandardImmaculateTableau` for a composition $\alpha$. -/
@[instance_reducible]
def instDecidableEq (α : Composition n) : DecidableEq (StandardImmaculateTableau α) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.toFun = T₂.toFun) StandardImmaculateTableau.ext_iff.symm

attribute [instance] instDecidableEq

/-- Coercion of a standard immaculate tableau to its filling function $\mathrm{cd}(\alpha) \to
\mathrm{Fin}\, n$. -/
instance instFunLike : FunLike (StandardImmaculateTableau α) α.compDiagram (Fin n) where
  coe := toFun
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

/-- Coercing `T` to a function agrees with `StandardImmaculateTableau.toFun`. -/
@[simp, grind =]
theorem toFun_eq_coe (T : StandardImmaculateTableau α) : T.toFun = ⇑T :=
  rfl

/-- Every `StandardImmaculateTableau` satisfies `Composition.IsStandardImmaculateFilling`. -/
theorem isStandardImmaculateFilling (T : StandardImmaculateTableau α) :
    α.IsStandardImmaculateFilling T :=
  ⟨T.bijective', T.row_strictMono', T.firstCol_strictMono'⟩

/-- Equivalence between `StandardImmaculateTableau` of shape $\alpha$ and the subtype of functions
satisfying `Composition.IsStandardImmaculateFilling` on $\alpha$. -/
def subtypeEquiv (α : Composition n) :
    StandardImmaculateTableau α ≃
      {f : α.compDiagram → Fin n // α.IsStandardImmaculateFilling f} where
  toFun T := ⟨T, T.isStandardImmaculateFilling⟩
  invFun f := ⟨f.val, f.property.1, f.property.2.1, f.property.2.2⟩
  left_inv T := by cases T; rfl
  right_inv f := by rcases f with ⟨f, _, _, _⟩; rfl

/-- Forward evaluation of `StandardImmaculateTableau.subtypeEquiv`. -/
@[simp, grind =]
theorem subtypeEquiv_apply (α : Composition n) (T : StandardImmaculateTableau α) :
    subtypeEquiv α T = ⟨T, T.isStandardImmaculateFilling⟩ :=
  rfl

/-- Inverse evaluation of `StandardImmaculateTableau.subtypeEquiv`. -/
@[simp, grind =]
theorem subtypeEquiv_symm_apply (α : Composition n)
    (f : {f : α.compDiagram → Fin n // α.IsStandardImmaculateFilling f})
    (p : α.compDiagram) :
    (subtypeEquiv α).symm f p = f.val p :=
  rfl

/-- Finite type instance on `StandardImmaculateTableau` for a composition $\alpha$. -/
instance instFintype (α : Composition n) : Fintype (StandardImmaculateTableau α) :=
  Fintype.ofEquiv _ (subtypeEquiv α).symm

/-- Bijectivity of a standard immaculate tableau $\mathscr{T} : \mathrm{cd}(\alpha) \to
\mathrm{Fin}\, n$. -/
theorem bijective (T : StandardImmaculateTableau α) : Function.Bijective T :=
  T.bijective'

/-- Injectivity of a standard immaculate tableau $\mathscr{T} : \mathrm{cd}(\alpha) \to
\mathrm{Fin}\, n$. -/
theorem injective (T : StandardImmaculateTableau α) : Function.Injective T :=
  T.bijective.injective

/-- Surjectivity of a standard immaculate tableau $\mathscr{T} : \mathrm{cd}(\alpha) \to
\mathrm{Fin}\, n$. -/
theorem surjective (T : StandardImmaculateTableau α) : Function.Surjective T :=
  T.bijective.surjective

/-- The underlying bijection $\mathrm{cd}(\alpha) \simeq \mathrm{Fin}\, n$ of a standard
immaculate tableau $\mathscr{T}$. -/
noncomputable def toEquiv (T : StandardImmaculateTableau α) : α.compDiagram ≃ Fin n :=
  Equiv.ofBijective T T.bijective

/-- Definitional unfolding of `StandardImmaculateTableau.toEquiv`. -/
theorem toEquiv_def (T : StandardImmaculateTableau α) :
    T.toEquiv = Equiv.ofBijective T T.bijective :=
  rfl

/-- Evaluating `StandardImmaculateTableau.toEquiv` on $\mathscr{T}$ at $p \in \mathrm{cd}(\alpha)$
agrees with $\mathscr{T}(p)$. -/
@[simp, grind =]
theorem toEquiv_apply (T : StandardImmaculateTableau α) (p : α.compDiagram) :
    T.toEquiv p = T p :=
  rfl

/-- Applying the inverse `Equiv.symm` of `StandardImmaculateTableau.toEquiv` on $\mathscr{T}$ to
$\mathscr{T}(p)$ recovers $p \in \mathrm{cd}(\alpha)$. -/
@[simp, grind =]
theorem toEquiv_symm_apply (T : StandardImmaculateTableau α) (p : α.compDiagram) :
    T.toEquiv.symm (T p) = p :=
  T.toEquiv.symm_apply_apply p

/-- Applying $\mathscr{T}$ to `T.toEquiv.symm k` recovers $k \in \mathrm{Fin}\, n$. -/
@[simp, grind =]
theorem apply_toEquiv_symm (T : StandardImmaculateTableau α) (k : Fin n) :
    T (T.toEquiv.symm k) = k :=
  T.toEquiv.apply_symm_apply k

/-- The entry $\mathscr{T}_{i, j} \in \mathrm{Fin}\, n$ at row $i$ and column $j$ of a standard
immaculate tableau $\mathscr{T} \in \mathrm{SIT}(\alpha)$. -/
def entry (T : StandardImmaculateTableau α) (i j : ℕ) (h : (i, j) ∈ α.compDiagram) : Fin n :=
  T ⟨(i, j), h⟩

/-- Evaluating `StandardImmaculateTableau.entry` at $(i, j)$ returns `T ⟨(i, j), h⟩`. -/
@[simp, grind =]
theorem entry_apply (T : StandardImmaculateTableau α) (i j : ℕ) (h : (i, j) ∈ α.compDiagram) :
    T.entry i j h = T ⟨(i, j), h⟩ :=
  rfl

/-- Entries of $\mathscr{T}$ increase strictly from left to right along each row. -/
theorem row_strictMono (T : StandardImmaculateTableau α) {i j₁ j₂ : ℕ}
    (h₁ : (i, j₁) ∈ α.compDiagram) (h₂ : (i, j₂) ∈ α.compDiagram) (hj : j₁ < j₂) :
    T.entry i j₁ h₁ < T.entry i j₂ h₂ :=
  T.row_strictMono' i j₁ j₂ h₁ h₂ hj

/-- Entries of $\mathscr{T}$ increase weakly from left to right along each row. -/
theorem row_mono (T : StandardImmaculateTableau α) {i j₁ j₂ : ℕ}
    (h₁ : (i, j₁) ∈ α.compDiagram) (h₂ : (i, j₂) ∈ α.compDiagram) (hj : j₁ ≤ j₂) :
    T.entry i j₁ h₁ ≤ T.entry i j₂ h₂ := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rfl
  · exact (T.row_strictMono h₁ h₂ hlt).le

/-- Entries of $\mathscr{T}$ increase strictly from top to bottom down the first column. -/
theorem firstCol_strictMono (T : StandardImmaculateTableau α) {i₁ i₂ : ℕ}
    (h₁ : (i₁, 0) ∈ α.compDiagram) (h₂ : (i₂, 0) ∈ α.compDiagram) (hi : i₁ < i₂) :
    T.entry i₁ 0 h₁ < T.entry i₂ 0 h₂ :=
  T.firstCol_strictMono' i₁ i₂ h₁ h₂ hi

/-- Entries of $\mathscr{T}$ increase weakly from top to bottom down the first column. -/
theorem firstCol_mono (T : StandardImmaculateTableau α) {i₁ i₂ : ℕ}
    (h₁ : (i₁, 0) ∈ α.compDiagram) (h₂ : (i₂, 0) ∈ α.compDiagram) (hi : i₁ ≤ i₂) :
    T.entry i₁ 0 h₁ ≤ T.entry i₂ 0 h₂ := by
  rcases eq_or_lt_of_le hi with rfl | hlt
  · rfl
  · exact (T.firstCol_strictMono h₁ h₂ hlt).le

/-- Every entry $\mathscr{T}_{i, j}$ in row $i$ is bounded below by the first-column entry
$\mathscr{T}_{i, 0}$ of the same row. -/
theorem firstCol_le_entry (T : StandardImmaculateTableau α) {i j : ℕ}
    (h : (i, j) ∈ α.compDiagram) :
    T.entry i 0 (α.firstCol_mem_of_mem_compDiagram h) ≤ T.entry i j h :=
  T.row_mono (α.firstCol_mem_of_mem_compDiagram h) h (Nat.zero_le j)

/-- Every entry $\mathscr{T}_{i, j}$ of a standard immaculate tableau is bounded below by the
top-left corner entry $\mathscr{T}_{0, 0}$. -/
theorem topLeft_le_entry (T : StandardImmaculateTableau α) {i j : ℕ}
    (h0 : (0, 0) ∈ α.compDiagram) (h : (i, j) ∈ α.compDiagram) :
    T.entry 0 0 h0 ≤ T.entry i j h :=
  (T.firstCol_mono h0 (α.firstCol_mem_of_mem_compDiagram h) (Nat.zero_le i)).trans
    (T.firstCol_le_entry h)

/-- When $(0, 0) \in \mathrm{cd}(\alpha)$, the top-left corner box $\langle(0, 0), h_0\rangle$ of
any standard immaculate tableau $\mathscr{T} \in \mathrm{SIT}(\alpha)$ has value $0$. -/
@[simp, grind =]
theorem apply_zero_zero (T : StandardImmaculateTableau α) (h0 : (0, 0) ∈ α.compDiagram) :
    (T ⟨(0, 0), h0⟩ : ℕ) = 0 := by
  have hn : 0 < n := by
    have hlen : 0 < α.length := ((α.mem_compDiagram_iff (0, 0)).mp h0).1
    exact α.length_pos_iff.mp hlen
  obtain ⟨⟨⟨i, j⟩, hp⟩, hmin⟩ := T.surjective ⟨0, hn⟩
  have hle : T.entry 0 0 h0 ≤ T ⟨(i, j), hp⟩ := T.topLeft_le_entry h0 hp
  rw [hmin] at hle
  exact Nat.eq_zero_of_le_zero (Fin.le_iff_val_le_val.mp hle)

/-- `Composition.sourceEquiv` is row-strictly increasing. -/
theorem isRowStrictMono_sourceEquiv (α : Composition n) :
    α.IsRowStrictMono α.sourceEquiv := fun _ _ _ _ _ hj ↦
  (α.sourceEquiv_lt_sourceEquiv_iff _ _).mpr (Or.inr ⟨rfl, hj⟩)

/-- `Composition.sourceEquiv` is first-column-strictly increasing. -/
theorem isFirstColStrictMono_sourceEquiv (α : Composition n) :
    α.IsFirstColStrictMono α.sourceEquiv := fun _ _ _ _ hi ↦
  (α.sourceEquiv_lt_sourceEquiv_iff _ _).mpr (Or.inl hi)

/-- The source filling `Composition.sourceEquiv` on $\alpha$ is a standard immaculate filling. -/
theorem isStandardImmaculateFilling_sourceEquiv (α : Composition n) :
    α.IsStandardImmaculateFilling α.sourceEquiv :=
  ⟨α.sourceEquiv.bijective, isRowStrictMono_sourceEquiv α, isFirstColStrictMono_sourceEquiv α⟩

/-- The source tableau $\mathscr{T}_\alpha \in \mathrm{SIT}(\alpha)$, obtained by filling
$\mathrm{cd}(\alpha)$ with $0, 1, \dots, n - 1$ from left to right and from top to bottom. -/
noncomputable def source (α : Composition n) : StandardImmaculateTableau α where
  toFun := α.sourceEquiv
  bijective' := α.sourceEquiv.bijective
  row_strictMono' := isRowStrictMono_sourceEquiv α
  firstCol_strictMono' := isFirstColStrictMono_sourceEquiv α

/-- Definitional unfolding of `StandardImmaculateTableau.source`. -/
theorem source_def (α : Composition n) :
    (source α : α.compDiagram → Fin n) = α.sourceEquiv :=
  rfl

/-- The type `StandardImmaculateTableau` of shape $\alpha$ is inhabited, witnessed by the source
tableau $\mathscr{T}_\alpha$ (`StandardImmaculateTableau.source`). -/
noncomputable instance instInhabited (α : Composition n) :
    Inhabited (StandardImmaculateTableau α) :=
  ⟨source α⟩

/-- Every composition $\alpha \vDash n$ admits at least one standard immaculate tableau
($|\mathrm{SIT}(\alpha)| \ge 1$). -/
theorem card_pos (α : Composition n) : 0 < Fintype.card (StandardImmaculateTableau α) :=
  Fintype.card_pos

/-- Evaluating `StandardImmaculateTableau.source` at $p \in \mathrm{cd}(\alpha)$ agrees with
`Composition.sourceEquiv`. -/
@[simp, grind =]
theorem source_apply (α : Composition n) (p : α.compDiagram) :
    source α p = α.sourceEquiv p :=
  rfl

/-- The bijection `StandardImmaculateTableau.toEquiv` of `StandardImmaculateTableau.source` is
`Composition.sourceEquiv`. -/
@[simp, grind =]
theorem source_toEquiv (α : Composition n) :
    (source α).toEquiv = α.sourceEquiv := by
  ext p
  rfl

/-- The reading permutation $d(\mathscr{T}) \in \mathfrak{S}_n$ sending the source entry
$\mathscr{T}_\alpha(p)$ at each box $p \in \mathrm{cd}(\alpha)$ to $\mathscr{T}(p)$. -/
noncomputable def permToSource (T : StandardImmaculateTableau α) : Equiv.Perm (Fin n) :=
  α.sourceEquiv.symm.trans T.toEquiv

/-- Definitional unfolding of `StandardImmaculateTableau.permToSource`. -/
theorem permToSource_def (T : StandardImmaculateTableau α) :
    T.permToSource = α.sourceEquiv.symm.trans T.toEquiv :=
  rfl

/-- The reading permutation of the source tableau $\mathscr{T}_\alpha$ is the identity
permutation. -/
@[simp, grind =]
theorem permToSource_source (α : Composition n) : (source α).permToSource = 1 := by
  ext k
  simp [permToSource]

/-- Evaluating `StandardImmaculateTableau.permToSource` at `α.sourceEquiv p` returns `T p`. -/
@[simp, grind =]
theorem permToSource_apply_sourceEquiv (T : StandardImmaculateTableau α) (p : α.compDiagram) :
    T.permToSource (α.sourceEquiv p) = T p := by
  simp [permToSource]

/-- Applying the inverse of `StandardImmaculateTableau.permToSource` to `T p` recovers
`α.sourceEquiv p`. -/
@[simp, grind =]
theorem permToSource_symm_apply (T : StandardImmaculateTableau α) (p : α.compDiagram) :
    T.permToSource.symm (T p) = α.sourceEquiv p := by
  simp [permToSource]

/-- Two standard immaculate tableaux with the same `StandardImmaculateTableau.permToSource` are
equal. -/
theorem permToSource_injective : Function.Injective (permToSource (α := α)) := by
  intro T₁ T₂ h
  ext p
  simpa [permToSource] using congrArg Fin.val (Equiv.congr_fun h (α.sourceEquiv p))

/-- The number of standard immaculate tableaux of shape $\alpha \vDash n$ is at most $n!$. -/
theorem card_le_factorial (α : Composition n) :
    Fintype.card (StandardImmaculateTableau α) ≤ Nat.factorial n := by
  calc
    Fintype.card (StandardImmaculateTableau α) ≤ Fintype.card (Equiv.Perm (Fin n)) :=
      Fintype.card_le_of_injective permToSource permToSource_injective
    _ = Nat.factorial n := by rw [Fintype.card_perm, Fintype.card_fin]

/-- Explicit `[Nontrivial]` witness for `StandardImmaculateTableau`: on the composition
$\alpha = (2, 1) \vDash 3$, swapping labels $1$ and $2$ of the source tableau yields a second
distinct standard immaculate tableau. -/
theorem exists_nontrivial :
    ∃ α : Composition 3, Nontrivial (StandardImmaculateTableau α) := by
  let α : Composition 3 := ⟨[2, 1], by decide, rfl⟩
  let swap12 : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) (2 : Fin 3)
  let f : α.compDiagram → Fin 3 := fun p ↦ swap12 (α.sourceEquiv p)
  have hsize1 : α.sizeUpTo 1 = 2 := by
    simpa [α] using α.sizeUpTo_succ (show 0 < α.length by decide)
  have hrow : α.IsRowStrictMono f := by
    intro i j₁ j₂ h₁ h₂ hj
    have hi : i < 2 := ((α.mem_compDiagram_iff (i, j₁)).mp h₁).1
    have hj₂ : j₂ < ([2, 1] : List ℕ).getD i 0 := ((α.mem_compDiagram_iff (i, j₂)).mp h₂).2
    have hi0 : i = 0 := by
      rcases i with _ | ⟨_ | i⟩
      · rfl
      · simp at hj₂; omega
      · omega
    subst hi0
    simp at hj₂
    have hj01 : j₁ = 0 ∧ j₂ = 1 := by omega
    rcases hj01 with ⟨rfl, rfl⟩
    have hs1 : α.sourceEquiv ⟨(0, 0), h₁⟩ = 0 := by ext; simp [α]
    have hs2 : α.sourceEquiv ⟨(0, 1), h₂⟩ = 1 := by ext; simp [α]
    change swap12 (α.sourceEquiv ⟨(0, 0), h₁⟩) < swap12 (α.sourceEquiv ⟨(0, 1), h₂⟩)
    rw [hs1, hs2]
    decide
  have hcol : α.IsFirstColStrictMono f := by
    intro i₁ i₂ h₁ h₂ hi
    have hi₂ : i₂ < 2 := ((α.mem_compDiagram_iff (i₂, 0)).mp h₂).1
    have hi01 : i₁ = 0 ∧ i₂ = 1 := by omega
    rcases hi01 with ⟨rfl, rfl⟩
    have hs1 : α.sourceEquiv ⟨(0, 0), h₁⟩ = 0 := by ext; simp [α]
    have hs2 : α.sourceEquiv ⟨(1, 0), h₂⟩ = 2 := by
      ext
      simp [hsize1]
    change swap12 (α.sourceEquiv ⟨(0, 0), h₁⟩) < swap12 (α.sourceEquiv ⟨(1, 0), h₂⟩)
    rw [hs1, hs2]
    decide
  let T' : StandardImmaculateTableau α :=
    ⟨f, swap12.bijective.comp α.sourceEquiv.bijective, hrow, hcol⟩
  refine ⟨α, ⟨source α, T', fun h ↦ ?_⟩⟩
  have hp : ((0, 1) : ℕ × ℕ) ∈ α.compDiagram := by decide
  have heq : source α ⟨(0, 1), hp⟩ = T' ⟨(0, 1), hp⟩ := congr_fun (congr_arg DFunLike.coe h) _
  have hs : α.sourceEquiv ⟨(0, 1), hp⟩ = 1 := by ext; simp [α]
  change α.sourceEquiv ⟨(0, 1), hp⟩ = swap12 (α.sourceEquiv ⟨(0, 1), hp⟩) at heq
  rw [hs] at heq
  exact absurd heq (by decide)

end StandardImmaculateTableau

namespace Composition

/-- Nontrivial positive witness for `Composition.IsRowStrictMono` on $\alpha = (2, 1) \vDash 3$,
where $\mathrm{Fin}\, 3$ is `[Nontrivial]` and both row $0$ and column $0$ have length $2$. -/
theorem exists_isRowStrictMono :
    ∃ (α : Composition 3) (f : α.compDiagram → Fin 3),
      Nontrivial (Fin 3) ∧ α.IsRowStrictMono f :=
  ⟨⟨[2, 1], by decide, rfl⟩, (⟨[2, 1], by decide, rfl⟩ : Composition 3).sourceEquiv,
    inferInstance, StandardImmaculateTableau.isRowStrictMono_sourceEquiv _⟩

/-- Nontrivial negative witness for `Composition.IsRowStrictMono` on $\alpha = (2, 1) \vDash 3$. -/
theorem exists_not_isRowStrictMono :
    ∃ (α : Composition 3) (f : α.compDiagram → Fin 3),
      Nontrivial (Fin 3) ∧ Function.Bijective f ∧ ¬ α.IsRowStrictMono f := by
  let α : Composition 3 := ⟨[2, 1], by decide, rfl⟩
  refine ⟨α, fun p ↦ Fin.revPerm (α.sourceEquiv p), inferInstance,
    Fin.revPerm.bijective.comp α.sourceEquiv.bijective, fun h ↦ ?_⟩
  have hlt := h 0 0 1 (by decide) (by decide) (by decide)
  dsimp only at hlt
  rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
    α.sourceEquiv_lt_sourceEquiv_iff] at hlt
  simp at hlt

/-- Nontrivial positive witness for `Composition.IsFirstColStrictMono` on
$\alpha = (2, 1) \vDash 3$. -/
theorem exists_isFirstColStrictMono :
    ∃ (α : Composition 3) (f : α.compDiagram → Fin 3),
      Nontrivial (Fin 3) ∧ α.IsFirstColStrictMono f :=
  ⟨⟨[2, 1], by decide, rfl⟩, (⟨[2, 1], by decide, rfl⟩ : Composition 3).sourceEquiv,
    inferInstance, StandardImmaculateTableau.isFirstColStrictMono_sourceEquiv _⟩

/-- Nontrivial negative witness for `Composition.IsFirstColStrictMono` on
$\alpha = (2, 1) \vDash 3$. -/
theorem exists_not_isFirstColStrictMono :
    ∃ (α : Composition 3) (f : α.compDiagram → Fin 3),
      Nontrivial (Fin 3) ∧ Function.Bijective f ∧ ¬ α.IsFirstColStrictMono f := by
  let α : Composition 3 := ⟨[2, 1], by decide, rfl⟩
  refine ⟨α, fun p ↦ Fin.revPerm (α.sourceEquiv p), inferInstance,
    Fin.revPerm.bijective.comp α.sourceEquiv.bijective, fun h ↦ ?_⟩
  have hlt := h 0 1 (by decide) (by decide) (by decide)
  dsimp only at hlt
  rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_lt_rev,
    α.sourceEquiv_lt_sourceEquiv_iff] at hlt
  simp at hlt

/-- Nontrivial positive witness for `Composition.IsStandardImmaculateFilling` on
$\alpha = (2, 1) \vDash 3$. -/
theorem exists_isStandardImmaculateFilling :
    ∃ (α : Composition 3) (f : α.compDiagram → Fin 3),
      Nontrivial (Fin 3) ∧ α.IsStandardImmaculateFilling f :=
  ⟨⟨[2, 1], by decide, rfl⟩, (⟨[2, 1], by decide, rfl⟩ : Composition 3).sourceEquiv,
    inferInstance, StandardImmaculateTableau.isStandardImmaculateFilling_sourceEquiv _⟩

/-- Nontrivial negative witness for `Composition.IsStandardImmaculateFilling` on
$\alpha = (2, 1) \vDash 3$. -/
theorem exists_not_isStandardImmaculateFilling :
    ∃ (α : Composition 3) (f : α.compDiagram → Fin 3),
      Nontrivial (Fin 3) ∧ Function.Bijective f ∧ ¬ α.IsStandardImmaculateFilling f := by
  obtain ⟨α, f, hnt, hbij, hnot⟩ := exists_not_isRowStrictMono
  exact ⟨α, f, hnt, hbij, fun h ↦ hnot h.2.1⟩

end Composition

end StandardImmaculateTableaux
