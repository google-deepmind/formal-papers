module

public import PaperLib.Combinatorics.NoncommSymmetricFunction.Duality
public import PaperLib.Combinatorics.Young.ImmaculateTableau

/-!
# Semistandard Immaculate Tableaux, Immaculate Kostka Numbers, and Right Pieri Rule

This module develops semistandard immaculate tableaux, immaculate Kostka numbers $K_{\alpha,\beta}$,
the right Pieri rule for immaculate noncommutative symmetric functions, and the monomial expansion
of the dual immaculate quasisymmetric basis, following Berg, Bergeron, Saliola, Serrano, and
Zabrocki, *A lift of the Schur and Hall–Littlewood bases to non-commutative symmetric functions*,
Canadian Journal of Mathematics 66 (2014), 525–565, under standard Lean axioms.

## Main declarations

- `NSym.immaculateDiagram`, `NSym.mem_immaculateDiagram_iff`, `NSym.card_immaculateDiagram`,
  `NSym.immaculateDiagram_injective`, `NSym.immaculateDiagram_eq_compDiagram`,
  `NSym.compOfComposition`: composition diagrams and bridge to `Composition.compDiagram`.
- `NSym.ImmaculateTableau`, `NSym.ofStandardImmaculateTableau`,
  `NSym.ofStandardImmaculateTableau_injective`, `NSym.topLeft_le_apply`,
  `NSym.topLeft_lt_of_row_pos`, `NSym.consEquiv`, `NSym.mapTableauStrictMono`: semistandard
  immaculate tableaux and structural equivalences.
- `NSym.tableauWeight`, `NSym.sum_tableauWeight`, `NSym.HasContent`, `NSym.immaculateKostka`,
  `NSym.immaculateKostka_eq_zero_of_weight_ne`, `NSym.immaculateKostka_eq_zero_of_lt_lex`,
  `NSym.immaculateKostka_self`: tableau weights, contents, and immaculate Kostka unitriangularity.
- `NSym.bernsteinOp_mul_HGen`, `NSym.bernsteinOp_mul_HGen_eq_sum`, `NSym.pieriShapes`,
  `NSym.immaculateComp_mul_HBasis_singleton`, `NSym.immaculateKostka_append_singleton`,
  `NSym.HBasis_eq_sum_immaculateKostka_immaculateComp`,
  `NSym.coeffM_dualImmaculate_eq_immaculateKostka`,
  `NSym.dualImmaculate_eq_sum_immaculateKostka_monomialQSym`: right Pieri rule and dual immaculate
  monomial expansion.

## References

* Darij Grinberg, *Dual immaculate creation operators and a dendriform algebra structure on the
  quasisymmetric functions*, arXiv:1410.0079 (2014) (source licensed under CC0 1.0).
-/

public section

namespace NSym

open Finset

private def mkPNat (n : ℕ) (h : 0 < n) : ℕ+ := ⟨n, h⟩

@[simp] private lemma mkPNat_val (n : ℕ) (h : 0 < n) : (mkPNat n h).val = n := rfl

/-! ### Composition Diagrams and Bridge to `Composition.compDiagram` -/

/-- The 0-indexed composition diagram of $\alpha$, consisting of cells $(i, j)$ with
$i < \ell(\alpha)$ and $j < \alpha_i$. -/
def immaculateDiagram (α : List ℕ+) : Finset (ℕ × ℕ) :=
  (Finset.univ : Finset (Fin α.length)).biUnion fun i ↦
    (Finset.range (α.get i).val).image (i.val, ·)

/-- Definitional expansion of `NSym.immaculateDiagram`. -/
theorem immaculateDiagram_def (α : List ℕ+) :
    immaculateDiagram α = (Finset.univ : Finset (Fin α.length)).biUnion fun i ↦
      (Finset.range (α.get i).val).image (i.val, ·) := by rfl

@[simp, grind =] theorem mem_immaculateDiagram_iff {α : List ℕ+} {p : ℕ × ℕ} :
    p ∈ immaculateDiagram α ↔ ∃ hi : p.1 < α.length, p.2 < (α.get ⟨p.1, hi⟩).val := by
  rcases p with ⟨r, c⟩
  simp only [immaculateDiagram, mem_biUnion, mem_univ, true_and, mem_image, mem_range,
    Prod.mk.injEq]
  exact ⟨fun ⟨⟨i, hi⟩, j, hj, hr, hc⟩ ↦ hr ▸ hc ▸ ⟨hi, hj⟩,
    fun ⟨hr, hc⟩ ↦ ⟨⟨r, hr⟩, c, hc, rfl, rfl⟩⟩

@[simp] theorem immaculateDiagram_nil : immaculateDiagram [] = ∅ := by ext p; simp

/-- Every row $i < \ell(\alpha)$ of `immaculateDiagram α` contains $(i, 0)$. -/
theorem firstCol_mem_immaculateDiagram {α : List ℕ+} {i : ℕ} (hi : i < α.length) :
    (i, 0) ∈ immaculateDiagram α := mem_immaculateDiagram_iff.mpr ⟨hi, (α.get ⟨i, hi⟩).pos⟩

private lemma sum_fin_get_val (α : List ℕ+) :
    (∑ i : Fin α.length, (α.get i).val) = compWeight α := by simp [compWeight_def]

@[simp] theorem card_immaculateDiagram (α : List ℕ+) :
    (immaculateDiagram α).card = compWeight α := by
  rw [immaculateDiagram_def, Finset.card_biUnion]
  · refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_fin_get_val α)
    have hinj : Function.Injective fun j : ℕ ↦ (i.val, j) := fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  · intro i₁ _ i₂ _ hne; refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
    exact hne (Fin.ext (Prod.mk.injEq .. ▸ heq).1.symm)

/-- A strong composition is uniquely determined by its `immaculateDiagram`. -/
theorem immaculateDiagram_injective : Function.Injective immaculateDiagram := by
  intro α β h
  have hrow (i : ℕ) : i < α.length ↔ i < β.length := by
    have hm : (i, 0) ∈ immaculateDiagram α ↔ (i, 0) ∈ immaculateDiagram β := by rw [h]
    simp only [mem_immaculateDiagram_iff] at hm
    exact ⟨fun hi ↦ (hm.mp ⟨hi, (α.get ⟨i, hi⟩).pos⟩).1,
      fun hi ↦ (hm.mpr ⟨hi, (β.get ⟨i, hi⟩).pos⟩).1⟩
  have hlen : α.length = β.length := le_antisymm
    (not_lt.mp fun hlt ↦ ((hrow β.length).mp hlt).false)
    (not_lt.mp fun hlt ↦ ((hrow α.length).mpr hlt).false)
  refine List.ext_get hlen fun i hi₁ hi₂ ↦ PNat.eq ?_
  have hcol (j : ℕ) : j < (α.get ⟨i, hi₁⟩).val ↔ j < (β.get ⟨i, hi₂⟩).val := by
    have hm : (i, j) ∈ immaculateDiagram α ↔ (i, j) ∈ immaculateDiagram β := by rw [h]
    simp only [mem_immaculateDiagram_iff] at hm
    exact ⟨fun hj ↦ (hm.mp ⟨hi₁, hj⟩).2, fun hj ↦ (hm.mpr ⟨hi₂, hj⟩).2⟩
  exact le_antisymm (not_lt.mp fun hlt ↦ ((hcol _).mp hlt).false)
    (not_lt.mp fun hlt ↦ ((hcol _).mpr hlt).false)

/-- Explicit bridge from `NSym.immaculateDiagram` to `Composition.compDiagram`. -/
theorem immaculateDiagram_eq_compDiagram {n : ℕ} {α : List ℕ+} {c : Composition n}
    (h : α.map PNat.val = c.blocks) : immaculateDiagram α = c.compDiagram := by
  have hlen : α.length = c.length := by rw [← c.blocks_length, ← h, List.length_map]
  ext p; rw [mem_immaculateDiagram_iff, c.mem_compDiagram_iff]
  refine ⟨fun ⟨hi, hj⟩ ↦ ⟨hlen ▸ hi, ?_⟩, fun ⟨hi, hj⟩ ↦ ⟨hlen.symm ▸ hi, ?_⟩⟩
  · rw [← h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]; exact hj
  · have hi' : p.1 < α.length := hlen.symm ▸ hi
    rwa [← h, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi'] at hj

/-- Canonical conversion of `c : Composition n` into a strong composition in `List ℕ+`. -/
def compOfComposition {n : ℕ} (c : Composition n) : List ℕ+ :=
  List.ofFn fun i : Fin c.length ↦ ⟨c.blocksFun i, c.one_le_blocksFun i⟩

/-- Definitional expansion of `NSym.compOfComposition`. -/
theorem compOfComposition_def {n : ℕ} (c : Composition n) :
    compOfComposition c =
      List.ofFn fun i : Fin c.length ↦ ⟨c.blocksFun i, c.one_le_blocksFun i⟩ := by rfl

@[simp] theorem map_val_compOfComposition {n : ℕ} (c : Composition n) :
    (compOfComposition c).map PNat.val = c.blocks := List.map_ofFn.trans c.ofFn_blocksFun

/-! ### Semistandard Immaculate Tableaux -/

/-- A semistandard immaculate tableau of strong composition shape $\alpha$: a filling of
`immaculateDiagram α` by $\mathbb{N}_+$ increasing strictly down column `0` and weakly along each
row. -/
@[ext] structure ImmaculateTableau (α : List ℕ+) where
  /-- Cell filling of `immaculateDiagram α` with positive integers. -/
  toFun : immaculateDiagram α → ℕ+
  /-- Entries strictly increase down column `0`. -/
  firstCol_strictMono' : ∀ ⦃i₁ i₂ : ℕ⦄ (h₁ : (i₁, 0) ∈ immaculateDiagram α)
    (h₂ : (i₂, 0) ∈ immaculateDiagram α), i₁ < i₂ → toFun ⟨(i₁, 0), h₁⟩ < toFun ⟨(i₂, 0), h₂⟩
  /-- Entries weakly increase from left to right along each row. -/
  row_mono' : ∀ ⦃i j₁ j₂ : ℕ⦄ (h₁ : (i, j₁) ∈ immaculateDiagram α)
    (h₂ : (i, j₂) ∈ immaculateDiagram α), j₁ ≤ j₂ → toFun ⟨(i, j₁), h₁⟩ ≤ toFun ⟨(i, j₂), h₂⟩

namespace ImmaculateTableau

/-- Decidable equality on `NSym.ImmaculateTableau`. -/
@[instance_reducible] def instDecidableEq (α : List ℕ+) : DecidableEq (ImmaculateTableau α) :=
  fun T₁ T₂ ↦ decidable_of_iff (T₁.toFun = T₂.toFun) ImmaculateTableau.ext_iff.symm

attribute [instance] instDecidableEq

/-- Coercion of an `ImmaculateTableau` to its cell-filling function. -/
instance instFunLike (α : List ℕ+) : FunLike (ImmaculateTableau α) (immaculateDiagram α) ℕ+ where
  coe := toFun
  coe_injective T₁ T₂ h := by cases T₁; cases T₂; congr

@[simp, grind =] theorem toFun_eq_coe {α : List ℕ+} (T : ImmaculateTableau α) : T.toFun = ⇑T := by
  rfl

@[simp] theorem coe_mk {α : List ℕ+} (f : immaculateDiagram α → ℕ+) (hc hr)
    (p : immaculateDiagram α) : (⟨f, hc, hr⟩ : ImmaculateTableau α) p = f p := by rfl

/-- Entries strictly increase down column `0` of an `ImmaculateTableau`. -/
theorem firstCol_strictMono {α : List ℕ+} (T : ImmaculateTableau α) {i₁ i₂ : ℕ}
    (h₁ : (i₁, 0) ∈ immaculateDiagram α) (h₂ : (i₂, 0) ∈ immaculateDiagram α) (hi : i₁ < i₂) :
    T ⟨(i₁, 0), h₁⟩ < T ⟨(i₂, 0), h₂⟩ := T.firstCol_strictMono' h₁ h₂ hi

/-- Entries weakly increase down column `0` of an `ImmaculateTableau`. -/
theorem firstCol_mono {α : List ℕ+} (T : ImmaculateTableau α) {i₁ i₂ : ℕ}
    (h₁ : (i₁, 0) ∈ immaculateDiagram α) (h₂ : (i₂, 0) ∈ immaculateDiagram α) (hi : i₁ ≤ i₂) :
    T ⟨(i₁, 0), h₁⟩ ≤ T ⟨(i₂, 0), h₂⟩ :=
  (lt_or_eq_of_le hi).elim (fun hlt ↦ (T.firstCol_strictMono h₁ h₂ hlt).le)
    (fun heq ↦ by subst heq; rfl)

/-- Entries weakly increase along each row of an `ImmaculateTableau`. -/
theorem row_mono {α : List ℕ+} (T : ImmaculateTableau α) {i j₁ j₂ : ℕ}
    (h₁ : (i, j₁) ∈ immaculateDiagram α) (h₂ : (i, j₂) ∈ immaculateDiagram α) (hj : j₁ ≤ j₂) :
    T ⟨(i, j₁), h₁⟩ ≤ T ⟨(i, j₂), h₂⟩ := T.row_mono' h₁ h₂ hj

/-- Unique empty `ImmaculateTableau` of empty composition shape `[]`. -/
instance instUniqueNil : Unique (ImmaculateTableau []) where
  default := ⟨fun p ↦ absurd p.property (by simp), fun _ _ h₁ _ _ ↦ absurd h₁ (by simp),
    fun _ _ _ h₁ _ _ ↦ absurd h₁ (by simp)⟩
  uniq _ := by ext p; exact absurd p.property (by simp)

end ImmaculateTableau

/-- Canonical embedding of `StandardImmaculateTableau c` into `ImmaculateTableau α` via
$k \mapsto k + 1 \in \mathbb{N}_+$ whenever $\alpha$ has block sizes `c.blocks`. -/
def ofStandardImmaculateTableau {n : ℕ} {α : List ℕ+} {c : Composition n}
    (h : α.map PNat.val = c.blocks) (T : StandardImmaculateTableau c) : ImmaculateTableau α where
  toFun p := ⟨(T ⟨p.val, immaculateDiagram_eq_compDiagram h ▸ p.property⟩).val + 1, Nat.succ_pos _⟩
  firstCol_strictMono' _ _ h₁ h₂ hi := by
    have hlt := T.firstCol_strictMono (immaculateDiagram_eq_compDiagram h ▸ h₁)
      (immaculateDiagram_eq_compDiagram h ▸ h₂) hi
    rw [T.entry_apply, T.entry_apply] at hlt; exact Nat.add_lt_add_right hlt 1
  row_mono' _ _ _ h₁ h₂ hj := by
    have hle := T.row_mono (immaculateDiagram_eq_compDiagram h ▸ h₁)
      (immaculateDiagram_eq_compDiagram h ▸ h₂) hj
    rw [T.entry_apply, T.entry_apply] at hle; exact Nat.add_le_add_right hle 1

@[simp] theorem ofStandardImmaculateTableau_apply_val {n : ℕ} {α : List ℕ+} {c : Composition n}
    (h : α.map PNat.val = c.blocks) (T : StandardImmaculateTableau c) (p : immaculateDiagram α) :
    (ofStandardImmaculateTableau h T p).val =
      (T ⟨p.val, immaculateDiagram_eq_compDiagram h ▸ p.property⟩).val + 1 := by rfl

/-- Sending a `StandardImmaculateTableau` to an `ImmaculateTableau` via $k \mapsto k + 1$ is
injective. -/
theorem ofStandardImmaculateTableau_injective {n : ℕ} {α : List ℕ+} {c : Composition n}
    (h : α.map PNat.val = c.blocks) : Function.Injective (ofStandardImmaculateTableau h) := by
  intro T₁ T₂ heq; refine DFunLike.ext T₁ T₂ fun q ↦ Fin.ext ?_
  have hp : q.val ∈ immaculateDiagram α := (immaculateDiagram_eq_compDiagram h).symm ▸ q.property
  have hval := congrArg PNat.val (DFunLike.congr_fun heq ⟨q.val, hp⟩)
  simpa only [ofStandardImmaculateTableau_apply_val, Nat.add_right_cancel_iff] using hval

/-- In any `ImmaculateTableau`, the top-left entry at $(0, 0)$ is at most every entry. -/
theorem topLeft_le_apply {α : List ℕ+} (T : ImmaculateTableau α)
    (h0 : (0, 0) ∈ immaculateDiagram α) (c : immaculateDiagram α) : T ⟨(0, 0), h0⟩ ≤ T c := by
  rcases c with ⟨⟨i, j⟩, hc⟩
  have hi0 := firstCol_mem_immaculateDiagram (mem_immaculateDiagram_iff.mp hc).1
  exact (T.firstCol_mono h0 hi0 (Nat.zero_le i)).trans (T.row_mono hi0 hc (Nat.zero_le j))

/-- In any `ImmaculateTableau`, the top-left entry at $(0, 0)$ is strictly less than every entry
in any row $i > 0$. -/
theorem topLeft_lt_of_row_pos {α : List ℕ+} (T : ImmaculateTableau α)
    (h0 : (0, 0) ∈ immaculateDiagram α) {c : immaculateDiagram α} (hc : 0 < c.val.1) :
    T ⟨(0, 0), h0⟩ < T c := by
  rcases c with ⟨⟨i, j⟩, hmem⟩
  have hi0 := firstCol_mem_immaculateDiagram (mem_immaculateDiagram_iff.mp hmem).1
  exact (T.firstCol_strictMono h0 hi0 hc).trans_le (T.row_mono hi0 hmem (Nat.zero_le j))

private lemma zero_mem_cons (a : ℕ+) (α : List ℕ+) {j : ℕ} (hj : j < a.val) :
    (0, j) ∈ immaculateDiagram (a :: α) := mem_immaculateDiagram_iff.mpr ⟨Nat.zero_lt_succ _, hj⟩

private lemma succ_mem_cons (a : ℕ+) {α : List ℕ+} {i j : ℕ} (h : (i, j) ∈ immaculateDiagram α) :
    (i + 1, j) ∈ immaculateDiagram (a :: α) :=
  let ⟨hi, hj⟩ := mem_immaculateDiagram_iff.mp h
  mem_immaculateDiagram_iff.mpr ⟨Nat.succ_lt_succ hi, hj⟩

private lemma mem_of_succ_mem_cons {a : ℕ+} {α : List ℕ+} {i j : ℕ}
    (h : (i + 1, j) ∈ immaculateDiagram (a :: α)) : (i, j) ∈ immaculateDiagram α :=
  let ⟨hi, hj⟩ := mem_immaculateDiagram_iff.mp h
  mem_immaculateDiagram_iff.mpr ⟨Nat.lt_of_succ_lt_succ hi, hj⟩

private def diagramConsEquiv (a : ℕ+) (α : List ℕ+) :
    immaculateDiagram (a :: α) ≃ Fin a.val ⊕ immaculateDiagram α :=
  ⟨fun | ⟨(0, j), hd⟩ => Sum.inl ⟨j, (mem_immaculateDiagram_iff.mp hd).2⟩
       | ⟨(i + 1, j), hd⟩ => Sum.inr ⟨(i, j), mem_of_succ_mem_cons hd⟩,
    Sum.elim (fun j ↦ ⟨(0, j.val), zero_mem_cons a α j.isLt⟩)
      (fun c ↦ ⟨(c.val.1 + 1, c.val.2), succ_mem_cons a c.property⟩),
    fun ⟨⟨i, _⟩, _⟩ ↦ by cases i <;> rfl, fun s ↦ by cases s <;> rfl⟩

/-- Top-row decomposition equivalence between `ImmaculateTableau (a :: α)` and pairs consisting of
a monotone top row $r : \mathrm{Fin}\,a \to \mathbb{N}_+$ and a lower `ImmaculateTableau α` with
$r(0) < T'(c)$ for every cell $c$ of $\alpha$. -/
def consEquiv (a : ℕ+) (α : List ℕ+) :
    ImmaculateTableau (a :: α) ≃
      {p : {r : Fin a.val → ℕ+ // Monotone r} × ImmaculateTableau α //
        ∀ c : immaculateDiagram α, p.1.val ⟨0, a.pos⟩ < p.2 c} where
  toFun T :=
    ⟨(⟨fun j ↦ T ⟨(0, j.val), zero_mem_cons a α j.isLt⟩, fun _ _ hj ↦ T.row_mono _ _ hj⟩,
      ⟨fun c ↦ T ⟨(c.val.1 + 1, c.val.2), succ_mem_cons a c.property⟩,
        fun _ _ _ _ hi ↦ T.firstCol_strictMono _ _ (Nat.succ_lt_succ hi),
        fun _ _ _ _ _ hj ↦ T.row_mono _ _ hj⟩),
      fun c ↦ topLeft_lt_of_row_pos T (zero_mem_cons a α a.pos)
        (c := ⟨(c.val.1 + 1, c.val.2), succ_mem_cons a c.property⟩) (Nat.zero_lt_succ _)⟩
  invFun p :=
    ⟨fun d ↦ (diagramConsEquiv a α d).elim p.val.1.val p.val.2,
      fun i₁ i₂ _ h₂ hi ↦ by
        cases i₁ <;> cases i₂
        exacts [absurd hi (Nat.lt_irrefl 0), p.property ⟨(_, 0), mem_of_succ_mem_cons h₂⟩,
          absurd hi (Nat.not_lt_zero _),
          p.val.2.firstCol_strictMono _ _ (Nat.lt_of_succ_lt_succ hi)],
      fun i _ _ _ _ hj ↦ by cases i; exacts [p.val.1.property hj, p.val.2.row_mono _ _ hj]⟩
  left_inv T := by ext ⟨⟨i, _⟩, _⟩; cases i <;> rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ by ext1; ext1 <;> [ext; ext ⟨⟨_, _⟩, _⟩] <;> rfl

private def mapTableauEntry {α : List ℕ+} (T : ImmaculateTableau α) (e : ℕ+ → ℕ+)
    (he : ∀ ⦃c₁ c₂ : immaculateDiagram α⦄, T c₁ < T c₂ → e (T c₁) < e (T c₂)) :
    ImmaculateTableau α :=
  ⟨fun c ↦ e (T c), fun _ _ h₁ h₂ hi ↦ he (T.firstCol_strictMono h₁ h₂ hi), fun _ _ _ h₁ h₂ hj ↦
    (lt_or_eq_of_le (T.row_mono h₁ h₂ hj)).elim (fun h ↦ (he h).le) (fun h ↦ by rw [h])⟩

/-- Postcomposing an `ImmaculateTableau` with any `StrictMono` map on `ℕ+`. -/
def mapTableauStrictMono {α : List ℕ+} (T : ImmaculateTableau α) {e : ℕ+ → ℕ+}
    (he : StrictMono e) : ImmaculateTableau α := mapTableauEntry T e fun _ _ h ↦ he h

@[simp] theorem mapTableauStrictMono_apply {α : List ℕ+} (T : ImmaculateTableau α) {e : ℕ+ → ℕ+}
    (he : StrictMono e) (c : immaculateDiagram α) : mapTableauStrictMono T he c = e (T c) := by
  rfl

/-! ### Tableau Weight, Content, and Immaculate Kostka Numbers -/

/-- Weight (letter multiplicity) finitely supported function of an `ImmaculateTableau`. -/
noncomputable def tableauWeight {α : List ℕ+} (T : ImmaculateTableau α) : ℕ+ →₀ ℕ :=
  Finsupp.onFinset (Finset.univ.image T)
    (fun k ↦ (Finset.univ.filter fun c : immaculateDiagram α ↦ T c = k).card) fun _ hk ↦ by
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hk)
      exact (Finset.mem_filter.mp hc).2 ▸ Finset.mem_image_of_mem T (Finset.mem_univ c)

@[simp, grind =] theorem tableauWeight_apply {α : List ℕ+} (T : ImmaculateTableau α) (k : ℕ+) :
    tableauWeight T k = (Finset.univ.filter fun c : immaculateDiagram α ↦ T c = k).card := by rfl

@[simp] theorem sum_tableauWeight {α : List ℕ+} (T : ImmaculateTableau α) :
    (tableauWeight T).sum (fun _ m ↦ m) = compWeight α := by
  have hsupp : (tableauWeight T).support ⊆ Finset.univ.image T := fun k hk ↦ by
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hk))
    exact (Finset.mem_filter.mp hc).2 ▸ Finset.mem_image_of_mem T (Finset.mem_univ c)
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl)]
  simp only [tableauWeight_apply]
  rw [← Finset.card_eq_sum_card_image T Finset.univ, Finset.card_univ, Fintype.card_coe,
    card_immaculateDiagram]

private lemma tableauWeight_cons_apply (a : ℕ+) (α : List ℕ+) (T : ImmaculateTableau (a :: α))
    (k : ℕ+) : tableauWeight T k =
      (Finset.univ.filter fun j : Fin a.val ↦ (consEquiv a α T).val.1.val j = k).card +
        tableauWeight (consEquiv a α T).val.2 k := by
  simp only [tableauWeight_apply, ← Fintype.card_subtype]
  let e1 := (diagramConsEquiv a α).subtypeEquiv (p := fun d ↦ T d = k)
    (q := fun s ↦ Sum.elim (consEquiv a α T).val.1.val (consEquiv a α T).val.2 s = k)
    fun ⟨⟨i, _⟩, _⟩ ↦ by cases i <;> rfl
  let e2 : {s : Fin a.val ⊕ immaculateDiagram α //
        Sum.elim (consEquiv a α T).val.1.val (consEquiv a α T).val.2 s = k} ≃
      {j : Fin a.val // (consEquiv a α T).val.1.val j = k} ⊕
        {c : immaculateDiagram α // (consEquiv a α T).val.2 c = k} :=
    ⟨fun ⟨s, hs⟩ ↦ match s with | Sum.inl j => Sum.inl ⟨j, hs⟩ | Sum.inr c => Sum.inr ⟨c, hs⟩,
      Sum.elim (fun ⟨j, hj⟩ ↦ ⟨Sum.inl j, hj⟩) (fun ⟨c, hc⟩ ↦ ⟨Sum.inr c, hc⟩),
      fun ⟨s, _⟩ ↦ by cases s <;> rfl, fun s ↦ by cases s <;> rfl⟩
  rw [Fintype.card_congr (e1.trans e2), Fintype.card_sum]

/-- Predicate asserting that an `ImmaculateTableau` $T$ has strong composition content $\beta$. -/
def HasContent {α : List ℕ+} (T : ImmaculateTableau α) (β : List ℕ+) : Prop :=
  ∀ k : ℕ+, tableauWeight T k =
    if hk : k.val - 1 < β.length then (β.get ⟨k.val - 1, hk⟩).val else 0

/-- Definitional expansion of `NSym.HasContent`. -/
theorem hasContent_def {α : List ℕ+} (T : ImmaculateTableau α) (β : List ℕ+) :
    HasContent T β ↔ ∀ k : ℕ+, tableauWeight T k =
      if hk : k.val - 1 < β.length then (β.get ⟨k.val - 1, hk⟩).val else 0 := by rfl

@[simp, grind =] theorem hasContent_iff {α : List ℕ+} {T : ImmaculateTableau α} {β : List ℕ+} :
    HasContent T β ↔ ∀ k : ℕ+, tableauWeight T k =
      if hk : k.val - 1 < β.length then (β.get ⟨k.val - 1, hk⟩).val else 0 := by rfl

/-- Every entry of an `ImmaculateTableau` of content $\beta$ satisfies $T(c) - 1 < \ell(\beta)$. -/
theorem apply_val_sub_one_lt_of_hasContent {α β : List ℕ+} {T : ImmaculateTableau α}
    (h : HasContent T β) (c : immaculateDiagram α) : (T c).val - 1 < β.length := by
  have hpos : 0 < tableauWeight T (T c) :=
    Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, rfl⟩⟩
  rw [h (T c)] at hpos; split_ifs at hpos with hk; exacts [hk, absurd hpos (Nat.lt_irrefl 0)]

/-- If an `ImmaculateTableau` of shape $\alpha$ has content $\beta$, then $|\alpha| = |\beta|$. -/
theorem compWeight_eq_of_hasContent {α β : List ℕ+} {T : ImmaculateTableau α}
    (h : HasContent T β) : compWeight α = compWeight β := by
  rw [← sum_tableauWeight T]
  let emb : Fin β.length ↪ ℕ+ := ⟨fun i ↦ mkPNat (i.val + 1) (Nat.succ_pos _),
    fun _ _ heq ↦ Fin.ext (Nat.succ.inj (congrArg PNat.val heq))⟩
  have hsupp : (tableauWeight T).support ⊆ Finset.univ.map emb := fun k hk ↦ by
    rw [Finsupp.mem_support_iff, h k] at hk; split_ifs at hk with hlt
    exacts [Finset.mem_map.mpr ⟨⟨k.val - 1, hlt⟩, Finset.mem_univ _,
      PNat.eq (Nat.sub_add_cancel k.pos)⟩, absurd rfl hk]
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ rfl), Finset.sum_map]
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans (sum_fin_get_val β)
  rw [h (emb i)]; have hval : (emb i).val - 1 = i.val := rfl
  simp only [hval, i.isLt, ↓reduceDIte, Fin.eta]

/-- Explicit `Fintype` instance on `{T : ImmaculateTableau α // HasContent T β}` via injection
into `immaculateDiagram α → Fin β.length`. -/
noncomputable instance instFintypeHasContent (α β : List ℕ+) :
    Fintype {T : ImmaculateTableau α // HasContent T β} :=
  Fintype.ofInjective
    (fun T c ↦ (⟨(T.val c).val -
        1, apply_val_sub_one_lt_of_hasContent T.property c⟩ : Fin β.length))
    fun T₁ T₂ h ↦ Subtype.ext <| DFunLike.ext T₁.val T₂.val fun c ↦ PNat.eq <| by
      have hc := congrArg (fun f ↦ (f c).val) h
      dsimp only at hc; have := (T₁.val c).pos; have := (T₂.val c).pos; omega

/-- The immaculate Kostka number $K_{\alpha, \beta}$, counting semistandard immaculate tableaux of
shape $\alpha$ and content $\beta$. -/
noncomputable def immaculateKostka (α β : List ℕ+) : ℕ :=
  Fintype.card {T : ImmaculateTableau α // HasContent T β}

/-- Definitional expansion of `NSym.immaculateKostka`. -/
theorem immaculateKostka_def (α β : List ℕ+) :
    immaculateKostka α β = Fintype.card {T : ImmaculateTableau α // HasContent T β} := by rfl

/-- If $|\alpha| \neq |\beta|$, then $K_{\alpha, \beta} = 0$. -/
theorem immaculateKostka_eq_zero_of_weight_ne {α β : List ℕ+}
    (hne : compWeight α ≠ compWeight β) : immaculateKostka α β = 0 :=
  Fintype.card_eq_zero_iff.mpr ⟨fun T ↦ hne (compWeight_eq_of_hasContent T.property)⟩

private lemma lower_tableauWeight_one_eq_zero {a : ℕ+} {α : List ℕ+}
    (T : ImmaculateTableau (a :: α)) : tableauWeight (consEquiv a α T).val.2 1 = 0 := by
  rw [tableauWeight_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc; have hlt :=
      (consEquiv a α T).property c; rw [hc] at hlt; exact not_lt_of_ge one_le hlt

private lemma topRow_eq_one_of_hasContent_cons {a : ℕ+} {α β : List ℕ+}
    {T : ImmaculateTableau (a :: α)} (h : HasContent T (a :: β)) (j : Fin a.val) :
    (consEquiv a α T).val.1.val j = 1 := by
  have h1 : tableauWeight T 1 = a.val := by simpa using h 1
  rw [tableauWeight_cons_apply, lower_tableauWeight_one_eq_zero, add_zero] at h1
  have hall := Finset.eq_univ_of_card _ (h1.trans (Fintype.card_fin a.val).symm)
  have hmem : j ∈ Finset.univ.filter (fun i : Fin a.val ↦ (consEquiv a α T).val.1.val i = 1) :=
    hall.symm ▸ Finset.mem_univ j
  exact (Finset.mem_filter.mp hmem).2

private def shrinkCons {a : ℕ+} {α β : List ℕ+}
    (T : {T : ImmaculateTableau (a :: α) // HasContent T (a :: β)}) :
    {T' : ImmaculateTableau α // HasContent T' β} :=
  let Tlow := (consEquiv a α T.val).val.2
  have hgt1 (c : immaculateDiagram α) : 1 < (Tlow c).val := by
    have hdom := (consEquiv a α T.val).property c
    rwa [topRow_eq_one_of_hasContent_cons T.property ⟨0, a.pos⟩] at hdom
  ⟨mapTableauEntry Tlow (fun x ↦ ⟨max (x.val - 1) 1, by omega⟩) (fun c₁ c₂ hlt ↦ by
      change max ((Tlow c₁).val - 1) 1 < max ((Tlow c₂).val - 1) 1
      have := hgt1 c₁; have := hgt1 c₂; have : (Tlow c₁).val < (Tlow c₂).val := hlt; omega),
    fun k ↦ by
      have hk := T.property (k + 1); rw [tableauWeight_cons_apply] at hk
      have hr0 : (Finset.univ.filter fun j ↦ (consEquiv a α T.val).val.1.val j = k + 1).card =
          0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ hj
        rw [topRow_eq_one_of_hasContent_cons T.property j] at hj
        have hv : 1 = k.val + 1 := congrArg PNat.val hj; have := k.pos; omega
      have hdite : (if h : (k + 1).val - 1 < (a :: β).length
          then ((a :: β).get ⟨(k + 1).val - 1, h⟩).val else 0) =
          if h : k.val - 1 < β.length then (β.get ⟨k.val - 1, h⟩).val else 0 := by
        have hp := k.pos
        have hlen : (k + 1).val - 1 < (a :: β).length ↔ k.val - 1 < β.length := by
          change k.val < β.length + 1 ↔ k.val - 1 < β.length; omega
        by_cases hlt : k.val - 1 < β.length
        · have hlt' := hlen.mpr hlt; simp only [hlt', hlt, ↓reduceDIte]
          have hidx : (⟨(k + 1).val - 1, hlt'⟩ : Fin (a :: β).length) =
              Fin.succ ⟨k.val - 1, hlt⟩ := by ext; change k.val = (k.val - 1) + 1; omega
          rw [hidx]; rfl
        · simp only [mt hlen.mp hlt, hlt, ↓reduceDIte]
      rw [hr0, zero_add, hdite] at hk; rw [← hk]; simp only [tableauWeight_apply]; congr 1; ext c
      simp only [mem_filter, mem_univ, true_and, ← PNat.coe_inj]
      have := hgt1 c; change max ((Tlow c).val - 1) 1 = k.val ↔ (Tlow c).val = k.val + 1; omega⟩

/-- **Lexicographic unitriangularity of immaculate Kostka numbers**:
if $\alpha <_{\mathrm{lex}} \beta$, then $K_{\alpha, \beta} = 0$. -/
theorem immaculateKostka_eq_zero_of_lt_lex {α β : List ℕ+}
    (hlex : List.Lex (· < ·) α β) : immaculateKostka α β = 0 := by
  induction hlex with
  | @nil b bs =>
      refine immaculateKostka_eq_zero_of_weight_ne ?_
      rw [compWeight_nil, compWeight_cons]; have := b.pos; omega
  | @rel a as b bs hab =>
      rw [immaculateKostka_def, Fintype.card_eq_zero_iff]; refine ⟨fun T ↦ ?_⟩
      have hb : tableauWeight T.val 1 = b.val := by simpa using T.property 1
      have hle : tableauWeight T.val 1 ≤ a.val := by
        rw [tableauWeight_cons_apply, lower_tableauWeight_one_eq_zero, add_zero]
        exact (Finset.card_filter_le _ _).trans (by simp)
      have : a.val < b.val := hab; omega
  | @cons a as bs _ ih =>
      rw [immaculateKostka_def, Fintype.card_eq_zero_iff] at ih ⊢
      exact ⟨fun T ↦ ih.false (shrinkCons T)⟩

private def canonicalTableau (α : List ℕ+) : ImmaculateTableau α :=
  ⟨fun c ↦ ⟨c.val.1 + 1, Nat.succ_pos _⟩, fun _ _ _ _ hi ↦ Nat.add_lt_add_right hi 1,
    fun _ _ _ _ _ _ ↦ le_rfl⟩

private lemma hasContent_canonicalTableau (α : List ℕ+) : HasContent (canonicalTableau α) α := by
  intro k; rw [tableauWeight_apply]; split_ifs with hk
  · have hbij : (Finset.univ.filter fun c : immaculateDiagram α ↦ canonicalTableau α c = k).map
        ⟨Subtype.val, Subtype.val_injective⟩ =
        (Finset.range (α.get ⟨k.val - 1, hk⟩).val).image (k.val - 1, ·) := by
      ext ⟨r, j⟩; simp only [mem_map, mem_filter, mem_univ, true_and, mem_image, mem_range,
        Function.Embedding.coeFn_mk, Prod.mk.injEq]
      refine ⟨?_, fun ⟨j', hj', hr, hj⟩ ↦ hr ▸ hj ▸ ⟨⟨(k.val - 1, j'),
        mem_immaculateDiagram_iff.mpr ⟨hk, hj'⟩⟩, PNat.eq (Nat.sub_add_cancel k.pos), rfl⟩⟩
      rintro ⟨⟨⟨r', j'⟩, hmem⟩, heq, hpair⟩; obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ hpair
      have hr : r' = k.val - 1 := by have hv : r' + 1 = k.val := congrArg PNat.val heq; omega
      subst hr; exact ⟨j', (mem_immaculateDiagram_iff.mp hmem).2, rfl, rfl⟩
    have hcard := congrArg Finset.card hbij
    have hinj : Function.Injective fun j : ℕ ↦ (k.val - 1, j) :=
      fun _ _ h ↦ (Prod.mk.injEq .. ▸ h).2
    rwa [Finset.card_map, Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro c _ hc
    have hv : c.val.1 + 1 = k.val := congrArg PNat.val hc
    have hi := (mem_immaculateDiagram_iff.mp c.property).1; omega

@[simp] theorem immaculateKostka_self : ∀ α : List ℕ+, immaculateKostka α α = 1
  | [] => Fintype.card_eq_one_iff.mpr ⟨⟨default, fun _ ↦ by simp [tableauWeight_apply]⟩,
      fun _ ↦ Subtype.ext (Subsingleton.elim _ _)⟩
  | a :: α => by
      have hinj : Function.Injective (shrinkCons (a := a) (α := α) (β := α)) := fun T₁ T₂ h ↦ by
        apply Subtype.ext; apply (consEquiv a α).injective; ext1; ext1
        · ext j; exact (topRow_eq_one_of_hasContent_cons T₁.property j).trans
            (topRow_eq_one_of_hasContent_cons T₂.property j).symm
        · refine DFunLike.ext _ _ fun c ↦ PNat.eq ?_
          have hc : max (((consEquiv a α T₁.val).val.2 c).val - 1) 1 =
              max (((consEquiv a α T₂.val).val.2 c).val - 1) 1 := congrArg (fun x ↦ (x.val c).val) h
          have h1 := (consEquiv a α T₁.val).property c; have h2 := (consEquiv a α T₂.val).property c
          rw [topRow_eq_one_of_hasContent_cons T₁.property ⟨0, a.pos⟩] at h1
          rw [topRow_eq_one_of_hasContent_cons T₂.property ⟨0, a.pos⟩] at h2
          change 1 < ((consEquiv a α T₁.val).val.2 c).val at h1
          change 1 < ((consEquiv a α T₂.val).val.2 c).val at h2; omega
      have hle := Fintype.card_le_of_injective _ hinj
      have hpos : 0 < Fintype.card {T : ImmaculateTableau (a :: α) // HasContent T (a :: α)} :=
        Fintype.card_pos_iff.mpr ⟨⟨canonicalTableau (a :: α), hasContent_canonicalTableau _⟩⟩
      have ih : Fintype.card {T : ImmaculateTableau α // HasContent T α} = 1 :=
        (immaculateKostka_def α α).symm.trans (immaculateKostka_self α)
      rw [immaculateKostka_def]; omega

/-! ### Right Pieri Rule and Dual Immaculate Monomial Expansion -/

section PieriAndDuality
variable {R : Type*} [CommRing R]

private lemma perpElem_succ_mul_HGen (k : ℕ) (m : ℤ) (f : NSym R) :
    perpElem (k + 1) (f * HGen m) =
      perpElem (k + 1) f * HGen m + perpElem k f * HGen (m - 1) := by
  rw [perpElem_mul, Finset.sum_range_succ, Finset.sum_range_succ]
  have hvan : ∑ j ∈ range k, perpElem j f * perpElem (k + 1 - j) (HGen m) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [perpElem_HGen, ite_eq_right_iff.mpr (by omega),
        ite_eq_right_iff.mpr (by omega), mul_zero]
  rw [Nat.sub_self, show perpElem 0 (HGen m : NSym R) = HGen m by rw [perpElem_HGen]; simp,
    show k + 1 - k = 1 by omega,
    show perpElem 1 (HGen m : NSym R) = HGen (m - 1) by rw [perpElem_HGen]; simp, hvan, zero_add,
    add_comm]

private lemma bernsteinOp_mul_HGen_int (a m : ℤ) (f : NSym R) :
    bernsteinOp a (f * HGen m) =
      bernsteinOp a f * HGen m - bernsteinOp (a + 1) f * HGen (m - 1) := by
  let L := maxSupportLength f
  have hvan_fg (i) (hi : L + 1 < i) : perpElem i (f * HGen m) = 0 := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rw [perpElem_succ_mul_HGen, perpElem_eq_zero_of_maxLength_lt (by omega : L < k + 1),
      perpElem_eq_zero_of_maxLength_lt (by omega : L < k), zero_mul, zero_mul, add_zero]
  have hvan_f (i) (hi : L + 1 < i) : perpElem i f = 0 :=
    perpElem_eq_zero_of_maxLength_lt (by omega : L < i)
  have hLHS : bernsteinOp a (f * HGen m) = HGen a * (f * HGen m) + ∑ k ∈ range (L + 1),
      (-1 : ℤ) ^ (k + 1) • (HGen (a + ↑(k + 1)) * perpElem (k + 1) (f * HGen m)) := by
    rw [bernsteinOp_apply_eq_sum_of_vanish a hvan_fg, Finset.sum_range_succ', add_comm]
    simp [perpElem_mul]
  have hR1 : bernsteinOp a f * HGen m = HGen a * f * HGen m + ∑ k ∈ range (L + 1),
      (-1 : ℤ) ^ (k + 1) • (HGen (a + ↑(k + 1)) * perpElem (k + 1) f * HGen m) := by
    rw [bernsteinOp_apply_eq_sum_of_vanish a hvan_f, Finset.sum_range_succ', add_comm, add_mul,
      Finset.sum_mul]
    simp only [pow_zero, one_smul, Nat.cast_zero, add_zero, perpElem_zero, LinearMap.id_apply,
      smul_mul_assoc]
  have hR2 : bernsteinOp (a + 1) f * HGen (m - 1) =
      ∑ k ∈ range (L + 1), (-1 : ℤ) ^ k • (HGen (a + 1 + ↑k) * perpElem k f * HGen (m - 1)) := by
    rw [bernsteinOp_apply_eq_sum (a + 1) (le_refl L), Finset.sum_mul]; simp only [smul_mul_assoc]
  rw [hLHS, hR1, hR2]
  have hsplit : ∑ k ∈ range (L + 1), (-1 : ℤ) ^ (k + 1) •
      (HGen (a + ↑(k + 1)) * perpElem (k + 1) (f * HGen m)) =
      (∑ k ∈ range (L + 1), (-1 : ℤ) ^ (k + 1) •
        (HGen (a + ↑(k + 1)) * perpElem (k + 1) f * HGen m)) -
      (∑ k ∈ range (L + 1), (-1 : ℤ) ^ k •
        (HGen (a + 1 + ↑k) * perpElem k f * HGen (m - 1))) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [perpElem_succ_mul_HGen, mul_add, ← mul_assoc, ← mul_assoc,
      show a + ↑(k + 1) = a + 1 + (k : ℤ) by push_cast; ring, pow_succ, mul_neg_one, neg_smul,
      smul_add, neg_add, ← neg_smul, ← sub_eq_add_neg]
  rw [hsplit, ← mul_assoc]; abel

/-- **Bernstein–$H_m$ commutation relation**:
$\mathbb{B}_a(f \cdot H_m) = \mathbb{B}_a(f) \cdot H_m - \mathbb{B}_{a + 1}(f) \cdot H_{m - 1}$. -/
theorem bernsteinOp_mul_HGen (a : ℤ) {m : ℕ} (hm : 1 ≤ m) (f : NSym R) :
    bernsteinOp a (f * HGen (m : ℤ)) =
      bernsteinOp a f * HGen (m : ℤ) - bernsteinOp (a + 1) f * HGen ((m - 1 : ℕ) : ℤ) := by
  rw [bernsteinOp_mul_HGen_int, show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega]

/-- **Iterated Bernstein–$H_m$ expansion**:
$\mathbb{B}_a(f) \cdot H_m = \sum_{s = 0}^m \mathbb{B}_{a + s}(f \cdot H_{m - s})$. -/
theorem bernsteinOp_mul_HGen_eq_sum (a : ℤ) (m : ℕ) (f : NSym R) :
    bernsteinOp a f * HGen (m : ℤ) =
      ∑ s ∈ Finset.range (m + 1), bernsteinOp (a + s) (f * HGen ((m - s : ℕ) : ℤ)) := by
  induction m generalizing a with
  | zero => simp [HGen_zero]
  | succ m ih =>
      have heq : bernsteinOp a f * HGen ((m + 1 : ℕ) : ℤ) =
          bernsteinOp a (f * HGen ((m + 1 : ℕ) : ℤ)) + bernsteinOp (a + 1) f * HGen (m : ℤ) := by
        simpa [sub_eq_iff_eq_add] using (bernsteinOp_mul_HGen a (Nat.succ_pos m) f).symm
      have hsum : ∑ x ∈ range (m + 1), bernsteinOp (a + 1 + ↑x) (f * HGen ↑(m - x)) =
          ∑ k ∈ range (m + 1), bernsteinOp (a + ↑(k + 1)) (f * HGen ↑(m + 1 - (k + 1))) :=
        Finset.sum_congr rfl fun s _ ↦ by
          rw [Nat.succ_sub_succ_eq_sub, show a + 1 + (s : ℤ) = a + ↑(s + 1) by push_cast; ring]
      rw [heq, ih (a + 1), hsum]
      conv_rhs => rw [Finset.sum_range_succ', add_comm]; simp only [Nat.cast_zero, add_zero,
        Nat.sub_zero]

/-- Finite set of strong compositions obtained from $\gamma$ in the right Pieri multiplication by
$H_n$: adds $s_i \in \mathbb{N}$ boxes to each row $\gamma_i$ and optionally appends one positive
row at the bottom, with total added weight $n$. -/
def pieriShapes : List ℕ+ → ℕ → Finset (List ℕ+)
  | [], 0 => {[]}
  | [], k + 1 => {[mkPNat (k + 1) (Nat.succ_pos k)]}
  | c :: γ, n => (Finset.range (n + 1)).biUnion fun s ↦
      (pieriShapes γ (n - s)).image fun α' ↦ mkPNat (c.val + s) (Nat.add_pos_left c.pos s) :: α'

@[simp, grind =] theorem mem_pieriShapes_iff :
    ∀ {γ : List ℕ+} {n : ℕ} {α : List ℕ+}, α ∈ pieriShapes γ n ↔
      compWeight α = compWeight γ + n ∧ γ.length ≤ α.length ∧ α.length ≤ γ.length + 1 ∧
      ∀ (i : ℕ) (hi : i < γ.length) (hi' : i < α.length),
        (γ.get ⟨i, hi⟩).val ≤ (α.get ⟨i, hi'⟩).val
  | [], 0, α => by
      simp only [pieriShapes, mem_singleton, compWeight_nil, zero_add, List.length_nil, zero_le,
        true_and, compWeight_eq_zero_iff]
      exact ⟨fun h ↦ by subst h; simp, fun h ↦ h.1⟩
  | [], k + 1, α => by
      rw [pieriShapes, Finset.mem_singleton]
      simp only [compWeight_nil, zero_add, List.length_nil, zero_le, true_and]
      refine ⟨fun h ↦ ?_, fun ⟨hw, hlen, _⟩ ↦ ?_⟩
      · subst h; rw [compWeight_singleton, mkPNat_val]
        exact ⟨rfl, le_rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
      · rcases α with _ | ⟨a, _ | ⟨b, bs⟩⟩
        · simp [compWeight_nil] at hw
        · rw [compWeight_singleton] at hw; exact congrArg (· :: []) (PNat.eq hw)
        · simp at hlen
  | c :: γ, n, α => by
      simp only [pieriShapes, mem_biUnion, mem_range, mem_image]; constructor
      · rintro ⟨s, hs, α', hα', rfl⟩
        obtain ⟨hw', hlen₁, hlen₂, hle⟩ := mem_pieriShapes_iff.mp hα'
        refine ⟨by rw [compWeight_cons, compWeight_cons, hw', mkPNat_val]; omega,
          Nat.succ_le_succ hlen₁, Nat.succ_le_succ hlen₂, fun i hi hi' ↦ ?_⟩
        cases i; exacts [Nat.le_add_right c.val s,
          hle _ (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hi')]
      · rintro ⟨hw, hlen₁, hlen₂, hle⟩; rcases α with _ | ⟨a, α'⟩
        · simp at hlen₁
        · have hca : c.val ≤ a.val := hle 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          have hle' (i : ℕ) (hi : i < γ.length) (hi' : i < α'.length) :
              (γ.get ⟨i, hi⟩).val ≤ (α'.get ⟨i, hi'⟩).val :=
            hle (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hi')
          have hlen₁' : γ.length ≤ α'.length := Nat.le_of_succ_le_succ hlen₁
          have hwle : compWeight γ ≤ compWeight α' := by
            rw [← card_immaculateDiagram γ, ← card_immaculateDiagram α']
            refine Finset.card_le_card fun p hp ↦ ?_
            obtain ⟨hi, hj⟩ := mem_immaculateDiagram_iff.mp hp
            exact mem_immaculateDiagram_iff.mpr ⟨lt_of_lt_of_le hi hlen₁',
              lt_of_lt_of_le hj (hle' p.1 hi _)⟩
          rw [compWeight_cons, compWeight_cons] at hw
          exact ⟨a.val - c.val, by omega, α', mem_pieriShapes_iff.mpr
            ⟨by omega, hlen₁', Nat.le_of_succ_le_succ hlen₂, hle'⟩,
            congrArg (· :: α') (PNat.eq (by rw [mkPNat_val]; omega))⟩

/-- **Right Pieri rule for `immaculateComp` and $H_n$ ($n \in \mathbb{N}$)**. -/
theorem immaculateComp_mul_HGen_nat : ∀ (γ : List ℕ+) (n : ℕ),
    (immaculateComp γ : NSym R) * HGen (n : ℤ) = ∑ α ∈ pieriShapes γ n, immaculateComp α
  | [], 0 => by simp [pieriShapes, HGen_zero]
  | [], k + 1 => by rw [pieriShapes, Finset.sum_singleton, immaculateComp_nil, one_mul,
      immaculateComp_cons, immaculateComp_nil, bernsteinOp_one, mkPNat_val]
  | c :: γ, n => by
      rw [immaculateComp_cons, bernsteinOp_mul_HGen_eq_sum]
      simp_rw [immaculateComp_mul_HGen_nat γ, map_sum]; rw [pieriShapes, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_image (fun _ _ _ _ h ↦ (List.cons.inj h).2)]
        refine Finset.sum_congr rfl fun α' _ ↦ ?_
        rw [immaculateComp_cons, mkPNat_val, Nat.cast_add]
      · intro s₁ _ s₂ _ hne; refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ ?_
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h₂
        have hs := congrArg PNat.val (List.cons.inj heq).1; simp only [mkPNat_val] at hs; omega

/-- **Right Pieri rule for `immaculateComp` and $H_{(m)}$ ($m \in \mathbb{N}_+$)**. -/
theorem immaculateComp_mul_HBasis_singleton (γ : List ℕ+) (m : ℕ+) :
    (immaculateComp γ : NSym R) * HBasis [m] = ∑ α ∈ pieriShapes γ m.val, immaculateComp α := by
  rw [← HGen_pnat m, immaculateComp_mul_HGen_nat]

end PieriAndDuality

/-! ### Combinatorial Kostka Pieri Bijection and Dual Immaculate Expansion -/

private lemma downwardClosed_lt_card {M : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (hdown : ∀ j₁ j₂, j₁ ≤ j₂ → j₂ < M → P j₂ → P j₁) {j : ℕ} (hj : j < M) :
    P j ↔ j < ((Finset.range M).filter P).card := by
  refine ⟨fun hpj ↦ ?_, fun hlt ↦ ?_⟩
  · simpa using Finset.card_le_card (s := Finset.range (j + 1)) fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hj),
        hdown k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hj hpj⟩
  · by_contra hnp
    have hcard := Finset.card_le_card (t := Finset.range j) fun k hk ↦
      let ⟨hkM, hpk⟩ := Finset.mem_filter.mp hk
      Finset.mem_range.mpr
        (lt_of_not_ge fun hkj ↦ hnp (hdown j k hkj (Finset.mem_range.mp hkM) hpk))
    simp only [Finset.card_range] at hcard; omega

private lemma immaculateDiagram_subset_of_mem_pieriShapes {γ α : List ℕ+} {n : ℕ}
    (h : α ∈ pieriShapes γ n) : immaculateDiagram γ ⊆ immaculateDiagram α := by
  obtain ⟨_, hlen₁, _, hle⟩ := mem_pieriShapes_iff.mp h
  intro p hp; obtain ⟨hi, hj⟩ := mem_immaculateDiagram_iff.mp hp
  exact mem_immaculateDiagram_iff.mpr ⟨lt_of_lt_of_le hi hlen₁, lt_of_lt_of_le hj (hle p.1 hi _)⟩

private def posPrefix : List ℕ → List ℕ+
  | [] => []
  | [x] => if hx : 0 < x then [mkPNat x hx] else []
  | x :: y :: xs => mkPNat (max x 1) (by omega) :: posPrefix (y :: xs)

private lemma posPrefix_length :
    ∀ L : List ℕ, (posPrefix L).length ≤ L.length ∧ L.length ≤ (posPrefix L).length + 1
  | [] => by simp [posPrefix]
  | [x] => by simp only [posPrefix]; split_ifs <;> simp
  | _ :: y :: xs => let ⟨h₁, h₂⟩ := posPrefix_length (y :: xs)
      ⟨Nat.succ_le_succ h₁, Nat.succ_le_succ h₂⟩

private lemma mem_immaculateDiagram_posPrefix :
    ∀ (L : List ℕ) (_ : ∀ i (hi : i + 1 < L.length), 0 < L[i]) (p : ℕ × ℕ),
      p ∈ immaculateDiagram (posPrefix L) ↔ ∃ hi : p.1 < L.length, p.2 < L[p.1]
  | [], _, _ => by simp [posPrefix]
  | [x], _, ⟨i, _⟩ => by
      simp only [posPrefix]; split_ifs with hx
      · rw [mem_immaculateDiagram_iff]; cases i <;> simp
      · simp only [immaculateDiagram_nil, notMem_empty, false_iff]
        rintro ⟨hi, hj⟩; cases i <;> simp at hi hj; omega
  | x :: y :: xs, hpos, ⟨i, j⟩ => by
      have hx : 0 < x := hpos 0 (by simp)
      cases i with
      | zero =>
          rw [posPrefix, mem_immaculateDiagram_iff]
          simp [Nat.max_eq_left (Nat.succ_le_of_lt hx)]
      | succ i =>
          have ih := mem_immaculateDiagram_posPrefix (y :: xs)
            (fun r hr ↦ hpos (r + 1) (Nat.succ_lt_succ hr)) (i, j)
          rw [posPrefix, mem_immaculateDiagram_iff]; rw [mem_immaculateDiagram_iff] at ih
          exact ⟨fun ⟨hi, hj⟩ ↦ let ⟨hi', hj'⟩ := ih.mp ⟨Nat.lt_of_succ_lt_succ hi, hj⟩
            ⟨Nat.succ_lt_succ hi', hj'⟩,
            fun ⟨hi, hj⟩ ↦ let ⟨hi', hj'⟩ := ih.mpr ⟨Nat.lt_of_succ_lt_succ hi, hj⟩
            ⟨Nat.succ_lt_succ hi', hj'⟩⟩

private def stripMaxShape {α : List ℕ+} (T : ImmaculateTableau α) (K : ℕ+) : List ℕ+ :=
  posPrefix <| List.ofFn fun r : Fin α.length ↦
    ((Finset.range (α.get r).val).filter fun c ↦
      ∃ hc : c < (α.get r).val, T ⟨(r.val, c), mem_immaculateDiagram_iff.mpr ⟨r.isLt, hc⟩⟩ < K).card

private lemma mem_immaculateDiagram_stripMaxShape {α : List ℕ+} {T : ImmaculateTableau α} {K : ℕ+}
    (hbound : ∀ c : immaculateDiagram α, T c ≤ K) (p : ℕ × ℕ) :
    p ∈ immaculateDiagram (stripMaxShape T K) ↔
      ∃ hp : p ∈ immaculateDiagram α, T ⟨p, hp⟩ < K := by
  rcases p with ⟨i, j⟩
  let rowFn (r : Fin α.length) : ℕ := ((Finset.range (α.get r).val).filter fun c ↦
    ∃ hc : c < (α.get r).val, T ⟨(r.val, c), mem_immaculateDiagram_iff.mpr ⟨r.isLt, hc⟩⟩ < K).card
  have hiff (r : Fin α.length) (c : ℕ) (hc : c < (α.get r).val) :
      T ⟨(r.val, c), mem_immaculateDiagram_iff.mpr ⟨r.isLt, hc⟩⟩ < K ↔ c < rowFn r := by
    have key := downwardClosed_lt_card
      (P := fun col ↦ ∃ hcol : col < (α.get r).val,
        T ⟨(r.val, col), mem_immaculateDiagram_iff.mpr ⟨r.isLt, hcol⟩⟩ < K)
      (fun _ _ hle hj₂ ⟨_, hp₂⟩ ↦ ⟨lt_of_le_of_lt hle hj₂, (T.row_mono _ _ hle).trans_lt hp₂⟩) hc
    exact ⟨fun h ↦ key.mp ⟨hc, h⟩, fun h ↦ (key.mpr h).2⟩
  have hpos (r) (hr : r + 1 < (List.ofFn rowFn).length) : 0 < (List.ofFn rowFn)[r] := by
    rw [List.length_ofFn] at hr; rw [List.getElem_ofFn]
    exact (hiff ⟨r, by omega⟩ 0 (α.get ⟨r, by omega⟩).pos).mp
      ((T.firstCol_strictMono (firstCol_mem_immaculateDiagram (by omega))
        (firstCol_mem_immaculateDiagram hr) (Nat.lt_succ_self r)).trans_le
        (hbound ⟨(r + 1, 0), firstCol_mem_immaculateDiagram hr⟩))
  rw [stripMaxShape, mem_immaculateDiagram_posPrefix _ hpos]
  simp only [List.length_ofFn, List.getElem_ofFn]
  refine ⟨fun ⟨hi, hj⟩ ↦ ?_, fun ⟨hp, hltK⟩ ↦ ?_⟩
  · have hj' := lt_of_lt_of_le hj ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
    exact ⟨mem_immaculateDiagram_iff.mpr ⟨hi, hj'⟩, (hiff ⟨i, hi⟩ j hj').mpr hj⟩
  · obtain ⟨hi, hj⟩ := mem_immaculateDiagram_iff.mp hp; exact ⟨hi, (hiff ⟨i, hi⟩ j hj).mp hltK⟩

private def extendPieriTableau {γ α : List ℕ+} {n : ℕ} (hpieri : α ∈ pieriShapes γ n)
    (T₀ : ImmaculateTableau γ) (K : ℕ+) (hK : ∀ d : immaculateDiagram γ, T₀ d < K) :
    ImmaculateTableau α where
  toFun c := if hc : c.val ∈ immaculateDiagram γ then T₀ ⟨c.val, hc⟩ else K
  firstCol_strictMono' i₁ i₂ _ h₂ hi := by
    have hi₂ := (mem_immaculateDiagram_iff.mp h₂).1
    have hlen₂ := (mem_pieriShapes_iff.mp hpieri).2.2.1
    have hc₁ := firstCol_mem_immaculateDiagram (α := γ) (by omega : i₁ < γ.length)
    simp only [hc₁, ↓reduceDIte]; split_ifs with hc₂
    exacts [T₀.firstCol_strictMono hc₁ hc₂ hi, hK ⟨(i₁, 0), hc₁⟩]
  row_mono' i j₁ j₂ _ _ hj := by
    dsimp only; split_ifs with hc₁ hc₂ hc₂
    · exact T₀.row_mono hc₁ hc₂ hj
    · exact (hK ⟨(i, j₁), hc₁⟩).le
    · obtain ⟨hiγ, hj₂⟩ := mem_immaculateDiagram_iff.mp hc₂
      exact absurd
        ((mem_immaculateDiagram_iff (p := (i, j₁))).mpr ⟨hiγ, lt_of_le_of_lt hj hj₂⟩) hc₁
    · exact le_rfl

@[simp] private lemma extendPieriTableau_apply {γ α : List ℕ+} {n : ℕ}
    (hpieri : α ∈ pieriShapes γ n) (T₀ : ImmaculateTableau γ) (K : ℕ+)
    (hK : ∀ d : immaculateDiagram γ, T₀ d < K) (c : immaculateDiagram α) :
    extendPieriTableau hpieri T₀ K hK c =
      if hc : c.val ∈ immaculateDiagram γ then T₀ ⟨c.val, hc⟩ else K := rfl

private lemma tableauWeight_extendPieriTableau {γ α : List ℕ+} {n : ℕ}
    (hpieri : α ∈ pieriShapes γ n) (T₀ : ImmaculateTableau γ) (K : ℕ+)
    (hK : ∀ d : immaculateDiagram γ, T₀ d < K) (k : ℕ+) :
    tableauWeight (extendPieriTableau hpieri T₀ K hK) k =
      tableauWeight T₀ k + if k = K then n else 0 := by
  have hsub := immaculateDiagram_subset_of_mem_pieriShapes hpieri
  by_cases hk : k = K
  · subst hk; let T := extendPieriTableau hpieri T₀ k hK
    have h0 : tableauWeight T₀ k = 0 := by
      rw [tableauWeight_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun d _ hd ↦ (ne_of_lt (hK d)) hd
    rw [h0, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    change (Finset.univ.filter fun c : immaculateDiagram α ↦ T c = k).card = n
    have hfilter : (Finset.univ.filter fun c : immaculateDiagram α ↦ T c = k).map
        ⟨Subtype.val, Subtype.val_injective⟩ = immaculateDiagram α \ immaculateDiagram γ := by
      ext p; simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff,
        Function.Embedding.coeFn_mk]
      refine ⟨fun ⟨⟨q, hq⟩, heq, he⟩ ↦ he ▸ ⟨hq, fun hmem ↦ ?_⟩,
        fun ⟨hp, hnm⟩ ↦ ⟨⟨p, hp⟩, by simp [T, hnm], rfl⟩⟩
      simp only [T, extendPieriTableau_apply, hmem, ↓reduceDIte] at heq
      exact (ne_of_lt (hK ⟨q, hmem⟩)) heq
    have hcard := congrArg Finset.card hfilter; have hwα := (mem_pieriShapes_iff.mp hpieri).1
    rw [Finset.card_map, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub,
      card_immaculateDiagram, card_immaculateDiagram, hwα] at hcard; omega
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, add_zero]
    simp only [tableauWeight_apply, ← Fintype.card_subtype]
    exact Fintype.card_congr
      ⟨fun ⟨c, hc⟩ ↦
        have hmem : c.val ∈ immaculateDiagram γ := by
          by_contra hnm; simp [hnm] at hc; exact hk hc.symm
        ⟨⟨c.val, hmem⟩, by simpa [hmem] using hc⟩,
        fun ⟨d, hd⟩ ↦ ⟨⟨d.val, hsub d.property⟩, by simp [d.property, hd]⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩

private lemma hasContent_extendPieriTableau_iff {γ α β : List ℕ+} {m : ℕ+}
    (hpieri : α ∈ pieriShapes γ m.val) (T₀ : ImmaculateTableau γ)
    (hK : ∀ d : immaculateDiagram γ, T₀ d < mkPNat (β.length + 1) (Nat.succ_pos _)) :
    HasContent (extendPieriTableau hpieri T₀ (mkPNat (β.length + 1) (Nat.succ_pos _)) hK)
      (β ++ [m]) ↔ HasContent T₀ β := by
  rw [hasContent_iff, hasContent_iff]
  refine forall_congr' fun k ↦ ?_
  rw [tableauWeight_extendPieriTableau]
  by_cases hlt : k.val - 1 < β.length
  · have hkK : k ≠ mkPNat (β.length + 1) (Nat.succ_pos _) := fun heq ↦ by
      have hv : k.val = β.length + 1 := congrArg PNat.val heq; omega
    have hlt' : k.val - 1 < (β ++ [m]).length := by rw [List.length_append]; omega
    simp only [hkK, ↓reduceIte, add_zero, hlt', hlt, ↓reduceDIte, List.get_eq_getElem,
      List.getElem_append_left hlt]
  · have htw0 : tableauWeight T₀ k = 0 := by
      rw [tableauWeight_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro d _ hd; have hdK : (T₀ d).val < β.length + 1 := hK d
      rw [hd] at hdK; have := k.pos; omega
    rw [htw0, zero_add]
    by_cases hk : k = mkPNat (β.length + 1) (Nat.succ_pos _)
    · subst hk
      have hidx : (mkPNat (β.length + 1) (Nat.succ_pos _)).val - 1 = β.length := rfl
      have hlt' : β.length < (β ++ [m]).length := by
        rw [List.length_append, List.length_singleton]; omega
      have hlt0 : ¬ β.length < β.length := Nat.lt_irrefl _
      simp only [↓reduceIte, List.get_eq_getElem, hidx, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_singleton, hlt', hlt0, ↓reduceDIte]
    · have hlt' : ¬ k.val - 1 < (β ++ [m]).length := by
        rw [List.length_append, List.length_singleton]; intro h'
        exact hk (PNat.eq (by change k.val = β.length + 1; have := k.pos; omega))
      simp only [hk, ↓reduceIte, hlt', hlt, ↓reduceDIte]

/-- **Combinatorial Pieri recursion for immaculate Kostka numbers**:
$K_{\alpha, \beta \cdot (m)} =
  \sum_{|\gamma| = |\beta|,\, \alpha \in \mathrm{pieriShapes}(\gamma, m)} K_{\gamma, \beta}$. -/
theorem immaculateKostka_append_singleton (α β : List ℕ+) (m : ℕ+) :
    immaculateKostka α (β ++ [m]) =
      ∑ γ ∈ (compsOfWeight (compWeight β)).filter (fun γ ↦ α ∈ pieriShapes γ m.val),
        immaculateKostka γ β := by
  let K := mkPNat (β.length + 1) (Nat.succ_pos _)
  let idxSet := (compsOfWeight (compWeight β)).filter (fun γ ↦ α ∈ pieriShapes γ m.val)
  have hltK {γ : List ℕ+} {T₀ : ImmaculateTableau γ} (hT₀ : HasContent T₀ β)
      (d : immaculateDiagram γ) : T₀ d < K := by
    have hlt := apply_val_sub_one_lt_of_hasContent hT₀ d
    change (T₀ d).val < β.length + 1; have := (T₀ d).pos; omega
  have hmem_iff (γ) (hp : α ∈ pieriShapes γ m.val) (T₀ : ImmaculateTableau γ)
      (hK : ∀ d, T₀ d < K) (p : ℕ × ℕ) : p ∈ immaculateDiagram γ ↔
        ∃ hpα : p ∈ immaculateDiagram α, extendPieriTableau hp T₀ K hK ⟨p, hpα⟩ < K :=
    ⟨fun hpγ ↦ ⟨immaculateDiagram_subset_of_mem_pieriShapes hp hpγ,
      by simp [hpγ, hK ⟨p, hpγ⟩]⟩,
      fun ⟨_, hlt⟩ ↦ by by_contra hnm; simp [hnm] at hlt⟩
  simp only [immaculateKostka_def]; rw [← Finset.sum_coe_sort idxSet, ← Fintype.card_sigma]
  refine (Fintype.card_of_bijective (f := fun (x : Σ γ : idxSet,
      {T₀ : ImmaculateTableau γ.val // HasContent T₀ β}) ↦
    let hpieri := (Finset.mem_filter.mp x.1.property).2
    ⟨extendPieriTableau hpieri x.2.val K (hltK x.2.property),
      (hasContent_extendPieriTableau_iff hpieri x.2.val
          (hltK x.2.property)).mpr x.2.property⟩) ⟨?_, ?_⟩).symm
  · rintro ⟨⟨γ₁, hγ₁⟩, ⟨T₁, hT₁⟩⟩ ⟨⟨γ₂, hγ₂⟩, ⟨T₂, hT₂⟩⟩ heq
    have hfn := DFunLike.congr_fun (congrArg Subtype.val heq)
    have hγeq : γ₁ = γ₂ := immaculateDiagram_injective <| by
      ext p; rw [hmem_iff γ₁ (Finset.mem_filter.mp hγ₁).2 T₁ (hltK hT₁),
        hmem_iff γ₂ (Finset.mem_filter.mp hγ₂).2 T₂ (hltK hT₂)]; simp_rw [hfn]
    subst hγeq
    refine Sigma.ext (Subtype.ext rfl) (heq_of_eq (Subtype.ext (DFunLike.ext _ _ fun d ↦ ?_)))
    have hsub₁ := immaculateDiagram_subset_of_mem_pieriShapes (Finset.mem_filter.mp hγ₁).2
    simpa [d.property] using hfn ⟨d.val, hsub₁ d.property⟩
  · intro T
    have hbound (c : immaculateDiagram α) : T.val c ≤ K := by
      have hlt := apply_val_sub_one_lt_of_hasContent T.property c
      rw [List.length_append, List.length_singleton] at hlt
      change (T.val c).val ≤ β.length + 1; have := (T.val c).pos; omega
    let γ := stripMaxShape T.val K
    have hdiag := mem_immaculateDiagram_stripMaxShape hbound
    have hsub : immaculateDiagram γ ⊆ immaculateDiagram α := fun p hp ↦ ((hdiag p).mp hp).1
    have hmK : tableauWeight T.val K = m.val := by simpa [K, List.length_append] using T.property K
    have hcard_γ : compWeight γ + m.val = compWeight α := by
      rw [← card_immaculateDiagram, ← card_immaculateDiagram α, ← hmK, tableauWeight_apply]
      have heq_lt : immaculateDiagram γ = (Finset.univ.filter fun c : immaculateDiagram α ↦
          T.val c < K).map ⟨Subtype.val, Subtype.val_injective⟩ := by
        ext p; rw [hdiag]; simp only [mem_map, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨hp, hlt⟩ ↦ ⟨⟨p, hp⟩, hlt, rfl⟩, fun ⟨⟨q, hq⟩, hlt, he⟩ ↦ he ▸ ⟨hq, hlt⟩⟩
      rw [heq_lt, Finset.card_map, ← Fintype.card_coe (immaculateDiagram α), ← Finset.card_univ]
      have hcompl : (Finset.univ.filter fun c : immaculateDiagram α ↦ T.val c = K) =
          (Finset.univ.filter fun c : immaculateDiagram α ↦ ¬ T.val c < K) := by
        ext c; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h ↦ h ▸ lt_irrefl K, fun h ↦ le_antisymm (hbound c) (not_lt.mp h)⟩
      rw [hcompl, Finset.card_filter_add_card_filter_not]
    have hlen_b : γ.length ≤ α.length ∧ α.length ≤ γ.length + 1 := by
      simpa [γ, stripMaxShape] using posPrefix_length (List.ofFn fun r : Fin α.length ↦
        ((Finset.range (α.get r).val).filter fun c ↦ ∃ hc : c < (α.get r).val,
          T.val ⟨(r.val, c), mem_immaculateDiagram_iff.mpr ⟨r.isLt, hc⟩⟩ < K).card)
    have hpieri : α ∈ pieriShapes γ m.val := by
      refine mem_pieriShapes_iff.mpr ⟨hcard_γ.symm, hlen_b.1, hlen_b.2, fun i hi hi' ↦ ?_⟩
      by_contra hgt; push Not at hgt
      have hm := hsub ((mem_immaculateDiagram_iff (p := (i, (α.get ⟨i, hi'⟩).val))).mpr ⟨hi, hgt⟩)
      exact Nat.lt_irrefl _ (mem_immaculateDiagram_iff.mp hm).2
    let T₀ : ImmaculateTableau γ := ⟨fun d ↦ T.val ⟨d.val, hsub d.property⟩,
      fun _ _ h₁ h₂ hi ↦ T.val.firstCol_strictMono (hsub h₁) (hsub h₂) hi,
      fun _ _ _ h₁ h₂ hj ↦ T.val.row_mono (hsub h₁) (hsub h₂) hj⟩
    have hT₀_lt (d : immaculateDiagram γ) : T₀ d < K := ((hdiag d.val).mp d.property).2
    have hext : extendPieriTableau hpieri T₀ K hT₀_lt = T.val :=
      DFunLike.ext _ _ fun c ↦ by
        simp only [extendPieriTableau_apply]; split_ifs with hm
        exacts [rfl, le_antisymm (not_lt.mp fun hlt ↦ hm ((hdiag c.val).mpr ⟨c.property, hlt⟩))
            (hbound c)]
    have hT₀ : HasContent T₀ β :=
      (hasContent_extendPieriTableau_iff hpieri T₀ hT₀_lt).mp (hext.symm ▸ T.property)
    have hγ : γ ∈ idxSet := Finset.mem_filter.mpr
      ⟨mem_compsOfWeight_iff.mpr (compWeight_eq_of_hasContent hT₀), hpieri⟩
    exact ⟨⟨⟨γ, hγ⟩, ⟨T₀, hT₀⟩⟩, Subtype.ext hext⟩

section DualMonomialExpansion
variable {R : Type*} [CommRing R]

/-- **Complete-homogeneous-to-immaculate expansion via immaculate Kostka numbers**:
$H_\beta = \sum_{|\alpha| = |\beta|} K_{\alpha, \beta}\,\mathfrak{S}_\alpha$. -/
theorem HBasis_eq_sum_immaculateKostka_immaculateComp (β : List ℕ+) :
    (HBasis β : NSym R) =
      ∑ α ∈ compsOfWeight (compWeight β), (immaculateKostka α β : R) • immaculateComp α := by
  induction β using List.reverseRecOn with
  | nil => simp [compsOfWeight_zero, compWeight_nil, HBasis_nil]
  | append_singleton β m ih =>
      rw [← HBasis_mul, ih, Finset.sum_mul]
      simp_rw [smul_mul_assoc, immaculateComp_mul_HBasis_singleton, Finset.smul_sum]
      trans ∑ γ ∈ compsOfWeight (compWeight β),
          ∑ α ∈ compsOfWeight (compWeight (β ++ [m])),
            (if α ∈ pieriShapes γ m.val then (immaculateKostka γ β : R) else 0) •
              immaculateComp α
      · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
        simp_rw [ite_smul, zero_smul, ← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext α; simp only [mem_filter, mem_compsOfWeight_iff]
          exact ⟨fun h ↦ ⟨by rw [(mem_pieriShapes_iff.mp h).1, mem_compsOfWeight_iff.mp hγ,
            compWeight_append, compWeight_singleton], h⟩, fun h ↦ h.2⟩) fun _ _ ↦ rfl
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun α _ ↦ ?_
        simp_rw [ite_smul, zero_smul, ← Finset.sum_filter, ← Finset.sum_smul,
          immaculateKostka_append_singleton, Nat.cast_sum]

/-- **Monomial coefficients of dual immaculate quasisymmetric functions**:
$[M_\beta](\mathfrak{S}^*_\alpha) = K_{\alpha, \beta}$. -/
@[simp] theorem coeffM_dualImmaculate_eq_immaculateKostka (α β : List ℕ+) :
    coeffM β (dualImmaculate α : QSym R) = (immaculateKostka α β : R) := by
  rw [← nsymQSymPairing_HBasis_apply, HBasis_eq_sum_immaculateKostka_immaculateComp β, map_sum,
    LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul,
    nsymQSymPairing_immaculateComp_dualImmaculate, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [immaculateKostka_eq_zero_of_weight_ne (mt mem_compsOfWeight_iff.mpr h), Nat.cast_zero]

/-- **Monomial expansion of dual immaculate quasisymmetric functions**:
$\mathfrak{S}^*_\alpha = \sum_{|\beta| = |\alpha|} K_{\alpha, \beta}\,M_\beta$. -/
theorem dualImmaculate_eq_sum_immaculateKostka_monomialQSym (α : List ℕ+) :
    (dualImmaculate α : QSym R) =
      ∑ β ∈ compsOfWeight (compWeight α), (immaculateKostka α β : R) • monomialQSym β := by
  apply ext_coeffM; intro β; rw [coeffM_dualImmaculate_eq_immaculateKostka, map_sum]
  simp only [map_smul, smul_eq_mul, coeffM_monomialQSym, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [immaculateKostka_eq_zero_of_weight_ne (Ne.symm (mt mem_compsOfWeight_iff.mpr h)),
      Nat.cast_zero]

end DualMonomialExpansion

/-- Concrete off-diagonal Kostka witness: $K_{(2), (1, 1)} = 1$. -/
theorem immaculateKostka_two_one_one : immaculateKostka [(2 : ℕ+)] [(1 : ℕ+), 1] = 1 := by
  have h := congrArg (coeffM [(1 : ℕ+), 1]) (dualImmaculate_two_eq (R := ℤ))
  rw [coeffM_dualImmaculate_eq_immaculateKostka, map_add, coeffM_monomialQSym,
    coeffM_monomialQSym] at h
  exact Int.ofNat.inj (by simpa using h)

end NSym
