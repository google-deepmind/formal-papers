module

public import PaperLib.GroupTheory.GeometricGroupTheory.WordMetric
public import Mathlib.Data.List.Shortlex

/-!
# Shortlex-Minimal Words and the Shortlex Geodesic Normal Form

This module develops shortlex-minimal word representatives and the shortlex geodesic normal form
for monoids equipped with a linear order:
- **Shortlex order properties**: strict total order structure `Monoid.isStrictTotalOrder_shortlex`
  and left/right concatenation invariance `Monoid.shortlex_append_left_iff` and
  `Monoid.shortlex_append_right_iff` for `List.Shortlex (· < ·)`.
- **Shortlex-minimal words and canonical shortlex normal forms**: `Monoid.IsShortlexMinWord`,
  uniqueness, existence over finite subsets without assuming well-foundedness of the ambient linear
  order, `Monoid.shortlexWord`, `Monoid.IsShortlexGeodesic`, and the normal-form bijection
  `Monoid.shortlexGeodesicEquiv`.
- **Subword closure and nontrivial witnesses**: prefix, suffix, infix, `List.take`, and `List.drop`
  closure of `Monoid.IsShortlexGeodesic`, together with positive and negative witnesses over
  `Monoid.natZeroOneGenSet` in `Multiplicative ℕ`.

## Main declarations

- `Monoid.isStrictTotalOrder_shortlex`, `Monoid.shortlex_append_left_iff`,
  `Monoid.shortlex_append_right_iff`.
- `Monoid.IsShortlexMinWord`, `Monoid.IsShortlexMinWord.unique`,
  `Monoid.exists_isShortlexMinWord_of_mem_closure`, `Monoid.shortlexWord`,
  `Monoid.IsShortlexGeodesic`, `Monoid.shortlexGeodesicEquiv`.
- `Monoid.IsShortlexGeodesic.of_append_left`, `Monoid.IsShortlexGeodesic.of_append_right`,
  `Monoid.IsShortlexGeodesic.of_infix`, `Monoid.IsShortlexGeodesic.take`,
  `Monoid.IsShortlexGeodesic.drop`.
- `Monoid.isShortlexGeodesic_natZeroOneGenSet_one`,
  `Monoid.not_isShortlexGeodesic_natZeroOneGenSet_zero`.
-/

@[expose] public section

namespace Monoid

section ShortlexOrder
variable {Γ : Type*} [LinearOrder Γ]

private lemma lex_trans :
    ∀ {u v w : List Γ}, List.Lex (· < ·) u v → List.Lex (· < ·) v w → List.Lex (· < ·) u w
  | _, _, _, .nil, .cons _ | _, _, _, .nil, .rel _ => .nil
  | _, _, _, .rel h₁, .rel h₂ => .rel (h₁.trans h₂)
  | _, _, _, .rel h₁, .cons _ => .rel h₁
  | _, _, _, .cons _, .rel h₂ => .rel h₂
  | _, _, _, .cons h₁, .cons h₂ => .cons (lex_trans h₁ h₂)

private lemma shortlex_trans {u v w : List Γ}
    (huv : List.Shortlex (· < ·) u v) (hvw : List.Shortlex (· < ·) v w) :
    List.Shortlex (· < ·) u w := by
  rcases List.shortlex_def.mp huv with hlen₁ | ⟨hlen₁, hlex₁⟩ <;>
    rcases List.shortlex_def.mp hvw with hlen₂ | ⟨hlen₂, hlex₂⟩
  · exact .of_length_lt (hlen₁.trans hlen₂)
  · exact .of_length_lt (hlen₁.trans_eq hlen₂)
  · exact .of_length_lt (hlen₁.symm ▸ hlen₂)
  · exact .of_lex (hlen₁.trans hlen₂) (lex_trans hlex₁ hlex₂)

/-- Over a linearly ordered type $\Gamma$, `List.Shortlex (· < ·)` is a strict total order. -/
theorem isStrictTotalOrder_shortlex :
    IsStrictTotalOrder (List Γ) (List.Shortlex (· < ·)) where
  trichotomous := Std.Trichotomous.trichotomous
  irrefl := Std.Irrefl.irrefl
  trans _ _ _ := shortlex_trans

/-- Left concatenation preserves and reflects `List.Shortlex (· < ·)`. -/
@[simp] theorem shortlex_append_left_iff (x u v : List Γ) :
    List.Shortlex (· < ·) (x ++ u) (x ++ v) ↔ List.Shortlex (· < ·) u v := by
  induction x with
  | nil => simp
  | cons _ _ ih => rw [List.cons_append, List.cons_append, List.shortlex_cons_iff, ih]

private lemma lex_append_right_iff_of_length_eq :
    ∀ {u v : List Γ} (x : List Γ), u.length = v.length →
      (List.Lex (· < ·) (u ++ x) (v ++ x) ↔ List.Lex (· < ·) u v)
  | [], [], x, _ => iff_of_false
      (by rw [List.nil_append]; exact irrefl_of (List.Lex (· < ·)) x) (by intro h; cases h)
  | a :: us, b :: vs, x, hlen => by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact iff_of_true (List.Lex.rel hlt) (List.Lex.rel hlt)
    · rw [List.cons_append, List.cons_append, List.lex_cons_iff, List.lex_cons_iff]
      exact lex_append_right_iff_of_length_eq x (Nat.succ.inj hlen)
    · refine iff_of_false ?_ ?_ <;> intro h
      · rw [List.cons_append, List.cons_append] at h
        cases h with | rel h' => exact asymm hgt h' | cons _ => exact lt_irrefl a hgt
      · cases h with | rel h' => exact asymm hgt h' | cons _ => exact lt_irrefl a hgt

/-- Right concatenation preserves and reflects `List.Shortlex (· < ·)`. -/
@[simp] theorem shortlex_append_right_iff (u v x : List Γ) :
    List.Shortlex (· < ·) (u ++ x) (v ++ x) ↔ List.Shortlex (· < ·) u v := by
  rw [List.shortlex_def, List.shortlex_def, List.length_append, List.length_append,
    Nat.add_lt_add_iff_right, Nat.add_right_cancel_iff]
  exact or_congr_right (and_congr_right (lex_append_right_iff_of_length_eq x))

private lemma exists_shortlex_min_of_finset {S : Finset (List Γ)} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, ¬ List.Shortlex (· < ·) y m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | @insert a t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a,
        fun y hy ↦ Finset.mem_singleton.mp hy ▸ irrefl_of (List.Shortlex (· < ·)) a⟩
    · obtain ⟨m, hm, hmin⟩ := ih ht
      by_cases ham : List.Shortlex (· < ·) a m
      · exact ⟨a, Finset.mem_insert_self a t, fun y hy ↦ (Finset.mem_insert.mp hy).elim
          (by rintro rfl; exact irrefl_of (List.Shortlex (· < ·)) y)
          (fun hyt hya ↦ hmin y hyt (shortlex_trans hya ham))⟩
      · exact ⟨m, Finset.mem_insert_of_mem hm, fun y hy ↦
          (Finset.mem_insert.mp hy).elim (· ▸ ham) (hmin y)⟩

end ShortlexOrder

section ShortlexGeodesic
variable {Γ : Type*} [Monoid Γ] [LinearOrder Γ]

/-- A word $w$ over $O \subseteq \Gamma$ is shortlex-minimal for $g \in \Gamma$ if $w$ represents
$g$ over $O$ and no word $w'$ representing $g$ over $O$ satisfies $w' <_{\mathrm{sl}} w$. -/
def IsShortlexMinWord (O : Set Γ) (g : Γ) (w : List Γ) : Prop :=
  IsWordOver O w g ∧ ∀ w' : List Γ, IsWordOver O w' g → ¬ List.Shortlex (· < ·) w' w

/-- Definitional unfolding of `Monoid.IsShortlexMinWord`. -/
lemma isShortlexMinWord_def (O : Set Γ) (g : Γ) (w : List Γ) :
    IsShortlexMinWord O g w =
      (IsWordOver O w g ∧ ∀ w' : List Γ, IsWordOver O w' g → ¬ List.Shortlex (· < ·) w' w) := rfl

/-- Logical characterization of `Monoid.IsShortlexMinWord`. -/
@[grind =] lemma isShortlexMinWord_iff {O : Set Γ} {g : Γ} {w : List Γ} :
    IsShortlexMinWord O g w ↔
      IsWordOver O w g ∧ ∀ w' : List Γ, IsWordOver O w' g → ¬ List.Shortlex (· < ·) w' w := Iff.rfl

/-- Shortlex-minimal representatives for $g \in \Gamma$ over $O$ are unique. -/
theorem IsShortlexMinWord.unique {O : Set Γ} {g : Γ} {w₁ w₂ : List Γ}
    (h₁ : IsShortlexMinWord O g w₁) (h₂ : IsShortlexMinWord O g w₂) : w₁ = w₂ :=
  Std.Trichotomous.trichotomous w₁ w₂ (h₂.2 w₁ h₁.1) (h₁.2 w₂ h₂.1)

/-- Every shortlex-minimal word for $g$ over $O$ has length `Monoid.setWordLength O g`. -/
theorem IsShortlexMinWord.length_eq_setWordLength {O : Set Γ} {g : Γ} {w : List Γ}
    (hw : IsShortlexMinWord O g w) : w.length = setWordLength O g := by
  refine le_antisymm ?_ (setWordLength_le_length hw.1); by_contra! hlt
  obtain ⟨w', hw', hlen'⟩ := exists_isWordOver_length_eq_setWordLength hw.1.mem_closure
  exact hw.2 w' hw' (.of_length_lt (hlen' ▸ hlt))

/-- For a finite subset $O \subseteq \Gamma$, every $g \in \langle O \rangle_{\mathrm{mon}}$ admits
a shortlex-minimal word over $O$ without assuming well-foundedness of $<$ on $\Gamma$. -/
theorem exists_isShortlexMinWord_of_mem_closure {O : Set Γ} (hO : O.Finite)
    {g : Γ} (hg : g ∈ Submonoid.closure O) : ∃ w : List Γ, IsShortlexMinWord O g w := by
  classical
  let S := (finsetWordsOfLength hO.toFinset (setWordLength O g)).filter fun w ↦ w.prod = g
  obtain ⟨w₁, hw₁, hlen₁⟩ := exists_isWordOver_length_eq_setWordLength hg
  obtain ⟨w₀, hw₀S, hmin⟩ := exists_shortlex_min_of_finset (S := S) ⟨w₁, Finset.mem_filter.mpr
    ⟨mem_finsetWordsOfLength.mpr ⟨fun a ha ↦ hO.mem_toFinset.mpr (hw₁.1 a ha), hlen₁⟩, hw₁.2⟩⟩
  obtain ⟨hw₀_mem, hw₀_prod⟩ := Finset.mem_filter.mp hw₀S
  obtain ⟨hw₀_O, hw₀_len⟩ := mem_finsetWordsOfLength.mp hw₀_mem
  refine ⟨w₀, ⟨fun a ha ↦ hO.mem_toFinset.mp (hw₀_O a ha), hw₀_prod⟩, fun w' hw' hlt ↦ ?_⟩
  rcases List.shortlex_def.mp hlt with hlen_lt | ⟨hlen_eq, _⟩
  · exact ((setWordLength_le_length hw').trans_lt (hw₀_len ▸ hlen_lt)).false
  · exact hmin w' (Finset.mem_filter.mpr ⟨mem_finsetWordsOfLength.mpr
      ⟨fun a ha ↦ hO.mem_toFinset.mpr (hw'.1 a ha), hlen_eq.trans hw₀_len⟩, hw'.2⟩) hlt

/-- The canonical shortlex word $\mathrm{w}_{\mathrm{sl}}(O, g)$ of $g \in \Gamma$ over
$O \subseteq \Gamma$, returning the unique shortlex-minimal word when one exists and `[]`
otherwise. -/
noncomputable def shortlexWord (O : Set Γ) (g : Γ) : List Γ := by
  classical exact if hex : ∃ w, IsShortlexMinWord O g w then hex.choose else []

/-- Conditional choice characterization of `Monoid.shortlexWord`. -/
lemma shortlexWord_def (O : Set Γ) (g : Γ) [Decidable (∃ w, IsShortlexMinWord O g w)] :
    shortlexWord O g = if hex : ∃ w, IsShortlexMinWord O g w then hex.choose else [] := by
  rw [shortlexWord]; congr

/-- If $w$ is shortlex-minimal for $g$ over $O$, then `Monoid.shortlexWord O g = w`. -/
theorem shortlexWord_eq_of_isShortlexMinWord {O : Set Γ} {g : Γ} {w : List Γ}
    (hw : IsShortlexMinWord O g w) : shortlexWord O g = w := by
  classical rw [shortlexWord_def]; split_ifs with hex
  · exact hex.choose_spec.unique hw
  · exact (hex ⟨w, hw⟩).elim

/-- The canonical shortlex word of $1 \in \Gamma$ is `[]`. -/
@[simp, grind =] lemma shortlexWord_one (O : Set Γ) : shortlexWord O 1 = [] :=
  shortlexWord_eq_of_isShortlexMinWord ⟨IsWordOver.nil O, fun _ _ ↦ List.not_shortlex_nil_right⟩

/-- Every entry of `Monoid.shortlexWord O g` belongs to $O$. -/
lemma shortlexWord_mem_of_mem {O : Set Γ} {g a : Γ} (ha : a ∈ shortlexWord O g) : a ∈ O := by
  classical rw [shortlexWord_def] at ha; split_ifs at ha with hex
  · exact hex.choose_spec.1.1 a ha
  · exact (List.not_mem_nil ha).elim

/-- When $O$ is finite and $g \in \langle O \rangle_{\mathrm{mon}}$, `Monoid.shortlexWord O g` is
shortlex-minimal for $g$ over $O$. -/
theorem isShortlexMinWord_shortlexWord_of_mem_closure {O : Set Γ} (hO : O.Finite)
    {g : Γ} (hg : g ∈ Submonoid.closure O) : IsShortlexMinWord O g (shortlexWord O g) := by
  obtain ⟨w, hw⟩ := exists_isShortlexMinWord_of_mem_closure hO hg
  rwa [shortlexWord_eq_of_isShortlexMinWord hw]

/-- When $O$ is finite and $g \in \langle O \rangle_{\mathrm{mon}}$,
`(shortlexWord O g).prod = g`. -/
theorem shortlexWord_prod_of_mem_closure {O : Set Γ} (hO : O.Finite)
    {g : Γ} (hg : g ∈ Submonoid.closure O) : (shortlexWord O g).prod = g :=
  (isShortlexMinWord_shortlexWord_of_mem_closure hO hg).1.2

/-- When $O$ is a finite monoid generating set for $\Gamma$, `(shortlexWord O g).prod = g` for all
$g \in \Gamma$. -/
theorem shortlexWord_prod {O : Set Γ} (hO : O.Finite) (hgen : Submonoid.closure O = ⊤) (g : Γ) :
    (shortlexWord O g).prod = g :=
  shortlexWord_prod_of_mem_closure hO (hgen ▸ Submonoid.mem_top g)

/-- When $O$ is finite and $g \in \langle O \rangle_{\mathrm{mon}}$, the length of
`Monoid.shortlexWord O g` equals `Monoid.setWordLength O g`. -/
theorem shortlexWord_length_eq_setWordLength_of_mem_closure {O : Set Γ} (hO : O.Finite)
    {g : Γ} (hg : g ∈ Submonoid.closure O) : (shortlexWord O g).length = setWordLength O g :=
  (isShortlexMinWord_shortlexWord_of_mem_closure hO hg).length_eq_setWordLength

/-- When $O$ is finite and $g \in \langle O \rangle_{\mathrm{mon}}$, `Monoid.shortlexWord O g` is an
$O$-geodesic word. -/
theorem isGeodesicWord_shortlexWord_of_mem_closure {O : Set Γ} (hO : O.Finite)
    {g : Γ} (hg : g ∈ Submonoid.closure O) : IsGeodesicWord O (shortlexWord O g) := by
  refine ⟨fun _ ha ↦ shortlexWord_mem_of_mem ha, ?_⟩
  rw [shortlexWord_prod_of_mem_closure hO hg,
    shortlexWord_length_eq_setWordLength_of_mem_closure hO hg]

/-- When $O$ is a finite monoid generating set for $\Gamma$, `Monoid.shortlexWord O g` is an
$O$-geodesic word for every $g \in \Gamma$. -/
theorem isGeodesicWord_shortlexWord {O : Set Γ} (hO : O.Finite)
    (hgen : Submonoid.closure O = ⊤) (g : Γ) : IsGeodesicWord O (shortlexWord O g) :=
  isGeodesicWord_shortlexWord_of_mem_closure hO (hgen ▸ Submonoid.mem_top g)

/-- When $O$ is a finite monoid generating set for $\Gamma$, `Monoid.shortlexWord O` is
injective. -/
theorem shortlexWord_injective {O : Set Γ} (hO : O.Finite) (hgen : Submonoid.closure O = ⊤) :
    Function.Injective (shortlexWord O) := fun g₁ g₂ h ↦ by
  rw [← shortlexWord_prod hO hgen g₁, h, shortlexWord_prod hO hgen g₂]

/-- Membership in the shortlex geodesic language $\mathcal{L}_{\mathrm{sl}}(O)$: all entries of $w$
lie in $O$ and $w = \mathrm{w}_{\mathrm{sl}}(O, \prod w)$. -/
def IsShortlexGeodesic (O : Set Γ) (w : List Γ) : Prop :=
  (∀ a ∈ w, a ∈ O) ∧ w = shortlexWord O w.prod

/-- Definitional unfolding of `Monoid.IsShortlexGeodesic`. -/
lemma isShortlexGeodesic_def (O : Set Γ) (w : List Γ) :
    IsShortlexGeodesic O w = ((∀ a ∈ w, a ∈ O) ∧ w = shortlexWord O w.prod) := rfl

/-- Logical characterization of `Monoid.IsShortlexGeodesic`. -/
@[simp, grind =] lemma isShortlexGeodesic_iff {O : Set Γ} {w : List Γ} :
    IsShortlexGeodesic O w ↔ (∀ a ∈ w, a ∈ O) ∧ w = shortlexWord O w.prod := Iff.rfl

/-- Every entry of a shortlex geodesic over $O$ belongs to $O$. -/
lemma IsShortlexGeodesic.mem_of_mem {O : Set Γ} {w : List Γ}
    (hw : IsShortlexGeodesic O w) {a : Γ} (ha : a ∈ w) : a ∈ O := hw.1 a ha

/-- A shortlex geodesic $w$ over $O$ equals `Monoid.shortlexWord O w.prod`. -/
lemma IsShortlexGeodesic.shortlexWord_prod {O : Set Γ} {w : List Γ}
    (hw : IsShortlexGeodesic O w) : shortlexWord O w.prod = w := hw.2.symm

/-- Over a finite subset $O \subseteq \Gamma$, $w \in \mathcal{L}_{\mathrm{sl}}(O)$ holds iff $w$ is
shortlex-minimal for $\prod w$ over $O$. -/
theorem isShortlexGeodesic_iff_isShortlexMinWord {O : Set Γ} (hO : O.Finite) {w : List Γ} :
    IsShortlexGeodesic O w ↔ IsShortlexMinWord O w.prod w := by
  refine ⟨fun ⟨hwO, heq⟩ ↦ ?_,
    fun hmin ↦ ⟨hmin.1.1, (shortlexWord_eq_of_isShortlexMinWord hmin).symm⟩⟩
  have hmin := isShortlexMinWord_shortlexWord_of_mem_closure hO (IsWordOver.mem_closure ⟨hwO, rfl⟩)
  rwa [← heq] at hmin

/-- Over a finite subset $O \subseteq \Gamma$, $w \in \mathcal{L}_{\mathrm{sl}}(O)$ holds iff
$w \in O^*$ and no word $w' \in O^*$ with $\prod w' = \prod w$ satisfies $w' <_{\mathrm{sl}} w$. -/
theorem isShortlexGeodesic_iff_forall_not_shortlexLT {O : Set Γ} (hO : O.Finite) {w : List Γ} :
    IsShortlexGeodesic O w ↔
      (∀ a ∈ w, a ∈ O) ∧
        ∀ w' : List Γ, (∀ a ∈ w', a ∈ O) → w'.prod = w.prod → ¬ List.Shortlex (· < ·) w' w := by
  rw [isShortlexGeodesic_iff_isShortlexMinWord hO, isShortlexMinWord_iff]
  simp only [isWordOver_iff, and_imp, and_true]

/-- Over a finite subset $O \subseteq \Gamma$, every shortlex geodesic is an $O$-geodesic word. -/
theorem IsShortlexGeodesic.isGeodesicWord {O : Set Γ} (hO : O.Finite) {w : List Γ}
    (hw : IsShortlexGeodesic O w) : IsGeodesicWord O w := by
  have hgeo := isGeodesicWord_shortlexWord_of_mem_closure hO (IsWordOver.mem_closure ⟨hw.1, rfl⟩)
  rwa [hw.shortlexWord_prod] at hgeo

/-- Over a finite subset $O \subseteq \Gamma$, `setWordLength O w.prod = w.length` for any shortlex
geodesic $w$. -/
theorem IsShortlexGeodesic.setWordLength_prod {O : Set Γ} (hO : O.Finite) {w : List Γ}
    (hw : IsShortlexGeodesic O w) : setWordLength O w.prod = w.length :=
  (hw.isGeodesicWord hO).2.symm

/-- When $O$ is finite and $g \in \langle O \rangle_{\mathrm{mon}}$, `Monoid.shortlexWord O g` is a
shortlex geodesic. -/
theorem isShortlexGeodesic_shortlexWord_of_mem_closure {O : Set Γ} (hO : O.Finite)
    {g : Γ} (hg : g ∈ Submonoid.closure O) : IsShortlexGeodesic O (shortlexWord O g) :=
  ⟨fun _ ha ↦ shortlexWord_mem_of_mem ha, by rw [shortlexWord_prod_of_mem_closure hO hg]⟩

/-- When $O$ is a finite monoid generating set for $\Gamma$, `Monoid.shortlexWord O g` is a shortlex
geodesic for all $g \in \Gamma$. -/
theorem isShortlexGeodesic_shortlexWord {O : Set Γ} (hO : O.Finite)
    (hgen : Submonoid.closure O = ⊤) (g : Γ) : IsShortlexGeodesic O (shortlexWord O g) :=
  isShortlexGeodesic_shortlexWord_of_mem_closure hO (hgen ▸ Submonoid.mem_top g)

/-- Canonical normal-form bijection $\Gamma \simeq \{w : \mathrm{List}\,\Gamma //
\mathrm{IsShortlexGeodesic}\,O\,w\}$ for a finite monoid generating set $O \subseteq \Gamma$. -/
noncomputable def shortlexGeodesicEquiv {O : Set Γ} (hO : O.Finite)
    (hgen : Submonoid.closure O = ⊤) : Γ ≃ {w : List Γ // IsShortlexGeodesic O w} where
  toFun g := ⟨shortlexWord O g, isShortlexGeodesic_shortlexWord hO hgen g⟩
  invFun w := w.val.prod
  left_inv g := shortlexWord_prod hO hgen g
  right_inv w := Subtype.ext w.property.shortlexWord_prod

/-- Underlying list of `Monoid.shortlexGeodesicEquiv` at $g$ is `Monoid.shortlexWord O g`. -/
@[simp] lemma shortlexGeodesicEquiv_apply_coe {O : Set Γ} (hO : O.Finite)
    (hgen : Submonoid.closure O = ⊤) (g : Γ) :
    ((shortlexGeodesicEquiv hO hgen g : {w : List Γ // IsShortlexGeodesic O w}) : List Γ) =
      shortlexWord O g := rfl

/-- Inverse of `Monoid.shortlexGeodesicEquiv` evaluates `List.prod`. -/
@[simp] lemma shortlexGeodesicEquiv_symm_apply {O : Set Γ} (hO : O.Finite)
    (hgen : Submonoid.closure O = ⊤) (w : {w : List Γ // IsShortlexGeodesic O w}) :
    (shortlexGeodesicEquiv hO hgen).symm w = w.val.prod := rfl

/-- Prefix closure of the shortlex geodesic language over a finite subset $O \subseteq \Gamma$. -/
theorem IsShortlexGeodesic.of_append_left {O : Set Γ} (hO : O.Finite) {u v : List Γ}
    (h : IsShortlexGeodesic O (u ++ v)) : IsShortlexGeodesic O u := by
  rw [isShortlexGeodesic_iff_forall_not_shortlexLT hO] at h ⊢
  refine ⟨fun a ha ↦ h.1 a (List.mem_append_left v ha), fun u' hu'O hu'p hlt ↦ ?_⟩
  exact h.2 (u' ++ v) (fun a ha ↦ (List.mem_append.mp ha).elim (hu'O a)
    (fun ha₂ ↦ h.1 a (List.mem_append_right u ha₂)))
    (by rw [List.prod_append, List.prod_append, hu'p]) ((shortlex_append_right_iff u' u v).mpr hlt)

/-- Suffix closure of the shortlex geodesic language over a finite subset $O \subseteq \Gamma$. -/
theorem IsShortlexGeodesic.of_append_right {O : Set Γ} (hO : O.Finite) {u v : List Γ}
    (h : IsShortlexGeodesic O (u ++ v)) : IsShortlexGeodesic O v := by
  rw [isShortlexGeodesic_iff_forall_not_shortlexLT hO] at h ⊢
  refine ⟨fun a ha ↦ h.1 a (List.mem_append_right u ha), fun v' hv'O hv'p hlt ↦ ?_⟩
  exact h.2 (u ++ v') (fun a ha ↦ (List.mem_append.mp ha).elim
    (fun ha₁ ↦ h.1 a (List.mem_append_left v ha₁)) (hv'O a))
    (by rw [List.prod_append, List.prod_append, hv'p]) ((shortlex_append_left_iff u v' v).mpr hlt)

/-- Contiguous-subword closure of the shortlex geodesic language over a finite subset $O$. -/
theorem IsShortlexGeodesic.of_infix {O : Set Γ} (hO : O.Finite) {u v : List Γ}
    (hsub : u <:+: v) (hv : IsShortlexGeodesic O v) : IsShortlexGeodesic O u := by
  rcases hsub with ⟨s, t, rfl⟩; exact (hv.of_append_left hO).of_append_right hO

/-- Every prefix `w.take i` of a shortlex geodesic $w$ over a finite subset $O$ is a shortlex
geodesic. -/
theorem IsShortlexGeodesic.take {O : Set Γ} (hO : O.Finite) {w : List Γ}
    (h : IsShortlexGeodesic O w) (i : ℕ) : IsShortlexGeodesic O (w.take i) := by
  rw [← List.take_append_drop i w] at h; exact h.of_append_left hO

/-- Every suffix `w.drop i` of a shortlex geodesic $w$ over a finite subset $O$ is a shortlex
geodesic. -/
theorem IsShortlexGeodesic.drop {O : Set Γ} (hO : O.Finite) {w : List Γ}
    (h : IsShortlexGeodesic O w) (i : ℕ) : IsShortlexGeodesic O (w.drop i) := by
  rw [← List.take_append_drop i w] at h; exact h.of_append_right hO

end ShortlexGeodesic

section ShortlexWitnesses

/-- Positive witness: `[Multiplicative.ofAdd 1]` belongs to the shortlex geodesic language over
`Monoid.natZeroOneGenSet`. -/
theorem isShortlexGeodesic_natZeroOneGenSet_one :
    IsShortlexGeodesic natZeroOneGenSet [Multiplicative.ofAdd 1] := by
  rw [isShortlexGeodesic_iff_isShortlexMinWord finite_natZeroOneGenSet, List.prod_singleton]
  refine ⟨IsWordOver.singleton (by simp), fun w' hw' hlt ↦ ?_⟩
  rcases List.shortlex_def.mp hlt with hlen_lt | ⟨hlen_eq, hlex⟩
  · have h1 := hw'.2
    rw [List.eq_nil_of_length_eq_zero (Nat.lt_one_iff.mp hlen_lt), List.prod_nil, ← ofAdd_zero]
      at h1
    exact Nat.zero_ne_one (Multiplicative.ofAdd.injective h1)
  · cases w' with
    | nil => simp at hlen_eq
    | cons a l =>
      have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj hlen_eq)
      subst hl; have ha : a = Multiplicative.ofAdd 1 := by simpa using hw'.2
      subst ha; exact irrefl_of (List.Lex (· < ·)) [Multiplicative.ofAdd 1] hlex

/-- Negative witness: `[Multiplicative.ofAdd 0]` does not belong to the shortlex geodesic language
over `Monoid.natZeroOneGenSet`. -/
theorem not_isShortlexGeodesic_natZeroOneGenSet_zero :
    ¬ IsShortlexGeodesic natZeroOneGenSet [Multiplicative.ofAdd 0] := fun h ↦ by
  have heq := h.2; rw [List.prod_singleton, ofAdd_zero, shortlexWord_one] at heq
  exact List.cons_ne_nil _ _ heq

/-- Positive witness for `Monoid.IsShortlexMinWord` over `Monoid.natZeroOneGenSet` in
`Multiplicative ℕ`. -/
theorem isShortlexMinWord_natZeroOneGenSet_one :
    IsShortlexMinWord natZeroOneGenSet (Multiplicative.ofAdd 1) [Multiplicative.ofAdd 1] := by
  simpa only [isShortlexGeodesic_iff_isShortlexMinWord finite_natZeroOneGenSet,
    List.prod_singleton] using isShortlexGeodesic_natZeroOneGenSet_one

/-- Negative witness for `Monoid.IsShortlexMinWord` over `Monoid.natZeroOneGenSet` in
`Multiplicative ℕ`. -/
theorem not_isShortlexMinWord_natZeroOneGenSet_zero :
    ¬ IsShortlexMinWord natZeroOneGenSet (Multiplicative.ofAdd 0) [Multiplicative.ofAdd 0] := by
  simpa only [isShortlexGeodesic_iff_isShortlexMinWord finite_natZeroOneGenSet,
    List.prod_singleton] using not_isShortlexGeodesic_natZeroOneGenSet_zero

end ShortlexWitnesses

end Monoid

end
