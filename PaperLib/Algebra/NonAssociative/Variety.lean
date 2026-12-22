module

public import PaperLib.Algebra.NonAssociative.Alternative
public import PaperLib.Algebra.NonAssociative.Leibniz.Right
public import PaperLib.CategoryTheory.RegularCategory.Protomodular
public import Mathlib.Algebra.FreeNonUnitalNonAssocAlgebra
public import Mathlib.CategoryTheory.Limits.FullSubcategory

/-!
# Varieties of Non-Associative Algebras and Polynomial Identities

Free non-associative words and polynomials over commutative rings, homogeneity, multilinearity,
polynomial identities, Birkhoff closure, `NonAssocAlgCat R` and `NonAssocVarietyCat R I` with
limits and pointed-protomodularity, standard varieties (`AbAlg`, `Com`, `ACom`, `Assoc`, `CAssoc`,
`Alt` with octonion witness, `Lie` and operadic `Lie`, `JJord`, `ACAAssoc`, `Leib`, `BoolRng`,
`Nil_k`), and nontrivial polynomial witnesses.

## Main declarations

- `FreeMagma.wordType`, `FreeMagma.varCount`, `FreeMagma.degree`, `FreeMagma.IsMultilinear`
- `FreeNonUnitalNonAssocAlgebra.support`, `IsMonomial`, `degree`, `IsHomogeneous`, `IsMultilinear`,
  `eval`, `SatisfiesIdentity`, `SatisfiesIdentities`, `IsHomogeneousSet`, `IsOperadicSet`,
  `IsQuadraticSet`
- `NonAssocAlgCat`, `NonAssocAlgCat.isProtomodular`, `varietyObjProp`, `NonAssocVarietyCat`,
  `NonAssocVarietyCat.forgetToAlg`, `NonAssocVarietyCat.isProtomodular`
- `FreeNonUnitalNonAssocAlgebra.abAlgIdentities`, `comIdentities`, `acomIdentities`,
  `assocIdentities`, `cassocIdentities`, `altIdentities`, `lieIdentities`, `lieOperadicIdentities`,
  `jacobiJordanIdentities`, `acaAssocIdentities`, `rightLeibnizIdentities`, `boolRngIdentities`,
  `nilpotentIdentities`

## References

* Taoufik Chtioui, Sami Mabrouk, Abdenacer Makhlouf, *Jacobi-Jordan conformal algebras: Basics,
  Constructions and related structures*, arXiv:2401.02206 (2024) (source licensed under CC BY
  4.0).
-/

@[expose] public section
open scoped MonoidAlgebra

/-! ### 1. Non-associative words, polynomials, homogeneity, multilinearity, and identities -/

namespace FreeMagma
variable {S : Type*}
/-- Multi-degree `S →₀ ℕ` of a word `w : FreeMagma S`, counting occurrences of each variable. -/
noncomputable def wordType : FreeMagma S → (S →₀ ℕ)
  | .of s => Finsupp.single s 1 | w₁ * w₂ => wordType w₁ + wordType w₂

@[simp, grind =] theorem wordType_of (s : S) : wordType (of s) = Finsupp.single s 1 := rfl

@[simp, grind =] theorem wordType_mul (w₁ w₂ : FreeMagma S) :
    wordType (w₁ * w₂) = wordType w₁ + wordType w₂ := rfl

/-- Number of occurrences of a variable `s : S` in a non-associative word `w : FreeMagma S`. -/
noncomputable def varCount (w : FreeMagma S) (s : S) : ℕ := wordType w s

theorem varCount_def (w : FreeMagma S) (s : S) : varCount w s = wordType w s := rfl

@[simp, grind =] theorem varCount_of_self (s : S) : varCount (of s) s = 1 := Finsupp.single_eq_same

theorem varCount_of_ne {s t : S} (h : s ≠ t) : varCount (of s) t = 0 :=
  Finsupp.single_eq_of_ne h.symm

@[simp] theorem varCount_of [DecidableEq S] (s t : S) :
    varCount (of s) t = if s = t then 1 else 0 := by
  by_cases h : s = t; · subst h; simp
  · simp [h, varCount_of_ne h]

@[simp, grind =] theorem varCount_mul (w₁ w₂ : FreeMagma S) (s : S) :
    varCount (w₁ * w₂) s = varCount w₁ s + varCount w₂ s := rfl

/-- Total degree of a word `w : FreeMagma S` (`1` on generators, additive on `*`). -/
def degree : FreeMagma S → ℕ | .of _ => 1 | w₁ * w₂ => degree w₁ + degree w₂

@[simp, grind =] theorem degree_of (s : S) : degree (of s) = 1 := rfl

@[simp, grind =] theorem degree_mul (w₁ w₂ : FreeMagma S) :
    degree (w₁ * w₂) = degree w₁ + degree w₂ := rfl

/-- The degree of a free-magma word agrees with its length. -/
theorem degree_eq_length (w : FreeMagma S) : w.degree = w.length := by induction w <;> simp [*]

/-- Every free-magma word has strictly positive degree. -/
theorem degree_pos (w : FreeMagma S) : 0 < w.degree := w.degree_eq_length ▸ w.length_pos

/-- Summing the entries of `w.wordType` recovers `w.degree`. -/
theorem sum_wordType_eq_degree (w : FreeMagma S) : w.wordType.sum (fun _ n ↦ n) = w.degree := by
  induction w with
  | ih1 _ => simp
  | ih2 _ _ ih₁ ih₂ =>
    rw [wordType_mul, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), ih₁, ih₂, degree_mul]

/-- Over a finite variable set, summing `w.varCount` over all variables equals `w.degree`. -/
theorem sum_varCount_eq_degree [Fintype S] (w : FreeMagma S) :
    ∑ s : S, w.varCount s = w.degree := by
  rw [← sum_wordType_eq_degree, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; rfl

/-- A word `w : FreeMagma (Fin k)` is multilinear if each variable `i : Fin k` occurs once. -/
def IsMultilinear {k : ℕ} (w : FreeMagma (Fin k)) : Prop := ∀ i : Fin k, w.varCount i = 1

@[simp, grind =] theorem isMultilinear_iff {k : ℕ} {w : FreeMagma (Fin k)} :
    w.IsMultilinear ↔ ∀ i : Fin k, w.varCount i = 1 := Iff.rfl

/-- Any two multilinear words in `Fin k` have equal `wordType`. -/
theorem IsMultilinear.wordType_eq {k : ℕ} {w₁ w₂ : FreeMagma (Fin k)}
    (h₁ : w₁.IsMultilinear) (h₂ : w₂.IsMultilinear) : w₁.wordType = w₂.wordType := by
  ext i; exact (h₁ i).trans (h₂ i).symm

/-- A multilinear word in `Fin k` has degree `k`. -/
theorem IsMultilinear.degree_eq {k : ℕ} {w : FreeMagma (Fin k)} (hw : w.IsMultilinear) :
    w.degree = k := by
  rw [← sum_varCount_eq_degree]
  simp only [hw _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

private lemma varCount_map_castAdd {m n : ℕ} (u : FreeMagma (Fin m)) (i : Fin (m + n)) :
    (map (Fin.castAdd n) u).varCount i = if h : i.val < m then u.varCount ⟨i.val, h⟩ else 0 := by
  induction u with
  | ih1 s =>
    by_cases h : i.val < m; · simp [h, Fin.ext_iff]
    · simp only [h, ↓reduceDIte, map_of]; exact varCount_of_ne fun heq ↦ h (heq ▸ s.isLt)
  | ih2 _ _ ih₁ ih₂ => rw [map_mul, varCount_mul, ih₁, ih₂]; split_ifs <;> simp

private lemma varCount_map_natAdd {m n : ℕ} (u : FreeMagma (Fin n)) (i : Fin (m + n)) :
    (map (Fin.natAdd m) u).varCount i =
      if h : i.val < m then 0 else u.varCount ⟨i.val - m, by omega⟩ := by
  induction u with
  | ih1 s =>
    by_cases h : i.val < m
    · simp only [h, ↓reduceDIte, map_of]
      exact varCount_of_ne fun heq ↦ by have := congr_arg Fin.val heq; dsimp at this; omega
    · simp only [h, ↓reduceDIte, map_of, varCount_of, Fin.ext_iff, Fin.val_natAdd]
      split_ifs <;> omega
  | ih2 _ _ ih₁ ih₂ => rw [map_mul, varCount_mul, ih₁, ih₂]; split_ifs <;> simp

/-- Every word `w : FreeMagma S` of degree `n` is the relabeling of a multilinear word in
`Fin n`. -/
theorem exists_multilinear_map_eq_of_degree_eq {n : ℕ} (w : FreeMagma S) (hn : w.degree = n) :
    ∃ (u : FreeMagma (Fin n)) (f : Fin n → S), u.IsMultilinear ∧ map f u = w := by
  induction w generalizing n with
  | ih1 s =>
    rw [degree_of] at hn; subst hn; exact ⟨of 0, fun _ ↦ s, fun i ↦ by fin_cases i; simp, rfl⟩
  | ih2 w₁ w₂ ih₁ ih₂ =>
    rw [degree_mul] at hn; subst hn
    obtain ⟨u₁, f₁, hu₁, h₁⟩ := ih₁ rfl; obtain ⟨u₂, f₂, hu₂, h₂⟩ := ih₂ rfl
    refine ⟨map (Fin.castAdd w₂.degree) u₁ * map (Fin.natAdd w₁.degree) u₂, Fin.addCases f₁ f₂,
      fun i ↦ by
        rw [varCount_mul, varCount_map_castAdd, varCount_map_natAdd]
        split_ifs <;> simp [hu₁ _, hu₂ _], ?_⟩
    have e₁ : map (Fin.addCases f₁ f₂) (map (Fin.castAdd w₂.degree) u₁) = w₁ :=
      (DFunLike.congr_fun (f := (map (Fin.addCases f₁ f₂)).comp (map (Fin.castAdd w₂.degree)))
        (g := map f₁) (by ext; simp) u₁).trans h₁
    have e₂ : map (Fin.addCases f₁ f₂) (map (Fin.natAdd w₁.degree) u₂) = w₂ :=
      (DFunLike.congr_fun (f := (map (Fin.addCases f₁ f₂)).comp (map (Fin.natAdd w₁.degree)))
        (g := map f₂) (by ext; simp) u₂).trans h₂
    rw [map_mul, e₁, e₂]
end FreeMagma

namespace FreeNonUnitalNonAssocAlgebra
section Semiring
variable {R S : Type*} [Semiring R]
private lemma of_eq_single (s : S) :
    (of R s : FreeNonUnitalNonAssocAlgebra R S) = MonoidAlgebra.single (FreeMagma.of s) 1 := rfl

private lemma single_mul_single (w₁ w₂ : FreeMagma S) (c₁ c₂ : R) :
    (MonoidAlgebra.single w₁ c₁ : FreeNonUnitalNonAssocAlgebra R S) *
      MonoidAlgebra.single w₂ c₂ = MonoidAlgebra.single (w₁ * w₂) (c₁ * c₂) :=
  MonoidAlgebra.single_mul_single w₁ w₂ c₁ c₂

/-- Support `Finset (FreeMagma S)` of `p : FreeNonUnitalNonAssocAlgebra R S`. -/
def support (p : FreeNonUnitalNonAssocAlgebra R S) : Finset (FreeMagma S) := p.coeff.support

theorem support_def (p : FreeNonUnitalNonAssocAlgebra R S) : support p = p.coeff.support := rfl

@[simp, grind =] theorem mem_support_iff {p : FreeNonUnitalNonAssocAlgebra R S} {w : FreeMagma S} :
    w ∈ support p ↔ p.coeff w ≠ 0 := Finsupp.mem_support_iff

@[simp] theorem support_zero : support (0 : FreeNonUnitalNonAssocAlgebra R S) = ∅ :=
  Finsupp.support_zero

@[simp] theorem support_eq_empty_iff {p : FreeNonUnitalNonAssocAlgebra R S} :
    support p = ∅ ↔ p = 0 := by
  rw [support_def, Finsupp.support_eq_empty, MonoidAlgebra.coeff_eq_zero]

theorem support_nonempty_iff {p : FreeNonUnitalNonAssocAlgebra R S} :
    (support p).Nonempty ↔ p ≠ 0 := by
  rw [← Finset.ne_empty_iff_nonempty, not_iff_not, support_eq_empty_iff]

/-- Support of a nonzero single-word polynomial `{w}`. -/
theorem support_single {w : FreeMagma S} {c : R} (hc : c ≠ 0) :
    support (MonoidAlgebra.single w c) = {w} := Finsupp.support_single w hc

@[simp] theorem support_of [Nontrivial R] (s : S) : support (of R s) = {FreeMagma.of s} :=
  support_single one_ne_zero

/-- Words in `support (p + q)` lie in `support p` or `support q`. -/
theorem mem_support_add {p q : FreeNonUnitalNonAssocAlgebra R S} {w : FreeMagma S}
    (hw : w ∈ support (p + q)) : w ∈ support p ∨ w ∈ support q := by
  classical exact Finset.mem_union.mp (Finsupp.support_add hw)

private lemma mem_support_single_add_single {w₁ w₂ w : FreeMagma S} {c₁ c₂ : R} (hne : w₁ ≠ w₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    w ∈ support (MonoidAlgebra.single w₁ c₁ + MonoidAlgebra.single w₂ c₂) ↔ w = w₁ ∨ w = w₂ := by
  classical simp only [mem_support_iff, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single]
  by_cases h1 : w₁ = w; · subst h1; simp [hne.symm, hc₁]
  · by_cases h2 : w₂ = w; · subst h2; simp [h1, hc₂]
    · simp [Ne.symm h1, Ne.symm h2]

/-- A non-associative polynomial `p` is a monomial if `p ≠ 0` and `p = single w c`. -/
def IsMonomial (p : FreeNonUnitalNonAssocAlgebra R S) : Prop :=
  p ≠ 0 ∧ ∃ c : R, ∃ w : FreeMagma S, p = MonoidAlgebra.single w c

@[grind =] theorem isMonomial_iff {p : FreeNonUnitalNonAssocAlgebra R S} :
    IsMonomial p ↔ p ≠ 0 ∧ ∃ c : R, ∃ w : FreeMagma S, p = MonoidAlgebra.single w c := Iff.rfl

@[simp] theorem not_isMonomial_zero : ¬ IsMonomial (0 : FreeNonUnitalNonAssocAlgebra R S) :=
  fun h ↦ h.1 rfl

/-- Every single-word polynomial with nonzero coefficient is a monomial. -/
theorem isMonomial_single {w : FreeMagma S} {c : R} (hc : c ≠ 0) :
    IsMonomial (MonoidAlgebra.single w c) :=
  ⟨fun h ↦ hc (by simpa using congr_arg (fun q ↦ MonoidAlgebra.coeff q w) h), c, w, rfl⟩

private lemma not_isMonomial_of_mem_support_ne {p : FreeNonUnitalNonAssocAlgebra R S}
    {w₁ w₂ : FreeMagma S} (h₁ : w₁ ∈ support p) (h₂ : w₂ ∈ support p) (hne : w₁ ≠ w₂) :
    ¬ IsMonomial p := fun ⟨_, _, _, hp⟩ ↦ by
  subst hp; exact hne ((Finset.mem_singleton.mp (Finsupp.support_single_subset h₁)).trans
    (Finset.mem_singleton.mp (Finsupp.support_single_subset h₂)).symm)

/-- Degree of `p`, defined as the supremum of degrees of words in `support p` (`0` on `0`). -/
def degree (p : FreeNonUnitalNonAssocAlgebra R S) : ℕ := (support p).sup FreeMagma.degree

theorem degree_def (p : FreeNonUnitalNonAssocAlgebra R S) :
    degree p = (support p).sup FreeMagma.degree := rfl

@[simp] theorem degree_zero : degree (0 : FreeNonUnitalNonAssocAlgebra R S) = 0 := by
  simp [degree_def]

/-- Degree of `single w c` for `c ≠ 0` equals `w.degree`. -/
theorem degree_single_of_ne_zero {w : FreeMagma S} {c : R} (hc : c ≠ 0) :
    degree (MonoidAlgebra.single w c) = w.degree := by
  rw [degree_def, support_single hc, Finset.sup_singleton]

@[simp] theorem degree_of [Nontrivial R] (s : S) : degree (of R s) = 1 := by
  rw [of_eq_single, degree_single_of_ne_zero one_ne_zero, FreeMagma.degree_of]

theorem degree_pos_iff {p : FreeNonUnitalNonAssocAlgebra R S} : 0 < degree p ↔ p ≠ 0 := by
  rw [← support_nonempty_iff]
  exact ⟨fun h ↦ Finset.nonempty_of_ne_empty fun he ↦ by simp [degree_def, he] at h,
    fun ⟨w, hw⟩ ↦ lt_of_lt_of_le w.degree_pos (Finset.le_sup hw)⟩

private lemma degree_single_add_single {w₁ w₂ : FreeMagma S} {c₁ c₂ : R} (hne : w₁ ≠ w₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    degree (MonoidAlgebra.single w₁ c₁ + MonoidAlgebra.single w₂ c₂) = max w₁.degree w₂.degree := by
  refine le_antisymm (Finset.sup_le fun w hw ↦ ?_) (max_le
    (Finset.le_sup ((mem_support_single_add_single hne hc₁ hc₂).mpr (Or.inl rfl)))
    (Finset.le_sup ((mem_support_single_add_single hne hc₁ hc₂).mpr (Or.inr rfl))))
  rcases (mem_support_single_add_single hne hc₁ hc₂).mp hw with rfl | rfl
  exacts [le_max_left _ _, le_max_right _ _]

/-- `p` is homogeneous if all words in `support p` share a common `wordType`. -/
def IsHomogeneous (p : FreeNonUnitalNonAssocAlgebra R S) : Prop :=
  ∃ τ : S →₀ ℕ, ∀ w ∈ support p, w.wordType = τ

@[grind =] theorem isHomogeneous_iff {p : FreeNonUnitalNonAssocAlgebra R S} :
    IsHomogeneous p ↔ ∃ τ : S →₀ ℕ, ∀ w ∈ support p, w.wordType = τ := Iff.rfl

@[simp] theorem isHomogeneous_zero : IsHomogeneous (0 : FreeNonUnitalNonAssocAlgebra R S) :=
  ⟨0, by simp⟩

/-- Every single-word polynomial is homogeneous. -/
theorem isHomogeneous_single (w : FreeMagma S) (c : R) :
    IsHomogeneous (MonoidAlgebra.single w c) :=
  ⟨w.wordType, fun _ hu ↦ by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)]⟩

/-- `p` in `Fin k` is multilinear if every word in `support p` is multilinear. -/
def IsMultilinear {k : ℕ} (p : FreeNonUnitalNonAssocAlgebra R (Fin k)) : Prop :=
  ∀ w ∈ support p, w.IsMultilinear

@[grind =] theorem isMultilinear_iff {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)} :
    IsMultilinear p ↔ ∀ w ∈ support p, w.IsMultilinear := Iff.rfl

@[simp] theorem isMultilinear_zero {k : ℕ} :
    IsMultilinear (0 : FreeNonUnitalNonAssocAlgebra R (Fin k)) := by simp [isMultilinear_iff]

/-- `single w c` is multilinear whenever `w` is multilinear. -/
theorem isMultilinear_single {k : ℕ} {w : FreeMagma (Fin k)} (hw : w.IsMultilinear) (c : R) :
    IsMultilinear (MonoidAlgebra.single w c) :=
  fun _ hu ↦ Finset.mem_singleton.mp (Finsupp.support_single_subset hu) ▸ hw

/-- Multilinearity is closed under addition. -/
theorem IsMultilinear.add {k : ℕ} {p q : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p + q) :=
  fun w hw ↦ (mem_support_add hw).elim (hp w) (hq w)

/-- Multilinearity is closed under scalar multiplication. -/
theorem IsMultilinear.smul {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) (c : R) : IsMultilinear (c • p) :=
  fun w hw ↦ hp w (Finsupp.support_smul hw)

/-- Multilinearity is closed under finite sums. -/
theorem isMultilinear_sum {ι : Type*} {k : ℕ} (s : Finset ι)
    (f : ι → FreeNonUnitalNonAssocAlgebra R (Fin k)) (hf : ∀ i ∈ s, IsMultilinear (f i)) :
    IsMultilinear (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- Every multilinear polynomial is homogeneous. -/
theorem IsMultilinear.isHomogeneous {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) : IsHomogeneous p :=
  ⟨Finsupp.equivFunOnFinite.symm (fun _ ↦ 1), fun w hw ↦ by ext i; exact hp w hw i⟩

/-- Every nonzero multilinear polynomial in `Fin k` has degree `k`. -/
theorem IsMultilinear.degree_eq {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) (hne : p ≠ 0) : degree p = k := by
  obtain ⟨w₀, hw₀⟩ := support_nonempty_iff.mpr hne
  exact le_antisymm (Finset.sup_le fun w hw ↦ (hp w hw).degree_eq.le)
    ((hp w₀ hw₀).degree_eq.symm.trans_le (Finset.le_sup hw₀))
end Semiring

section EvalAndIdentities
variable {R S : Type*} [CommRing R]
@[simp] theorem support_neg (p : FreeNonUnitalNonAssocAlgebra R S) : support (-p) = support p := by
  ext w; simp [mem_support_iff]

private lemma mem_support_single_sub_single {w₁ w₂ w : FreeMagma S} {c₁ c₂ : R} (hne : w₁ ≠ w₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    w ∈ support (MonoidAlgebra.single w₁ c₁ - MonoidAlgebra.single w₂ c₂) ↔ w = w₁ ∨ w = w₂ := by
  rw [sub_eq_add_neg, ← MonoidAlgebra.single_neg]
  exact mem_support_single_add_single hne hc₁ (neg_ne_zero.mpr hc₂)

private lemma degree_single_sub_single {w₁ w₂ : FreeMagma S} {c₁ c₂ : R} (hne : w₁ ≠ w₂)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    degree (MonoidAlgebra.single w₁ c₁ - MonoidAlgebra.single w₂ c₂) = max w₁.degree w₂.degree := by
  rw [sub_eq_add_neg, ← MonoidAlgebra.single_neg]
  exact degree_single_add_single hne hc₁ (neg_ne_zero.mpr hc₂)

/-- Multilinearity is closed under negation. -/
theorem IsMultilinear.neg {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) : IsMultilinear (-p) := fun w hw ↦ hp w (support_neg p ▸ hw)

/-- Multilinearity is closed under subtraction. -/
theorem IsMultilinear.sub {k : ℕ} {p q : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) (hq : IsMultilinear q) : IsMultilinear (p - q) :=
  sub_eq_add_neg p q ▸ hp.add hq.neg

section EvalSimp
variable {A B : Type*} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
/-- Evaluate `p : FreeNonUnitalNonAssocAlgebra R S` at `a : S → A` in a non-associative algebra. -/
noncomputable def eval (a : S → A) (p : FreeNonUnitalNonAssocAlgebra R S) : A := lift R a p

theorem eval_def (a : S → A) (p : FreeNonUnitalNonAssocAlgebra R S) : eval a p = lift R a p := rfl

@[simp, grind =] theorem eval_of (a : S → A) (s : S) : eval a (of R s) = a s := lift_of_apply R a s

@[simp] theorem eval_zero (a : S → A) : eval a (0 : FreeNonUnitalNonAssocAlgebra R S) = 0 :=
  map_zero (lift R a)

@[simp] theorem eval_add (a : S → A) (p q : FreeNonUnitalNonAssocAlgebra R S) :
    eval a (p + q) = eval a p + eval a q := map_add (lift R a) p q

@[simp] theorem eval_neg (a : S → A) (p : FreeNonUnitalNonAssocAlgebra R S) :
    eval a (-p) = -eval a p := map_neg (lift R a) p

@[simp] theorem eval_sub (a : S → A) (p q : FreeNonUnitalNonAssocAlgebra R S) :
    eval a (p - q) = eval a p - eval a q := map_sub (lift R a) p q

@[simp] theorem eval_smul (a : S → A) (c : R) (p : FreeNonUnitalNonAssocAlgebra R S) :
    eval a (c • p) = c • eval a p := map_smul (lift R a) c p

@[simp] theorem eval_mul (a : S → A) (p q : FreeNonUnitalNonAssocAlgebra R S) :
    eval a (p * q) = eval a p * eval a q := map_mul (lift R a) p q

@[simp] theorem eval_sum {ι : Type*} (s : Finset ι) (a : S → A)
    (f : ι → FreeNonUnitalNonAssocAlgebra R S) :
    eval a (∑ i ∈ s, f i) = ∑ i ∈ s, eval a (f i) := map_sum (lift R a) f s

@[simp] theorem eval_single (a : S → A) (w : FreeMagma S) (c : R) :
    eval a (MonoidAlgebra.single w c) = c • FreeMagma.lift a w := by
  have hs : (MonoidAlgebra.single w c : FreeNonUnitalNonAssocAlgebra R S) =
      c • MonoidAlgebra.ofMagma R (FreeMagma S) w := by simp [MonoidAlgebra.ofMagma_apply]
  rw [hs, eval_smul]; congr 1
  exact DFunLike.congr_fun (g := FreeMagma.lift a)
    (by ext s; exact lift_of_apply R a s : (lift R a).toMulHom.comp _ = _) w

/-- Non-associative `R`-algebra homomorphisms commute with polynomial evaluation. -/
theorem map_eval (f : A →ₙₐ[R] B) (a : S → A) (p : FreeNonUnitalNonAssocAlgebra R S) :
    f (eval a p) = eval (f ∘ a) p := by
  have hcomp : f.comp (lift R a) = lift R (f ∘ a) :=
    FreeNonUnitalNonAssocAlgebra.hom_ext R fun s ↦ by
      change f (lift R a (of R s)) = lift R (f ∘ a) (of R s); simp
  exact DFunLike.congr_fun hcomp p

/-- Expand `eval a p` as a finite sum over `p.support`. -/
theorem eval_eq_sum_support (a : S → A) (p : FreeNonUnitalNonAssocAlgebra R S) :
    eval a p = ∑ w ∈ p.support, p.coeff w • FreeMagma.lift a w := by
  have hp : p = ∑ w ∈ p.support, MonoidAlgebra.single w (p.coeff w) :=
    MonoidAlgebra.coeff_inj.mp (by rw [MonoidAlgebra.coeff_sum]; exact (Finsupp.sum_single _).symm)
  conv_lhs => rw [hp]
  rw [eval_sum]; exact Finset.sum_congr rfl fun w _ ↦ eval_single a w (p.coeff w)

private lemma lift_update_add_of_varCount_eq_one {k : ℕ} {w : FreeMagma (Fin k)} {j : Fin k}
    (hw : w.varCount j = 1) (a : Fin k → A) (x y : A) :
    FreeMagma.lift (Function.update a j (x + y)) w =
      FreeMagma.lift (Function.update a j x) w + FreeMagma.lift (Function.update a j y) w := by
  have hzero : ∀ (u : FreeMagma (Fin k)), u.varCount j = 0 → ∀ z₁ z₂ : A,
      FreeMagma.lift (Function.update a j z₁) u = FreeMagma.lift (Function.update a j z₂) u := by
    intro u; induction u with
    | ih1 i => intro hu _ _; simp [Function.update_of_ne (by rintro rfl; simp at hu : i ≠ j)]
    | ih2 _ _ ih₁ ih₂ =>
      intro hu z₁ z₂; rw [FreeMagma.varCount_mul, Nat.add_eq_zero_iff] at hu
      simp [ih₁ hu.1 z₁ z₂, ih₂ hu.2 z₁ z₂]
  induction w with
  | ih1 i =>
    by_cases hij : i = j; · subst hij; simp
    · exact absurd (hw.symm.trans (Finsupp.single_eq_of_ne' hij)) one_ne_zero
  | ih2 w₁ w₂ ih₁ ih₂ =>
    rw [FreeMagma.varCount_mul] at hw
    rcases (by omega :
        (w₁.varCount j = 1 ∧ w₂.varCount j = 0) ∨ (w₁.varCount j = 0 ∧ w₂.varCount j = 1)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [map_mul, ih₁ h1, hzero w₂ h2 (x + y) x, hzero w₂ h2 y x, add_mul]
    · simp only [map_mul, ih₂ h2, hzero w₁ h1 (x + y) x, hzero w₁ h1 y x, mul_add]

/-- Evaluation of a multilinear polynomial is additive in each argument `j : Fin k`. -/
theorem IsMultilinear.eval_update_add {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) (a : Fin k → A) (j : Fin k) (x y : A) :
    eval (Function.update a j (x + y)) p =
      eval (Function.update a j x) p + eval (Function.update a j y) p := by
  rw [eval_eq_sum_support, eval_eq_sum_support, eval_eq_sum_support, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w hw ↦ by
    rw [lift_update_add_of_varCount_eq_one (hp w hw j), smul_add]

/-- Evaluation of a multilinear polynomial vanishes whenever an argument is `0`. -/
theorem IsMultilinear.eval_update_zero {k : ℕ} {p : FreeNonUnitalNonAssocAlgebra R (Fin k)}
    (hp : IsMultilinear p) (a : Fin k → A) (j : Fin k) :
    eval (Function.update a j 0) p = 0 := by
  have h := hp.eval_update_add a j 0 0; rw [add_zero] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)
end EvalSimp

/-- An algebra `A` satisfies the polynomial identity `p` if `eval a p = 0` for all `a : S → A`. -/
def SatisfiesIdentity (p : FreeNonUnitalNonAssocAlgebra R S) (A : Type*)
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop :=
  ∀ a : S → A, eval a p = 0

/-- An algebra `A` satisfies a family of identities `I` if it satisfies each `x.2` for `x ∈ I`. -/
def SatisfiesIdentities (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) (A : Type*)
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] : Prop :=
  ∀ x ∈ I, SatisfiesIdentity x.2 A

section IdentityDefs
variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
  {I I₁ I₂ : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))}
@[simp, grind =] theorem satisfiesIdentity_iff {p : FreeNonUnitalNonAssocAlgebra R S} :
    SatisfiesIdentity p A ↔ ∀ a : S → A, eval a p = 0 := Iff.rfl

@[grind =] theorem satisfiesIdentities_iff :
    SatisfiesIdentities I A ↔ ∀ x ∈ I, SatisfiesIdentity x.2 A := Iff.rfl

@[simp] theorem satisfiesIdentities_empty :
    SatisfiesIdentities (∅ : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) A := by
  simp [satisfiesIdentities_iff]

@[simp] theorem satisfiesIdentities_singleton_iff {k : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra R (Fin k)} :
    SatisfiesIdentities ({⟨k, p⟩} : Set (Σ n : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin n))) A ↔
      SatisfiesIdentity p A := by simp [satisfiesIdentities_iff]

@[simp] theorem satisfiesIdentities_insert_iff {k : ℕ}
    {p : FreeNonUnitalNonAssocAlgebra R (Fin k)} :
    SatisfiesIdentities (insert ⟨k, p⟩ I) A ↔ SatisfiesIdentity p A ∧ SatisfiesIdentities I A := by
  simp [satisfiesIdentities_iff]

@[simp] theorem satisfiesIdentities_union_iff :
    SatisfiesIdentities (I₁ ∪ I₂) A ↔ SatisfiesIdentities I₁ A ∧ SatisfiesIdentities I₂ A := by
  simp only [satisfiesIdentities_iff, Set.mem_union, or_imp, forall_and]
end IdentityDefs

/-- A set of identities `I` is homogeneous if every polynomial in `I` is homogeneous. -/
def IsHomogeneousSet (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) : Prop :=
  ∀ x ∈ I, IsHomogeneous x.2

/-- A set of identities `I` is operadic if every polynomial in `I` is multilinear. -/
def IsOperadicSet (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) : Prop :=
  ∀ x ∈ I, IsMultilinear x.2

/-- A set of identities `I` is quadratic if every polynomial in `I` has degree `2` or `3`. -/
def IsQuadraticSet (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) : Prop :=
  ∀ x ∈ I, degree x.2 = 2 ∨ degree x.2 = 3
section SetPredicates
variable {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))}
@[simp, grind =] theorem isHomogeneousSet_iff :
    IsHomogeneousSet I ↔ ∀ x ∈ I, IsHomogeneous x.2 := Iff.rfl

@[simp, grind =] theorem isOperadicSet_iff :
    IsOperadicSet I ↔ ∀ x ∈ I, IsMultilinear x.2 := Iff.rfl

/-- Every operadic identity set is homogeneous. -/
theorem IsOperadicSet.isHomogeneousSet (hI : IsOperadicSet I) : IsHomogeneousSet I :=
  fun x hx ↦ (hI x hx).isHomogeneous

@[simp, grind =] theorem isQuadraticSet_iff :
    IsQuadraticSet I ↔ ∀ x ∈ I, degree x.2 = 2 ∨ degree x.2 = 3 := Iff.rfl
end SetPredicates

section BirkhoffClosure
variable {A B : Type*} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
  [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
  {p : FreeNonUnitalNonAssocAlgebra R S}
  {I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))}
/-- Every subsingleton algebra satisfies every polynomial identity. -/
theorem satisfiesIdentity_of_subsingleton [Subsingleton A]
    (p : FreeNonUnitalNonAssocAlgebra R S) : SatisfiesIdentity p A := fun _ ↦ Subsingleton.elim _ _

/-- Every subsingleton algebra satisfies every family of polynomial identities. -/
theorem satisfiesIdentities_of_subsingleton [Subsingleton A]
    (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) : SatisfiesIdentities I A :=
  fun _ _ ↦ satisfiesIdentity_of_subsingleton _

/-- Polynomial identities pull back along injective algebra homomorphisms. -/
theorem SatisfiesIdentity.of_injective (f : A →ₙₐ[R] B) (hf : Function.Injective f)
    (hB : SatisfiesIdentity p B) : SatisfiesIdentity p A :=
  fun a ↦ hf (by rw [map_eval, hB (f ∘ a), map_zero])

/-- Identity families pull back along injective algebra homomorphisms. -/
theorem SatisfiesIdentities.of_injective (f : A →ₙₐ[R] B) (hf : Function.Injective f)
    (hB : SatisfiesIdentities I B) : SatisfiesIdentities I A :=
  fun x hx ↦ (hB x hx).of_injective f hf

/-- Polynomial identities push forward along surjective algebra homomorphisms. -/
theorem SatisfiesIdentity.of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (hA : SatisfiesIdentity p A) : SatisfiesIdentity p B := fun b ↦ by
  obtain ⟨a, rfl⟩ : ∃ a : S → A, f ∘ a = b :=
    ⟨fun s ↦ (hf (b s)).choose, funext fun s ↦ (hf (b s)).choose_spec⟩
  rw [← map_eval, hA a, map_zero]

/-- Identity families push forward along surjective algebra homomorphisms. -/
theorem SatisfiesIdentities.of_surjective (f : A →ₙₐ[R] B) (hf : Function.Surjective f)
    (hA : SatisfiesIdentities I A) : SatisfiesIdentities I B :=
  fun x hx ↦ (hA x hx).of_surjective f hf

/-- Bijective algebra homomorphisms preserve and reflect polynomial identities. -/
theorem satisfiesIdentity_congr_of_bijective (f : A →ₙₐ[R] B) (hf : Function.Bijective f)
    (p : FreeNonUnitalNonAssocAlgebra R S) : SatisfiesIdentity p A ↔ SatisfiesIdentity p B :=
  ⟨fun h ↦ h.of_surjective f hf.2, fun h ↦ h.of_injective f hf.1⟩

/-- Bijective algebra homomorphisms preserve and reflect identity families. -/
theorem satisfiesIdentities_congr_of_bijective (f : A →ₙₐ[R] B) (hf : Function.Bijective f)
    (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) :
    SatisfiesIdentities I A ↔ SatisfiesIdentities I B :=
  ⟨fun h ↦ h.of_surjective f hf.2, fun h ↦ h.of_injective f hf.1⟩

/-- Algebra equivalences preserve and reflect polynomial identities. -/
theorem satisfiesIdentity_congr {F : Type*} [EquivLike F A B] [NonUnitalAlgHomClass F R A B]
    (e : F) (p : FreeNonUnitalNonAssocAlgebra R S) :
    SatisfiesIdentity p A ↔ SatisfiesIdentity p B :=
  satisfiesIdentity_congr_of_bijective
    { toFun := e, map_zero' := map_zero e, map_add' := map_add e,
      map_mul' := map_mul e, map_smul' := map_smul e } (EquivLike.bijective e) p

/-- Algebra equivalences preserve and reflect identity families. -/
theorem satisfiesIdentities_congr {F : Type*} [EquivLike F A B] [NonUnitalAlgHomClass F R A B]
    (e : F) (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) :
    SatisfiesIdentities I A ↔ SatisfiesIdentities I B :=
  ⟨fun h x hx ↦ (satisfiesIdentity_congr e x.2).mp (h x hx),
   fun h x hx ↦ (satisfiesIdentity_congr e x.2).mpr (h x hx)⟩

/-- Subalgebras inherit polynomial identities from their ambient algebra. -/
theorem SatisfiesIdentity.subalgebra (hA : SatisfiesIdentity p A) (U : NonUnitalSubalgebra R A) :
    SatisfiesIdentity p U :=
  hA.of_injective (NonUnitalSubalgebraClass.subtype U) Subtype.coe_injective

/-- Subalgebras inherit identity families from their ambient algebra. -/
theorem SatisfiesIdentities.subalgebra (hA : SatisfiesIdentities I A)
    (U : NonUnitalSubalgebra R A) : SatisfiesIdentities I U := fun x hx ↦ (hA x hx).subalgebra U

theorem satisfiesIdentity_prod_iff :
    SatisfiesIdentity p (A × B) ↔ SatisfiesIdentity p A ∧ SatisfiesIdentity p B := by
  refine ⟨fun h ↦ ⟨h.of_injective (NonUnitalAlgHom.inl R A B) fun _ _ e ↦ congr_arg Prod.fst e,
    h.of_injective (NonUnitalAlgHom.inr R A B) fun _ _ e ↦ congr_arg Prod.snd e⟩,
    fun ⟨hA, hB⟩ a ↦ Prod.ext ?_ ?_⟩
  · change NonUnitalAlgHom.fst R A B (eval a p) = 0; rw [map_eval]; exact hA _
  · change NonUnitalAlgHom.snd R A B (eval a p) = 0; rw [map_eval]; exact hB _

theorem satisfiesIdentities_prod_iff :
    SatisfiesIdentities I (A × B) ↔ SatisfiesIdentities I A ∧ SatisfiesIdentities I B :=
  ⟨fun h ↦ ⟨fun x hx ↦ (satisfiesIdentity_prod_iff.mp (h x hx)).1,
    fun x hx ↦ (satisfiesIdentity_prod_iff.mp (h x hx)).2⟩,
   fun ⟨hA, hB⟩ x hx ↦ satisfiesIdentity_prod_iff.mpr ⟨hA x hx, hB x hx⟩⟩

theorem satisfiesIdentity_pi_iff {ι : Type*} {F : ι → Type*}
    [∀ i, NonUnitalNonAssocRing (F i)] [∀ i, Module R (F i)]
    [∀ i, IsScalarTower R (F i) (F i)] [∀ i, SMulCommClass R (F i) (F i)] :
    SatisfiesIdentity p ((i : ι) → F i) ↔ ∀ i : ι, SatisfiesIdentity p (F i) := by
  classical
  let pr (i : ι) : ((j : ι) → F j) →ₙₐ[R] F i :=
    { toFun := fun x ↦ x i, map_zero' := rfl, map_add' := fun _ _ ↦ rfl,
      map_mul' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  refine ⟨fun h i ↦ h.of_surjective (pr i) (fun y ↦ ⟨Function.update 0 i y, by simp [pr]⟩),
    fun h a ↦ funext fun i ↦ ?_⟩
  change pr i (eval a p) = 0; rw [map_eval]; exact h i _

theorem satisfiesIdentities_pi_iff {ι : Type*} {F : ι → Type*}
    [∀ i, NonUnitalNonAssocRing (F i)] [∀ i, Module R (F i)]
    [∀ i, IsScalarTower R (F i) (F i)] [∀ i, SMulCommClass R (F i) (F i)] :
    SatisfiesIdentities I ((i : ι) → F i) ↔ ∀ i : ι, SatisfiesIdentities I (F i) :=
  ⟨fun h i x hx ↦ (satisfiesIdentity_pi_iff.mp (h x hx)) i,
   fun h x hx ↦ satisfiesIdentity_pi_iff.mpr fun i ↦ h i x hx⟩
end BirkhoffClosure
end EvalAndIdentities
end FreeNonUnitalNonAssocAlgebra

/-! ### 2. Categories of non-associative algebras and varieties -/

open CategoryTheory CategoryTheory.Limits
section Category
universe v u
/-- The bundled category of non-unital non-associative `R`-algebras and `NonUnitalAlgHom`s. -/
structure NonAssocAlgCat (R : Type u) [CommRing R] where
  /-- Internal object constructor in `NonAssocAlgCat R`. -/ mk ::
  /-- Underlying carrier type of the non-associative `R`-algebra. -/ carrier : Type v
  [isNonUnitalNonAssocRing : NonUnitalNonAssocRing carrier] [isModule : Module R carrier]
  [isScalarTower : IsScalarTower R carrier carrier]
  [smulCommClass : SMulCommClass R carrier carrier]
attribute [instance] NonAssocAlgCat.isNonUnitalNonAssocRing NonAssocAlgCat.isModule
  NonAssocAlgCat.isScalarTower NonAssocAlgCat.smulCommClass

namespace NonAssocAlgCat
variable {R : Type u} [CommRing R]
/-- Coercion from `NonAssocAlgCat R` to its underlying carrier type. -/
instance instCoeSort : CoeSort (NonAssocAlgCat.{v} R) (Type v) := ⟨NonAssocAlgCat.carrier⟩
attribute [coe] NonAssocAlgCat.carrier
variable (R) in
/-- Preferred object constructor in `NonAssocAlgCat R` from a carrier equipped with instances. -/
abbrev of (X : Type v) [NonUnitalNonAssocRing X] [Module R X]
    [IsScalarTower R X X] [SMulCommClass R X X] : NonAssocAlgCat.{v} R := ⟨X⟩

/-- Bundled morphisms in `NonAssocAlgCat R`, wrapping `A →ₙₐ[R] B`. -/
@[ext] structure Hom (A B : NonAssocAlgCat.{v} R) where
  /-- Construct a morphism in `NonAssocAlgCat R` from a `NonUnitalAlgHom`. -/ mk ::
  /-- Underlying `NonUnitalAlgHom` of a morphism in `NonAssocAlgCat R`. -/ hom' : A →ₙₐ[R] B

/-- Category structure on `NonAssocAlgCat R`. -/
instance instCategory : Category (NonAssocAlgCat.{v} R) where
  Hom A B := Hom A B; id A := ⟨NonUnitalAlgHom.id R A⟩; comp f g := ⟨g.hom'.comp f.hom'⟩

/-- Concrete category structure on `NonAssocAlgCat R`. -/
instance instConcreteCategory : ConcreteCategory.{v} (NonAssocAlgCat.{v} R) (· →ₙₐ[R] ·) where
  hom := Hom.hom'; ofHom f := ⟨f⟩

/-- Extract the underlying `A →ₙₐ[R] B` from a morphism in `NonAssocAlgCat R`. -/
abbrev Hom.hom {A B : NonAssocAlgCat.{v} R} (f : Hom A B) : A →ₙₐ[R] B :=
  ConcreteCategory.hom (C := NonAssocAlgCat.{v} R) f

section OfHomSimp
variable {X Y : Type v} [NonUnitalNonAssocRing X] [Module R X]
  [IsScalarTower R X X] [SMulCommClass R X X] [NonUnitalNonAssocRing Y] [Module R Y]
  [IsScalarTower R Y Y] [SMulCommClass R Y Y]
/-- Package a `NonUnitalAlgHom` `X →ₙₐ[R] Y` as a morphism in `NonAssocAlgCat R`. -/
abbrev ofHom (f : X →ₙₐ[R] Y) : of R X ⟶ of R Y :=
  ConcreteCategory.ofHom (C := NonAssocAlgCat.{v} R) f

@[simp] theorem hom_ofHom (f : X →ₙₐ[R] Y) : (ofHom f).hom = f := rfl

@[simp] theorem ofHom_apply (f : X →ₙₐ[R] Y) (x : X) : (ofHom f : of R X ⟶ of R Y) x = f x := rfl
end OfHomSimp

@[simp] theorem hom_id {A : NonAssocAlgCat.{v} R} :
    (𝟙 A : A ⟶ A).hom = NonUnitalAlgHom.id R A := rfl

@[simp] theorem hom_comp {A B C : NonAssocAlgCat.{v} R} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext] theorem hom_ext {A B : NonAssocAlgCat.{v} R} {f g : A ⟶ B} (h : ∀ x, f x = g x) : f = g :=
  Hom.ext (NonUnitalAlgHom.ext h)

/-- Construct an isomorphism in `NonAssocAlgCat R` from mutually inverse `NonUnitalAlgHom`s. -/
@[simps] def isoMk {A B : NonAssocAlgCat.{v} R} (f : A →ₙₐ[R] B) (g : B →ₙₐ[R] A)
    (hfg : ∀ x, g (f x) = x) (hgf : ∀ y, f (g y) = y) : A ≅ B where
  hom := ⟨f⟩; inv := ⟨g⟩; hom_inv_id := hom_ext hfg; inv_hom_id := hom_ext hgf

/-- Isomorphic objects in `NonAssocAlgCat R` satisfy the same polynomial identities. -/
theorem satisfiesIdentities_congr {A B : NonAssocAlgCat.{v} R} (e : A ≅ B)
    (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k))) :
    FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities I A ↔
      FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities I B :=
  FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_congr_of_bijective e.hom.hom
    ⟨fun x y h ↦ (ConcreteCategory.congr_hom e.hom_inv_id x).symm.trans
      ((congr_arg e.inv.hom h).trans (ConcreteCategory.congr_hom e.hom_inv_id y)),
     fun y ↦ ⟨e.inv.hom y, ConcreteCategory.congr_hom e.inv_hom_id y⟩⟩ I

/-- The forgetful functor `forget (NonAssocAlgCat R)` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget (NonAssocAlgCat.{v} R)).ReflectsIsomorphisms where
  reflects {_ _} f hf := by
    let e := Equiv.ofBijective f ((isIso_iff_bijective ((forget _).map f)).mp hf)
    exact ⟨⟨⟨NonUnitalAlgHom.inverse f.hom e.invFun e.left_inv e.right_inv⟩,
      hom_ext e.left_inv, hom_ext e.right_inv⟩⟩

/-- Zero morphisms in `NonAssocAlgCat R` given by the `0` non-unital algebra homomorphism. -/
instance instHasZeroMorphisms : HasZeroMorphisms (NonAssocAlgCat.{v} R) where
  zero A B := ⟨⟨(0 : A →ₙₐ[R] B)⟩⟩
  zero_comp _ _ _ f := hom_ext fun _ ↦ map_zero f.hom; comp_zero _ _ := rfl

@[simp, grind =] theorem zero_hom {A B : NonAssocAlgCat.{v} R} : (0 : A ⟶ B).hom = 0 := rfl

@[simp] theorem zero_apply {A B : NonAssocAlgCat.{v} R} (a : A) : (0 : A ⟶ B) a = 0 := rfl

private instance : IsScalarTower R PUnit.{v + 1} PUnit.{v + 1} := ⟨fun _ _ _ ↦ rfl⟩

private instance : SMulCommClass R PUnit.{v + 1} PUnit.{v + 1} := ⟨fun _ _ _ ↦ rfl⟩

/-- Every subsingleton algebra is a zero object in `NonAssocAlgCat R`. -/
theorem isZero_of_subsingleton (G : NonAssocAlgCat.{v} R) [Subsingleton G] : IsZero G :=
  ⟨fun _ ↦ ⟨⟨⟨0⟩, fun f ↦ hom_ext fun x ↦ Subsingleton.elim x 0 ▸ map_zero f.hom⟩⟩,
   fun _ ↦ ⟨⟨⟨0⟩, fun _ ↦ hom_ext fun _ ↦ Subsingleton.elim _ _⟩⟩⟩

/-- `NonAssocAlgCat R` has a zero object (`of R PUnit`). -/
instance instHasZeroObject : HasZeroObject (NonAssocAlgCat.{v} R) :=
  ⟨⟨of R PUnit.{v + 1}, isZero_of_subsingleton _⟩⟩

/-- Equalizer subalgebra `{a : A | f a = g a}` of two morphisms in `NonAssocAlgCat R`. -/
def eqSubalgebra {A B : NonAssocAlgCat.{v} R} (f g : A ⟶ B) : NonUnitalSubalgebra R A :=
  { carrier := {a : A | f a = g a},
    zero_mem' := by change f.hom 0 = g.hom 0; rw [map_zero, map_zero],
    add_mem' := fun {x y} hx hy ↦ by
      change f.hom (x + y) = g.hom (x + y); rw [map_add, map_add]; exact congrArg₂ (· + ·) hx hy,
    mul_mem' := fun {x y} hx hy ↦ by
      change f.hom (x * y) = g.hom (x * y); rw [map_mul, map_mul]; exact congrArg₂ (· * ·) hx hy,
    smul_mem' := fun r {x} hx ↦ by
      change f.hom (r • x) = g.hom (r • x); rw [map_smul, map_smul]; exact congrArg (r • ·) hx }

/-- Equalizer fork for `f, g : A ⟶ B` in `NonAssocAlgCat R`. -/
def eqFork {A B : NonAssocAlgCat.{v} R} (f g : A ⟶ B) : Fork f g :=
  Fork.ofι (ofHom (NonUnitalSubalgebraClass.subtype (eqSubalgebra f g)))
      (hom_ext fun x ↦ x.property)

/-- `eqFork f g` is a limit cone. -/
def isLimitEqFork {A B : NonAssocAlgCat.{v} R} (f g : A ⟶ B) : IsLimit (eqFork f g) :=
  Fork.IsLimit.mk _ (fun s ↦ (⟨s.ι.hom.codRestrict (eqSubalgebra f g) fun w ↦
      ConcreteCategory.congr_hom s.condition w⟩ : s.pt ⟶ of R (eqSubalgebra f g)))
    (fun _ ↦ rfl) (fun _ _ hm ↦ hom_ext fun w ↦ Subtype.ext (ConcreteCategory.congr_hom hm w))

/-- `NonAssocAlgCat R` has all equalizers. -/
instance instHasEqualizers : HasEqualizers (NonAssocAlgCat.{v} R) :=
  have h : ∀ {A B : NonAssocAlgCat.{v} R} (f g : A ⟶ B), HasLimit (parallelPair f g) :=
    fun f g ↦ ⟨⟨⟨eqFork f g, isLimitEqFork f g⟩⟩⟩
  @hasEqualizers_of_hasLimit_parallelPair _ _ fun {_ _ f g} ↦ h f g

/-- `NonAssocAlgCat R` has all kernels. -/
instance instHasKernels : HasKernels (NonAssocAlgCat.{v} R) := inferInstance

/-- Pullback subalgebra `{(x, y) : X × Y | f x = g y}` of a cospan in `NonAssocAlgCat R`. -/
def pbSubalgebra {X Y Z : NonAssocAlgCat.{v} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    NonUnitalSubalgebra R (X × Y) :=
  eqSubalgebra (ofHom (f.hom.comp (NonUnitalAlgHom.fst R X Y)))
    (ofHom (g.hom.comp (NonUnitalAlgHom.snd R X Y)))

/-- Pullback cone for `f : X ⟶ Z` and `g : Y ⟶ Z` in `NonAssocAlgCat R`. -/
def pbCone {X Y Z : NonAssocAlgCat.{v} R} (f : X ⟶ Z) (g : Y ⟶ Z) : PullbackCone f g :=
  PullbackCone.mk (W := of R (pbSubalgebra f g))
    ⟨(NonUnitalAlgHom.fst R X Y).comp (NonUnitalSubalgebraClass.subtype (pbSubalgebra f g))⟩
    ⟨(NonUnitalAlgHom.snd R X Y).comp (NonUnitalSubalgebraClass.subtype (pbSubalgebra f g))⟩
    (hom_ext fun p ↦ p.property)

/-- `pbCone f g` is a limit cone. -/
def isLimitPbCone {X Y Z : NonAssocAlgCat.{v} R} (f : X ⟶ Z) (g : Y ⟶ Z) :
    IsLimit (pbCone f g) :=
  PullbackCone.IsLimit.mk _ (fun s ↦ (⟨(s.fst.hom.prod s.snd.hom).codRestrict (pbSubalgebra f g)
      fun w ↦ ConcreteCategory.congr_hom s.condition w⟩ : s.pt ⟶ of R (pbSubalgebra f g)))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ h₁ h₂ ↦ hom_ext fun w ↦
      Subtype.ext (Prod.ext (ConcreteCategory.congr_hom h₁ w) (ConcreteCategory.congr_hom h₂ w)))

/-- `NonAssocAlgCat R` has all pullbacks. -/
instance instHasPullbacks : HasPullbacks (NonAssocAlgCat.{v} R) :=
  have h : ∀ {X Y Z : NonAssocAlgCat.{v} R} (f : X ⟶ Z) (g : Y ⟶ Z), HasLimit (cospan f g) :=
    fun f g ↦ ⟨⟨⟨pbCone f g, isLimitPbCone f g⟩⟩⟩
  @hasPullbacks_of_hasLimit_cospan _ _ fun {_ _ _ f g} ↦ h f g

/-- Monomorphisms in `NonAssocAlgCat R` are injective on underlying elements. -/
theorem injective_of_mono {A B : NonAssocAlgCat.{v} R} (f : A ⟶ B) [Mono f] :
    Function.Injective f := fun x y hxy ↦ by
  have hsub : f (x - y) = 0 := by
    change f.hom (x - y) = 0; rw [map_sub, show f.hom x = f.hom y from hxy, sub_self]
  let ι : of R (eqSubalgebra f 0) ⟶ A := ⟨NonUnitalSubalgebraClass.subtype (eqSubalgebra f 0)⟩
  have hι : ι ≫ f = 0 ≫ f := by rw [zero_comp]; exact hom_ext fun z : eqSubalgebra f 0 ↦ z.property
  exact sub_eq_zero.mp (ConcreteCategory.congr_hom ((cancel_mono f).mp hι) ⟨x - y, hsub⟩)

/-- Every element mapped to `0` by `f : A ⟶ B` lifts to any categorical kernel `k : K ⟶ A`. -/
theorem exists_ker_lift {K A B : NonAssocAlgCat.{v} R} {k : K ⟶ A} {f : A ⟶ B}
    {w : k ≫ f = 0} (hk : IsLimit (KernelFork.ofι k w)) {a : A} (ha : f a = 0) :
    ∃ x : K, k x = a := by
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hk
    (⟨NonUnitalSubalgebraClass.subtype (eqSubalgebra f 0)⟩ : of R (eqSubalgebra f 0) ⟶ A)
    (hom_ext fun z ↦ z.property)
  exact ⟨l ⟨a, ha⟩, ConcreteCategory.congr_hom hl ⟨a, ha⟩⟩

private lemma eq_zero_of_isIso {A B : NonAssocAlgCat.{v} R} (g : A ⟶ B) [IsIso g] {a : A}
    (ha : g a = 0) : a = 0 :=
  (ConcreteCategory.congr_hom (IsIso.hom_inv_id g) a).symm.trans
    (by change (inv g).hom (g a) = 0; rw [ha, map_zero])

variable (R) in
/-- `NonAssocAlgCat R` is pointed-protomodular. -/
theorem isProtomodular : IsProtomodular (NonAssocAlgCat.{v} R) := by
  refine SplitShortExact.isProtomodular_of_forall_hom fun {S₁ S₂} φ _ _ ↦ ?_
  have := S₂.mono_k
  have hbij : Function.Bijective ((forget (NonAssocAlgCat.{v} R)).map φ.τA) := by
    refine ⟨fun x y hxy ↦ ?_, fun y ↦ ?_⟩
    · have ha : φ.τA (x - y) = 0 := by
        change φ.τA.hom (x - y) = 0; rw [map_sub, show φ.τA.hom x = φ.τA.hom y from hxy, sub_self]
      have h1 : φ.τB (S₁.f (x - y)) = 0 := (ConcreteCategory.congr_hom φ.comm_f (x - y)).symm.trans
        (by change S₂.f.hom (φ.τA (x - y)) = 0; rw [ha, map_zero])
      obtain ⟨z, hz⟩ := exists_ker_lift S₁.isKernel (eq_zero_of_isIso φ.τB h1)
      have hkz : S₂.k (φ.τK z) = 0 :=
        (ConcreteCategory.congr_hom φ.comm_k z).trans (by change φ.τA (S₁.k z) = 0; rw [hz, ha])
      have hz0 := eq_zero_of_isIso φ.τK
        (injective_of_mono S₂.k (hkz.trans (map_zero S₂.k.hom).symm))
      exact sub_eq_zero.mp (hz.symm.trans (hz0 ▸ map_zero S₁.k.hom))
    · have hy' : S₂.f (y - S₂.s (S₂.f y)) = 0 := by
        change S₂.f.hom (y - S₂.s (S₂.f y)) = 0
        rw [map_sub, show S₂.f.hom (S₂.s (S₂.f y)) = S₂.f y from
          ConcreteCategory.congr_hom S₂.sec (S₂.f y), sub_self]
      obtain ⟨x₂, hx₂⟩ := exists_ker_lift S₂.isKernel hy'
      let b₁ : S₁.B := inv φ.τB (S₂.f y); let x₁ : S₁.K := inv φ.τK x₂
      have hb₁ : φ.τB b₁ = S₂.f y := ConcreteCategory.congr_hom (IsIso.inv_hom_id φ.τB) (S₂.f y)
      have hx₁ : φ.τK x₁ = x₂ := ConcreteCategory.congr_hom (IsIso.inv_hom_id φ.τK) x₂
      refine ⟨S₁.s b₁ + S₁.k x₁, ?_⟩; change φ.τA.hom _ = y
      rw [map_add, show φ.τA.hom (S₁.s b₁) = S₂.s (φ.τB b₁) from
          (ConcreteCategory.congr_hom φ.comm_s b₁).symm,
        show φ.τA.hom (S₁.k x₁) = S₂.k (φ.τK x₁) from (ConcreteCategory.congr_hom φ.comm_k x₁).symm,
        hb₁, hx₁, hx₂, add_sub_cancel]
  have : IsIso ((forget (NonAssocAlgCat.{v} R)).map φ.τA) :=
    (isIso_iff_bijective ((forget (NonAssocAlgCat.{v} R)).map φ.τA)).mpr hbij
  exact isIso_of_reflects_iso φ.τA (forget (NonAssocAlgCat.{v} R))
end NonAssocAlgCat

section VarietyCat
variable (R : Type u) [CommRing R] (I : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)))
/-- Object property on `NonAssocAlgCat R` cut out by a set of polynomial identities `I`. -/
def varietyObjProp : ObjectProperty (NonAssocAlgCat.{v} R) :=
  fun A ↦ FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities I A

@[simp, grind =] theorem varietyObjProp_iff (A : NonAssocAlgCat.{v} R) :
    varietyObjProp.{v} R I A ↔ FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities I A := Iff.rfl

/-- Bundled category `NonAssocVarietyCat R I` of `R`-algebras satisfying `I`. -/
abbrev NonAssocVarietyCat := (varietyObjProp.{v} R I).FullSubcategory

namespace NonAssocVarietyCat
/-- Construct an object of `NonAssocVarietyCat R I` from a carrier algebra satisfying `I`. -/
def of (X : Type v) [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X]
    [SMulCommClass R X X] (hX : FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities I X) :
    NonAssocVarietyCat.{v} R I := ⟨NonAssocAlgCat.of R X, hX⟩

@[simp] theorem of_obj (X : Type v) [NonUnitalNonAssocRing X] [Module R X] [IsScalarTower R X X]
    [SMulCommClass R X X] (hX : FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities I X) :
    (of R I X hX).obj = NonAssocAlgCat.of R X := rfl

/-- Construct a morphism in `NonAssocVarietyCat R I` from a morphism of underlying algebras. -/
def homMk {A B : NonAssocVarietyCat.{v} R I} (f : A.obj ⟶ B.obj) : A ⟶ B := ObjectProperty.homMk f

@[simp] theorem homMk_hom {A B : NonAssocVarietyCat.{v} R I} (f : A.obj ⟶ B.obj) :
    (homMk R I f).hom = f := rfl

@[ext] theorem hom_ext {A B : NonAssocVarietyCat.{v} R I} {f g : A ⟶ B}
    (h : f.hom = g.hom) : f = g := InducedCategory.Hom.ext h

/-- Faithful full forgetful functor `NonAssocVarietyCat R I ⥤ NonAssocAlgCat R`. -/
def forgetToAlg : NonAssocVarietyCat.{v} R I ⥤ NonAssocAlgCat.{v} R := (varietyObjProp.{v} R I).ι

@[simp] theorem forgetToAlg_obj (A : NonAssocVarietyCat.{v} R I) :
    (forgetToAlg R I).obj A = A.obj := rfl

@[simp] theorem forgetToAlg_map {A B : NonAssocVarietyCat.{v} R I} (f : A ⟶ B) :
    (forgetToAlg R I).map f = f.hom := rfl

/-- Every object `A` of `NonAssocVarietyCat R I` satisfies the identity family `I`. -/
theorem satisfiesIdentities (A : NonAssocVarietyCat.{v} R I) :
    FreeNonUnitalNonAssocAlgebra.SatisfiesIdentities I A.obj := A.property

/-- `varietyObjProp R I` is closed under isomorphisms in `NonAssocAlgCat R`. -/
instance instIsClosedUnderIsomorphisms : (varietyObjProp.{v} R I).IsClosedUnderIsomorphisms where
  of_iso e hA := (NonAssocAlgCat.satisfiesIdentities_congr e I).mp hA

/-- `varietyObjProp R I` is closed under equalizers in `NonAssocAlgCat R`. -/
instance instIsClosedUnderEqualizers :
    (varietyObjProp.{v} R I).IsClosedUnderLimitsOfShape WalkingParallelPair := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_; rintro _ ⟨F, hF⟩
  let f := F.map WalkingParallelPairHom.left; let g := F.map WalkingParallelPairHom.right
  exact (NonAssocAlgCat.satisfiesIdentities_congr
    (IsLimit.conePointsIsoOfNatIso (limit.isLimit F) (NonAssocAlgCat.isLimitEqFork f g)
      (diagramIsoParallelPair F)).symm I).mp
    ((hF WalkingParallelPair.zero).subalgebra (NonAssocAlgCat.eqSubalgebra f g))

/-- `varietyObjProp R I` is closed under pullbacks in `NonAssocAlgCat R`. -/
instance instIsClosedUnderPullbacks :
    (varietyObjProp.{v} R I).IsClosedUnderLimitsOfShape WalkingCospan := by
  refine ObjectProperty.IsClosedUnderLimitsOfShape.mk' ?_; rintro _ ⟨F, hF⟩
  let f := F.map WalkingCospan.Hom.inl; let g := F.map WalkingCospan.Hom.inr
  exact (NonAssocAlgCat.satisfiesIdentities_congr
    (IsLimit.conePointsIsoOfNatIso (limit.isLimit F) (NonAssocAlgCat.isLimitPbCone f g)
      (diagramIsoCospan F)).symm I).mp
    ((FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_prod_iff.mpr
      ⟨hF WalkingCospan.left, hF WalkingCospan.right⟩).subalgebra
        (NonAssocAlgCat.pbSubalgebra f g))

/-- `NonAssocVarietyCat R I` has zero morphisms. -/
instance instHasZeroMorphisms : HasZeroMorphisms (NonAssocVarietyCat.{v} R I) := inferInstance

private instance : IsScalarTower R PUnit.{v + 1} PUnit.{v + 1} := ⟨fun _ _ _ ↦ rfl⟩

private instance : SMulCommClass R PUnit.{v + 1} PUnit.{v + 1} := ⟨fun _ _ _ ↦ rfl⟩

/-- `NonAssocVarietyCat R I` has a zero object. -/
instance instHasZeroObject : HasZeroObject (NonAssocVarietyCat.{v} R I) := by
  let Z : NonAssocVarietyCat.{v} R I := ⟨NonAssocAlgCat.of R PUnit.{v + 1},
    FreeNonUnitalNonAssocAlgebra.satisfiesIdentities_of_subsingleton I⟩
  exact ⟨⟨Z, ⟨fun X ↦ ⟨⟨(0 : Z ⟶ X)⟩, fun f ↦ hom_ext R I
      ((NonAssocAlgCat.isZero_of_subsingleton Z.obj).eq_of_src f.hom 0)⟩,
    fun X ↦ ⟨⟨(0 : X ⟶ Z)⟩, fun f ↦ hom_ext R I
      ((NonAssocAlgCat.isZero_of_subsingleton Z.obj).eq_of_tgt f.hom 0)⟩⟩⟩⟩

/-- `NonAssocVarietyCat R I` has all equalizers. -/
instance instHasEqualizers : HasEqualizers (NonAssocVarietyCat.{v} R I) := inferInstance

/-- `NonAssocVarietyCat R I` has all kernels. -/
instance instHasKernels : HasKernels (NonAssocVarietyCat.{v} R I) := inferInstance

/-- `NonAssocVarietyCat R I` has all pullbacks. -/
instance instHasPullbacks : HasPullbacks (NonAssocVarietyCat.{v} R I) := inferInstance

/-- The forgetful functor `NonAssocVarietyCat R I ⥤ NonAssocAlgCat R` preserves split short exact
sequences. -/
theorem isSplitShortExact_hom {K A B : NonAssocVarietyCat.{v} R I}
    {k : K ⟶ A} {f : A ⟶ B} {s : B ⟶ A} (h : IsSplitShortExact k f s) :
    IsSplitShortExact k.hom f.hom s.hom := by
  have hw : k.hom ≫ f.hom = 0 := by simpa using (varietyObjProp.{v} R I).ι.congr_map h.w
  have hsec : s.hom ≫ f.hom = 𝟙 B.obj := by simpa using (varietyObjProp.{v} R I).ι.congr_map h.sec
  let S := NonAssocAlgCat.eqSubalgebra f.hom 0
  let E : NonAssocVarietyCat.{v} R I := ⟨NonAssocAlgCat.of R S, A.property.subalgebra S⟩
  let j : E ⟶ A := homMk R I ⟨NonUnitalSubalgebraClass.subtype S⟩
  have hj : j ≫ f = 0 := hom_ext R I (NonAssocAlgCat.hom_ext fun z : S ↦ z.property)
  let q : E ⟶ K := (KernelFork.IsLimit.lift' h.isKernel j hj).val
  have hqk' : q ≫ k = j := (KernelFork.IsLimit.lift' h.isKernel j hj).property
  have hqk : q.hom ≫ k.hom = j.hom := congr_arg InducedCategory.Hom.hom hqk'
  let liftE {W : NonAssocAlgCat.{v} R} (u : W ⟶ A.obj) (hu : u ≫ f.hom = 0) : W ⟶ E.obj :=
    NonAssocAlgCat.ofHom (u.hom.codRestrict S fun w ↦ ConcreteCategory.congr_hom hu w)
  let pE : K ⟶ E := homMk R I (liftE k.hom hw)
  have hpEq' : pE.hom ≫ q.hom = 𝟙 K.obj := congr_arg InducedCategory.Hom.hom <| by
    have : Mono k := h.toSplitShortExact.mono_k
    exact (cancel_mono k).mp ((Category.assoc pE q k).trans ((congrArg (pE ≫ ·) hqk').trans
      ((hom_ext R I (NonAssocAlgCat.hom_ext fun _ ↦ rfl) : pE ≫ j = k).trans
        (Category.id_comp k).symm)))
  refine ⟨hw, ⟨KernelFork.IsLimit.ofι _ _ (fun {_} u hu ↦ liftE u hu ≫ q.hom)
    (fun {_} u hu ↦ by rw [Category.assoc, hqk]; exact NonAssocAlgCat.hom_ext fun _ ↦ rfl)
    (fun {_} u hu m hm ↦ ?_)⟩, hsec⟩
  rw [← Category.comp_id m, ← hpEq', ← Category.assoc, show m ≫ pE.hom = liftE u hu from
    NonAssocAlgCat.hom_ext fun w ↦ Subtype.ext (ConcreteCategory.congr_hom hm w)]

/-- Lift a split short exact sequence in `NonAssocAlgCat R` whose terms satisfy `I` to
`NonAssocVarietyCat R I`. -/
theorem isSplitShortExact_of_hom {K A B : NonAssocVarietyCat.{v} R I}
    {k : K ⟶ A} {f : A ⟶ B} {s : B ⟶ A} (h : IsSplitShortExact k.hom f.hom s.hom) :
    IsSplitShortExact k f s :=
  ⟨hom_ext R I h.w, ⟨KernelFork.IsLimit.ofι _ _
      (fun g hg ↦ homMk R I
        (KernelFork.IsLimit.lift' h.isKernel g.hom (congr_arg InducedCategory.Hom.hom hg)).val)
      (fun g hg ↦ hom_ext R I
        (KernelFork.IsLimit.lift' h.isKernel g.hom (congr_arg InducedCategory.Hom.hom hg)).property)
      (fun g hg _ hm ↦ hom_ext R I (Fork.IsLimit.hom_ext h.isKernel
        ((congr_arg InducedCategory.Hom.hom hm).trans (KernelFork.IsLimit.lift' h.isKernel g.hom
          (congr_arg InducedCategory.Hom.hom hg)).property.symm)))⟩, hom_ext R I h.sec⟩

/-- Push a bundled `SplitShortExact` in `NonAssocVarietyCat R I` forward to `NonAssocAlgCat R`. -/
@[simps!] noncomputable def mapSplitShortExact (S : SplitShortExact (NonAssocVarietyCat.{v} R I)) :
    SplitShortExact (NonAssocAlgCat.{v} R) :=
  (isSplitShortExact_hom R I S.isSplitShortExact).toSplitShortExact

/-- Every variety `NonAssocVarietyCat R I` is pointed-protomodular. -/
theorem isProtomodular : IsProtomodular (NonAssocVarietyCat.{v} R I) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ τK τA τB h₁ h₂ hk hf hs _ _ ↦
    (ObjectProperty.isIso_hom_iff τA).mp (NonAssocAlgCat.isProtomodular R τK.hom τA.hom τB.hom
      (isSplitShortExact_hom R I h₁) (isSplitShortExact_hom R I h₂)
      (congr_arg InducedCategory.Hom.hom hk) (congr_arg InducedCategory.Hom.hom hf)
      (congr_arg InducedCategory.Hom.hom hs) inferInstance inferInstance)
end NonAssocVarietyCat
end VarietyCat
end Category

/-! ### 3. Standard varieties of non-associative algebras and separation witnesses -/

namespace FreeNonUnitalNonAssocAlgebra
section StandardVarieties
variable (R : Type*) [CommRing R]
private lemma isMultilinear_of2 (a b : Fin 2) (hab : a ≠ b) : IsMultilinear (of R a * of R b) := by
  rw [of_eq_single, of_eq_single, single_mul_single]
  exact isMultilinear_single (fun j ↦ by fin_cases a <;> fin_cases b <;> fin_cases j <;> simp_all) _

private lemma isMultilinear_of3_r (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsMultilinear (of R a * (of R b * of R c)) := by
  rw [of_eq_single, of_eq_single, of_eq_single, single_mul_single, single_mul_single]
  exact isMultilinear_single (fun j ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all) _

private lemma isMultilinear_of3_l (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    IsMultilinear ((of R a * of R b) * of R c) := by
  rw [of_eq_single, of_eq_single, of_eq_single, single_mul_single, single_mul_single]
  exact isMultilinear_single (fun j ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases j <;> simp_all) _

/-- Identity family defining abelian algebras (`x * y = 0`). -/
noncomputable def abAlgIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨2, of R 0 * of R 1⟩}

/-- Identity family defining commutative algebras (`x * y - y * x = 0`). -/
noncomputable def comIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨2, of R 0 * of R 1 - of R 1 * of R 0⟩}

/-- Identity family defining anti-commutative algebras (`x * y + y * x = 0`). -/
noncomputable def acomIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨2, of R 0 * of R 1 + of R 1 * of R 0⟩}

/-- Identity family defining associative algebras (`x * (y * z) - (x * y) * z = 0`). -/
noncomputable def assocIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨3, of R 0 * (of R 1 * of R 2) - (of R 0 * of R 1) * of R 2⟩}

/-- Identity family defining commutative associative algebras. -/
noncomputable def cassocIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  comIdentities R ∪ assocIdentities R

/-- Identity family defining alternative algebras:
`(y * x) * x - y * (x * x) = 0` and `x * (x * y) - (x * x) * y = 0`. -/
noncomputable def altIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨2, (of R 1 * of R 0) * of R 0 - of R 1 * (of R 0 * of R 0)⟩,
   ⟨2, of R 0 * (of R 0 * of R 1) - (of R 0 * of R 0) * of R 1⟩}

/-- The Jacobi identity polynomial `x * (y * z) + y * (z * x) + z * (x * y)`. -/
noncomputable def jacobiPoly : FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
  of R 0 * (of R 1 * of R 2) + of R 1 * (of R 2 * of R 0) + of R 2 * (of R 0 * of R 1)

/-- Identity family defining Lie algebras (`x * x = 0` and Jacobi). -/
noncomputable def lieIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨1, of R 0 * of R 0⟩, ⟨3, jacobiPoly R⟩}

/-- Operadic identity family for Lie algebras (anti-commutativity and Jacobi). -/
noncomputable def lieOperadicIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  acomIdentities R ∪ {⟨3, jacobiPoly R⟩}

/-- Identity family defining Jacobi--Jordan (mock-Lie) algebras (commutativity and Jacobi). -/
noncomputable def jacobiJordanIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  comIdentities R ∪ {⟨3, jacobiPoly R⟩}

/-- Identity family defining anti-commutative anti-associative algebras. -/
noncomputable def acaAssocIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  acomIdentities R ∪ {⟨3, of R 0 * (of R 1 * of R 2) + (of R 0 * of R 1) * of R 2⟩}

/-- Identity family defining right Leibniz algebras (`(xy)z - (xz)y - x(yz) = 0`). -/
noncomputable def rightLeibnizIdentities : Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin k)) :=
  {⟨3, (of R 0 * of R 1) * of R 2 - (of R 0 * of R 2) * of R 1 - of R 0 * (of R 1 * of R 2)⟩}

/-- Identity family defining (non-unital) Boolean rings over `ZMod 2`. -/
noncomputable def boolRngIdentities :
    Set (Σ k : ℕ, FreeNonUnitalNonAssocAlgebra (ZMod 2) (Fin k)) :=
  cassocIdentities (ZMod 2) ∪ {⟨1, of (ZMod 2) 0 * of (ZMod 2) 0 - of (ZMod 2) 0⟩}

/-- Identity family defining the `k`-nilpotent subvariety of `I`, adjoining all multilinear words
of degree `k + 1`. -/
noncomputable def nilpotentIdentities (k : ℕ)
    (I : Set (Σ n : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin n))) :
    Set (Σ n : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin n)) :=
  I ∪ {x | ∃ w : FreeMagma (Fin (k + 1)), w.IsMultilinear ∧ x = ⟨k + 1, MonoidAlgebra.single w 1⟩}

/-- The Jacobi polynomial `jacobiPoly R` is multilinear. -/
theorem isMultilinear_jacobiPoly : IsMultilinear (jacobiPoly R) :=
  ((isMultilinear_of3_r R 0 1 2 (by decide) (by decide) (by decide)).add
    (isMultilinear_of3_r R 1 2 0 (by decide) (by decide) (by decide))).add
    (isMultilinear_of3_r R 2 0 1 (by decide) (by decide) (by decide))

/-- `abAlgIdentities R` is an operadic identity set. -/
theorem isOperadicSet_abAlgIdentities : IsOperadicSet (abAlgIdentities R) := by
  rintro _ rfl; exact isMultilinear_of2 R 0 1 (by decide)

/-- `comIdentities R` is an operadic identity set. -/
theorem isOperadicSet_comIdentities : IsOperadicSet (comIdentities R) := by
  rintro _ rfl
  exact (isMultilinear_of2 R 0 1 (by decide)).sub (isMultilinear_of2 R 1 0 (by decide))

/-- `acomIdentities R` is an operadic identity set. -/
theorem isOperadicSet_acomIdentities : IsOperadicSet (acomIdentities R) := by
  rintro _ rfl
  exact (isMultilinear_of2 R 0 1 (by decide)).add (isMultilinear_of2 R 1 0 (by decide))

/-- `assocIdentities R` is an operadic identity set. -/
theorem isOperadicSet_assocIdentities : IsOperadicSet (assocIdentities R) := by
  rintro _ rfl; exact (isMultilinear_of3_r R 0 1 2 (by decide) (by decide) (by decide)).sub
    (isMultilinear_of3_l R 0 1 2 (by decide) (by decide) (by decide))

/-- `cassocIdentities R` is an operadic identity set. -/
theorem isOperadicSet_cassocIdentities : IsOperadicSet (cassocIdentities R) := by
  rintro x (hx | hx)
  exacts [isOperadicSet_comIdentities R x hx, isOperadicSet_assocIdentities R x hx]

/-- `lieOperadicIdentities R` is an operadic identity set. -/
theorem isOperadicSet_lieOperadicIdentities : IsOperadicSet (lieOperadicIdentities R) := by
  rintro x (hx | rfl); exacts [isOperadicSet_acomIdentities R x hx, isMultilinear_jacobiPoly R]

/-- `jacobiJordanIdentities R` is an operadic identity set. -/
theorem isOperadicSet_jacobiJordanIdentities : IsOperadicSet (jacobiJordanIdentities R) := by
  rintro x (hx | rfl); exacts [isOperadicSet_comIdentities R x hx, isMultilinear_jacobiPoly R]

/-- `acaAssocIdentities R` is an operadic identity set. -/
theorem isOperadicSet_acaAssocIdentities : IsOperadicSet (acaAssocIdentities R) := by
  rintro x (hx | rfl); · exact isOperadicSet_acomIdentities R x hx
  · exact (isMultilinear_of3_r R 0 1 2 (by decide) (by decide) (by decide)).add
      (isMultilinear_of3_l R 0 1 2 (by decide) (by decide) (by decide))

/-- `rightLeibnizIdentities R` is an operadic identity set. -/
theorem isOperadicSet_rightLeibnizIdentities : IsOperadicSet (rightLeibnizIdentities R) := by
  rintro _ rfl
  exact ((isMultilinear_of3_l R 0 1 2 (by decide) (by decide) (by decide)).sub
    (isMultilinear_of3_l R 0 2 1 (by decide) (by decide) (by decide))).sub
    (isMultilinear_of3_r R 0 1 2 (by decide) (by decide) (by decide))

/-- `altIdentities R` is a homogeneous identity set. -/
theorem isHomogeneousSet_altIdentities : IsHomogeneousSet (altIdentities R) := by
  have hsub {w₁ w₂ : FreeMagma (Fin 2)} (hwt : w₂.wordType = w₁.wordType) :
      IsHomogeneous (MonoidAlgebra.single w₁ (1 : R) - MonoidAlgebra.single w₂ 1) :=
    ⟨w₁.wordType, fun w hw ↦ by
      rw [sub_eq_add_neg] at hw; rcases mem_support_add hw with h | h
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
      · rw [support_neg] at h; rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h), hwt]⟩
  rintro _ (rfl | rfl) <;> simp only [of_eq_single, single_mul_single, one_mul] <;>
    exact hsub (by ext i; fin_cases i <;> simp)

/-- Adjoining multilinear degree-`(k + 1)` nilpotency identities preserves operadicity. -/
theorem IsOperadicSet.nilpotentIdentities {k : ℕ}
    {I : Set (Σ n : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin n))} (hI : IsOperadicSet I) :
    IsOperadicSet (nilpotentIdentities R k I) := by
  rintro x (hx | ⟨w, hw, rfl⟩); exacts [hI x hx, isMultilinear_single hw 1]

section Characterizations
variable {R} {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]
private lemma satisfiesIdentity_fin1_iff {p : FreeNonUnitalNonAssocAlgebra R (Fin 1)}
    {P : A → Prop} (hp : ∀ a : Fin 1 → A, eval a p = 0 ↔ P (a 0)) :
    SatisfiesIdentity p A ↔ ∀ x : A, P x :=
  ⟨fun h x ↦ (hp ![x]).mp (h ![x]), fun h a ↦ (hp a).mpr (h (a 0))⟩

private lemma satisfiesIdentity_fin2_iff {p : FreeNonUnitalNonAssocAlgebra R (Fin 2)}
    {P : A → A → Prop} (hp : ∀ a : Fin 2 → A, eval a p = 0 ↔ P (a 0) (a 1)) :
    SatisfiesIdentity p A ↔ ∀ x y : A, P x y :=
  ⟨fun h x y ↦ (hp ![x, y]).mp (h ![x, y]), fun h a ↦ (hp a).mpr (h (a 0) (a 1))⟩

private lemma satisfiesIdentity_fin3_iff {p : FreeNonUnitalNonAssocAlgebra R (Fin 3)}
    {P : A → A → A → Prop} (hp : ∀ a : Fin 3 → A, eval a p = 0 ↔ P (a 0) (a 1) (a 2)) :
    SatisfiesIdentity p A ↔ ∀ x y z : A, P x y z :=
  ⟨fun h x y z ↦ (hp ![x, y, z]).mp (h ![x, y, z]), fun h a ↦ (hp a).mpr (h (a 0) (a 1) (a 2))⟩

theorem satisfiesIdentities_abAlgIdentities_iff :
    SatisfiesIdentities (abAlgIdentities R) A ↔ ∀ x y : A, x * y = 0 := by
  rw [abAlgIdentities, satisfiesIdentities_singleton_iff]
  exact satisfiesIdentity_fin2_iff fun _ ↦ by simp

theorem satisfiesIdentities_comIdentities_iff :
    SatisfiesIdentities (comIdentities R) A ↔ ∀ x y : A, x * y = y * x := by
  rw [comIdentities, satisfiesIdentities_singleton_iff]
  exact satisfiesIdentity_fin2_iff fun _ ↦ by simp [sub_eq_zero]

theorem satisfiesIdentities_acomIdentities_iff :
    SatisfiesIdentities (acomIdentities R) A ↔ ∀ x y : A, x * y + y * x = 0 := by
  rw [acomIdentities, satisfiesIdentities_singleton_iff]
  exact satisfiesIdentity_fin2_iff fun _ ↦ by simp

theorem satisfiesIdentities_assocIdentities_iff :
    SatisfiesIdentities (assocIdentities R) A ↔ ∀ x y z : A, x * (y * z) = x * y * z := by
  rw [assocIdentities, satisfiesIdentities_singleton_iff]
  exact satisfiesIdentity_fin3_iff fun _ ↦ by simp [sub_eq_zero]

theorem satisfiesIdentities_cassocIdentities_iff :
    SatisfiesIdentities (cassocIdentities R) A ↔
      (∀ x y : A, x * y = y * x) ∧ (∀ x y z : A, x * (y * z) = x * y * z) := by
  rw [cassocIdentities, satisfiesIdentities_union_iff,
    satisfiesIdentities_comIdentities_iff, satisfiesIdentities_assocIdentities_iff]

/-- Characterization of `altIdentities R`, bridged directly to `IsAlternative A`. -/
theorem satisfiesIdentities_altIdentities_iff :
    SatisfiesIdentities (altIdentities R) A ↔ IsAlternative A := by
  rw [altIdentities, satisfiesIdentities_insert_iff, satisfiesIdentities_singleton_iff,
    isAlternative_iff, isLeftAlternative_iff, isRightAlternative_iff,
    satisfiesIdentity_fin2_iff (P := fun x y ↦ y * x * x = y * (x * x))
      (fun _ ↦ by simp [sub_eq_zero]),
    satisfiesIdentity_fin2_iff (P := fun x y ↦ x * (x * y) = x * x * y)
      (fun _ ↦ by simp [sub_eq_zero])]
  exact ⟨fun ⟨hr, hl⟩ ↦ ⟨fun x y ↦ (hl x y).symm, fun x y ↦ hr y x⟩,
    fun ⟨hl, hr⟩ ↦ ⟨fun x y ↦ hr y x, fun x y ↦ (hl x y).symm⟩⟩

/-- Every associative algebra satisfies `altIdentities R`. -/
theorem satisfiesIdentities_altIdentities_of_assoc
    (h : SatisfiesIdentities (assocIdentities R) A) : SatisfiesIdentities (altIdentities R) A := by
  rw [satisfiesIdentities_assocIdentities_iff] at h
  rw [satisfiesIdentities_altIdentities_iff, isAlternative_iff,
    isLeftAlternative_iff, isRightAlternative_iff]
  exact ⟨fun x y ↦ (h x x y).symm, fun x y ↦ (h x y y).symm⟩

/-- Zorn's split octonion algebra `TauCeti.Octonion R` satisfies `altIdentities R`. -/
theorem satisfiesIdentities_altIdentities_octonion :
    SatisfiesIdentities (altIdentities R) (TauCeti.Octonion R) :=
  satisfiesIdentities_altIdentities_iff.mpr inferInstance

/-- Over any nontrivial commutative ring `R`, `TauCeti.Octonion R` is not associative. -/
theorem not_satisfiesIdentities_assocIdentities_octonion [Nontrivial R] :
    ¬ SatisfiesIdentities (assocIdentities R) (TauCeti.Octonion R) := fun h ↦
  TauCeti.Octonion.not_associative
    ⟨fun x y z ↦ (satisfiesIdentities_assocIdentities_iff.mp h x y z).symm⟩

private lemma satisfiesIdentity_jacobiPoly_iff :
    SatisfiesIdentity (jacobiPoly R) A ↔
      ∀ x y z : A, x * (y * z) + y * (z * x) + z * (x * y) = 0 :=
  satisfiesIdentity_fin3_iff fun _ ↦ by simp [jacobiPoly]

theorem satisfiesIdentities_lieIdentities_iff :
    SatisfiesIdentities (lieIdentities R) A ↔
      (∀ x : A, x * x = 0) ∧ (∀ x y z : A, x * (y * z) + y * (z * x) + z * (x * y) = 0) := by
  rw [lieIdentities, satisfiesIdentities_insert_iff, satisfiesIdentities_singleton_iff]
  exact and_congr (satisfiesIdentity_fin1_iff fun _ ↦ by simp) satisfiesIdentity_jacobiPoly_iff

theorem satisfiesIdentities_lieOperadicIdentities_iff :
    SatisfiesIdentities (lieOperadicIdentities R) A ↔
      (∀ x y : A, x * y + y * x = 0) ∧
        (∀ x y z : A, x * (y * z) + y * (z * x) + z * (x * y) = 0) := by
  rw [lieOperadicIdentities, satisfiesIdentities_union_iff, satisfiesIdentities_acomIdentities_iff,
    satisfiesIdentities_singleton_iff, satisfiesIdentity_jacobiPoly_iff]

/-- Every Lie algebra (`x * x = 0` + Jacobi) satisfies `lieOperadicIdentities R`. -/
theorem satisfiesIdentities_lieOperadicIdentities_of_lieIdentities
    (h : SatisfiesIdentities (lieIdentities R) A) :
    SatisfiesIdentities (lieOperadicIdentities R) A := by
  rw [satisfiesIdentities_lieIdentities_iff] at h
  rw [satisfiesIdentities_lieOperadicIdentities_iff]
  refine ⟨fun x y ↦ ?_, h.2⟩
  have hxy := h.1 (x + y); rw [add_mul, mul_add, mul_add, h.1 x, h.1 y, zero_add, add_zero] at hxy
  exact hxy

theorem satisfiesIdentities_lieIdentities_iff_lieOperadicIdentities
    (h2 : ∀ x : A, x + x = 0 → x = 0) :
    SatisfiesIdentities (lieIdentities R) A ↔ SatisfiesIdentities (lieOperadicIdentities R) A :=
  ⟨satisfiesIdentities_lieOperadicIdentities_of_lieIdentities, fun h ↦ by
    rw [satisfiesIdentities_lieOperadicIdentities_iff] at h
    rw [satisfiesIdentities_lieIdentities_iff]; exact ⟨fun x ↦ h2 (x * x) (h.1 x x), h.2⟩⟩

theorem satisfiesIdentities_lieIdentities_iff_lieOperadicIdentities_of_isUnit_two
    (h2 : IsUnit (2 : R)) :
    SatisfiesIdentities (lieIdentities R) A ↔ SatisfiesIdentities (lieOperadicIdentities R) A :=
  satisfiesIdentities_lieIdentities_iff_lieOperadicIdentities fun x hx ↦ by
    obtain ⟨u, hu⟩ := h2; have h2x : (2 : R) • x = 0 := by rw [two_smul]; exact hx
    simpa [← hu, smul_smul] using congr_arg (fun y : A ↦ ((u⁻¹ : Rˣ) : R) • y) h2x

theorem satisfiesIdentities_jacobiJordanIdentities_iff :
    SatisfiesIdentities (jacobiJordanIdentities R) A ↔
      (∀ x y : A, x * y = y * x) ∧
        (∀ x y z : A, x * (y * z) + y * (z * x) + z * (x * y) = 0) := by
  rw [jacobiJordanIdentities, satisfiesIdentities_union_iff, satisfiesIdentities_comIdentities_iff,
    satisfiesIdentities_singleton_iff, satisfiesIdentity_jacobiPoly_iff]

theorem satisfiesIdentities_acaAssocIdentities_iff :
    SatisfiesIdentities (acaAssocIdentities R) A ↔
      (∀ x y : A, x * y + y * x = 0) ∧ (∀ x y z : A, x * (y * z) + x * y * z = 0) := by
  rw [acaAssocIdentities, satisfiesIdentities_union_iff, satisfiesIdentities_acomIdentities_iff,
    satisfiesIdentities_singleton_iff]
  exact and_congr Iff.rfl (satisfiesIdentity_fin3_iff fun _ ↦ by simp)

theorem satisfiesIdentities_rightLeibnizIdentities_iff :
    SatisfiesIdentities (rightLeibnizIdentities R) A ↔
      ∀ x y z : A, x * (y * z) = x * y * z - x * z * y := by
  rw [rightLeibnizIdentities, satisfiesIdentities_singleton_iff]
  exact satisfiesIdentity_fin3_iff fun _ ↦ by
    rw [eval_sub, eval_sub, eval_mul, eval_mul, eval_mul, eval_mul, eval_mul, eval_mul,
      eval_of, eval_of, eval_of, sub_eq_zero, eq_comm]

/-- An algebra satisfying `rightLeibnizIdentities R` carries a `RightLeibnizRing` structure. -/
@[instance_reducible]
def toRightLeibnizRing (h : SatisfiesIdentities (rightLeibnizIdentities R) A) :
    RightLeibnizRing A where
  bracket x y := x * y; add_lie := add_mul; lie_add := mul_add
  lie_leibniz := satisfiesIdentities_rightLeibnizIdentities_iff.mp h

/-- An algebra satisfying `rightLeibnizIdentities R` carries a `RightLeibnizAlgebra R A`. -/
@[instance_reducible]
def toRightLeibnizAlgebra (h : SatisfiesIdentities (rightLeibnizIdentities R) A) :
    @RightLeibnizAlgebra R A _ (toRightLeibnizRing h) :=
  let _ := toRightLeibnizRing h
  { toModule := (inferInstance : Module R A)
    smul_lie := smul_mul_assoc
    lie_smul := mul_smul_comm }

theorem satisfiesIdentities_nilpotentIdentities_iff (k : ℕ)
    (I : Set (Σ n : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin n))) :
    SatisfiesIdentities (nilpotentIdentities R k I) A ↔ SatisfiesIdentities I A ∧
      ∀ w : FreeMagma (Fin (k + 1)), w.IsMultilinear →
        ∀ a : Fin (k + 1) → A, FreeMagma.lift a w = 0 := by
  rw [nilpotentIdentities, satisfiesIdentities_union_iff]
  refine and_congr Iff.rfl ⟨fun h w hw a ↦ ?_, fun h x hx a ↦ ?_⟩
  · simpa [eval_single] using h ⟨k + 1, MonoidAlgebra.single w 1⟩ ⟨w, hw, rfl⟩ a
  · rcases hx with ⟨w, hw, rfl⟩; simpa [eval_single] using h w hw a

/-- Every algebra satisfying `nilpotentIdentities R k I` annihilates all words of degree `k + 1` in
arbitrary variable sets. -/
theorem lift_eq_zero_of_satisfiesIdentities_nilpotent {k : ℕ}
    {I : Set (Σ n : ℕ, FreeNonUnitalNonAssocAlgebra R (Fin n))}
    (hA : SatisfiesIdentities (nilpotentIdentities R k I) A) {S : Type*}
    (w : FreeMagma S) (hw : w.degree = k + 1) (a : S → A) : FreeMagma.lift a w = 0 := by
  obtain ⟨u, f, hu, rfl⟩ := w.exists_multilinear_map_eq_of_degree_eq hw
  have hcomp : (FreeMagma.lift a).comp (FreeMagma.map f) = FreeMagma.lift (a ∘ f) := by ext; simp
  rw [← MulHom.comp_apply, hcomp]
  exact ((satisfiesIdentities_nilpotentIdentities_iff k I).mp hA).2 u hu (a ∘ f)
end Characterizations

/-- Underlying `NonUnitalNonAssocRing` of a `RightLeibnizRing` via `x * y := ⁅x, y⁆`. -/
@[instance_reducible]
def _root_.RightLeibnizRing.toNonUnitalNonAssocRing (L : Type*) [RightLeibnizRing L] :
    NonUnitalNonAssocRing L :=
  { mul := Bracket.bracket, left_distrib := RightLeibnizRing.lie_add,
    right_distrib := RightLeibnizRing.add_lie, zero_mul := RightLeibnizRing.zero_lie,
    mul_zero := RightLeibnizRing.lie_zero }

/-- Every `RightLeibnizAlgebra R L` satisfies `rightLeibnizIdentities R` under `x * y := ⁅x, y⁆`. -/
theorem satisfiesIdentities_rightLeibnizIdentities_of_rightLeibnizAlgebra {L : Type*}
    [RightLeibnizRing L] [RightLeibnizAlgebra R L] :
    let _ := RightLeibnizRing.toNonUnitalNonAssocRing L
    let _ : IsScalarTower R L L := ⟨RightLeibnizAlgebra.smul_lie⟩
    let _ : SMulCommClass R L L := ⟨fun r x y ↦ (RightLeibnizAlgebra.lie_smul r x y).symm⟩
    SatisfiesIdentities (rightLeibnizIdentities R) L := by
  let _ := RightLeibnizRing.toNonUnitalNonAssocRing L
  let _ : IsScalarTower R L L := ⟨RightLeibnizAlgebra.smul_lie⟩
  let _ : SMulCommClass R L L := ⟨fun r x y ↦ (RightLeibnizAlgebra.lie_smul r x y).symm⟩
  exact satisfiesIdentities_rightLeibnizIdentities_iff.mpr RightLeibnizRing.lie_leibniz

/-- Characterization of `boolRngIdentities` over `ZMod 2`: commutative, associative, idempotent. -/
theorem satisfiesIdentities_boolRngIdentities_iff {A : Type*} [NonUnitalNonAssocRing A]
    [Module (ZMod 2) A] [IsScalarTower (ZMod 2) A A] [SMulCommClass (ZMod 2) A A] :
    SatisfiesIdentities boolRngIdentities A ↔ (∀ x y : A, x * y = y * x) ∧
      (∀ x y z : A, x * (y * z) = x * y * z) ∧ (∀ x : A, x * x = x) := by
  rw [boolRngIdentities, satisfiesIdentities_union_iff, satisfiesIdentities_cassocIdentities_iff,
    and_assoc, satisfiesIdentities_singleton_iff]
  exact and_congr Iff.rfl
    (and_congr Iff.rfl (satisfiesIdentity_fin1_iff fun _ ↦ by simp [sub_eq_zero]))

/-- Over any nontrivial commutative ring `R`, `x * x - x` is not homogeneous. -/
theorem not_isHomogeneous_idempotentPoly [Nontrivial R] :
    ¬ IsHomogeneous (of R (0 : Fin 1) * of R 0 - of R 0) := by
  rw [of_eq_single, single_mul_single, one_mul]; rintro ⟨τ, hτ⟩
  have hne : FreeMagma.of (0 : Fin 1) * FreeMagma.of 0 ≠ FreeMagma.of 0 :=
    fun h ↦ absurd (congr_arg FreeMagma.degree h) (by decide)
  have h1 := hτ _ ((mem_support_single_sub_single hne one_ne_zero one_ne_zero).mpr (Or.inl rfl))
  have h2 := hτ _ ((mem_support_single_sub_single hne one_ne_zero one_ne_zero).mpr (Or.inr rfl))
  have h0 := congr_arg (fun f : Fin 1 →₀ ℕ ↦ f 0) (h1.trans h2.symm); simp at h0

/-- `boolRngIdentities` is not a homogeneous identity set. -/
theorem not_isHomogeneousSet_boolRngIdentities : ¬ IsHomogeneousSet boolRngIdentities := fun h ↦
  not_isHomogeneous_idempotentPoly (ZMod 2) (h _ (Or.inr rfl))

section Witnesses
variable [Nontrivial R]
/-- The monomial `(x * x) * (y * z)` has type `(2, 1, 1)` and degree `4`. -/
theorem witness_monomial_xx_yz :
    let w : FreeMagma (Fin 3) :=
      (FreeMagma.of 0 * FreeMagma.of 0) * (FreeMagma.of 1 * FreeMagma.of 2)
    let p : FreeNonUnitalNonAssocAlgebra R (Fin 3) := (of R 0 * of R 0) * (of R 1 * of R 2)
    IsMonomial p ∧ degree p = 4 ∧ w.varCount 0 = 2 ∧ w.varCount 1 = 1 ∧ w.varCount 2 = 1 := by
  dsimp only; simp only [of_eq_single, single_mul_single, one_mul]
  exact ⟨isMonomial_single one_ne_zero, by rw [degree_single_of_ne_zero one_ne_zero]; rfl,
    by simp, by simp, by simp⟩

/-- `(x * x) * y + x * (x * y)` is homogeneous of degree `3`, neither multilinear nor monomial. -/
theorem witness_homogeneous_not_multilinear :
    let p : FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
      (of R 0 * of R 0) * of R 1 + of R 0 * (of R 0 * of R 1)
    IsHomogeneous p ∧ degree p = 3 ∧ ¬ IsMultilinear p ∧ ¬ IsMonomial p := by
  dsimp only; simp only [of_eq_single, single_mul_single, one_mul]
  let w₁ : FreeMagma (Fin 3) := (FreeMagma.of 0 * FreeMagma.of 0) * FreeMagma.of 1
  let w₂ : FreeMagma (Fin 3) := FreeMagma.of 0 * (FreeMagma.of 0 * FreeMagma.of 1)
  have hne : w₁ ≠ w₂ := fun h ↦ by
    injection h with hL _; exact absurd (congr_arg FreeMagma.degree hL) (by decide)
  have hm₁ := (mem_support_single_add_single (R := R) hne one_ne_zero one_ne_zero).mpr (Or.inl rfl)
  have hm₂ := (mem_support_single_add_single (R := R) hne one_ne_zero one_ne_zero).mpr (Or.inr rfl)
  refine ⟨⟨w₁.wordType, fun w hw ↦ ?_⟩,
    by rw [degree_single_add_single hne one_ne_zero one_ne_zero]; rfl,
    fun hml ↦ by have h0 := hml w₁ hm₁ 0; simp [w₁] at h0,
    not_isMonomial_of_mem_support_ne hm₁ hm₂ hne⟩
  rcases (mem_support_single_add_single hne one_ne_zero one_ne_zero).mp hw with rfl | rfl
  · rfl
  · ext i; fin_cases i <;> simp [w₁, w₂]

/-- `(x * y) * z - x * (y * z)` is multilinear of degree `3`, but not a monomial. -/
theorem witness_multilinear_not_monomial :
    let p : FreeNonUnitalNonAssocAlgebra R (Fin 3) :=
      (of R 0 * of R 1) * of R 2 - of R 0 * (of R 1 * of R 2)
    IsMultilinear p ∧ IsHomogeneous p ∧ degree p = 3 ∧ ¬ IsMonomial p := by
  dsimp only
  have hml : IsMultilinear ((of R (0 : Fin 3) * of R 1) * of R 2 - of R 0 * (of R 1 * of R 2)) :=
    (isMultilinear_of3_l R 0 1 2 (by decide) (by decide) (by decide)).sub
      (isMultilinear_of3_r R 0 1 2 (by decide) (by decide) (by decide))
  have hne : (FreeMagma.of (0 : Fin 3) * FreeMagma.of 1) * FreeMagma.of 2 ≠
      FreeMagma.of 0 * (FreeMagma.of 1 * FreeMagma.of 2) := fun h ↦ by
    injection h with hL _; exact absurd (congr_arg FreeMagma.degree hL) (by decide)
  refine ⟨hml, hml.isHomogeneous, ?_, ?_⟩ <;> simp only [of_eq_single, single_mul_single, one_mul]
  · rw [degree_single_sub_single hne one_ne_zero one_ne_zero]; rfl
  · exact not_isMonomial_of_mem_support_ne
      ((mem_support_single_sub_single hne one_ne_zero one_ne_zero).mpr (Or.inl rfl))
      ((mem_support_single_sub_single hne one_ne_zero one_ne_zero).mpr (Or.inr rfl)) hne

/-- The polynomial `(x * x) * y + (y * z) * x` is not homogeneous. -/
theorem witness_not_homogeneous :
    ¬ IsHomogeneous ((of R (0 : Fin 3) * of R 0) * of R 1 + (of R 1 * of R 2) * of R 0) := by
  simp only [of_eq_single, single_mul_single, one_mul]
  let w₁ : FreeMagma (Fin 3) := (FreeMagma.of 0 * FreeMagma.of 0) * FreeMagma.of 1
  let w₂ : FreeMagma (Fin 3) := (FreeMagma.of 1 * FreeMagma.of 2) * FreeMagma.of 0
  have hne : w₁ ≠ w₂ := fun h ↦ by
    have h0 := congr_arg (fun u : FreeMagma (Fin 3) ↦ u.varCount 0) h; simp [w₁, w₂] at h0
  rintro ⟨τ, hτ⟩
  have h1 := hτ w₁ ((mem_support_single_add_single hne one_ne_zero one_ne_zero).mpr (Or.inl rfl))
  have h2 := hτ w₂ ((mem_support_single_add_single hne one_ne_zero one_ne_zero).mpr (Or.inr rfl))
  have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) (h1.trans h2.symm); simp [w₁, w₂] at h0

/-- `assocIdentities R` is quadratic (`degree = 3`), whereas `nilpotentIdentities R 3 ∅` is not. -/
theorem witness_isQuadraticSet :
    IsQuadraticSet (assocIdentities R) ∧ ¬ IsQuadraticSet (nilpotentIdentities R 3 ∅) := by
  refine ⟨?_, ?_⟩
  · rintro _ rfl; right; dsimp only; simp only [of_eq_single, single_mul_single, one_mul]
    have hne : FreeMagma.of (0 : Fin 3) * (FreeMagma.of 1 * FreeMagma.of 2) ≠
        (FreeMagma.of 0 * FreeMagma.of 1) * FreeMagma.of 2 := fun h ↦ by
      injection h with hL _; exact absurd (congr_arg FreeMagma.degree hL) (by decide)
    rw [degree_single_sub_single hne one_ne_zero one_ne_zero]; rfl
  · intro hq
    let w : FreeMagma (Fin 4) :=
      (FreeMagma.of 0 * FreeMagma.of 1) * (FreeMagma.of 2 * FreeMagma.of 3)
    have hdeg := hq ⟨4, MonoidAlgebra.single w 1⟩
      (Or.inr ⟨w, fun j ↦ by fin_cases j <;> simp [w], rfl⟩)
    rw [degree_single_of_ne_zero one_ne_zero] at hdeg; simp [w] at hdeg
end Witnesses
end StandardVarieties
end FreeNonUnitalNonAssocAlgebra
