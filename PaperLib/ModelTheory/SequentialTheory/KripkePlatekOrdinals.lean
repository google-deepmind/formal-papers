module

public import PaperLib.ModelTheory.SequentialTheory.KripkePlatek

import TauCeti.ModelTheory.Semantics

/-!
# Set-Theoretic Formulas, Transitive Supersets, and Finite-Ordinal Arithmetic in $\mathsf{KP}$

This module develops foundational internal set-theoretic predicates and finite-ordinal arithmetic
inside models of `FirstOrder.SetTheory.kripkePlatekTheory`:

1. **Syntactic $\Delta_0^{\mathrm{Levy}}$ set-theoretic formulas**: `isEmptyFormula`,
   `subsetFormula`, `isSingletonFormula`, `isUpairFormula`, `isKuratowskiPairFormula`,
   `hasPairFormula`, `isBinUnionFormula`, `isSuccFormula`, `isTransitiveFormula`,
   `isOrdinalFormula`, `isFiniteOrdinalFormula`, `isFunctionFormula`, and `isAppFormula`.
2. **Transitive closure containment**: `exists_isTransitive_superset` and
   `exists_isTransitive_superset_tuple` via $\Sigma_1^{\mathrm{Levy}}$-$\in$-induction and
   $\Sigma_1^{\mathrm{Levy}}$-Collection.
3. **Finite-ordinal induction and arithmetic**: `finiteOrdinal_sigma1_induction`,
   $\Delta_0^{\mathrm{Levy}}$ recursion-table formulas `isAddTableFormula` and
   `isMulTableFormula`, and $\Sigma_1^{\mathrm{Levy}}$ graphs `addFormula` and `mulFormula` with
   existence, uniqueness, recursion equations, and order characterization.

## Main declarations

- `FirstOrder.SetTheory.isEmptyFormula`, `subsetFormula`, `isSingletonFormula`, `isUpairFormula`,
  `isKuratowskiPairFormula`, `hasPairFormula`, `isBinUnionFormula`, `isSuccFormula`,
  `isTransitiveFormula`, `isOrdinalFormula`, `isFiniteOrdinalFormula`, `isFunctionFormula`,
  `isAppFormula`: syntactic $\Delta_0^{\mathrm{Levy}}$ set-theoretic predicates.
- `FirstOrder.SetTheory.exists_isTransitive_superset`,
  `FirstOrder.SetTheory.exists_isTransitive_superset_tuple`: transitive closure containment.
- `FirstOrder.SetTheory.finiteOrdinal_sigma1_induction`,
  `FirstOrder.SetTheory.isAddTableFormula`, `FirstOrder.SetTheory.addFormula`,
  `FirstOrder.SetTheory.isMulTableFormula`, `FirstOrder.SetTheory.mulFormula`: finite-ordinal
  $\Sigma_1^{\mathrm{Levy}}$-induction and definable addition and multiplication.
-/

@[expose] public section

namespace FirstOrder.SetTheory

open FirstOrder FirstOrder.Language BoundedFormula

section SatHelpers

private abbrev memM {M : Type*} [Language.setTheory.Structure M] (x y : M) : Prop :=
  Structure.RelMap Language.setTheory.memSymb ![x, y]

private lemma fin_snoc_default1 {α : Type*} (a : α) :
    Fin.snoc (default : Fin 0 → α) a = ![a] := by
  ext i; fin_cases i; rfl

private lemma fin_snoc_single {α : Type*} (a b : α) : Fin.snoc ![a] b = ![a, b] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_pair {α : Type*} (a b c : α) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_triple {α : Type*} (a b c d : α) :
    Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext i; fin_cases i <;> rfl

private lemma fin_snoc_eq_ite {n : ℕ} {α : Type*} (xs : Fin n → α) (a : α) (i : Fin (n + 1)) :
    Fin.snoc (α := fun _ ↦ α) xs a i = if h : i.val < n then xs ⟨i.val, h⟩ else a := by
  refine Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc, j.isLt]) i

private lemma realize_bvar_M {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (xs : Fin k → M) (i : Fin k) :
    (&i : Language.setTheory.Term (Empty ⊕ Fin k)).realize (Sum.elim Empty.elim xs) = xs i := rfl

private lemma realize_subst1 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 1)
    (t : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i; rfl)

private lemma realize_subst2 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 2)
    (t₀ t₁ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst3 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 3)
    (t₀ t₁ t₂ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst4 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

private lemma realize_subst5 {M : Type*} [Language.setTheory.Structure M] {k : ℕ}
    (φ : Language.setTheory.BoundedFormula Empty 5)
    (t₀ t₁ t₂ t₃ t₄ : Language.setTheory.Term (Empty ⊕ Fin k)) (xs : Fin k → M) :
    (φ.substBound ![t₀, t₁, t₂, t₃, t₄]).Realize Empty.elim xs ↔
      φ.Realize Empty.elim ![t₀.realize (Sum.elim Empty.elim xs),
        t₁.realize (Sum.elim Empty.elim xs), t₂.realize (Sum.elim Empty.elim xs),
        t₃.realize (Sum.elim Empty.elim xs), t₄.realize (Sum.elim Empty.elim xs)] :=
  (realize_substBound _ _ _ _).trans <| iff_of_eq <|
    congrArg (φ.Realize Empty.elim) (funext fun i ↦ by fin_cases i <;> rfl)

end SatHelpers

/-! ### 1. Syntactic Set-Theoretic Formulas -/

section KPSetFormulas

/-- Formula `&0 = ∅` (empty set predicate), `IsLevyDelta0`. -/
def isEmptyFormula : Language.setTheory.BoundedFormula Empty 1 := bdAllMem (&0) ⊥

theorem isEmptyFormula_def : isEmptyFormula = bdAllMem (&0) ⊥ := rfl

theorem isLevyDelta0_isEmptyFormula : isEmptyFormula.IsLevyDelta0 := .bdAllMem _ .falsum

@[simp, grind =] theorem realize_isEmptyFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x : M) :
    isEmptyFormula.Realize Empty.elim ![x] ↔
      ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, x] := by
  simp [isEmptyFormula]

/-- Formula `&0 ⊆ &1` (subset predicate), `IsLevyDelta0`. -/
def subsetFormula : Language.setTheory.BoundedFormula Empty 2 :=
  bdAllMem (&0) (memFormula (&2) (&1))

theorem subsetFormula_def : subsetFormula = bdAllMem (&0) (memFormula (&2) (&1)) := rfl

theorem isLevyDelta0_subsetFormula : subsetFormula.IsLevyDelta0 := .bdAllMem _ (.rel _ _)

@[simp, grind =] theorem realize_subsetFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x y : M) :
    subsetFormula.Realize Empty.elim ![x, y] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, x] →
        Structure.RelMap Language.setTheory.memSymb ![z, y] := by
  simp [subsetFormula]

/-- Formula `&1 = {&0}` (singleton predicate), `IsLevyDelta0`. -/
def isSingletonFormula : Language.setTheory.BoundedFormula Empty 2 :=
  memFormula (&0) (&1) ⊓ bdAllMem (&1) (&2 =' &0)

theorem isSingletonFormula_def :
    isSingletonFormula = (memFormula (&0) (&1) ⊓ bdAllMem (&1) (&2 =' &0)) := rfl

theorem isLevyDelta0_isSingletonFormula : isSingletonFormula.IsLevyDelta0 :=
  (isLevyDelta0_memFormula _ _).inf (.bdAllMem _ (.equal _ _))

@[simp, grind =] theorem realize_isSingletonFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a p : M) :
    isSingletonFormula.Realize Empty.elim ![a, p] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = a := by
  simp only [isSingletonFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdAllMem,
    BoundedFormula.realize_bdEqual, fin_snoc_pair, realize_bvar_M, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact ⟨fun ⟨ha, hz⟩ z ↦ ⟨fun hzp ↦ hz z hzp, fun hza ↦ hza ▸ ha⟩,
    fun h ↦ ⟨(h a).2 rfl, fun z hz ↦ (h z).1 hz⟩⟩

/-- Formula `&2 = {&0, &1}` (unordered pair predicate), `IsLevyDelta0`. -/
def isUpairFormula : Language.setTheory.BoundedFormula Empty 3 :=
  memFormula (&0) (&2) ⊓ memFormula (&1) (&2) ⊓ bdAllMem (&2) ((&3 =' &0) ⊔ (&3 =' &1))

theorem isUpairFormula_def :
    isUpairFormula = (memFormula (&0) (&2) ⊓ memFormula (&1) (&2) ⊓
      bdAllMem (&2) ((&3 =' &0) ⊔ (&3 =' &1))) := rfl

theorem isLevyDelta0_isUpairFormula : isUpairFormula.IsLevyDelta0 :=
  ((isLevyDelta0_memFormula _ _).inf (isLevyDelta0_memFormula _ _)).inf
    (.bdAllMem _ ((IsLevyDelta0.equal _ _).sup (.equal _ _)))

@[simp, grind =] theorem realize_isUpairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a b p : M) :
    isUpairFormula.Realize Empty.elim ![a, b, p] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = a ∨ z = b := by
  simp only [isUpairFormula, BoundedFormula.realize_inf, realize_memFormula, realize_bdAllMem,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, fin_snoc_triple, realize_bvar_M,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  exact ⟨fun ⟨⟨ha, hb⟩, hz⟩ z ↦
      ⟨fun hzp ↦ hz z hzp, by rintro (rfl | rfl) <;> [exact ha; exact hb]⟩,
    fun h ↦ ⟨⟨(h a).2 (Or.inl rfl), (h b).2 (Or.inr rfl)⟩, fun z hz ↦ (h z).1 hz⟩⟩

/-- Formula `&2 = ⟨&0, &1⟩` (Kuratowski ordered pair `{{&0}, {&0, &1}}`), `IsLevyDelta0`. -/
def isKuratowskiPairFormula : Language.setTheory.BoundedFormula Empty 3 :=
  bdExMem (&2) (bdExMem (&2)
    (isSingletonFormula.substBound ![&0, &3] ⊓
     isUpairFormula.substBound ![&0, &1, &4] ⊓
     bdAllMem (&2) ((&5 =' &3) ⊔ (&5 =' &4))))

theorem isKuratowskiPairFormula_def :
    isKuratowskiPairFormula =
      bdExMem (&2) (bdExMem (&2)
        (isSingletonFormula.substBound ![&0, &3] ⊓
         isUpairFormula.substBound ![&0, &1, &4] ⊓
         bdAllMem (&2) ((&5 =' &3) ⊔ (&5 =' &4)))) := rfl

theorem isLevyDelta0_isKuratowskiPairFormula : isKuratowskiPairFormula.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _
    (((isLevyDelta0_substBound isLevyDelta0_isSingletonFormula _).inf
      (isLevyDelta0_substBound isLevyDelta0_isUpairFormula _)).inf
      (.bdAllMem _ ((IsLevyDelta0.equal _ _).sup (.equal _ _)))))

/-- Realization equivalence for `isKuratowskiPairFormula`. -/
@[simp, grind =] theorem realize_isKuratowskiPairFormula_iff
    {M : Type*} [Language.setTheory.Structure M] (a b p : M) :
    isKuratowskiPairFormula.Realize Empty.elim ![a, b, p] ↔
      ∃ u v : M, (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔ z = a) ∧
        (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, v] ↔ z = a ∨ z = b) ∧
        (∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, p] ↔ z = u ∨ z = v) := by
  simp only [isKuratowskiPairFormula, realize_bdExMem, BoundedFormula.realize_inf,
    realize_bdAllMem, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual,
    realize_subst2, realize_subst3, realize_bvar_M, realize_isSingletonFormula_iff,
    realize_isUpairFormula_iff]
  change (∃ u, memM u p ∧ ∃ v, memM v p ∧ ((∀ z, memM z u ↔ z = a) ∧
    (∀ z, memM z v ↔ z = a ∨ z = b)) ∧ ∀ z, memM z p → z = u ∨ z = v) ↔ _
  exact ⟨fun ⟨u, hup, v, hvp, ⟨hu, hv⟩, hp⟩ ↦
      ⟨u, v, hu, hv, fun z ↦ ⟨fun hzp ↦ hp z hzp, by rintro (rfl | rfl) <;> assumption⟩⟩,
    fun ⟨u, v, hu, hv, hp⟩ ↦ ⟨u, (hp u).2 (Or.inl rfl), v, (hp v).2 (Or.inr rfl),
      ⟨hu, hv⟩, fun z hzp ↦ (hp z).1 hzp⟩⟩

/-- Existence of Kuratowski ordered pairs in models of `kripkePlatekTheory`. -/
theorem kp_kuratowskiPair {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (a b : M) :
    ∃ p : M, isKuratowskiPairFormula.Realize Empty.elim ![a, b, p] := by
  obtain ⟨u, hu⟩ := kp_upair a a
  obtain ⟨v, hv⟩ := kp_upair a b
  obtain ⟨p, hp⟩ := kp_upair u v
  exact ⟨p, (realize_isKuratowskiPairFormula_iff a b p).2
    ⟨u, v, fun z ↦ (hu z).trans (iff_of_eq (or_self _)), hv, hp⟩⟩

/-- Injectivity of Kuratowski ordered pairs in models of `kripkePlatekTheory`. -/
theorem kuratowskiPair_inj {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a₁ b₁ a₂ b₂ p : M}
    (h₁ : isKuratowskiPairFormula.Realize Empty.elim ![a₁, b₁, p])
    (h₂ : isKuratowskiPairFormula.Realize Empty.elim ![a₂, b₂, p]) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨u₁, v₁, hu₁, hv₁, hp₁⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 h₁
  obtain ⟨u₂, v₂, hu₂, hv₂, hp₂⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 h₂
  have ha : a₁ = a₂ := by
    rcases (hp₂ u₁).1 ((hp₁ u₁).2 (Or.inl rfl)) with rfl | rfl
    · exact (hu₂ a₁).1 ((hu₁ a₁).2 rfl)
    · exact ((hu₁ a₂).1 ((hv₂ a₂).2 (Or.inl rfl))).symm
  refine ⟨ha, ?_⟩
  subst ha
  have hu : u₁ = u₂ := kp_ext fun z ↦ (hu₁ z).trans (hu₂ z).symm
  subst hu
  rcases (hp₂ v₁).1 ((hp₁ v₁).2 (Or.inr rfl)) with rfl | rfl
  · rcases (hp₁ v₂).1 ((hp₂ v₂).2 (Or.inr rfl)) with h21 | h21
    · exact ((hu₁ b₁).1 ((hv₁ b₁).2 (Or.inr rfl))).trans
        ((hu₁ b₂).1 (h21 ▸ (hv₂ b₂).2 (Or.inr rfl))).symm
    · exact ((hu₁ b₁).1 ((hv₁ b₁).2 (Or.inr rfl))).trans
        ((hu₁ b₂).1 (h21 ▸ (hv₂ b₂).2 (Or.inr rfl))).symm
  · rcases (hv₂ b₁).1 ((hv₁ b₁).2 (Or.inr rfl)) with rfl | hbb
    · rcases (hv₁ b₂).1 ((hv₂ b₂).2 (Or.inr rfl)) with rfl | hbb'
      · rfl
      · exact hbb'.symm
    · exact hbb

/-- Formula `⟨&1, &2⟩ ∈ &0` (membership of a Kuratowski pair in a relation), `IsLevyDelta0`. -/
def hasPairFormula : Language.setTheory.BoundedFormula Empty 3 :=
  bdExMem (&0) (isKuratowskiPairFormula.substBound ![&1, &2, &3])

theorem hasPairFormula_def :
    hasPairFormula = bdExMem (&0) (isKuratowskiPairFormula.substBound ![&1, &2, &3]) := rfl

theorem isLevyDelta0_hasPairFormula : hasPairFormula.IsLevyDelta0 :=
  .bdExMem _ (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)

@[simp, grind =] theorem realize_hasPairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (f x y : M) :
    hasPairFormula.Realize Empty.elim ![f, x, y] ↔
      ∃ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] ∧
        isKuratowskiPairFormula.Realize Empty.elim ![x, y, p] := by
  simp only [hasPairFormula, realize_bdExMem, realize_bvar_M, realize_subst3]
  rfl

/-- Formula `&2 = &0 ∪ &1` (binary union predicate), `IsLevyDelta0`. -/
def isBinUnionFormula : Language.setTheory.BoundedFormula Empty 3 :=
  subsetFormula.substBound ![&0, &2] ⊓ subsetFormula.substBound ![&1, &2] ⊓
    bdAllMem (&2) (memFormula (&3) (&0) ⊔ memFormula (&3) (&1))

theorem isBinUnionFormula_def :
    isBinUnionFormula = (subsetFormula.substBound ![&0, &2] ⊓
      subsetFormula.substBound ![&1, &2] ⊓
      bdAllMem (&2) (memFormula (&3) (&0) ⊔ memFormula (&3) (&1))) := rfl

theorem isLevyDelta0_isBinUnionFormula : isBinUnionFormula.IsLevyDelta0 :=
  ((isLevyDelta0_substBound isLevyDelta0_subsetFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_subsetFormula _)).inf
    (.bdAllMem _ ((isLevyDelta0_memFormula _ _).sup (isLevyDelta0_memFormula _ _)))

@[simp, grind =] theorem realize_isBinUnionFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a b u : M) :
    isBinUnionFormula.Realize Empty.elim ![a, b, u] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, u] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, a] ∨
          Structure.RelMap Language.setTheory.memSymb ![z, b] := by
  simp only [isBinUnionFormula, BoundedFormula.realize_inf, realize_subst2, realize_bdAllMem,
    BoundedFormula.realize_sup, realize_memFormula, realize_bvar_M, realize_subsetFormula_iff]
  change ((∀ z, memM z a → memM z u) ∧ (∀ z, memM z b → memM z u)) ∧
    (∀ z, memM z u → memM z a ∨ memM z b) ↔ _
  exact ⟨fun ⟨⟨ha, hb⟩, hu⟩ z ↦
      ⟨fun hzu ↦ hu z hzu, by rintro (h | h) <;> [exact ha _ h; exact hb _ h]⟩,
    fun h ↦ ⟨⟨fun z hz ↦ (h z).2 (Or.inl hz), fun z hz ↦ (h z).2 (Or.inr hz)⟩,
      fun z hz ↦ (h z).1 hz⟩⟩

/-- Formula `&1 = succ(&0)` (`&0 ∪ {&0}`), `IsLevyDelta0`. -/
def isSuccFormula : Language.setTheory.BoundedFormula Empty 2 :=
  memFormula (&0) (&1) ⊓ subsetFormula.substBound ![&0, &1] ⊓
    bdAllMem (&1) (memFormula (&2) (&0) ⊔ (&2 =' &0))

theorem isSuccFormula_def :
    isSuccFormula = (memFormula (&0) (&1) ⊓ subsetFormula.substBound ![&0, &1] ⊓
      bdAllMem (&1) (memFormula (&2) (&0) ⊔ (&2 =' &0))) := rfl

theorem isLevyDelta0_isSuccFormula : isSuccFormula.IsLevyDelta0 :=
  ((isLevyDelta0_memFormula _ _).inf (isLevyDelta0_substBound isLevyDelta0_subsetFormula _)).inf
    (.bdAllMem _ ((isLevyDelta0_memFormula _ _).sup (.equal _ _)))

@[simp, grind =] theorem realize_isSuccFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a s : M) :
    isSuccFormula.Realize Empty.elim ![a, s] ↔
      ∀ z : M, Structure.RelMap Language.setTheory.memSymb ![z, s] ↔
        Structure.RelMap Language.setTheory.memSymb ![z, a] ∨ z = a := by
  simp only [isSuccFormula, BoundedFormula.realize_inf, realize_memFormula, realize_subst2,
    realize_bdAllMem, BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, realize_bvar_M,
    realize_subsetFormula_iff]
  change (memM a s ∧ ∀ z, memM z a → memM z s) ∧ (∀ z, memM z s → memM z a ∨ z = a) ↔ _
  exact ⟨fun ⟨⟨has, hsub⟩, hs⟩ z ↦
      ⟨fun hzs ↦ hs z hzs, by rintro (h | rfl) <;> [exact hsub _ h; exact has]⟩,
    fun h ↦ ⟨⟨(h a).2 (Or.inr rfl), fun z hz ↦ (h z).2 (Or.inl hz)⟩, fun z hz ↦ (h z).1 hz⟩⟩

/-- Formula `Trans(&0)` (transitive set predicate), `IsLevyDelta0`. -/
def isTransitiveFormula : Language.setTheory.BoundedFormula Empty 1 :=
  bdAllMem (&0) (bdAllMem (&1) (memFormula (&2) (&0)))

theorem isTransitiveFormula_def :
    isTransitiveFormula = bdAllMem (&0) (bdAllMem (&1) (memFormula (&2) (&0))) := rfl

theorem isLevyDelta0_isTransitiveFormula : isTransitiveFormula.IsLevyDelta0 :=
  .bdAllMem _ (.bdAllMem _ (.rel _ _))

@[simp, grind =] theorem realize_isTransitiveFormula_iff
    {M : Type*} [Language.setTheory.Structure M] (t : M) :
    isTransitiveFormula.Realize Empty.elim ![t] ↔
      ∀ y z : M, Structure.RelMap Language.setTheory.memSymb ![y, t] →
        Structure.RelMap Language.setTheory.memSymb ![z, y] →
        Structure.RelMap Language.setTheory.memSymb ![z, t] := by
  simp only [isTransitiveFormula, realize_bdAllMem, realize_memFormula, realize_bvar_M]
  change (∀ y, memM y t → ∀ z, memM z y → memM z t) ↔ _
  exact ⟨fun h y z hy hz ↦ h y hy z hz, fun h y hy z hz ↦ h y z hy hz⟩

/-- Formula `Ord(&0)` (ordinal predicate), `IsLevyDelta0`. -/
def isOrdinalFormula : Language.setTheory.BoundedFormula Empty 1 :=
  isTransitiveFormula ⊓ bdAllMem (&0) (isTransitiveFormula.substBound ![&1]) ⊓
    bdAllMem (&0) (bdAllMem (&0) (memFormula (&1) (&2) ⊔ (&1 =' &2) ⊔ memFormula (&2) (&1)))

theorem isOrdinalFormula_def :
    isOrdinalFormula =
      (isTransitiveFormula ⊓ bdAllMem (&0) (isTransitiveFormula.substBound ![&1]) ⊓
        bdAllMem (&0) (bdAllMem (&0)
          (memFormula (&1) (&2) ⊔ (&1 =' &2) ⊔ memFormula (&2) (&1)))) := rfl

theorem isLevyDelta0_isOrdinalFormula : isOrdinalFormula.IsLevyDelta0 :=
  (isLevyDelta0_isTransitiveFormula.inf
    (.bdAllMem _ (isLevyDelta0_substBound isLevyDelta0_isTransitiveFormula _))).inf
    (.bdAllMem _ (.bdAllMem _ (((isLevyDelta0_memFormula _ _).sup (.equal _ _)).sup
      (isLevyDelta0_memFormula _ _))))

/-- Formula `FinOrd(&0)` (finite ordinal predicate), `IsLevyDelta0`. -/
def isFiniteOrdinalFormula : Language.setTheory.BoundedFormula Empty 1 :=
  isOrdinalFormula ⊓ (isEmptyFormula ⊔ bdExMem (&0) (isSuccFormula.substBound ![&1, &0])) ⊓
    bdAllMem (&0) (isEmptyFormula.substBound ![&1] ⊔
      bdExMem (&0) (isSuccFormula.substBound ![&2, &1]))

theorem isFiniteOrdinalFormula_def :
    isFiniteOrdinalFormula = (isOrdinalFormula ⊓
      (isEmptyFormula ⊔ bdExMem (&0) (isSuccFormula.substBound ![&1, &0])) ⊓
      bdAllMem (&0) (isEmptyFormula.substBound ![&1] ⊔
        bdExMem (&0) (isSuccFormula.substBound ![&2, &1]))) := rfl

theorem isLevyDelta0_isFiniteOrdinalFormula : isFiniteOrdinalFormula.IsLevyDelta0 :=
  (isLevyDelta0_isOrdinalFormula.inf
    (isLevyDelta0_isEmptyFormula.sup
      (.bdExMem _ (isLevyDelta0_substBound isLevyDelta0_isSuccFormula _)))).inf
    (IsLevyDelta0.bdAllMem _ ((isLevyDelta0_substBound isLevyDelta0_isEmptyFormula _).sup
      (.bdExMem _ (isLevyDelta0_substBound isLevyDelta0_isSuccFormula _))))

/-- Formula `Func(&0)` (single-valued set of Kuratowski pairs), `IsLevyDelta0`. -/
def isFunctionFormula : Language.setTheory.BoundedFormula Empty 1 :=
  bdAllMem (&0) (bdExMem (&1) (bdExMem (&2) (bdExMem (&2)
    (isKuratowskiPairFormula.substBound ![&3, &4, &1])))) ⊓
  bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&1) (bdAllMem (&3) (bdAllMem (&3)
    (bdAllMem (&2) (bdAllMem (&6) (bdAllMem (&6)
      ((isKuratowskiPairFormula.substBound ![&4, &5, &1] ⊓
        isKuratowskiPairFormula.substBound ![&7, &8, &2] ⊓
        (&4 =' &7)) ⟹ (&5 =' &8)))))))))

theorem isFunctionFormula_def :
    isFunctionFormula =
      (bdAllMem (&0) (bdExMem (&1) (bdExMem (&2) (bdExMem (&2)
        (isKuratowskiPairFormula.substBound ![&3, &4, &1])))) ⊓
      bdAllMem (&0) (bdAllMem (&0) (bdAllMem (&1) (bdAllMem (&3) (bdAllMem (&3)
        (bdAllMem (&2) (bdAllMem (&6) (bdAllMem (&6)
          ((isKuratowskiPairFormula.substBound ![&4, &5, &1] ⊓
            isKuratowskiPairFormula.substBound ![&7, &8, &2] ⊓
            (&4 =' &7)) ⟹ (&5 =' &8)))))))))) := rfl

theorem isLevyDelta0_isFunctionFormula : isFunctionFormula.IsLevyDelta0 :=
  (IsLevyDelta0.bdAllMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
    (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _))))) |>.inf
  (.bdAllMem _ (.bdAllMem _ (.bdAllMem _ (.bdAllMem _ (.bdAllMem _ (.bdAllMem _
    (.bdAllMem _ (.bdAllMem _
      ((((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)).inf
        (.equal _ _)).imp (.equal _ _))))))))))

/-- Formula `app(&0, &1) = &2` (`Func(&0) ∧ ⟨&1, &2⟩ ∈ &0`), `IsLevyDelta0`. -/
def isAppFormula : Language.setTheory.BoundedFormula Empty 3 :=
  isFunctionFormula.substBound ![&0] ⊓ hasPairFormula

theorem isAppFormula_def : isAppFormula = (isFunctionFormula.substBound ![&0] ⊓ hasPairFormula) :=
  rfl

theorem isLevyDelta0_isAppFormula : isAppFormula.IsLevyDelta0 :=
  (isLevyDelta0_substBound isLevyDelta0_isFunctionFormula _).inf isLevyDelta0_hasPairFormula

end KPSetFormulas

/-! ### 2. Transitive Closure Containment -/

section TransitiveSuperset

/-- **Transitive closure containment**: in any model of `kripkePlatekTheory`, every set `a` is
contained in a transitive set `t` (with `a ∈ t` and `a ⊆ t`). -/
theorem exists_isTransitive_superset (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (a : M) :
    ∃ t : M, isTransitiveFormula.Realize Empty.elim ![t] ∧
      Structure.RelMap Language.setTheory.memSymb ![a, t] ∧
      ∀ x : M, Structure.RelMap Language.setTheory.memSymb ![x, a] →
        Structure.RelMap Language.setTheory.memSymb ![x, t] := by
  let φ : Language.setTheory.BoundedFormula Empty 1 :=
    ∃' (isTransitiveFormula.substBound ![&1] ⊓ memFormula (&0) (&1))
  have hφ : φ.IsLevySigma 1 :=
    ((isLevyDelta0_substBound isLevyDelta0_isTransitiveFormula _).inf
      (isLevyDelta0_memFormula _ _)).isLevySigma 1 |>.ex
  have hmain : ∀ x : M, φ.Realize Empty.elim ![x] := by
    intro x
    have hind := sigma1_induction_of_models_kripkePlatekTheory M hφ default fun a ih ↦ ?_
    · simpa [fin_snoc_default1] using hind x
    · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
        realize_memFormula, fin_snoc_default1, realize_bvar_M] at ih ⊢
      let colF : Language.setTheory.BoundedFormula Empty 3 :=
        isTransitiveFormula.substBound ![&2] ⊓ memFormula (&1) (&2)
      have hcolF : colF.IsLevyDelta0 :=
        (isLevyDelta0_substBound isLevyDelta0_isTransitiveFormula _).inf
          (isLevyDelta0_memFormula _ _)
      obtain ⟨B, hB⟩ := kp_coll hcolF (default : Fin 0 → M) a fun y hy ↦ by
        obtain ⟨t, ht, hyt⟩ := ih y hy
        refine ⟨t, ?_⟩
        simp only [colF, BoundedFormula.realize_inf, realize_subst1, realize_memFormula,
          fin_snoc_default1, realize_bvar_M]
        exact ⟨ht, hyt⟩
      obtain ⟨B', hB'⟩ := kp_sep
        (isLevyDelta0_substBound isLevyDelta0_isTransitiveFormula ![&1]) (default : Fin 0 → M) B
      obtain ⟨u, hu⟩ := kp_union B'
      obtain ⟨sa, hsa⟩ := kp_upair a a
      obtain ⟨t, ht⟩ := kp_binUnion u sa
      have hsub_u : ∀ x : M, memM x a → memM x u := fun x hxa ↦ by
        obtain ⟨tx, htxB, htx⟩ := hB x hxa
        simp only [colF, BoundedFormula.realize_inf, realize_subst1, realize_memFormula,
          fin_snoc_default1, realize_bvar_M] at htx
        have htx1 : (isTransitiveFormula.substBound ![&1]).Realize Empty.elim
            (Fin.snoc (Fin.snoc (default : Fin 0 → M) B) tx) := by
          rw [realize_subst1, realize_bvar_M, fin_snoc_default1, fin_snoc_single]
          exact htx.1
        exact (hu x).2 ⟨tx, (hB' tx).2 ⟨htxB, htx1⟩, htx.2⟩
      have htrans_t : isTransitiveFormula.Realize Empty.elim ![t] := by
        rw [realize_isTransitiveFormula_iff]; intro y z hyt hzy
        rcases (ht y).1 hyt with hyu | hysa
        · obtain ⟨ty, htyB', hyty⟩ := (hu y).1 hyu
          have hty1 : isTransitiveFormula.Realize Empty.elim ![ty] := by
            have h := ((hB' ty).1 htyB').2
            rw [realize_subst1, realize_bvar_M, fin_snoc_default1, fin_snoc_single] at h
            exact h
          have hty_tr := (realize_isTransitiveFormula_iff ty).1 hty1
          exact (ht z).2 (Or.inl ((hu z).2 ⟨ty, htyB', hty_tr y z hyty hzy⟩))
        · obtain rfl : y = a := (hsa y).1 hysa |>.elim id id
          exact (ht z).2 (Or.inl (hsub_u z hzy))
      refine ⟨t, ?_, (ht a).2 (Or.inr ((hsa a).2 (Or.inl rfl)))⟩
      simpa using htrans_t
  simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
    realize_memFormula, realize_bvar_M] at hmain
  obtain ⟨t, ht, hat⟩ := hmain a
  have ht' : isTransitiveFormula.Realize Empty.elim ![t] := by simpa using ht
  exact ⟨t, ht', hat, fun x hxa ↦ (realize_isTransitiveFormula_iff t).1 ht' a x hat hxa⟩

/-- **Tuple transitive closure containment**: for any `xs : Fin k → M` in `M ⊨ kripkePlatekTheory`,
there exists a transitive set `m` containing every `xs i`. -/
theorem exists_isTransitive_superset_tuple (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] :
    ∀ {k : ℕ} (xs : Fin k → M), ∃ m : M, isTransitiveFormula.Realize Empty.elim ![m] ∧
      ∀ i : Fin k, Structure.RelMap Language.setTheory.memSymb ![xs i, m]
  | 0, _ =>
    let ⟨e, he⟩ := kp_empty (M := M)
    ⟨e, (realize_isTransitiveFormula_iff e).2 fun _ _ hy ↦ absurd hy (he _), fun i ↦ Fin.elim0 i⟩
  | _ + 1, xs => by
    obtain ⟨m₀, hm₀, hxs⟩ := exists_isTransitive_superset_tuple M (fun i ↦ xs i.castSucc)
    obtain ⟨m₁, hm₁, hlast, _⟩ := exists_isTransitive_superset M (xs (Fin.last _))
    obtain ⟨m, hm⟩ := kp_binUnion m₀ m₁
    refine ⟨m, (realize_isTransitiveFormula_iff m).2 fun y z hym hzy ↦ ?_, fun i ↦ ?_⟩
    · rcases (hm y).1 hym with hy₀ | hy₁
      · exact (hm z).2 (Or.inl ((realize_isTransitiveFormula_iff m₀).1 hm₀ y z hy₀ hzy))
      · exact (hm z).2 (Or.inr ((realize_isTransitiveFormula_iff m₁).1 hm₁ y z hy₁ hzy))
    · refine Fin.lastCases ((hm _).2 (Or.inr hlast)) (fun j ↦ (hm _).2 (Or.inl (hxs j))) i

end TransitiveSuperset

/-! ### 3. Finite-Ordinal Induction and Arithmetic -/

section KPOrdinalArithmetic

private lemma realize_isOrdinalFormula_iff {M : Type*} [Language.setTheory.Structure M] (x : M) :
    isOrdinalFormula.Realize Empty.elim ![x] ↔
      (∀ y z : M, memM y x → memM z y → memM z x) ∧
      (∀ y z w : M, memM y x → memM z y → memM w z → memM w y) ∧
      (∀ y z : M, memM y x → memM z x → memM y z ∨ y = z ∨ memM z y) := by
  simp only [isOrdinalFormula, BoundedFormula.realize_inf, realize_isTransitiveFormula_iff,
    realize_bdAllMem, realize_subst1, realize_bvar_M, BoundedFormula.realize_sup,
    realize_memFormula, BoundedFormula.realize_bdEqual]
  change ((∀ y z, memM y x → memM z y → memM z x) ∧
      ∀ y, memM y x → ∀ z w, memM z y → memM w z → memM w y) ∧
      (∀ y, memM y x → ∀ z, memM z x → (memM y z ∨ y = z) ∨ memM z y) ↔ _
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, fun y z w hy hz hw ↦ h2 y hy z w hz hw,
      fun y z hy hz ↦ by rcases h3 y hy z hz with (h | h) | h <;> tauto⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun y hy z w hz hw ↦ h2 y z w hy hz hw⟩,
      fun y hy z hz ↦ by rcases h3 y z hy hz with h | h | h <;> tauto⟩⟩

/-- Realization equivalence for `isFiniteOrdinalFormula`. -/
theorem realize_isFiniteOrdinalFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (x : M) :
    isFiniteOrdinalFormula.Realize Empty.elim ![x] ↔
      isOrdinalFormula.Realize Empty.elim ![x] ∧
      ((∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, x]) ∨
        ∃ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] ∧
          isSuccFormula.Realize Empty.elim ![y, x]) ∧
      (∀ y : M, Structure.RelMap Language.setTheory.memSymb ![y, x] →
        (∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, y]) ∨
          ∃ k : M, Structure.RelMap Language.setTheory.memSymb ![k, x] ∧
            isSuccFormula.Realize Empty.elim ![k, y]) := by
  simp only [isFiniteOrdinalFormula, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    realize_isEmptyFormula_iff, realize_bdExMem, realize_subst1, realize_subst2, realize_bvar_M,
    realize_bdAllMem, fin_snoc_single, fin_snoc_pair, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  exact and_assoc

/-- Realization equivalence for `isFunctionFormula`. -/
theorem realize_isFunctionFormula_iff {M : Type*} [Language.setTheory.Structure M] (f : M) :
    isFunctionFormula.Realize Empty.elim ![f] ↔
      (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] →
        ∃ x y : M, isKuratowskiPairFormula.Realize Empty.elim ![x, y, p]) ∧
      (∀ p₁ p₂ x₁ y₁ x₂ y₂ : M,
        Structure.RelMap Language.setTheory.memSymb ![p₁, f] →
        Structure.RelMap Language.setTheory.memSymb ![p₂, f] →
        isKuratowskiPairFormula.Realize Empty.elim ![x₁, y₁, p₁] →
        isKuratowskiPairFormula.Realize Empty.elim ![x₂, y₂, p₂] → x₁ = x₂ → y₁ = y₂) := by
  simp only [isFunctionFormula, BoundedFormula.realize_inf, realize_bdAllMem, realize_bdExMem,
    realize_subst3, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_bvar_M,
    fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
    dite_true, dite_false]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ ?_, fun p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hkp₁ hkp₂ hx ↦ ?_⟩,
      fun ⟨h1, h2⟩ ↦ ⟨fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩⟩
  · obtain ⟨_, _, x, _, y, _, hkp⟩ := h1 p hp
    exact ⟨x, y, hkp⟩
  · obtain ⟨_, v₁, _, hv₁, hpp₁⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp₁
    obtain ⟨_, v₂, _, hv₂, hpp₂⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp₂
    exact h2 p₁ hp₁ p₂ hp₂ v₁ ((hpp₁ v₁).2 (Or.inr rfl)) x₁ ((hv₁ x₁).2 (Or.inl rfl))
      y₁ ((hv₁ y₁).2 (Or.inr rfl)) v₂ ((hpp₂ v₂).2 (Or.inr rfl)) x₂ ((hv₂ x₂).2 (Or.inl rfl))
      y₂ ((hv₂ y₂).2 (Or.inr rfl)) ⟨⟨hkp₁, hkp₂⟩, hx⟩
  · obtain ⟨x, y, hkp⟩ := h1 p hp
    obtain ⟨_, v, _, hv, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
    exact ⟨v, (hpp v).2 (Or.inr rfl), x, (hv x).2 (Or.inl rfl), y, (hv y).2 (Or.inr rfl), hkp⟩
  · exact fun _ _ x₁ _ y₁ _ _ _ x₂ _ y₂ _ ⟨⟨hk₁, hk₂⟩, hx⟩ ↦ h2 p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hk₁ hk₂ hx

private lemma isOrdinal_empty {M : Type*} [Language.setTheory.Structure M] {e : M}
    (he : ∀ z : M, ¬ memM z e) : isOrdinalFormula.Realize Empty.elim ![e] :=
  (realize_isOrdinalFormula_iff e).2
    ⟨fun _ _ hy ↦ absurd hy (he _), fun _ _ _ hy ↦ absurd hy (he _),
      fun _ _ hy ↦ absurd hy (he _)⟩

private lemma isOrdinal_of_mem {M : Type*} [Language.setTheory.Structure M] {x y : M}
    (hx : isOrdinalFormula.Realize Empty.elim ![x]) (hy : memM y x) :
    isOrdinalFormula.Realize Empty.elim ![y] := by
  obtain ⟨htr, htrm, htri⟩ := (realize_isOrdinalFormula_iff x).1 hx
  exact (realize_isOrdinalFormula_iff y).2
    ⟨fun z w hz hw ↦ htrm y z w hy hz hw,
      fun z w u hz hw hu ↦ htrm z w u (htr y z hy hz) hw hu,
      fun z w hz hw ↦ htri z w (htr y z hy hz) (htr y w hy hw)⟩

private lemma isOrdinal_succ {M : Type*} [Language.setTheory.Structure M] {x s : M}
    (hx : isOrdinalFormula.Realize Empty.elim ![x])
    (hs : isSuccFormula.Realize Empty.elim ![x, s]) :
    isOrdinalFormula.Realize Empty.elim ![s] := by
  obtain ⟨htr, htrm, htri⟩ := (realize_isOrdinalFormula_iff x).1 hx
  rw [realize_isSuccFormula_iff] at hs
  refine (realize_isOrdinalFormula_iff s).2 ⟨fun y z hy hz ↦ (hs z).2 ?_, fun y z w hy hz hw ↦ ?_,
      fun y z hy hz ↦ ?_⟩
  · rcases (hs y).1 hy with hyx | rfl
    · exact Or.inl (htr y z hyx hz)
    · exact Or.inl hz
  · rcases (hs y).1 hy with hyx | rfl
    · exact htrm y z w hyx hz hw
    · exact htr z w hz hw
  · rcases (hs y).1 hy with hyx | rfl <;> rcases (hs z).1 hz with hzx | rfl
    · exact htri y z hyx hzx
    · exact Or.inl hyx
    · exact Or.inr (Or.inr hzx)
    · exact Or.inr (Or.inl rfl)

/-- Every empty set satisfies `isFiniteOrdinalFormula`. -/
theorem isFiniteOrdinal_empty {M : Type*} [Language.setTheory.Structure M] {e : M}
    (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) :
    isFiniteOrdinalFormula.Realize Empty.elim ![e] :=
  (realize_isFiniteOrdinalFormula_iff e).2
    ⟨isOrdinal_empty he, Or.inl he, fun _ hy ↦ absurd hy (he _)⟩

/-- Every element of a finite ordinal satisfies `isFiniteOrdinalFormula`. -/
theorem isFiniteOrdinal_of_mem {M : Type*} [Language.setTheory.Structure M] {x y : M}
    (hx : isFiniteOrdinalFormula.Realize Empty.elim ![x])
    (hy : Structure.RelMap Language.setTheory.memSymb ![y, x]) :
    isFiniteOrdinalFormula.Realize Empty.elim ![y] := by
  obtain ⟨hord, _, hmem⟩ := (realize_isFiniteOrdinalFormula_iff x).1 hx
  have htr := ((realize_isOrdinalFormula_iff x).1 hord).1
  have hy_ord := isOrdinal_of_mem hord hy
  have hy_tr := ((realize_isOrdinalFormula_iff y).1 hy_ord).1
  refine (realize_isFiniteOrdinalFormula_iff y).2 ⟨hy_ord, ?_, fun z hzy ↦ ?_⟩
  · rcases hmem y hy with h0 | ⟨k, _, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨k, ((realize_isSuccFormula_iff k y).1 hk k).2 (Or.inr rfl), hk⟩
  · rcases hmem z (htr y z hy hzy) with h0 | ⟨k, _, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨k, hy_tr z k hzy (((realize_isSuccFormula_iff k z).1 hk k).2 (Or.inr rfl)), hk⟩

/-- The successor of a finite ordinal satisfies `isFiniteOrdinalFormula`. -/
theorem isFiniteOrdinal_succ {M : Type*} [Language.setTheory.Structure M] {x s : M}
    (hx : isFiniteOrdinalFormula.Realize Empty.elim ![x])
    (hs : isSuccFormula.Realize Empty.elim ![x, s]) :
    isFiniteOrdinalFormula.Realize Empty.elim ![s] := by
  obtain ⟨hord, hx0, hmem⟩ := (realize_isFiniteOrdinalFormula_iff x).1 hx
  have hs_iff := (realize_isSuccFormula_iff x s).1 hs
  refine (realize_isFiniteOrdinalFormula_iff s).2
    ⟨isOrdinal_succ hord hs, Or.inr ⟨x, (hs_iff x).2 (Or.inr rfl), hs⟩, fun y hy ↦ ?_⟩
  rcases hs_iff y |>.1 hy with hyx | rfl
  · rcases hmem y hyx with h0 | ⟨k, hkx, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨k, (hs_iff k).2 (Or.inl hkx), hk⟩
  · rcases hx0 with h0 | ⟨k, hkx, hk⟩
    · exact Or.inl h0
    · exact Or.inr ⟨k, (hs_iff k).2 (Or.inl hkx), hk⟩

/-- $\Sigma_1^{\mathrm{Levy}}$-induction on finite ordinals in any model of `kripkePlatekTheory`. -/
theorem finiteOrdinal_sigma1_induction (M : Type*) [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {k : ℕ} {φ : Language.setTheory.BoundedFormula Empty (k + 1)}
    (hφ : φ.IsLevySigma 1) (p : Fin k → M)
    (hbase : ∀ e : M, (∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) →
      φ.Realize Empty.elim (Fin.snoc p e))
    (hstep : ∀ x s : M, isFiniteOrdinalFormula.Realize Empty.elim ![x] →
      φ.Realize Empty.elim (Fin.snoc p x) → isSuccFormula.Realize Empty.elim ![x, s] →
      φ.Realize Empty.elim (Fin.snoc p s)) :
    ∀ x : M, isFiniteOrdinalFormula.Realize Empty.elim ![x] →
      φ.Realize Empty.elim (Fin.snoc p x) := by
  let ψ : Language.setTheory.BoundedFormula Empty (k + 1) :=
    isFiniteOrdinalFormula.substBound ![&(Fin.last k)] ⟹ φ
  have hψ : ψ.IsLevySigma 1 :=
    IsLevySigma.imp ((isLevyDelta0_substBound isLevyDelta0_isFiniteOrdinalFormula _).isLevyPi 1) hφ
  have hind := sigma1_induction_of_models_kripkePlatekTheory M hψ p fun x ih hfin ↦ ?_
  · intro x hx
    have h := hind x
    simp only [ψ, BoundedFormula.realize_imp, realize_subst1, realize_bvar_M, Fin.snoc_last] at h
    exact h hx
  · simp only [ψ, BoundedFormula.realize_imp, realize_subst1, realize_bvar_M,
      Fin.snoc_last] at ih hfin
    have hx_eq : (fun _ : Fin 1 ↦ x) = ![x] := funext fun i ↦ by fin_cases i; rfl
    have hfin' : isFiniteOrdinalFormula.Realize Empty.elim ![x] := hx_eq ▸ hfin
    rcases ((realize_isFiniteOrdinalFormula_iff x).1 hfin').2.1 with he | ⟨y, hyx, hsucc⟩
    · exact hbase x he
    · have hyfin := isFiniteOrdinal_of_mem hfin' hyx
      have hy_eq : (fun _ : Fin 1 ↦ y) = ![y] := funext fun i ↦ by fin_cases i; rfl
      exact hstep y x hyfin (ih y hyx (hy_eq.symm ▸ hyfin)) hsucc

/-- The successor of any set is non-empty. -/
theorem succ_ne_empty {M : Type*} [Language.setTheory.Structure M] {x s e : M}
    (hs : isSuccFormula.Realize Empty.elim ![x, s])
    (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e]) : s ≠ e := by
  intro h; subst h; exact he x (((realize_isSuccFormula_iff x s).1 hs x).2 (Or.inr rfl))

/-- The successor operation is injective in models of `kripkePlatekTheory`. -/
theorem succ_inj {M : Type*} [Language.setTheory.Structure M] [M ⊨ kripkePlatekTheory]
    {x₁ x₂ s : M} (h₁ : isSuccFormula.Realize Empty.elim ![x₁, s])
    (h₂ : isSuccFormula.Realize Empty.elim ![x₂, s]) : x₁ = x₂ := by
  rcases ((realize_isSuccFormula_iff x₂ s).1 h₂ x₁).1
      (((realize_isSuccFormula_iff x₁ s).1 h₁ x₁).2 (Or.inr rfl)) with h12 | rfl
  · rcases ((realize_isSuccFormula_iff x₁ s).1 h₁ x₂).1
        (((realize_isSuccFormula_iff x₂ s).1 h₂ x₂).2 (Or.inr rfl)) with h21 | rfl
    · exact absurd h21 (mem_asym h12)
    · rfl
  · rfl

/-- Formula asserting that `⟨∅, &1⟩ ∈ &0`, `IsLevyDelta0`. -/
def isEmptyPairFormula : Language.setTheory.BoundedFormula Empty 2 :=
  bdExMem (&0) (bdExMem (&2) (bdExMem (&3)
    (isEmptyFormula.substBound ![&4] ⊓ isKuratowskiPairFormula.substBound ![&4, &1, &2])))

theorem isLevyDelta0_isEmptyPairFormula : isEmptyPairFormula.IsLevyDelta0 :=
  .bdExMem _ (.bdExMem _ (.bdExMem _
    ((isLevyDelta0_substBound isLevyDelta0_isEmptyFormula _).inf
      (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _))))

private lemma realize_isEmptyPairFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (f a : M) :
    isEmptyPairFormula.Realize Empty.elim ![f, a] ↔
      ∃ e : M, isEmptyFormula.Realize Empty.elim ![e] ∧
        hasPairFormula.Realize Empty.elim ![f, e, a] := by
  simp only [isEmptyPairFormula, realize_bdExMem, BoundedFormula.realize_inf, realize_subst1,
    realize_subst3, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, dite_true, dite_false]
  refine ⟨fun ⟨p, hpf, _, _, e, _, he, hkp⟩ ↦
      ⟨e, he, (realize_hasPairFormula_iff _ _ _).2 ⟨p, hpf, hkp⟩⟩,
    fun ⟨e, he, hfea⟩ ↦ ?_⟩
  obtain ⟨p, hpf, hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hfea
  obtain ⟨_, v₀, _, hv₀, hp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
  exact ⟨p, hpf, v₀, (hp v₀).2 (Or.inr rfl), e, (hv₀ e).2 (Or.inl rfl), he, hkp⟩

/-- Step formula for finite-ordinal addition tables `&3 = &0 + &2` inside `&1`, `IsLevyDelta0`. -/
def isAddStepFormula : Language.setTheory.BoundedFormula Empty 4 :=
  (isEmptyFormula.substBound ![&2] ⊓ (&3 =' &0)) ⊔
    bdExMem (&2) (bdExMem (&1) (bdExMem (&5) (bdExMem (&6)
      (isSuccFormula.substBound ![&4, &2] ⊓
       isKuratowskiPairFormula.substBound ![&4, &7, &5] ⊓
       isSuccFormula.substBound ![&7, &3]))))

theorem isLevyDelta0_isAddStepFormula : isAddStepFormula.IsLevyDelta0 :=
  ((isLevyDelta0_substBound isLevyDelta0_isEmptyFormula _).inf (.equal _ _)).sup
    (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
      (((isLevyDelta0_substBound isLevyDelta0_isSuccFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)).inf
        (isLevyDelta0_substBound isLevyDelta0_isSuccFormula _))))))

private lemma realize_isAddStepFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a f s w : M) :
    isAddStepFormula.Realize Empty.elim ![a, f, s, w] ↔
      (isEmptyFormula.Realize Empty.elim ![s] ∧ w = a) ∨
        ∃ k v : M, memM k s ∧ isSuccFormula.Realize Empty.elim ![k, s] ∧
          hasPairFormula.Realize Empty.elim ![f, k, v] ∧
          isSuccFormula.Realize Empty.elim ![v, w] := by
  simp only [isAddStepFormula, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    realize_subst1, realize_subst2, realize_subst3, BoundedFormula.realize_bdEqual,
    realize_bdExMem, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, dite_true, dite_false]
  refine or_congr_right ⟨fun ⟨k, hks, q, hqf, _, _, v, _, ⟨⟨hs1, hkq⟩, hs2⟩⟩ ↦
      ⟨k, v, hks, hs1, (realize_hasPairFormula_iff _ _ _).2 ⟨q, hqf, hkq⟩, hs2⟩,
    fun ⟨k, v, hks, hs1, hfk, hs2⟩ ↦ ?_⟩
  obtain ⟨q, hqf, hkq⟩ := (realize_hasPairFormula_iff _ _ _).1 hfk
  obtain ⟨_, vq, _, hvq, hqp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkq
  exact ⟨k, hks, q, hqf, vq, (hqp vq).2 (Or.inr rfl), v, (hvq v).2 (Or.inr rfl), ⟨hs1, hkq⟩, hs2⟩

/-- Formula `IsAddTable(&0, &1, &2, &3)` asserting that `f = &3` is a finite recursion table
computing `&0 + &1 = &2`, `IsLevyDelta0`. -/
def isAddTableFormula : Language.setTheory.BoundedFormula Empty 4 :=
  isFunctionFormula.substBound ![&3] ⊓
  isEmptyPairFormula.substBound ![&3, &0] ⊓
  hasPairFormula.substBound ![&3, &1, &2] ⊓
  bdAllMem (&3) (bdExMem (&4) (bdExMem (&5) (bdExMem (&5)
    (isKuratowskiPairFormula.substBound ![&6, &7, &4] ⊓
      isAddStepFormula.substBound ![&0, &3, &6, &7]))))

theorem isAddTableFormula_def :
    isAddTableFormula =
      (isFunctionFormula.substBound ![&3] ⊓
      isEmptyPairFormula.substBound ![&3, &0] ⊓
      hasPairFormula.substBound ![&3, &1, &2] ⊓
      bdAllMem (&3) (bdExMem (&4) (bdExMem (&5) (bdExMem (&5)
        (isKuratowskiPairFormula.substBound ![&6, &7, &4] ⊓
          isAddStepFormula.substBound ![&0, &3, &6, &7]))))) := rfl

theorem isLevyDelta0_isAddTableFormula : isAddTableFormula.IsLevyDelta0 :=
  (((isLevyDelta0_substBound isLevyDelta0_isFunctionFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_isEmptyPairFormula _)).inf
    (isLevyDelta0_substBound isLevyDelta0_hasPairFormula _)).inf
    (.bdAllMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
      ((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_isAddStepFormula _))))))

/-- Formula `&0 + &1 = &2` on finite ordinals (`∃ f, IsAddTable(&0, &1, &2, f)`),
`IsLevySigma 1`. -/
def addFormula : Language.setTheory.BoundedFormula Empty 3 := ∃' isAddTableFormula

theorem addFormula_def : addFormula = ∃' isAddTableFormula := rfl

theorem isLevySigma_addFormula : addFormula.IsLevySigma 1 :=
  (isLevyDelta0_isAddTableFormula.isLevySigma 1).ex

/-- Realization equivalence for `isAddTableFormula`. -/
theorem realize_isAddTableFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a b c f : M) :
    isAddTableFormula.Realize Empty.elim ![a, b, c, f] ↔
      isFunctionFormula.Realize Empty.elim ![f] ∧
      (∃ e : M, isEmptyFormula.Realize Empty.elim ![e] ∧
        hasPairFormula.Realize Empty.elim ![f, e, a]) ∧
      hasPairFormula.Realize Empty.elim ![f, b, c] ∧
      (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] →
        ∃ s w : M, isKuratowskiPairFormula.Realize Empty.elim ![s, w, p] ∧
          ((isEmptyFormula.Realize Empty.elim ![s] ∧ w = a) ∨
            ∃ k v : M, Structure.RelMap Language.setTheory.memSymb ![k, s] ∧
              isSuccFormula.Realize Empty.elim ![k, s] ∧
              hasPairFormula.Realize Empty.elim ![f, k, v] ∧
              isSuccFormula.Realize Empty.elim ![v, w])) := by
  simp only [isAddTableFormula, BoundedFormula.realize_inf, realize_subst1, realize_subst2,
    realize_subst3, realize_subst4, realize_bdAllMem, realize_bdExMem, realize_bvar_M,
    realize_isEmptyPairFormula_iff, realize_isAddStepFormula_iff, fin_snoc_eq_ite,
    Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false]
  refine ⟨fun ⟨⟨⟨hf, he⟩, hbc⟩, hall⟩ ↦ ⟨hf, he, hbc, fun p hp ↦ ?_⟩,
    fun ⟨hf, he, hbc, hall⟩ ↦ ⟨⟨⟨hf, he⟩, hbc⟩, fun p hp ↦ ?_⟩⟩
  · obtain ⟨_, _, s, _, w, _, hkp, hst⟩ := hall p hp
    exact ⟨s, w, hkp, hst⟩
  · obtain ⟨s, w, hkp, hst⟩ := hall p hp
    obtain ⟨_, v₀, _, hv₀, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
    exact ⟨v₀, (hpp v₀).2 (Or.inr rfl), s, (hv₀ s).2 (Or.inl rfl),
      w, (hv₀ w).2 (Or.inr rfl), hkp, hst⟩

/-- Step formula for finite-ordinal multiplication tables `&4 = &0 * &3` inside `&1`,
supported by addition tables in `&2`, `IsLevyDelta0`. -/
def isMulStepFormula : Language.setTheory.BoundedFormula Empty 5 :=
  (isEmptyFormula.substBound ![&3] ⊓ isEmptyFormula.substBound ![&4]) ⊔
    bdExMem (&3) (bdExMem (&1) (bdExMem (&6) (bdExMem (&7) (bdExMem (&2)
      (isSuccFormula.substBound ![&5, &3] ⊓
       isKuratowskiPairFormula.substBound ![&5, &8, &6] ⊓
       isAddTableFormula.substBound ![&8, &0, &4, &9])))))

theorem isLevyDelta0_isMulStepFormula : isMulStepFormula.IsLevyDelta0 :=
  ((isLevyDelta0_substBound isLevyDelta0_isEmptyFormula _).inf
    (isLevyDelta0_substBound isLevyDelta0_isEmptyFormula _)).sup
    (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
      (((isLevyDelta0_substBound isLevyDelta0_isSuccFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)).inf
        (isLevyDelta0_substBound isLevyDelta0_isAddTableFormula _)))))))

private lemma realize_isMulStepFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a f G s w : M) :
    isMulStepFormula.Realize Empty.elim ![a, f, G, s, w] ↔
      (isEmptyFormula.Realize Empty.elim ![s] ∧ isEmptyFormula.Realize Empty.elim ![w]) ∨
        ∃ k v t : M, memM k s ∧ isSuccFormula.Realize Empty.elim ![k, s] ∧
          hasPairFormula.Realize Empty.elim ![f, k, v] ∧ memM t G ∧
          isAddTableFormula.Realize Empty.elim ![v, a, w, t] := by
  simp only [isMulStepFormula, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    realize_subst1, realize_subst2, realize_subst3, realize_subst4, realize_bdExMem,
    realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod,
    Nat.reduceLT, dite_true, dite_false]
  refine or_congr_right ⟨fun ⟨k, hks, q, hqf, _, _, v, _, t, htG, ⟨hsuc, hkq⟩, hadd⟩ ↦
      ⟨k, v, t, hks, hsuc, (realize_hasPairFormula_iff _ _ _).2 ⟨q, hqf, hkq⟩, htG, hadd⟩,
    fun ⟨k, v, t, hks, hsuc, hfk, htG, hadd⟩ ↦ ?_⟩
  obtain ⟨q, hqf, hkq⟩ := (realize_hasPairFormula_iff _ _ _).1 hfk
  obtain ⟨_, vq, _, hvq, hqp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkq
  exact ⟨k, hks, q, hqf, vq, (hqp vq).2 (Or.inr rfl), v, (hvq v).2 (Or.inr rfl),
    t, htG, ⟨hsuc, hkq⟩, hadd⟩

/-- Formula `IsMulTable(&0, &1, &2, &3, &4)` asserting that `f = &3` (supported by addition tables
in `G = &4`) is a finite recursion table computing `&0 * &1 = &2`, `IsLevyDelta0`. -/
def isMulTableFormula : Language.setTheory.BoundedFormula Empty 5 :=
  isFunctionFormula.substBound ![&3] ⊓
  bdExMem (&3) (bdExMem (&5) (bdExMem (&6)
    (isEmptyFormula.substBound ![&7] ⊓ isKuratowskiPairFormula.substBound ![&7, &7, &5]))) ⊓
  hasPairFormula.substBound ![&3, &1, &2] ⊓
  bdAllMem (&3) (bdExMem (&5) (bdExMem (&6) (bdExMem (&6)
    (isKuratowskiPairFormula.substBound ![&7, &8, &5] ⊓
      isMulStepFormula.substBound ![&0, &3, &4, &7, &8]))))

theorem isMulTableFormula_def :
    isMulTableFormula =
      (isFunctionFormula.substBound ![&3] ⊓
      bdExMem (&3) (bdExMem (&5) (bdExMem (&6)
        (isEmptyFormula.substBound ![&7] ⊓ isKuratowskiPairFormula.substBound ![&7, &7, &5]))) ⊓
      hasPairFormula.substBound ![&3, &1, &2] ⊓
      bdAllMem (&3) (bdExMem (&5) (bdExMem (&6) (bdExMem (&6)
        (isKuratowskiPairFormula.substBound ![&7, &8, &5] ⊓
          isMulStepFormula.substBound ![&0, &3, &4, &7, &8]))))) := rfl

theorem isLevyDelta0_isMulTableFormula : isMulTableFormula.IsLevyDelta0 :=
  (((isLevyDelta0_substBound isLevyDelta0_isFunctionFormula _).inf
    (.bdExMem _ (.bdExMem _ (.bdExMem _
      ((isLevyDelta0_substBound isLevyDelta0_isEmptyFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)))))).inf
    (isLevyDelta0_substBound isLevyDelta0_hasPairFormula _)).inf
    (.bdAllMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
      ((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_isMulStepFormula _))))))

/-- Formula `&0 * &1 = &2` on finite ordinals (`∃ f G, IsMulTable(&0, &1, &2, f, G)`),
`IsLevySigma 1`. -/
def mulFormula : Language.setTheory.BoundedFormula Empty 3 := ∃' ∃' isMulTableFormula

theorem mulFormula_def : mulFormula = ∃' ∃' isMulTableFormula := rfl

theorem isLevySigma_mulFormula : mulFormula.IsLevySigma 1 :=
  ((isLevyDelta0_isMulTableFormula.isLevySigma 1).ex).ex

/-- Realization equivalence for `isMulTableFormula`. -/
theorem realize_isMulTableFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (a b c f G : M) :
    isMulTableFormula.Realize Empty.elim ![a, b, c, f, G] ↔
      isFunctionFormula.Realize Empty.elim ![f] ∧
      (∃ e : M, isEmptyFormula.Realize Empty.elim ![e] ∧
        hasPairFormula.Realize Empty.elim ![f, e, e]) ∧
      hasPairFormula.Realize Empty.elim ![f, b, c] ∧
      (∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] →
        ∃ s w : M, isKuratowskiPairFormula.Realize Empty.elim ![s, w, p] ∧
          ((isEmptyFormula.Realize Empty.elim ![s] ∧ isEmptyFormula.Realize Empty.elim ![w]) ∨
            ∃ k v t : M, Structure.RelMap Language.setTheory.memSymb ![k, s] ∧
              isSuccFormula.Realize Empty.elim ![k, s] ∧
              hasPairFormula.Realize Empty.elim ![f, k, v] ∧
              Structure.RelMap Language.setTheory.memSymb ![t, G] ∧
              isAddTableFormula.Realize Empty.elim ![v, a, w, t])) := by
  simp only [isMulTableFormula, BoundedFormula.realize_inf, realize_subst1, realize_subst3,
    realize_subst5, realize_bdExMem, realize_bdAllMem, realize_bvar_M,
    realize_isMulStepFormula_iff, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd,
    Nat.reduceMod, Nat.reduceLT, dite_true, dite_false]
  refine ⟨fun ⟨⟨⟨hf, ⟨p₀, hp₀f, _, _, e, _, he, hkp₀⟩⟩, hbc⟩, hall⟩ ↦
      ⟨hf, ⟨e, he, (realize_hasPairFormula_iff _ _ _).2 ⟨p₀, hp₀f, hkp₀⟩⟩, hbc, fun p hp ↦ ?_⟩,
    fun ⟨hf, ⟨e, he, hfee⟩, hbc, hall⟩ ↦ ⟨⟨⟨hf, ?_⟩, hbc⟩, fun p hp ↦ ?_⟩⟩
  · obtain ⟨_, _, s, _, w, _, hkp, hst⟩ := hall p hp
    exact ⟨s, w, hkp, hst⟩
  · obtain ⟨p₀, hp₀f, hkp₀⟩ := (realize_hasPairFormula_iff _ _ _).1 hfee
    obtain ⟨_, v₀, _, hv₀, hp₀⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp₀
    exact ⟨p₀, hp₀f, v₀, (hp₀ v₀).2 (Or.inr rfl), e, (hv₀ e).2 (Or.inl rfl), he, hkp₀⟩
  · obtain ⟨s, w, hkp, hst⟩ := hall p hp
    obtain ⟨_, v₀, _, hv₀, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
    exact ⟨v₀, (hpp v₀).2 (Or.inr rfl), s, (hv₀ s).2 (Or.inl rfl),
      w, (hv₀ w).2 (Or.inr rfl), hkp, hst⟩

/-- Construct a singleton function `{(x, y)}` in a model of `kripkePlatekTheory`. -/
theorem singleton_isFunction {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] (x y : M) :
    ∃ f : M, isFunctionFormula.Realize Empty.elim ![f] ∧
      ∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f] ↔
        isKuratowskiPairFormula.Realize Empty.elim ![x, y, p] := by
  obtain ⟨kp, hkp⟩ := kp_kuratowskiPair x y
  obtain ⟨f, hf⟩ := kp_upair kp kp
  have hmem : ∀ p : M, memM p f ↔ isKuratowskiPairFormula.Realize Empty.elim ![x, y, p] := by
    intro p; simp only [memM, hf, or_self]; refine ⟨fun h ↦ h ▸ hkp, fun h ↦ ?_⟩
    have ⟨u₁, v₁, hu₁, hv₁, hp₁⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 h
    have ⟨u₂, v₂, hu₂, hv₂, hp₂⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
    exact kp_ext fun z ↦ (hp₁ z).trans ((or_congr
      (iff_of_eq (congrArg (z = ·) (kp_ext fun w ↦ (hu₁ w).trans (hu₂ w).symm)))
      (iff_of_eq (congrArg (z = ·) (kp_ext fun w ↦ (hv₁ w).trans (hv₂ w).symm)))).trans
      (hp₂ z).symm)
  refine ⟨f, (realize_isFunctionFormula_iff f).2 ⟨fun p hp ↦ ⟨x, y, (hmem p).1 hp⟩,
    fun p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hk₁ hk₂ _ ↦ ?_⟩, hmem⟩
  exact (kuratowskiPair_inj hk₁ ((hmem p₁).1 hp₁)).2.trans
    (kuratowskiPair_inj hk₂ ((hmem p₂).1 hp₂)).2.symm

/-- Extend a function `f` by a fresh pair `(x, y)` in a model of `kripkePlatekTheory`. -/
theorem insertPair_isFunction {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {f : M} (hf : isFunctionFormula.Realize Empty.elim ![f])
    (x y : M) (hnotin : ∀ v : M, ¬ hasPairFormula.Realize Empty.elim ![f, x, v]) :
    ∃ f' : M, isFunctionFormula.Realize Empty.elim ![f'] ∧
      ∀ p : M, Structure.RelMap Language.setTheory.memSymb ![p, f'] ↔
        Structure.RelMap Language.setTheory.memSymb ![p, f] ∨
          isKuratowskiPairFormula.Realize Empty.elim ![x, y, p] := by
  obtain ⟨kp, hkp⟩ := kp_kuratowskiPair x y
  obtain ⟨sg, hsg⟩ := kp_upair kp kp
  obtain ⟨f', hf'⟩ := kp_binUnion f sg
  have hkp_eq : ∀ p : M, memM p sg ↔ isKuratowskiPairFormula.Realize Empty.elim ![x, y, p] := by
    intro p; simp only [memM, hsg, or_self]; refine ⟨fun h ↦ h ▸ hkp, fun h ↦ ?_⟩
    have ⟨u₁, v₁, hu₁, hv₁, hp₁⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 h
    have ⟨u₂, v₂, hu₂, hv₂, hp₂⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp
    exact kp_ext fun z ↦ (hp₁ z).trans ((or_congr
      (iff_of_eq (congrArg (z = ·) (kp_ext fun w ↦ (hu₁ w).trans (hu₂ w).symm)))
      (iff_of_eq (congrArg (z = ·) (kp_ext fun w ↦ (hv₁ w).trans (hv₂ w).symm)))).trans
      (hp₂ z).symm)
  have hf_fn := (realize_isFunctionFormula_iff f).1 hf
  refine ⟨f', (realize_isFunctionFormula_iff f').2 ⟨fun p hp ↦ ?_,
    fun p₁ p₂ x₁ y₁ x₂ y₂ hp₁ hp₂ hk₁ hk₂ hx ↦ ?_⟩,
    fun p ↦ (hf' p).trans (or_congr_right (hkp_eq p))⟩
  · rcases (hf' p).1 hp with hpf | hpsg
    · exact hf_fn.1 p hpf
    · exact ⟨x, y, (hkp_eq p).1 hpsg⟩
  · rcases (hf' p₁).1 hp₁ with hp1f | hp1sg <;> rcases (hf' p₂).1 hp₂ with hp2f | hp2sg
    · exact hf_fn.2 p₁ p₂ x₁ y₁ x₂ y₂ hp1f hp2f hk₁ hk₂ hx
    · obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hk₂ ((hkp_eq p₂).1 hp2sg)
      exact absurd ((realize_hasPairFormula_iff _ _ _).2 ⟨p₁, hp1f, hx ▸ hk₁⟩) (hnotin y₁)
    · obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hk₁ ((hkp_eq p₁).1 hp1sg)
      exact absurd ((realize_hasPairFormula_iff _ _ _).2 ⟨p₂, hp2f, hx.symm ▸ hk₂⟩) (hnotin y₂)
    · exact (kuratowskiPair_inj hk₁ ((hkp_eq p₁).1 hp1sg)).2.trans
        (kuratowskiPair_inj hk₂ ((hkp_eq p₂).1 hp2sg)).2.symm

private def pairDiffFormula : Language.setTheory.BoundedFormula Empty 3 :=
  isFiniteOrdinalFormula.substBound ![&2] ⊓
  bdExMem (&0) (bdExMem (&3) (bdExMem (&4)
    (bdExMem (&1) (bdExMem (&6) (bdExMem (&7)
      (isKuratowskiPairFormula.substBound ![&2, &5, &3] ⊓
       isKuratowskiPairFormula.substBound ![&2, &8, &6] ⊓ ∼(&5 =' &8)))))))

private lemma isLevyPi_pairDiffFormula : pairDiffFormula.IsLevyPi 1 :=
  ((isLevyDelta0_substBound isLevyDelta0_isFiniteOrdinalFormula _).inf
    (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
      (((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
        (isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _)).inf
        ((IsLevyDelta0.equal _ _).not))))))))).isLevyPi 1

private lemma realize_pairDiffFormula_iff {M : Type*} [Language.setTheory.Structure M]
    (f₁ f₂ s : M) :
    pairDiffFormula.Realize Empty.elim ![f₁, f₂, s] ↔
      isFiniteOrdinalFormula.Realize Empty.elim ![s] ∧
        ∃ p₁ p₂ y₁ y₂ : M, memM p₁ f₁ ∧ memM p₂ f₂ ∧
          isKuratowskiPairFormula.Realize Empty.elim ![s, y₁, p₁] ∧
          isKuratowskiPairFormula.Realize Empty.elim ![s, y₂, p₂] ∧ y₁ ≠ y₂ := by
  simp only [pairDiffFormula, BoundedFormula.realize_inf, realize_subst1, realize_bdExMem,
    realize_subst3, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_bvar_M,
    fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
    dite_true, dite_false]
  refine and_congr_right fun _ ↦ ⟨fun ⟨p₁, hp₁, _, _, y₁, _, p₂, hp₂, _, _, y₂, _, hk, hne⟩ ↦
      ⟨p₁, p₂, y₁, y₂, hp₁, hp₂, hk.1, hk.2, hne⟩,
    fun ⟨p₁, p₂, y₁, y₂, hp₁, hp₂, hk₁, hk₂, hne⟩ ↦ ?_⟩
  obtain ⟨_, v₁, _, hv₁, hp1⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hk₁
  obtain ⟨_, v₂, _, hv₂, hp2⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hk₂
  exact ⟨p₁, hp₁, v₁, (hp1 v₁).2 (Or.inr rfl), y₁, (hv₁ y₁).2 (Or.inr rfl),
    p₂, hp₂, v₂, (hp2 v₂).2 (Or.inr rfl), y₂, (hv₂ y₂).2 (Or.inr rfl), ⟨hk₁, hk₂⟩, hne⟩

private lemma pairDiff_found {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {f₁ f₂ s w₁ w₂ : M}
    (hs : isFiniteOrdinalFormula.Realize Empty.elim ![s])
    (hw₁ : hasPairFormula.Realize Empty.elim ![f₁, s, w₁])
    (hw₂ : hasPairFormula.Realize Empty.elim ![f₂, s, w₂]) (hne : w₁ ≠ w₂) :
    ∃ m : M, isFiniteOrdinalFormula.Realize Empty.elim ![m] ∧
      (∃ p₁ p₂ y₁ y₂ : M, memM p₁ f₁ ∧ memM p₂ f₂ ∧
        isKuratowskiPairFormula.Realize Empty.elim ![m, y₁, p₁] ∧
        isKuratowskiPairFormula.Realize Empty.elim ![m, y₂, p₂] ∧ y₁ ≠ y₂) ∧
      ∀ k : M, memM k m → isFiniteOrdinalFormula.Realize Empty.elim ![k] →
        ∀ v₁ v₂ : M, hasPairFormula.Realize Empty.elim ![f₁, k, v₁] →
          hasPairFormula.Realize Empty.elim ![f₂, k, v₂] → v₁ = v₂ := by
  obtain ⟨p₁, hp₁, hk₁⟩ := (realize_hasPairFormula_iff _ _ _).1 hw₁
  obtain ⟨p₂, hp₂, hk₂⟩ := (realize_hasPairFormula_iff _ _ _).1 hw₂
  have hex : ∃ x : M, pairDiffFormula.Realize Empty.elim (Fin.snoc ![f₁, f₂] x) :=
    ⟨s, by rw [fin_snoc_pair, realize_pairDiffFormula_iff]; exact ⟨hs, p₁, p₂, w₁, w₂, hp₁, hp₂,
      hk₁, hk₂, hne⟩⟩
  obtain ⟨m, hm, hmin⟩ := kp_found isLevyPi_pairDiffFormula ![f₁, f₂] hex
  rw [fin_snoc_pair, realize_pairDiffFormula_iff] at hm
  refine ⟨m, hm.1, hm.2, fun k hkm hk_fin v₁ v₂ hv₁ hv₂ ↦ by_contra fun hvne ↦ ?_⟩
  obtain ⟨q₁, hq₁, hkq₁⟩ := (realize_hasPairFormula_iff _ _ _).1 hv₁
  obtain ⟨q₂, hq₂, hkq₂⟩ := (realize_hasPairFormula_iff _ _ _).1 hv₂
  exact hmin k hkm (by
    rw [fin_snoc_pair, realize_pairDiffFormula_iff]
    exact ⟨hk_fin, q₁, q₂, v₁, v₂, hq₁, hq₂, hkq₁, hkq₂, hvne⟩)

private lemma table_add_unique {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b₁ c₁ f₁ b₂ c₂ f₂ : M}
    (h₁ : isAddTableFormula.Realize Empty.elim ![a, b₁, c₁, f₁])
    (h₂ : isAddTableFormula.Realize Empty.elim ![a, b₂, c₂, f₂]) :
    ∀ s : M, isFiniteOrdinalFormula.Realize Empty.elim ![s] →
      ∀ w₁ w₂ : M, hasPairFormula.Realize Empty.elim ![f₁, s, w₁] →
        hasPairFormula.Realize Empty.elim ![f₂, s, w₂] → w₁ = w₂ := by
  intro s hs w₁ w₂ hw₁ hw₂
  by_contra hne
  obtain ⟨m, hm_fin, ⟨p₁, p₂, y₁, y₂, hp₁, hp₂, hk₁, hk₂, hyne⟩, hmin⟩ :=
    pairDiff_found hs hw₁ hw₂ hne
  obtain ⟨s₁, u₁, hkp₁, hbr₁⟩ := ((realize_isAddTableFormula_iff _ _ _ _).1 h₁).2.2.2 p₁ hp₁
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hk₁ hkp₁
  obtain ⟨s₂, u₂, hkp₂, hbr₂⟩ := ((realize_isAddTableFormula_iff _ _ _ _).1 h₂).2.2.2 p₂ hp₂
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hk₂ hkp₂
  rcases hbr₁ with ⟨hs0, rfl⟩ | ⟨k₁, v₁, hkm₁, hsuc₁, hfk₁, hsucc_v₁⟩
  · rcases hbr₂ with ⟨_, rfl⟩ | ⟨k₂, _, hkm₂, _⟩
    · exact hyne rfl
    · exact (realize_isEmptyFormula_iff m).1 hs0 k₂ hkm₂
  · rcases hbr₂ with ⟨hs0, _⟩ | ⟨k₂, v₂, _, hsuc₂, hfk₂, hsucc_v₂⟩
    · exact (realize_isEmptyFormula_iff m).1 hs0 k₁ hkm₁
    · obtain rfl := succ_inj hsuc₁ hsuc₂
      obtain rfl : v₁ = v₂ := hmin k₁ hkm₁ (isFiniteOrdinal_of_mem hm_fin hkm₁) v₁ v₂ hfk₁ hfk₂
      exact hyne (kp_ext fun z ↦ (((realize_isSuccFormula_iff v₁ y₁).1 hsucc_v₁ z).trans
        ((realize_isSuccFormula_iff v₁ y₂).1 hsucc_v₂ z).symm))

/-- Uniqueness of finite-ordinal addition `addFormula`. -/
theorem addFormula_unique {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b c₁ c₂ : M} (hb : isFiniteOrdinalFormula.Realize Empty.elim ![b])
    (h₁ : addFormula.Realize Empty.elim ![a, b, c₁])
    (h₂ : addFormula.Realize Empty.elim ![a, b, c₂]) : c₁ = c₂ := by
  simp only [addFormula, BoundedFormula.realize_ex, fin_snoc_triple] at h₁ h₂
  obtain ⟨f₁, hf₁⟩ := h₁; obtain ⟨f₂, hf₂⟩ := h₂
  exact table_add_unique hf₁ hf₂ b hb c₁ c₂
    ((realize_isAddTableFormula_iff _ _ _ _).1 hf₁).2.2.1
    ((realize_isAddTableFormula_iff _ _ _ _).1 hf₂).2.2.1

/-- Totality of finite-ordinal addition `addFormula`. -/
theorem addFormula_exists {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b : M}
    (ha : isFiniteOrdinalFormula.Realize Empty.elim ![a])
    (hb : isFiniteOrdinalFormula.Realize Empty.elim ![b]) :
    ∃ c : M, isFiniteOrdinalFormula.Realize Empty.elim ![c] ∧
      addFormula.Realize Empty.elim ![a, b, c] := by
  let φ : Language.setTheory.BoundedFormula Empty 2 :=
    ∃' ∃' (isFiniteOrdinalFormula.substBound ![&2] ⊓
      isAddTableFormula.substBound ![&0, &1, &2, &3] ⊓
      bdAllMem (&3) (bdExMem (&4) (bdExMem (&5) (bdExMem (&5)
        (isKuratowskiPairFormula.substBound ![&6, &7, &4] ⊓
          (memFormula (&6) (&1) ⊔ (&6 =' &1)))))))
  have hφ : φ.IsLevySigma 1 :=
    ((((isLevyDelta0_substBound isLevyDelta0_isFiniteOrdinalFormula _).inf
      (isLevyDelta0_substBound isLevyDelta0_isAddTableFormula _)).inf
      (.bdAllMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
        ((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
          ((isLevyDelta0_memFormula _ _).sup (.equal _ _)))))))).isLevySigma 1 |>.ex).ex
  have hind := finiteOrdinal_sigma1_induction M hφ ![a] (fun e he ↦ ?_) (fun x s _ ih hs ↦ ?_) b hb
  · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
      realize_subst4, realize_bdAllMem, realize_bvar_M, fin_snoc_single, fin_snoc_pair,
      fin_snoc_triple] at hind
    obtain ⟨c, f, ⟨⟨hc, hf⟩, _⟩⟩ := hind
    exact ⟨c, hc, by simpa [addFormula, fin_snoc_triple] using ⟨f, hf⟩⟩
  · obtain ⟨f, hf_fn, hf_mem⟩ := singleton_isFunction e a
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
      realize_subst4, realize_bdExMem, realize_bdAllMem, realize_subst3, BoundedFormula.realize_sup,
      realize_memFormula, BoundedFormula.realize_bdEqual, fin_snoc_single, fin_snoc_pair,
      fin_snoc_triple, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false]
    obtain ⟨kp, hkp⟩ := kp_kuratowskiPair e a
    have heae : hasPairFormula.Realize Empty.elim ![f, e, a] :=
      (realize_hasPairFormula_iff _ _ _).2 ⟨kp, (hf_mem kp).2 hkp, hkp⟩
    refine ⟨a, f, ⟨ha, (realize_isAddTableFormula_iff _ _ _ _).2 ⟨hf_fn,
      ⟨e, (realize_isEmptyFormula_iff e).2 he, heae⟩, heae,
      fun p hp ↦ ⟨e, a, (hf_mem p).1 hp, Or.inl ⟨(realize_isEmptyFormula_iff e).2 he, rfl⟩⟩⟩⟩,
      fun p hp ↦ ?_⟩
    obtain ⟨_, v₀, _, hv₀, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 ((hf_mem p).1 hp)
    exact ⟨v₀, (hpp v₀).2 (Or.inr rfl), e, (hv₀ e).2 (Or.inl rfl),
      a, (hv₀ a).2 (Or.inr rfl), (hf_mem p).1 hp, Or.inr rfl⟩
  · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
      realize_subst4, realize_bdExMem, realize_bdAllMem, realize_subst3, BoundedFormula.realize_sup,
      realize_memFormula, BoundedFormula.realize_bdEqual, fin_snoc_single, fin_snoc_pair,
      fin_snoc_triple, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true,
      dite_false] at ih ⊢
    obtain ⟨c', f', ⟨hc', hf'⟩, hdom'⟩ := ih
    obtain ⟨c, hc⟩ := kp_succ c'
    have hc_succ : isSuccFormula.Realize Empty.elim ![c', c] :=
      (realize_isSuccFormula_iff c' c).2 hc
    have hnotin : ∀ v : M, ¬ hasPairFormula.Realize Empty.elim ![f', s, v] := by
      intro v hv
      obtain ⟨p, hpf', hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hv
      obtain ⟨u, _, s', _, w, _, hkp', hsw⟩ := hdom' p hpf'
      obtain ⟨rfl, _⟩ := kuratowskiPair_inj hkp hkp'
      have hxs : memM x s := ((realize_isSuccFormula_iff x s).1 hs x).2 (Or.inr rfl)
      rcases hsw with hsx | rfl
      · exact mem_asym hxs hsx
      · exact mem_irrefl s hxs
    obtain ⟨f, hf_fn, hf_mem⟩ := insertPair_isFunction
      ((realize_isAddTableFormula_iff _ _ _ _).1 hf').1 s c hnotin
    have hlift : ∀ {k v : M}, hasPairFormula.Realize Empty.elim ![f', k, v] →
        hasPairFormula.Realize Empty.elim ![f, k, v] := fun hkv ↦ by
      obtain ⟨q, hqf', hkq⟩ := (realize_hasPairFormula_iff _ _ _).1 hkv
      exact (realize_hasPairFormula_iff _ _ _).2 ⟨q, (hf_mem q).2 (Or.inl hqf'), hkq⟩
    have hf_tab := (realize_isAddTableFormula_iff _ _ _ _).1 hf'
    obtain ⟨kp, hkp⟩ := kp_kuratowskiPair s c
    refine ⟨c, f, ⟨isFiniteOrdinal_succ hc' hc_succ, (realize_isAddTableFormula_iff _ _ _ _).2
      ⟨hf_fn, let ⟨e, he, hfe⟩ := hf_tab.2.1; ⟨e, he, hlift hfe⟩,
        (realize_hasPairFormula_iff _ _ _).2 ⟨kp, (hf_mem kp).2 (Or.inr hkp), hkp⟩,
        fun p hp ↦ ?_⟩⟩, fun p hp ↦ ?_⟩
    · rcases (hf_mem p).1 hp with hpf' | hkp'
      · obtain ⟨s₀, w₀, hk₀, hbr₀⟩ := hf_tab.2.2.2 p hpf'
        refine ⟨s₀, w₀, hk₀, hbr₀.elim Or.inl ?_⟩
        rintro ⟨k, v, hks, hsuc1, hfk, hsuc2⟩
        exact Or.inr ⟨k, v, hks, hsuc1, hlift hfk, hsuc2⟩
      · exact ⟨s, c, hkp', Or.inr ⟨x, c',
          ((realize_isSuccFormula_iff x s).1 hs x).2 (Or.inr rfl), hs,
          hlift hf_tab.2.2.1, hc_succ⟩⟩
    · rcases (hf_mem p).1 hp with hpf' | hkp'
      · obtain ⟨u₀, hu₀p, s₀, hs₀u, w₀, hw₀u, hkp₀, hbr₀⟩ := hdom' p hpf'
        exact ⟨u₀, hu₀p, s₀, hs₀u, w₀, hw₀u, hkp₀,
          Or.inl (((realize_isSuccFormula_iff x s).1 hs s₀).2 (hbr₀.elim Or.inl Or.inr))⟩
      · obtain ⟨_, v₀, _, hv₀, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp'
        exact ⟨v₀, (hpp v₀).2 (Or.inr rfl), s, (hv₀ s).2 (Or.inl rfl),
          c, (hv₀ c).2 (Or.inr rfl), hkp', Or.inr rfl⟩

/-- Zero right-identity law for `addFormula`. -/
theorem addFormula_zero_right {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a e c : M}
    (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e])
    (hadd : addFormula.Realize Empty.elim ![a, e, c]) : c = a := by
  simp only [addFormula, BoundedFormula.realize_ex, fin_snoc_triple] at hadd
  obtain ⟨f, hf⟩ := hadd
  obtain ⟨hf_fn, ⟨e', he', hfe'⟩, hfec, _⟩ := (realize_isAddTableFormula_iff _ _ _ _).1 hf
  obtain ⟨p₁, hp₁, hkp₁⟩ := (realize_hasPairFormula_iff _ _ _).1 hfec
  obtain ⟨p₂, hp₂, hkp₂⟩ := (realize_hasPairFormula_iff _ _ _).1 hfe'
  exact ((realize_isFunctionFormula_iff f).1 hf_fn).2 p₁ p₂ e c e' a hp₁ hp₂ hkp₁ hkp₂
    (kp_ext fun z ↦ ⟨fun hz ↦ absurd hz (he z),
      fun hz ↦ absurd hz ((realize_isEmptyFormula_iff e').1 he' z)⟩)

/-- Successor right recursion law for `addFormula`. -/
theorem addFormula_succ_right {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b s c : M}
    (hs : isSuccFormula.Realize Empty.elim ![b, s])
    (hadd : addFormula.Realize Empty.elim ![a, s, c]) :
    ∃ c' : M, addFormula.Realize Empty.elim ![a, b, c'] ∧
      isSuccFormula.Realize Empty.elim ![c', c] := by
  simp only [addFormula, BoundedFormula.realize_ex, fin_snoc_triple] at hadd
  obtain ⟨f, hf⟩ := hadd
  have hf_tab := (realize_isAddTableFormula_iff _ _ _ _).1 hf
  obtain ⟨p, hpf, hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hf_tab.2.2.1
  obtain ⟨s', w, hkp', hbr⟩ := hf_tab.2.2.2 p hpf
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hkp hkp'
  rcases hbr with ⟨hs0, _⟩ | ⟨k, v, _, hks, hfkv, hvw⟩
  · exact absurd (((realize_isSuccFormula_iff b s).1 hs b).2 (Or.inr rfl))
      ((realize_isEmptyFormula_iff s).1 hs0 b)
  · obtain rfl := succ_inj hs hks
    refine ⟨v, ?_, hvw⟩
    simp only [addFormula, BoundedFormula.realize_ex, fin_snoc_triple]
    exact ⟨f, (realize_isAddTableFormula_iff _ _ _ _).2
      ⟨hf_tab.1, hf_tab.2.1, hfkv, hf_tab.2.2.2⟩⟩

private lemma table_mul_unique {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b₁ c₁ f₁ G₁ b₂ c₂ f₂ G₂ : M}
    (ha : isFiniteOrdinalFormula.Realize Empty.elim ![a])
    (h₁ : isMulTableFormula.Realize Empty.elim ![a, b₁, c₁, f₁, G₁])
    (h₂ : isMulTableFormula.Realize Empty.elim ![a, b₂, c₂, f₂, G₂]) :
    ∀ s : M, isFiniteOrdinalFormula.Realize Empty.elim ![s] →
      ∀ w₁ w₂ : M, hasPairFormula.Realize Empty.elim ![f₁, s, w₁] →
        hasPairFormula.Realize Empty.elim ![f₂, s, w₂] → w₁ = w₂ := by
  intro s hs w₁ w₂ hw₁ hw₂
  by_contra hne
  obtain ⟨m, hm_fin, ⟨p₁, p₂, y₁, y₂, hp₁, hp₂, hk₁, hk₂, hyne⟩, hmin⟩ :=
    pairDiff_found hs hw₁ hw₂ hne
  obtain ⟨s₁, u₁, hkp₁, hbr₁⟩ := ((realize_isMulTableFormula_iff _ _ _ _ _).1 h₁).2.2.2 p₁ hp₁
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hk₁ hkp₁
  obtain ⟨s₂, u₂, hkp₂, hbr₂⟩ := ((realize_isMulTableFormula_iff _ _ _ _ _).1 h₂).2.2.2 p₂ hp₂
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hk₂ hkp₂
  rcases hbr₁ with ⟨hs0, hy1⟩ | ⟨k₁, v₁, t₁, hkm₁, hsuc₁, hfk₁, _, hadd₁⟩
  · rcases hbr₂ with ⟨_, hy2⟩ | ⟨k₂, _, _, hkm₂, _⟩
    · exact hyne (kp_ext fun z ↦ ⟨fun h ↦ absurd h ((realize_isEmptyFormula_iff y₁).1 hy1 z),
        fun h ↦ absurd h ((realize_isEmptyFormula_iff y₂).1 hy2 z)⟩)
    · exact (realize_isEmptyFormula_iff m).1 hs0 k₂ hkm₂
  · rcases hbr₂ with ⟨hs0, _⟩ | ⟨k₂, v₂, t₂, _, hsuc₂, hfk₂, _, hadd₂⟩
    · exact (realize_isEmptyFormula_iff m).1 hs0 k₁ hkm₁
    · obtain rfl := succ_inj hsuc₁ hsuc₂
      obtain rfl : v₁ = v₂ := hmin k₁ hkm₁ (isFiniteOrdinal_of_mem hm_fin hkm₁) v₁ v₂ hfk₁ hfk₂
      exact hyne (table_add_unique hadd₁ hadd₂ a ha y₁ y₂
        ((realize_isAddTableFormula_iff _ _ _ _).1 hadd₁).2.2.1
        ((realize_isAddTableFormula_iff _ _ _ _).1 hadd₂).2.2.1)

/-- Uniqueness of finite-ordinal multiplication `mulFormula`. -/
theorem mulFormula_unique {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b c₁ c₂ : M}
    (ha : isFiniteOrdinalFormula.Realize Empty.elim ![a])
    (hb : isFiniteOrdinalFormula.Realize Empty.elim ![b])
    (h₁ : mulFormula.Realize Empty.elim ![a, b, c₁])
    (h₂ : mulFormula.Realize Empty.elim ![a, b, c₂]) : c₁ = c₂ := by
  simp only [mulFormula, BoundedFormula.realize_ex, fin_snoc_triple] at h₁ h₂
  obtain ⟨f₁, G₁, hf₁⟩ := h₁; obtain ⟨f₂, G₂, hf₂⟩ := h₂
  have hf₁' : isMulTableFormula.Realize Empty.elim ![a, b, c₁, f₁, G₁] := by
    simpa [fin_snoc_eq_ite] using hf₁
  have hf₂' : isMulTableFormula.Realize Empty.elim ![a, b, c₂, f₂, G₂] := by
    simpa [fin_snoc_eq_ite] using hf₂
  exact table_mul_unique ha hf₁' hf₂' b hb c₁ c₂
    ((realize_isMulTableFormula_iff _ _ _ _ _).1 hf₁').2.2.1
    ((realize_isMulTableFormula_iff _ _ _ _ _).1 hf₂').2.2.1

/-- Totality of finite-ordinal multiplication `mulFormula`. -/
theorem mulFormula_exists {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b : M}
    (ha : isFiniteOrdinalFormula.Realize Empty.elim ![a])
    (hb : isFiniteOrdinalFormula.Realize Empty.elim ![b]) :
    ∃ c : M, isFiniteOrdinalFormula.Realize Empty.elim ![c] ∧
      mulFormula.Realize Empty.elim ![a, b, c] := by
  let φ : Language.setTheory.BoundedFormula Empty 2 :=
    ∃' ∃' ∃' (isFiniteOrdinalFormula.substBound ![&2] ⊓
      isMulTableFormula.substBound ![&0, &1, &2, &3, &4] ⊓
      bdAllMem (&3) (bdExMem (&5) (bdExMem (&6) (bdExMem (&6)
        (isKuratowskiPairFormula.substBound ![&7, &8, &5] ⊓
          (memFormula (&7) (&1) ⊔ (&7 =' &1)))))))
  have hφ : φ.IsLevySigma 1 :=
    ((((isLevyDelta0_substBound isLevyDelta0_isFiniteOrdinalFormula _).inf
      (isLevyDelta0_substBound isLevyDelta0_isMulTableFormula _)).inf
      (.bdAllMem _ (.bdExMem _ (.bdExMem _ (.bdExMem _
        ((isLevyDelta0_substBound isLevyDelta0_isKuratowskiPairFormula _).inf
          ((isLevyDelta0_memFormula _ _).sup (.equal _ _)))))))).isLevySigma 1 |>.ex |>.ex).ex
  have hind := finiteOrdinal_sigma1_induction M hφ ![a] (fun e he ↦ ?_) (fun x s _ ih hs ↦ ?_) b hb
  · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
      realize_subst5, realize_bdAllMem, realize_bvar_M, fin_snoc_single, fin_snoc_eq_ite,
      Fin.coe_ofNat_eq_mod, Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT,
      dite_true] at hind
    obtain ⟨c, f, G, ⟨⟨hc, hf⟩, _⟩⟩ := hind
    refine ⟨c, hc, ?_⟩
    simp only [mulFormula, BoundedFormula.realize_ex, fin_snoc_triple]
    exact ⟨f, G, by simpa [fin_snoc_eq_ite] using hf⟩
  · obtain ⟨f, hf_fn, hf_mem⟩ := singleton_isFunction e e
    obtain ⟨kp, hkp⟩ := kp_kuratowskiPair e e
    have heee : hasPairFormula.Realize Empty.elim ![f, e, e] :=
      (realize_hasPairFormula_iff _ _ _).2 ⟨kp, (hf_mem kp).2 hkp, hkp⟩
    simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
      realize_subst5, realize_bdExMem, realize_bdAllMem, realize_subst3,
      BoundedFormula.realize_sup, realize_memFormula, BoundedFormula.realize_bdEqual,
      fin_snoc_single, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true, dite_false]
    refine ⟨e, f, e, ⟨isFiniteOrdinal_empty he, (realize_isMulTableFormula_iff a e e f e).2
      ⟨hf_fn, ⟨e, (realize_isEmptyFormula_iff e).2 he, heee⟩, heee,
        fun p hp ↦ ⟨e, e, (hf_mem p).1 hp,
          Or.inl ⟨(realize_isEmptyFormula_iff e).2 he, (realize_isEmptyFormula_iff e).2 he⟩⟩⟩⟩,
      fun p hp ↦ ?_⟩
    obtain ⟨_, v₀, _, hv₀, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 ((hf_mem p).1 hp)
    exact ⟨v₀, (hpp v₀).2 (Or.inr rfl), e, (hv₀ e).2 (Or.inl rfl),
      e, (hv₀ e).2 (Or.inr rfl), (hf_mem p).1 hp, Or.inr rfl⟩
  · simp only [φ, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_subst1,
      realize_subst5, realize_bdExMem, realize_bdAllMem, realize_subst3,
      BoundedFormula.realize_sup, realize_memFormula, BoundedFormula.realize_bdEqual,
      fin_snoc_single, realize_bvar_M, fin_snoc_eq_ite, Fin.coe_ofNat_eq_mod,
      Nat.succ_eq_add_one, Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, dite_true,
      dite_false] at ih ⊢
    obtain ⟨c', f', G', ⟨hc', hf'⟩, hdom'⟩ := ih
    obtain ⟨c, hc, hadd⟩ := addFormula_exists hc' ha
    simp only [addFormula, BoundedFormula.realize_ex, fin_snoc_triple] at hadd
    obtain ⟨t, ht⟩ := hadd
    obtain ⟨st, hst⟩ := kp_upair t t
    obtain ⟨G, hG⟩ := kp_binUnion G' st
    have hnotin : ∀ v : M, ¬ hasPairFormula.Realize Empty.elim ![f', s, v] := by
      intro v hv
      obtain ⟨p, hpf', hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hv
      obtain ⟨u, _, s', _, w, _, hkp', hsw⟩ := hdom' p hpf'
      obtain ⟨rfl, _⟩ := kuratowskiPair_inj hkp hkp'
      have hxs : memM x s := ((realize_isSuccFormula_iff x s).1 hs x).2 (Or.inr rfl)
      rcases hsw with hsx | rfl
      · exact mem_asym hxs hsx
      · exact mem_irrefl s hxs
    obtain ⟨f, hf_fn, hf_mem⟩ := insertPair_isFunction
      ((realize_isMulTableFormula_iff _ _ _ _ _).1 hf').1 s c hnotin
    have hlift : ∀ {k v : M}, hasPairFormula.Realize Empty.elim ![f', k, v] →
        hasPairFormula.Realize Empty.elim ![f, k, v] := fun hkv ↦ by
      obtain ⟨q, hqf', hkq⟩ := (realize_hasPairFormula_iff _ _ _).1 hkv
      exact (realize_hasPairFormula_iff _ _ _).2 ⟨q, (hf_mem q).2 (Or.inl hqf'), hkq⟩
    have hf_tab := (realize_isMulTableFormula_iff _ _ _ _ _).1 hf'
    obtain ⟨kp, hkp⟩ := kp_kuratowskiPair s c
    refine ⟨c, f, G, ⟨hc, (realize_isMulTableFormula_iff a s c f G).2
        ⟨hf_fn, let ⟨e, he, hfe⟩ := hf_tab.2.1; ⟨e, he, hlift hfe⟩,
          (realize_hasPairFormula_iff _ _ _).2 ⟨kp, (hf_mem kp).2 (Or.inr hkp), hkp⟩,
          fun p hp ↦ ?_⟩⟩, fun p hp ↦ ?_⟩
    · rcases (hf_mem p).1 hp with hpf' | hkp'
      · obtain ⟨s₀, w₀, hk₀, hbr₀⟩ := hf_tab.2.2.2 p hpf'
        refine ⟨s₀, w₀, hk₀, hbr₀.elim Or.inl ?_⟩
        rintro ⟨k, v, t', hks, hsuc1, hfk, ht'G, hadd'⟩
        exact Or.inr ⟨k, v, t', hks, hsuc1, hlift hfk, (hG t').2 (Or.inl ht'G), hadd'⟩
      · exact ⟨s, c, hkp', Or.inr ⟨x, c', t,
          ((realize_isSuccFormula_iff x s).1 hs x).2 (Or.inr rfl), hs,
          hlift hf_tab.2.2.1, (hG t).2 (Or.inr ((hst t).2 (Or.inl rfl))), ht⟩⟩
    · rcases (hf_mem p).1 hp with hpf' | hkp'
      · obtain ⟨u₀, hu₀p, s₀, hs₀u, w₀, hw₀u, hkp₀, hbr₀⟩ := hdom' p hpf'
        exact ⟨u₀, hu₀p, s₀, hs₀u, w₀, hw₀u, hkp₀,
          Or.inl (((realize_isSuccFormula_iff x s).1 hs s₀).2 (hbr₀.elim Or.inl Or.inr))⟩
      · obtain ⟨_, v₀, _, hv₀, hpp⟩ := (realize_isKuratowskiPairFormula_iff _ _ _).1 hkp'
        exact ⟨v₀, (hpp v₀).2 (Or.inr rfl), s, (hv₀ s).2 (Or.inl rfl),
          c, (hv₀ c).2 (Or.inr rfl), hkp', Or.inr rfl⟩

/-- Zero right-annihilation law for `mulFormula`. -/
theorem mulFormula_zero_right {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a e c : M}
    (he : ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, e])
    (hmul : mulFormula.Realize Empty.elim ![a, e, c]) :
    ∀ z : M, ¬ Structure.RelMap Language.setTheory.memSymb ![z, c] := by
  simp only [mulFormula, BoundedFormula.realize_ex, fin_snoc_triple] at hmul
  obtain ⟨f, G, hf⟩ := hmul
  have hf' : isMulTableFormula.Realize Empty.elim ![a, e, c, f, G] := by
    simpa [fin_snoc_eq_ite] using hf
  obtain ⟨hf_fn, ⟨e', he', hfee'⟩, hfec, _⟩ := (realize_isMulTableFormula_iff _ _ _ _ _).1 hf'
  obtain ⟨p₁, hp₁, hkp₁⟩ := (realize_hasPairFormula_iff _ _ _).1 hfec
  obtain ⟨p₂, hp₂, hkp₂⟩ := (realize_hasPairFormula_iff _ _ _).1 hfee'
  have heq : c = e' := ((realize_isFunctionFormula_iff f).1 hf_fn).2 p₁ p₂ e c e' e' hp₁ hp₂
    hkp₁ hkp₂ (kp_ext fun z ↦ ⟨fun hz ↦ absurd hz (he z),
      fun hz ↦ absurd hz ((realize_isEmptyFormula_iff e').1 he' z)⟩)
  exact heq ▸ (realize_isEmptyFormula_iff e').1 he'

/-- Successor right recursion law for `mulFormula`. -/
theorem mulFormula_succ_right {M : Type*} [Language.setTheory.Structure M]
    [M ⊨ kripkePlatekTheory] {a b s c : M}
    (hs : isSuccFormula.Realize Empty.elim ![b, s])
    (hmul : mulFormula.Realize Empty.elim ![a, s, c]) :
    ∃ c' : M, mulFormula.Realize Empty.elim ![a, b, c'] ∧
      addFormula.Realize Empty.elim ![c', a, c] := by
  simp only [mulFormula, BoundedFormula.realize_ex, fin_snoc_triple] at hmul
  obtain ⟨f, G, hf⟩ := hmul
  have hf' : isMulTableFormula.Realize Empty.elim ![a, s, c, f, G] := by
    simpa [fin_snoc_eq_ite] using hf
  have hf_tab := (realize_isMulTableFormula_iff _ _ _ _ _).1 hf'
  obtain ⟨p, hpf, hkp⟩ := (realize_hasPairFormula_iff _ _ _).1 hf_tab.2.2.1
  obtain ⟨s', w, hkp', hbr⟩ := hf_tab.2.2.2 p hpf
  obtain ⟨rfl, rfl⟩ := kuratowskiPair_inj hkp hkp'
  rcases hbr with ⟨hs0, _⟩ | ⟨k, v, t, _, hks, hfkv, _, hadd⟩
  · exact absurd (((realize_isSuccFormula_iff b s).1 hs b).2 (Or.inr rfl))
      ((realize_isEmptyFormula_iff s).1 hs0 b)
  · obtain rfl := succ_inj hs hks
    refine ⟨v, ?_, ?_⟩
    · simp only [mulFormula, BoundedFormula.realize_ex, fin_snoc_triple]
      exact ⟨f, G, by simpa [fin_snoc_eq_ite] using
        (realize_isMulTableFormula_iff _ _ _ _ _).2 ⟨hf_tab.1, hf_tab.2.1, hfkv, hf_tab.2.2.2⟩⟩
    · simp only [addFormula, BoundedFormula.realize_ex, fin_snoc_triple]
      exact ⟨t, hadd⟩

end KPOrdinalArithmetic

end FirstOrder.SetTheory

end
