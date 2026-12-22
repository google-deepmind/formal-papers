module

public import PaperLib.ModelTheory.Saturation.Defs
public import Mathlib.ModelTheory.Fraisse

import Mathlib.Data.Set.Finite.Range

/-!
# Generated Substructure Isomorphism, Embedding Invariance, and Quantifier Elimination Bridge

This module establishes the structural properties of tuple elementary equivalence and
quantifier-free tuple equivalence with respect to reindexing, embeddings, generated substructures,
quantifier elimination, and ultrahomogeneity:
- Reindexing invariance (`FirstOrder.Language.ElementarilyEquivalentOnTuples.comp_right`,
  `FirstOrder.Language.ElementarilyEquivalentOnTuples.sumElim_const`,
  `FirstOrder.Language.QFEquivalentOnTuples.comp_right`) and embedding invariance
  (`FirstOrder.Language.QFEquivalentOnTuples.of_embedding`).
- Term-evaluation characterization of generated substructures
  (`FirstOrder.Language.mem_closure_range_iff_exists_term`), canonical generated-substructure
  isomorphism `FirstOrder.Language.QFEquivalentOnTuples.closureRangeEquiv` induced by
  $(M, a) \equiv_0 (N, b)$, and surjective-tuple automorphism
  `FirstOrder.Language.QFEquivalentOnTuples.autOfSurjective`.
- Coincidence of quantifier-free and elementary equivalence on tuples when every finite-variable
  formula in $M$ is equivalent to a quantifier-free formula
  (`FirstOrder.Language.qfEquivalentOnTuples_iff_elementarilyEquivalentOnTuples_of_forall_fin`),
  together with consequences for `FirstOrder.Language.SameTypeOver` and
  `FirstOrder.Language.IsLambdaHomogeneous`.
- Equivalence between $\aleph_0$-homogeneity and Mathlib's `FirstOrder.Language.IsUltrahomogeneous`
  (`FirstOrder.Language.isLambdaHomogeneous_aleph0_iff_isUltrahomogeneous`).

## Main declarations

- `FirstOrder.Language.ElementarilyEquivalentOnTuples.comp_right`,
  `FirstOrder.Language.ElementarilyEquivalentOnTuples.sumElim_const`,
  `FirstOrder.Language.QFEquivalentOnTuples.comp_right`,
  `FirstOrder.Language.QFEquivalentOnTuples.of_embedding`: reindexing and embedding invariance of
  tuple equivalences.
- `FirstOrder.Language.QFEquivalentOnTuples.closureRangeEquiv`: canonical $\mathcal{L}$-isomorphism
  $\langle \mathrm{range}(a) \rangle_M \simeq_{\mathcal{L}} \langle \mathrm{range}(b) \rangle_N$
  induced by $(M, a) \equiv_0 (N, b)$.
- `FirstOrder.Language.QFEquivalentOnTuples.autOfSurjective`: canonical $\mathcal{L}$-automorphism
  of $M$ sending $a(j) \mapsto b(j)$ when $a, b : J \to M$ are surjective and
  $(M, a) \equiv_0 (M, b)$.
- `FirstOrder.Language.qfEquivalentOnTuples_iff_elementarilyEquivalentOnTuples_of_forall_fin`:
  coincidence of quantifier-free and elementary equivalence on tuples under quantifier elimination.
- `FirstOrder.Language.isLambdaHomogeneous_aleph0_iff_isUltrahomogeneous`: equivalence between
  $\aleph_0$-homogeneity and `FirstOrder.Language.IsUltrahomogeneous`.
-/

@[expose] public section

section GeneratedSubstructureAndQEBridge

open FirstOrder.Language.Structure FirstOrder.Language.BoundedFormula Set Cardinal

universe u v w w'

namespace FirstOrder.Language

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/-- Reindexing invariance of `FirstOrder.Language.ElementarilyEquivalentOnTuples`: if
$(M, a) \equiv (N, b)$ for $I$-tuples $a : I \to M$ and $b : I \to N$, then
$(M, a \circ f) \equiv (N, b \circ f)$ for any map $f : J \to I$. -/
theorem ElementarilyEquivalentOnTuples.comp_right {I J : Type*} {a : I → M} {b : I → N}
    (h : L.ElementarilyEquivalentOnTuples a b) (f : J → I) :
    L.ElementarilyEquivalentOnTuples (a ∘ f) (b ∘ f) := by
  rw [elementarilyEquivalentOnTuples_iff] at h ⊢
  intro φ
  rw [← Formula.realize_relabel, ← Formula.realize_relabel]
  exact h (φ.relabel f)

/-- Reindexing the distinguished coordinate of a one-point tuple elementary equivalence
$(M, a, c) \equiv (N, b, d)$ from `Unit` to an arbitrary index type $\kappa$ preserves
`FirstOrder.Language.ElementarilyEquivalentOnTuples`. -/
theorem ElementarilyEquivalentOnTuples.sumElim_const {I κ : Type*}
    {a : I → M} {b : I → N} {c : M} {d : N}
    (h : L.ElementarilyEquivalentOnTuples
      (Sum.elim a (fun _ : Unit ↦ c)) (Sum.elim b (fun _ : Unit ↦ d))) :
    L.ElementarilyEquivalentOnTuples
      (Sum.elim a (fun _ : κ ↦ c)) (Sum.elim b (fun _ : κ ↦ d)) := by
  convert h.comp_right (Sum.map id fun _ : κ ↦ ()) using 1 <;> (ext (_ | _) <;> rfl)

/-- Reindexing invariance of `FirstOrder.Language.QFEquivalentOnTuples`: if
$(M, a) \equiv_0 (N, b)$ for $I$-tuples $a : I \to M$ and $b : I \to N$, then
$(M, a \circ f) \equiv_0 (N, b \circ f)$ for any map $f : J \to I$. -/
theorem QFEquivalentOnTuples.comp_right {I J : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (f : J → I) :
    L.QFEquivalentOnTuples (a ∘ f) (b ∘ f) := by
  rw [qfEquivalentOnTuples_iff] at h ⊢
  intro φ hφ
  rw [← Formula.realize_relabel, ← Formula.realize_relabel]
  exact h (φ.relabel f) (hφ.relabel _)

/-- Any $L$-embedding $g : M \hookrightarrow N$ preserves the quantifier-free type of any tuple
$a : I \to M$, so $(N, g \circ a) \equiv_0 (M, a)$. -/
theorem QFEquivalentOnTuples.of_embedding {I : Type*} (g : M ↪[L] N) (a : I → M) :
    L.QFEquivalentOnTuples (g ∘ a) a := by
  rw [qfEquivalentOnTuples_iff]
  intro φ hφ
  rw [Formula.Realize, Formula.Realize, ← Subsingleton.elim (g ∘ default) default]
  exact hφ.realize_embedding g

/-- An element $x \in M$ belongs to the substructure $\langle \mathrm{range}(a) \rangle_M$
generated by a tuple $a : I \to M$ if and only if $x = t^M(a)$ for some $L$-term
$t \in L.\mathrm{Term}\;I$. -/
theorem mem_closure_range_iff_exists_term {I : Type*} (a : I → M) {x : M} :
    x ∈ Substructure.closure L (range a) ↔ ∃ t : L.Term I, t.realize a = x := by
  rw [Substructure.mem_closure_iff_exists_term]
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨t.relabel (fun s ↦ Classical.choose s.property), ?_⟩
    rw [Term.realize_relabel]
    congr 1
    ext s
    exact Classical.choose_spec s.property
  · rintro ⟨t, rfl⟩
    refine ⟨t.relabel (rangeFactorization a), ?_⟩
    rw [Term.realize_relabel]
    rfl

/-- If $(M, a) \equiv_0 (N, b)$, then any two terms $t_1, t_2 \in L.\mathrm{Term}\;I$ satisfy
$t_1^M(a) = t_2^M(a) \iff t_1^N(b) = t_2^N(b)$. -/
theorem QFEquivalentOnTuples.term_realize_eq_iff {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (t₁ t₂ : L.Term I) :
    t₁.realize a = t₂.realize a ↔ t₁.realize b = t₂.realize b := by
  rw [qfEquivalentOnTuples_iff] at h
  simpa [Formula.Realize, Term.realize_relabel] using
    h ((t₁.relabel Sum.inl).bdEqual (t₂.relabel Sum.inl)) (IsAtomic.equal _ _).isQF

/-- If $(M, a) \equiv_0 (N, b)$, then any $n$-ary relation symbol $R$ and tuple of terms
$ts : \mathrm{Fin}\,n \to L.\mathrm{Term}\;I$ satisfy
$R^M(ts_0^M(a), \dots) \iff R^N(ts_0^N(b), \dots)$. -/
theorem QFEquivalentOnTuples.relMap_term_realize_iff {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) {n : ℕ} (R : L.Relations n) (ts : Fin n → L.Term I) :
    RelMap R (fun i ↦ (ts i).realize a) ↔ RelMap R (fun i ↦ (ts i).realize b) := by
  rw [qfEquivalentOnTuples_iff] at h
  simpa [Formula.Realize, Term.realize_relabel] using
    h (Relations.boundedFormula R fun i ↦ (ts i).relabel Sum.inl) (IsAtomic.rel _ _).isQF

/-- Given tuples $a : I \to M$ and $b : I \to N$ and $x \in \langle \mathrm{range}(a) \rangle_M$,
the image of $x$ in $\langle \mathrm{range}(b) \rangle_N$ obtained by evaluating a chosen term
$t \in L.\mathrm{Term}\;I$ with $t^M(a) = x$ at $b$. -/
noncomputable def QFEquivalentOnTuples.closureRangeMap {I : Type*} (a : I → M) (b : I → N)
    (x : Substructure.closure L (range a)) :
    Substructure.closure L (range b) :=
  let t : L.Term I := Classical.choose ((mem_closure_range_iff_exists_term a).mp x.property)
  ⟨t.realize b, (mem_closure_range_iff_exists_term b).mpr ⟨t, rfl⟩⟩

/-- Definitional equality for `QFEquivalentOnTuples.closureRangeMap`. -/
theorem QFEquivalentOnTuples.closureRangeMap_def {I : Type*} (a : I → M) (b : I → N)
    (x : Substructure.closure L (range a)) :
    QFEquivalentOnTuples.closureRangeMap a b x =
      ⟨(Classical.choose ((mem_closure_range_iff_exists_term a).mp x.property)).realize b,
        (mem_closure_range_iff_exists_term b).mpr
          ⟨Classical.choose ((mem_closure_range_iff_exists_term a).mp x.property), rfl⟩⟩ :=
  rfl

/-- `FirstOrder.Language.QFEquivalentOnTuples.closureRangeMap` from a tuple $a$ to itself is the
identity on $\langle \mathrm{range}(a) \rangle_M$. -/
@[simp, grind =]
theorem QFEquivalentOnTuples.closureRangeMap_self {I : Type*} (a : I → M)
    (x : Substructure.closure L (range a)) :
    QFEquivalentOnTuples.closureRangeMap a a x = x :=
  Subtype.ext (Classical.choose_spec ((mem_closure_range_iff_exists_term a).mp x.property))

/-- Under quantifier-free equivalence $(M, a) \equiv_0 (N, b)$,
`FirstOrder.Language.QFEquivalentOnTuples.closureRangeMap` sends any element
$x \in \langle \mathrm{range}(a) \rangle_M$ represented by $t^M(a) = x$ to $t^N(b)$, independently
of the choice of representing term $t$. -/
theorem QFEquivalentOnTuples.closureRangeMap_apply_term {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (x : Substructure.closure L (range a)) (t : L.Term I)
    (ht : t.realize a = x.val) :
    (QFEquivalentOnTuples.closureRangeMap a b x : N) = t.realize b := by
  have hspec : (Classical.choose ((mem_closure_range_iff_exists_term a).mp x.property)).realize a =
      t.realize a :=
    (Classical.choose_spec ((mem_closure_range_iff_exists_term a).mp x.property)).trans ht.symm
  exact (h.term_realize_eq_iff _ t).mp hspec

private lemma substructure_coe_funMap_apply {P : Type*} [L.Structure P]
    (S : L.Substructure P) {n : ℕ} (f : L.Functions n) (xs : Fin n → S) :
    ((funMap f xs : S) : P) = funMap f (fun i ↦ (xs i : P)) :=
  rfl

private lemma substructure_relMap_apply_iff {P : Type*} [L.Structure P]
    (S : L.Substructure P) {n : ℕ} (R : L.Relations n) (xs : Fin n → S) :
    RelMap R xs ↔ RelMap R (fun i ↦ (xs i : P)) :=
  Iff.rfl

/-- If $(M, a) \equiv_0 (N, b)$, there is a canonical $L$-isomorphism
$\langle \mathrm{range}(a) \rangle_M \simeq_L \langle \mathrm{range}(b) \rangle_N$ sending
$t^M(a)$ to $t^N(b)$ for every term $t \in L.\mathrm{Term}\;I$. -/
noncomputable def QFEquivalentOnTuples.closureRangeEquiv {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) :
    Substructure.closure L (range a) ≃[L] Substructure.closure L (range b) where
  toFun := QFEquivalentOnTuples.closureRangeMap a b
  invFun := QFEquivalentOnTuples.closureRangeMap b a
  left_inv x := by
    obtain ⟨t, ht⟩ := (mem_closure_range_iff_exists_term a).mp x.property
    apply Subtype.ext
    rw [h.symm.closureRangeMap_apply_term (QFEquivalentOnTuples.closureRangeMap a b x) t
      (h.closureRangeMap_apply_term x t ht).symm, ht]
  right_inv y := by
    obtain ⟨t, ht⟩ := (mem_closure_range_iff_exists_term b).mp y.property
    apply Subtype.ext
    rw [h.closureRangeMap_apply_term (QFEquivalentOnTuples.closureRangeMap b a y) t
      (h.symm.closureRangeMap_apply_term y t ht).symm, ht]
  map_fun' {n} f xs := by
    choose ts hts using fun i : Fin n ↦ (mem_closure_range_iff_exists_term a).mp (xs i).property
    apply Subtype.ext
    have hfun :
        (Term.func f ts).realize a = (funMap f xs : Substructure.closure L (range a)).val := by
      rw [substructure_coe_funMap_apply]
      simp only [Term.realize, hts]
    rw [h.closureRangeMap_apply_term (funMap f xs) (Term.func f ts) hfun,
      substructure_coe_funMap_apply]
    simp only [Term.realize]
    congr 1
    ext i
    exact (h.closureRangeMap_apply_term (xs i) (ts i) (hts i)).symm
  map_rel' {n} R xs := by
    choose ts hts using fun i : Fin n ↦ (mem_closure_range_iff_exists_term a).mp (xs i).property
    have h1 : (fun i ↦ (QFEquivalentOnTuples.closureRangeMap a b (xs i) : N)) =
        (fun i ↦ (ts i).realize b) := by
      ext i
      exact h.closureRangeMap_apply_term (xs i) (ts i) (hts i)
    have h2 : (fun i ↦ (xs i : M)) = (fun i ↦ (ts i).realize a) := by
      ext i
      exact (hts i).symm
    rw [substructure_relMap_apply_iff, substructure_relMap_apply_iff]
    dsimp only [Function.comp_def]
    rw [h1, h2]
    exact (h.relMap_term_realize_iff R ts).symm

/-- Applying `QFEquivalentOnTuples.closureRangeEquiv` evaluates `closureRangeMap`. -/
theorem QFEquivalentOnTuples.closureRangeEquiv_apply {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (x : Substructure.closure L (range a)) :
    h.closureRangeEquiv x = QFEquivalentOnTuples.closureRangeMap a b x :=
  rfl

/-- Applying `(QFEquivalentOnTuples.closureRangeEquiv h).symm` evaluates `closureRangeMap h.symm`.
-/
theorem QFEquivalentOnTuples.closureRangeEquiv_symm_apply {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (y : Substructure.closure L (range b)) :
    h.closureRangeEquiv.symm y = QFEquivalentOnTuples.closureRangeMap b a y :=
  rfl

/-- `FirstOrder.Language.QFEquivalentOnTuples.closureRangeEquiv` maps the evaluation $t^M(a)$ of
any term $t \in L.\mathrm{Term}\;I$ to $t^N(b)$. -/
theorem QFEquivalentOnTuples.closureRangeEquiv_apply_term {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (x : Substructure.closure L (range a)) (t : L.Term I)
    (ht : t.realize a = x.val) :
    (h.closureRangeEquiv x : N) = t.realize b :=
  h.closureRangeMap_apply_term x t ht

/-- The inverse of `FirstOrder.Language.QFEquivalentOnTuples.closureRangeEquiv` maps the evaluation
$t^N(b)$ of any term $t \in L.\mathrm{Term}\;I$ to $t^M(a)$. -/
theorem QFEquivalentOnTuples.closureRangeEquiv_symm_apply_term {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (y : Substructure.closure L (range b)) (t : L.Term I)
    (ht : t.realize b = y.val) :
    (h.closureRangeEquiv.symm y : M) = t.realize a :=
  h.symm.closureRangeMap_apply_term y t ht

/-- `FirstOrder.Language.QFEquivalentOnTuples.closureRangeEquiv` sends each generator $a(i)$ to
$b(i)$. -/
@[simp]
theorem QFEquivalentOnTuples.closureRangeEquiv_apply_range {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (i : I) :
    h.closureRangeEquiv ⟨a i, Substructure.subset_closure (mem_range_self i)⟩ =
      ⟨b i, Substructure.subset_closure (mem_range_self i)⟩ := by
  apply Subtype.ext
  exact h.closureRangeEquiv_apply_term _ (Term.var i) rfl

/-- The inverse of `FirstOrder.Language.QFEquivalentOnTuples.closureRangeEquiv` sends each
generator $b(i)$ to $a(i)$. -/
@[simp]
theorem QFEquivalentOnTuples.closureRangeEquiv_symm_apply_range {I : Type*} {a : I → M} {b : I → N}
    (h : L.QFEquivalentOnTuples a b) (i : I) :
    h.closureRangeEquiv.symm ⟨b i, Substructure.subset_closure (mem_range_self i)⟩ =
      ⟨a i, Substructure.subset_closure (mem_range_self i)⟩ := by
  apply Subtype.ext
  exact h.closureRangeEquiv_symm_apply_term _ (Term.var i) rfl

/-- Canonical $L$-isomorphism $M \simeq_L \langle \mathrm{range}(a) \rangle_M$ when
$a : J \to M$ is surjective. -/
def Substructure.equivOfSurjective {J : Type*} {a : J → M}
    (ha : Function.Surjective a) :
    M ≃[L] Substructure.closure L (range a) where
  toFun x := ⟨x, Substructure.subset_closure (ha x)⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_fun' _ _ := rfl
  map_rel' _ _ := Iff.rfl

/-- `FirstOrder.Language.Substructure.equivOfSurjective` acts as the identity after coercing back
to $M$. -/
@[simp, grind =]
theorem Substructure.equivOfSurjective_apply {J : Type*} {a : J → M}
    (ha : Function.Surjective a) (x : M) :
    (Substructure.equivOfSurjective (L := L) ha x : M) = x :=
  rfl

/-- The inverse of `FirstOrder.Language.Substructure.equivOfSurjective` is the underlying subtype
coercion to $M$. -/
@[simp, grind =]
theorem Substructure.equivOfSurjective_symm_apply {J : Type*} {a : J → M}
    (ha : Function.Surjective a) (x : Substructure.closure L (range a)) :
    (Substructure.equivOfSurjective (L := L) ha).symm x = x.val :=
  rfl

/-- If $a, b : J \to M$ satisfy $(M, a) \equiv_0 (M, b)$ and are both surjective onto $M$, then
`FirstOrder.Language.QFEquivalentOnTuples.closureRangeEquiv` induces an $L$-automorphism of $M$
sending $a(j)$ to $b(j)$ for every $j \in J$. -/
noncomputable def QFEquivalentOnTuples.autOfSurjective {J : Type*} {a b : J → M}
    (h : L.QFEquivalentOnTuples a b) (ha : Function.Surjective a) (hb : Function.Surjective b) :
    M ≃[L] M :=
  ((Substructure.equivOfSurjective hb).symm.comp h.closureRangeEquiv).comp
    (Substructure.equivOfSurjective ha)

/-- Definitional equality for `QFEquivalentOnTuples.autOfSurjective`. -/
theorem QFEquivalentOnTuples.autOfSurjective_def {J : Type*} {a b : J → M}
    (h : L.QFEquivalentOnTuples a b) (ha : Function.Surjective a) (hb : Function.Surjective b) :
    h.autOfSurjective ha hb =
      ((Substructure.equivOfSurjective hb).symm.comp h.closureRangeEquiv).comp
        (Substructure.equivOfSurjective ha) :=
  rfl

/-- `FirstOrder.Language.QFEquivalentOnTuples.autOfSurjective` maps $a(j)$ to $b(j)$ for every
$j \in J$. -/
@[simp]
theorem QFEquivalentOnTuples.autOfSurjective_apply {J : Type*} {a b : J → M}
    (h : L.QFEquivalentOnTuples a b) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (j : J) :
    h.autOfSurjective ha hb (a j) = b j :=
  congr_arg Subtype.val (h.closureRangeEquiv_apply_range j)

/-- The inverse of `FirstOrder.Language.QFEquivalentOnTuples.autOfSurjective` maps $b(j)$ to $a(j)$
for every $j \in J$. -/
@[simp]
theorem QFEquivalentOnTuples.autOfSurjective_symm_apply {J : Type*} {a b : J → M}
    (h : L.QFEquivalentOnTuples a b) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (j : J) :
    (h.autOfSurjective ha hb).symm (b j) = a j :=
  congr_arg Subtype.val (h.closureRangeEquiv_symm_apply_range j)

/-- Restricting the free variables of a quantifier-free bounded formula along a map on its finite
set of occurring free variables preserves quantifier-freeness. -/
theorem BoundedFormula.IsQF.restrictFreeVar {α β : Type*} [DecidableEq α] {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) (f : ↥φ.freeVarFinset → β) :
    (φ.restrictFreeVar f).IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (IsAtomic.equal _ _).isQF
    | rel R ts => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact (ih₁ _).imp (ih₂ _)

/-- Mapping the free variables of a quantifier-free bounded formula along $g : \alpha \to \beta$
preserves quantifier-freeness. -/
theorem BoundedFormula.IsQF.mapFreeVar {α β : Type*} (g : α → β) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) :
    (φ.mapFreeVar g).IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal t₁ t₂ => exact (IsAtomic.equal _ _).isQF
    | rel R ts => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private theorem realize_restrictFreeVar_formula {α β : Type*} [DecidableEq α]
    (φ : L.Formula α) (f : ↥(BoundedFormula.freeVarFinset φ) → β)
    {w : β → M} {v : α → M} (h : ∀ x, w (f x) = v x.val) :
    Formula.Realize (BoundedFormula.restrictFreeVar φ f) w ↔ φ.Realize v := by
  simpa [Formula.Realize] using
    BoundedFormula.realize_restrictFreeVar (φ := φ) (f := f) (v := w) (xs := default) v h

/-- If every $L$-formula in $n$ free variables ($n \in \mathbb{N}$) is equivalent in $M$ to a
quantifier-free formula, then for any index type $I$ (in any universe) and any formula
$\varphi \in L.\mathrm{Formula}\;I$, there exists a quantifier-free formula
$\psi \in L.\mathrm{Formula}\;I$ equivalent to $\varphi$ on all $I$-tuples in $M$. -/
theorem exists_isQF_formula_of_forall_fin {I : Type*}
    (hQE : ∀ (n : ℕ) (φ : L.Formula (Fin n)),
      ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ ∀ v : Fin n → M, φ.Realize v ↔ ψ.Realize v)
    (φ : L.Formula I) :
    ∃ ψ : L.Formula I, ψ.IsQF ∧ ∀ v : I → M, φ.Realize v ↔ ψ.Realize v := by
  classical
  let s : Finset I := BoundedFormula.freeVarFinset φ
  let e : ↥s ≃ Fin s.card := s.equivFin
  obtain ⟨ψ₀, hψ₀, hiff⟩ := hQE s.card (BoundedFormula.restrictFreeVar φ e)
  let g : Fin s.card → I := fun k ↦ (e.symm k).val
  refine ⟨ψ₀.mapFreeVar g, hψ₀.mapFreeVar g, fun v ↦ ?_⟩
  rw [Formula.Realize, Formula.Realize, BoundedFormula.realize_mapFreeVar]
  exact (realize_restrictFreeVar_formula φ e (w := v ∘ g) (v := v)
    fun a ↦ by simp [g]).symm.trans (hiff (v ∘ g))

/-- Under quantifier elimination for formulas in $M$, quantifier-free equivalence and elementary
equivalence of $I$-tuples in $M$ coincide. -/
theorem qfEquivalentOnTuples_iff_elementarilyEquivalentOnTuples_of_forall_fin
    (hQE : ∀ (n : ℕ) (φ : L.Formula (Fin n)),
      ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ ∀ v : Fin n → M, φ.Realize v ↔ ψ.Realize v)
    {I : Type*} {a b : I → M} :
    L.QFEquivalentOnTuples a b ↔ L.ElementarilyEquivalentOnTuples a b := by
  refine ⟨fun h ↦ elementarilyEquivalentOnTuples_iff.mpr fun φ ↦ ?_,
    ElementarilyEquivalentOnTuples.qfEquivalentOnTuples⟩
  obtain ⟨ψ, hψ_qf, hiff⟩ := exists_isQF_formula_of_forall_fin hQE φ
  rw [hiff a, hiff b]
  exact qfEquivalentOnTuples_iff.mp h ψ hψ_qf

/-- Under quantifier elimination for formulas in $M$, quantifier-free equivalence of the extended
parameter tuples $(X, a)$ and $(X, b)$ implies equality of complete types
`FirstOrder.Language.SameTypeOver` of $a$ and $b$ over $X$. -/
theorem sameTypeOver_of_qfEquivalentOnTuples_of_forall_fin
    (hQE : ∀ (n : ℕ) (φ : L.Formula (Fin n)),
      ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ ∀ v : Fin n → M, φ.Realize v ↔ ψ.Realize v)
    {X : Set M} {a b : M}
    (hab : L.QFEquivalentOnTuples
      (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ a))
      (Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ b))) :
    L.SameTypeOver X a b :=
  sameTypeOver_iff.mpr
    ((qfEquivalentOnTuples_iff_elementarilyEquivalentOnTuples_of_forall_fin hQE).mp hab)

/-- If $M$ is strongly elementarily $\lambda$-homogeneous and every finite-variable formula in $M$
is equivalent to a quantifier-free formula, then $M$ is $\lambda$-homogeneous. -/
theorem IsStronglyElementarilyHomogeneous.isLambdaHomogeneous_of_forall_fin
    {lam : Cardinal.{w}} (h : L.IsStronglyElementarilyHomogeneous M lam)
    (hQE : ∀ (n : ℕ) (φ : L.Formula (Fin n)),
      ∃ ψ : L.Formula (Fin n), ψ.IsQF ∧ ∀ v : Fin n → M, φ.Realize v ↔ ψ.Realize v) :
    L.IsLambdaHomogeneous M lam :=
  isLambdaHomogeneous_iff.mpr fun _ hI a b hab ↦
    isStronglyElementarilyHomogeneous_iff.mp h hI a b
      ((qfEquivalentOnTuples_iff_elementarilyEquivalentOnTuples_of_forall_fin hQE).mp hab)

/-- An $L$-structure $M$ is $\aleph_0$-homogeneous (`FirstOrder.Language.IsLambdaHomogeneous` at
$\aleph_0$) if and only if it is ultrahomogeneous (`FirstOrder.Language.IsUltrahomogeneous`),
meaning that every embedding of a finitely generated substructure of $M$ into $M$ extends to an
$L$-automorphism of $M$. -/
theorem isLambdaHomogeneous_aleph0_iff_isUltrahomogeneous :
    L.IsLambdaHomogeneous M ℵ₀ ↔ L.IsUltrahomogeneous M := by
  rw [isLambdaHomogeneous_iff]
  constructor
  · intro h S hS f
    obtain ⟨n, s, hs⟩ := Substructure.fg_iff_exists_fin_generating_family.mp hS
    let a : ULift.{w} (Fin n) → M := s ∘ ULift.down
    have hrange : range a = range s := Equiv.ulift.surjective.range_comp s
    let aS : ULift.{w} (Fin n) → S :=
      fun i ↦ ⟨a i, hs ▸ hrange ▸ Substructure.subset_closure (mem_range_self i)⟩
    have hab : L.QFEquivalentOnTuples a (f ∘ aS) :=
      (QFEquivalentOnTuples.of_embedding S.subtype aS).trans
        (QFEquivalentOnTuples.of_embedding f aS).symm
    obtain ⟨g, hg⟩ := h (mk_lt_aleph0 _) a (f ∘ aS) hab
    refine ⟨g, ?_⟩
    ext x
    have hx : (x : M) ∈ Substructure.closure L (range a) := by
      rw [hrange, hs]
      exact x.property
    obtain ⟨t, ht⟩ := (mem_closure_range_iff_exists_term a).mp hx
    have htx : t.realize aS = x := Subtype.ext ((HomClass.realize_term S.subtype).symm.trans ht)
    rw [← htx, Embedding.comp_apply,
      ← HomClass.realize_term S.subtype, ← HomClass.realize_term f,
      ← HomClass.realize_term g.toEmbedding]
    exact congr_arg (fun v ↦ t.realize v) hg.symm
  · intro h I hI a b hab
    have : Finite I := mk_lt_aleph0_iff.mp hI
    let S : L.Substructure M := Substructure.closure L (range a)
    have hS : S.FG := Substructure.fg_closure (finite_range a)
    let f : S ↪[L] M :=
      (Substructure.closure L (range b)).subtype.comp hab.closureRangeEquiv.toEmbedding
    obtain ⟨g, hg⟩ := h S hS f
    refine ⟨g, ?_⟩
    ext i
    have hi := congr_arg
      (fun e : S ↪[L] M ↦ e ⟨a i, Substructure.subset_closure (mem_range_self i)⟩) hg
    exact hi.symm.trans (congr_arg Subtype.val (hab.closureRangeEquiv_apply_range i))

end FirstOrder.Language

end GeneratedSubstructureAndQEBridge
