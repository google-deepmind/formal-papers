module

public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.QFReductionBase

/-!
# Zhegalkin Polynomials and Connected-Component Factorization

This module develops the $\mathbb{F}_2$ Zhegalkin representation of Boolean combinations of
mutually algebraic formulas (`zhegalkin_of_isBC`) and factors every product term into connected
components (`decomposeTerm`), turning each connected component into a single mutually algebraic
formula via `Formula.isMutuallyAlgebraic_of_connected_hypergraph`.

## Main declarations

- `PaperLib.FirstOrder.Language.QFReductionDetail.MAFactor`: embedded mutually algebraic hyperedge
  factor.
- `PaperLib.FirstOrder.Language.QFReductionDetail.evalTerm`, `evalPoly`: $\mathbb{F}_2$ evaluation
  of factor
  terms and polynomials.
- `PaperLib.FirstOrder.Language.QFReductionDetail.zhegalkin_of_isBC`: converts any Boolean
  combination of
  mutually algebraic formulas into a $\mathbb{F}_2$ polynomial in `MAFactor`s.
- `PaperLib.FirstOrder.Language.QFReductionDetail.decomposeTerm`: partitions a factor term into
  connected
  components, producing either a full-arity mutually algebraic formula or pairwise-disjoint
  proper-subset factors.

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

namespace QFReductionDetail

/-- An embedded positive-arity mutually algebraic `L[[M]]`-formula on `Fin n`. -/
structure MAFactor (L : Language.{u, v}) (M : Type w) [L.Structure M] (n : ℕ) where
  /-- Arity of the underlying mutually algebraic formula. -/
  arity : ℕ
  /-- The underlying `L[[M]]`-formula on `Fin arity`. -/
  formula : L[[M]].Formula (Fin arity)
  /-- Witness that `formula` is mutually algebraic over `M`. -/
  isMA : Formula.IsMutuallyAlgebraic M formula
  /-- Coordinate embedding `Fin arity ↪ Fin n`. -/
  embed : Fin arity ↪ Fin n
  /-- Positivity `1 ≤ arity` of the factor's arity. -/
  posArity : 1 ≤ arity

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Boolean evaluation of an `MAFactor` at an assignment `a : Fin n → M`. -/
@[expose] noncomputable def MAFactor.eval {n : ℕ} (f : MAFactor L M n) (a : Fin n → M) : Bool :=
  @decide (f.formula.Realize (a ∘ ⇑f.embed)) (Classical.propDecidable _)

/-- Product (conjunction) of `MAFactor`s evaluated at `a : Fin n → M`. -/
@[expose] noncomputable def evalTerm {n : ℕ} (t : List (MAFactor L M n)) (a : Fin n → M) : Bool :=
  t.foldr (fun f acc ↦ f.eval a && acc) true

/-- Zhegalkin sum (`F₂`-XOR) of factor terms evaluated at `a : Fin n → M`. -/
@[expose] noncomputable def evalPoly {n : ℕ} (p : List (List (MAFactor L M n)))
    (a : Fin n → M) : Bool :=
  p.foldr (fun t acc ↦ Bool.xor (evalTerm t a) acc) false

@[simp]
lemma evalTerm_nil {n : ℕ} (a : Fin n → M) :
    evalTerm (M := M) ([] : List (MAFactor L M n)) a = true := rfl

@[simp]
lemma evalTerm_cons {n : ℕ} (f : MAFactor L M n) (t : List (MAFactor L M n))
    (a : Fin n → M) : evalTerm (f :: t) a = (f.eval a && evalTerm t a) := rfl

@[simp]
lemma evalPoly_nil {n : ℕ} (a : Fin n → M) :
    evalPoly (M := M) ([] : List (List (MAFactor L M n))) a = false := rfl

@[simp]
lemma evalPoly_cons {n : ℕ} (t : List (MAFactor L M n))
    (p : List (List (MAFactor L M n))) (a : Fin n → M) :
    evalPoly (t :: p) a = Bool.xor (evalTerm t a) (evalPoly p a) := rfl

@[simp]
lemma evalTerm_append {n : ℕ} (t₁ t₂ : List (MAFactor L M n)) (a : Fin n → M) :
    evalTerm (t₁ ++ t₂) a = (evalTerm t₁ a && evalTerm t₂ a) := by
  induction t₁ with
  | nil => rfl
  | cons f t₁ ih =>
    rw [List.cons_append, evalTerm_cons, evalTerm_cons, ih, Bool.and_assoc]

@[simp]
lemma evalPoly_append {n : ℕ} (p₁ p₂ : List (List (MAFactor L M n))) (a : Fin n → M) :
    evalPoly (p₁ ++ p₂) a = Bool.xor (evalPoly p₁ a) (evalPoly p₂ a) := by
  induction p₁ with
  | nil => simp
  | cons t p₁ ih =>
    rw [List.cons_append, evalPoly_cons, evalPoly_cons, ih, Bool.xor_assoc]

/-- Distributing product of two Zhegalkin polynomials of `MAFactor`s. -/
@[expose] def mulPoly {n : ℕ} (p₁ p₂ : List (List (MAFactor L M n))) :
    List (List (MAFactor L M n)) :=
  p₁.flatMap fun t₁ ↦ p₂.map fun t₂ ↦ t₁ ++ t₂

lemma evalPoly_map_append {n : ℕ} (t₁ : List (MAFactor L M n))
    (p₂ : List (List (MAFactor L M n))) (a : Fin n → M) :
    evalPoly (p₂.map fun t₂ ↦ t₁ ++ t₂) a = (evalTerm t₁ a && evalPoly p₂ a) := by
  induction p₂ with
  | nil => simp
  | cons t₂ p₂ ih₂ =>
    rw [List.map_cons, evalPoly_cons, evalPoly_cons, evalTerm_append, ih₂]
    cases evalTerm t₁ a <;> cases evalTerm t₂ a <;> cases evalPoly p₂ a <;> rfl

@[simp]
lemma evalPoly_mul {n : ℕ} (p₁ p₂ : List (List (MAFactor L M n))) (a : Fin n → M) :
    evalPoly (mulPoly p₁ p₂) a = (evalPoly p₁ a && evalPoly p₂ a) := by
  induction p₁ with
  | nil => rfl
  | cons t₁ p₁ ih =>
    dsimp only [mulPoly] at ih ⊢
    rw [List.flatMap_cons, evalPoly_append, evalPoly_map_append, ih, evalPoly_cons]
    cases evalTerm t₁ a <;> cases evalPoly p₁ a <;> cases evalPoly p₂ a <;> rfl

/-- Converts a Boolean combination of mutually algebraic formulas into an `F₂` Zhegalkin
polynomial of `MAFactor`s. -/
lemma zhegalkin_of_isBC {n : ℕ} {φ : L[[M]].Formula (Fin n)}
    (hφ : Formula.IsBooleanCombinationOfMutuallyAlgebraic M φ) :
    ∃ (c₀ : Bool) (p : List (List (MAFactor L M n))),
      ∀ a : Fin n → M, @decide (φ.Realize a) (Classical.propDecidable _) =
        Bool.xor c₀ (evalPoly p a) := by
  classical
  induction hφ with
  | @of_relabel m χ hχ ι =>
    cases m with
    | zero =>
      refine ⟨@decide (χ.Realize (Fin.elim0 : Fin 0 → M)) (Classical.propDecidable _), [],
        fun a ↦ ?_⟩
      rw [Formula.realize_relabel]
      have hvec : a ∘ ⇑ι = Fin.elim0 := funext fun i ↦ i.elim0
      rw [hvec]; simp [evalPoly]
    | succ m' =>
      let f : MAFactor L M n := ⟨m' + 1, χ, hχ, ι, Nat.succ_pos m'⟩
      refine ⟨false, [ [f] ], fun a ↦ ?_⟩
      simp only [Bool.false_xor, evalPoly, List.foldr_cons, List.foldr_nil, evalTerm,
        Bool.and_true, Bool.xor_false, f, MAFactor.eval]
      rw [Formula.realize_relabel]
  | bot =>
    refine ⟨false, [], fun a ↦ ?_⟩
    simp [Formula.Realize, evalPoly]
  | @imp φ₁ φ₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, p₁, h₁⟩ := ih₁
    obtain ⟨c₂, p₂, h₂⟩ := ih₂
    let onePoly : List (List (MAFactor L M n)) := [ [] ]
    have hone : ∀ a, evalPoly onePoly a = true := fun a ↦ by simp [onePoly, evalPoly, evalTerm]
    let pA := if c₁ then onePoly ++ p₁ else p₁
    let pNotB := if !c₂ then onePoly ++ p₂ else p₂
    refine ⟨true, mulPoly pA pNotB, fun a ↦ ?_⟩
    rw [Formula.Realize, BoundedFormula.realize_imp, ← Formula.Realize, ← Formula.Realize]
    have hA : evalPoly pA a = @decide (φ₁.Realize a) (Classical.propDecidable _) := by
      dsimp only [pA]; cases hc₁ : c₁
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [h₁ a, hc₁, Bool.false_xor]
      · simp only [↓reduceIte]; rw [evalPoly_append, hone, h₁ a, hc₁]
    have hB : evalPoly pNotB a = !(@decide (φ₂.Realize a) (Classical.propDecidable _)) := by
      dsimp only [pNotB]; cases hc₂ : c₂
      · simp only [Bool.not_false, ↓reduceIte]
        rw [evalPoly_append, hone, h₂ a, hc₂]; cases evalPoly p₂ a <;> rfl
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [h₂ a, hc₂]; cases evalPoly p₂ a <;> rfl
    rw [evalPoly_mul, hA, hB]
    by_cases p1 : φ₁.Realize a <;> by_cases p2 : φ₂.Realize a <;> simp [p1, p2]

private def stepReach {n : ℕ} (term : List (MAFactor L M n))
    (S : Finset (Fin n)) : Finset (Fin n) :=
  S ∪ Finset.univ.filter fun v ↦
    ∃ e ∈ term, (∃ i : Fin e.arity, e.embed i ∈ S) ∧ (∃ j : Fin e.arity, e.embed j = v)

private lemma subset_stepReach {n : ℕ} (term : List (MAFactor L M n)) (S : Finset (Fin n)) :
    S ⊆ stepReach term S := Finset.subset_union_left

private lemma stepReach_mono {n : ℕ} (term : List (MAFactor L M n))
    {S T : Finset (Fin n)} (h : S ⊆ T) : stepReach term S ⊆ stepReach term T := by
  intro v hv; rcases Finset.mem_union.mp hv with hvS | hvF
  · exact Finset.mem_union_left _ (h hvS)
  · obtain ⟨_, e, he, ⟨i, hi⟩, j, hj⟩ := Finset.mem_filter.mp hvF
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Finset.mem_univ v, e, he, ⟨i, h hi⟩, j, hj⟩)

private def compReach {n : ℕ} (term : List (MAFactor L M n)) (u : Fin n) : Finset (Fin n) :=
  (stepReach term)^[n] {u}

private lemma mem_compReach_self {n : ℕ} (term : List (MAFactor L M n)) (u : Fin n) :
    u ∈ compReach term u := by
  have h : ∀ k : ℕ, {u} ⊆ (stepReach term)^[k] {u} := fun k ↦ by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_stepReach term _)
  exact h n (Finset.mem_singleton_self u)

private lemma stepReach_compReach {n : ℕ} (term : List (MAFactor L M n)) (u : Fin n) :
    stepReach term (compReach term u) = compReach term u := by
  let f := stepReach term
  let g (k : ℕ) := f^[k] {u}
  have hmono : ∀ k, g k ⊆ g (k + 1) := fun k ↦ by
    dsimp only [g]; rw [Function.iterate_succ_apply']; exact subset_stepReach term _
  have hfix : ∃ k < n, g (k + 1) = g k := by
    by_contra hlt
    push Not at hlt
    have hcard : ∀ k ≤ n, k + 1 ≤ (g k).card := by
      intro k hk; induction k with
      | zero => simp [g]
      | succ k ih =>
        have hss : g k ⊂ g (k + 1) := ssubset_iff_subset_ne.mpr
          ⟨hmono k, Ne.symm (hlt k hk)⟩
        have hltc := Finset.card_lt_card hss
        have := ih (Nat.le_of_succ_le hk); omega
    have hle := hcard n le_rfl
    have hfin : (g n).card ≤ n := by simpa using Finset.card_le_univ (g n)
    omega
  obtain ⟨k, hk, hkeq⟩ := hfix
  have hconst : ∀ m : ℕ, g (k + m) = g k := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih =>
      dsimp only [g] at ih ⊢
      rw [← Nat.add_assoc, Function.iterate_succ_apply', ih, ← Function.iterate_succ_apply' f]
      exact hkeq
  have hn1 := hconst (n - k + 1)
  have hn0 := hconst (n - k)
  have heq1 : k + (n - k + 1) = n + 1 := by omega
  have heq0 : k + (n - k) = n := by omega
  rw [heq1] at hn1; rw [heq0] at hn0
  dsimp only [compReach]
  change f (f^[n] {u}) = f^[n] {u}
  rw [← Function.iterate_succ_apply' f n]
  exact hn1.trans hn0.symm

private lemma compReach_closed {n : ℕ} (term : List (MAFactor L M n)) (u : Fin n)
    {e : MAFactor L M n} (he : e ∈ term) {i : Fin e.arity} (hi : e.embed i ∈ compReach term u)
    (j : Fin e.arity) : e.embed j ∈ compReach term u := by
  rw [← stepReach_compReach term u]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, e, he, ⟨i, hi⟩, j, rfl⟩)

private lemma compReach_subset_of_closed {n : ℕ} (term : List (MAFactor L M n))
    (u : Fin n) {S : Finset (Fin n)} (hu : u ∈ S) (hclosed : stepReach term S ⊆ S) :
    compReach term u ⊆ S := by
  have h : ∀ k : ℕ, (stepReach term)^[k] {u} ⊆ S := fun k ↦ by
    induction k with
    | zero => simpa using hu
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (stepReach_mono term ih).trans hclosed
  exact h n

private lemma compReach_symm {n : ℕ} (term : List (MAFactor L M n)) {u v : Fin n}
    (hv : v ∈ compReach term u) : u ∈ compReach term v := by
  have hstep : ∀ k : ℕ, ∀ w ∈ (stepReach term)^[k] {u}, u ∈ compReach term w := fun k ↦ by
    induction k with
    | zero =>
      intro w hw; simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at hw
      rw [hw]; exact mem_compReach_self term u
    | succ k ih =>
      intro w hw; rw [Function.iterate_succ_apply'] at hw
      rcases Finset.mem_union.mp hw with hwS | hwF
      · exact ih w hwS
      · obtain ⟨_, e, he, ⟨i, hi⟩, j, hj⟩ := Finset.mem_filter.mp hwF
        have hwi : e.embed i ∈ compReach term w := by
          have hjw : e.embed j ∈ compReach term w := by rw [hj]; exact mem_compReach_self term w
          exact compReach_closed term w he hjw i
        have hsub : compReach term (e.embed i) ⊆ compReach term w :=
          compReach_subset_of_closed term (e.embed i) hwi (stepReach_compReach term w).le
        exact hsub (ih (e.embed i) hi)
  exact hstep n v hv

private lemma compReach_eq_of_mem {n : ℕ} (term : List (MAFactor L M n)) {u v : Fin n}
    (hv : v ∈ compReach term u) : compReach term v = compReach term u := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact compReach_subset_of_closed term v hv (stepReach_compReach term u).le
  · exact compReach_subset_of_closed term u (compReach_symm term hv)
      (stepReach_compReach term v).le

private lemma compReach_disjoint_of_ne {n : ℕ} (term : List (MAFactor L M n)) {u v : Fin n}
    (hne : compReach term u ≠ compReach term v) :
    Disjoint (compReach term u) (compReach term v) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  exact hne ((compReach_eq_of_mem term hwu).symm.trans (compReach_eq_of_mem term hwv))

private lemma factor_range_eq {n : ℕ} (C : Finset (Fin n)) (eC : ↥C ≃ Fin C.card) :
    Finset.univ.image (fun j : Fin C.card ↦ (eC.symm j).val) = C := by
  ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩; exact (eC.symm j).property
  · intro hx; exact ⟨eC ⟨x, hx⟩, by simp⟩

lemma decomposeTerm {n : ℕ} (term : List (MAFactor L M n)) :
    (∃ α : L[[M]].Formula (Fin n), Formula.IsMutuallyAlgebraic M α ∧
      ∀ a : Fin n → M, evalTerm term a = @decide (α.Realize a) (Classical.propDecidable _)) ∨
    (∃ clean : List (MAFactor L M n),
      (∀ f ∈ clean, (Finset.univ.image f.embed).card < n) ∧
      clean.Pairwise (fun f₁ f₂ ↦ Disjoint (Finset.univ.image f₁.embed)
        (Finset.univ.image f₂.embed)) ∧
      ∀ a : Fin n → M, evalTerm term a = evalTerm clean a) := by
  classical
  let rawComps := (List.finRange n).map (compReach term)
  let comps : List (Finset (Fin n)) :=
    rawComps.dedup.filter fun C ↦ decide (∃ e ∈ term, e.embed ⟨0, e.posArity⟩ ∈ C)
  have hcomp_nodup : comps.Nodup := List.Nodup.filter _ (List.nodup_dedup _)
  have hcomp_of_raw : ∀ C ∈ comps, ∃ u : Fin n, C = compReach term u := fun C hC ↦ by
    have h1 := List.mem_dedup.mp (List.mem_filter.mp hC).1
    rw [List.mem_map] at h1; obtain ⟨u, _, rfl⟩ := h1; exact ⟨u, rfl⟩
  have hcomp_disj : comps.Pairwise Disjoint := by
    refine List.Nodup.pairwise_of_forall_ne hcomp_nodup fun C₁ h₁ C₂ h₂ hne ↦ ?_
    obtain ⟨u₁, rfl⟩ := hcomp_of_raw C₁ h₁
    obtain ⟨u₂, rfl⟩ := hcomp_of_raw C₂ h₂
    exact compReach_disjoint_of_ne term hne
  have hfactor_of_C : ∀ C ∈ comps,
      ∃ (edgesC : List (MAFactor L M n)),
        (∀ e, e ∈ edgesC ↔ e ∈ term ∧ e.embed ⟨0, e.posArity⟩ ∈ C) ∧
        ∃ (fC : MAFactor L M n),
          Finset.univ.image fC.embed = C ∧
          ∀ a : Fin n → M, fC.eval a = evalTerm edgesC a := by
    intro C hC
    obtain ⟨u₀, hu₀⟩ := hcomp_of_raw C hC
    let edgesC : List (MAFactor L M n) :=
      term.filter fun e ↦ decide (e.embed ⟨0, e.posArity⟩ ∈ C)
    have hedgesC_mem : ∀ e, e ∈ edgesC ↔ e ∈ term ∧ e.embed ⟨0, e.posArity⟩ ∈ C := fun e ↦ by
      simp [edgesC]
    have hedgesC_sub : ∀ e ∈ edgesC, ∀ i : Fin e.arity, e.embed i ∈ C := fun e he i ↦ by
      obtain ⟨het, he0⟩ := (hedgesC_mem e).mp he
      rw [hu₀] at he0 ⊢
      exact compReach_closed term u₀ het he0 i
    have hCne : C.Nonempty := by
      have hex := of_decide_eq_true (List.mem_filter.mp hC).2
      obtain ⟨e, _, he0⟩ := hex; exact ⟨_, he0⟩
    let eC : ↥C ≃ Fin C.card := C.equivFin
    let ιC : Fin C.card ↪ Fin n :=
      ⟨fun j ↦ (eC.symm j).val, fun _ _ h ↦ eC.symm.injective (Subtype.ext h)⟩
    let eEmbed (e : MAFactor L M n) (he : e ∈ edgesC) : Fin e.arity ↪ Fin C.card :=
      ⟨fun i ↦ eC ⟨e.embed i, hedgesC_sub e he i⟩,
        fun _ _ h ↦ e.embed.injective (Subtype.mk.inj (eC.injective h))⟩
    have hι_embed : ∀ e he (k : Fin e.arity), ιC (eEmbed e he k) = e.embed k := fun e he k ↦ by
      dsimp only [ιC, eEmbed]; exact congrArg Subtype.val (eC.symm_apply_apply _)
    let edgeListC : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin C.card)) :=
      edgesC.attach.map fun ⟨e, he⟩ ↦ ⟨e.arity, e.formula, eEmbed e he⟩
    have hMA_edgeListC : ∀ e' ∈ edgeListC, Formula.IsMutuallyAlgebraic M e'.2.1 := fun e' he' ↦ by
      simp only [edgeListC, List.mem_map, List.mem_attach, true_and, Subtype.exists] at he'
      obtain ⟨e, _, rfl⟩ := he'; exact e.isMA
    have hconnC : ∀ A : Finset (Fin C.card), A.Nonempty → (Finset.univ \ A).Nonempty →
        ∃ e' ∈ edgeListC, (∃ i : Fin e'.1, e'.2.2 i ∈ A) ∧ (∃ j : Fin e'.1, e'.2.2 j ∉ A) := by
      intro A hAne hAc
      by_contra hnocross
      push Not at hnocross
      let A' : Finset (Fin n) := A.image fun j ↦ (eC.symm j).val
      have hA'sub : A' ⊆ C := by
        intro x hx; rw [Finset.mem_image] at hx; obtain ⟨j, _, rfl⟩ :=
            hx; exact (eC.symm j).property
      have hA'ne : A'.Nonempty := by
        obtain ⟨j, hj⟩ := hAne; exact ⟨(eC.symm j).val, Finset.mem_image_of_mem _ hj⟩
      obtain ⟨w₀, hw₀⟩ := hA'ne
      have hw₀C : w₀ ∈ C := hA'sub hw₀
      have hC_eq_w0 : C = compReach term w₀ := by
        rw [hu₀] at hw₀C ⊢; exact (compReach_eq_of_mem term hw₀C).symm
      have hstep_A' : stepReach term A' ⊆ A' := by
        intro v hv; rcases Finset.mem_union.mp hv with hvA | hvF
        · exact hvA
        · obtain ⟨_, e, he, ⟨i, hi⟩, j, rfl⟩ := Finset.mem_filter.mp hvF
          have heiC : e.embed i ∈ C := hA'sub hi
          have heC : e ∈ edgesC := by
            rw [hedgesC_mem]; refine ⟨he, ?_⟩
            rw [hu₀] at heiC ⊢; exact compReach_closed term u₀ he heiC ⟨0, e.posArity⟩
          let e' : Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin C.card) :=
            ⟨e.arity, e.formula, eEmbed e heC⟩
          have he'mem : e' ∈ edgeListC := by
            simp only [edgeListC, List.mem_map, List.mem_attach, true_and, Subtype.exists]
            exact ⟨e, heC, rfl⟩
          have hiA : eEmbed e heC i ∈ A := by
            obtain ⟨j₀, hj₀, hEqj⟩ := Finset.mem_image.mp hi
            have hj₀' : eEmbed e heC i = j₀ :=
              eC.symm.injective (Subtype.ext ((hι_embed e heC i).trans hEqj.symm))
            rwa [hj₀']
          have hjA := hnocross e' he'mem ⟨i, hiA⟩ j
          exact Finset.mem_image.mpr ⟨eEmbed e heC j, hjA, hι_embed e heC j⟩
      have hCsubA' : C ⊆ A' := by
        rw [hC_eq_w0]; exact compReach_subset_of_closed term w₀ hw₀ hstep_A'
      obtain ⟨jBad, hjBad⟩ := hAc
      rw [Finset.mem_sdiff] at hjBad
      have hmemA' : (eC.symm jBad).val ∈ A' := hCsubA' (eC.symm jBad).property
      rw [Finset.mem_image] at hmemA'; obtain ⟨j₂, hj₂, hEq⟩ := hmemA'
      have hjEq : j₂ = jBad := eC.symm.injective (Subtype.ext hEq)
      exact hjBad.2 (hjEq ▸ hj₂)
    let conjC : L[[M]].Formula (Fin C.card) :=
      BoundedFormula.listInf (edgeListC.map fun e' ↦ e'.2.1.relabel ⇑e'.2.2)
    have hconjC_MA : Formula.IsMutuallyAlgebraic M conjC :=
      Formula.isMutuallyAlgebraic_of_connected_hypergraph edgeListC hMA_edgeListC hconnC
    have hposC : 1 ≤ C.card := Finset.card_pos.mpr hCne
    let fC : MAFactor L M n := ⟨C.card, conjC, hconjC_MA, ιC, hposC⟩
    have himgC : Finset.univ.image fC.embed = C := factor_range_eq C eC
    have hevalC : ∀ a : Fin n → M, fC.eval a = evalTerm edgesC a := fun a ↦ by
      dsimp only [fC, MAFactor.eval]
      have hlhs : conjC.Realize (a ∘ ⇑ιC) ↔ evalTerm edgesC a = true := by
        dsimp only [conjC]
        simp only [Formula.Realize, BoundedFormula.realize_listInf, List.mem_map, edgeListC,
          List.mem_attach, true_and, Subtype.exists]
        have heval_iff : ∀ ls : List (MAFactor L M n),
            evalTerm ls a = true ↔ ∀ e ∈ ls, e.formula.Realize (a ∘ ⇑e.embed) := fun ls ↦ by
          induction ls with
          | nil => simp [evalTerm]
          | cons e ls ih =>
            rw [evalTerm_cons, Bool.and_eq_true, ih]
            simp only [MAFactor.eval, decide_eq_true_eq, List.mem_cons, forall_eq_or_imp]
        rw [heval_iff]
        constructor
        · intro h e he
          have h1 := h ((e.formula).relabel ⇑(eEmbed e he))
            ⟨⟨e.arity, e.formula, eEmbed e he⟩, ⟨e, he, rfl⟩, rfl⟩
          change ((e.formula).relabel ⇑(eEmbed e he)).Realize (a ∘ ⇑ιC) at h1
          rw [Formula.realize_relabel] at h1
          have hcomp : (a ∘ ⇑ιC) ∘ ⇑(eEmbed e he) = a ∘ ⇑e.embed := by
            ext i; exact congrArg a (hι_embed e he i)
          rwa [hcomp] at h1
        · rintro h _ ⟨_, ⟨e, he, rfl⟩, rfl⟩
          change ((e.formula).relabel ⇑(eEmbed e he)).Realize (a ∘ ⇑ιC)
          rw [Formula.realize_relabel]
          have hcomp : (a ∘ ⇑ιC) ∘ ⇑(eEmbed e he) = a ∘ ⇑e.embed := by
            ext i; exact congrArg a (hι_embed e he i)
          rw [hcomp]; exact h e he
      by_cases h1 : conjC.Realize (a ∘ ⇑ιC)
      · have h2 := hlhs.mp h1; simp [h1, h2]
      · have h2 : evalTerm edgesC a = false := by
          cases hb : evalTerm edgesC a
          · rfl
          · exact absurd (hlhs.mpr hb) h1
        simp [h1, h2]
    exact ⟨edgesC, hedgesC_mem, fC, himgC, hevalC⟩
  choose edgesC hedgesC_mem fC hfC_img hfC_eval using fun C (hC : C ∈ comps) ↦ hfactor_of_C C hC
  let fList := comps.attach.map fun p ↦ fC p.val p.property
  have hterm_eq : ∀ a : Fin n → M, evalTerm term a = evalTerm fList a := by
    intro a
    have hiff : evalTerm term a = true ↔ evalTerm fList a = true := by
      have heval_list : ∀ ls : List (MAFactor L M n),
          evalTerm ls a = true ↔ ∀ e ∈ ls, e.eval a = true := fun ls ↦ by
        induction ls with
        | nil => simp [evalTerm]
        | cons e ls ih =>
          rw [evalTerm_cons, Bool.and_eq_true, ih]
          simp only [List.mem_cons, forall_eq_or_imp]
      rw [heval_list, heval_list]
      constructor
      · intro h f hf
        rw [List.mem_map] at hf; obtain ⟨⟨C, hC⟩, _, rfl⟩ := hf
        rw [hfC_eval C hC a, heval_list]
        intro e he; exact h e ((hedgesC_mem C hC e).mp he).1
      · intro h e he
        let C₀ := compReach term (e.embed ⟨0, e.posArity⟩)
        have hC₀_raw : C₀ ∈ rawComps := List.mem_map.mpr
          ⟨e.embed ⟨0, e.posArity⟩, List.mem_finRange _, rfl⟩
        have hC₀_mem : C₀ ∈ comps := List.mem_filter.mpr
          ⟨List.mem_dedup.mpr hC₀_raw,
            decide_eq_true ⟨e, he, mem_compReach_self term _⟩⟩
        have h1 := h (fC C₀ hC₀_mem)
          (List.mem_map.mpr ⟨⟨C₀, hC₀_mem⟩, List.mem_attach _ _, rfl⟩)
        rw [hfC_eval C₀ hC₀_mem a, heval_list] at h1
        exact h1 e ((hedgesC_mem C₀ hC₀_mem e).mpr ⟨he, mem_compReach_self term _⟩)
    cases h1 : evalTerm term a <;> cases h2 : evalTerm fList a <;> simp_all
  by_cases huniv : Finset.univ ∈ comps
  · left
    have hcomp_eq_univ : ∀ C ∈ comps, C = Finset.univ := fun C hC ↦ by
      by_contra hne
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hC
      obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp huniv
      have hij : i ≠ j := by rintro rfl; exact hne hjEq
      have hdisj : Disjoint comps[i] Finset.univ := by
        rw [← hjEq]
        rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
        · exact (List.pairwise_iff_getElem.mp hcomp_disj) i j hi hj hlt
        · exact ((List.pairwise_iff_getElem.mp hcomp_disj) j i hj hi hlt).symm
      have hCne : comps[i].Nonempty := by
        obtain ⟨e, _, he0⟩ := of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
        exact ⟨_, he0⟩
      obtain ⟨w, hw⟩ := hCne
      exact Finset.disjoint_left.mp hdisj hw (Finset.mem_univ w)
    have hcomps_eq : comps = [Finset.univ] := by
      rcases comps with _ | ⟨C₁, _ | ⟨C₂, cs⟩⟩
      · exact absurd huniv List.not_mem_nil
      · have h1 := hcomp_eq_univ C₁ List.mem_cons_self; simp [h1]
      · exfalso
        have h1 := hcomp_eq_univ C₁ List.mem_cons_self
        have h2 := hcomp_eq_univ C₂ (List.mem_cons_of_mem _ List.mem_cons_self)
        have hnd : C₁ ≠ C₂ := fun h ↦ (List.nodup_cons.mp hcomp_nodup).1 (h ▸ List.mem_cons_self)
        exact hnd (h1.trans h2.symm)
    let f₀ := fC Finset.univ huniv
    have hsurj : Function.Surjective f₀.embed := fun v ↦ by
      have hv : v ∈ Finset.univ.image f₀.embed := by
        rw [hfC_img Finset.univ huniv]; exact Finset.mem_univ v
      rw [Finset.mem_image] at hv; obtain ⟨i, _, hi⟩ := hv; exact ⟨i, hi⟩
    refine ⟨f₀.formula.relabel ⇑f₀.embed, f₀.isMA.relabel_of_surjective hsurj, fun a ↦ ?_⟩
    rw [hterm_eq a]
    have hmap : ∀ (l : List (Finset (Fin n))) (hl : l = [Finset.univ]) (hm : Finset.univ ∈ l)
        (g : ∀ C ∈ l, MAFactor L M n),
        l.attach.map (fun p ↦ g p.val p.property) = [g Finset.univ hm] := by
      rintro _ rfl hm g; rfl
    have hfList_eq : fList = [f₀] := hmap comps hcomps_eq huniv fC
    rw [hfList_eq]
    simp only [evalTerm, List.foldr_cons, List.foldr_nil, Bool.and_true, f₀, MAFactor.eval]
    rw [Formula.realize_relabel]
  · right
    refine ⟨fList, ?_, ?_, hterm_eq⟩
    · intro f hf
      rw [List.mem_map] at hf; obtain ⟨⟨C, hC⟩, _, rfl⟩ := hf
      rw [hfC_img C hC]
      have hss : C ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun hEq ↦ huniv (hEq ▸ hC)
      simpa using Finset.card_lt_card hss
    · have hpair_aux : ∀ (l : List (Finset (Fin n))) (hl : l.Pairwise Disjoint)
          (g : ∀ C ∈ l, MAFactor L M n)
          (hg : ∀ C (hC : C ∈ l), Finset.univ.image (g C hC).embed = C),
          (l.attach.map fun p ↦ g p.val p.property).Pairwise
            (fun f₁ f₂ ↦ Disjoint (Finset.univ.image f₁.embed) (Finset.univ.image f₂.embed)) := by
        intro l hl g hg
        induction l with
        | nil => exact List.Pairwise.nil
        | cons C cs ih =>
          rw [List.pairwise_cons] at hl
          rw [List.attach_cons, List.map_cons, List.map_map, List.pairwise_cons]
          refine ⟨fun f hf ↦ ?_, ih hl.2 (fun C' hC' ↦ g C' (List.mem_cons_of_mem C hC'))
            (fun C' hC' ↦ hg C' (List.mem_cons_of_mem C hC'))⟩
          rw [List.mem_map] at hf; obtain ⟨⟨C', hC'⟩, _, rfl⟩ := hf
          change Disjoint (Finset.univ.image (g C List.mem_cons_self).embed)
            (Finset.univ.image (g C' (List.mem_cons_of_mem C hC')).embed)
          rw [hg C List.mem_cons_self, hg C' (List.mem_cons_of_mem C hC')]
          exact hl.1 C' hC'
      exact hpair_aux comps hcomp_disj fC hfC_img

end QFReductionDetail

end PaperLib.FirstOrder.Language
