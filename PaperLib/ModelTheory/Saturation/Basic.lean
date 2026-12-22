module

public import PaperLib.ModelTheory.Saturation.Defs
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Topology.Constructions

import PaperLib.ModelTheory.Saturation.GeneratedSubstructure
import PaperLib.ModelTheory.Saturation.UltrapowerEquivalence

/-!
# Hodges's Saturation Characterization, Countable Back-and-Forth, and External Non-Definability

This module establishes Hodges's fundamental characterization of $\lambda$-saturation, the
countable back-and-forth homogeneity and automorphism-closure theorems for countable
$\aleph_0$-saturated structures, Hodges's duplicate-realization theorem for non-definable elements,
and non-definability and point-moving automorphisms for elements outside elementary substructures
or the ranges of elementary embeddings:
- Equivalence of $\lambda$-saturation (`FirstOrder.Language.IsLambdaSaturated`) with internal
  realization of directed finitely satisfiable $1$-types over $< \lambda$ parameters
  (`FirstOrder.Language.isLambdaSaturated_iff_forall_directed_one_type`) and with the one-point
  extension property for tuple elementary equivalences
  (`FirstOrder.Language.isLambdaSaturated_iff_forall_elementarilyEquivalentOnTuples`,
  `FirstOrder.Language.isLambdaSaturated_tfae`).
- Strong elementary $\aleph_0$-homogeneity of countable $\aleph_0$-saturated structures
  (`FirstOrder.Language.IsLambdaSaturated.isStronglyElementarilyHomogeneous_aleph0`) and density
  of automorphisms in the space of elementary self-embeddings for the pointwise-convergence product
  topology (`FirstOrder.Language.IsLambdaSaturated.mem_closure_range_aut_of_elementaryEmbedding`).
- Duplicate realization of non-definable elements in $\lambda$-saturated structures for
  $\lambda \ge \aleph_0$
  (`IsLambdaSaturated.exists_ne_and_sameTypeOver_of_not_isDefinableElementOver`).
- Non-definability of external elements over the range of an elementary embedding or an elementary
  substructure (`ElementaryEmbedding.not_isDefinableElementOver_range_of_notMem_range`,
  `FirstOrder.Language.ElementarySubstructure.not_isDefinableElementOver_of_notMem`) and existence
  of point-moving automorphisms fixing the base pointwise.

## Main declarations

- `FirstOrder.Language.toBoundedFormula1`,
  `FirstOrder.Language.realize_toBoundedFormula1`,
  `FirstOrder.Language.realize_ex_toBoundedFormula1`: conversion of a formula in
  $I \oplus \mathrm{Unit}$ to a bounded formula with $1$ bound variable and its realization bridges.
- `FirstOrder.Language.IsLambdaSaturated.exists_realize_of_directed_one_type`,
  `FirstOrder.Language.IsLambdaSaturated.exists_elementarilyEquivalentOnTuples_extend`,
  `FirstOrder.Language.isLambdaSaturated_iff_forall_directed_one_type`,
  `FirstOrder.Language.isLambdaSaturated_iff_forall_elementarilyEquivalentOnTuples`,
  `FirstOrder.Language.isLambdaSaturated_tfae`: Hodges's three-way characterization of
  $\lambda$-saturation.
- `FirstOrder.Language.IsLambdaSaturated.isStronglyElementarilyHomogeneous_aleph0`,
  `FirstOrder.Language.IsSaturated.isStronglyElementarilyHomogeneous_aleph0`,
  `FirstOrder.Language.IsSaturated.isStronglyElementarilyHomogeneous`,
  `FirstOrder.Language.IsLambdaSaturated.exists_aut_eqOn_of_elementaryEmbedding`,
  `FirstOrder.Language.IsLambdaSaturated.mem_closure_range_aut_of_elementaryEmbedding`: countable
  back-and-forth homogeneity and topological closure of $\mathrm{Aut}_L(M)$.
- `FirstOrder.Language.IsLambdaSaturated.exists_ne_and_sameTypeOver_of_not_isDefinableElementOver`:
  duplicate realization of types of non-definable elements over parameter sets of size $< \lambda$.
- `FirstOrder.Language.ElementaryEmbedding.not_isDefinableElementOver_range_of_notMem_range`,
  `FirstOrder.Language.ElementarySubstructure.not_isDefinableElementOver_of_notMem`,
  `FirstOrder.Language.ElementaryEmbedding.exists_aut_fixing_range_and_moving_of_notMem_range`,
  `FirstOrder.Language.ElementarySubstructure.exists_aut_fixing_and_moving_of_notMem`:
  non-definability of external elements and point-moving automorphisms.

## References

* Frank Wolter, Michael Zakharyaschev, *Interpolant Existence is Undecidable for Two-Variable
  First-Order Logic with Two Equivalence Relations*, arXiv:2404.02683 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

section HodgesSaturationCharacterization

open Cardinal

universe u v w w'

namespace FirstOrder.Language

section BoundedFormulaOne

variable {L : Language.{u, v}}

/-- Convert a formula $\varphi$ in free variables $I \oplus \mathrm{Unit}$ into a bounded formula
in free variables $I$ with $1$ bound variable. -/
def toBoundedFormula1 {I : Type*} (φ : L.Formula (I ⊕ Unit)) : L.BoundedFormula I 1 :=
  BoundedFormula.relabel (Sum.map id (fun _ ↦ 0)) φ

/-- Definitional unfolding of `FirstOrder.Language.toBoundedFormula1`. -/
lemma toBoundedFormula1_def {I : Type*} (φ : L.Formula (I ⊕ Unit)) :
    toBoundedFormula1 φ = BoundedFormula.relabel (Sum.map id (fun _ ↦ 0)) φ :=
  rfl

variable {M : Type w} [L.Structure M]

/-- Realizing `FirstOrder.Language.toBoundedFormula1` applied to $\varphi$ on a free-variable tuple
$v : I \to M$ and $1$-tuple $xs : \mathrm{Fin}\,1 \to M$ coincides with realizing $\varphi$ on
$(v, xs(0))$. -/
@[simp, grind =]
theorem realize_toBoundedFormula1 {I : Type*} (φ : L.Formula (I ⊕ Unit)) (v : I → M)
    (xs : Fin 1 → M) :
    (toBoundedFormula1 φ).Realize v xs ↔ φ.Realize (Sum.elim v (fun _ : Unit ↦ xs 0)) := by
  simp only [toBoundedFormula1, BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq ?_
  convert rfl using 2
  ext (i | _) <;> simp

/-- Realizing the existential closure of `FirstOrder.Language.toBoundedFormula1` applied to
$\varphi$ on a tuple $v : I \to M$ is equivalent to the existence of $x \in M$ realizing $\varphi$
on $(v, x)$. -/
@[simp, grind =]
theorem realize_ex_toBoundedFormula1 {I : Type*} (φ : L.Formula (I ⊕ Unit)) (v : I → M) :
    Formula.Realize (toBoundedFormula1 φ).ex v ↔
      ∃ x : M, φ.Realize (Sum.elim v (fun _ : Unit ↦ x)) := by
  simp [Formula.Realize, Fin.snoc]

end BoundedFormulaOne

section DirectedOneTypeExtend

variable {L : Language.{u, v}} {M : Type w} {N : Type w'} [L.Structure M] [L.Structure N]

/- `M`, `I`, and `lam` share universe `w` so that `L.IsLambdaSaturated M lam` and `#I < lam` are
stated in `Cardinal.{w}` without `Cardinal.lift`. -/
/-- In a $\lambda$-saturated structure $M$, any finitely satisfiable $1$-type $p$ over a tuple
$a : I \to M$ of size $\#I < \lambda$ (closed under binary conjunction and containing $\top$) is
realized in $M$. -/
theorem IsLambdaSaturated.exists_realize_of_directed_one_type {lam : Cardinal.{w}}
    (hsat : L.IsLambdaSaturated M lam) {I : Type w} (hI : #I < lam) (a : I → M)
    (p : Set (L.Formula (I ⊕ Unit))) (h_top : ⊤ ∈ p)
    (h_inf : ∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p)
    (h_sat : ∀ φ ∈ p, ∃ x : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ x))) :
    ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
  obtain ⟨m₀, -⟩ := h_sat ⊤ h_top
  have : Nonempty M := ⟨m₀⟩
  let S : L.Formula (I ⊕ Unit) → Set M :=
    fun φ ↦ { m : M | Formula.Realize φ (Sum.elim a (fun _ : Unit ↦ m)) }
  let F : Filter M := Filter.generate (S '' p)
  have hF_ne : F.NeBot := by
    rw [Filter.generate_neBot_iff]
    intro Y hY hYfin
    have h_ex : ∀ Z : Set (Set M), Z.Finite → Z ⊆ S '' p → ∃ φ ∈ p, S φ ⊆ ⋂₀ Z :=
      fun Z hZfin ↦ Set.Finite.induction_on Z hZfin
        (fun _ ↦ ⟨⊤, h_top, by simp [S]⟩)
        (fun {s₀ s} _ _ ih hsub ↦ by
          rcases hsub (Set.mem_insert s₀ s) with ⟨φ₁, hφ₁, rfl⟩
          obtain ⟨φ₂, hφ₂, hsub'⟩ := ih ((Set.subset_insert _ _).trans hsub)
          refine ⟨φ₁ ⊓ φ₂, h_inf φ₁ hφ₁ φ₂ hφ₂, fun m hm ↦ Set.mem_sInter.mpr fun t ht ↦ ?_⟩
          have hm' :=
            (Formula.realize_inf (φ := φ₁) (ψ := φ₂) (v := Sum.elim a (fun _ : Unit ↦ m))).mp hm
          rcases Set.mem_insert_iff.mp ht with rfl | ht'
          · exact hm'.1
          · exact Set.mem_sInter.mp (hsub' hm'.2) t ht')
    obtain ⟨φ, hφ, hsub⟩ := h_ex Y hYfin hY
    obtain ⟨m, hm⟩ := h_sat φ hφ
    exact ⟨m, hsub hm⟩
  let U : Ultrafilter M := Ultrafilter.of F
  let P := Ultrapower U M
  let e : M ↪ₑ[L] P := Ultrapower.elementaryEmbedding L M U
  obtain ⟨c, hc⟩ := isLambdaSaturated_iff.mp hsat e hI a ((id : M → M) : P)
  refine ⟨c, fun φ hφ ↦ ?_⟩
  rw [(elementarilyEquivalentOnTuples_iff.mp hc) φ]
  have h_mem_U : S φ ∈ (U : Filter M) :=
    Ultrafilter.of_le F (Filter.mem_generate_of_mem ⟨φ, hφ, rfl⟩)
  let x : I ⊕ Unit → M → M := fun j m ↦ Sum.elim a (fun _ : Unit ↦ m) j
  have h_eq :
      Sum.elim (e ∘ a) (fun _ : Unit ↦ ((id : M → M) : P)) = fun j : I ⊕ Unit ↦ (x j : P) := by
    ext (i | _)
    · exact Ultrapower.elementaryEmbedding_apply L M U (a i)
    · rfl
  rw [h_eq]
  exact (Ultraproduct.realize_formula_cast (L := L) (M := fun _ : M ↦ M) (u := U) φ x).mpr h_mem_U

/- `M`, `I`, and `lam` share universe `w` so that `L.IsLambdaSaturated M lam` and `#I < lam` are
stated in `Cardinal.{w}` without `Cardinal.lift`, while `κ` may lie in any universe (in particular
both `Unit` and `PUnit.{w + 1}`) without requiring `[Unique κ]`. -/
/-- If every directed finitely satisfiable $1$-type over a tuple of size $< \lambda$ in $M$ is
realized in $M$, and $(M, a) \equiv (N, b)$ for an $I$-tuple $a : I \to M$ with $\#I < \lambda$ and
an $I$-tuple $b : I \to N$ in an arbitrary $L$-structure $N$, then for every $d \in N$ and index
type $\kappa$ there exists $c \in M$ such that
$(M, \mathrm{Sum.elim}\,a\,(\mathrm{const}_\kappa\,c)) \equiv
(N, \mathrm{Sum.elim}\,b\,(\mathrm{const}_\kappa\,d))$. -/
theorem exists_elementarilyEquivalentOnTuples_extend_of_forall_directed_one_type
    {lam : Cardinal.{w}}
    (h_dir : ∀ ⦃I : Type w⦄, #I < lam → ∀ (a : I → M) (p : Set (L.Formula (I ⊕ Unit))),
      ⊤ ∈ p →
      (∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p) →
      (∀ φ ∈ p, ∃ x : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ x))) →
      ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)))
    {I : Type w} {κ : Type*} (hI : #I < lam)
    (a : I → M) (b : I → N) (hab : L.ElementarilyEquivalentOnTuples a b) (d : N) :
    ∃ c : M,
      L.ElementarilyEquivalentOnTuples
        (Sum.elim a (fun _ : κ ↦ c))
        (Sum.elim b (fun _ : κ ↦ d)) := by
  let p : Set (L.Formula (I ⊕ Unit)) :=
    { φ | Formula.Realize φ (Sum.elim b (fun _ : Unit ↦ d)) }
  have h_top : ⊤ ∈ p := by simp [p]
  have h_inf : ∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p :=
    fun φ hφ ψ hψ ↦ Formula.realize_inf.mpr ⟨hφ, hψ⟩
  have h_sat : ∀ φ ∈ p, ∃ x : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ x)) := by
    intro φ hφ
    rw [← realize_ex_toBoundedFormula1, (elementarilyEquivalentOnTuples_iff.mp hab)
      (toBoundedFormula1 φ).ex, realize_ex_toBoundedFormula1]
    exact ⟨d, hφ⟩
  obtain ⟨c, hc⟩ := h_dir hI a p h_top h_inf h_sat
  have hc_unit : L.ElementarilyEquivalentOnTuples
      (Sum.elim a (fun _ : Unit ↦ c))
      (Sum.elim b (fun _ : Unit ↦ d)) := by
    rw [elementarilyEquivalentOnTuples_iff]
    refine fun φ ↦ ⟨fun hφ ↦ ?_, hc φ⟩
    by_contra hnot
    exact Formula.realize_not.mp (hc (∼φ) (Formula.realize_not.mpr hnot)) hφ
  exact ⟨c, hc_unit.sumElim_const⟩

/- `M`, `I`, and `lam` share universe `w` so that `L.IsLambdaSaturated M lam` and `#I < lam` are
stated in `Cardinal.{w}` without `Cardinal.lift`, while `κ` may lie in any universe. -/
/-- If $M$ is $\lambda$-saturated and $(M, a) \equiv (N, b)$ for an $I$-tuple $a : I \to M$ with
$\#I < \lambda$ and an $I$-tuple $b : I \to N$ in an arbitrary $L$-structure $N$, then for every
$d \in N$ and index type $\kappa$ there exists $c \in M$ such that
$(M, \mathrm{Sum.elim}\,a\,(\mathrm{const}_\kappa\,c)) \equiv
(N, \mathrm{Sum.elim}\,b\,(\mathrm{const}_\kappa\,d))$. -/
theorem IsLambdaSaturated.exists_elementarilyEquivalentOnTuples_extend {lam : Cardinal.{w}}
    (hsat : L.IsLambdaSaturated M lam) {I : Type w} {κ : Type*} (hI : #I < lam)
    (a : I → M) (b : I → N) (hab : L.ElementarilyEquivalentOnTuples a b) (d : N) :
    ∃ c : M,
      L.ElementarilyEquivalentOnTuples
        (Sum.elim a (fun _ : κ ↦ c))
        (Sum.elim b (fun _ : κ ↦ d)) :=
  exists_elementarilyEquivalentOnTuples_extend_of_forall_directed_one_type
    (fun _ hI' a' p h_top h_inf h_sat ↦
      hsat.exists_realize_of_directed_one_type hI' a' p h_top h_inf h_sat)
    hI a b hab d

end DirectedOneTypeExtend

section CharacterizationBackForth

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/- `M`, `N`, `I`, and `lam` share universe `w` because quantifying over `N : Type w` and
`I : Type w` inside a `Prop` requires fixing their universe level, and `#I < lam` compares
cardinals in `Cardinal.{w}`. -/
/-- An $L$-structure $M$ is $\lambda$-saturated if and only if for every $L$-structure $N$ (in the
same universe $w$), every index type $I$ of cardinality $\#I < \lambda$, every pair of tuples
$a : I \to M$ and $b : I \to N$ with $(M, a) \equiv (N, b)$, and every $d \in N$, there exists
$c \in M$ such that $(M, a, c) \equiv (N, b, d)$. -/
theorem isLambdaSaturated_iff_forall_elementarilyEquivalentOnTuples {lam : Cardinal.{w}} :
    L.IsLambdaSaturated M lam ↔
      ∀ ⦃N : Type w⦄ [L.Structure N] {I : Type w}, #I < lam → ∀ (a : I → M) (b : I → N),
        L.ElementarilyEquivalentOnTuples a b →
        ∀ d : N, ∃ c : M,
          L.ElementarilyEquivalentOnTuples
            (Sum.elim a (fun _ : Unit ↦ c))
            (Sum.elim b (fun _ : Unit ↦ d)) := by
  refine ⟨fun hsat N _ I hI a b hab d ↦
    hsat.exists_elementarilyEquivalentOnTuples_extend hI a b hab d,
    fun h_ext ↦ isLambdaSaturated_iff.mpr fun N _ e I hI a b ↦ ?_⟩
  exact h_ext hI a (e ∘ a) (ElementarilyEquivalentOnTuples.of_elementaryEmbedding e a).symm b

/- `M`, `I`, and `lam` share universe `w` so that `L.IsLambdaSaturated M lam` and `#I < lam` are
stated in `Cardinal.{w}` without `Cardinal.lift`. -/
/-- An $L$-structure $M$ is $\lambda$-saturated if and only if every directed finitely satisfiable
$1$-type over a parameter tuple $a : I \to M$ of size $\#I < \lambda$ is realized in $M$. -/
theorem isLambdaSaturated_iff_forall_directed_one_type {lam : Cardinal.{w}} :
    L.IsLambdaSaturated M lam ↔
      ∀ ⦃I : Type w⦄, #I < lam → ∀ (a : I → M) (p : Set (L.Formula (I ⊕ Unit))),
        ⊤ ∈ p →
        (∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p) →
        (∀ φ ∈ p, ∃ x : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ x))) →
        ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
  refine ⟨fun hsat _ hI a p h_top h_inf h_sat ↦
    hsat.exists_realize_of_directed_one_type hI a p h_top h_inf h_sat,
    fun h_dir ↦ isLambdaSaturated_iff_forall_elementarilyEquivalentOnTuples.mpr
      fun _ _ _ hI a b hab d ↦
        exists_elementarilyEquivalentOnTuples_extend_of_forall_directed_one_type h_dir hI a b hab d⟩

/- `M`, `N`, `I`, and `lam` share universe `w` because quantifying over `N : Type w` and
`I : Type w` inside a `Prop` requires fixing their universe level, and `#I < lam` compares
cardinals in `Cardinal.{w}`. -/
/-- Three-way equivalence characterizing $\lambda$-saturation of an $L$-structure $M$:
1. $M$ is $\lambda$-saturated.
2. Every directed finitely satisfiable $1$-type over an $I$-tuple $a : I \to M$ with $\#I < \lambda$
   is realized in $M$.
3. Every tuple elementary equivalence $(M, a) \equiv (N, b)$ over an index type $I$ with
   $\#I < \lambda$ extends to any single element $d \in N$. -/
theorem isLambdaSaturated_tfae {lam : Cardinal.{w}} :
    List.TFAE
      [L.IsLambdaSaturated M lam,
        ∀ ⦃I : Type w⦄, #I < lam → ∀ (a : I → M) (p : Set (L.Formula (I ⊕ Unit))),
          ⊤ ∈ p →
          (∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p) →
          (∀ φ ∈ p, ∃ x : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ x))) →
          ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)),
        ∀ ⦃N : Type w⦄ [L.Structure N] {I : Type w}, #I < lam → ∀ (a : I → M) (b : I → N),
          L.ElementarilyEquivalentOnTuples a b →
          ∀ d : N, ∃ c : M,
            L.ElementarilyEquivalentOnTuples
              (Sum.elim a (fun _ : Unit ↦ c))
              (Sum.elim b (fun _ : Unit ↦ d))] := by
  tfae_have 1 ↔ 2 := isLambdaSaturated_iff_forall_directed_one_type
  tfae_have 1 ↔ 3 := isLambdaSaturated_iff_forall_elementarilyEquivalentOnTuples
  tfae_finish

private lemma realize_restrictFreeVar_formula {α β : Type*} [DecidableEq α]
    (φ : L.Formula α) (f : ↥(BoundedFormula.freeVarFinset φ) → β)
    {w : β → M} {v : α → M} (h : ∀ x, w (f x) = v x.val) :
    Formula.Realize (BoundedFormula.restrictFreeVar φ f) w ↔ φ.Realize v := by
  simpa [Formula.Realize] using
    BoundedFormula.realize_restrictFreeVar (φ := φ) (f := f) (v := w) (xs := default) v h

namespace IsLambdaSaturated

/-- Inductive index type used in the countable back-and-forth construction over an initial
index type $I$. -/
def BackAndForthIdx (I : Type w) : ℕ → Type w
  | 0 => I
  | n + 1 => (BackAndForthIdx I n ⊕ PUnit.{w + 1}) ⊕ PUnit.{w + 1}

/- Global instance `instFiniteBackAndForthIdx` discharges finiteness of each finite back-and-forth
extension stage `BackAndForthIdx I n` when `I` is finite, without introducing instance cycles. -/
/-- Each back-and-forth index stage `FirstOrder.Language.IsLambdaSaturated.BackAndForthIdx` at $n$
is finite when $I$ is finite. -/
instance instFiniteBackAndForthIdx {I : Type w} [Finite I] :
    ∀ n : ℕ, Finite (BackAndForthIdx I n)
  | 0 => ‹Finite I›
  | n + 1 =>
    have : Finite (BackAndForthIdx I n) := instFiniteBackAndForthIdx n
    inferInstanceAs (Finite ((BackAndForthIdx I n ⊕ PUnit.{w + 1}) ⊕ PUnit.{w + 1}))

/-- Bundled back-and-forth state at stage $n$, consisting of a pair of tuples on the stage-$n$
index type `FirstOrder.Language.IsLambdaSaturated.BackAndForthIdx` that are elementarily equivalent
in $M$. -/
def BFState (I : Type w) (n : ℕ) : Type w :=
  { p : (BackAndForthIdx I n → M) × (BackAndForthIdx I n → M) //
    L.ElementarilyEquivalentOnTuples p.1 p.2 }

/-- Single back-and-forth step extending a state at stage $n$ to stage $n + 1$ by adjoining the
$n$-th enumerated element to the left tuple (forth) and then to the right tuple (back). -/
noncomputable def bfStep (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w} [Finite I]
    (n : ℕ) (s : BFState (L := L) (M := M) I n) : BFState (L := L) (M := M) I (n + 1) :=
  have hcard1 : #(BackAndForthIdx I n) < ℵ₀ := mk_lt_aleph0 _
  have hcard2 : #(BackAndForthIdx I n ⊕ PUnit.{w + 1}) < ℵ₀ := mk_lt_aleph0 _
  let hex1 := hsat.exists_elementarilyEquivalentOnTuples_extend (κ := PUnit.{w + 1}) hcard1
    s.val.2 s.val.1 s.property.symm (enum n)
  let y := Classical.choose hex1
  let hy : L.ElementarilyEquivalentOnTuples
      (Sum.elim s.val.1 (fun _ : PUnit.{w + 1} ↦ enum n))
      (Sum.elim s.val.2 (fun _ : PUnit.{w + 1} ↦ y)) :=
    (Classical.choose_spec hex1).symm
  let hex2 := hsat.exists_elementarilyEquivalentOnTuples_extend (κ := PUnit.{w + 1}) hcard2
    (Sum.elim s.val.1 (fun _ : PUnit.{w + 1} ↦ enum n))
    (Sum.elim s.val.2 (fun _ : PUnit.{w + 1} ↦ y)) hy (enum n)
  let x := Classical.choose hex2
  ⟨(Sum.elim (Sum.elim s.val.1 (fun _ : PUnit.{w + 1} ↦ enum n)) (fun _ : PUnit.{w + 1} ↦ x),
    Sum.elim (Sum.elim s.val.2 (fun _ : PUnit.{w + 1} ↦ y)) (fun _ : PUnit.{w + 1} ↦ enum n)),
    Classical.choose_spec hex2⟩

/-- `FirstOrder.Language.IsLambdaSaturated.bfStep` extends the left tuple on existing stage-$n$
indices. -/
@[simp, grind =]
theorem bfStep_fst_inl_inl (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w}
    [Finite I] (n : ℕ) (s : BFState (L := L) (M := M) I n) (i : BackAndForthIdx I n) :
    (bfStep hsat enum n s).val.1 (Sum.inl (Sum.inl i)) = s.val.1 i :=
  rfl

/-- `FirstOrder.Language.IsLambdaSaturated.bfStep` maps the forth-adjoined index in the left tuple
to the $n$-th enumerated element. -/
@[simp, grind =]
theorem bfStep_fst_inl_inr (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w}
    [Finite I] (n : ℕ) (s : BFState (L := L) (M := M) I n) (u : PUnit.{w + 1}) :
    (bfStep hsat enum n s).val.1 (Sum.inl (Sum.inr u)) = enum n :=
  rfl

/-- `FirstOrder.Language.IsLambdaSaturated.bfStep` extends the right tuple on existing stage-$n$
indices. -/
@[simp, grind =]
theorem bfStep_snd_inl_inl (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w}
    [Finite I] (n : ℕ) (s : BFState (L := L) (M := M) I n) (i : BackAndForthIdx I n) :
    (bfStep hsat enum n s).val.2 (Sum.inl (Sum.inl i)) = s.val.2 i :=
  rfl

/-- `FirstOrder.Language.IsLambdaSaturated.bfStep` maps the back-adjoined index in the right tuple
to the $n$-th enumerated element. -/
@[simp, grind =]
theorem bfStep_snd_inr (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w}
    [Finite I] (n : ℕ) (s : BFState (L := L) (M := M) I n) (u : PUnit.{w + 1}) :
    (bfStep hsat enum n s).val.2 (Sum.inr u) = enum n :=
  rfl

/-- Canonical stage inclusion between back-and-forth index types
`FirstOrder.Language.IsLambdaSaturated.BackAndForthIdx` from stage $m$ into stage $n$ for
$m \le n$. -/
def bfInclLe (I : Type w) (m : ℕ) : ∀ n : ℕ, m ≤ n → BackAndForthIdx I m → BackAndForthIdx I n
  | 0, h => Nat.eq_zero_of_le_zero h ▸ id
  | n + 1, h =>
    if h' : m ≤ n then Sum.inl ∘ Sum.inl ∘ bfInclLe I m n h'
    else
      have hm : m = n + 1 := Nat.le_antisymm h (Nat.gt_of_not_le h')
      hm ▸ id

/-- The stage inclusion `FirstOrder.Language.IsLambdaSaturated.bfInclLe` at equal stages acts as
the identity. -/
@[simp, grind =]
theorem bfInclLe_self (I : Type w) (n : ℕ) (h : n ≤ n) (x : BackAndForthIdx I n) :
    bfInclLe I n n h x = x := by
  cases n with
  | zero => rfl
  | succ n => simp [bfInclLe]

/-- Full sequence of back-and-forth states starting from $(a, b)$ on $I$. -/
noncomputable def bfSeq (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w} [Finite I]
    (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b) :
    ∀ n : ℕ, BFState (L := L) (M := M) I n
  | 0 => ⟨(a, b), hab⟩
  | n + 1 => bfStep hsat enum n (bfSeq hsat enum a b hab n)

/-- At stage $0$, the left tuple of `FirstOrder.Language.IsLambdaSaturated.bfSeq` is the initial
tuple $a$. -/
@[simp, grind =]
theorem bfSeq_zero_fst (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w} [Finite I]
    (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b) (i : I) :
    (bfSeq hsat enum a b hab 0).val.1 i = a i :=
  rfl

/-- At stage $0$, the right tuple of `FirstOrder.Language.IsLambdaSaturated.bfSeq` is the initial
tuple $b$. -/
@[simp, grind =]
theorem bfSeq_zero_snd (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w} [Finite I]
    (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b) (i : I) :
    (bfSeq hsat enum a b hab 0).val.2 i = b i :=
  rfl

/-- At stage $n + 1$, `FirstOrder.Language.IsLambdaSaturated.bfSeq` applies
`FirstOrder.Language.IsLambdaSaturated.bfStep` to the stage-$n$ state. -/
@[simp, grind =]
theorem bfSeq_succ (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M) {I : Type w} [Finite I]
    (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b) (n : ℕ) :
    bfSeq hsat enum a b hab (n + 1) = bfStep hsat enum n (bfSeq hsat enum a b hab n) :=
  rfl

/-- Coherence of the left back-and-forth tuples along the stage inclusions
`FirstOrder.Language.IsLambdaSaturated.bfInclLe`: restricting the stage-$n$ left tuple along the
inclusion from stage $m \le n$ recovers the stage-$m$ left tuple. -/
theorem bfSeq_fst_comp_bfInclLe (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M)
    {I : Type w} [Finite I] (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b)
    (m : ℕ) : ∀ (n : ℕ) (h : m ≤ n),
      (bfSeq hsat enum a b hab n).val.1 ∘ bfInclLe I m n h = (bfSeq hsat enum a b hab m).val.1
  | 0, h => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | n + 1, h => by
    dsimp [bfInclLe]
    split_ifs with h'
    · exact bfSeq_fst_comp_bfInclLe hsat enum a b hab m n h'
    · have hm : m = n + 1 := Nat.le_antisymm h (Nat.gt_of_not_le h')
      subst hm
      rfl

/-- Coherence of the right back-and-forth tuples along the stage inclusions
`FirstOrder.Language.IsLambdaSaturated.bfInclLe`: restricting the stage-$n$ right tuple along the
inclusion from stage $m \le n$ recovers the stage-$m$ right tuple. -/
theorem bfSeq_snd_comp_bfInclLe (hsat : L.IsLambdaSaturated M ℵ₀) (enum : ℕ → M)
    {I : Type w} [Finite I] (a b : I → M) (hab : L.ElementarilyEquivalentOnTuples a b)
    (m : ℕ) : ∀ (n : ℕ) (h : m ≤ n),
      (bfSeq hsat enum a b hab n).val.2 ∘ bfInclLe I m n h = (bfSeq hsat enum a b hab m).val.2
  | 0, h => by
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h
    rfl
  | n + 1, h => by
    dsimp [bfInclLe]
    split_ifs with h'
    · exact bfSeq_snd_comp_bfInclLe hsat enum a b hab m n h'
    · have hm : m = n + 1 := Nat.le_antisymm h (Nat.gt_of_not_le h')
      subst hm
      rfl

/-- Every countable $\aleph_0$-saturated $L$-structure $M$ is strongly elementarily
$\aleph_0$-homogeneous. -/
theorem isStronglyElementarilyHomogeneous_aleph0 [Countable M]
    (hsat : L.IsLambdaSaturated M ℵ₀) :
    L.IsStronglyElementarilyHomogeneous M ℵ₀ := by
  rw [isStronglyElementarilyHomogeneous_iff]
  intro I hI a b hab
  have _ : Finite I := mk_lt_aleph0_iff.mp hI
  rcases isEmpty_or_nonempty M with hemp | hne
  · refine ⟨Equiv.refl L M, ?_⟩
    ext i
    exact IsEmpty.elim hemp (a i)
  · obtain ⟨enum, henum⟩ := exists_surjective_nat M
    let J := Σ n : ℕ, BackAndForthIdx I n
    let A : J → M := fun x ↦ (bfSeq hsat enum a b hab x.1).val.1 x.2
    let B : J → M := fun x ↦ (bfSeq hsat enum a b hab x.1).val.2 x.2
    have hA_surj : Function.Surjective A := by
      intro m
      obtain ⟨n, rfl⟩ := henum m
      exact ⟨⟨n + 1, Sum.inl (Sum.inr PUnit.unit)⟩, rfl⟩
    have hB_surj : Function.Surjective B := by
      intro m
      obtain ⟨n, rfl⟩ := henum m
      exact ⟨⟨n + 1, Sum.inr PUnit.unit⟩, rfl⟩
    have hAB : L.ElementarilyEquivalentOnTuples A B := by
      rw [elementarilyEquivalentOnTuples_iff]
      intro φ
      classical
      let s : Finset J := BoundedFormula.freeVarFinset φ
      let N : ℕ := s.sup Sigma.fst
      let f : ↥s → BackAndForthIdx I N :=
        fun x ↦ bfInclLe I x.val.1 N (Finset.le_sup (f := Sigma.fst) x.property) x.val.2
      let φ₀ : L.Formula (BackAndForthIdx I N) := BoundedFormula.restrictFreeVar φ f
      have hA_eq : φ₀.Realize (bfSeq hsat enum a b hab N).val.1 ↔ φ.Realize A :=
        realize_restrictFreeVar_formula φ f fun x ↦ congr_fun
          (bfSeq_fst_comp_bfInclLe hsat enum a b hab x.val.1 N
            (Finset.le_sup (f := Sigma.fst) x.property)) x.val.2
      have hB_eq : φ₀.Realize (bfSeq hsat enum a b hab N).val.2 ↔ φ.Realize B :=
        realize_restrictFreeVar_formula φ f fun x ↦ congr_fun
          (bfSeq_snd_comp_bfInclLe hsat enum a b hab x.val.1 N
            (Finset.le_sup (f := Sigma.fst) x.property)) x.val.2
      exact hA_eq.symm.trans
        (((elementarilyEquivalentOnTuples_iff.mp
            (bfSeq hsat enum a b hab N).property) φ₀).trans hB_eq)
    refine ⟨hAB.qfEquivalentOnTuples.autOfSurjective hA_surj hB_surj, ?_⟩
    ext i
    exact hAB.qfEquivalentOnTuples.autOfSurjective_apply hA_surj hB_surj ⟨0, i⟩

end IsLambdaSaturated

/-- Every countable saturated $L$-structure is strongly elementarily $\aleph_0$-homogeneous. -/
theorem IsSaturated.isStronglyElementarilyHomogeneous_aleph0 [Countable M]
    (hsat : L.IsSaturated M) :
    L.IsStronglyElementarilyHomogeneous M ℵ₀ :=
  hsat.isLambdaSaturated_aleph0.isStronglyElementarilyHomogeneous_aleph0

/-- Every countable saturated $L$-structure is strongly elementarily $\#M$-homogeneous. -/
theorem IsSaturated.isStronglyElementarilyHomogeneous [Countable M]
    (hsat : L.IsSaturated M) :
    L.IsStronglyElementarilyHomogeneous M (#M) :=
  hsat.isStronglyElementarilyHomogeneous_aleph0.mono Cardinal.mk_le_aleph0

/-- If $M$ is strongly elementarily $\lambda$-homogeneous, then for every elementary
self-embedding $f : M \hookrightarrow_e M$ and every subset $F \subseteq M$ with $\#F < \lambda$,
there exists an automorphism $\sigma \in \mathrm{Aut}_L(M)$ agreeing with $f$ on $F$. -/
theorem IsStronglyElementarilyHomogeneous.exists_aut_eqOn_of_elementaryEmbedding
    {lam : Cardinal.{w}} (h : L.IsStronglyElementarilyHomogeneous M lam)
    (f : M ↪ₑ[L] M) {F : Set M} (hF : #F < lam) :
    ∃ σ : M ≃[L] M, Set.EqOn σ f F := by
  let a : ↥F → M := Subtype.val
  let b : ↥F → M := f ∘ a
  have hab : L.ElementarilyEquivalentOnTuples a b :=
    (ElementarilyEquivalentOnTuples.of_elementaryEmbedding f a).symm
  obtain ⟨σ, hσ⟩ := isStronglyElementarilyHomogeneous_iff.mp h hF a b hab
  exact ⟨σ, fun x hx ↦ congr_fun hσ ⟨x, hx⟩⟩

/-- In a countable $\aleph_0$-saturated structure $M$, every elementary self-embedding
$f : M \hookrightarrow_e M$ agrees on any finite subset $F \subseteq M$ with an $L$-automorphism
of $M$. -/
theorem IsLambdaSaturated.exists_aut_eqOn_of_elementaryEmbedding [Countable M]
    (hsat : L.IsLambdaSaturated M ℵ₀) (f : M ↪ₑ[L] M) {F : Set M} (hF : F.Finite) :
    ∃ σ : M ≃[L] M, Set.EqOn σ f F := by
  have _ : Finite ↥F := hF.to_subtype
  exact hsat.isStronglyElementarilyHomogeneous_aleph0.exists_aut_eqOn_of_elementaryEmbedding
    f (mk_lt_aleph0 ↥F)

/-- In a countable $\aleph_0$-saturated structure $M$ equipped with a topological space structure,
every elementary self-embedding $f : M \hookrightarrow_e M$ lies in the closure of the automorphism
group $\mathrm{Aut}_L(M)$ inside $M \to M$ (equipped with the product topology of pointwise
convergence). -/
theorem IsLambdaSaturated.mem_closure_range_aut_of_elementaryEmbedding [Countable M]
    [TopologicalSpace M] (hsat : L.IsLambdaSaturated M ℵ₀)
    (f : M ↪ₑ[L] M) :
    (f : M → M) ∈ closure (Set.range (fun σ : M ≃[L] M ↦ (σ : M → M))) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  rw [nhds_pi, Filter.mem_pi] at hU
  rcases hU with ⟨I, hIfin, t, ht, hsub⟩
  obtain ⟨σ, hσ⟩ := hsat.exists_aut_eqOn_of_elementaryEmbedding f hIfin
  refine ⟨(σ : M → M), ?_, ⟨σ, rfl⟩⟩
  apply hsub
  intro x hx
  have hσx : σ x = f x := hσ hx
  exact hσx.symm ▸ mem_of_mem_nhds (ht x)

private lemma mk_sum_punit_lt {α : Type w} {lam : Cardinal.{w}}
    (hlam : ℵ₀ ≤ lam) (hα : #α < lam) : #(α ⊕ PUnit.{w + 1}) < lam := by
  rw [Cardinal.mk_sum, Cardinal.mk_punit, Cardinal.lift_id, Cardinal.lift_id]
  exact Cardinal.add_lt_of_lt hlam hα (Cardinal.one_lt_aleph0.trans_le hlam)

/- `M` and `lam` share universe `w` so that `L.IsLambdaSaturated M lam` and the cardinal inequality
`#X < lam` are stated in `Cardinal.{w}` without `Cardinal.lift`. -/
/-- Let $\lambda \ge \aleph_0$ be an infinite cardinal, $M$ a $\lambda$-saturated $L$-structure, and
$X \subseteq M$ a parameter set with $\#X < \lambda$. If $a \in M$ is not definable in $M$ over
$X$, then there exists $b \in M$ with $b \ne a$ and
$\mathrm{tp}_M(a / X) = \mathrm{tp}_M(b / X)$. -/
theorem IsLambdaSaturated.exists_ne_and_sameTypeOver_of_not_isDefinableElementOver
    {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam) (hsat : L.IsLambdaSaturated M lam)
    {X : Set M} (hX : #X < lam) {a : M} (hndef : ¬ L.IsDefinableElementOver X a) :
    ∃ b : M, b ≠ a ∧ L.SameTypeOver X a b := by
  let I : Type w := ↥X ⊕ PUnit.{w + 1}
  have hI : #I < lam := mk_sum_punit_lt hlam hX
  let a₀ : I → M := Sum.elim Subtype.val (fun _ : PUnit.{w + 1} ↦ a)
  let g : ↥X ⊕ Unit → I ⊕ Unit := Sum.map Sum.inl id
  have hg : ∀ x : M, (Sum.elim a₀ (fun _ : Unit ↦ x)) ∘ g =
      Sum.elim (Subtype.val : ↥X → M) (fun _ : Unit ↦ x) := by
    intro x; ext (z | _) <;> rfl
  let neqFormula : L.Formula (I ⊕ Unit) :=
    ∼((Term.var (Sum.inl (Sum.inr ()))).bdEqual
      (Term.var (Sum.inl (Sum.inl (Sum.inr PUnit.unit)))))
  have hneq : ∀ x : M,
      Formula.Realize neqFormula (Sum.elim a₀ (fun _ : Unit ↦ x)) ↔ x ≠ a := fun x ↦ by
    simp [neqFormula, Formula.Realize, a₀]
  let p : Set (L.Formula (I ⊕ Unit)) :=
    { ψ | ∃ φ : L.Formula (↥X ⊕ Unit),
        Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ a)) ∧
        ∀ x : M, Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ x)) →
          x ≠ a → Formula.Realize ψ (Sum.elim a₀ (fun _ : Unit ↦ x)) }
  have h_top : ⊤ ∈ p := ⟨⊤, by simp, fun _ _ _ ↦ by simp⟩
  have h_inf : ∀ ψ₁ ∈ p, ∀ ψ₂ ∈ p, ψ₁ ⊓ ψ₂ ∈ p := by
    rintro ψ₁ ⟨φ₁, hφ₁a, hφ₁⟩ ψ₂ ⟨φ₂, hφ₂a, hφ₂⟩
    refine ⟨φ₁ ⊓ φ₂, Formula.realize_inf.mpr ⟨hφ₁a, hφ₂a⟩, fun x hx hxa ↦ ?_⟩
    exact Formula.realize_inf.mpr ⟨hφ₁ x (Formula.realize_inf.mp hx).1 hxa,
      hφ₂ x (Formula.realize_inf.mp hx).2 hxa⟩
  have h_sat : ∀ ψ ∈ p, ∃ x : M, Formula.Realize ψ (Sum.elim a₀ (fun _ : Unit ↦ x)) := by
    rintro ψ ⟨φ, hφa, hφ⟩
    by_contra! hno
    exact hndef (isDefinableElementOver_iff.mpr
      ⟨φ, hφa, fun x hx ↦ by by_contra hxa; exact hno x (hφ x hx hxa)⟩)
  obtain ⟨b, hb⟩ := hsat.exists_realize_of_directed_one_type hI a₀ p h_top h_inf h_sat
  have hba : b ≠ a := (hneq b).mp (hb neqFormula ⟨⊤, by simp, fun x _ hxa ↦ (hneq x).mpr hxa⟩)
  have hrel_of : ∀ φ : L.Formula (↥X ⊕ Unit),
      Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ a)) →
      Formula.Realize φ (Sum.elim Subtype.val (fun _ : Unit ↦ b)) := fun φ hφa ↦ by
    have hrel := hb (Formula.relabel g φ)
      ⟨φ, hφa, fun x hx _ ↦ by rw [Formula.realize_relabel, hg x]; exact hx⟩
    rwa [Formula.realize_relabel, hg b] at hrel
  refine ⟨b, hba, sameTypeOver_iff.mpr (elementarilyEquivalentOnTuples_iff.mpr fun φ ↦
    ⟨hrel_of φ, fun hφb ↦ ?_⟩)⟩
  by_contra hnot
  exact Formula.realize_not.mp (hrel_of (∼φ) (Formula.realize_not.mpr hnot)) hφb

end CharacterizationBackForth

section ExternalElementNonDefinability

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- For any elementary embedding $e : M \hookrightarrow_e N$ and any element
$u \in N \setminus \mathrm{range}(e)$, $u$ is not definable in $N$ over $\mathrm{range}(e)$. -/
theorem ElementaryEmbedding.not_isDefinableElementOver_range_of_notMem_range
    {N : Type w'} [L.Structure N] (e : M ↪ₑ[L] N) {u : N} (hu : u ∉ Set.range e) :
    ¬ L.IsDefinableElementOver (Set.range e) u := by
  rw [isDefinableElementOver_iff]
  rintro ⟨φ, hφu, huniq⟩
  let sec : ↥(Set.range e) → M := fun z ↦ Classical.choose z.property
  have hsec : e ∘ sec = Subtype.val := by
    ext z
    exact Classical.choose_spec z.property
  have hexN : Formula.Realize (toBoundedFormula1 φ).ex (e ∘ sec) := by
    rw [hsec, realize_ex_toBoundedFormula1]
    exact ⟨u, hφu⟩
  have hexM : Formula.Realize (toBoundedFormula1 φ).ex sec :=
    (e.map_formula (toBoundedFormula1 φ).ex sec).mp hexN
  rw [realize_ex_toBoundedFormula1] at hexM
  obtain ⟨v₀, hv₀⟩ := hexM
  have hv₀N : Formula.Realize φ (e ∘ Sum.elim sec (fun _ : Unit ↦ v₀)) :=
    (e.map_formula φ (Sum.elim sec (fun _ : Unit ↦ v₀))).mpr hv₀
  have hcomp : e ∘ Sum.elim sec (fun _ : Unit ↦ v₀) =
      Sum.elim (Subtype.val : ↥(Set.range e) → N) (fun _ : Unit ↦ e v₀) := by
    ext (z | _)
    · exact Classical.choose_spec z.property
    · rfl
  rw [hcomp] at hv₀N
  exact hu ⟨v₀, huniq (e v₀) hv₀N⟩

/-- For any elementary substructure $S \preceq_L M$ and any element $u \in M \setminus S$,
$u$ is not definable in $M$ over $S$. -/
theorem ElementarySubstructure.not_isDefinableElementOver_of_notMem
    (S : L.ElementarySubstructure M) {u : M} (hu : u ∉ (S : Set M)) :
    ¬ L.IsDefinableElementOver (S : Set M) u := by
  have hrange : Set.range S.subtype = (S : Set M) := Subtype.range_coe
  rw [← hrange] at hu ⊢
  exact S.subtype.not_isDefinableElementOver_range_of_notMem_range hu

/- `M`, `N`, and `lam` share universe `w` so that `L.IsLambdaSaturated N lam`,
`L.IsStronglyElementarilyHomogeneous N lam`, and `#(range e) < lam` are stated in `Cardinal.{w}`
without `Cardinal.lift`. -/
/-- If $e : M \hookrightarrow_e N$ is an elementary embedding into an $L$-structure $N$ (in the
same universe $w$) that is $\lambda$-saturated and strongly elementarily $\lambda$-homogeneous
with $\aleph_0 \le \lambda$ and $\#(\mathrm{range}(e)) < \lambda$, then for every
$u \in N \setminus \mathrm{range}(e)$ there exists an automorphism $\sigma \in \mathrm{Aut}_L(N)$
fixing $\mathrm{range}(e)$ pointwise such that $\sigma(u) \ne u$. -/
theorem ElementaryEmbedding.exists_aut_fixing_range_and_moving_of_notMem_range
    {N : Type w} [L.Structure N] (e : M ↪ₑ[L] N) {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam)
    (hsat : L.IsLambdaSaturated N lam) (hhom : L.IsStronglyElementarilyHomogeneous N lam)
    (hcard : #(Set.range e) < lam) {u : N} (hu : u ∉ Set.range e) :
    ∃ σ : N ≃[L] N, Set.EqOn σ id (Set.range e) ∧ σ u ≠ u := by
  have hndef : ¬ L.IsDefinableElementOver (Set.range e) u :=
    e.not_isDefinableElementOver_range_of_notMem_range hu
  obtain ⟨u', hu'_ne, htype⟩ :=
    hsat.exists_ne_and_sameTypeOver_of_not_isDefinableElementOver hlam hcard hndef
  let a : ↥(Set.range e) ⊕ PUnit.{w + 1} → N := Sum.elim Subtype.val (fun _ : PUnit.{w + 1} ↦ u)
  let b : ↥(Set.range e) ⊕ PUnit.{w + 1} → N := Sum.elim Subtype.val (fun _ : PUnit.{w + 1} ↦ u')
  obtain ⟨σ, hσ⟩ := isStronglyElementarilyHomogeneous_iff.mp hhom
    (mk_sum_punit_lt hlam hcard) a b (sameTypeOver_iff.mp htype).sumElim_const
  have hσu : σ u = u' := congr_fun hσ (Sum.inr PUnit.unit)
  exact ⟨σ, fun x hx ↦ congr_fun hσ (Sum.inl ⟨x, hx⟩), hσu ▸ hu'_ne⟩

/- `M` and `lam` share universe `w` so that `L.IsLambdaSaturated M lam`,
`L.IsStronglyElementarilyHomogeneous M lam`, and `#(S : Set M) < lam` are stated in `Cardinal.{w}`
without `Cardinal.lift`. -/
/-- If $S \preceq_L M$ is an elementary substructure of a $\lambda$-saturated and strongly
elementarily $\lambda$-homogeneous $L$-structure $M$ with $\aleph_0 \le \lambda$ and
$\#S < \lambda$, then for every $u \in M \setminus S$ there exists an automorphism
$\sigma \in \mathrm{Aut}_L(M)$ fixing $S$ pointwise such that $\sigma(u) \ne u$. -/
theorem ElementarySubstructure.exists_aut_fixing_and_moving_of_notMem
    (S : L.ElementarySubstructure M) {lam : Cardinal.{w}} (hlam : ℵ₀ ≤ lam)
    (hsat : L.IsLambdaSaturated M lam) (hhom : L.IsStronglyElementarilyHomogeneous M lam)
    (hcard : #(S : Set M) < lam) {u : M} (hu : u ∉ (S : Set M)) :
    ∃ σ : M ≃[L] M, Set.EqOn σ id (S : Set M) ∧ σ u ≠ u := by
  have hrange : Set.range S.subtype = (S : Set M) := Subtype.range_coe
  rw [← hrange] at hcard hu ⊢
  exact S.subtype.exists_aut_fixing_range_and_moving_of_notMem_range hlam hsat hhom hcard hu

end ExternalElementNonDefinability

end FirstOrder.Language

end HodgesSaturationCharacterization
