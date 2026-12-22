module

public import PaperLib.ModelTheory.Saturation.Defs
public import Mathlib.ModelTheory.DirectLimit

import PaperLib.ModelTheory.Saturation.Basic

/-!
# Directed $1$-Types, One-Step Diagram Extensions, and Elementary Direct Limits

This module formalizes directed finitely satisfiable $1$-types over parameter tuples, the
same-universe one-step diagram-compactness elementary extension realizing all finite-parameter
directed $1$-types simultaneously over an arbitrary first-order language $\mathcal{L}$, Tarski's
elementary chain theorem for `FirstOrder.Language.DirectLimit`, $\mathbb{N}$-indexed elementary
chains, and universe-lifting structure isomorphisms (`FirstOrder.Language.uliftStructure`,
`FirstOrder.Language.uliftStructureEquiv`).

## Main declarations

- `FirstOrder.Language.IsDirectedOneType`,
  `FirstOrder.Language.isLambdaSaturated_iff_forall_isDirectedOneType`: directed finitely
  satisfiable $1$-types over parameter tuples and the saturation characterization bridge.
- `FirstOrder.Language.OneStepExtension`, `FirstOrder.Language.oneStepEmbedding`,
  `FirstOrder.Language.exists_realize_oneStepExtension`: same-universe elementary extension
  realizing all directed $1$-types over finite parameter tuples without universe-bumping.
- `FirstOrder.Language.DirectLimit.ofElementary`, `FirstOrder.Language.natElementaryChain`:
  Tarski's elementary chain theorem for `FirstOrder.Language.DirectLimit` and $\mathbb{N}$-indexed
  elementary chains.
- `FirstOrder.Language.uliftStructure`, `FirstOrder.Language.uliftStructureEquiv`: induced
  $\mathcal{L}$-structure and canonical $\mathcal{L}$-isomorphism on `ULift`.
-/

@[expose] public section

section DirectedOneTypesOneStep

/- Explicit universes `u`, `v`, `w`, and `w'` allow `L : Language.{u, v}` to have arbitrary symbol
universes while keeping `FiniteDirectedOneType L M` and `OneStepExtension L M` inside the same
carrier universe `Type (max u v w)` without bumping to `max u v w + 1`. -/
universe u v w w'

open Cardinal Set

namespace FirstOrder.Language

variable {L : Language.{u, v}}

variable (L) in
/-- A set of formulas $p \subseteq L.\mathrm{Formula}\,(I \oplus \mathrm{Unit})$ is a *directed
finitely satisfiable $1$-type* over a parameter tuple $a : I \to M$
(`FirstOrder.Language.IsDirectedOneType`) if $\top \in p$, $p$ is closed under binary conjunction
$\sqcap$, and every formula $\varphi \in p$ is realized in $M$ over $a$ by some element $m \in M$.
-/
def IsDirectedOneType {M : Type w} [L.Structure M] {I : Type*}
    (a : I → M) (p : Set (L.Formula (I ⊕ Unit))) : Prop :=
  ⊤ ∈ p ∧ (∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p) ∧
    ∀ φ ∈ p, ∃ m : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ m))

variable (L) in
/-- Definitional equality for `FirstOrder.Language.IsDirectedOneType`. -/
lemma isDirectedOneType_def {M : Type w} [L.Structure M] {I : Type*}
    (a : I → M) (p : Set (L.Formula (I ⊕ Unit))) :
    L.IsDirectedOneType a p =
      (⊤ ∈ p ∧ (∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p) ∧
        ∀ φ ∈ p, ∃ m : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ m))) :=
  rfl

/-- Unfolding characterization of `FirstOrder.Language.IsDirectedOneType`. -/
@[grind =]
theorem isDirectedOneType_iff {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} :
    L.IsDirectedOneType a p ↔
      ⊤ ∈ p ∧ (∀ φ ∈ p, ∀ ψ ∈ p, φ ⊓ ψ ∈ p) ∧
        ∀ φ ∈ p, ∃ m : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) :=
  Iff.rfl

/-- Every directed $1$-type (`FirstOrder.Language.IsDirectedOneType`) contains $\top$. -/
lemma IsDirectedOneType.top_mem {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} (hp : L.IsDirectedOneType a p) :
    ⊤ ∈ p :=
  hp.1

/-- Every directed $1$-type (`FirstOrder.Language.IsDirectedOneType`) is closed under binary
conjunction $\sqcap$. -/
lemma IsDirectedOneType.inf_mem {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} (hp : L.IsDirectedOneType a p)
    {φ ψ : L.Formula (I ⊕ Unit)} (hφ : φ ∈ p) (hψ : ψ ∈ p) :
    φ ⊓ ψ ∈ p :=
  hp.2.1 φ hφ ψ hψ

/-- Every formula belonging to a directed $1$-type (`FirstOrder.Language.IsDirectedOneType`) over
$a : I \to M$ is realized in $M$ over $a$. -/
lemma IsDirectedOneType.exists_realize {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} (hp : L.IsDirectedOneType a p)
    {φ : L.Formula (I ⊕ Unit)} (hφ : φ ∈ p) :
    ∃ m : M, φ.Realize (Sum.elim a (fun _ : Unit ↦ m)) :=
  hp.2.2 φ hφ

/-- An $L$-structure $M$ is $\lambda$-saturated (`FirstOrder.Language.IsLambdaSaturated`) if and
only if every directed finitely satisfiable $1$-type (`FirstOrder.Language.IsDirectedOneType`)
over a parameter tuple $a : I \to M$ with $\#I < \lambda$ is realized in $M$. -/
theorem isLambdaSaturated_iff_forall_isDirectedOneType {M : Type w} [L.Structure M]
    {lam : Cardinal.{w}} :
    L.IsLambdaSaturated M lam ↔
      ∀ ⦃I : Type w⦄, #I < lam → ∀ (a : I → M) (p : Set (L.Formula (I ⊕ Unit))),
        L.IsDirectedOneType a p →
        ∃ c : M, ∀ φ ∈ p, φ.Realize (Sum.elim a (fun _ : Unit ↦ c)) := by
  rw [isLambdaSaturated_iff_forall_directed_one_type]
  exact ⟨fun h I hI a p hp ↦ h hI a p hp.top_mem hp.2.1 hp.2.2,
    fun h I hI a p htop hinf hsat ↦ h hI a p ⟨htop, hinf, hsat⟩⟩

/-- For any finite subset $s \subseteq p$ of a directed $1$-type $p$, there exists a single formula
$\varphi \in p$ semantically implying every $\psi \in s$ across all $L$-structures. -/
theorem IsDirectedOneType.exists_mem_imp_finset {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} (hp : L.IsDirectedOneType a p)
    (s : Finset (L.Formula (I ⊕ Unit))) (hs : (↑s : Set (L.Formula (I ⊕ Unit))) ⊆ p) :
    ∃ φ ∈ p, ∀ {N : Type w'} [L.Structure N] (v : I ⊕ Unit → N),
      φ.Realize v → ∀ ψ ∈ s, ψ.Realize v := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨⊤, hp.top_mem, fun _ _ ψ hψ ↦ False.elim (Finset.notMem_empty ψ hψ)⟩
  | insert χ t _ ih =>
    have hχ : χ ∈ p := hs (Finset.mem_insert_self χ t)
    obtain ⟨φ₀, hφ₀, himp⟩ := ih fun ψ hψ ↦ hs (Finset.mem_insert_of_mem hψ)
    refine ⟨χ ⊓ φ₀, hp.inf_mem hχ hφ₀, fun v hv ψ hψ ↦ ?_⟩
    rw [Formula.realize_inf] at hv
    rcases Finset.mem_insert.mp hψ with rfl | hψt
    · exact hv.1
    · exact himp v hv.2 ψ hψt

/-- Every finite subset $s \subseteq p$ of a directed $1$-type over $a : I \to M$ is
simultaneously realized in $M$ over $a$. -/
theorem IsDirectedOneType.exists_realize_finset {M : Type w} [L.Structure M] {I : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} (hp : L.IsDirectedOneType a p)
    (s : Finset (L.Formula (I ⊕ Unit))) (hs : (↑s : Set (L.Formula (I ⊕ Unit))) ⊆ p) :
    ∃ m : M, ∀ ψ ∈ s, ψ.Realize (Sum.elim a (fun _ : Unit ↦ m)) := by
  obtain ⟨φ, hφ, himp⟩ := hp.exists_mem_imp_finset s hs
  obtain ⟨m, hm⟩ := hp.exists_realize hφ
  exact ⟨m, fun ψ hψ ↦ himp (Sum.elim a (fun _ : Unit ↦ m)) hm ψ hψ⟩

/-- Pushing forward a directed $1$-type $p$ over $a : I \to M$ along a parameter equivalence
$e_I : I \simeq J$ yields a directed $1$-type over $a \circ e_I^{-1}$. -/
theorem IsDirectedOneType.image_relabel {M : Type w} [L.Structure M] {I J : Type*}
    {a : I → M} {p : Set (L.Formula (I ⊕ Unit))} (hp : L.IsDirectedOneType a p) (eI : I ≃ J) :
    L.IsDirectedOneType (a ∘ eI.symm) (Formula.relabel (Sum.map eI id) '' p) := by
  refine ⟨⟨⊤, hp.top_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨φ, hφ, rfl⟩ _ ⟨ψ, hψ, rfl⟩
    exact ⟨φ ⊓ ψ, hp.inf_mem hφ hψ, rfl⟩
  · rintro _ ⟨φ, hφ, rfl⟩
    obtain ⟨m, hm⟩ := hp.exists_realize hφ
    refine ⟨m, ?_⟩
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    have ha_eq : (a ∘ eI.symm) ∘ eI = a := by
      ext i
      simp
    rwa [ha_eq]

/-- Along any elementary embedding $e : M \hookrightarrow_e N$, a set of formulas $p$ is a directed
$1$-type over $e \circ a$ in $N$ if and only if $p$ is a directed $1$-type over $a$ in $M$. -/
theorem ElementaryEmbedding.isDirectedOneType_comp_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) {I : Type*}
    (a : I → M) (p : Set (L.Formula (I ⊕ Unit))) :
    L.IsDirectedOneType (e ∘ a) p ↔ L.IsDirectedOneType a p := by
  simp only [isDirectedOneType_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun φ _ ↦ ?_
  rw [← realize_ex_toBoundedFormula1, ← realize_ex_toBoundedFormula1]
  exact e.map_formula (toBoundedFormula1 φ).ex a

/-- Any elementary embedding $e : M \hookrightarrow_e N$ preserves and reflects nonemptiness of the
underlying carriers. -/
theorem ElementaryEmbedding.nonempty_iff {M : Type w} {N : Type w'}
    [L.Structure M] [L.Structure N] (e : M ↪ₑ[L] N) :
    Nonempty N ↔ Nonempty M := by
  refine ⟨fun ⟨y⟩ ↦ ?_, fun ⟨x⟩ ↦ ⟨e x⟩⟩
  let σ : L.Formula Empty := (⊤ : L.BoundedFormula Empty 1).ex
  have hN : σ.Realize (e ∘ default) := BoundedFormula.realize_ex.mpr ⟨y, by simp⟩
  obtain ⟨x, -⟩ := BoundedFormula.realize_ex.mp ((e.map_formula σ default).mp hN)
  exact ⟨x⟩

variable (L) in
/-- Bundled index type of all directed finitely satisfiable $1$-types over finite tuples
$a : \mathrm{Fin}\,n \to M$ in $M$, living in the same carrier universe as $M$. -/
def FiniteDirectedOneType (M : Type (max u v w)) [L.Structure M] :
    Type (max u v w) :=
  { q : Σ n : ℕ, (Fin n → M) × Set (L.Formula (Fin n ⊕ Unit)) //
    L.IsDirectedOneType q.2.1 q.2.2 }

variable (L) in
/-- Index subtype pairing each bundled finite-parameter directed $1$-type in
`FirstOrder.Language.FiniteDirectedOneType` with each formula $\varphi$ belonging to it. -/
def OneStepSentenceIdx (M : Type (max u v w)) [L.Structure M] :
    Type (max u v w) :=
  { r : Σ q : L.FiniteDirectedOneType M, L.Formula (Fin q.val.1 ⊕ Unit) // r.2 ∈ r.1.val.2.2 }

variable (L) in
/-- Term substitution assigning the parameter constants $c_{a_i}$ to `Fin` indices and the witness
constant $d_q$ to `Unit` inside the twice-expanded constant language over $M$ and
`FirstOrder.Language.FiniteDirectedOneType`. -/
def oneStepSubst (M : Type (max u v w)) [L.Structure M]
    (q : L.FiniteDirectedOneType M) :
    Fin q.val.1 ⊕ Unit → (L[[M]][[L.FiniteDirectedOneType M]]).Term Empty :=
  Sum.elim
    (fun i ↦ Constants.term (Sum.inl (L.con (q.val.2.1 i))))
    (fun _ ↦ Constants.term ((L[[M]]).con q))

variable (L) in
/-- Definitional equality for `FirstOrder.Language.oneStepSubst`. -/
lemma oneStepSubst_def (M : Type (max u v w)) [L.Structure M]
    (q : L.FiniteDirectedOneType M) :
    L.oneStepSubst M q =
      Sum.elim
        (fun i ↦ Constants.term (Sum.inl (L.con (q.val.2.1 i))))
        (fun _ ↦ Constants.term ((L[[M]]).con q)) :=
  rfl

variable (L) in
/-- Evaluation of `FirstOrder.Language.oneStepSubst` on a parameter index `Sum.inl i`. -/
@[simp, grind =]
lemma oneStepSubst_inl (M : Type (max u v w)) [L.Structure M]
    (q : L.FiniteDirectedOneType M) (i : Fin q.val.1) :
    L.oneStepSubst M q (Sum.inl i) = Constants.term (Sum.inl (L.con (q.val.2.1 i))) :=
  rfl

variable (L) in
/-- Evaluation of `FirstOrder.Language.oneStepSubst` on the witness variable `Sum.inr u`. -/
@[simp, grind =]
lemma oneStepSubst_inr (M : Type (max u v w)) [L.Structure M]
    (q : L.FiniteDirectedOneType M) (u : Unit) :
    L.oneStepSubst M q (Sum.inr u) = Constants.term ((L[[M]]).con q) :=
  rfl

variable (L) in
/-- Realization sentence $\varphi(c_{a_0}, \dots, c_{a_{n-1}}, d_q)$ for a finite-parameter
directed $1$-type $q$ and formula $\varphi$. -/
def oneStepSentence (M : Type (max u v w)) [L.Structure M]
    (q : L.FiniteDirectedOneType M) (φ : L.Formula (Fin q.val.1 ⊕ Unit)) :
    (L[[M]][[L.FiniteDirectedOneType M]]).Sentence :=
  (((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).onFormula
    ((L.lhomWithConstants M).onFormula φ)).subst (L.oneStepSubst M q)

variable (L) in
/-- Definitional equality for `FirstOrder.Language.oneStepSentence`. -/
lemma oneStepSentence_def (M : Type (max u v w)) [L.Structure M]
    (q : L.FiniteDirectedOneType M) (φ : L.Formula (Fin q.val.1 ⊕ Unit)) :
    L.oneStepSentence M q φ =
      (((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).onFormula
        ((L.lhomWithConstants M).onFormula φ)).subst (L.oneStepSubst M q) :=
  rfl

/-- Semantic evaluation of `FirstOrder.Language.oneStepSentence` in any compatible constant
expansion over $M$ and `FirstOrder.Language.FiniteDirectedOneType`. -/
theorem realize_oneStepSentence_iff (M : Type (max u v w)) [L.Structure M]
    (N : Type w') [L.Structure N] [FirstOrder.Language.Structure L[[M]] N]
    [(L.lhomWithConstants M).IsExpansionOn N]
    [(L[[M]][[L.FiniteDirectedOneType M]]).Structure N]
    [((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).IsExpansionOn N]
    (q : L.FiniteDirectedOneType M) (φ : L.Formula (Fin q.val.1 ⊕ Unit)) :
    N ⊨ L.oneStepSentence M q φ ↔
      φ.Realize (Sum.elim (fun i ↦ (L.con (q.val.2.1 i) : N))
        (fun _ : Unit ↦ ((L[[M]]).con q : N))) := by
  rw [oneStepSentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_subst,
    ← Formula.Realize, ((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).realize_onFormula,
    (L.lhomWithConstants M).realize_onFormula]
  refine Eq.to_iff (congr_arg φ.Realize ?_)
  ext (i | _)
  · simp only [oneStepSubst, Sum.elim_inl]
    let c : (L[[M]][[L.FiniteDirectedOneType M]]).Constants := Sum.inl (L.con (q.val.2.1 i))
    exact (@Term.realize_constants (L[[M]][[L.FiniteDirectedOneType M]]) N _ Empty c default).trans
      (withConstants_funMap_sumInl L[[M]] (M := N) (α := L.FiniteDirectedOneType M)
        (f := L.con (q.val.2.1 i)) (x := default))
  · simp [oneStepSubst]

variable (L) in
/-- Expanded diagram theory combining `FirstOrder.Language.elementaryDiagram` of $M$ with all
realization sentences `FirstOrder.Language.oneStepSentence`. -/
def oneStepTheory (M : Type (max u v w)) [L.Structure M] :
    (L[[M]][[L.FiniteDirectedOneType M]]).Theory :=
  ((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).onTheory (L.elementaryDiagram M) ∪
    range (fun r : L.OneStepSentenceIdx M ↦ L.oneStepSentence M r.val.1 r.val.2)

variable (L) in
/-- Definitional equality for `FirstOrder.Language.oneStepTheory`. -/
lemma oneStepTheory_def (M : Type (max u v w)) [L.Structure M] :
    L.oneStepTheory M =
      ((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).onTheory (L.elementaryDiagram M) ∪
        range (fun r : L.OneStepSentenceIdx M ↦ L.oneStepSentence M r.val.1 r.val.2) :=
  rfl

/-- For any nonempty $L$-structure $M$, `FirstOrder.Language.oneStepTheory` is finitely
satisfiable via interpreting finitely many witness constants simultaneously in $M$. -/
theorem isFinitelySatisfiable_oneStepTheory (M : Type (max u v w)) [L.Structure M] [Nonempty M] :
    (L.oneStepTheory M).IsFinitelySatisfiable := by
  intro T₀ hT₀
  classical
  let U := T₀.subtype (fun σ ↦
    σ ∈ range (fun r : L.OneStepSentenceIdx M ↦ L.oneStepSentence M r.val.1 r.val.2))
  let S : Finset (L.OneStepSentenceIdx M) := U.image (fun x ↦ Classical.choose x.property)
  have hfib : ∀ q : L.FiniteDirectedOneType M,
      ∃ m : M, ∀ r ∈ S, ∀ hq : r.val.1 = q,
        (hq ▸ r.val.2 : L.Formula (Fin q.val.1 ⊕ Unit)).Realize
          (Sum.elim q.val.2.1 (fun _ : Unit ↦ m)) := by
    intro q
    let Sq := S.subtype (fun r ↦ r.val.1 = q)
    let Fq : Finset (L.Formula (Fin q.val.1 ⊕ Unit)) :=
      Sq.image (fun x : { r : L.OneStepSentenceIdx M // r.val.1 = q } ↦ x.property ▸ x.val.val.2)
    have hFq_sub : (↑Fq : Set (L.Formula (Fin q.val.1 ⊕ Unit))) ⊆ q.val.2.2 := by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨⟨r, hq⟩, -, rfl⟩
      dsimp only at hq ⊢
      cases hq
      exact r.property
    obtain ⟨m, hm⟩ := q.property.exists_realize_finset Fq hFq_sub
    refine ⟨m, fun r hr hq ↦ hm (hq ▸ r.val.2) ?_⟩
    exact Finset.mem_image.mpr ⟨⟨r, hq⟩, Finset.mem_subtype.mpr hr, rfl⟩
  let w : L.FiniteDirectedOneType M → M := fun q ↦ Classical.choose (hfib q)
  let _ : (constantsOn (L.FiniteDirectedOneType M)).Structure M := constantsOn.structure w
  have hmod : M ⊨ (T₀ : (L[[M]][[L.FiniteDirectedOneType M]]).Theory) := by
    rw [Theory.model_iff]
    intro σ hσ
    rcases hT₀ hσ with hdiag | hrange
    · have hM_diag : M ⊨ ((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).onTheory
          (L.elementaryDiagram M) :=
        (LHom.onTheory_model _ _).mpr inferInstance
      exact hM_diag.realize_of_mem σ hdiag
    · let r : L.OneStepSentenceIdx M := Classical.choose hrange
      have hr_eq : L.oneStepSentence M r.val.1 r.val.2 = σ := Classical.choose_spec hrange
      have hr_mem : r ∈ S :=
        Finset.mem_image.mpr ⟨⟨σ, hrange⟩, Finset.mem_subtype.mpr hσ, rfl⟩
      rw [← hr_eq, L.realize_oneStepSentence_iff M M r.val.1 r.val.2]
      exact Classical.choose_spec (hfib r.val.1) r hr_mem rfl
  exact Theory.Model.isSatisfiable M

/-- For any nonempty $L$-structure $M$, `FirstOrder.Language.oneStepTheory` is satisfiable. -/
theorem isSatisfiable_oneStepTheory (M : Type (max u v w)) [L.Structure M] [Nonempty M] :
    (L.oneStepTheory M).IsSatisfiable :=
  Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr (L.isFinitelySatisfiable_oneStepTheory M)

variable (L) in
/-- Every $L$-structure $M$ in universe $\max(u, v, w)$ admits a same-universe bundled
$L$-structure `CategoryTheory.Bundled L.Structure` and an elementary embedding out of $M$ realizing
every directed $1$-type over a finite parameter tuple $a : \mathrm{Fin}\,n \to M$. -/
theorem exists_bundled_elementaryEmbedding_realize_fin (M : Type (max u v w)) [L.Structure M] :
    ∃ (N : CategoryTheory.Bundled.{max u v w} L.Structure) (e : M ↪ₑ[L] N),
      ∀ {n : ℕ} (a : Fin n → M) (p : Set (L.Formula (Fin n ⊕ Unit))),
        L.IsDirectedOneType a p →
        ∃ c : N, ∀ φ ∈ p, φ.Realize (Sum.elim (e ∘ a) (fun _ : Unit ↦ c)) := by
  by_cases hM : Nonempty M
  · obtain ⟨N₀⟩ := L.isSatisfiable_oneStepTheory M
    let N : Type (max u v w) := N₀.Carrier
    let _ : L[[M]].Structure N :=
      ((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).reduct N
    let sN : L.Structure N := (L.lhomWithConstants M).reduct N
    have _ : ((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).IsExpansionOn N :=
      ((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).isExpansionOn_reduct N
    have _ : (L.lhomWithConstants M).IsExpansionOn N :=
      (L.lhomWithConstants M).isExpansionOn_reduct N
    have _ : N ⊨ L.elementaryDiagram M :=
      (((L[[M]]).lhomWithConstants (L.FiniteDirectedOneType M)).onTheory_model
        (L.elementaryDiagram M)).mp (N₀.is_model.mono subset_union_left)
    let e : M ↪ₑ[L] N := ElementaryEmbedding.ofModelsElementaryDiagram L M N
    refine ⟨⟨N, sN⟩, e, fun {n} a p hp ↦ ?_⟩
    let q : L.FiniteDirectedOneType M := ⟨⟨n, a, p⟩, hp⟩
    refine ⟨((L[[M]]).con q : N), fun φ hφ ↦ ?_⟩
    have hmem : L.oneStepSentence M q φ ∈ L.oneStepTheory M := Or.inr ⟨⟨⟨q, φ⟩, hφ⟩, rfl⟩
    have hreal : N ⊨ L.oneStepSentence M q φ := N₀.is_model.realize_of_mem _ hmem
    rw [L.realize_oneStepSentence_iff M N q φ] at hreal
    exact hreal
  · refine ⟨⟨M, inferInstance⟩, ElementaryEmbedding.refl L M, fun a p hp ↦ ?_⟩
    obtain ⟨m, -⟩ := hp.exists_realize hp.top_mem
    exact False.elim (hM ⟨m⟩)

variable (L) in
/-- Same-universe one-step elementary extension carrier of an arbitrary $L$-structure $M$
realizing all directed $1$-types over finite parameter tuples in $M$. -/
def OneStepExtension (M : Type (max u v w)) [L.Structure M] :
    Type (max u v w) :=
  (Classical.choose (L.exists_bundled_elementaryEmbedding_realize_fin M)).α

/- Global `L.Structure` instance on `FirstOrder.Language.OneStepExtension`: `OneStepExtension` is a
fresh `def` (not an `abbrev`), so this instance introduces zero typeclass diamonds. -/
/-- Canonical $L$-structure on `FirstOrder.Language.OneStepExtension`. -/
noncomputable instance instStructureOneStepExtension (M : Type (max u v w)) [L.Structure M] :
    L.Structure (L.OneStepExtension M) :=
  (Classical.choose (L.exists_bundled_elementaryEmbedding_realize_fin M)).str

variable (L) in
/-- Canonical elementary embedding of $M$ into `FirstOrder.Language.OneStepExtension`. -/
noncomputable def oneStepEmbedding (M : Type (max u v w)) [L.Structure M] :
    M ↪ₑ[L] L.OneStepExtension M :=
  Classical.choose (Classical.choose_spec (L.exists_bundled_elementaryEmbedding_realize_fin M))

variable (L) in
/-- Definitional equality for `FirstOrder.Language.oneStepEmbedding`. -/
lemma oneStepEmbedding_def (M : Type (max u v w)) [L.Structure M] :
    L.oneStepEmbedding M =
      Classical.choose
        (Classical.choose_spec (L.exists_bundled_elementaryEmbedding_realize_fin M)) :=
  rfl

/-- `FirstOrder.Language.OneStepExtension` is nonempty if and only if $M$ is nonempty. -/
@[simp]
theorem nonempty_oneStepExtension_iff (M : Type (max u v w)) [L.Structure M] :
    Nonempty (L.OneStepExtension M) ↔ Nonempty M :=
  (L.oneStepEmbedding M).nonempty_iff

/-- Every directed $1$-type over $a : \mathrm{Fin}\,n \to M$ is realized in
`FirstOrder.Language.OneStepExtension` over `FirstOrder.Language.oneStepEmbedding` composed with
$a$. -/
theorem exists_realize_oneStepExtension_fin (M : Type (max u v w)) [L.Structure M] {n : ℕ}
    (a : Fin n → M) (p : Set (L.Formula (Fin n ⊕ Unit))) (hp : L.IsDirectedOneType a p) :
    ∃ c : L.OneStepExtension M,
      ∀ φ ∈ p, φ.Realize (Sum.elim (L.oneStepEmbedding M ∘ a) (fun _ : Unit ↦ c)) :=
  Classical.choose_spec
    (Classical.choose_spec (L.exists_bundled_elementaryEmbedding_realize_fin M)) a p hp

/-- Every directed $1$-type over a `Finite`-indexed tuple $a : I \to M$ (in any index universe) is
realized in `FirstOrder.Language.OneStepExtension` over `FirstOrder.Language.oneStepEmbedding`
composed with $a$. -/
theorem exists_realize_oneStepExtension (M : Type (max u v w)) [L.Structure M] {I : Type*}
    [Finite I] (a : I → M) (p : Set (L.Formula (I ⊕ Unit))) (hp : L.IsDirectedOneType a p) :
    ∃ c : L.OneStepExtension M,
      ∀ φ ∈ p, φ.Realize (Sum.elim (L.oneStepEmbedding M ∘ a) (fun _ : Unit ↦ c)) := by
  obtain ⟨n, ⟨eI⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨c, hc⟩ :=
    L.exists_realize_oneStepExtension_fin M (a ∘ eI.symm) _ (hp.image_relabel eI)
  refine ⟨c, fun φ hφ ↦ ?_⟩
  have hreal := hc (φ.relabel (Sum.map eI id)) ⟨φ, hφ, rfl⟩
  rw [Formula.realize_relabel, Sum.elim_comp_map] at hreal
  have ha_eq : (L.oneStepEmbedding M ∘ (a ∘ eI.symm)) ∘ eI = L.oneStepEmbedding M ∘ a := by
    ext i
    simp
  rwa [ha_eq] at hreal

end FirstOrder.Language

end DirectedOneTypesOneStep

section ElementaryDirectLimits

/- Explicit universes `u`, `v`, and `w` allow `L : Language.{u, v}` to have arbitrary symbol
universes independently of the stage carrier universe `Type w`. -/
universe u v w

namespace FirstOrder.Language.DirectLimit

variable {L : Language.{u, v}} {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]

/-- **Tarski's Elementary Chain Lemma for Direct Limits**: In a directed system of $L$-structures
$(G_i)_{i \in \iota}$ whose transition maps are elementary embeddings, every stage map
`FirstOrder.Language.DirectLimit.of` into `FirstOrder.Language.DirectLimit` preserves bounded
formulas with empty free variables. -/
theorem realize_boundedFormula_of_elementary (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding] :
    ∀ (n : ℕ) (φ : L.BoundedFormula Empty n) (i : ι) (xs : Fin n → G i),
      φ.Realize default
          (DirectLimit.of L ι G (fun i j h ↦ (f i j h).toEmbedding) i ∘ xs) ↔
        φ.Realize default xs := by
  let f' : ∀ i j, i ≤ j → G i ↪[L] G j := fun i j h ↦ (f i j h).toEmbedding
  intro n φ
  induction φ with
  | falsum => intros; rfl
  | equal t₁ t₂ =>
    intro i xs
    let g := DirectLimit.of L ι G f' i
    simp only [BoundedFormula.Realize]
    rw [← Unique.eq_default (g ∘ default), ← Sum.comp_elim,
      HomClass.realize_term, HomClass.realize_term, g.injective.eq_iff]
  | rel R ts =>
    intro i xs
    let g := DirectLimit.of L ι G f' i
    simp only [BoundedFormula.Realize]
    rw [← Unique.eq_default (g ∘ default), ← Sum.comp_elim]
    have hterm : (fun k ↦ (ts k).realize (g ∘ Sum.elim default xs)) =
        g ∘ fun k ↦ (ts k).realize (Sum.elim default xs) :=
      funext fun _ ↦ HomClass.realize_term g
    rw [hterm]
    exact g.map_rel R (fun k ↦ (ts k).realize (Sum.elim default xs))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro i xs
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_imp, ih₁ i xs, ih₂ i xs]
  | all φ ih =>
    intro i xs
    simp only [BoundedFormula.realize_all]
    refine ⟨fun h a ↦ ?_, fun h z ↦ ?_⟩
    · have h' := h (DirectLimit.of L ι G f' i a)
      rw [← Fin.comp_snoc] at h'
      exact (ih i (Fin.snoc xs a)).mp h'
    · refine DirectLimit.inductionOn z fun j a ↦ ?_
      obtain ⟨k, hik, hjk⟩ := directed_of (· ≤ ·) i j
      have hall_i : φ.all.Realize (default : Empty → G i) xs := BoundedFormula.realize_all.mpr h
      have hmap := (f i k hik).map_boundedFormula φ.all default xs
      rw [Unique.eq_default (f i k hik ∘ default)] at hmap
      have hall_k : φ.all.Realize (default : Empty → G k) (f i k hik ∘ xs) := hmap.mpr hall_i
      have hφ_k : φ.Realize default (Fin.snoc (f i k hik ∘ xs) (f j k hjk a)) :=
        BoundedFormula.realize_all.mp hall_k (f j k hjk a)
      have hφ_lim := (ih k (Fin.snoc (f i k hik ∘ xs) (f j k hjk a))).mpr hφ_k
      have hsnoc :
          DirectLimit.of L ι G f' k ∘ Fin.snoc (f i k hik ∘ xs) (f j k hjk a) =
            Fin.snoc (DirectLimit.of L ι G f' i ∘ xs) (DirectLimit.of L ι G f' j a) := by
        ext m
        refine Fin.lastCases ?_ (fun m₀ ↦ ?_) m
        · rw [Function.comp_apply, Fin.snoc_last, Fin.snoc_last]
          exact DirectLimit.of_f (f := f') (hij := hjk)
        · rw [Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply,
            Function.comp_apply]
          exact DirectLimit.of_f (f := f') (hij := hik)
      rwa [hsnoc] at hφ_lim

variable (L ι) in
/-- **Tarski's Elementary Chain Theorem for Direct Limits**: The canonical stage embedding of $G_i$
into `FirstOrder.Language.DirectLimit` for a directed system of elementary embeddings is an
elementary embedding. -/
noncomputable def ofElementary (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding] (i : ι) :
    G i ↪ₑ[L] Language.DirectLimit G (fun i j h ↦ (f i j h).toEmbedding) where
  toFun := DirectLimit.of L ι G (fun i j h ↦ (f i j h).toEmbedding) i
  map_formula' n φ x := by
    refine (φ.realize_relabel_sumInr (v := default)).symm.trans
      (Iff.trans ?_ (φ.realize_relabel_sumInr (v := default)))
    exact realize_boundedFormula_of_elementary G f n (BoundedFormula.relabel Sum.inr φ) i x

/-- Function coercion of `FirstOrder.Language.DirectLimit.ofElementary` agrees with
`FirstOrder.Language.DirectLimit.of`. -/
@[simp]
theorem coe_ofElementary (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding] (i : ι) :
    ⇑(ofElementary L ι G f i) =
      ⇑(DirectLimit.of L ι G (fun i j h ↦ (f i j h).toEmbedding) i) :=
  rfl

/-- Pointwise evaluation of `FirstOrder.Language.DirectLimit.ofElementary` in terms of
`FirstOrder.Language.DirectLimit.of`. -/
theorem ofElementary_apply (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding] (i : ι) (x : G i) :
    ofElementary L ι G f i x =
      DirectLimit.of L ι G (fun i j h ↦ (f i j h).toEmbedding) i x :=
  rfl

/-- Compatibility of `FirstOrder.Language.DirectLimit.ofElementary` with the transition elementary
embeddings $f_{i, j}$. -/
theorem ofElementary_f (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding]
    {i j : ι} (hij : i ≤ j) (x : G i) :
    ofElementary L ι G f j (f i j hij x) = ofElementary L ι G f i x :=
  DirectLimit.of_f (f := fun i j h ↦ (f i j h).toEmbedding) (hij := hij)

/-- Every `Finite`-indexed tuple in an elementary direct limit factors through a single stage
`FirstOrder.Language.DirectLimit.ofElementary`. -/
theorem exists_tuple_ofElementary {α : Type*} [Finite α] (G : ι → Type w) [∀ i, L.Structure (G i)]
    (f : ∀ i j, i ≤ j → G i ↪ₑ[L] G j)
    [DirectedSystem G fun i j h ↦ (f i j h).toEmbedding]
    (x : α → Language.DirectLimit G (fun i j h ↦ (f i j h).toEmbedding)) :
    ∃ (i : ι) (y : α → G i), ofElementary L ι G f i ∘ y = x := by
  obtain ⟨i, y, rfl⟩ :=
    DirectLimit.exists_quotient_mk'_sigma_mk'_eq G (fun i j h ↦ (f i j h).toEmbedding) x
  exact ⟨i, y, rfl⟩

end FirstOrder.Language.DirectLimit

end ElementaryDirectLimits

section NatElementaryChain

/- Explicit universes `u`, `v`, and `w` allow `L : Language.{u, v}` to have arbitrary symbol
universes independently of the stage carrier universe `Type w`. -/
universe u v w

namespace FirstOrder.Language

variable {L : Language.{u, v}}

/-- Transition elementary embeddings $G_i \hookrightarrow_e G_j$ ($i \le j$) generated by composing
an $\mathbb{N}$-indexed sequence of step elementary embeddings
$e_k : G_k \hookrightarrow_e G_{k+1}$.
-/
def natElementaryChain {G : ℕ → Type w} [∀ k, L.Structure (G k)]
    (e : ∀ k, G k ↪ₑ[L] G (k + 1)) (i : ℕ) : ∀ j, i ≤ j → G i ↪ₑ[L] G j
  | 0, h => by
    obtain rfl := Nat.eq_zero_of_le_zero h
    exact ElementaryEmbedding.refl L (G 0)
  | j + 1, h =>
    if hij : i ≤ j then (e j).comp (natElementaryChain e i j hij)
    else by
      obtain rfl : i = j + 1 := by omega
      exact ElementaryEmbedding.refl L (G (j + 1))

/-- Evaluating `FirstOrder.Language.natElementaryChain` along $i \le i$ yields the identity
elementary embedding `FirstOrder.Language.ElementaryEmbedding.refl`. -/
@[simp, grind =]
lemma natElementaryChain_self {G : ℕ → Type w} [∀ k, L.Structure (G k)]
    (e : ∀ k, G k ↪ₑ[L] G (k + 1)) (i : ℕ) :
    natElementaryChain e i i le_rfl = ElementaryEmbedding.refl L (G i) := by
  cases i with
  | zero => rfl
  | succ j =>
    simp only [natElementaryChain]
    rw [dite_eq_right_iff]
    intro hij
    omega

/-- Successor step unfolding for `FirstOrder.Language.natElementaryChain` when $i \le j$. -/
lemma natElementaryChain_succ {G : ℕ → Type w} [∀ k, L.Structure (G k)]
    (e : ∀ k, G k ↪ₑ[L] G (k + 1)) {i j : ℕ} (hij : i ≤ j) :
    natElementaryChain e i (j + 1) (Nat.le_succ_of_le hij) =
      (e j).comp (natElementaryChain e i j hij) := by
  simp only [natElementaryChain, hij, ↓reduceDIte]

/-- Functorial composition law for `FirstOrder.Language.natElementaryChain` across $i \le j \le k$.
-/
lemma natElementaryChain_comp {G : ℕ → Type w} [∀ k, L.Structure (G k)]
    (e : ∀ k, G k ↪ₑ[L] G (k + 1)) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    (natElementaryChain e j k hjk).comp (natElementaryChain e i j hij) =
      natElementaryChain e i k (hij.trans hjk) := by
  induction k with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hjk
    obtain rfl := Nat.eq_zero_of_le_zero hij
    rfl
  | succ k ih =>
    by_cases hjk' : j ≤ k
    · rw [natElementaryChain_succ e hjk', natElementaryChain_succ e (hij.trans hjk'),
        ElementaryEmbedding.comp_assoc, ih hjk']
    · obtain rfl : j = k + 1 := by omega
      ext x
      simp [natElementaryChain_self]

/- `natElementaryChain e` is a concrete recursive family on `ℕ`, so this `DirectedSystem` instance
is direct and cycle-free. -/
/-- Any $\mathbb{N}$-indexed sequence of elementary embeddings $e_k : G_k \hookrightarrow_e G_{k+1}$
forms a `DirectedSystem` via `FirstOrder.Language.natElementaryChain`. -/
instance instDirectedSystemNatElementaryChain {G : ℕ → Type w} [∀ k, L.Structure (G k)]
    (e : ∀ k, G k ↪ₑ[L] G (k + 1)) :
    DirectedSystem G fun i j h ↦ (natElementaryChain e i j h).toEmbedding where
  map_self {_} x := by simp
  map_map {_ _ _} hij hjk x := DFunLike.congr_fun (natElementaryChain_comp e hij hjk) x

end FirstOrder.Language

end NatElementaryChain

section ULiftStructure

/- Explicit universe order `u v w w'` gives `uliftStructure` and `uliftStructureEquiv` the canonical
parameter list `.{u, v, w, w'}`. -/
universe u v w w'

namespace FirstOrder.Language

/- `@[instance_reducible]` rather than a global `instance` on `ULift` prevents typeclass diamonds
with algebraic structures on `ULift R` (such as `Ring (ULift R)` inducing
`Language.ring.Structure (ULift R)`). -/
/-- Induced $L$-structure on `ULift` transferred from $M$ along `Equiv.ulift`. -/
@[instance_reducible]
def uliftStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    L.Structure (ULift.{w'} M) :=
  (_root_.Equiv.ulift (α := M)).symm.inducedStructure

/-- Definitional equality for `FirstOrder.Language.uliftStructure`. -/
lemma uliftStructure_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    uliftStructure.{u, v, w, w'} L M = (_root_.Equiv.ulift (α := M)).symm.inducedStructure :=
  rfl

/-- Canonical $L$-isomorphism between $M$ and `ULift` with respect to
`FirstOrder.Language.uliftStructure`. -/
def uliftStructureEquiv (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    @Language.Equiv L M (ULift.{w'} M) _ (L.uliftStructure M) :=
  (_root_.Equiv.ulift (α := M)).symm.inducedStructureEquiv

/-- Definitional equality for `FirstOrder.Language.uliftStructureEquiv`. -/
lemma uliftStructureEquiv_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    uliftStructureEquiv.{u, v, w, w'} L M =
      (_root_.Equiv.ulift (α := M)).symm.inducedStructureEquiv :=
  rfl

/-- Forward evaluation of `FirstOrder.Language.uliftStructureEquiv` equals `ULift.up`. -/
@[simp, grind =]
lemma uliftStructureEquiv_apply (L : Language.{u, v}) (M : Type w) [L.Structure M] (x : M) :
    uliftStructureEquiv.{u, v, w, w'} L M x = ULift.up x :=
  rfl

/-- Inverse evaluation of `FirstOrder.Language.uliftStructureEquiv` equals `ULift.down`. -/
@[simp, grind =]
lemma uliftStructureEquiv_symm_apply (L : Language.{u, v}) (M : Type w) [L.Structure M]
    (x : ULift.{w'} M) :
    (@Language.Equiv.symm L M (ULift.{w'} M) _ (L.uliftStructure M)
      (uliftStructureEquiv.{u, v, w, w'} L M)) x = x.down :=
  rfl

end FirstOrder.Language

end ULiftStructure
