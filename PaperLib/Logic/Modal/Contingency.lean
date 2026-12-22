module

public import PaperLib.Logic.Modal.Bisimulation
public import PaperLib.Logic.Modal.Correspondence

/-!
# Contingency Logic, Endpoint Reflexivization, and Delta-Bisimulations

This module develops propositional contingency and non-contingency modal logic
$\mathcal{L}_\nabla(K)$ directly on Mathlib's homogeneous binary-relation carrier `SetRel` over an
arbitrary propositional-variable type $K$:
- The relational contingency operator `SetRel.contingent` ($\nabla_R(X)$), complement symmetry,
  intersection subadditivity, Kuhn's disjunction inclusion, the reflexive contingency inclusion,
  downward persistence of non-contingency and $\nabla_R(\nabla_R(X)) \subseteq \nabla_R(X)$ on
  transitive frames, and higher-order contingency collapse $\nabla_R^m(X) = \nabla_R^n(X)$ ($m, n
  \ge 2$) on reflexive-transitive ($\mathbf{S4}$) frames.
- Humberstone's endpoint reflexivization `SetRel.reflexivizeEndpoints` ($R^{\mathrm{end}}$), which
  renders any frame serial while preserving $\nabla_R$ and $\mathcal{L}_\nabla$-satisfaction and
  frame validity, alongside the reflexive closure `SetRel.reflClosure` ($R^{\mathrm{refl}}$) and its
  preservation of transitivity.
- Syntax and Tarskian semantics of $\mathcal{L}_\nabla(K)$ (`ContingencyFormula`,
  `ContingencyFormula.truthSet`, `ContingencyFormula.Satisfies`, `ContingencyFormula.ValidInModel`,
  `ContingencyFormula.ValidOnFrame`), the truth-preserving embedding
  `ContingencyFormula.toModalFormula` into `ModalFormula`, disjoint-union invariance, and semantic
  frame validities for the Montgomery--Routley, Kuhn, Humberstone, and Zolin axioms.
- Single-frame and cross-frame $\Delta$-bisimulations and $\Delta$-bisimilarity
  (`SetRel.IsDeltaBisimulation`, `SetRel.DeltaBisimilar`, `SetRel.DeltaBisimilarBetween`) following
  Fan, Wang, and van Ditmarsch, bridges from Kripke bisimulations, invariance of
  $\mathcal{L}_\nabla(K)$-satisfaction, and strict separation of $\Delta$-bisimilarity from Kripke
  bisimilarity via $\Box p_k$.

## Main declarations

- `SetRel.contingent`, `SetRel.contingent_compl`, `SetRel.contingent_inter_subset`,
  `SetRel.contingent_union_inter_compl_union_subset`,
  `SetRel.inter_contingent_union_subset_of_isRefl`, `SetRel.not_mem_contingent_of_isTrans`,
  `SetRel.contingent_contingent_subset_of_isTrans`,
  `SetRel.contingent_contingent_contingent_eq_of_isRefl_of_isTrans`,
  `SetRel.iterate_contingent_eq_of_isRefl_of_isTrans`: relational contingency operator and laws.
- `SetRel.reflexivizeEndpoints`, `SetRel.isSerial_reflexivizeEndpoints`,
  `SetRel.reflexivizeEndpoints_contingent`, `SetRel.reflClosure`, `SetRel.isRefl_reflClosure`,
  `SetRel.isTrans_reflClosure`: Humberstone's endpoint reflexivization and reflexive closure.
- `ContingencyFormula`, `ContingencyFormula.truthSet`, `ContingencyFormula.Satisfies`,
  `ContingencyFormula.ValidInModel`, `ContingencyFormula.ValidOnFrame`,
  `ContingencyFormula.toModalFormula`, `ContingencyFormula.satisfies_toModalFormula_iff`,
  `ContingencyFormula.satisfies_reflexivizeEndpoints_iff`: contingency syntax, semantics, classical
  modal translation, and endpoint-reflexivization invariance.
- `SetRel.IsDeltaBisimulation`, `SetRel.DeltaBisimilar`, `SetRel.DeltaBisimilarBetween`,
  `SetRel.IsDeltaBisimulation.satisfies_contingencyFormula_iff`,
  `SetRel.DeltaBisimilarBetween.satisfies_contingencyFormula_iff`,
  `SetRel.exists_deltaBisimilarBetween_not_bisimilarBetween`: $\Delta$-bisimulations,
  $\mathcal{L}_\nabla$-invariance, and separation from Kripke bisimilarity.

## References

* Montgomery & Routley (1966), Contingency and non-contingency bases for normal modal logics,
  Logique et Analyse — mentioned only by surnames in docstring; missing full citation and JSONL
  metadata.
* Kuhn (1995), Minimal non-contingency logic, Notre Dame Journal of Formal Logic — mentioned
  only by surname in docstring; missing full citation and JSONL metadata.
* Humberstone (1995), The logic of non-contingency, Notre Dame Journal of Formal Logic —
  mentioned only by surname in docstring; missing full citation and JSONL metadata.
* Fan, Wang, & van Ditmarsch (2015), Contingency and knowing whether, Review of Symbolic Logic —
  mentioned only by surnames in docstring; missing full citation and JSONL metadata.
* Jie Fan, *Axiomatizing Rumsfeld Ignorance*, arXiv:2507.17776 (2025) (source licensed under CC0
  1.0).
-/

@[expose] public section

section RelationalContingencyAndClosures
/- Explicit universe variable `w` keeps world carriers `W : Type w` universe-polymorphic. -/
universe w
namespace SetRel

variable {W : Type w} {R : SetRel W W} {X Y Z : Set W}

/-- Relational contingency set $\nabla_R(X)$ of worlds possessing both an $R$-successor in $X$ and
an $R$-successor outside $X$. -/
def contingent (R : SetRel W W) (X : Set W) : Set W :=
  {w : W | (∃ t : W, (w, t) ∈ R ∧ t ∈ X) ∧ (∃ u : W, (w, u) ∈ R ∧ u ∉ X)}

/-- Definitional expansion of `SetRel.contingent`. -/
lemma contingent_def (R : SetRel W W) (X : Set W) :
    R.contingent X =
      {w : W | (∃ t : W, (w, t) ∈ R ∧ t ∈ X) ∧ (∃ u : W, (w, u) ∈ R ∧ u ∉ X)} := rfl

/-- Membership characterization for `SetRel.contingent`. -/
@[simp, grind =] theorem mem_contingent_iff {R : SetRel W W} {X : Set W} {w : W} :
    w ∈ R.contingent X ↔
      (∃ t : W, (w, t) ∈ R ∧ t ∈ X) ∧ (∃ u : W, (w, u) ∈ R ∧ u ∉ X) := Iff.rfl

/-- Relational monotonicity of `SetRel.contingent`: enlarging $R$ enlarges $\nabla_R(X)$. -/
theorem contingent_mono_rel {R₁ R₂ : SetRel W W} (h : R₁ ⊆ R₂) (X : Set W) :
    R₁.contingent X ⊆ R₂.contingent X :=
  fun _ ⟨⟨t, hwt, ht⟩, ⟨u, hwu, hu⟩⟩ ↦ ⟨⟨t, h hwt, ht⟩, ⟨u, h hwu, hu⟩⟩

/-- Every subset has empty contingency set under the empty accessibility relation. -/
@[simp] theorem empty_contingent (X : Set W) : (∅ : SetRel W W).contingent X = ∅ := by ext w; simp

/-- Every subset has empty contingency set under the diagonal identity relation `SetRel.id`. -/
@[simp] theorem id_contingent (X : Set W) : (SetRel.id : SetRel W W).contingent X = ∅ := by
  ext w; simp

/-- The empty set is nowhere contingent under any accessibility relation. -/
@[simp] theorem contingent_empty (R : SetRel W W) : R.contingent ∅ = ∅ := by ext w; simp

/-- The universal set `Set.univ` is nowhere contingent under any accessibility relation. -/
@[simp] theorem contingent_univ (R : SetRel W W) : R.contingent Set.univ = ∅ := by ext w; simp

/-- Complement symmetry of relational contingency: $\nabla_R(W \setminus X) = \nabla_R(X)$. -/
@[simp, grind =] theorem contingent_compl (R : SetRel W W) (X : Set W) :
    R.contingent Xᶜ = R.contingent X := by
  ext w; simp only [mem_contingent_iff, Set.mem_compl_iff, Classical.not_not, and_comm]

/-- Intersection subadditivity of relational contingency:
$\nabla_R(X \cap Y) \subseteq \nabla_R(X) \cup \nabla_R(Y)$. -/
theorem contingent_inter_subset : R.contingent (X ∩ Y) ⊆ R.contingent X ∪ R.contingent Y := by
  rintro w ⟨⟨t, hwt, htX, htY⟩, ⟨u, hwu, huXY⟩⟩
  by_cases huX : u ∈ X
  · exact Or.inr ⟨⟨t, hwt, htY⟩, ⟨u, hwu, fun huY ↦ huXY ⟨huX, huY⟩⟩⟩
  · exact Or.inl ⟨⟨t, hwt, htX⟩, ⟨u, hwu, huX⟩⟩

/-- Kuhn's disjunction inclusion for relational contingency:
$\nabla_R(X \cup Y) \cap \nabla_R(X^c \cup Z) \subseteq \nabla_R(X)$. -/
theorem contingent_union_inter_compl_union_subset :
    R.contingent (X ∪ Y) ∩ R.contingent (Xᶜ ∪ Z) ⊆ R.contingent X := by
  rintro w ⟨⟨_, ⟨u, hwu, huXY⟩⟩, ⟨_, ⟨t, hwt, htXcZ⟩⟩⟩
  refine ⟨⟨t, hwt, ?_⟩, ⟨u, hwu, fun huX ↦ huXY (Or.inl huX)⟩⟩
  by_contra htX
  exact htXcZ (Or.inl htX)

/-- Reflexive contingency inclusion: on a reflexive frame,
$X \cap \nabla_R(X \cup Y) \subseteq \nabla_R(X)$. -/
theorem inter_contingent_union_subset_of_isRefl [R.IsRefl] :
    X ∩ R.contingent (X ∪ Y) ⊆ R.contingent X := by
  rintro w ⟨hwX, ⟨_, ⟨u, hwu, huXY⟩⟩⟩
  exact ⟨⟨w, R.refl w, hwX⟩, ⟨u, hwu, fun huX ↦ huXY (Or.inl huX)⟩⟩

/-- Downward persistence of non-contingency along a transitive accessibility relation: if
$(w, v) \in R$ and $w \notin \nabla_R(X)$, then $v \notin \nabla_R(X)$. -/
theorem not_mem_contingent_of_isTrans [R.IsTrans] {w v : W}
    (hwv : (w, v) ∈ R) (hw : w ∉ R.contingent X) : v ∉ R.contingent X := by
  rintro ⟨⟨t, hvt, htX⟩, ⟨u, hvu, huX⟩⟩
  exact hw ⟨⟨t, R.trans hwv hvt, htX⟩, ⟨u, R.trans hwv hvu, huX⟩⟩

/-- Transitive second-order contingency inclusion: on a transitive frame,
$\nabla_R(\nabla_R(X)) \subseteq \nabla_R(X)$. -/
theorem contingent_contingent_subset_of_isTrans [R.IsTrans] :
    R.contingent (R.contingent X) ⊆ R.contingent X := by
  rintro w ⟨⟨v, hwv, hv⟩, _⟩
  by_contra hw
  exact not_mem_contingent_of_isTrans hwv hw hv

/-- Third-order contingency collapse on reflexive-transitive ($\mathbf{S4}$) frames:
$\nabla_R(\nabla_R(\nabla_R(X))) = \nabla_R(\nabla_R(X))$. -/
theorem contingent_contingent_contingent_eq_of_isRefl_of_isTrans [R.IsRefl] [R.IsTrans] :
    R.contingent (R.contingent (R.contingent X)) = R.contingent (R.contingent X) := by
  refine Set.Subset.antisymm contingent_contingent_subset_of_isTrans fun w hw ↦ ?_
  have ⟨_, ⟨u, hwu, hu⟩⟩ := hw
  exact ⟨⟨w, R.refl w, hw⟩,
    ⟨u, hwu, fun hu2 ↦ hu (contingent_contingent_subset_of_isTrans hu2)⟩⟩

private lemma iterate_contingent_add_two_eq_of_isRefl_of_isTrans [R.IsRefl] [R.IsTrans]
    (k : ℕ) (X : Set W) :
    (R.contingent)^[k + 2] X = R.contingent (R.contingent X) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.succ_add, Function.iterate_succ_apply', ih,
      contingent_contingent_contingent_eq_of_isRefl_of_isTrans]

/-- Higher-order contingency collapse on reflexive-transitive ($\mathbf{S4}$) frames: for all
$m, n \ge 2$, $\nabla_R^m(X) = \nabla_R^n(X)$. -/
theorem iterate_contingent_eq_of_isRefl_of_isTrans [R.IsRefl] [R.IsTrans] {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (X : Set W) :
    (R.contingent)^[m] X = (R.contingent)^[n] X := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [iterate_contingent_add_two_eq_of_isRefl_of_isTrans,
    iterate_contingent_add_two_eq_of_isRefl_of_isTrans]

/-- Humberstone's endpoint reflexivization $R^{\mathrm{end}} = R \cup \{(w, w) \mid
\mathrm{succ}_R(w) = \emptyset\}$, adjoining self-loops exclusively at $R$-dead ends. -/
def reflexivizeEndpoints (R : SetRel W W) : SetRel W W :=
  R ∪ {p : W × W | p.1 = p.2 ∧ R.succ p.1 = ∅}

/-- Definitional expansion of `SetRel.reflexivizeEndpoints`. -/
lemma reflexivizeEndpoints_def (R : SetRel W W) :
    R.reflexivizeEndpoints = R ∪ {p : W × W | p.1 = p.2 ∧ R.succ p.1 = ∅} := rfl

/-- Membership characterization for `SetRel.reflexivizeEndpoints`. -/
@[simp, grind =] theorem mem_reflexivizeEndpoints_iff {R : SetRel W W} {w v : W} :
    (w, v) ∈ R.reflexivizeEndpoints ↔ (w, v) ∈ R ∨ w = v ∧ R.succ w = ∅ := Iff.rfl

/-- Every relation is contained in its endpoint reflexivization `R.reflexivizeEndpoints`. -/
theorem subset_reflexivizeEndpoints : R ⊆ R.reflexivizeEndpoints := Set.subset_union_left

/-- Humberstone's endpoint reflexivization `R.reflexivizeEndpoints` is always serial. -/
theorem isSerial_reflexivizeEndpoints : R.reflexivizeEndpoints.IsSerial := by
  rw [isSerial_iff]
  intro w
  rcases Set.eq_empty_or_nonempty (R.succ w) with hempty | ⟨v, hv⟩
  · exact ⟨w, Or.inr ⟨rfl, hempty⟩⟩
  · exact ⟨v, Or.inl (mem_succ_iff.mp hv)⟩

/-- Endpoint reflexivization is contained in every reflexive superset of $R$. -/
theorem reflexivizeEndpoints_subset_of_isRefl {S : SetRel W W} [S.IsRefl] (h : R ⊆ S) :
    R.reflexivizeEndpoints ⊆ S := by
  rintro ⟨w, v⟩ hp
  rcases mem_reflexivizeEndpoints_iff.mp hp with hwv | ⟨rfl, -⟩
  · exact h hwv
  · exact S.refl w

/-- Endpoint reflexivization preserves the relational contingency operator identically:
$\nabla_{R^{\mathrm{end}}}(X) = \nabla_R(X)$. -/
@[simp, grind =] theorem reflexivizeEndpoints_contingent (R : SetRel W W) (X : Set W) :
    R.reflexivizeEndpoints.contingent X = R.contingent X := by
  refine Set.Subset.antisymm ?_ (contingent_mono_rel subset_reflexivizeEndpoints X)
  rintro w ⟨⟨t, hwt, htX⟩, ⟨u, hwu, huX⟩⟩
  rw [mem_reflexivizeEndpoints_iff] at hwt hwu
  rcases hwt with hwt | ⟨rfl, hempty⟩
  · rcases hwu with hwu | ⟨-, hempty⟩
    · exact ⟨⟨t, hwt, htX⟩, ⟨u, hwu, huX⟩⟩
    · exact False.elim (hempty ▸ mem_succ_iff.mpr hwt : t ∈ (∅ : Set W))
  · rcases hwu with hwu | ⟨rfl, -⟩
    · exact False.elim (hempty ▸ mem_succ_iff.mpr hwu : u ∈ (∅ : Set W))
    · exact False.elim (huX htX)

/-- Reflexive closure $R^{\mathrm{refl}} = R \cup \mathrm{id}_W$ of a homogeneous binary relation.
-/
def reflClosure (R : SetRel W W) : SetRel W W := R ∪ SetRel.id

/-- Definitional expansion of `SetRel.reflClosure`. -/
lemma reflClosure_def (R : SetRel W W) : R.reflClosure = R ∪ SetRel.id := rfl

/-- Membership characterization for `SetRel.reflClosure`. -/
@[simp, grind =] theorem mem_reflClosure_iff {R : SetRel W W} {w v : W} :
    (w, v) ∈ R.reflClosure ↔ (w, v) ∈ R ∨ w = v := Iff.rfl

/-- Every homogeneous relation is contained in its reflexive closure `R.reflClosure`. -/
theorem subset_reflClosure : R ⊆ R.reflClosure := Set.subset_union_left

/-- The reflexive closure `R.reflClosure` is reflexive. -/
instance isRefl_reflClosure : R.reflClosure.IsRefl := ⟨fun _ ↦ Or.inr rfl⟩

/-- Minimality of `R.reflClosure` below any reflexive superset $S \supseteq R$. -/
theorem reflClosure_subset_of_isRefl {S : SetRel W W} [S.IsRefl] (h : R ⊆ S) :
    R.reflClosure ⊆ S := by
  rintro ⟨w, v⟩ hp
  rcases mem_reflClosure_iff.mp hp with hwv | rfl
  · exact h hwv
  · exact S.refl w

/-- Monotonicity of `SetRel.reflClosure` with respect to relation inclusion. -/
theorem reflClosure_mono {R₁ R₂ : SetRel W W} (h : R₁ ⊆ R₂) :
    R₁.reflClosure ⊆ R₂.reflClosure := Set.union_subset_union_left _ h

/-- The reflexive closure of a transitive relation is transitive. -/
instance isTrans_reflClosure [R.IsTrans] : R.reflClosure.IsTrans :=
  ⟨by
    rintro w v u (hwv | rfl) (hvu | rfl)
    · exact Or.inl (R.trans hwv hvu)
    · exact Or.inl hwv
    · exact Or.inl hvu
    · exact Or.inr rfl⟩

end SetRel

end RelationalContingencyAndClosures

section ContingencySyntaxAndSemantics

/- Explicit universe variables keep `K : Type u` independent of `W : Type w` and `Wᵢ : Type wᵢ`. -/
universe u w w₁ w₂

/-- Formulas of propositional contingency logic $\mathcal{L}_\nabla(K)$ over an index type $K$ of
propositional variables, generated by atomic variables $p_k$, negation $\neg\varphi$, conjunction
$\varphi \land \psi$, and contingency $\nabla\varphi$. -/
inductive ContingencyFormula (K : Type u) : Type u
  /-- Propositional variable $p_k$ for $k \in K$. -/
  | var (k : K) : ContingencyFormula K
  /-- Classical negation $\neg \varphi$. -/
  | neg (φ : ContingencyFormula K) : ContingencyFormula K
  /-- Conjunction $\varphi \land \psi$. -/
  | and (φ ψ : ContingencyFormula K) : ContingencyFormula K
  /-- Contingency $\nabla \varphi$ ("$\varphi$ is contingent"). -/
  | cont (φ : ContingencyFormula K) : ContingencyFormula K

namespace ContingencyFormula

/-- Default contingency formula $p_{\mathrm{default}}$ when $K$ is inhabited. -/
instance instInhabited {K : Type u} [Inhabited K] : Inhabited (ContingencyFormula K) :=
  ⟨var default⟩

/-- When $K$ is nonempty, `ContingencyFormula K` is nontrivial ($p_k \ne \neg p_k$). -/
instance instNontrivial {K : Type u} [Nonempty K] : Nontrivial (ContingencyFormula K) :=
  let ⟨k⟩ := ‹Nonempty K›
  ⟨⟨var k, (var k).neg, by rintro ⟨⟩⟩⟩

variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- Derived disjunction $\varphi \lor \psi := \neg(\neg\varphi \land \neg\psi)$. -/
def or (φ ψ : ContingencyFormula K) : ContingencyFormula K := (φ.neg.and ψ.neg).neg

lemma or_def (φ ψ : ContingencyFormula K) : φ.or ψ = (φ.neg.and ψ.neg).neg := rfl

/-- Derived material implication $\varphi \to \psi := \neg(\varphi \land \neg\psi)$. -/
def imp (φ ψ : ContingencyFormula K) : ContingencyFormula K := (φ.and ψ.neg).neg

lemma imp_def (φ ψ : ContingencyFormula K) : φ.imp ψ = (φ.and ψ.neg).neg := rfl

/-- Derived material biconditional $\varphi \leftrightarrow \psi := (\varphi \to \psi) \land
(\psi \to \varphi)$. -/
def iff (φ ψ : ContingencyFormula K) : ContingencyFormula K := (φ.imp ψ).and (ψ.imp φ)

lemma iff_def (φ ψ : ContingencyFormula K) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Non-contingency modality $\Delta\varphi := \neg\nabla\varphi$ ("whether $\varphi$"). -/
def nonCont (φ : ContingencyFormula K) : ContingencyFormula K := φ.cont.neg

lemma nonCont_def (φ : ContingencyFormula K) : φ.nonCont = φ.cont.neg := rfl

/-- Iterated contingency $\nabla^n\varphi$ ($n \in \mathbb{N}$), defined by $\nabla^0\varphi =
\varphi$ and $\nabla^{n+1}\varphi = \nabla(\nabla^n\varphi)$. -/
def contIter : ℕ → ContingencyFormula K → ContingencyFormula K
  | 0, φ => φ
  | n + 1, φ => (contIter n φ).cont

lemma contIter_def (n : ℕ) (φ : ContingencyFormula K) :
    contIter n φ = match n with | 0 => φ | m + 1 => (contIter m φ).cont := by cases n <;> rfl

@[simp, grind =] theorem contIter_zero (φ : ContingencyFormula K) : contIter 0 φ = φ := rfl

@[simp, grind =] theorem contIter_succ (n : ℕ) (φ : ContingencyFormula K) :
    contIter (n + 1) φ = (contIter n φ).cont := rfl

/-- Truth set $\llbracket \varphi \rrbracket^\nabla_{R, V} \subseteq W$ of a contingency formula
$\varphi$ under accessibility `R : SetRel W W` and valuation `V : K → Set W`. -/
def truthSet (R : SetRel W W) (V : K → Set W) : ContingencyFormula K → Set W
  | .var k => V k
  | .neg φ => (truthSet R V φ)ᶜ
  | .and φ ψ => truthSet R V φ ∩ truthSet R V ψ
  | .cont φ => R.contingent (truthSet R V φ)

lemma truthSet_def (R : SetRel W W) (V : K → Set W) (φ : ContingencyFormula K) :
    φ.truthSet R V = match φ with
      | .var k => V k | .neg ψ => (ψ.truthSet R V)ᶜ
      | .and ψ χ => ψ.truthSet R V ∩ χ.truthSet R V
      | .cont ψ => R.contingent (ψ.truthSet R V) := by cases φ <;> rfl

@[simp, grind =] theorem truthSet_var (R : SetRel W W) (V : K → Set W) (k : K) :
    (var k).truthSet R V = V k := rfl

@[simp, grind =] theorem truthSet_neg (R : SetRel W W) (V : K → Set W) (φ : ContingencyFormula K) :
    φ.neg.truthSet R V = (φ.truthSet R V)ᶜ := rfl

@[simp, grind =] theorem truthSet_and (R : SetRel W W) (V : K → Set W)
    (φ ψ : ContingencyFormula K) : (φ.and ψ).truthSet R V = φ.truthSet R V ∩ ψ.truthSet R V := rfl

@[simp, grind =] theorem truthSet_or (R : SetRel W W) (V : K → Set W)
    (φ ψ : ContingencyFormula K) :
    (φ.or ψ).truthSet R V = φ.truthSet R V ∪ ψ.truthSet R V := by ext w; simp [or_def]

@[simp, grind =] theorem truthSet_imp (R : SetRel W W) (V : K → Set W)
    (φ ψ : ContingencyFormula K) :
    (φ.imp ψ).truthSet R V = (φ.truthSet R V)ᶜ ∪ ψ.truthSet R V := by ext w; simp [imp_def]

@[simp, grind =] theorem truthSet_iff (R : SetRel W W) (V : K → Set W)
    (φ ψ : ContingencyFormula K) :
    (φ.iff ψ).truthSet R V = {w : W | w ∈ φ.truthSet R V ↔ w ∈ ψ.truthSet R V} := by
  ext w
  simp only [iff_def, truthSet_and, truthSet_imp, Set.mem_inter_iff, Set.mem_union,
    Set.mem_compl_iff, Set.mem_ofPred_eq]
  tauto

@[simp, grind =] theorem truthSet_cont (R : SetRel W W) (V : K → Set W)
    (φ : ContingencyFormula K) : φ.cont.truthSet R V = R.contingent (φ.truthSet R V) := rfl

@[simp, grind =] theorem truthSet_nonCont (R : SetRel W W) (V : K → Set W)
    (φ : ContingencyFormula K) : φ.nonCont.truthSet R V = (R.contingent (φ.truthSet R V))ᶜ := rfl

@[simp, grind =] theorem truthSet_contIter (R : SetRel W W) (V : K → Set W) (n : ℕ)
    (φ : ContingencyFormula K) :
    (contIter n φ).truthSet R V = (R.contingent)^[n] (φ.truthSet R V) := by
  induction n with
  | zero => rfl
  | succ m ih => rw [contIter_succ, truthSet_cont, ih, Function.iterate_succ_apply']

/-- Tarskian satisfaction relation $(R, V), w \models_\nabla \varphi$, defined as membership in
`φ.truthSet R V`. -/
def Satisfies (R : SetRel W W) (V : K → Set W) (w : W) (φ : ContingencyFormula K) : Prop :=
  w ∈ φ.truthSet R V

lemma satisfies_def (R : SetRel W W) (V : K → Set W) (w : W) (φ : ContingencyFormula K) :
    φ.Satisfies R V w = (w ∈ φ.truthSet R V) := rfl

lemma satisfies_iff_mem_truthSet {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ContingencyFormula K} : φ.Satisfies R V w ↔ w ∈ φ.truthSet R V := Iff.rfl

@[simp, grind =] theorem satisfies_var {R : SetRel W W} {V : K → Set W} {w : W} {k : K} :
    (var k).Satisfies R V w ↔ w ∈ V k := Iff.rfl

@[simp, grind =] theorem satisfies_neg {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ContingencyFormula K} : φ.neg.Satisfies R V w ↔ ¬ φ.Satisfies R V w := Iff.rfl

@[simp, grind =] theorem satisfies_and {R : SetRel W W} {V : K → Set W} {w : W}
    {φ ψ : ContingencyFormula K} :
    (φ.and ψ).Satisfies R V w ↔ φ.Satisfies R V w ∧ ψ.Satisfies R V w := Iff.rfl

@[simp, grind =] theorem satisfies_or {R : SetRel W W} {V : K → Set W} {w : W}
    {φ ψ : ContingencyFormula K} :
    (φ.or ψ).Satisfies R V w ↔ φ.Satisfies R V w ∨ ψ.Satisfies R V w := by simp [satisfies_def]

@[simp, grind =] theorem satisfies_imp {R : SetRel W W} {V : K → Set W} {w : W}
    {φ ψ : ContingencyFormula K} :
    (φ.imp ψ).Satisfies R V w ↔ (φ.Satisfies R V w → ψ.Satisfies R V w) := by
  simp [satisfies_def, imp_iff_not_or]

@[simp, grind =] theorem satisfies_iff {R : SetRel W W} {V : K → Set W} {w : W}
    {φ ψ : ContingencyFormula K} :
    (φ.iff ψ).Satisfies R V w ↔ (φ.Satisfies R V w ↔ ψ.Satisfies R V w) := by simp [satisfies_def]

@[simp, grind =] theorem satisfies_cont {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ContingencyFormula K} :
    φ.cont.Satisfies R V w ↔
      (∃ t : W, (w, t) ∈ R ∧ φ.Satisfies R V t) ∧
        (∃ u : W, (w, u) ∈ R ∧ ¬ φ.Satisfies R V u) := Iff.rfl

@[simp, grind =] theorem satisfies_nonCont {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ContingencyFormula K} : φ.nonCont.Satisfies R V w ↔ ¬ φ.cont.Satisfies R V w := Iff.rfl

/-- Pairwise successor-agreement characterization of non-contingency $\Delta\varphi$: all
$R$-successors of $w$ agree on $\varphi$. -/
theorem satisfies_nonCont_iff_forall_iff {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ContingencyFormula K} :
    φ.nonCont.Satisfies R V w ↔
      ∀ t₁ t₂ : W, (w, t₁) ∈ R → (w, t₂) ∈ R →
        (φ.Satisfies R V t₁ ↔ φ.Satisfies R V t₂) := by
  simp only [satisfies_nonCont, satisfies_cont]
  constructor
  · intro h t₁ t₂ ht₁ ht₂
    exact ⟨fun h₁ ↦ Classical.byContradiction fun h₂ ↦ h ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩,
      fun h₂ ↦ Classical.byContradiction fun h₁ ↦ h ⟨⟨t₂, ht₂, h₂⟩, ⟨t₁, ht₁, h₁⟩⟩⟩
  · rintro h ⟨⟨t₁, ht₁, h₁⟩, ⟨t₂, ht₂, h₂⟩⟩
    exact h₂ ((h t₁ t₂ ht₁ ht₂).mp h₁)

@[simp, grind =] theorem satisfies_contIter {R : SetRel W W} {V : K → Set W} {w : W} {n : ℕ}
    {φ : ContingencyFormula K} :
    (contIter n φ).Satisfies R V w ↔ w ∈ (R.contingent)^[n] (φ.truthSet R V) := by
  rw [satisfies_def, truthSet_contIter]

/-- Model validity $(R, V) \models_\nabla \varphi$: $\varphi$ holds at every world $w \in W$. -/
def ValidInModel (R : SetRel W W) (V : K → Set W) (φ : ContingencyFormula K) : Prop :=
  ∀ w : W, φ.Satisfies R V w

lemma validInModel_def (R : SetRel W W) (V : K → Set W) (φ : ContingencyFormula K) :
    φ.ValidInModel R V = ∀ w : W, φ.Satisfies R V w := rfl

@[simp, grind =] theorem validInModel_iff {R : SetRel W W} {V : K → Set W}
    {φ : ContingencyFormula K} : φ.ValidInModel R V ↔ ∀ w : W, φ.Satisfies R V w := Iff.rfl

/-- Model validity holds iff $\llbracket \varphi \rrbracket^\nabla_{R, V} = W$. -/
theorem validInModel_iff_truthSet_eq_univ {R : SetRel W W} {V : K → Set W}
    {φ : ContingencyFormula K} : φ.ValidInModel R V ↔ φ.truthSet R V = Set.univ := by
  simp [Set.eq_univ_iff_forall, satisfies_iff_mem_truthSet]

/-- Frame validity $R \models_\nabla \varphi$: $\varphi$ is valid in $(W, R, V)$ for every
valuation $V$. -/
def ValidOnFrame (R : SetRel W W) (φ : ContingencyFormula K) : Prop :=
  ∀ V : K → Set W, φ.ValidInModel R V

lemma validOnFrame_def (R : SetRel W W) (φ : ContingencyFormula K) :
    φ.ValidOnFrame R = ∀ V : K → Set W, φ.ValidInModel R V := rfl

@[simp, grind =] theorem validOnFrame_iff {R : SetRel W W} {φ : ContingencyFormula K} :
    φ.ValidOnFrame R ↔ ∀ (V : K → Set W) (w : W), φ.Satisfies R V w := Iff.rfl

/-- Classical modal embedding $\varepsilon_\nabla : \mathcal{L}_\nabla(K) \to
\mathcal{L}_{\sim,\Box,\Diamond}(K)$ translating $\nabla\varphi$ as
$(\neg\Box\varepsilon_\nabla(\varphi)) \land (\neg\Box\neg\varepsilon_\nabla(\varphi))$. -/
def toModalFormula : ContingencyFormula K → ModalFormula K
  | .var k => .var k
  | .neg φ => φ.toModalFormula.neg
  | .and φ ψ => φ.toModalFormula.and ψ.toModalFormula
  | .cont φ => φ.toModalFormula.box.neg.and φ.toModalFormula.neg.box.neg

lemma toModalFormula_def (φ : ContingencyFormula K) :
    φ.toModalFormula = match φ with
      | .var k => .var k | .neg ψ => ψ.toModalFormula.neg
      | .and ψ χ => ψ.toModalFormula.and χ.toModalFormula
      | .cont ψ => ψ.toModalFormula.box.neg.and ψ.toModalFormula.neg.box.neg := by cases φ <;> rfl

@[simp, grind =] theorem toModalFormula_var (k : K) : (var k).toModalFormula = .var k := rfl

@[simp, grind =] theorem toModalFormula_neg (φ : ContingencyFormula K) :
    φ.neg.toModalFormula = φ.toModalFormula.neg := rfl

@[simp, grind =] theorem toModalFormula_and (φ ψ : ContingencyFormula K) :
    (φ.and ψ).toModalFormula = φ.toModalFormula.and ψ.toModalFormula := rfl

@[simp, grind =] theorem toModalFormula_cont (φ : ContingencyFormula K) :
    φ.cont.toModalFormula = φ.toModalFormula.box.neg.and φ.toModalFormula.neg.box.neg := rfl

/-- Semantic adequacy of `ContingencyFormula.toModalFormula` for pointed satisfaction. -/
@[simp, grind =] theorem satisfies_toModalFormula_iff {R : SetRel W W} {V : K → Set W} {w : W}
    {φ : ContingencyFormula K} :
    φ.toModalFormula.Satisfies R V w ↔ φ.Satisfies R V w := by
  induction φ generalizing w with
  | var k => rfl
  | neg φ ih => simp [ih]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]
  | cont φ ih =>
    simp only [toModalFormula_cont, ModalFormula.satisfies_and, ModalFormula.satisfies_neg,
      ModalFormula.satisfies_box, ih, satisfies_cont]
    push Not
    exact and_comm

/-- Semantic adequacy of `ContingencyFormula.toModalFormula` on truth sets. -/
@[simp] theorem truthSet_toModalFormula (R : SetRel W W) (V : K → Set W)
    (φ : ContingencyFormula K) : φ.toModalFormula.truthSet R V = φ.truthSet R V := by
  ext w
  rw [← ModalFormula.satisfies_iff, satisfies_toModalFormula_iff, satisfies_iff_mem_truthSet]

/-- Endpoint reflexivization preserves truth sets of all contingency formulas. -/
@[simp] theorem truthSet_reflexivizeEndpoints (R : SetRel W W) (V : K → Set W)
    (φ : ContingencyFormula K) : φ.truthSet R.reflexivizeEndpoints V = φ.truthSet R V := by
  induction φ with
  | var _ => rfl
  | neg _ ih => simp [ih]
  | and _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | cont _ ih => simp [ih]

/-- Humberstone's endpoint reflexivization preserves and reflects $\mathcal{L}_\nabla$-satisfaction
at every world. -/
@[simp, grind =] theorem satisfies_reflexivizeEndpoints_iff {R : SetRel W W} {V : K → Set W}
    {w : W} {φ : ContingencyFormula K} :
    φ.Satisfies R.reflexivizeEndpoints V w ↔ φ.Satisfies R V w := by
  rw [satisfies_def, truthSet_reflexivizeEndpoints, ← satisfies_def]

/-- Frame validity of contingency formulas is invariant under endpoint reflexivization. -/
@[grind =] theorem validOnFrame_reflexivizeEndpoints_iff {R : SetRel W W}
    {φ : ContingencyFormula K} :
    φ.ValidOnFrame R.reflexivizeEndpoints ↔ φ.ValidOnFrame R := by
  simp only [validOnFrame_iff, satisfies_reflexivizeEndpoints_iff]

/-- Contingency satisfaction at $\mathrm{inl}(w)$ in $(R_1 \sqcup R_2, V_1 \sqcup V_2)$ agrees with
$(R_1, V_1)$. -/
@[simp, grind =] theorem satisfies_disjUnion_inl (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w : W₁) (φ : ContingencyFormula K) :
    φ.Satisfies (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inl w) ↔
      φ.Satisfies R₁ V₁ w := by
  rw [← satisfies_toModalFormula_iff, ModalFormula.satisfies_disjUnion_inl,
    satisfies_toModalFormula_iff]

/-- Contingency satisfaction at $\mathrm{inr}(w)$ in $(R_1 \sqcup R_2, V_1 \sqcup V_2)$ agrees with
$(R_2, V_2)$. -/
@[simp, grind =] theorem satisfies_disjUnion_inr (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w : W₂) (φ : ContingencyFormula K) :
    φ.Satisfies (R₁.disjUnion R₂) (SetRel.disjUnionVal V₁ V₂) (Sum.inr w) ↔
      φ.Satisfies R₂ V₂ w := by
  rw [← satisfies_toModalFormula_iff, ModalFormula.satisfies_disjUnion_inr,
    satisfies_toModalFormula_iff]

/-- Modus ponens for contingency model validity. -/
theorem ValidInModel.mp {R : SetRel W W} {V : K → Set W} {φ ψ : ContingencyFormula K}
    (himp : (φ.imp ψ).ValidInModel R V) (hφ : φ.ValidInModel R V) : ψ.ValidInModel R V :=
  fun w ↦ satisfies_imp.mp (himp w) (hφ w)

/-- Modus ponens for contingency frame validity. -/
theorem ValidOnFrame.mp {R : SetRel W W} {φ ψ : ContingencyFormula K}
    (himp : (φ.imp ψ).ValidOnFrame R) (hφ : φ.ValidOnFrame R) : ψ.ValidOnFrame R :=
  fun V ↦ (himp V).mp (hφ V)

/-- Replacement of equivalents under $\nabla$ for model validity. -/
theorem ValidInModel.cont_iff {R : SetRel W W} {V : K → Set W} {φ ψ : ContingencyFormula K}
    (h : (φ.iff ψ).ValidInModel R V) : (φ.cont.iff ψ.cont).ValidInModel R V := by
  have heq : φ.truthSet R V = ψ.truthSet R V := by ext w; exact satisfies_iff.mp (h w)
  intro w
  rw [satisfies_iff, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet, truthSet_cont,
    truthSet_cont, heq]

/-- Frame validity of complement symmetry ($\nabla\neg\varphi \leftrightarrow \nabla\varphi$) on
every frame $(W, R)$. -/
theorem validOnFrame_cont_neg_iff (R : SetRel W W) (φ : ContingencyFormula K) :
    (φ.neg.cont.iff φ.cont).ValidOnFrame R := by
  intro V w
  rw [satisfies_iff, satisfies_iff_mem_truthSet, satisfies_iff_mem_truthSet, truthSet_cont,
    truthSet_cont, truthSet_neg, SetRel.contingent_compl]

/-- Frame validity of conjunction subadditivity ($\nabla(\varphi \land \psi) \to (\nabla\varphi \lor
\nabla\psi)$) on every frame $(W, R)$. -/
theorem validOnFrame_cont_and_imp_or (R : SetRel W W) (φ ψ : ContingencyFormula K) :
    ((φ.and ψ).cont.imp (φ.cont.or ψ.cont)).ValidOnFrame R := by
  intro V w
  rw [satisfies_imp]
  intro h
  rw [satisfies_iff_mem_truthSet, truthSet_or]
  exact SetRel.contingent_inter_subset h

/-- Frame validity of Kuhn's disjunction principle ($(\nabla(\varphi \lor \psi) \land
\nabla(\neg\varphi \lor \chi)) \to \nabla\varphi$) on every frame $(W, R)$. -/
theorem validOnFrame_cont_or_and_cont_neg_or_imp (R : SetRel W W)
    (φ ψ χ : ContingencyFormula K) :
    (((φ.or ψ).cont.and (φ.neg.or χ).cont).imp φ.cont).ValidOnFrame R := by
  intro V w
  rw [satisfies_imp, satisfies_and]
  rintro ⟨h₁, h₂⟩
  rw [satisfies_iff_mem_truthSet, truthSet_cont, truthSet_or] at h₁
  rw [satisfies_iff_mem_truthSet, truthSet_cont, truthSet_or, truthSet_neg] at h₂
  exact SetRel.contingent_union_inter_compl_union_subset ⟨h₁, h₂⟩

/-- Frame validity of the reflexive contingency principle ($(\varphi \land \nabla(\varphi \lor
\psi)) \to \nabla\varphi$) on any reflexive frame $(W, R)$. -/
theorem validOnFrame_and_cont_or_imp_of_isRefl (R : SetRel W W) [R.IsRefl]
    (φ ψ : ContingencyFormula K) :
    ((φ.and (φ.or ψ).cont).imp φ.cont).ValidOnFrame R := by
  intro V w
  rw [satisfies_imp, satisfies_and]
  rintro ⟨h₁, h₂⟩
  rw [satisfies_iff_mem_truthSet, truthSet_cont, truthSet_or] at h₂
  exact SetRel.inter_contingent_union_subset_of_isRefl ⟨h₁, h₂⟩

/-- Frame validity of the weak transitive contingency principle ($\nabla\nabla\varphi \to
\nabla\varphi$) on any transitive frame $(W, R)$. -/
theorem validOnFrame_cont_cont_imp_of_isTrans (R : SetRel W W) [R.IsTrans]
    (φ : ContingencyFormula K) : (φ.cont.cont.imp φ.cont).ValidOnFrame R := by
  intro V w; rw [satisfies_imp]; exact fun h ↦ SetRel.contingent_contingent_subset_of_isTrans h

/-- Frame validity of higher-order contingency collapse ($\nabla^m\varphi \leftrightarrow
\nabla^n\varphi$ for $m, n > 1$) on any reflexive and transitive ($\mathbf{S4}$) frame $(W, R)$. -/
theorem validOnFrame_contIter_iff_of_isRefl_of_isTrans (R : SetRel W W) [R.IsRefl] [R.IsTrans]
    {m n : ℕ} (hm : 1 < m) (hn : 1 < n) (φ : ContingencyFormula K) :
    ((contIter m φ).iff (contIter n φ)).ValidOnFrame R := by
  intro V w
  simp only [satisfies_iff, satisfies_contIter,
    SetRel.iterate_contingent_eq_of_isRefl_of_isTrans hm hn]

end ContingencyFormula
end ContingencySyntaxAndSemantics

section DeltaBisimulations
/- Explicit universe variables keep `K : Type u` independent of `W : Type w` and `Wᵢ : Type wᵢ`. -/
universe u w w₁ w₂
namespace SetRel
variable {K : Type u} {W : Type w} {W₁ : Type w₁} {W₂ : Type w₂}

/-- A binary relation `Z : SetRel W W` is a *$\Delta$-bisimulation* (`SetRel.IsDeltaBisimulation`,
following Fan, Wang, and van Ditmarsch) on $(W, R, V)$ if every pair $(w, w') \in Z$ agrees on all
propositional variables and satisfies conditional zig and zag whenever $w$ (respectively $w'$) has a
pair of $R$-successors not related by $Z$. -/
def IsDeltaBisimulation (R : SetRel W W) (V : K → Set W) (Z : SetRel W W) : Prop :=
  ∀ w w' : W, (w, w') ∈ Z →
    (∀ k : K, w ∈ V k ↔ w' ∈ V k) ∧
      ((∃ t₁ t₂ : W, (w, t₁) ∈ R ∧ (w, t₂) ∈ R ∧ (t₁, t₂) ∉ Z) →
        ∀ t : W, (w, t) ∈ R → ∃ t' : W, (w', t') ∈ R ∧ (t, t') ∈ Z) ∧
      ((∃ t₁' t₂' : W, (w', t₁') ∈ R ∧ (w', t₂') ∈ R ∧ (t₁', t₂') ∉ Z) →
        ∀ t' : W, (w', t') ∈ R → ∃ t : W, (w, t) ∈ R ∧ (t, t') ∈ Z)

/-- Definitional expansion of `SetRel.IsDeltaBisimulation`. -/
lemma isDeltaBisimulation_def (R : SetRel W W) (V : K → Set W) (Z : SetRel W W) :
    R.IsDeltaBisimulation V Z =
      (∀ w w' : W, (w, w') ∈ Z →
        (∀ k : K, w ∈ V k ↔ w' ∈ V k) ∧
          ((∃ t₁ t₂ : W, (w, t₁) ∈ R ∧ (w, t₂) ∈ R ∧ (t₁, t₂) ∉ Z) →
            ∀ t : W, (w, t) ∈ R → ∃ t' : W, (w', t') ∈ R ∧ (t, t') ∈ Z) ∧
          ((∃ t₁' t₂' : W, (w', t₁') ∈ R ∧ (w', t₂') ∈ R ∧ (t₁', t₂') ∉ Z) →
            ∀ t' : W, (w', t') ∈ R → ∃ t : W, (w, t) ∈ R ∧ (t, t') ∈ Z)) := rfl

/-- Unfolding characterization of `SetRel.IsDeltaBisimulation`. -/
@[simp, grind =] theorem isDeltaBisimulation_iff {R : SetRel W W} {V : K → Set W}
    {Z : SetRel W W} :
    R.IsDeltaBisimulation V Z ↔
      ∀ w w' : W, (w, w') ∈ Z →
        (∀ k : K, w ∈ V k ↔ w' ∈ V k) ∧
          ((∃ t₁ t₂ : W, (w, t₁) ∈ R ∧ (w, t₂) ∈ R ∧ (t₁, t₂) ∉ Z) →
            ∀ t : W, (w, t) ∈ R → ∃ t' : W, (w', t') ∈ R ∧ (t, t') ∈ Z) ∧
          ((∃ t₁' t₂' : W, (w', t₁') ∈ R ∧ (w', t₂') ∈ R ∧ (t₁', t₂') ∉ Z) →
            ∀ t' : W, (w', t') ∈ R → ∃ t : W, (w, t) ∈ R ∧ (t, t') ∈ Z) := Iff.rfl

/-- Atomic valuation agreement for worlds related by a $\Delta$-bisimulation. -/
lemma IsDeltaBisimulation.val_iff {R : SetRel W W} {V : K → Set W} {Z : SetRel W W}
    (hZ : R.IsDeltaBisimulation V Z) {w w' : W} (h : (w, w') ∈ Z) (k : K) :
    w ∈ V k ↔ w' ∈ V k := (hZ w w' h).1 k

/-- Conditional forth ($\Delta$-zig) clause for a $\Delta$-bisimulation. -/
lemma IsDeltaBisimulation.zig {R : SetRel W W} {V : K → Set W} {Z : SetRel W W}
    (hZ : R.IsDeltaBisimulation V Z) {w w' t : W} (h : (w, w') ∈ Z)
    (hdiv : ∃ t₁ t₂ : W, (w, t₁) ∈ R ∧ (w, t₂) ∈ R ∧ (t₁, t₂) ∉ Z) (hwt : (w, t) ∈ R) :
    ∃ t' : W, (w', t') ∈ R ∧ (t, t') ∈ Z := (hZ w w' h).2.1 hdiv t hwt

/-- Conditional back ($\Delta$-zag) clause for a $\Delta$-bisimulation. -/
lemma IsDeltaBisimulation.zag {R : SetRel W W} {V : K → Set W} {Z : SetRel W W}
    (hZ : R.IsDeltaBisimulation V Z) {w w' t' : W} (h : (w, w') ∈ Z)
    (hdiv : ∃ t₁' t₂' : W, (w', t₁') ∈ R ∧ (w', t₂') ∈ R ∧ (t₁', t₂') ∉ Z)
    (hw't' : (w', t') ∈ R) :
    ∃ t : W, (w, t) ∈ R ∧ (t, t') ∈ Z := (hZ w w' h).2.2 hdiv t' hw't'

/-- Every Kripke bisimulation on $(W, R, V)$ is a $\Delta$-bisimulation on $(W, R, V)$. -/
theorem IsBisimulation.isDeltaBisimulation {R : SetRel W W} {V : K → Set W} {B : SetRel W W}
    (hB : R.IsBisimulation V B) : R.IsDeltaBisimulation V B :=
  fun _ _ hw ↦ ⟨hB.val_iff hw, fun _ _ hwt ↦ hB.zig hw hwt, fun _ _ hw't' ↦ hB.zag hw hw't'⟩

/-- The diagonal identity relation `SetRel.id` is a $\Delta$-bisimulation on $(W, R, V)$. -/
theorem isDeltaBisimulation_id (R : SetRel W W) (V : K → Set W) :
    R.IsDeltaBisimulation V SetRel.id := (isBisimulation_id R V).isDeltaBisimulation

/-- Relational inverse `Z.inv` of a $\Delta$-bisimulation is a $\Delta$-bisimulation. -/
theorem IsDeltaBisimulation.inv {R : SetRel W W} {V : K → Set W} {Z : SetRel W W}
    (hZ : R.IsDeltaBisimulation V Z) : R.IsDeltaBisimulation V Z.inv := by
  intro w' w hww'
  have hw : (w, w') ∈ Z := hww'
  refine ⟨fun k ↦ (hZ.val_iff hw k).symm,
    fun ⟨t₁', t₂', ht₁', ht₂', hnot⟩ t' hw't' ↦ hZ.zag hw ⟨t₂', t₁', ht₂', ht₁', hnot⟩ hw't',
    fun ⟨t₁, t₂, ht₁, ht₂, hnot⟩ t hwt ↦ hZ.zig hw ⟨t₂, t₁, ht₂, ht₁, hnot⟩ hwt⟩

/-- Single-frame $\Delta$-bisimilarity (`SetRel.DeltaBisimilar`) on $(W, R, V)$. -/
def DeltaBisimilar (R : SetRel W W) (V : K → Set W) (w w' : W) : Prop :=
  ∃ Z : SetRel W W, R.IsDeltaBisimulation V Z ∧ (w, w') ∈ Z

/-- Definitional expansion of `SetRel.DeltaBisimilar`. -/
lemma deltaBisimilar_def (R : SetRel W W) (V : K → Set W) (w w' : W) :
    R.DeltaBisimilar V w w' = (∃ Z : SetRel W W, R.IsDeltaBisimulation V Z ∧ (w, w') ∈ Z) := rfl

/-- Unfolding characterization of `SetRel.DeltaBisimilar`. -/
@[simp, grind =] theorem deltaBisimilar_iff {R : SetRel W W} {V : K → Set W} {w w' : W} :
    R.DeltaBisimilar V w w' ↔ ∃ Z : SetRel W W, R.IsDeltaBisimulation V Z ∧ (w, w') ∈ Z := Iff.rfl

/-- Reflexivity of `SetRel.DeltaBisimilar`. -/
@[refl] theorem DeltaBisimilar.refl (R : SetRel W W) (V : K → Set W) (w : W) :
    R.DeltaBisimilar V w w := ⟨SetRel.id, isDeltaBisimulation_id R V, rfl⟩

/-- Symmetry of `SetRel.DeltaBisimilar`. -/
@[symm] theorem DeltaBisimilar.symm {R : SetRel W W} {V : K → Set W} {w w' : W}
    (h : R.DeltaBisimilar V w w') : R.DeltaBisimilar V w' w := by
  obtain ⟨Z, hZ, hw⟩ := h; exact ⟨Z.inv, hZ.inv, hw⟩

/-- Single-frame Kripke bisimilarity implies $\Delta$-bisimilarity. -/
theorem Bisimilar.deltaBisimilar {R : SetRel W W} {V : K → Set W} {w w' : W}
    (h : R.Bisimilar V w w') : R.DeltaBisimilar V w w' := by
  obtain ⟨B, hB, hw⟩ := h; exact ⟨B, hB.isDeltaBisimulation, hw⟩

/-- Cross-frame $\Delta$-bisimilarity between pointed structures $(W_1, R_1, V_1, w_1)$ and
$(W_2, R_2, V_2, w_2)$, defined via single-frame $\Delta$-bisimilarity on
$(R_1 \sqcup R_2, V_1 \sqcup V_2)$. -/
def DeltaBisimilarBetween (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂) : Prop :=
  (R₁.disjUnion R₂).DeltaBisimilar (SetRel.disjUnionVal V₁ V₂) (Sum.inl w₁) (Sum.inr w₂)

/-- Definitional expansion of `SetRel.DeltaBisimilarBetween`. -/
lemma deltaBisimilarBetween_def (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
    (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂) :
    R₁.DeltaBisimilarBetween V₁ w₁ R₂ V₂ w₂ =
      (R₁.disjUnion R₂).DeltaBisimilar (SetRel.disjUnionVal V₁ V₂) (Sum.inl w₁) (Sum.inr w₂) := rfl

/-- Unfolding characterization of `SetRel.DeltaBisimilarBetween`. -/
@[simp, grind =] theorem deltaBisimilarBetween_iff {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {w₁ : W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {w₂ : W₂} :
    R₁.DeltaBisimilarBetween V₁ w₁ R₂ V₂ w₂ ↔
      ∃ Z : SetRel (W₁ ⊕ W₂) (W₁ ⊕ W₂),
        (R₁.disjUnion R₂).IsDeltaBisimulation (SetRel.disjUnionVal V₁ V₂) Z ∧
          (Sum.inl w₁, Sum.inr w₂) ∈ Z := Iff.rfl

/-- Pushing a cross-frame Kripke bisimulation `B : SetRel W₁ W₂` forward to pairs
`(Sum.inl x, Sum.inr y)` yields a $\Delta$-bisimulation on $(R_1 \sqcup R_2, V_1 \sqcup V_2)$. -/
theorem IsBisimulationBetween.isDeltaBisimulation_disjUnion {R₁ : SetRel W₁ W₁}
    {V₁ : K → Set W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {B : SetRel W₁ W₂}
    (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B) :
    (R₁.disjUnion R₂).IsDeltaBisimulation (disjUnionVal V₁ V₂)
      {q | ∃ (x : W₁) (y : W₂), (x, y) ∈ B ∧ q.1 = Sum.inl x ∧ q.2 = Sum.inr y} := by
  refine IsBisimulation.isDeltaBisimulation ?_
  rintro w v ⟨x, y, hxy, rfl, rfl⟩
  refine ⟨fun k ↦ (inl_mem_disjUnionVal.trans (hB.val_iff hxy k)).trans inr_mem_disjUnionVal.symm,
    fun w' hw' ↦ ?_, fun v' hv' ↦ ?_⟩
  · cases w' with
    | inl x' =>
      obtain ⟨y', hy', hmem⟩ := hB.zig hxy (inl_inl_mem_disjUnion.mp hw')
      exact ⟨Sum.inr y', inr_inr_mem_disjUnion.mpr hy', ⟨x', y', hmem, rfl, rfl⟩⟩
    | inr _ => exact False.elim (not_inl_inr_mem_disjUnion hw')
  · cases v' with
    | inl _ => exact False.elim (not_inr_inl_mem_disjUnion hv')
    | inr y' =>
      obtain ⟨x', hx', hmem⟩ := hB.zag hxy (inr_inr_mem_disjUnion.mp hv')
      exact ⟨Sum.inl x', inl_inl_mem_disjUnion.mpr hx', ⟨x', y', hmem, rfl, rfl⟩⟩

/-- Any pair `(w₁, w₂) ∈ B` in a cross-frame Kripke bisimulation is cross-frame
$\Delta$-bisimilar. -/
theorem IsBisimulationBetween.deltaBisimilarBetween {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {B : SetRel W₁ W₂}
    (hB : R₁.IsBisimulationBetween V₁ R₂ V₂ B) {w₁ : W₁} {w₂ : W₂} (hw : (w₁, w₂) ∈ B) :
    R₁.DeltaBisimilarBetween V₁ w₁ R₂ V₂ w₂ :=
  ⟨_, hB.isDeltaBisimulation_disjUnion, ⟨w₁, w₂, hw, rfl, rfl⟩⟩

/-- Cross-frame Kripke bisimilarity implies cross-frame $\Delta$-bisimilarity. -/
theorem BisimilarBetween.deltaBisimilarBetween {R₁ : SetRel W₁ W₁} {V₁ : K → Set W₁} {w₁ : W₁}
    {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {w₂ : W₂}
    (h : R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂) : R₁.DeltaBisimilarBetween V₁ w₁ R₂ V₂ w₂ := by
  obtain ⟨B, hB, hw⟩ := h; exact hB.deltaBisimilarBetween hw

/-- Reflexivity of `SetRel.DeltaBisimilarBetween`. -/
theorem DeltaBisimilarBetween.refl (R : SetRel W W) (V : K → Set W) (w : W) :
    R.DeltaBisimilarBetween V w R V w := (BisimilarBetween.refl R V w).deltaBisimilarBetween

/-- Invariance of $\mathcal{L}_\nabla(K)$-satisfaction along any $\Delta$-bisimulation on
$(W, R, V)$. -/
theorem IsDeltaBisimulation.satisfies_contingencyFormula_iff {R : SetRel W W} {V : K → Set W}
    {Z : SetRel W W} (hZ : R.IsDeltaBisimulation V Z) {w w' : W} (hw : (w, w') ∈ Z)
    (φ : ContingencyFormula K) : φ.Satisfies R V w ↔ φ.Satisfies R V w' := by
  induction φ generalizing w w' with
  | var k => simp only [ContingencyFormula.satisfies_var, hZ.val_iff hw k]
  | neg φ ih => simp only [ContingencyFormula.satisfies_neg, ih hw]
  | and φ ψ ihφ ihψ => simp only [ContingencyFormula.satisfies_and, ihφ hw, ihψ hw]
  | cont φ ih =>
    simp only [ContingencyFormula.satisfies_cont]
    constructor
    · rintro ⟨⟨t₁, ht₁, hφ₁⟩, ⟨t₂, ht₂, hφ₂⟩⟩
      have hdiv : ∃ u₁ u₂ : W, (w, u₁) ∈ R ∧ (w, u₂) ∈ R ∧ (u₁, u₂) ∉ Z :=
        ⟨t₁, t₂, ht₁, ht₂, fun hmem ↦ hφ₂ ((ih hmem).mp hφ₁)⟩
      obtain ⟨t₁', ht₁', hz₁⟩ := hZ.zig hw hdiv ht₁
      obtain ⟨t₂', ht₂', hz₂⟩ := hZ.zig hw hdiv ht₂
      exact ⟨⟨t₁', ht₁', (ih hz₁).mp hφ₁⟩, ⟨t₂', ht₂', fun h' ↦ hφ₂ ((ih hz₂).mpr h')⟩⟩
    · rintro ⟨⟨t₁', ht₁', hφ₁⟩, ⟨t₂', ht₂', hφ₂⟩⟩
      have hdiv : ∃ u₁' u₂' : W, (w', u₁') ∈ R ∧ (w', u₂') ∈ R ∧ (u₁', u₂') ∉ Z :=
        ⟨t₁', t₂', ht₁', ht₂', fun hmem ↦ hφ₂ ((ih hmem).mp hφ₁)⟩
      obtain ⟨t₁, ht₁, hz₁⟩ := hZ.zag hw hdiv ht₁'
      obtain ⟨t₂, ht₂, hz₂⟩ := hZ.zag hw hdiv ht₂'
      exact ⟨⟨t₁, ht₁, (ih hz₁).mpr hφ₁⟩, ⟨t₂, ht₂, fun h ↦ hφ₂ ((ih hz₂).mp h)⟩⟩

/-- Single-frame $\Delta$-bisimilarity preserves and reflects $\mathcal{L}_\nabla(K)$-satisfaction.
-/
theorem DeltaBisimilar.satisfies_contingencyFormula_iff {R : SetRel W W} {V : K → Set W}
    {w w' : W} (h : R.DeltaBisimilar V w w') (φ : ContingencyFormula K) :
    φ.Satisfies R V w ↔ φ.Satisfies R V w' := by
  obtain ⟨Z, hZ, hw⟩ := h; exact hZ.satisfies_contingencyFormula_iff hw φ

/-- Cross-frame $\Delta$-bisimilarity preserves and reflects $\mathcal{L}_\nabla(K)$-satisfaction.
-/
theorem DeltaBisimilarBetween.satisfies_contingencyFormula_iff {R₁ : SetRel W₁ W₁}
    {V₁ : K → Set W₁} {w₁ : W₁} {R₂ : SetRel W₂ W₂} {V₂ : K → Set W₂} {w₂ : W₂}
    (h : R₁.DeltaBisimilarBetween V₁ w₁ R₂ V₂ w₂) (φ : ContingencyFormula K) :
    φ.Satisfies R₁ V₁ w₁ ↔ φ.Satisfies R₂ V₂ w₂ := by
  rw [← ContingencyFormula.satisfies_disjUnion_inl R₁ V₁ R₂ V₂ w₁ φ,
    ← ContingencyFormula.satisfies_disjUnion_inr R₁ V₁ R₂ V₂ w₂ φ]
  exact DeltaBisimilar.satisfies_contingencyFormula_iff h φ

/-- Strict separation of $\Delta$-bisimilarity from Kripke bisimilarity: for any variable $k \in K$,
there exist two-world pointed Kripke models that are cross-frame $\Delta$-bisimilar (and hence
agree on all `ContingencyFormula`s) yet are separated by $\Box p_k$ and therefore not Kripke
bisimilar. -/
theorem exists_deltaBisimilarBetween_not_bisimilarBetween (k : K) :
    ∃ (W₁ W₂ : Type) (_ : Nontrivial W₁) (_ : Nontrivial W₂)
      (R₁ : SetRel W₁ W₁) (V₁ : K → Set W₁) (w₁ : W₁)
      (R₂ : SetRel W₂ W₂) (V₂ : K → Set W₂) (w₂ : W₂),
      R₁.DeltaBisimilarBetween V₁ w₁ R₂ V₂ w₂ ∧
        (∀ φ : ContingencyFormula K, φ.Satisfies R₁ V₁ w₁ ↔ φ.Satisfies R₂ V₂ w₂) ∧
        (ModalFormula.var k).box.Satisfies R₁ V₁ w₁ ∧
        ¬ (ModalFormula.var k).box.Satisfies R₂ V₂ w₂ ∧
        ¬ R₁.BisimilarBetween V₁ w₁ R₂ V₂ w₂ := by
  let R₁ : SetRel Bool Bool := {(false, true), (true, true)}
  let R₂ : SetRel Bool Bool := {(false, false), (true, true)}
  let V : K → Set Bool := fun _ ↦ {true}
  let Z : SetRel (Bool ⊕ Bool) (Bool ⊕ Bool) := {(Sum.inl false, Sum.inr false)} ∪ SetRel.id
  have hZ : (R₁.disjUnion R₂).IsDeltaBisimulation (disjUnionVal V V) Z := by
    rintro w w' (hroot | (rfl : w = w'))
    · rw [Set.mem_singleton_iff, Prod.mk.injEq] at hroot
      rcases hroot with ⟨rfl, rfl⟩
      refine ⟨fun _ ↦ by simp [V], fun ⟨t₁, t₂, ht₁, ht₂, hnot⟩ ↦ ?_,
        fun ⟨t₁', t₂', ht₁', ht₂', hnot⟩ ↦ ?_⟩
      · exfalso
        have h₁ : t₁ = Sum.inl true := by
          cases t₁ with
          | inl b => rcases inl_inl_mem_disjUnion.mp ht₁ with h | h <;> cases h; rfl
          | inr _ => exact False.elim (not_inl_inr_mem_disjUnion ht₁)
        have h₂ : t₂ = Sum.inl true := by
          cases t₂ with
          | inl b => rcases inl_inl_mem_disjUnion.mp ht₂ with h | h <;> cases h; rfl
          | inr _ => exact False.elim (not_inl_inr_mem_disjUnion ht₂)
        exact hnot (Or.inr (h₁.trans h₂.symm))
      · exfalso
        have h₁ : t₁' = Sum.inr false := by
          cases t₁' with
          | inl _ => exact False.elim (not_inr_inl_mem_disjUnion ht₁')
          | inr b => rcases inr_inr_mem_disjUnion.mp ht₁' with h | h <;> cases h; rfl
        have h₂ : t₂' = Sum.inr false := by
          cases t₂' with
          | inl _ => exact False.elim (not_inr_inl_mem_disjUnion ht₂')
          | inr b => rcases inr_inr_mem_disjUnion.mp ht₂' with h | h <;> cases h; rfl
        exact hnot (Or.inr (h₁.trans h₂.symm))
    · exact ⟨fun _ ↦ Iff.rfl, fun _ t hwt ↦ ⟨t, hwt, Or.inr rfl⟩,
        fun _ t' hwt' ↦ ⟨t', hwt', Or.inr rfl⟩⟩
  have hdelta : R₁.DeltaBisimilarBetween V false R₂ V false :=
    ⟨Z, hZ, Or.inl (Set.mem_singleton _)⟩
  have hbox₁ : (ModalFormula.var k).box.Satisfies R₁ V false := by
    rw [ModalFormula.satisfies_box]
    intro b hb; rcases hb with h | h <;> cases h; simp [V]
  have hbox₂ : ¬ (ModalFormula.var k).box.Satisfies R₂ V false := by
    rw [ModalFormula.satisfies_box]
    intro h; have hf := h false (Or.inl rfl); simp [V] at hf
  refine ⟨Bool, Bool, inferInstance, inferInstance, R₁, V, false, R₂, V, false, hdelta,
    hdelta.satisfies_contingencyFormula_iff, hbox₁, hbox₂, fun hbis ↦ ?_⟩
  exact hbox₂ ((ModalFormula.modalEquiv_iff.mp hbis.modalEquiv ((ModalFormula.var k).box)).mp hbox₁)

/-- Non-vacuity witness: distinct $\Delta$-bisimilar worlds on the infinite carrier $\mathbb{Z}$. -/
theorem exists_nontrivial_deltaBisimilar :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w w' : W) (_ : w ≠ w'),
      R.DeltaBisimilar V w w' := by
  obtain ⟨W, hnt, R, V, w, w', hne, hbis⟩ := exists_nontrivial_bisimilar
  exact ⟨W, hnt, R, V, w, w', hne, hbis.deltaBisimilar⟩

/-- Non-tautology witness: an infinite nontrivial carrier $\mathbb{Z}$ and worlds that are not
$\Delta$-bisimilar. -/
theorem exists_nontrivial_not_deltaBisimilar :
    ∃ (W : Type) (_ : Nontrivial W) (R : SetRel W W) (V : ℕ → Set W) (w w' : W),
      ¬ R.DeltaBisimilar V w w' := by
  let V : ℕ → Set ℤ := fun _ ↦ {z : ℤ | 0 < z}
  refine ⟨ℤ, ⟨⟨0, 1, Int.zero_ne_one⟩⟩, ∅, V, 0, 1, fun ⟨Z, hZ, hmem⟩ ↦ ?_⟩
  have hval := (hZ.val_iff hmem 0).mpr (show (0 : ℤ) < 1 by omega)
  simp only [V, Set.mem_ofPred_eq] at hval
  omega

end SetRel

end DeltaBisimulations
