module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Local Minima on Simple Graphs and Lexicographic Minimum Operators

This module formalizes local minima of preorder- and linear-order-valued objective functions on
undirected simple graphs, global and finite-subset minimum witnesses, local oracle response
extension and union-combination operators, and deterministic lexicographic tie-breaking minimizers
with their uniqueness, restriction-consistency, and batch-update inclusion laws.

## Main definitions

- `QueryComplexity.IsLocalMin`: predicate asserting that a vertex $v \in V$ satisfies
  $f(v) \le f(u)$ for every neighbor $u$ adjacent to $v$ in an undirected simple graph $G$.
- `QueryComplexity.globalMinVertex`, `QueryComplexity.finsetArgmin`: noncomputable global and
  nonempty finite-subset argmin witnesses over linearly ordered codomains.
- `QueryComplexity.extendFromFinset`, `QueryComplexity.combineResp`: extension of a partial oracle
  response $\rho : B \to \beta$ to $V \to \beta$ via a default value and left-biased union
  combination $(\rho_Q \oplus \rho_B) : Q \cup B \to \beta$.
- `QueryComplexity.finsetLexKey`, `QueryComplexity.lexSubtypeMin`, `QueryComplexity.lexFinsetMin`:
  injective lexicographic tie-breaking keys $(\rho(x), \iota(x))$ using `Fintype.equivFin V` and
  the resulting canonical subset minimizers.

## Main results

- `QueryComplexity.IsLocalMin.mono`, `QueryComplexity.IsLocalMin.eq_of_le_of_unique`,
  `QueryComplexity.IsLocalMin.iff_eq_of_le_of_unique`: spanning subgraph monotonicity ($H \le G$)
  and transfer of unique local minima.
- `QueryComplexity.isLocalMin_comp_iso_iff`, `QueryComplexity.isLocalMin_comp_orderIso_iff`,
  `QueryComplexity.isLocalMin_of_rel`: invariance under graph and codomain order isomorphisms,
  and a relational comparison criterion.
- `QueryComplexity.globalMinVertex_le`, `QueryComplexity.isLocalMin_globalMinVertex`,
  `QueryComplexity.exists_isLocalMin`, `QueryComplexity.finsetArgmin_mem`,
  `QueryComplexity.finsetArgmin_le`: unconditional existence of local minima on finite nonempty
  simple graphs and subset minimality of `QueryComplexity.finsetArgmin`.
- `QueryComplexity.extendFromFinset_eq_of_mem`, `QueryComplexity.extendFromFinset_notMem`,
  `QueryComplexity.extendFromFinset_restr_eq_of_mem`, `QueryComplexity.combineResp_apply_of_mem`,
  `QueryComplexity.combineResp_apply_of_notMem`, `QueryComplexity.combineResp_eval`: pointwise
  evaluation and restriction-compatibility identities for response extension and patching.
- `QueryComplexity.finsetLexKey_injective`, `QueryComplexity.eq_lexSubtypeMin_iff`,
  `QueryComplexity.lexFinsetMin_subset_eq`, `QueryComplexity.lexFinsetMin_union_mem`: injectivity
  of lexicographic keys, uniqueness of lexicographic minimizers, restriction consistency across
  nested finite subsets $S \subseteq T$, and the batch-update inclusion
  $v_{\mathrm{lex}}(Q \cup B, f) \in \{v_{\mathrm{lex}}(Q, f)\} \cup B$.
- `QueryComplexity.isLocalMin_top_fin_three_zero`,
  `QueryComplexity.not_isLocalMin_top_fin_three_one`: positive and negative witnesses on $K_3$.

## Notation

- `G : SimpleGraph V`: undirected irreflexive simple graph on vertex type `V`.
- `β ×ₗ Fin (Fintype.card V)`: lexicographic product `Lex (β × Fin (Fintype.card V))` equipped
  with `toLex` and `ofLex`.
- `(Q ∪ B : Finset V) → β`: dependent function type on the coercion of a finite vertex subset
  to a subtype.

## Implementation notes

- All declarations live in `namespace QueryComplexity` under `@[expose] public section` with
  universe-polymorphic type parameters `{V W β γ : Type*}`.
- Every definition is accompanied by a `*_def` unfolding lemma and `@[simp, grind =]` pointwise
  evaluation or characterization lemmas (`isLocalMin_iff`, `extendFromFinset_eq_of_mem`,
  `extendFromFinset_notMem`, `combineResp_apply_of_mem`, `combineResp_apply_of_notMem`,
  `combineResp_eval`, `finsetLexKey_apply`).
- Canonical tie-breaking in `QueryComplexity.finsetLexKey` uses `Fintype.equivFin V` so that
  `QueryComplexity.lexFinsetMin` depends only on the finite subset $S$ and objective $f$,
  enabling `QueryComplexity.lexFinsetMin_subset_eq` without carrying proof terms in keys.

## References

- D. Aldous, *Minimization algorithms and random walk on the $d$-cube*, Annals of Probability 11
  (1983), no. 2, 403–413.
- D. C. Llewellyn, C. Tovey, and M. Trick, *Local optimization on graphs*, Discrete Applied
  Mathematics 23 (1989), no. 2, 157–178.
- S. Aaronson, *Lower bounds for local search by quantum arguments*, SIAM Journal on Computing 35
  (2006), no. 4, 804–824.
-/

@[expose] public section

section LocalMinimum

namespace QueryComplexity

variable {V W β γ : Type*}

/-- Let $G = (V, E)$ be a simple graph and $f : V \to \beta$ be a function into a preordered type.
A vertex $v \in V$ is a local minimum of $f$ on $G$ if $f(v) \le f(u)$ for every neighbor $u$ of
$v$ in $G$. -/
def IsLocalMin [Preorder β] (G : SimpleGraph V) (f : V → β) (v : V) : Prop :=
  ∀ ⦃u : V⦄, G.Adj v u → f v ≤ f u

/-- Definitional equality for `QueryComplexity.IsLocalMin`. -/
lemma isLocalMin_def [Preorder β] (G : SimpleGraph V) (f : V → β) (v : V) :
    IsLocalMin G f v = (∀ ⦃u : V⦄, G.Adj v u → f v ≤ f u) :=
  rfl

/-- Unfolding characterization of `QueryComplexity.IsLocalMin`. -/
@[simp, grind =]
lemma isLocalMin_iff [Preorder β] {G : SimpleGraph V} {f : V → β} {v : V} :
    IsLocalMin G f v ↔ ∀ ⦃u : V⦄, G.Adj v u → f v ≤ f u :=
  Iff.rfl

/-- Any global minimum of $f : V \to \beta$ is a local minimum on every simple graph $G$ on $V$. -/
lemma isLocalMin_of_forall_le [Preorder β] (G : SimpleGraph V) {f : V → β} {v : V}
    (hv : ∀ u : V, f v ≤ f u) : IsLocalMin G f v :=
  fun u _ ↦ hv u

/-- Every vertex is a local minimum of a constant function. -/
lemma isLocalMin_const [Preorder β] (G : SimpleGraph V) (b : β) (v : V) :
    IsLocalMin G (fun _ ↦ b) v :=
  fun _ _ ↦ le_rfl

/-- Every vertex is a local minimum on the empty graph $\bot$. -/
lemma isLocalMin_bot [Preorder β] (f : V → β) (v : V) :
    IsLocalMin (⊥ : SimpleGraph V) f v :=
  fun _ hadj ↦ False.elim hadj

/-- On a subsingleton vertex type, every vertex is a local minimum. -/
lemma isLocalMin_of_subsingleton [Subsingleton V] [Preorder β] (G : SimpleGraph V) (f : V → β)
    (v : V) : IsLocalMin G f v :=
  fun u hadj ↦ False.elim (hadj.ne (Subsingleton.elim v u))

/-- Monotonicity of local minima under graph inclusion: if $H \le G$ (so $H$ is obtained from $G$
by deleting edges) and $v$ is a local minimum of $f$ on $G$, then $v$ is a local minimum of $f$
on $H$. -/
lemma IsLocalMin.mono [Preorder β] {G H : SimpleGraph V} (h : H ≤ G) {f : V → β} {v : V}
    (hv : IsLocalMin G f v) : IsLocalMin H f v :=
  fun _ hadj ↦ hv (h hadj)

/-- If $H \le G$ and $v$ is the unique local minimum of $f$ on $H$, then any local minimum $u$ of
$f$ on $G$ must equal $v$. -/
lemma IsLocalMin.eq_of_le_of_unique [Preorder β] {G H : SimpleGraph V} (h : H ≤ G) {f : V → β}
    {v u : V} (huniq : ∀ w, IsLocalMin H f w → w = v) (hu : IsLocalMin G f u) : u = v :=
  huniq u (hu.mono h)

/-- If $H \le G$, $v$ is the unique local minimum of $f$ on $H$, and $v$ is also a local minimum
of $f$ on $G$, then $v$ is the unique local minimum of $f$ on $G$. -/
lemma IsLocalMin.iff_eq_of_le_of_unique [Preorder β] {G H : SimpleGraph V} (h : H ≤ G) {f : V → β}
    {v u : V} (huniq : ∀ w, IsLocalMin H f w → w = v) (hv : IsLocalMin G f v) :
    IsLocalMin G f u ↔ u = v :=
  ⟨fun hu ↦ hu.eq_of_le_of_unique h huniq, fun huv ↦ huv ▸ hv⟩

/-- Invariance of `QueryComplexity.IsLocalMin` under graph isomorphism. -/
lemma isLocalMin_comp_iso_iff [Preorder β] {G : SimpleGraph V} {G' : SimpleGraph W} (e : G ≃g G')
    {f : W → β} {v : V} : IsLocalMin G (f ∘ e) v ↔ IsLocalMin G' f (e v) := by
  constructor
  · intro hv u hadj
    obtain ⟨w, rfl⟩ := e.surjective u
    exact hv (e.map_adj_iff.mp hadj)
  · intro hv u hadj
    exact hv (e.map_adj_iff.mpr hadj)

/-- Invariance of `QueryComplexity.IsLocalMin` under order isomorphism of the codomain. -/
lemma isLocalMin_comp_orderIso_iff [Preorder β] [Preorder γ] (G : SimpleGraph V) (e : β ≃o γ)
    (f : V → β) (v : V) : IsLocalMin G (e ∘ f) v ↔ IsLocalMin G f v := by
  simp only [isLocalMin_iff, Function.comp_apply, OrderIso.le_iff_le]

/-- If $r$ is a relation on $V$ refining strict inequality of $f$
(so $f(u) < f(w) \implies r(u,w)$), then any vertex $v$ with no $r$-smaller neighbor is a local
minimum of $f$. -/
lemma isLocalMin_of_rel [LinearOrder β] {G : SimpleGraph V} {r : V → V → Prop} {f : V → β}
    (hr : ∀ u w, f u < f w → r u w) {v : V} (hv : ∀ ⦃u : V⦄, G.Adj v u → ¬ r u v) :
    IsLocalMin G f v := by
  intro u hadj
  by_contra! hlt
  exact hv hadj (hr u v hlt)

/-- Non-vacuity witness: vertex $0$ is a local minimum of `Fin.val` on the complete graph on
$3$ vertices. -/
lemma isLocalMin_top_fin_three_zero :
    IsLocalMin (⊤ : SimpleGraph (Fin 3)) Fin.val (0 : Fin 3) := by
  intro u _
  exact Nat.zero_le u.val

/-- Non-tautology witness: vertex $1$ is not a local minimum of `Fin.val` on the complete graph on
$3$ vertices. -/
lemma not_isLocalMin_top_fin_three_one :
    ¬ IsLocalMin (⊤ : SimpleGraph (Fin 3)) Fin.val (1 : Fin 3) := by
  intro h
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 1 0 := by decide
  have hle : (1 : ℕ) ≤ 0 := h hadj
  exact Nat.not_succ_le_zero 0 hle

end QueryComplexity

end LocalMinimum

section FiniteSetMinima

namespace QueryComplexity

variable {V β : Type*}

/-- Chosen global minimum vertex of $f : V \to \beta$ on a finite nonempty type $V$. -/
noncomputable def globalMinVertex [Finite V] [Nonempty V] [LinearOrder β] (f : V → β) : V :=
  (Finite.exists_min f).choose

/-- Definitional equality for `QueryComplexity.globalMinVertex`. -/
lemma globalMinVertex_def [Finite V] [Nonempty V] [LinearOrder β] (f : V → β) :
    globalMinVertex f = (Finite.exists_min f).choose :=
  rfl

/-- The vertex `QueryComplexity.globalMinVertex` minimizes $f$ over all vertices in $V$. -/
lemma globalMinVertex_le [Finite V] [Nonempty V] [LinearOrder β] (f : V → β) (u : V) :
    f (globalMinVertex f) ≤ f u :=
  (Finite.exists_min f).choose_spec u

/-- The global minimum vertex `QueryComplexity.globalMinVertex` is a local minimum on every simple
graph $G$ on $V$. -/
lemma isLocalMin_globalMinVertex [Finite V] [Nonempty V] [LinearOrder β] (G : SimpleGraph V)
    (f : V → β) : IsLocalMin G f (globalMinVertex f) :=
  isLocalMin_of_forall_le G (globalMinVertex_le f)

/-- Every function $f : V \to \beta$ into a linearly ordered type on a finite nonempty graph $G$
has at least one local minimum. -/
lemma exists_isLocalMin [Finite V] [Nonempty V] [LinearOrder β] (G : SimpleGraph V) (f : V → β) :
    ∃ v : V, IsLocalMin G f v :=
  ⟨globalMinVertex f, isLocalMin_globalMinVertex G f⟩

/-- Chooses an element $x \in S$ minimizing $\rho : S \to \beta$ on a nonempty finite set $S$. -/
noncomputable def finsetArgmin [LinearOrder β] {S : Finset V} (hS : S.Nonempty) (resp : S → β) :
    S :=
  (S.attach.exists_min_image resp (Finset.attach_nonempty_iff.mpr hS)).choose

/-- Definitional equality for `QueryComplexity.finsetArgmin`. -/
lemma finsetArgmin_def [LinearOrder β] {S : Finset V} (hS : S.Nonempty) (resp : S → β) :
    finsetArgmin hS resp =
      (S.attach.exists_min_image resp (Finset.attach_nonempty_iff.mpr hS)).choose :=
  rfl

/-- The underlying vertex of `QueryComplexity.finsetArgmin` belongs to $S$. -/
lemma finsetArgmin_mem [LinearOrder β] {S : Finset V} (hS : S.Nonempty) (resp : S → β) :
    (finsetArgmin hS resp).val ∈ S :=
  (finsetArgmin hS resp).property

/-- `QueryComplexity.finsetArgmin` achieves a value at most $\rho(y)$ for every $y \in S$. -/
lemma finsetArgmin_le [LinearOrder β] {S : Finset V} (hS : S.Nonempty) (resp : S → β) (y : S) :
    resp (finsetArgmin hS resp) ≤ resp y :=
  (S.attach.exists_min_image resp (Finset.attach_nonempty_iff.mpr hS)).choose_spec.2 y
    (Finset.mem_attach S y)

end QueryComplexity

end FiniteSetMinima

section ResponseExtension

namespace QueryComplexity

variable {V β : Type*} [DecidableEq V]

/-- Extend a local oracle response $\rho : B \to \beta$ on a finite set $B \subseteq V$ to a total
function $V \to \beta$ using a default value $v_0 \in \beta$ outside $B$. -/
def extendFromFinset (B : Finset V) (val₀ : β) (resp : B → β) : V → β :=
  fun w ↦ if hw : w ∈ B then resp ⟨w, hw⟩ else val₀

/-- Definitional equality for `QueryComplexity.extendFromFinset`. -/
lemma extendFromFinset_def (B : Finset V) (val₀ : β) (resp : B → β) :
    extendFromFinset B val₀ resp = fun w ↦ if hw : w ∈ B then resp ⟨w, hw⟩ else val₀ :=
  rfl

/-- `QueryComplexity.extendFromFinset` agrees with $\rho$ on every vertex $w \in B$. -/
@[simp, grind =]
lemma extendFromFinset_eq_of_mem (B : Finset V) (val₀ : β) (resp : B → β)
    {w : V} (hw : w ∈ B) :
    extendFromFinset B val₀ resp w = resp ⟨w, hw⟩ := by
  simp [extendFromFinset, hw]

/-- Outside $B$, `QueryComplexity.extendFromFinset` returns the default value $v_0$. -/
@[simp, grind =]
lemma extendFromFinset_notMem (B : Finset V) (val₀ : β) (resp : B → β)
    {w : V} (hw : w ∉ B) :
    extendFromFinset B val₀ resp w = val₀ := by
  simp [extendFromFinset, hw]

/-- When $\rho$ is the restriction of $f : V \to \beta$ to $B$, `QueryComplexity.extendFromFinset`
agrees with $f$ on every vertex $w \in B$. -/
lemma extendFromFinset_restr_eq_of_mem (B : Finset V) (val₀ : β) (f : V → β)
    {w : V} (hw : w ∈ B) :
    extendFromFinset B val₀ (fun x : B ↦ f x.val) w = f w := by
  simp [extendFromFinset, hw]

/-- Combine oracle responses on $Q$ and $B$ into an oracle response on $Q \cup B$. -/
def combineResp {Q B : Finset V} (respQ : Q → β) (respB : B → β) :
    (Q ∪ B : Finset V) → β :=
  fun x ↦
    if hx : x.val ∈ Q then
      respQ ⟨x.val, hx⟩
    else
      respB ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩

/-- Definitional equality for `QueryComplexity.combineResp`. -/
lemma combineResp_def {Q B : Finset V} (respQ : Q → β) (respB : B → β) :
    combineResp respQ respB =
      fun x ↦
        if hx : x.val ∈ Q then
          respQ ⟨x.val, hx⟩
        else
          respB ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩ :=
  rfl

/-- On a vertex $x \in Q \cup B$ belonging to $Q$, `QueryComplexity.combineResp` evaluates to the
first local response. -/
@[simp, grind =]
lemma combineResp_apply_of_mem {Q B : Finset V} (respQ : Q → β) (respB : B → β)
    (x : (Q ∪ B : Finset V)) (hx : x.val ∈ Q) :
    combineResp respQ respB x = respQ ⟨x.val, hx⟩ := by
  simp [combineResp, hx]

/-- On a vertex $x \in Q \cup B$ outside $Q$, `QueryComplexity.combineResp` evaluates to the second
local response. -/
@[simp, grind =]
lemma combineResp_apply_of_notMem {Q B : Finset V} (respQ : Q → β)
    (respB : B → β) (x : (Q ∪ B : Finset V)) (hx : x.val ∉ Q) :
    combineResp respQ respB x =
      respB ⟨x.val, (Finset.mem_union.mp x.property).resolve_left hx⟩ := by
  simp [combineResp, hx]

/-- When both arguments are restrictions of $f : V \to \beta$, `QueryComplexity.combineResp`
equals the restriction of $f$ to $Q \cup B$. -/
@[simp]
lemma combineResp_eval {Q B : Finset V} (f : V → β) :
    combineResp (fun x : Q ↦ f x.val) (fun x : B ↦ f x.val) =
      (fun x : (Q ∪ B : Finset V) ↦ f x.val) := by
  ext x
  by_cases hx : x.val ∈ Q
  · rw [combineResp_apply_of_mem _ _ x hx]
  · rw [combineResp_apply_of_notMem _ _ x hx]

end QueryComplexity

end ResponseExtension

section LexicographicMinimum

namespace QueryComplexity

variable {V β : Type*} [Fintype V]

/-- Lexicographic key $(\rho(x), \iota(x))$ breaking ties in $\rho : S \to \beta$ by vertex
enumeration index. -/
noncomputable def finsetLexKey {S : Finset V} (resp : S → β) (x : S) :
    β ×ₗ Fin (Fintype.card V) :=
  toLex (resp x, Fintype.equivFin V x.val)

/-- Definitional equality for `QueryComplexity.finsetLexKey`. -/
lemma finsetLexKey_def {S : Finset V} (resp : S → β) :
    finsetLexKey resp = fun x ↦ toLex (resp x, Fintype.equivFin V x.val) :=
  rfl

/-- Pointwise evaluation of `QueryComplexity.finsetLexKey`. -/
@[simp, grind =]
lemma finsetLexKey_apply {S : Finset V} (resp : S → β) (x : S) :
    finsetLexKey resp x = toLex (resp x, Fintype.equivFin V x.val) :=
  rfl

/-- `QueryComplexity.finsetLexKey` is injective on $S$. -/
lemma finsetLexKey_injective {S : Finset V} (resp : S → β) :
    Function.Injective (finsetLexKey resp) := by
  intro x y hxy
  rw [finsetLexKey_apply, finsetLexKey_apply] at hxy
  have hpair : (resp x, Fintype.equivFin V x.val) = (resp y, Fintype.equivFin V y.val) :=
    congrArg ofLex hxy
  have hfin : Fintype.equivFin V x.val = Fintype.equivFin V y.val :=
    congrArg Prod.snd hpair
  exact Subtype.ext ((Fintype.equivFin V).injective hfin)

/-- Unique element of $S$ minimizing `QueryComplexity.finsetLexKey`. -/
noncomputable def lexSubtypeMin [LinearOrder β] {S : Finset V} (hS : S.Nonempty)
    (resp : S → β) : S :=
  finsetArgmin hS (finsetLexKey resp)

/-- Definitional equality for `QueryComplexity.lexSubtypeMin`. -/
lemma lexSubtypeMin_def [LinearOrder β] {S : Finset V} (hS : S.Nonempty) (resp : S → β) :
    lexSubtypeMin hS resp = finsetArgmin hS (finsetLexKey resp) :=
  rfl

/-- `QueryComplexity.lexSubtypeMin` minimizes `QueryComplexity.finsetLexKey` over $S$. -/
lemma finsetLexKey_lexSubtypeMin_le [LinearOrder β] {S : Finset V} (hS : S.Nonempty)
    (resp : S → β) (y : S) :
    finsetLexKey resp (lexSubtypeMin hS resp) ≤ finsetLexKey resp y :=
  finsetArgmin_le hS (finsetLexKey resp) y

/-- `QueryComplexity.lexSubtypeMin` minimizes $\rho$ over $S$. -/
lemma resp_lexSubtypeMin_le [LinearOrder β] {S : Finset V} (hS : S.Nonempty)
    (resp : S → β) (y : S) :
    resp (lexSubtypeMin hS resp) ≤ resp y := by
  have hle := finsetLexKey_lexSubtypeMin_le hS resp y
  by_contra! hlt
  exact not_lt_of_ge hle (Prod.Lex.left _ _ hlt)

/-- Uniqueness characterization of `QueryComplexity.lexSubtypeMin`: an element $x \in S$ equals the
lexicographic minimum if and only if its lexicographic key is at most that of every $y \in S$. -/
lemma eq_lexSubtypeMin_iff [LinearOrder β] {S : Finset V} (hS : S.Nonempty)
    (resp : S → β) (x : S) :
    x = lexSubtypeMin hS resp ↔ ∀ y : S, finsetLexKey resp x ≤ finsetLexKey resp y := by
  constructor
  · rintro rfl
    exact finsetLexKey_lexSubtypeMin_le hS resp
  · intro hx
    exact finsetLexKey_injective resp (le_antisymm (hx _) (finsetLexKey_lexSubtypeMin_le hS resp x))

/-- Vertex in $S$ minimizing $f : V \to \beta$ under lexicographic tie-breaking. -/
noncomputable def lexFinsetMin [LinearOrder β] {S : Finset V} (hS : S.Nonempty)
    (f : V → β) : V :=
  (lexSubtypeMin hS (fun x : S ↦ f x.val)).val

/-- Definitional equality for `QueryComplexity.lexFinsetMin`. -/
lemma lexFinsetMin_def [LinearOrder β] {S : Finset V} (hS : S.Nonempty) (f : V → β) :
    lexFinsetMin hS f = (lexSubtypeMin hS (fun x : S ↦ f x.val)).val :=
  rfl

/-- The vertex `QueryComplexity.lexFinsetMin` belongs to $S$. -/
lemma lexFinsetMin_mem [LinearOrder β] {S : Finset V} (hS : S.Nonempty) (f : V → β) :
    lexFinsetMin hS f ∈ S :=
  (lexSubtypeMin hS (fun x : S ↦ f x.val)).property

/-- The vertex `QueryComplexity.lexFinsetMin` has value at most $f(v)$ for every $v \in S$. -/
lemma le_of_mem_lexFinsetMin [LinearOrder β] {S : Finset V} (hS : S.Nonempty)
    (f : V → β) {v : V} (hv : v ∈ S) :
    f (lexFinsetMin hS f) ≤ f v :=
  resp_lexSubtypeMin_le hS (fun x : S ↦ f x.val) ⟨v, hv⟩

/-- Restriction property of the lexicographic minimum: if $S \subseteq T$ and the lexicographic
minimum of $f$ over $T$ belongs to $S$, then it is also the lexicographic minimum of $f$ over
$S$. -/
lemma lexFinsetMin_subset_eq [LinearOrder β] {S T : Finset V} (hS : S.Nonempty)
    (hT : T.Nonempty) (hsub : S ⊆ T) (f : V → β) (hmem : lexFinsetMin hT f ∈ S) :
    lexFinsetMin hS f = lexFinsetMin hT f := by
  set xT := lexSubtypeMin hT (fun x : T ↦ f x.val)
  have hxS : (⟨xT.val, hmem⟩ : S) = lexSubtypeMin hS (fun x : S ↦ f x.val) := by
    rw [eq_lexSubtypeMin_iff]
    intro y
    exact finsetLexKey_lexSubtypeMin_le hT (fun x : T ↦ f x.val) ⟨y.val, hsub y.property⟩
  exact (congrArg Subtype.val hxS).symm

/-- When updating $Q$ to $Q \cup B$, the new lexicographic minimum belongs to
$\{\mathrm{lexFinsetMin}(Q, f)\} \cup B$. -/
lemma lexFinsetMin_union_mem [DecidableEq V] [LinearOrder β] {Q B : Finset V}
    (hQ : Q.Nonempty) (f : V → β) :
    lexFinsetMin (hQ.mono Finset.subset_union_left : (Q ∪ B).Nonempty) f ∈
      insert (lexFinsetMin hQ f) B := by
  set hQB : (Q ∪ B).Nonempty := hQ.mono Finset.subset_union_left
  set vNew := lexFinsetMin hQB f
  have hvNew : vNew ∈ Q ∪ B := lexFinsetMin_mem hQB f
  by_cases hvB : vNew ∈ B
  · exact Finset.mem_insert_of_mem hvB
  · have hvQ : vNew ∈ Q := (Finset.mem_union.mp hvNew).resolve_right hvB
    have heq : lexFinsetMin hQ f = vNew :=
      lexFinsetMin_subset_eq hQ hQB Finset.subset_union_left f hvQ
    exact Finset.mem_insert.mpr (Or.inl heq.symm)

end QueryComplexity

end LexicographicMinimum
