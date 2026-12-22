module

public import Mathlib.Data.Set.Card
public import Mathlib.ModelTheory.Semantics

/-!
# First-Order Team Semantics: Dependence, Inclusion, Independence, and Anonymity

General theory of Hodges–Väänänen–Galliani first-order team semantics over arbitrary
variable carriers `V` and first-order languages `L`:

1. **Assignments, Teams, and Tuple Evaluations** (`FirstOrder.Assignment`, `FirstOrder.Team`,
   `FirstOrder.evalTuple`, `FirstOrder.restrictFinset`): valuation maps `V → M`, sets of
   assignments `Set (V → M)`, tuple projections `xs.map s`, and finite-set restrictions.
2. **Team-Semantic Atomic Relations** (`FirstOrder.Team.ModelsDep`, `FirstOrder.Team.ModelsInc`,
   `FirstOrder.Team.ModelsIndep`, `FirstOrder.Team.ModelsAnon`, `FirstOrder.Team.ModelsKAnon`):
   dependence atoms $\mathrm{dep}(x, y)$, inclusion atoms $x \subseteq y$, independence atoms
   $x \perp y$, anonymity atoms $x \mathbin{\Upsilon} y$, and $k$-anonymity atoms
   $x \mathbin{\Upsilon}_k y$ (using extended cardinalities `Set.encard` in `ℕ∞` to avoid
   infinite-team truncation defaults), together with finite-set equivalents, empty-team and
   union-closure properties, downward-closure separation, and cardinality/injective-witness
   characterizations.
3. **First-Order Team Logic Syntax and Semantics** (`FirstOrder.Language.TeamFormula`,
   `FirstOrder.Language.TeamFormula.TeamModels`, `FirstOrder.Language.TeamFormula.IsFlat`):
   syntax and team satisfaction for first-order formulas with dependence, inclusion, independence,
   and anonymity atoms under conjunction, tensor split disjunction, inquisitive disjunction,
   intuitionistic implication, lax existential quantification, and universal quantification,
   including the characterization of intuitionistic implication with flat antecedents and
   Galliani's definability of anonymity atoms in inclusion logic.

## Main declarations

- `FirstOrder.Assignment`, `FirstOrder.Team`, `FirstOrder.evalTuple`, `FirstOrder.restrictFinset`.
- `FirstOrder.Team.ModelsDep`, `FirstOrder.Team.ModelsInc`, `FirstOrder.Team.ModelsIndep`,
  `FirstOrder.Team.ModelsAnon`, `FirstOrder.Team.ModelsKAnon`, `FirstOrder.Team.ModelsAnonSet`,
  `FirstOrder.Team.ModelsKAnonSet`.
- `FirstOrder.Team.modelsKAnon_iff_exists_fin_injective`,
  `FirstOrder.Team.modelsKAnon_two_iff_modelsAnon`, `FirstOrder.Team.modelsAnon_iUnion`,
  `FirstOrder.Team.modelsKAnon_iUnion`, `FirstOrder.Team.exists_not_downward_closed_modelsAnon`,
  `FirstOrder.Team.exists_not_upward_closed_modelsAnon`,
  `FirstOrder.Team.exists_modelsIndep_not_modelsAnon`.
- `FirstOrder.Language.TeamFormula`, `FirstOrder.Language.TeamFormula.TeamModels`,
  `FirstOrder.Language.TeamFormula.IsFlat`,
  `FirstOrder.Language.TeamFormula.IsFlat.teamModels_iff_forall_singleton`,
  `FirstOrder.Language.TeamFormula.teamModels_imp_of_isFlat`,
  `FirstOrder.Language.TeamFormula.anonInclusionFormula`,
  `FirstOrder.Language.TeamFormula.teamModels_anonInclusionFormula_iff`.

## References

* Jouko Väänänen, *An atom's worth of anonymity*, arXiv:2210.07834 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u v w u'

namespace FirstOrder

section AssignmentsAndTeams

variable {V : Type u} {M : Type v}

/-- A first-order variable assignment mapping variables in `V` to elements of `M`. -/
abbrev Assignment (V : Type u) (M : Type v) : Type max u v := V → M

/-- A first-order team over `V` in `M`: a set of variable assignments `V → M`. -/
abbrev Team (V : Type u) (M : Type v) : Type max u v := Set (Assignment V M)

/-- Evaluation `s(x)` of a finite sequence of variables `xs : List V` under assignment `s`. -/
def evalTuple (s : Assignment V M) (xs : List V) : List M := xs.map s

@[simp, grind =]
lemma evalTuple_nil (s : Assignment V M) : evalTuple s [] = [] := rfl

@[simp, grind =]
lemma evalTuple_cons (s : Assignment V M) (x : V) (xs : List V) :
    evalTuple s (x :: xs) = s x :: evalTuple s xs := rfl

@[simp, grind =]
lemma evalTuple_append (s : Assignment V M) (xs ys : List V) :
    evalTuple s (xs ++ ys) = evalTuple s xs ++ evalTuple s ys := List.map_append

@[simp, grind =]
lemma evalTuple_length (s : Assignment V M) (xs : List V) :
    (evalTuple s xs).length = xs.length := List.length_map _

@[simp, grind =]
lemma evalTuple_eq_iff {s s' : Assignment V M} {xs : List V} :
    evalTuple s xs = evalTuple s' xs ↔ ∀ x ∈ xs, s x = s' x :=
  List.map_eq_map_iff

lemma evalTuple_ne_iff {s s' : Assignment V M} {xs : List V} :
    evalTuple s xs ≠ evalTuple s' xs ↔ ∃ x ∈ xs, s x ≠ s' x := by
  rw [ne_eq, evalTuple_eq_iff]
  push Not
  rfl

lemma evalTuple_congr {s s' : Assignment V M} {xs : List V} (h : ∀ x ∈ xs, s x = s' x) :
    evalTuple s xs = evalTuple s' xs :=
  evalTuple_eq_iff.mpr h

lemma evalTuple_eq_of_perm {s s' : Assignment V M} {xs xs' : List V} (hp : xs.Perm xs') :
    evalTuple s xs = evalTuple s' xs ↔ evalTuple s xs' = evalTuple s' xs' := by
  simp only [evalTuple_eq_iff]
  exact ⟨fun h x hx ↦ h x (hp.mem_iff.mpr hx), fun h x hx ↦ h x (hp.mem_iff.mp hx)⟩

/-- Restriction of an assignment `s : V → M` to a finite set of variables `A : Finset V`. -/
def restrictFinset (s : Assignment V M) (A : Finset V) : A → M := fun x ↦ s x.val

@[simp, grind =]
lemma restrictFinset_eq_iff {s s' : Assignment V M} {A : Finset V} :
    restrictFinset s A = restrictFinset s' A ↔ ∀ x ∈ A, s x = s' x := by
  simp [restrictFinset, funext_iff]

lemma evalTuple_eq_iff_restrictFinset [DecidableEq V] {s s' : Assignment V M} {xs : List V} :
    evalTuple s xs = evalTuple s' xs ↔
      restrictFinset s xs.toFinset = restrictFinset s' xs.toFinset := by
  simp

end AssignmentsAndTeams

namespace Team

section Atoms

variable {V : Type u} {M : Type v}

/-- Team satisfaction of the dependence atom $\mathrm{dep}(x, y)$: assignments in `X`
agreeing on `x` must agree on `y`. -/
def ModelsDep (X : Team V M) (x y : List V) : Prop :=
  ∀ s ∈ X, ∀ s' ∈ X, evalTuple s x = evalTuple s' x → evalTuple s y = evalTuple s' y

/-- Team satisfaction of the inclusion atom $x \subseteq y$: `x` and `y` have equal length and
every tuple `s(x)` for `s ∈ X` appears as `s'(y)` for some `s' ∈ X`. -/
def ModelsInc (X : Team V M) (x y : List V) : Prop :=
  x.length = y.length ∧ ∀ s ∈ X, ∃ s' ∈ X, evalTuple s x = evalTuple s' y

/-- Team satisfaction of the independence atom $x \perp y$: for any `s, s' ∈ X`, there exists
`s'' ∈ X` matching `s` on `x` and `s'` on `y`. -/
def ModelsIndep (X : Team V M) (x y : List V) : Prop :=
  ∀ s ∈ X, ∀ s' ∈ X, ∃ s'' ∈ X, evalTuple s'' x = evalTuple s x ∧ evalTuple s'' y = evalTuple s' y

/-- Team satisfaction of the anonymity atom $x \mathbin{\Upsilon} y$: for every `s ∈ X`, there
exists `s' ∈ X` with `s(x) = s'(x)` and `s(y) ≠ s'(y)`. -/
def ModelsAnon (X : Team V M) (x y : List V) : Prop :=
  ∀ s ∈ X, ∃ s' ∈ X, evalTuple s x = evalTuple s' x ∧ evalTuple s y ≠ evalTuple s' y

/-- The fiber of `y`-tuples realized in `X` alongside `s(x)`. -/
def anonFiber (X : Team V M) (x y : List V) (s : Assignment V M) : Set (List M) :=
  { v : List M | ∃ s' ∈ X, evalTuple s x = evalTuple s' x ∧ evalTuple s' y = v }

@[simp, grind =]
lemma mem_anonFiber_iff {X : Team V M} {x y : List V} {s : Assignment V M} {v : List M} :
    v ∈ anonFiber X x y s ↔ ∃ s' ∈ X, evalTuple s x = evalTuple s' x ∧ evalTuple s' y = v :=
  Iff.rfl

/-- Team satisfaction of the $k$-anonymity atom $x \mathbin{\Upsilon}_k y$: for every `s ∈ X`,
the fiber `{s'(y) | s' ∈ X ∧ s(x) = s'(x)}` has extended cardinality at least `k` in `ℕ∞`. -/
def ModelsKAnon (X : Team V M) (k : ℕ) (x y : List V) : Prop :=
  ∀ s ∈ X, (k : ℕ∞) ≤ (anonFiber X x y s).encard

/-- Finite-set version of the anonymity atom over `Finset V`. -/
def ModelsAnonSet (X : Team V M) (x y : Finset V) : Prop :=
  ∀ s ∈ X, ∃ s' ∈ X,
    restrictFinset s x = restrictFinset s' x ∧ restrictFinset s y ≠ restrictFinset s' y

/-- Finite-set version of the $k$-anonymity atom over `Finset V`. -/
def ModelsKAnonSet (X : Team V M) (k : ℕ) (x y : Finset V) : Prop :=
  ∀ s ∈ X, (k : ℕ∞) ≤ { f : y → M | ∃ s' ∈ X,
    restrictFinset s x = restrictFinset s' x ∧ restrictFinset s' y = f }.encard

lemma modelsAnon_iff_modelsAnonSet [DecidableEq V] (X : Team V M) (x y : List V) :
    X.ModelsAnon x y ↔ X.ModelsAnonSet x.toFinset y.toFinset := by
  simp [ModelsAnon, ModelsAnonSet]

lemma modelsKAnon_iff_modelsKAnonSet [DecidableEq V] (X : Team V M) (k : ℕ) (x y : List V) :
    X.ModelsKAnon k x y ↔ X.ModelsKAnonSet k x.toFinset y.toFinset := by
  refine forall₂_congr fun s hs ↦ ?_
  have hbij :
      (anonFiber X x y s).encard =
        { f : y.toFinset → M | ∃ s' ∈ X,
          restrictFinset s x.toFinset = restrictFinset s' x.toFinset ∧
          restrictFinset s' y.toFinset = f }.encard := by
    refine Set.encard_congr
      { toFun := fun ⟨v, hv⟩ ↦
          ⟨fun z ↦
            if hzy : z.val ∈ y then
              v.getD (y.idxOf z.val) (s z.val)
            else s z.val, by
            rcases hv with ⟨s', hs', hxs, rfl⟩
            refine ⟨s', hs', ?_, ?_⟩
            · simpa [evalTuple_eq_iff_restrictFinset] using hxs
            · ext ⟨z, hz⟩
              have hzy : z ∈ y := List.mem_toFinset.mp hz
              simp [restrictFinset, evalTuple, hzy, List.getD_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_idxOf hzy]⟩
        invFun := fun ⟨f, hf⟩ ↦
          ⟨y.attach.map fun z ↦ f ⟨z.val, List.mem_toFinset.mpr z.property⟩, by
            rcases hf with ⟨s', hs', hxs, rfl⟩
            refine ⟨s', hs', ?_, ?_⟩
            · simpa [evalTuple_eq_iff_restrictFinset] using hxs
            · simp [evalTuple, restrictFinset]⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨v, s', hs', hxs, rfl⟩
      ext1
      dsimp only
      refine List.ext_getElem (by simp [evalTuple]) fun i hi₁ hi₂ ↦ ?_
      have hiy : i < y.length := by simpa [evalTuple] using hi₂
      have hmem : y[i]'hiy ∈ y := List.getElem_mem hiy
      simp only [evalTuple, List.getElem_attach, List.getElem_map, hmem, dite_true,
        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_idxOf hmem,
        Option.map_some, Option.getD_some]
    · rintro ⟨f, s', hs', hxs, rfl⟩
      ext ⟨z, hz⟩
      have hzy : z ∈ y := List.mem_toFinset.mp hz
      have hattach : (y.attach.map fun w ↦ s' w.val) = y.map s' := by simp
      simp [restrictFinset, hzy, hattach, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_idxOf hzy]
  rw [hbij]

@[simp]
lemma modelsDep_empty (x y : List V) : (∅ : Team V M).ModelsDep x y := by
  intro s hs; exact False.elim hs

@[simp]
lemma modelsInc_empty (x y : List V) :
    (∅ : Team V M).ModelsInc x y ↔ x.length = y.length := by
  simp [ModelsInc]

@[simp]
lemma modelsIndep_empty (x y : List V) : (∅ : Team V M).ModelsIndep x y := by
  intro s hs; exact False.elim hs

@[simp]
lemma modelsAnon_empty (x y : List V) : (∅ : Team V M).ModelsAnon x y := by
  intro s hs; exact False.elim hs

@[simp]
lemma modelsKAnon_empty (k : ℕ) (x y : List V) : (∅ : Team V M).ModelsKAnon k x y := by
  intro s hs; exact False.elim hs

lemma ModelsDep.anti {X Y : Team V M} {x y : List V} (h : X.ModelsDep x y) (hYX : Y ⊆ X) :
    Y.ModelsDep x y :=
  fun s hs s' hs' hxeq ↦ h s (hYX hs) s' (hYX hs') hxeq

lemma modelsInc_iUnion {ι : Sort*} {X : ι → Team V M} {x y : List V} (hlen : x.length = y.length)
    (h : ∀ i, (X i).ModelsInc x y) : ModelsInc (⋃ i, X i) x y := by
  refine ⟨hlen, fun s hs ↦ ?_⟩
  rcases Set.mem_iUnion.mp hs with ⟨i, hsi⟩
  rcases (h i).2 s hsi with ⟨s', hs'i, heq⟩
  exact ⟨s', Set.mem_iUnion.mpr ⟨i, hs'i⟩, heq⟩

lemma modelsAnon_iUnion {ι : Sort*} {X : ι → Team V M} {x y : List V}
    (h : ∀ i, (X i).ModelsAnon x y) : ModelsAnon (⋃ i, X i) x y := by
  intro s hs
  rcases Set.mem_iUnion.mp hs with ⟨i, hsi⟩
  rcases h i s hsi with ⟨s', hs'i, hxeq, hyne⟩
  exact ⟨s', Set.mem_iUnion.mpr ⟨i, hs'i⟩, hxeq, hyne⟩

lemma modelsKAnon_iUnion {ι : Sort*} {X : ι → Team V M} {k : ℕ} {x y : List V}
    (h : ∀ i, (X i).ModelsKAnon k x y) : ModelsKAnon (⋃ i, X i) k x y := by
  intro s hs
  rcases Set.mem_iUnion.mp hs with ⟨i, hsi⟩
  refine (h i s hsi).trans (Set.encard_le_encard ?_)
  rintro v ⟨s', hs'i, hxeq, hyeq⟩
  exact ⟨s', Set.mem_iUnion.mpr ⟨i, hs'i⟩, hxeq, hyeq⟩

@[simp]
lemma modelsKAnon_zero (X : Team V M) (x y : List V) : X.ModelsKAnon 0 x y := by
  intro s _; simp

@[simp]
lemma modelsKAnon_one (X : Team V M) (x y : List V) : X.ModelsKAnon 1 x y := by
  intro s hs
  rw [Nat.cast_one, Set.one_le_encard_iff_nonempty]
  exact ⟨evalTuple s y, s, hs, rfl, rfl⟩

lemma modelsKAnon_two_iff_modelsAnon (X : Team V M) (x y : List V) :
    X.ModelsKAnon 2 x y ↔ X.ModelsAnon x y := by
  refine forall₂_congr fun s hs ↦ ?_
  constructor
  · intro h2
    have hlt : 1 < (anonFiber X x y s).encard :=
      lt_of_lt_of_le (by decide : (1 : ℕ∞) < ((2 : ℕ) : ℕ∞)) h2
    rcases Set.one_lt_encard_iff.mp hlt with
      ⟨a, b, ⟨sa, hsa, hxa, rfl⟩, ⟨sb, hsb, hxb, rfl⟩, hab⟩
    by_cases hya : evalTuple s y = evalTuple sa y
    · exact ⟨sb, hsb, hxb, by simpa [hya] using hab⟩
    · exact ⟨sa, hsa, hxa, hya⟩
  · rintro ⟨s', hs', hxeq, hyne⟩
    calc ((2 : ℕ) : ℕ∞)
      _ = ({evalTuple s y, evalTuple s' y} : Set (List M)).encard := (Set.encard_pair hyne).symm
      _ ≤ (anonFiber X x y s).encard :=
          Set.encard_le_encard (Set.pair_subset ⟨s, hs, rfl, rfl⟩ ⟨s', hs', hxeq, rfl⟩)

lemma modelsKAnon_iff_exists_fin_injective (X : Team V M) (k : ℕ) (x y : List V) :
    X.ModelsKAnon k x y ↔
      ∀ s ∈ X, ∃ f : Fin k → Assignment V M,
        (∀ i, f i ∈ X) ∧ (∀ i, evalTuple (f i) x = evalTuple s x) ∧
        Function.Injective (fun i ↦ evalTuple (f i) y) := by
  refine forall₂_congr fun s hs ↦ ?_
  rw [Set.le_encard_iff_exists_fin_injective]
  constructor
  · rintro ⟨g, hg, hginj⟩
    choose f hfX hfx hfy using hg
    refine ⟨f, hfX, fun i ↦ (hfx i).symm, fun i j hij ↦ hginj ?_⟩
    simpa [hfy] using hij
  · rintro ⟨f, hfX, hfx, hfinj⟩
    exact ⟨fun i ↦ evalTuple (f i) y, fun i ↦ ⟨f i, hfX i, (hfx i).symm, rfl⟩, hfinj⟩

lemma modelsKAnon_mono {X : Team V M} {k l : ℕ} {x y : List V} (hlk : l ≤ k)
    (h : X.ModelsKAnon k x y) : X.ModelsKAnon l x y :=
  fun s hs ↦ (Nat.cast_le.mpr hlk).trans (h s hs)

lemma ModelsAnon.not_modelsDep_of_nonempty {X : Team V M} {x y : List V}
    (hne : X.Nonempty) (han : X.ModelsAnon x y) : ¬ X.ModelsDep x y := by
  intro hdep
  rcases hne with ⟨s, hs⟩
  rcases han s hs with ⟨s', hs', hxeq, hyne⟩
  exact hyne (hdep s hs s' hs' hxeq)

/-- Anonymity atoms are not downward closed in general. -/
theorem exists_not_downward_closed_modelsAnon :
    ∃ (X Y : Team (Fin 2) Bool) (x y : List (Fin 2)),
      Y ⊆ X ∧ X.ModelsAnon x y ∧ ¬ Y.ModelsAnon x y := by
  let s₀ : Assignment (Fin 2) Bool := fun _ ↦ false
  let s₁ : Assignment (Fin 2) Bool := fun i ↦ if i = 0 then false else true
  refine ⟨{s₀, s₁}, {s₀}, [0], [1], Set.singleton_subset_iff.mpr (by simp), ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl
    · exact ⟨s₁, by simp, rfl, by decide⟩
    · exact ⟨s₀, by simp, rfl, by decide⟩
  · intro h
    rcases h s₀ rfl with ⟨s', hs', _, hyne⟩
    rw [Set.mem_singleton_iff] at hs'
    subst hs'
    exact hyne rfl

/-- Anonymity atoms are not upward closed in general. -/
theorem exists_not_upward_closed_modelsAnon :
    ∃ (X Y : Team (Fin 2) Bool) (x y : List (Fin 2)),
      X ⊆ Y ∧ X.ModelsAnon x y ∧ ¬ Y.ModelsAnon x y := by
  let s₀ : Assignment (Fin 2) Bool := fun _ ↦ false
  let s₁ : Assignment (Fin 2) Bool := fun i ↦ if i = 0 then false else true
  let s₂ : Assignment (Fin 2) Bool := fun i ↦ if i = 0 then true else false
  refine ⟨{s₀, s₁}, {s₀, s₁, s₂}, [0], [1], fun s hs ↦ by aesop, ?_, ?_⟩
  · intro s hs
    rcases hs with rfl | rfl
    · exact ⟨s₁, by simp, rfl, by decide⟩
    · exact ⟨s₀, by simp, rfl, by decide⟩
  · intro h
    rcases h s₂ (by simp) with ⟨s', hs', hxeq, hyne⟩
    rcases hs' with rfl | rfl | rfl
    · exact absurd (congrArg List.head? hxeq) (by decide)
    · exact absurd (congrArg List.head? hxeq) (by decide)
    · exact hyne rfl

/-- Independence $x \perp y$ does not imply anonymity $x \mathbin{\Upsilon} y$ (for instance when
`y` is constant on the team). -/
theorem exists_modelsIndep_not_modelsAnon :
    ∃ (X : Team (Fin 2) Bool) (x y : List (Fin 2)),
      X.ModelsIndep x y ∧ ¬ X.ModelsAnon x y := by
  let s₀ : Assignment (Fin 2) Bool := fun _ ↦ false
  refine ⟨{s₀}, [0], [1], ?_, ?_⟩
  · intro s hs s' hs'
    rw [Set.mem_singleton_iff] at hs hs'
    subst hs hs'
    exact ⟨s₀, rfl, rfl, rfl⟩
  · intro h
    rcases h s₀ rfl with ⟨s', hs', _, hyne⟩
    rw [Set.mem_singleton_iff] at hs'
    subst hs'
    exact hyne rfl

end Atoms

end Team

namespace Language

section TeamLogic

variable (L : Language.{u, w}) (V : Type u')

/-- Syntax of first-order team logic over language `L` and variable type `V`, extending classical
first-order formulas with dependence, inclusion, independence, and anonymity atoms. -/
inductive TeamFormula : Type max u w u' where
  /-- Classical first-order formula evaluated flatly across a team. -/
  | fo (φ : L.Formula V) : TeamFormula
  /-- Dependence atom $\mathrm{dep}(x, y)$. -/
  | dep (x y : List V) : TeamFormula
  /-- Inclusion atom $x \subseteq y$. -/
  | inc (x y : List V) : TeamFormula
  /-- Independence atom $x \perp y$. -/
  | indep (x y : List V) : TeamFormula
  /-- Anonymity atom $x \mathbin{\Upsilon} y$. -/
  | anon (x y : List V) : TeamFormula
  /-- $k$-anonymity atom $x \mathbin{\Upsilon}_k y$. -/
  | kAnon (k : ℕ) (x y : List V) : TeamFormula
  /-- Team falsum $\bot$ (satisfied only by the empty team). -/
  | bot : TeamFormula
  /-- Conjunction $\varphi \wedge \psi$. -/
  | and (φ ψ : TeamFormula) : TeamFormula
  /-- Tensor (split) disjunction $\varphi \otimes \psi$. -/
  | tensor (φ ψ : TeamFormula) : TeamFormula
  /-- Inquisitive / Boolean disjunction $\varphi \vee \psi$. -/
  | or (φ ψ : TeamFormula) : TeamFormula
  /-- Intuitionistic implication $\varphi \to \psi$. -/
  | imp (φ ψ : TeamFormula) : TeamFormula
  /-- Lax existential quantification $\exists v\, \varphi$. -/
  | ex (v : V) (φ : TeamFormula) : TeamFormula
  /-- Universal quantification $\forall v\, \varphi$. -/
  | all (v : V) (φ : TeamFormula) : TeamFormula

namespace TeamFormula

variable {L V} {M : Type v} [L.Structure M]

/-- Hodges–Väänänen–Galliani team semantics `X ⊨ φ` for first-order team logic formulas. -/
def TeamModels (X : Team V M) : L.TeamFormula V → Prop
  | .fo φ => ∀ s ∈ X, φ.Realize s
  | .dep x y => X.ModelsDep x y
  | .inc x y => X.ModelsInc x y
  | .indep x y => X.ModelsIndep x y
  | .anon x y => X.ModelsAnon x y
  | .kAnon k x y => X.ModelsKAnon k x y
  | .bot => X = ∅
  | .and φ ψ => TeamModels X φ ∧ TeamModels X ψ
  | .tensor φ ψ => ∃ X₁ X₂ : Team V M, X₁ ∪ X₂ = X ∧ TeamModels X₁ φ ∧ TeamModels X₂ ψ
  | .or φ ψ => TeamModels X φ ∨ TeamModels X ψ
  | .imp φ ψ => ∀ Y : Team V M, Y ⊆ X → TeamModels Y φ → TeamModels Y ψ
  | .ex v φ => ∃ F : Assignment V M → Set M, (∀ s ∈ X, (F s).Nonempty) ∧
      TeamModels { t : Assignment V M | ∃ s ∈ X, ∃ a ∈ F s, t v = a ∧ ∀ w, w ≠ v → t w = s w } φ
  | .all v φ =>
      TeamModels { t : Assignment V M | ∃ s ∈ X, ∃ a : M, t v = a ∧ ∀ w, w ≠ v → t w = s w } φ

@[simp, grind =]
lemma teamModels_fo (X : Team V M) (φ : L.Formula V) :
    TeamModels X (.fo φ) ↔ ∀ s ∈ X, φ.Realize s := Iff.rfl

@[simp, grind =]
lemma teamModels_dep (X : Team V M) (x y : List V) :
    TeamModels (L := L) X (.dep x y) ↔ X.ModelsDep x y := Iff.rfl

@[simp, grind =]
lemma teamModels_inc (X : Team V M) (x y : List V) :
    TeamModels (L := L) X (.inc x y) ↔ X.ModelsInc x y := Iff.rfl

@[simp, grind =]
lemma teamModels_indep (X : Team V M) (x y : List V) :
    TeamModels (L := L) X (.indep x y) ↔ X.ModelsIndep x y := Iff.rfl

@[simp, grind =]
lemma teamModels_anon (X : Team V M) (x y : List V) :
    TeamModels (L := L) X (.anon x y) ↔ X.ModelsAnon x y := Iff.rfl

@[simp, grind =]
lemma teamModels_kAnon (X : Team V M) (k : ℕ) (x y : List V) :
    TeamModels (L := L) X (.kAnon k x y) ↔ X.ModelsKAnon k x y := Iff.rfl

@[simp, grind =]
lemma teamModels_bot (X : Team V M) :
    TeamModels X (.bot : L.TeamFormula V) ↔ X = ∅ := Iff.rfl

@[simp, grind =]
lemma teamModels_and (X : Team V M) (φ ψ : L.TeamFormula V) :
    TeamModels X (.and φ ψ) ↔ TeamModels X φ ∧ TeamModels X ψ := Iff.rfl

@[simp, grind =]
lemma teamModels_tensor (X : Team V M) (φ ψ : L.TeamFormula V) :
    TeamModels X (.tensor φ ψ) ↔
      ∃ X₁ X₂ : Team V M, X₁ ∪ X₂ = X ∧ TeamModels X₁ φ ∧ TeamModels X₂ ψ := Iff.rfl

@[simp, grind =]
lemma teamModels_or (X : Team V M) (φ ψ : L.TeamFormula V) :
    TeamModels X (.or φ ψ) ↔ TeamModels X φ ∨ TeamModels X ψ := Iff.rfl

@[simp, grind =]
lemma teamModels_imp (X : Team V M) (φ ψ : L.TeamFormula V) :
    TeamModels X (.imp φ ψ) ↔ ∀ Y : Team V M, Y ⊆ X → TeamModels Y φ → TeamModels Y ψ := Iff.rfl

@[simp, grind =]
lemma teamModels_ex (X : Team V M) (v : V) (φ : L.TeamFormula V) :
    TeamModels X (.ex v φ) ↔
      ∃ F : Assignment V M → Set M, (∀ s ∈ X, (F s).Nonempty) ∧
        TeamModels
          { t : Assignment V M | ∃ s ∈ X, ∃ a ∈ F s, t v = a ∧ ∀ w, w ≠ v → t w = s w } φ :=
  Iff.rfl

@[simp, grind =]
lemma teamModels_all (X : Team V M) (v : V) (φ : L.TeamFormula V) :
    TeamModels X (.all v φ) ↔
      TeamModels { t : Assignment V M | ∃ s ∈ X, ∃ a : M, t v = a ∧ ∀ w, w ≠ v → t w = s w } φ :=
  Iff.rfl

/-- Syntactic flatness predicate for team formulas built from first-order formulas, `⊥`, and `∧`. -/
def IsFlat : L.TeamFormula V → Prop
  | .fo _ | .bot => True
  | .and φ ψ => IsFlat φ ∧ IsFlat ψ
  | _ => False

lemma IsFlat.teamModels_iff_forall_singleton {φ : L.TeamFormula V} (hflat : φ.IsFlat)
    (X : Team V M) : TeamModels X φ ↔ ∀ s ∈ X, TeamModels ({s} : Team V M) φ := by
  induction φ with
  | fo ψ => simp only [teamModels_fo, Set.mem_singleton_iff, forall_eq]
  | bot =>
    simp only [teamModels_bot]
    exact ⟨fun h s hs ↦ by subst h; exact False.elim hs,
      fun h ↦ Set.eq_empty_of_forall_notMem fun s hs ↦
        (Set.singleton_nonempty s).ne_empty (h s hs)⟩
  | and ψ χ ih₁ ih₂ =>
    rcases hflat with ⟨h₁, h₂⟩
    simp only [teamModels_and, ih₁ h₁, ih₂ h₂]
    exact ⟨fun ⟨a, b⟩ s hs ↦ ⟨a s hs, b s hs⟩,
      fun h ↦ ⟨fun s hs ↦ (h s hs).1, fun s hs ↦ (h s hs).2⟩⟩
  | dep | inc | indep | anon | kAnon | tensor | or | imp | ex | all =>
    exact False.elim hflat

/-- Characterization of intuitionistic team implication `φ → ψ` when `φ` is flat: `ψ` must hold
on every subteam of `{s ∈ X | {s} ⊨ φ}`. -/
theorem teamModels_imp_of_isFlat {φ ψ : L.TeamFormula V} (hflat : φ.IsFlat) (X : Team V M) :
    TeamModels X (.imp φ ψ) ↔
      ∀ Y : Team V M, Y ⊆ { s ∈ X | TeamModels ({s} : Team V M) φ } → TeamModels Y ψ := by
  rw [teamModels_imp]
  constructor
  · intro h Y hY
    exact h Y (fun s hs ↦ (hY hs).1)
      ((hflat.teamModels_iff_forall_singleton Y).mpr fun s hs ↦ (hY hs).2)
  · intro h Y hYX hYφ
    exact h Y fun s hs ↦ ⟨hYX hs, (hflat.teamModels_iff_forall_singleton Y).mp hYφ s hs⟩

/-- Iterated lax existential quantification over a list of variables. -/
def exList (vs : List V) (φ : L.TeamFormula V) : L.TeamFormula V :=
  vs.foldr TeamFormula.ex φ

@[simp, grind =]
lemma exList_nil (φ : L.TeamFormula V) : exList [] φ = φ := rfl

@[simp, grind =]
lemma exList_cons (v : V) (vs : List V) (φ : L.TeamFormula V) :
    exList (v :: vs) φ = .ex v (exList vs φ) := rfl

end TeamFormula

variable {L V}

/-- First-order formula asserting that two variable tuples `u` and `y` have distinct evaluations. -/
def tupleNeqFormula (u y : List V) : L.Formula V :=
  BoundedFormula.not
    ((List.zipWith (fun a b ↦ Term.equal (Term.var a) (Term.var b)) u y).foldr (· ⊓ ·) ⊤)

private lemma realize_var_equal {M : Type v} [L.Structure M] (a b : V) (s : Assignment V M) :
    BoundedFormula.Realize ((Term.var a).equal (Term.var b) : L.BoundedFormula V 0) s default ↔
      s a = s b := by
  simp [Term.equal]

lemma realize_tupleNeqFormula {M : Type v} [L.Structure M] {u y : List V}
    (hlen : u.length = y.length) (s : Assignment V M) :
    (tupleNeqFormula (L := L) u y).Realize s ↔ evalTuple s u ≠ evalTuple s y := by
  unfold tupleNeqFormula Formula.Realize
  rw [BoundedFormula.realize_not, BoundedFormula.realize_foldr_inf]
  induction u generalizing y with
  | nil =>
    cases y with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a u ih =>
    cases y with
    | nil => simp at hlen
    | cons b y =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp,
        realize_var_equal, ih hlen, evalTuple_cons, ne_eq, List.cons.injEq, not_and_or]

/-- Galliani's inclusion-logic formula $\exists u (\neg (u = y) \wedge x u \subseteq x y)$
defining the anonymity atom $x \mathbin{\Upsilon} y$. -/
def TeamFormula.anonInclusionFormula (x y u : List V) : L.TeamFormula V :=
  .exList u (.and (.fo (tupleNeqFormula (L := L) u y)) (.inc (x ++ u) (x ++ y)))

private lemma teamModels_exList_iff {M : Type v} [L.Structure M] {u : List V} (hnodup : u.Nodup)
    {φ : L.TeamFormula V} {X : Team V M} :
    TeamFormula.TeamModels X (TeamFormula.exList u φ) ↔
      ∃ X' : Team V M,
        (∀ s ∈ X, ∃ t ∈ X', ∀ w, w ∉ u → t w = s w) ∧
        (∀ t ∈ X', ∃ s ∈ X, ∀ w, w ∉ u → t w = s w) ∧
        TeamFormula.TeamModels X' φ := by
  classical
  induction u generalizing X with
  | nil =>
    rw [TeamFormula.exList_nil]
    exact ⟨fun h ↦ ⟨X, fun s hs ↦ ⟨s, hs, fun _ _ ↦ rfl⟩,
      fun t ht ↦ ⟨t, ht, fun _ _ ↦ rfl⟩, h⟩,
      fun ⟨X', h₁, h₂, hφ⟩ ↦ by
        have hXX' : X = X' := Set.Subset.antisymm
          (fun s hs ↦ by
            rcases h₁ s hs with ⟨t, ht, hts⟩
            have : t = s := funext fun w ↦ hts w (List.not_mem_nil)
            rwa [← this])
          (fun t ht ↦ by
            rcases h₂ t ht with ⟨s, hs, hts⟩
            have : t = s := funext fun w ↦ hts w (List.not_mem_nil)
            rwa [this])
        rwa [hXX']⟩
  | cons v vs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hvvs, hvs⟩
    simp only [TeamFormula.exList_cons, TeamFormula.teamModels_ex, ih hvs]
    constructor
    · rintro ⟨F, hFne, X', h₁, h₂, hφ⟩
      refine ⟨X', fun s hs ↦ ?_, fun t ht ↦ ?_, hφ⟩
      · rcases hFne s hs with ⟨a, ha⟩
        rcases h₁ (Function.update s v a)
          ⟨s, hs, a, ha, Function.update_self v a s,
            fun w hw ↦ Function.update_of_ne hw a s⟩ with
          ⟨t, ht, htv⟩
        refine ⟨t, ht, fun w hw ↦ ?_⟩
        rw [List.mem_cons, not_or] at hw
        rw [htv w hw.2, Function.update_of_ne hw.1 a s]
      · rcases h₂ t ht with ⟨s', ⟨s, hs, a, _, _, hup⟩, htv⟩
        refine ⟨s, hs, fun w hw ↦ ?_⟩
        rw [List.mem_cons, not_or] at hw
        rw [htv w hw.2, hup w hw.1]
    · rintro ⟨X', h₁, h₂, hφ⟩
      let F : Assignment V M → Set M := fun s ↦
        { a : M | ∃ t ∈ X', (∀ w, w ∉ v :: vs → t w = s w) ∧ t v = a }
      refine ⟨F, fun s hs ↦ ?_, ?_⟩
      · rcases h₁ s hs with ⟨t, ht, hts⟩
        exact ⟨t v, t, ht, hts, rfl⟩
      · refine ⟨X', fun t₁ ht₁ ↦ ?_, fun t ht ↦ ?_, hφ⟩
        · rcases ht₁ with ⟨s, hs, a, ⟨t, ht, hts, rfl⟩, htv, hup⟩
          refine ⟨t, ht, fun w hw ↦ ?_⟩
          by_cases hwv : w = v
          · subst hwv; exact htv.symm
          · rw [hup w hwv]
            exact hts w (by simp [hwv, hw])
        · rcases h₂ t ht with ⟨s, hs, hts⟩
          refine ⟨Function.update s v (t v),
            ⟨s, hs, t v, ⟨t, ht, hts, rfl⟩, Function.update_self v (t v) s,
              fun w hw ↦ Function.update_of_ne hw (t v) s⟩,
            fun w hw ↦ ?_⟩
          by_cases hwv : w = v
          · subst hwv; simp
          · rw [Function.update_of_ne hwv (t v) s]
            exact hts w (by simp [hwv, hw])

private def assignList {M : Type v} (vs : List V) (vals : List M) (s : Assignment V M)
    [DecidableEq V] : Assignment V M :=
  (List.zip vs vals).foldr (fun p acc ↦ Function.update acc p.1 p.2) s

private lemma assignList_of_notMem {M : Type v} [DecidableEq V] (vs : List V) (vals : List M)
    (s : Assignment V M) {w : V} (hw : w ∉ vs) :
    assignList vs vals s w = s w := by
  induction vs generalizing vals with
  | nil => rfl
  | cons a vs ih =>
    cases vals with
    | nil => rfl
    | cons b vals =>
      simp only [assignList, List.zip_cons_cons, List.foldr_cons]
      rw [List.mem_cons, not_or] at hw
      rw [Function.update_of_ne hw.1]
      exact ih vals hw.2

private lemma evalTuple_assignList {M : Type v} [DecidableEq V] (vs : List V) (vals : List M)
    (s : Assignment V M) (hnd : vs.Nodup) (hvl : vs.length = vals.length) :
    evalTuple (assignList vs vals s) vs = vals := by
  induction vs generalizing vals with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => simp at hvl
  | cons a vs ih =>
    cases vals with
    | nil => simp at hvl
    | cons b vals =>
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, Nat.succ.injEq] at hvl
      simp only [assignList, List.zip_cons_cons, List.foldr_cons, evalTuple_cons,
        Function.update_self, List.cons.injEq, true_and]
      have hcongr : evalTuple (Function.update (assignList vs vals s) a b) vs =
          evalTuple (assignList vs vals s) vs :=
        evalTuple_congr fun w hw ↦
          Function.update_of_ne (fun hwa : w = a ↦ hnd.1 (hwa ▸ hw)) b (assignList vs vals s)
      exact hcongr.trans (ih vals hnd.2 hvl)

/-- Galliani's inclusion-logic definability of the anonymity atom (`main.tex` Section 1): when `u`
is a duplicate-free tuple of fresh variables of the same length as `y` disjoint from `x` and `y`,
a team satisfies `∃ u (¬ (u = y) ∧ x u ⊆ x y)` if and only if it satisfies `x ϒ y`. -/
theorem TeamFormula.teamModels_anonInclusionFormula_iff {M : Type v} [L.Structure M]
    {x y u : List V} (hlen : u.length = y.length) (hnodup : u.Nodup)
    (hux : ∀ w ∈ u, w ∉ x) (huy : ∀ w ∈ u, w ∉ y) (X : Team V M) :
    TeamModels X (anonInclusionFormula (L := L) x y u) ↔ X.ModelsAnon x y := by
  classical
  unfold anonInclusionFormula
  rw [teamModels_exList_iff hnodup]
  constructor
  · rintro ⟨X', h₁, h₂, hneq, _, hinc⟩ s hs
    rcases h₁ s hs with ⟨t, ht, hts⟩
    rcases hinc t ht with ⟨t', ht', heq⟩
    rcases h₂ t' ht' with ⟨s', hs', ht's'⟩
    have htx : evalTuple t x = evalTuple s x :=
      evalTuple_congr fun w hw ↦ hts w fun hwu ↦ hux w hwu hw
    have hty : evalTuple t y = evalTuple s y :=
      evalTuple_congr fun w hw ↦ hts w fun hwu ↦ huy w hwu hw
    have ht'x : evalTuple t' x = evalTuple s' x :=
      evalTuple_congr fun w hw ↦ ht's' w fun hwu ↦ hux w hwu hw
    have ht'y : evalTuple t' y = evalTuple s' y :=
      evalTuple_congr fun w hw ↦ ht's' w fun hwu ↦ huy w hwu hw
    simp only [evalTuple_append] at heq
    rcases List.append_inj heq (by simp) with ⟨hxx, huy_eq⟩
    refine ⟨s', hs', ?_, ?_⟩
    · rw [← htx, hxx, ht'x]
    · have hne_t : evalTuple t u ≠ evalTuple t y :=
        (realize_tupleNeqFormula (L := L) hlen t).mp (hneq t ht)
      rw [← hty, ← ht'y, ← huy_eq]
      exact hne_t.symm
  · intro han
    have hwit : ∀ s : Assignment V M, s ∈ X →
        ∃ s' ∈ X, evalTuple s x = evalTuple s' x ∧ evalTuple s y ≠ evalTuple s' y :=
      fun s hs ↦ han s hs
    let choosePartner : Assignment V M → Assignment V M := fun s ↦
      if hs : s ∈ X then (hwit s hs).choose else s
    let lift : Assignment V M → Assignment V M := fun s ↦
      assignList u (evalTuple (choosePartner s) y) s
    let X' : Team V M := lift '' X
    refine ⟨X', fun s hs ↦ ⟨lift s, ⟨s, hs, rfl⟩, fun w hw ↦ assignList_of_notMem _ _ _ hw⟩,
      fun t ⟨s, hs, hts⟩ ↦ ⟨s, hs, fun w hw ↦ hts ▸ assignList_of_notMem _ _ _ hw⟩, ?_, ?_, ?_⟩
    · rintro t ⟨s, hs, rfl⟩
      rw [realize_tupleNeqFormula (L := L) hlen]
      have hspec := (hwit s hs).choose_spec
      have hp : choosePartner s = (hwit s hs).choose := by simp [choosePartner, hs]
      have hlu : evalTuple (lift s) u = evalTuple (choosePartner s) y :=
        evalTuple_assignList u _ s hnodup (by simp [hlen])
      have hly : evalTuple (lift s) y = evalTuple s y :=
        evalTuple_congr fun w hw ↦ assignList_of_notMem _ _ _ fun hwu ↦ huy w hwu hw
      rw [hlu, hly, hp]
      exact hspec.2.2.symm
    · simp [hlen]
    · rintro t ⟨s, hs, rfl⟩
      refine ⟨lift (choosePartner s), ⟨choosePartner s, ?_, rfl⟩, ?_⟩
      · have hp : choosePartner s = (hwit s hs).choose := by simp [choosePartner, hs]
        rw [hp]
        exact (hwit s hs).choose_spec.1
      · have hspec := (hwit s hs).choose_spec
        have hp : choosePartner s = (hwit s hs).choose := by simp [choosePartner, hs]
        have hlu : evalTuple (lift s) u = evalTuple (hwit s hs).choose y :=
          (evalTuple_assignList u _ s hnodup (by simp [hlen])).trans (by rw [hp])
        have hlx : evalTuple (lift s) x = evalTuple s x :=
          evalTuple_congr fun w hw ↦ assignList_of_notMem _ _ _ fun hwu ↦ hux w hwu hw
        have hpx : evalTuple (lift (hwit s hs).choose) x = evalTuple (hwit s hs).choose x :=
          evalTuple_congr fun w hw ↦ assignList_of_notMem _ _ _ fun hwu ↦ hux w hwu hw
        have hpy : evalTuple (lift (hwit s hs).choose) y = evalTuple (hwit s hs).choose y :=
          evalTuple_congr fun w hw ↦ assignList_of_notMem _ _ _ fun hwu ↦ huy w hwu hw
        rw [hp, evalTuple_append, evalTuple_append, hlx, hlu, hpx, hpy]
        exact congrArg (· ++ evalTuple (hwit s hs).choose y) hspec.2.1

end TeamLogic

end Language

end FirstOrder
