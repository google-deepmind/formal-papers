module

public import PaperLib.Combinatorics.SimpleGraph.ColoredAmalgamation
public import PaperLib.Optimization.IntegerProgramming.FormulationSymmetry

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Symmetry Detection Graphs, Salvagnin Constructions, and Amalgamation

General and mixed-integer linear symmetry detection graphs (`IsGeneralSDG`, `LinearMIP.IsSDG`),
Salvagnin's bipartite formulation graph (`LinearMIP.salvagninSDG`) and its unconditionally
anchored extension (`LinearMIP.anchoredSalvagninSDG`), constraint joining
(`LinearMIP.joinConstraints`), and merged SDG amalgamation theorems under standard Lean axioms,
together with an explicit sharpness counterexample when anchor-color separation is omitted.

## Main declarations

- **General and linear SDGs**: `Optimization.IsGeneralSDG`, `Optimization.LinearMIP.IsSDG`,
  `Optimization.LinearMIP.isSDG_iff_isGeneralSDG`.
- **Salvagnin bipartite and anchored SDGs**:
  `Optimization.LinearMIP.salvagninSDG`,
  `Optimization.LinearMIP.salvagninSDG_aut_iff_isFormulationSymmetry`,
  `Optimization.LinearMIP.salvagninSDG_isSDG`,
  `Optimization.LinearMIP.anchoredSalvagninSDG`,
  `Optimization.LinearMIP.anchoredSalvagninSDG_isAnchored`,
  `Optimization.LinearMIP.anchoredSalvagninSDG_aut_iff_isFormulationSymmetry`,
  `Optimization.LinearMIP.anchoredSalvagninSDG_isSDG`.
- **Constraint joining and SDG amalgamation**:
  `Optimization.LinearMIP.joinConstraints`,
  `Optimization.LinearMIP.joinConstraints_feasible_iff`,
  `Optimization.LinearMIP.IsSymmetry.joinConstraints`,
  `Optimization.isGeneralSDG_amalgamate`,
  `Optimization.isGeneralSDG_amalgamate_add`,
  `Optimization.LinearMIP.isSDG_amalgamate`,
  `Optimization.LinearMIP.anchoredSalvagninSDG_amalgamate_isSDG`,
  `Optimization.LinearMIP.exists_anchored_sdgs_amalgamate_not_isSDG`.

## References

* Christopher Hojny, Cédric Roy, *A Framework for Handling and Exploiting Symmetry in Benders
  Decomposition*, arXiv:2511.22251 (2026) (source licensed under CC BY 4.0).
-/

namespace Optimization

open scoped Matrix

/-! ### Symmetry detection graphs and Salvagnin constructions -/

section SymmetryDetectionGraphs

/-- A colored graph `G` together with a map `ι : X → V` is a general symmetry detection graph
(SDG) for feasibility predicate `Feas` and objective `obj` if `ι` is injective and every
color-preserving automorphism `φ : ColoredAut G` restricts along `ι` to a permutation
`π : Equiv.Perm X` preserving both `obj` and `Feas`. -/
@[expose] public def IsGeneralSDG {X V α β : Type*} (Feas : (X → ℝ) → Prop) (obj : (X → ℝ) → ℝ)
    (G : SimpleGraph.ColoredGraph V α β) (ι : X → V) : Prop :=
  Function.Injective ι ∧
    ∀ φ : SimpleGraph.ColoredAut G, ∃ π : Equiv.Perm X,
      (∀ j : X, φ (ι j) = ι (π j)) ∧
      (∀ x : X → ℝ, obj x = obj (vecPerm π x)) ∧
      (∀ x : X → ℝ, Feas x ↔ Feas (vecPerm π x))

public lemma isGeneralSDG_def {X V α β : Type*} (Feas : (X → ℝ) → Prop) (obj : (X → ℝ) → ℝ)
    (G : SimpleGraph.ColoredGraph V α β) (ι : X → V) :
    IsGeneralSDG Feas obj G ι =
      (Function.Injective ι ∧
        ∀ φ : SimpleGraph.ColoredAut G, ∃ π : Equiv.Perm X,
          (∀ j : X, φ (ι j) = ι (π j)) ∧
          (∀ x : X → ℝ, obj x = obj (vecPerm π x)) ∧
          (∀ x : X → ℝ, Feas x ↔ Feas (vecPerm π x))) := rfl

public lemma isGeneralSDG_iff {X V α β : Type*} {Feas : (X → ℝ) → Prop}
    {obj : (X → ℝ) → ℝ} {G : SimpleGraph.ColoredGraph V α β} {ι : X → V} :
    IsGeneralSDG Feas obj G ι ↔
      Function.Injective ι ∧
        ∀ φ : SimpleGraph.ColoredAut G, ∃ π : Equiv.Perm X,
          (∀ j : X, φ (ι j) = ι (π j)) ∧
          (∀ x : X → ℝ, obj x = obj (vecPerm π x)) ∧
          (∀ x : X → ℝ, Feas x ↔ Feas (vecPerm π x)) := Iff.rfl

namespace LinearMIP

/-- A colored graph `G` with variable embedding `ι : n → V` is a symmetry detection graph (SDG)
for `P : LinearMIP m n` if `ι` is injective and every color-preserving automorphism
`φ : ColoredAut G` restricts along `ι` to a MIP symmetry `π` of `P`. -/
@[expose] public def IsSDG {m n V α β : Type*} [Fintype n] (P : LinearMIP m n)
    (G : SimpleGraph.ColoredGraph V α β) (ι : n → V) : Prop :=
  Function.Injective ι ∧
    ∀ φ : SimpleGraph.ColoredAut G, ∃ π : Equiv.Perm n,
      (∀ j : n, φ (ι j) = ι (π j)) ∧ P.IsSymmetry π

public lemma isSDG_def {m n V α β : Type*} [Fintype n] (P : LinearMIP m n)
    (G : SimpleGraph.ColoredGraph V α β) (ι : n → V) :
    P.IsSDG G ι =
      (Function.Injective ι ∧
        ∀ φ : SimpleGraph.ColoredAut G, ∃ π : Equiv.Perm n,
          (∀ j : n, φ (ι j) = ι (π j)) ∧ P.IsSymmetry π) := rfl

public lemma isSDG_iff {m n V α β : Type*} [Fintype n] {P : LinearMIP m n}
    {G : SimpleGraph.ColoredGraph V α β} {ι : n → V} :
    P.IsSDG G ι ↔
      Function.Injective ι ∧
        ∀ φ : SimpleGraph.ColoredAut G, ∃ π : Equiv.Perm n,
          (∀ j : n, φ (ι j) = ι (π j)) ∧ P.IsSymmetry π := Iff.rfl

/-- Bridge identifying `P.IsSDG G ι` with `IsGeneralSDG P.Feasible (fun x ↦ P.c ⬝ᵥ x) G ι`. -/
public theorem isSDG_iff_isGeneralSDG {m n V α β : Type*} [Fintype n] (P : LinearMIP m n)
    (G : SimpleGraph.ColoredGraph V α β) (ι : n → V) :
    P.IsSDG G ι ↔ IsGeneralSDG P.Feasible (fun x ↦ P.c ⬝ᵥ x) G ι := by
  simp only [isSDG_iff, isGeneralSDG_iff, isSymmetry_iff]

/-! #### Salvagnin bipartite SDG and anchored Salvagnin SDG -/

section Salvagnin

variable {m n : Type*} (P : LinearMIP m n)

/-- Salvagnin's complete bipartite symmetry detection graph on `n ⊕ m`: variable nodes `.inl j`
carry color `.inl (P.c j, decide (j ∈ P.intVars))`, constraint nodes `.inr i` carry color
`.inr (P.b i)`, and every variable-constraint edge `{.inl j, .inr i}` carries color `P.A i j`. -/
@[expose] public noncomputable def salvagninSDG :
    SimpleGraph.ColoredGraph (n ⊕ m) ((ℝ × Bool) ⊕ ℝ) ℝ where
  graph :=
    { Adj := fun x y ↦
        match x, y with
        | .inl _, .inr _ => True
        | .inr _, .inl _ => True
        | _, _ => False
      symm.symm x y h := by rcases x with _ | _ <;> rcases y with _ | _ <;> exact h
      loopless.irrefl x h := by rcases x with _ | _ <;> exact h }
  vertexColor
    | .inl j => .inl (P.c j, @decide (j ∈ P.intVars) (Classical.propDecidable _))
    | .inr i => .inr (P.b i)
  edgeColor := fun ⦃x y⦄ ↦
    match x, y with
    | .inl j, .inr i => fun _ ↦ P.A i j
    | .inr i, .inl j => fun _ ↦ P.A i j
    | .inl _, .inl _ => False.elim
    | .inr _, .inr _ => False.elim
  edgeColor_symm := fun ⦃x y⦄ _ ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> rfl

@[simp] public theorem salvagninSDG_not_adj_inl_inl (j₁ j₂ : n) :
    ¬ P.salvagninSDG.graph.Adj (.inl j₁) (.inl j₂) := id

@[simp] public theorem salvagninSDG_not_adj_inr_inr (i₁ i₂ : m) :
    ¬ P.salvagninSDG.graph.Adj (.inr i₁) (.inr i₂) := id

@[simp, grind =] public theorem salvagninSDG_adj_inl_inr (j : n) (i : m) :
    P.salvagninSDG.graph.Adj (.inl j) (.inr i) ↔ True := Iff.rfl

@[simp, grind =] public theorem salvagninSDG_adj_inr_inl (i : m) (j : n) :
    P.salvagninSDG.graph.Adj (.inr i) (.inl j) ↔ True := Iff.rfl

@[simp, grind =] public theorem salvagninSDG_vertexColor_inl (j : n) :
    P.salvagninSDG.vertexColor (.inl j) =
      .inl (P.c j, @decide (j ∈ P.intVars) (Classical.propDecidable _)) := rfl

@[simp, grind =] public theorem salvagninSDG_vertexColor_inr (i : m) :
    P.salvagninSDG.vertexColor (.inr i) = .inr (P.b i) := rfl

/-- Edge color of `P.salvagninSDG` between variable `.inl j` and constraint `.inr i`. -/
@[grind =] public theorem salvagninSDG_edgeColor_inl_inr (j : n) (i : m)
    (h : P.salvagninSDG.graph.Adj (.inl j) (.inr i)) :
    P.salvagninSDG.edgeColor h = P.A i j := rfl

/-- Edge color of `P.salvagninSDG` between constraint `.inr i` and variable `.inl j`. -/
@[grind =] public theorem salvagninSDG_edgeColor_inr_inl (i : m) (j : n)
    (h : P.salvagninSDG.graph.Adj (.inr i) (.inl j)) :
    P.salvagninSDG.edgeColor h = P.A i j := rfl

private lemma extractSumInlFun_spec {A B : Type*} (e : A ⊕ B ≃ A ⊕ B)
    (h : ∀ a b, e (.inl a) ≠ .inr b) (a : A) :
    ∃ a' : A, e (.inl a) = .inl a' := by
  rcases hEq : e (.inl a) with a' | b
  · exact ⟨a', rfl⟩
  · exact (h a b hEq).elim

private noncomputable def permOnInlOfSumEquiv {A B : Type*} (e : A ⊕ B ≃ A ⊕ B)
    (h : ∀ a b, e (.inl a) ≠ .inr b) (h' : ∀ a b, e.symm (.inl a) ≠ .inr b) : Equiv.Perm A where
  toFun a := Classical.choose (extractSumInlFun_spec e h a)
  invFun a := Classical.choose (extractSumInlFun_spec e.symm h' a)
  left_inv a := Sum.inl.inj <| by
    have h1 := Classical.choose_spec (extractSumInlFun_spec e h a)
    have h2 := Classical.choose_spec
      (extractSumInlFun_spec e.symm h' (Classical.choose (extractSumInlFun_spec e h a)))
    rw [← h2, ← h1, Equiv.symm_apply_apply]
  right_inv a := Sum.inl.inj <| by
    have h1 := Classical.choose_spec (extractSumInlFun_spec e.symm h' a)
    have h2 := Classical.choose_spec
      (extractSumInlFun_spec e h (Classical.choose (extractSumInlFun_spec e.symm h' a)))
    rw [← h2, ← h1, Equiv.apply_symm_apply]

private lemma permOnInlOfSumEquiv_spec {A B : Type*} (e : A ⊕ B ≃ A ⊕ B)
    (h : ∀ a b, e (.inl a) ≠ .inr b) (h' : ∀ a b, e.symm (.inl a) ≠ .inr b) (a : A) :
    e (.inl a) = .inl (permOnInlOfSumEquiv e h h' a) :=
  Classical.choose_spec (extractSumInlFun_spec e h a)

private noncomputable def permOnInrOfSumEquiv {A B : Type*} (e : A ⊕ B ≃ A ⊕ B)
    (h : ∀ b a, e (.inr b) ≠ .inl a) (h' : ∀ b a, e.symm (.inr b) ≠ .inl a) : Equiv.Perm B :=
  let c := Equiv.sumComm A B
  permOnInlOfSumEquiv (c.symm.trans (e.trans c))
    (fun b a heq ↦ h b a (by simpa [c] using congrArg c.symm heq))
    (fun b a heq ↦ h' b a (by simpa [c] using congrArg c.symm heq))

private lemma permOnInrOfSumEquiv_spec {A B : Type*} (e : A ⊕ B ≃ A ⊕ B)
    (h : ∀ b a, e (.inr b) ≠ .inl a) (h' : ∀ b a, e.symm (.inr b) ≠ .inl a) (b : B) :
    e (.inr b) = .inr (permOnInrOfSumEquiv e h h' b) := by
  let c := Equiv.sumComm A B
  have hs := permOnInlOfSumEquiv_spec (c.symm.trans (e.trans c))
    (fun b a heq ↦ h b a (by simpa [c] using congrArg c.symm heq))
    (fun b a heq ↦ h' b a (by simpa [c] using congrArg c.symm heq)) b
  have hs' := congrArg c.symm hs
  simpa [c, permOnInrOfSumEquiv] using hs'

private lemma salvagninSDG_aut_splits (φ : SimpleGraph.ColoredAut P.salvagninSDG) :
    ∃ (π : Equiv.Perm n) (ρ : Equiv.Perm m),
      (∀ j : n, φ (.inl j) = .inl (π j)) ∧
      (∀ i : m, φ (.inr i) = .inr (ρ i)) := by
  have hL (ψ : SimpleGraph.ColoredAut P.salvagninSDG) (j : n) (i : m) :
      ψ (.inl j) ≠ .inr i := fun h ↦ by
    have hv := ψ.vertexColor_apply (.inl j)
    rw [h, salvagninSDG_vertexColor_inl, salvagninSDG_vertexColor_inr] at hv
    exact Sum.inr_ne_inl hv
  have hR (ψ : SimpleGraph.ColoredAut P.salvagninSDG) (i : m) (j : n) :
      ψ (.inr i) ≠ .inl j := fun h ↦ by
    have hv := ψ.vertexColor_apply (.inr i)
    rw [h, salvagninSDG_vertexColor_inl, salvagninSDG_vertexColor_inr] at hv
    exact Sum.inl_ne_inr hv
  exact ⟨permOnInlOfSumEquiv φ.toEquiv (hL φ) (hL φ.symm),
    permOnInrOfSumEquiv φ.toEquiv (hR φ) (hR φ.symm),
    permOnInlOfSumEquiv_spec φ.toEquiv (hL φ) (hL φ.symm),
    permOnInrOfSumEquiv_spec φ.toEquiv (hR φ) (hR φ.symm)⟩

/-- Exact characterization of Salvagnin SDG automorphisms: a variable permutation `π` is induced
by an automorphism of `P.salvagninSDG` if and only if `P.IsFormulationSymmetry π`. -/
public theorem salvagninSDG_aut_iff_isFormulationSymmetry (π : Equiv.Perm n) :
    (∃ φ : SimpleGraph.ColoredAut P.salvagninSDG, ∀ j : n, φ (.inl j) = .inl (π j)) ↔
      P.IsFormulationSymmetry π := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨_, ρ, _, hρ⟩ := salvagninSDG_aut_splits P φ
    have hv (j : n) : P.c (π j) = P.c j ∧ (j ∈ P.intVars ↔ π j ∈ P.intVars) := by
      have hvc := φ.vertexColor_apply (.inl j)
      rw [hφ j] at hvc
      simp only [salvagninSDG_vertexColor_inl, Sum.inl.injEq, Prod.mk.injEq,
        decide_eq_decide] at hvc
      exact ⟨hvc.1, hvc.2.symm⟩
    have hb (i : m) : P.b (ρ i) = P.b i := by
      have hvc := φ.vertexColor_apply (.inr i)
      rw [hρ i] at hvc
      simpa using hvc
    have hA (i : m) (j : n) : P.A (ρ i) (π j) = P.A i j := by
      have hadj : P.salvagninSDG.graph.Adj (.inr i) (.inl j) :=
        (P.salvagninSDG_adj_inr_inl i j).mpr trivial
      have hed := φ.map_edgeColor hadj
      have hadj' : P.salvagninSDG.graph.Adj (.inr (ρ i)) (.inl (π j)) :=
        (P.salvagninSDG_adj_inr_inl (ρ i) (π j)).mpr trivial
      have hcongr := P.salvagninSDG.edgeColor_congr (hρ i) (hφ j) (φ.map_adj_iff.mpr hadj) hadj'
      rw [salvagninSDG_edgeColor_inr_inl] at hcongr hed
      exact hcongr.symm.trans hed
    refine isFormulationSymmetry_iff.mpr ⟨fun j ↦ (hv j).2, ρ⁻¹, ?_, ?_, fun i j ↦ ?_⟩
    · ext j; simp only [vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm]; exact (hv j).1
    · ext i; simp only [vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm]; exact hb i
    · simpa [Equiv.Perm.inv_def] using (hA (ρ.symm i) (π.symm j)).symm
  · intro hForm
    rcases isFormulationSymmetry_iff.mp hForm with ⟨hInt, ρ, hc, hb, hA⟩
    refine ⟨{
      toEquiv := Equiv.sumCongr π ρ⁻¹
      map_adj_iff := fun {x y} ↦ by rcases x with _ | _ <;> rcases y with _ | _ <;> simp
      map_vertexColor := fun x ↦ by
        rcases x with j | i
        · have hcj : P.c (π j) = P.c j := by
            have := congrFun hc j; rwa [vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm] at this
          simp [hInt j, hcj]
        · have hbi : P.b (ρ.symm i) = P.b i := congrFun hb i
          simp [Equiv.Perm.inv_def, hbi]
      map_edgeColor := fun {x y} h ↦ by
        rcases x with j | i <;> rcases y with j' | i'
        · exact False.elim (P.salvagninSDG_not_adj_inl_inl j j' h)
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            salvagninSDG_edgeColor_inl_inr]
          simpa using (hA (ρ⁻¹ i') (π j)).symm
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            salvagninSDG_edgeColor_inr_inl]
          simpa using (hA (ρ⁻¹ i) (π j')).symm
        · exact False.elim (P.salvagninSDG_not_adj_inr_inr i i' h) }, fun _ ↦ rfl⟩

/-- Salvagnin's bipartite graph `P.salvagninSDG` is a valid symmetry detection graph for `P`. -/
public theorem salvagninSDG_isSDG [Fintype n] : P.IsSDG P.salvagninSDG Sum.inl := by
  refine isSDG_iff.mpr ⟨Sum.inl_injective, fun φ ↦ ?_⟩
  obtain ⟨π, _, hπ, _⟩ := salvagninSDG_aut_splits P φ
  have hForm : P.IsFormulationSymmetry π :=
    (P.salvagninSDG_aut_iff_isFormulationSymmetry π).mp ⟨φ, hπ⟩
  exact ⟨π, hπ, hForm.isSymmetry⟩

/-- Anchored extension of Salvagnin's bipartite SDG with a distinguished anchor vertex
`.inr (.inl ())` colored `.inr (.inl anchorTag)`, connected with `none` edge color to every variable
node `.inl j` and every constraint node `.inr (.inr i)`. It is unconditionally anchored relative to
`Set.range Sum.inl`, even when `m` is empty. -/
noncomputable def anchoredSalvagninSDG {κ : Type*} (anchorTag : κ) :
    SimpleGraph.ColoredGraph (n ⊕ (Unit ⊕ m)) ((ℝ × Bool) ⊕ (κ ⊕ ℝ)) (Option ℝ) where
  graph :=
    { Adj := fun x y ↦
        match x, y with
        | .inl _, .inr (.inr _) => True
        | .inr (.inr _), .inl _ => True
        | .inl _, .inr (.inl _) => True
        | .inr (.inl _), .inl _ => True
        | .inr (.inl _), .inr (.inr _) => True
        | .inr (.inr _), .inr (.inl _) => True
        | _, _ => False
      symm.symm x y h := by
        rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> exact h
      loopless.irrefl x h := by rcases x with _ | (_ | _) <;> exact h }
  vertexColor
    | .inl j => .inl (P.c j, @decide (j ∈ P.intVars) (Classical.propDecidable _))
    | .inr (.inl _) => .inr (.inl anchorTag)
    | .inr (.inr i) => .inr (.inr (P.b i))
  edgeColor := fun ⦃x y⦄ ↦
    match x, y with
    | .inl j, .inr (.inr i) => fun _ ↦ some (P.A i j)
    | .inr (.inr i), .inl j => fun _ ↦ some (P.A i j)
    | .inl _, .inr (.inl _) => fun _ ↦ none
    | .inr (.inl _), .inl _ => fun _ ↦ none
    | .inr (.inl _), .inr (.inr _) => fun _ ↦ none
    | .inr (.inr _), .inr (.inl _) => fun _ ↦ none
    | .inl _, .inl _ => False.elim
    | .inr (.inl _), .inr (.inl _) => False.elim
    | .inr (.inr _), .inr (.inr _) => False.elim
  edgeColor_symm := fun ⦃x y⦄ _ ↦ by
    rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

section AnchoredSimp

variable {κ : Type*} {anchorTag : κ}

@[simp] theorem anchoredSalvagninSDG_not_adj_inl_inl (j₁ j₂ : n) :
    ¬ (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inl j₁) (.inl j₂) := id

/-- Anchor nodes `.inr (.inl a)` have no edges between them in `anchoredSalvagninSDG`. -/
theorem anchoredSalvagninSDG_not_adj_inr_inl_inr_inl (a₁ a₂ : Unit) :
    ¬ (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inl a₁)) (.inr (.inl a₂)) := id

@[simp] theorem anchoredSalvagninSDG_not_adj_inr_inr_inr_inr (i₁ i₂ : m) :
    ¬ (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inr i₁)) (.inr (.inr i₂)) := id

@[simp, grind =] theorem anchoredSalvagninSDG_adj_inl_inr_inl (j : n) (a : Unit) :
    (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inl j) (.inr (.inl a)) ↔ True := Iff.rfl

@[simp, grind =] theorem anchoredSalvagninSDG_adj_inr_inl_inl (a : Unit) (j : n) :
    (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inl a)) (.inl j) ↔ True := Iff.rfl

@[simp, grind =] theorem anchoredSalvagninSDG_adj_inl_inr_inr (j : n) (i : m) :
    (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inl j) (.inr (.inr i)) ↔ True := Iff.rfl

@[simp, grind =] theorem anchoredSalvagninSDG_adj_inr_inr_inl (i : m) (j : n) :
    (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inr i)) (.inl j) ↔ True := Iff.rfl

@[simp, grind =] theorem anchoredSalvagninSDG_adj_inr_inl_inr_inr (a : Unit) (i : m) :
    (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inl a)) (.inr (.inr i)) ↔ True := Iff.rfl

@[simp, grind =] theorem anchoredSalvagninSDG_adj_inr_inr_inr_inl (i : m) (a : Unit) :
    (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inr i)) (.inr (.inl a)) ↔ True := Iff.rfl

@[simp, grind =] theorem anchoredSalvagninSDG_vertexColor_inl (j : n) :
    (P.anchoredSalvagninSDG anchorTag).vertexColor (.inl j) =
      .inl (P.c j, @decide (j ∈ P.intVars) (Classical.propDecidable _)) := rfl

@[simp, grind =] theorem anchoredSalvagninSDG_vertexColor_inr_inl (a : Unit) :
    (P.anchoredSalvagninSDG anchorTag).vertexColor (.inr (.inl a)) = .inr (.inl anchorTag) := rfl

@[simp, grind =] theorem anchoredSalvagninSDG_vertexColor_inr_inr (i : m) :
    (P.anchoredSalvagninSDG anchorTag).vertexColor (.inr (.inr i)) = .inr (.inr (P.b i)) := rfl

/-- Edge color of `P.anchoredSalvagninSDG anchorTag` between variable `.inl j` and
constraint `.inr (.inr i)`. -/
@[simp, grind =] theorem anchoredSalvagninSDG_edgeColor_inl_inr_inr (j : n) (i : m)
    (h : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inl j) (.inr (.inr i))) :
    (P.anchoredSalvagninSDG anchorTag).edgeColor h = some (P.A i j) := rfl

/-- Edge color of `P.anchoredSalvagninSDG anchorTag` between constraint `.inr (.inr i)` and
variable `.inl j`. -/
@[simp, grind =] theorem anchoredSalvagninSDG_edgeColor_inr_inr_inl (i : m) (j : n)
    (h : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inr i)) (.inl j)) :
    (P.anchoredSalvagninSDG anchorTag).edgeColor h = some (P.A i j) := rfl

@[simp, grind =] theorem anchoredSalvagninSDG_edgeColor_inl_inr_inl (j : n) (a : Unit)
    (h : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inl j) (.inr (.inl a))) :
    (P.anchoredSalvagninSDG anchorTag).edgeColor h = none := rfl

@[simp, grind =] theorem anchoredSalvagninSDG_edgeColor_inr_inl_inl (a : Unit) (j : n)
    (h : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inl a)) (.inl j)) :
    (P.anchoredSalvagninSDG anchorTag).edgeColor h = none := rfl

@[simp, grind =] theorem anchoredSalvagninSDG_edgeColor_inr_inl_inr_inr (a : Unit) (i : m)
    (h : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inl a)) (.inr (.inr i))) :
    (P.anchoredSalvagninSDG anchorTag).edgeColor h = none := rfl

@[simp, grind =] theorem anchoredSalvagninSDG_edgeColor_inr_inr_inr_inl (i : m) (a : Unit)
    (h : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inr i)) (.inr (.inl a))) :
    (P.anchoredSalvagninSDG anchorTag).edgeColor h = none := rfl

end AnchoredSimp

/-- `P.anchoredSalvagninSDG anchorTag` is anchored at `.inr (.inl ())` relative to
`Set.range Sum.inl` for arbitrary index types `m` and `n`. -/
theorem anchoredSalvagninSDG_isAnchored {κ : Type*} (anchorTag : κ) :
    (P.anchoredSalvagninSDG anchorTag).IsAnchoredAt (Set.range Sum.inl) (.inr (.inl ())) := by
  rw [SimpleGraph.ColoredGraph.isAnchoredAt_iff]
  refine ⟨by simp, fun v ↦ ?_⟩
  rcases v with j | (⟨⟩ | i)
  · have hadj : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inl ())) (.inl j) :=
      (P.anchoredSalvagninSDG_adj_inr_inl_inl () j).mpr trivial
    exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp⟩
  · exact ⟨.nil, by simp⟩
  · have hadj : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inl ())) (.inr (.inr i)) :=
      (P.anchoredSalvagninSDG_adj_inr_inl_inr_inr () i).mpr trivial
    exact ⟨SimpleGraph.Walk.cons hadj .nil, by simp⟩

private lemma anchoredSalvagninSDG_aut_splits {κ : Type*} {anchorTag : κ}
    (φ : SimpleGraph.ColoredAut (P.anchoredSalvagninSDG anchorTag)) :
    ∃ (π : Equiv.Perm n) (ρ : Equiv.Perm m),
      (∀ j : n, φ (.inl j) = .inl (π j)) ∧
      φ (.inr (.inl ())) = .inr (.inl ()) ∧
      (∀ i : m, φ (.inr (.inr i)) = .inr (.inr (ρ i))) := by
  have hL (ψ : SimpleGraph.ColoredAut (P.anchoredSalvagninSDG anchorTag)) (j : n) (u : Unit ⊕ m) :
      ψ (.inl j) ≠ .inr u := fun h ↦ by
    have hv := ψ.vertexColor_apply (.inl j)
    rw [h, anchoredSalvagninSDG_vertexColor_inl] at hv
    rcases u with ⟨⟩ | i
    · rw [anchoredSalvagninSDG_vertexColor_inr_inl] at hv; exact Sum.inr_ne_inl hv
    · rw [anchoredSalvagninSDG_vertexColor_inr_inr] at hv; exact Sum.inr_ne_inl hv
  have hR (ψ : SimpleGraph.ColoredAut (P.anchoredSalvagninSDG anchorTag)) (u : Unit ⊕ m) (j : n) :
      ψ (.inr u) ≠ .inl j := fun h ↦ by
    have hv := ψ.vertexColor_apply (.inr u)
    rw [h, anchoredSalvagninSDG_vertexColor_inl] at hv
    rcases u with ⟨⟩ | i
    · rw [anchoredSalvagninSDG_vertexColor_inr_inl] at hv; exact Sum.inl_ne_inr hv
    · rw [anchoredSalvagninSDG_vertexColor_inr_inr] at hv; exact Sum.inl_ne_inr hv
  let π := permOnInlOfSumEquiv φ.toEquiv (hL φ) (hL φ.symm)
  let σ := permOnInrOfSumEquiv φ.toEquiv (hR φ) (hR φ.symm)
  have hπ (j : n) : φ (.inl j) = .inl (π j) :=
    permOnInlOfSumEquiv_spec φ.toEquiv (hL φ) (hL φ.symm) j
  have hσ (u : Unit ⊕ m) : φ (.inr u) = .inr (σ u) :=
    permOnInrOfSumEquiv_spec φ.toEquiv (hR φ) (hR φ.symm) u
  have hC1 (ψ : SimpleGraph.ColoredAut (P.anchoredSalvagninSDG anchorTag))
      (τ : Equiv.Perm (Unit ⊕ m)) (hτ : ∀ u, ψ (.inr u) = .inr (τ u))
      (u : Unit) (i : m) : τ (.inl u) ≠ .inr i := fun h ↦ by
    rcases u with ⟨⟩
    have hv := ψ.vertexColor_apply (.inr (.inl ()))
    rw [hτ (.inl ()), h, anchoredSalvagninSDG_vertexColor_inr_inl,
      anchoredSalvagninSDG_vertexColor_inr_inr] at hv
    exact Sum.inr_ne_inl (Sum.inr.inj hv)
  have hC2 (ψ : SimpleGraph.ColoredAut (P.anchoredSalvagninSDG anchorTag))
      (τ : Equiv.Perm (Unit ⊕ m)) (hτ : ∀ u, ψ (.inr u) = .inr (τ u))
      (i : m) (u : Unit) : τ (.inr i) ≠ .inl u := fun h ↦ by
    rcases u with ⟨⟩
    have hv := ψ.vertexColor_apply (.inr (.inr i))
    rw [hτ (.inr i), h, anchoredSalvagninSDG_vertexColor_inr_inl,
      anchoredSalvagninSDG_vertexColor_inr_inr] at hv
    exact Sum.inl_ne_inr (Sum.inr.inj hv)
  have hσsymm (u : Unit ⊕ m) : φ.symm (.inr u) = .inr (σ.symm u) := by
    have h := congrArg φ.symm (hσ (σ.symm u))
    rw [SimpleGraph.ColoredIso.symm_apply_apply, Equiv.apply_symm_apply] at h
    exact h.symm
  let ρ := permOnInrOfSumEquiv σ (hC2 φ σ hσ) (hC2 φ.symm σ.symm hσsymm)
  have hanc : φ (.inr (.inl ())) = .inr (.inl ()) := by
    rcases h : σ (.inl ()) with ⟨⟩ | i
    · exact (hσ (.inl ())).trans (congrArg Sum.inr h)
    · exact (hC1 φ σ hσ () i h).elim
  have hρ (i : m) : φ (.inr (.inr i)) = .inr (.inr (ρ i)) :=
    (hσ (.inr i)).trans (congrArg Sum.inr
      (permOnInrOfSumEquiv_spec σ (hC2 φ σ hσ) (hC2 φ.symm σ.symm hσsymm) i))
  exact ⟨π, ρ, hπ, hanc, hρ⟩

/-- Exact characterization of anchored Salvagnin SDG automorphisms: a variable permutation `π` is
induced by an automorphism of `P.anchoredSalvagninSDG anchorTag` if and only if
`P.IsFormulationSymmetry π`. -/
theorem anchoredSalvagninSDG_aut_iff_isFormulationSymmetry {κ : Type*} (anchorTag : κ)
    (π : Equiv.Perm n) :
    (∃ φ : SimpleGraph.ColoredAut (P.anchoredSalvagninSDG anchorTag),
      ∀ j : n, φ (.inl j) = .inl (π j)) ↔ P.IsFormulationSymmetry π := by
  classical
  constructor
  · rintro ⟨φ, hφ⟩
    obtain ⟨_, ρ, _, _, hρ⟩ := anchoredSalvagninSDG_aut_splits P φ
    have hv (j : n) : P.c (π j) = P.c j ∧ (j ∈ P.intVars ↔ π j ∈ P.intVars) := by
      have hvc := φ.vertexColor_apply (.inl j)
      rw [hφ j] at hvc
      simp only [anchoredSalvagninSDG_vertexColor_inl, Sum.inl.injEq, Prod.mk.injEq,
        decide_eq_decide] at hvc
      exact ⟨hvc.1, hvc.2.symm⟩
    have hb (i : m) : P.b (ρ i) = P.b i := by
      have hvc := φ.vertexColor_apply (.inr (.inr i))
      rw [hρ i] at hvc
      simpa using hvc
    have hA (i : m) (j : n) : P.A (ρ i) (π j) = P.A i j := by
      have hadj : (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inr i)) (.inl j) :=
        (P.anchoredSalvagninSDG_adj_inr_inr_inl i j).mpr trivial
      have hed := φ.map_edgeColor hadj
      have hadj' :
          (P.anchoredSalvagninSDG anchorTag).graph.Adj (.inr (.inr (ρ i))) (.inl (π j)) :=
        (P.anchoredSalvagninSDG_adj_inr_inr_inl (ρ i) (π j)).mpr trivial
      have hcongr := (P.anchoredSalvagninSDG anchorTag).edgeColor_congr
        (hρ i) (hφ j) (φ.map_adj_iff.mpr hadj) hadj'
      rw [anchoredSalvagninSDG_edgeColor_inr_inr_inl] at hcongr hed
      exact Option.some.inj (hcongr.symm.trans hed)
    refine isFormulationSymmetry_iff.mpr ⟨fun j ↦ (hv j).2, ρ⁻¹, ?_, ?_, fun i j ↦ ?_⟩
    · ext j; simp only [vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm]; exact (hv j).1
    · ext i; simp only [vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm]; exact hb i
    · simpa [Equiv.Perm.inv_def] using (hA (ρ.symm i) (π.symm j)).symm
  · intro hForm
    rcases isFormulationSymmetry_iff.mp hForm with ⟨hInt, ρ, hc, hb, hA⟩
    refine ⟨{
      toEquiv := Equiv.sumCongr π (Equiv.sumCongr (Equiv.refl Unit) ρ⁻¹)
      map_adj_iff := fun {x y} ↦ by
        rcases x with _ | (⟨⟩ | _) <;> rcases y with _ | (⟨⟩ | _) <;> simp
      map_vertexColor := fun x ↦ by
        rcases x with j | (⟨⟩ | i)
        · have hcj : P.c (π j) = P.c j := by
            have := congrFun hc j; rwa [vecPerm_apply, Equiv.Perm.inv_def, Equiv.symm_symm] at this
          simp [hInt j, hcj]
        · simp
        · have hbi : P.b (ρ.symm i) = P.b i := congrFun hb i
          simp [Equiv.Perm.inv_def, hbi]
      map_edgeColor := fun {x y} h ↦ by
        rcases x with j | (⟨⟩ | i) <;> rcases y with j' | (⟨⟩ | i')
        · exact False.elim (P.anchoredSalvagninSDG_not_adj_inl_inl j j' h)
        · simp
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            anchoredSalvagninSDG_edgeColor_inl_inr_inr]
          simpa using congrArg Option.some (hA (ρ⁻¹ i') (π j)).symm
        · simp
        · exact False.elim (P.anchoredSalvagninSDG_not_adj_inr_inl_inr_inl _ _ h)
        · simp
        · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
            anchoredSalvagninSDG_edgeColor_inr_inr_inl]
          simpa using congrArg Option.some (hA (ρ⁻¹ i) (π j')).symm
        · simp
        · exact False.elim (P.anchoredSalvagninSDG_not_adj_inr_inr_inr_inr i i' h) },
      fun _ ↦ rfl⟩

/-- The anchored Salvagnin graph `P.anchoredSalvagninSDG anchorTag` is a valid symmetry detection
graph for `P`. -/
theorem anchoredSalvagninSDG_isSDG [Fintype n] {κ : Type*} (anchorTag : κ) :
    P.IsSDG (P.anchoredSalvagninSDG anchorTag) Sum.inl := by
  refine isSDG_iff.mpr ⟨Sum.inl_injective, fun φ ↦ ?_⟩
  obtain ⟨π, _, hπ, _, _⟩ := anchoredSalvagninSDG_aut_splits P φ
  have hForm : P.IsFormulationSymmetry π :=
    (P.anchoredSalvagninSDG_aut_iff_isFormulationSymmetry anchorTag π).mp ⟨φ, hπ⟩
  exact ⟨π, hπ, hForm.isSymmetry⟩

end Salvagnin

/-! #### Constraint joining and SDG amalgamation -/

section JoinAndAmalgamate

/-- Join the linear inequality systems of `P₁ : LinearMIP m₁ n` and `P₂ : LinearMIP m₂ n` into a
single `LinearMIP (m₁ ⊕ m₂) n` carrying objective `P₁.c`, stacked constraint matrix `A₁ // A₂`,
stacked right-hand side `b₁ // b₂`, and integer variable set `P₁.intVars`. -/
def joinConstraints {m₁ m₂ n : Type*} (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) :
    LinearMIP (m₁ ⊕ m₂) n where
  c := P₁.c
  A := Matrix.of (Sum.elim P₁.A P₂.A)
  b := Sum.elim P₁.b P₂.b
  intVars := P₁.intVars

@[simp, grind =] theorem joinConstraints_c {m₁ m₂ n : Type*}
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) : (P₁.joinConstraints P₂).c = P₁.c := rfl

@[simp, grind =] theorem joinConstraints_intVars {m₁ m₂ n : Type*}
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) :
    (P₁.joinConstraints P₂).intVars = P₁.intVars := rfl

@[simp, grind =] theorem joinConstraints_b_inl {m₁ m₂ n : Type*}
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) (i : m₁) :
    (P₁.joinConstraints P₂).b (.inl i) = P₁.b i := rfl

@[simp, grind =] theorem joinConstraints_b_inr {m₁ m₂ n : Type*}
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) (i : m₂) :
    (P₁.joinConstraints P₂).b (.inr i) = P₂.b i := rfl

@[simp, grind =] theorem joinConstraints_A_inl {m₁ m₂ n : Type*}
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) (i : m₁) (j : n) :
    (P₁.joinConstraints P₂).A (.inl i) j = P₁.A i j := rfl

@[simp, grind =] theorem joinConstraints_A_inr {m₁ m₂ n : Type*}
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) (i : m₂) (j : n) :
    (P₁.joinConstraints P₂).A (.inr i) j = P₂.A i j := rfl

private lemma joinConstraints_mulVec_inl {m₁ m₂ n : Type*} [Fintype n]
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) (x : n → ℝ) (i : m₁) :
    ((P₁.joinConstraints P₂).A *ᵥ x) (.inl i) = (P₁.A *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct]

private lemma joinConstraints_mulVec_inr {m₁ m₂ n : Type*} [Fintype n]
    (P₁ : LinearMIP m₁ n) (P₂ : LinearMIP m₂ n) (x : n → ℝ) (i : m₂) :
    ((P₁.joinConstraints P₂).A *ᵥ x) (.inr i) = (P₂.A *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct]

/-- When `P₁.intVars = P₂.intVars`, feasibility for `P₁.joinConstraints P₂` holds if and only if
both `P₁.Feasible x` and `P₂.Feasible x` hold. -/
theorem joinConstraints_feasible_iff {m₁ m₂ n : Type*} [Fintype n]
    {P₁ : LinearMIP m₁ n} {P₂ : LinearMIP m₂ n} (hint : P₁.intVars = P₂.intVars) (x : n → ℝ) :
    (P₁.joinConstraints P₂).Feasible x ↔ P₁.Feasible x ∧ P₂.Feasible x := by
  simp only [feasible_iff, Pi.le_def, Sum.forall, joinConstraints_mulVec_inl,
    joinConstraints_mulVec_inr, joinConstraints_b_inl, joinConstraints_b_inr,
    joinConstraints_intVars]
  constructor
  · rintro ⟨⟨hA₁, hA₂⟩, hx⟩
    exact ⟨⟨hA₁, hx⟩, ⟨hA₂, hint ▸ hx⟩⟩
  · rintro ⟨⟨hA₁, hx⟩, ⟨hA₂, _⟩⟩
    exact ⟨⟨hA₁, hA₂⟩, hx⟩

/-- When `P₁.intVars = P₂.intVars`, any common MIP symmetry of `P₁` and `P₂` is a MIP symmetry of
`P₁.joinConstraints P₂`. -/
theorem IsSymmetry.joinConstraints {m₁ m₂ n : Type*} [Fintype n]
    {P₁ : LinearMIP m₁ n} {P₂ : LinearMIP m₂ n} (hint : P₁.intVars = P₂.intVars)
    {π : Equiv.Perm n} (h₁ : P₁.IsSymmetry π) (h₂ : P₂.IsSymmetry π) :
    (P₁.joinConstraints P₂).IsSymmetry π := by
  rcases isSymmetry_iff.mp h₁ with ⟨ho₁, hf₁⟩
  rcases isSymmetry_iff.mp h₂ with ⟨_, hf₂⟩
  refine isSymmetry_iff.mpr ⟨fun x ↦ ho₁ x, fun x ↦ ?_⟩
  rw [joinConstraints_feasible_iff hint, joinConstraints_feasible_iff hint]
  exact and_congr (hf₁ x) (hf₂ x)

end JoinAndAmalgamate

end LinearMIP

section AmalgamationSDG

/-- **Merged General SDG Theorem**: if `G₁` and `G₂` are anchored general SDGs for
`(Feas₁, obj₁)` and `(Feas₂, obj₂)` sharing variable core `X` via `Sum.inl` and satisfying core
compatibility, core-color isolation, and anchor-color separation, then `G₁.amalgamate G₂` (with
`Sum.inl`) is a general SDG for the conjoined feasibility `fun x ↦ Feas₁ x ∧ Feas₂ x` and
objective `obj₁`. -/
theorem isGeneralSDG_amalgamate {X U₁ U₂ α β : Type*}
    {Feas₁ Feas₂ : (X → ℝ) → Prop} {obj₁ obj₂ : (X → ℝ) → ℝ}
    {G₁ : SimpleGraph.ColoredGraph (X ⊕ U₁) α β}
    {G₂ : SimpleGraph.ColoredGraph (X ⊕ U₂) α β} {a₁ : U₁} {a₂ : U₂}
    (hG₁ : IsGeneralSDG Feas₁ obj₁ G₁ Sum.inl)
    (hG₂ : IsGeneralSDG Feas₂ obj₂ G₂ Sum.inl)
    (hCompat : G₁.CoreCompatible G₂)
    (hAnc₁ : G₁.IsAnchoredAt (Set.range Sum.inl) (.inr a₁))
    (hAnc₂ : G₂.IsAnchoredAt (Set.range Sum.inl) (.inr a₂))
    (hCol₁ : ∀ (k : X) (u₁ : U₁), G₁.vertexColor (.inl k) ≠ G₁.vertexColor (.inr u₁))
    (hCol₂ : ∀ (k : X) (u₂ : U₂), G₂.vertexColor (.inl k) ≠ G₂.vertexColor (.inr u₂))
    (hSep₁ : ∀ u₂ : U₂, G₁.vertexColor (.inr a₁) ≠ G₂.vertexColor (.inr u₂))
    (hSep₂ : ∀ u₁ : U₁, G₂.vertexColor (.inr a₂) ≠ G₁.vertexColor (.inr u₁)) :
    IsGeneralSDG (fun x ↦ Feas₁ x ∧ Feas₂ x) obj₁ (G₁.amalgamate G₂) Sum.inl := by
  rw [isGeneralSDG_iff] at hG₁ hG₂ ⊢
  refine ⟨Sum.inl_injective, fun φ ↦ ?_⟩
  obtain ⟨π, φ₁, φ₂, hφ, hφ₁, hφ₂, _, _⟩ :=
    SimpleGraph.ColoredGraph.amalgamate_aut_restrict
      hCompat hAnc₁ hAnc₂ hCol₁ hCol₂ hSep₁ hSep₂ φ
  obtain ⟨π₁, hπ₁, hobj₁, hfeas₁⟩ := hG₁.2 φ₁
  obtain ⟨π₂, hπ₂, _, hfeas₂⟩ := hG₂.2 φ₂
  have h1 : π₁ = π := Equiv.Perm.ext fun k ↦ Sum.inl.inj ((hπ₁ k).symm.trans (hφ₁ k))
  have h2 : π₂ = π := Equiv.Perm.ext fun k ↦ Sum.inl.inj ((hπ₂ k).symm.trans (hφ₂ k))
  rw [h1] at hobj₁ hfeas₁
  rw [h2] at hfeas₂
  exact ⟨π, hφ, hobj₁, fun x ↦ and_congr (hfeas₁ x) (hfeas₂ x)⟩

/-- Additive-objective variant of `isGeneralSDG_amalgamate`: under the same graph amalgamation
hypotheses, `G₁.amalgamate G₂` is also a general SDG for `(fun x ↦ Feas₁ x ∧ Feas₂ x)` with
combined additive objective `fun x ↦ obj₁ x + obj₂ x`. -/
theorem isGeneralSDG_amalgamate_add {X U₁ U₂ α β : Type*}
    {Feas₁ Feas₂ : (X → ℝ) → Prop} {obj₁ obj₂ : (X → ℝ) → ℝ}
    {G₁ : SimpleGraph.ColoredGraph (X ⊕ U₁) α β}
    {G₂ : SimpleGraph.ColoredGraph (X ⊕ U₂) α β} {a₁ : U₁} {a₂ : U₂}
    (hG₁ : IsGeneralSDG Feas₁ obj₁ G₁ Sum.inl)
    (hG₂ : IsGeneralSDG Feas₂ obj₂ G₂ Sum.inl)
    (hCompat : G₁.CoreCompatible G₂)
    (hAnc₁ : G₁.IsAnchoredAt (Set.range Sum.inl) (.inr a₁))
    (hAnc₂ : G₂.IsAnchoredAt (Set.range Sum.inl) (.inr a₂))
    (hCol₁ : ∀ (k : X) (u₁ : U₁), G₁.vertexColor (.inl k) ≠ G₁.vertexColor (.inr u₁))
    (hCol₂ : ∀ (k : X) (u₂ : U₂), G₂.vertexColor (.inl k) ≠ G₂.vertexColor (.inr u₂))
    (hSep₁ : ∀ u₂ : U₂, G₁.vertexColor (.inr a₁) ≠ G₂.vertexColor (.inr u₂))
    (hSep₂ : ∀ u₁ : U₁, G₂.vertexColor (.inr a₂) ≠ G₁.vertexColor (.inr u₁)) :
    IsGeneralSDG (fun x ↦ Feas₁ x ∧ Feas₂ x) (fun x ↦ obj₁ x + obj₂ x)
      (G₁.amalgamate G₂) Sum.inl := by
  rw [isGeneralSDG_iff] at hG₁ hG₂ ⊢
  refine ⟨Sum.inl_injective, fun φ ↦ ?_⟩
  obtain ⟨π, φ₁, φ₂, hφ, hφ₁, hφ₂, _, _⟩ :=
    SimpleGraph.ColoredGraph.amalgamate_aut_restrict
      hCompat hAnc₁ hAnc₂ hCol₁ hCol₂ hSep₁ hSep₂ φ
  obtain ⟨π₁, hπ₁, hobj₁, hfeas₁⟩ := hG₁.2 φ₁
  obtain ⟨π₂, hπ₂, hobj₂, hfeas₂⟩ := hG₂.2 φ₂
  have h1 : π₁ = π := Equiv.Perm.ext fun k ↦ Sum.inl.inj ((hπ₁ k).symm.trans (hφ₁ k))
  have h2 : π₂ = π := Equiv.Perm.ext fun k ↦ Sum.inl.inj ((hπ₂ k).symm.trans (hφ₂ k))
  rw [h1] at hobj₁ hfeas₁
  rw [h2] at hobj₂ hfeas₂
  exact ⟨π, hφ, fun x ↦ by rw [hobj₁ x, hobj₂ x],
    fun x ↦ and_congr (hfeas₁ x) (hfeas₂ x)⟩

namespace LinearMIP

/-- **Merged MIP SDG Theorem**: if `G₁` and `G₂` are anchored SDGs for `P₁` and `P₂` with
`P₁.intVars = P₂.intVars` satisfying core compatibility, core-color isolation, and anchor-color
separation, then `G₁.amalgamate G₂` (with `Sum.inl`) is an SDG for `P₁.joinConstraints P₂`. -/
theorem isSDG_amalgamate {m₁ m₂ n U₁ U₂ α β : Type*} [Fintype n]
    {P₁ : LinearMIP m₁ n} {P₂ : LinearMIP m₂ n} (hint : P₁.intVars = P₂.intVars)
    {G₁ : SimpleGraph.ColoredGraph (n ⊕ U₁) α β}
    {G₂ : SimpleGraph.ColoredGraph (n ⊕ U₂) α β} {a₁ : U₁} {a₂ : U₂}
    (hG₁ : P₁.IsSDG G₁ Sum.inl)
    (hG₂ : P₂.IsSDG G₂ Sum.inl)
    (hCompat : G₁.CoreCompatible G₂)
    (hAnc₁ : G₁.IsAnchoredAt (Set.range Sum.inl) (.inr a₁))
    (hAnc₂ : G₂.IsAnchoredAt (Set.range Sum.inl) (.inr a₂))
    (hCol₁ : ∀ (k : n) (u₁ : U₁), G₁.vertexColor (.inl k) ≠ G₁.vertexColor (.inr u₁))
    (hCol₂ : ∀ (k : n) (u₂ : U₂), G₂.vertexColor (.inl k) ≠ G₂.vertexColor (.inr u₂))
    (hSep₁ : ∀ u₂ : U₂, G₁.vertexColor (.inr a₁) ≠ G₂.vertexColor (.inr u₂))
    (hSep₂ : ∀ u₁ : U₁, G₂.vertexColor (.inr a₂) ≠ G₁.vertexColor (.inr u₁)) :
    (P₁.joinConstraints P₂).IsSDG (G₁.amalgamate G₂) Sum.inl := by
  rw [isSDG_iff_isGeneralSDG] at hG₁ hG₂ ⊢
  have hGen := isGeneralSDG_amalgamate hG₁ hG₂ hCompat hAnc₁ hAnc₂ hCol₁ hCol₂ hSep₁ hSep₂
  rw [isGeneralSDG_iff] at hGen ⊢
  refine ⟨hGen.1, fun φ ↦ ?_⟩
  obtain ⟨π, hπ, hobj, hfeas⟩ := hGen.2 φ
  refine ⟨π, hπ, fun x ↦ hobj x, fun x ↦ ?_⟩
  simpa only [joinConstraints_feasible_iff hint] using hfeas x

/-- Amalgamating two anchored Salvagnin SDGs `P₁.anchoredSalvagninSDG tag₁` and
`P₂.anchoredSalvagninSDG tag₂` with equal objective and integrality sets and distinct anchor tags
`tag₁ ≠ tag₂` yields an SDG for `P₁.joinConstraints P₂`. -/
theorem anchoredSalvagninSDG_amalgamate_isSDG {m₁ m₂ n κ : Type*} [Fintype n]
    {P₁ : LinearMIP m₁ n} {P₂ : LinearMIP m₂ n}
    (hc : P₁.c = P₂.c) (hint : P₁.intVars = P₂.intVars)
    {tag₁ tag₂ : κ} (htag : tag₁ ≠ tag₂) :
    (P₁.joinConstraints P₂).IsSDG
      ((P₁.anchoredSalvagninSDG tag₁).amalgamate (P₂.anchoredSalvagninSDG tag₂)) Sum.inl := by
  refine isSDG_amalgamate hint (P₁.anchoredSalvagninSDG_isSDG tag₁)
    (P₂.anchoredSalvagninSDG_isSDG tag₂) ?_ (P₁.anchoredSalvagninSDG_isAnchored tag₁)
    (P₂.anchoredSalvagninSDG_isAnchored tag₂) ?_ ?_ ?_ ?_
  · refine SimpleGraph.ColoredGraph.coreCompatible_of_indep
      (fun j ↦ ?_) (fun j₁ j₂ h ↦ P₁.anchoredSalvagninSDG_not_adj_inl_inl j₁ j₂ h)
      (fun j₁ j₂ h ↦ P₂.anchoredSalvagninSDG_not_adj_inl_inl j₁ j₂ h)
    simp [hc, hint]
  · intro _ u₁ h
    rcases u₁ with ⟨⟩ | i <;> simp at h
  · intro _ u₂ h
    rcases u₂ with ⟨⟩ | i <;> simp at h
  · intro u₂ h
    rcases u₂ with ⟨⟩ | i
    · simp only [anchoredSalvagninSDG_vertexColor_inr_inl, Sum.inr.injEq, Sum.inl.injEq] at h
      exact htag h
    · simp at h
  · intro u₁ h
    rcases u₁ with ⟨⟩ | i
    · simp only [anchoredSalvagninSDG_vertexColor_inr_inl, Sum.inr.injEq, Sum.inl.injEq] at h
      exact htag.symm h
    · simp at h

/-! ### Sharpness of anchor-color separation for merged SDGs -/

/-- Sharpness of anchor-color separation in `LinearMIP.isSDG_amalgamate`: for the 1-row MIPs
`P₁ : x₀ ≤ 0` and `P₂ : x₁ ≤ 1` on `Fin 2`, there exist anchored SDGs `G₁` of `P₁` and `G₂` of
`P₂` that are core-compatible and core-color isolated (but share the same anchor color)
whose amalgamation `G₁.amalgamate G₂` fails to be an SDG for `P₁.joinConstraints P₂`. -/
theorem exists_anchored_sdgs_amalgamate_not_isSDG :
    let P₁ : LinearMIP (Fin 1) (Fin 2) :=
      ⟨0, Matrix.of (fun _ j ↦ if j = 0 then 1 else 0), fun _ ↦ 0, ∅⟩
    let P₂ : LinearMIP (Fin 1) (Fin 2) :=
      ⟨0, Matrix.of (fun _ j ↦ if j = 1 then 1 else 0), fun _ ↦ 1, ∅⟩
    ∃ (G₁ G₂ : SimpleGraph.ColoredGraph (Fin 2 ⊕ Unit) Bool Bool),
      G₁.CoreCompatible G₂ ∧
      G₁.IsAnchoredAt (Set.range Sum.inl) (.inr ()) ∧
      G₂.IsAnchoredAt (Set.range Sum.inl) (.inr ()) ∧
      (∀ (k : Fin 2) (u₁ : Unit), G₁.vertexColor (.inl k) ≠ G₁.vertexColor (.inr u₁)) ∧
      (∀ (k : Fin 2) (u₂ : Unit), G₂.vertexColor (.inl k) ≠ G₂.vertexColor (.inr u₂)) ∧
      P₁.IsSDG G₁ Sum.inl ∧
      P₂.IsSDG G₂ Sum.inl ∧
      ¬ (P₁.joinConstraints P₂).IsSDG (G₁.amalgamate G₂) Sum.inl := by
  intro P₁ P₂
  obtain ⟨G₁, G₂, hCompat, hAnc₁, hAnc₂, hCol₁, hCol₂, hTriv₁, hTriv₂, φ, hφ0⟩ :=
    SimpleGraph.ColoredGraph.exists_amalgamate_aut_swap_without_anchor_sep
  have hSDGOfTriv {P : LinearMIP (Fin 1) (Fin 2)} {G : SimpleGraph.ColoredGraph (Fin 2 ⊕ Unit)
      Bool Bool} (hTriv : ∀ ψ : SimpleGraph.ColoredAut G, ψ (.inl 0) = .inl 0 ∧
        ψ (.inl 1) = .inl 1) : P.IsSDG G Sum.inl := by
    refine isSDG_iff.mpr ⟨Sum.inl_injective, fun ψ ↦ ⟨1, fun k ↦ ?_, P.isSymmetry_one⟩⟩
    fin_cases k
    · exact (hTriv ψ).1
    · exact (hTriv ψ).2
  refine ⟨G₁, G₂, hCompat, hAnc₁, hAnc₂, hCol₁, hCol₂, hSDGOfTriv hTriv₁, hSDGOfTriv hTriv₂, ?_⟩
  intro hSDG
  obtain ⟨π, hπ, hSym⟩ := (isSDG_iff.mp hSDG).2 φ
  have hπ0 : π 0 = 1 := Sum.inl.inj ((hπ 0).symm.trans hφ0)
  have hπ1 : π 1 = 0 := by
    rcases h : π 1 with ⟨_ | _ | n, hn⟩
    · rfl
    · exact absurd (π.injective (h.trans hπ0.symm)) (by decide)
    · omega
  let x : Fin 2 → ℝ := fun j ↦ if j = 0 then 0 else 1
  have hxFeas : (P₁.joinConstraints P₂).Feasible x := by
    rw [joinConstraints_feasible_iff (P₁ := P₁) (P₂ := P₂) rfl, feasible_iff, feasible_iff]
    refine ⟨⟨fun i ↦ ?_, mem_mixedIntPoints_iff.mpr fun _ h ↦ h.elim⟩,
      ⟨fun i ↦ ?_, mem_mixedIntPoints_iff.mpr fun _ h ↦ h.elim⟩⟩
    · simp [P₁, Matrix.mulVec, dotProduct, x]
    · simp [P₂, Matrix.mulVec, dotProduct, x]
  have hPermFeas : (P₁.joinConstraints P₂).Feasible (vecPerm π x) :=
    ((isSymmetry_iff.mp hSym).2 x).mp hxFeas
  rw [joinConstraints_feasible_iff (P₁ := P₁) (P₂ := P₂) rfl, feasible_iff] at hPermFeas
  have hrow0 := hPermFeas.1.1 0
  have hsym0 : π.symm 0 = 1 := π.symm_apply_eq.mpr hπ1.symm
  have hmul0 : (P₁.A *ᵥ vecPerm π x) 0 = 1 := by
    simp [P₁, Matrix.mulVec, dotProduct, vecPerm_apply, hsym0, x]
  rw [hmul0] at hrow0
  have hb0 : P₁.b 0 = 0 := rfl
  rw [hb0] at hrow0
  linarith

end LinearMIP

end AmalgamationSDG

end SymmetryDetectionGraphs

end Optimization
