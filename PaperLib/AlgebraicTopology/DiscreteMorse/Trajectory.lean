module

public import PaperLib.AlgebraicTopology.DiscreteMorse.IncidenceField

/-!
# Discrete Morse `V`-Trajectories, Reversal Duality, and Gradient Vector Fields

Same-dimension and codimension-one Forman `V`-trajectories and co-`V`-trajectories on abstract
simplicial complexes, alternating trajectory weights, step-trajectory reversal duality,
closed-trajectory duality, Forman gradient vector fields, acyclicity, finiteness, and witnesses.

## Main declarations

- `AbstractSimplicialComplex.Trajectory`, `StepTrajectory`, `CoTrajectory`, `StepCoTrajectory`,
  and their `ext_stepPairs` injectivity theorems.
- `AbstractSimplicialComplex.Trajectory.weight`, `StepTrajectory.weight`, `CoTrajectory.weight`,
  `StepCoTrajectory.weight`, `stepTrajectoryRevEquiv`, and `weight_stepTrajectoryRevEquiv`.
- `AbstractSimplicialComplex.exists_nontrivialClosed_trajectory_iff_coTrajectory`,
  `IsGradientVectorField`, `nodup_upperCells`, `nodup_lowerFaces_stepTrajectory`,
  `finite_trajectory`, and three-vertex witnesses.

## References

* Anupam Mondal, Sajal Mukherjee, Pritam Chandra Pramanik, *Cancellation of a critical pair in
  discrete Morse theory and its effect on (co)boundary operators*, arXiv:2502.06520 (2025)
  (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open TauCeti.SetLike (Face)
universe u v
namespace AbstractSimplicialComplex
section General
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}
/-! ### 1. Same-dimension and codimension-one step `V`-trajectories -/
/-- Same-dimension Forman `V`-trajectory between `q`-dimensional realization cells of `K`. -/
inductive Trajectory (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {q : ℕ} :
    K.RealizationCell q → K.RealizationCell q → Type u
  /-- Trivial zero-step `V`-trajectory at `β`. -/
  | nil {β : K.RealizationCell q} : K.Trajectory V β β
  /-- Prepend a single `V`-step `β₀ ⊃ α ∈_V β₁` to a `V`-trajectory from `β₁` to `β₂`. -/
  | cons {β₀ β₁ β₂ : K.RealizationCell q} (α : Face K) (hsub : α.val ⊆ β₀.val.val)
      (hcard : β₀.val.val.card = α.val.card + 1) (hunpaired : (α, β₀.val) ∉ V)
      (hpaired : (α, β₁.val) ∈ V) (rest : K.Trajectory V β₁ β₂) : K.Trajectory V β₀ β₂
namespace Trajectory
/-- Prepend a cell-typed codimension-one step `α` to a `(k + 1)`-dimensional `V`-trajectory. -/
@[expose]
def consCell {k : ℕ} {β₀ β₁ β₂ : K.RealizationCell (k + 1)} (α : K.RealizationCell k)
    (hs : α.val.val ⊆ β₀.val.val) (hu : (α.val, β₀.val) ∉ V) (hp : (α.val, β₁.val) ∈ V)
    (r : K.Trajectory V β₁ β₂) : K.Trajectory V β₀ β₂ :=
  cons α.val hs (β₀.property.trans (congrArg (· + 1) α.property.symm)) hu hp r

/-- Number of `V`-steps in a `V`-trajectory. -/
@[expose]
def length {q} {β₀ β₁ : K.RealizationCell q} : K.Trajectory V β₀ β₁ → ℕ
  | .nil => 0 | .cons _ _ _ _ _ r => r.length + 1

/-- Concatenation of compatible `V`-trajectories. -/
@[expose]
def append {q} {β₀ β₁ β₂ : K.RealizationCell q} :
    K.Trajectory V β₀ β₁ → K.Trajectory V β₁ β₂ → K.Trajectory V β₀ β₂
  | .nil, Q => Q | .cons α hs hc hu hp r, Q => .cons α hs hc hu hp (r.append Q)

/-- Ordered list of visited `q`-dimensional upper cells along `P`. -/
@[expose]
def upperCells {q} {β₀ β₁ : K.RealizationCell q} :
    K.Trajectory V β₀ β₁ → List (K.RealizationCell q)
  | .nil => [β₀] | .cons _ _ _ _ _ r => β₀ :: r.upperCells

/-- Ordered list of intermediate lower faces traversed by `P`. -/
@[expose]
def lowerFaces {q} {β₀ β₁ : K.RealizationCell q} : K.Trajectory V β₀ β₁ → List (Face K)
  | .nil => [] | .cons α _ _ _ _ r => α :: r.lowerFaces

/-- Ordered list of `V`-pairs `(α_i, γ_{i + 1})` traversed by `P`. -/
@[expose]
def stepPairs {q} {β₀ β₁ : K.RealizationCell q} : K.Trajectory V β₀ β₁ → List K.FacePair
  | .nil => [] | .cons (β₁ := γ) α _ _ _ _ r => (α, γ.val) :: r.stepPairs

/-- Ordered list of intermediate `k`-cells traversed by a `(k + 1)`-trajectory. -/
@[expose]
def lowerCells {k} {β₀ β₁ : K.RealizationCell (k + 1)} :
    K.Trajectory V β₀ β₁ → List (K.RealizationCell k)
  | .nil => [] | .cons α _ hc _ _ r => ⟨α, Nat.succ.inj (hc.symm.trans β₀.property)⟩ :: r.lowerCells
section SameDim
variable {q : ℕ} {β β₀ β₁ β₂ β₃ : K.RealizationCell q}
@[simp] theorem length_nil : (nil : K.Trajectory V β β).length = 0 := rfl

@[simp] theorem nil_append (Q : K.Trajectory V β₀ β₁) : nil.append Q = Q := rfl
section ConsAPI
variable (α : Face K) (hs : α.val ⊆ β₀.val.val) (hc : β₀.val.val.card = α.val.card + 1)
  (hu : (α, β₀.val) ∉ V) (hp : (α, β₁.val) ∈ V)
@[simp] theorem length_cons (r : K.Trajectory V β₁ β₂) :
    (cons α hs hc hu hp r).length = r.length + 1 := rfl

@[simp] theorem cons_append (P : K.Trajectory V β₁ β₂) (Q : K.Trajectory V β₂ β₃) :
    (cons α hs hc hu hp P).append Q = cons α hs hc hu hp (P.append Q) := rfl
end ConsAPI
private theorem stepPairs_inj {P₁ : K.Trajectory V β₀ β₁} {P₂ : K.Trajectory V β₀ β₂}
    (h : P₁.stepPairs = P₂.stepPairs) : HEq P₁ P₂ ∧ β₁ = β₂ := by induction P₁ with
  | nil => cases P₂ with | nil => exact ⟨.rfl, rfl⟩ | cons => simp [stepPairs] at h
  | cons _ _ _ _ _ _ ih => cases P₂ with | nil => simp [stepPairs] at h | cons =>
    obtain ⟨hh, ht⟩ := List.cons.inj h; obtain ⟨rfl, hγ⟩ := Prod.mk.inj hh
    cases Subtype.ext hγ; obtain ⟨hp, rfl⟩ := ih ht; cases eq_of_heq hp; exact ⟨.rfl, rfl⟩

/-- A `V`-trajectory with fixed endpoints is uniquely determined by `stepPairs`. -/
theorem ext_stepPairs {P₁ P₂ : K.Trajectory V β₀ β₁} (h : P₁.stepPairs = P₂.stepPairs) : P₁ = P₂ :=
  eq_of_heq (stepPairs_inj h).1
variable (P : K.Trajectory V β₀ β₁) (Q : K.Trajectory V β₁ β₂) (R : K.Trajectory V β₂ β₃)
@[simp] theorem append_nil : P.append nil = P := by
  induction P with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg _ ih

@[simp] theorem append_assoc : (P.append Q).append R = P.append (Q.append R) := by
  induction P with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg _ (ih Q)

@[simp] theorem length_append : (P.append Q).length = P.length + Q.length := by
  induction P <;> simp [*, Nat.add_right_comm]

/-- Append a single `V`-step at the right endpoint of a `V`-trajectory. -/
@[expose]
def snoc (α : Face K) (hs : α.val ⊆ β₁.val.val) (hc : β₁.val.val.card = α.val.card + 1)
    (hu : (α, β₁.val) ∉ V) (hp : (α, β₂.val) ∈ V) : K.Trajectory V β₀ β₂ :=
  P.append (cons α hs hc hu hp nil)

@[simp] theorem length_snoc (α : Face K) (hs : α.val ⊆ β₁.val.val)
    (hc : β₁.val.val.card = α.val.card + 1) (hu : (α, β₁.val) ∉ V) (hp : (α, β₂.val) ∈ V) :
    (P.snoc α hs hc hu hp).length = P.length + 1 := by simp [snoc]

theorem upperCells_ne_nil : P.upperCells ≠ [] := by cases P <;> simp [upperCells]

@[simp] theorem head_upperCells (h : P.upperCells ≠ [] := P.upperCells_ne_nil) :
    P.upperCells.head h = β₀ := by cases P <;> rfl

@[simp] theorem getLast_upperCells (h : P.upperCells ≠ [] := P.upperCells_ne_nil) :
    P.upperCells.getLast h = β₁ := by induction P with
  | nil => rfl | cons _ _ _ _ _ r ih => exact (List.getLast_cons r.upperCells_ne_nil).trans (ih _)

theorem mem_upperCells_of_left : β₀ ∈ P.upperCells := by cases P <;> simp [upperCells]

theorem mem_upperCells_of_right : β₁ ∈ P.upperCells := by
  induction P with | nil => simp [upperCells] | cons _ _ _ _ _ _ ih => exact .tail _ ih

theorem upperCells_append : (P.append Q).upperCells = P.upperCells ++ Q.upperCells.tail := by
  induction P with
  | nil => simpa [upperCells, head_upperCells Q Q.upperCells_ne_nil] using
      (List.cons_head_tail Q.upperCells_ne_nil).symm
  | cons _ _ _ _ _ _ ih => simp [upperCells, ih]

@[simp] theorem length_upperCells : P.upperCells.length = P.length + 1 := by
  induction P <;> simp [upperCells, *]

@[simp] theorem length_lowerFaces : P.lowerFaces.length = P.length := by
  induction P <;> simp [lowerFaces, *]

@[simp] theorem lowerFaces_append : (P.append Q).lowerFaces = P.lowerFaces ++ Q.lowerFaces := by
  induction P <;> simp [lowerFaces, *]

@[simp] theorem length_stepPairs : P.stepPairs.length = P.length := by
  induction P <;> simp [stepPairs, *]
end SameDim
private theorem zero_trivial {β₀ β₁ : K.RealizationCell 0} (P : K.Trajectory V β₀ β₁) :
    β₀ = β₁ ∧ P.length = 0 := by cases P with | nil => exact ⟨rfl, rfl⟩ | cons α =>
  have := Finset.card_pos.mpr (K.isRelLowerSet_faces.prop_of_mem α.property)
  exact absurd β₀.property (by omega)

/-- Every `0`-dimensional `V`-trajectory has equal endpoints. -/
theorem eq_of_zero {β₀ β₁ : K.RealizationCell 0} (P : K.Trajectory V β₀ β₁) : β₀ = β₁ :=
  (zero_trivial P).1

@[simp] theorem length_eq_zero_of_zero {β₀ β₁ : K.RealizationCell 0} (P : K.Trajectory V β₀ β₁) :
    P.length = 0 := (zero_trivial P).2
variable {k : ℕ} {β₀ β₁ β₂ β₃ : K.RealizationCell (k + 1)} (α : K.RealizationCell k)
  (hs : α.val.val ⊆ β₀.val.val) (hu : (α.val, β₀.val) ∉ V) (hp : (α.val, β₁.val) ∈ V)
@[simp] theorem length_consCell (r : K.Trajectory V β₁ β₂) :
    (consCell α hs hu hp r).length = r.length + 1 := rfl

@[simp] theorem consCell_append (P : K.Trajectory V β₁ β₂) (Q : K.Trajectory V β₂ β₃) :
    (consCell α hs hu hp P).append Q = consCell α hs hu hp (P.append Q) := rfl
end Trajectory
/-- Codimension-one step `V`-trajectory from a `(k + 1)`-cell `σ` to a `k`-cell `τ`. -/
structure StepTrajectory (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    (σ : K.RealizationCell (k + 1)) (τ : K.RealizationCell k) : Type u where
  /-- Final `(k + 1)`-dimensional upper cell before dropping to `τ`. -/
  lastUpper : K.RealizationCell (k + 1)
  /-- Initial `(k + 1)`-dimensional `V`-trajectory from `σ` to `lastUpper`. -/
  init : K.Trajectory V σ lastUpper
  /-- Codimension-one inclusion of `τ` in `lastUpper`. -/
  subset_last : τ.val.val ⊆ lastUpper.val.val
  /-- Unpaired condition `(τ, lastUpper) ∉ V` on the final boundary step. -/
  unpaired_last : (τ.val, lastUpper.val) ∉ V
namespace StepTrajectory
variable {k : ℕ} {σ β : K.RealizationCell (k + 1)} {τ α : K.RealizationCell k}
/-- A codimension-one step `V`-trajectory is uniquely determined by `init.stepPairs`. -/
theorem ext_stepPairs {P₁ P₂ : K.StepTrajectory V σ τ} (h : P₁.init.stepPairs = P₂.init.stepPairs) :
    P₁ = P₂ := by rcases P₁ with ⟨_, _, _, _⟩; rcases P₂ with ⟨_, _, _, _⟩
                  obtain ⟨hp, rfl⟩ := Trajectory.stepPairs_inj h; cases eq_of_heq hp; rfl

/-- Length-`0` codimension-one step `V`-trajectory for an unpaired subface `τ ⊆ σ`. -/
@[expose]
def single (σ : K.RealizationCell (k + 1)) (τ : K.RealizationCell k) (hs : τ.val.val ⊆ σ.val.val)
    (hu : (τ.val, σ.val) ∉ V) : K.StepTrajectory V σ τ := ⟨σ, .nil, hs, hu⟩

theorem single_def (σ : K.RealizationCell (k + 1)) (τ : K.RealizationCell k)
    (hs : τ.val.val ⊆ σ.val.val) (hu : (τ.val, σ.val) ∉ V) :
    single σ τ hs hu = ⟨σ, .nil, hs, hu⟩ := rfl

@[simp] theorem lastUpper_single (hs : τ.val.val ⊆ σ.val.val) (hu : (τ.val, σ.val) ∉ V) :
    (single σ τ hs hu).lastUpper = σ := rfl

@[simp] theorem init_single (hs : τ.val.val ⊆ σ.val.val) (hu : (τ.val, σ.val) ∉ V) :
    (single σ τ hs hu).init = .nil := rfl

/-- Prepend one `(k + 1)`-dimensional `V`-step at the front of a `StepTrajectory`. -/
@[expose]
def consCell (α : K.RealizationCell k) (hs : α.val.val ⊆ σ.val.val) (hu : (α.val, σ.val) ∉ V)
    (hp : (α.val, β.val) ∈ V) (r : K.StepTrajectory V β τ) : K.StepTrajectory V σ τ :=
  ⟨r.lastUpper, .consCell α hs hu hp r.init, r.subset_last, r.unpaired_last⟩

/-- Number of `V`-pairs traversed by a `StepTrajectory`. -/
@[expose]
def length (P : K.StepTrajectory V σ τ) : ℕ := P.init.length

@[simp] theorem length_single (hs : τ.val.val ⊆ σ.val.val) (hu : (τ.val, σ.val) ∉ V) :
    (single σ τ hs hu).length = 0 := rfl

@[simp] theorem length_consCell (α : K.RealizationCell k) (hs : α.val.val ⊆ σ.val.val)
    (hu : (α.val, σ.val) ∉ V) (hp : (α.val, β.val) ∈ V) (r : K.StepTrajectory V β τ) :
    (consCell α hs hu hp r).length = r.length + 1 := rfl

/-- Ordered list of `(k + 1)`-cells visited by `P`. -/
@[expose]
def upperCells (P : K.StepTrajectory V σ τ) : List (K.RealizationCell (k + 1)) := P.init.upperCells

/-- Ordered list `P.init.lowerFaces ++ [τ.val]` of lower faces visited by `P`. -/
@[expose]
def lowerFaces (P : K.StepTrajectory V σ τ) : List (Face K) := P.init.lowerFaces ++ [τ.val]

/-- Ordered list `P.init.lowerCells ++ [τ]` of `k`-cells visited by `P`. -/
@[expose]
def lowerCells (P : K.StepTrajectory V σ τ) : List (K.RealizationCell k) := P.init.lowerCells ++ [τ]
end StepTrajectory
/-- Prepend a same-dimension `(k + 1)`-trajectory to a `StepTrajectory`. -/
@[expose]
def Trajectory.appendStep {k : ℕ} {σ β : K.RealizationCell (k + 1)} {τ : K.RealizationCell k}
    (P : K.Trajectory V σ β) (S : K.StepTrajectory V β τ) : K.StepTrajectory V σ τ :=
  ⟨S.lastUpper, P.append S.init, S.subset_last, S.unpaired_last⟩

@[simp] theorem Trajectory.length_appendStep {k : ℕ} {σ β : K.RealizationCell (k + 1)}
    {τ : K.RealizationCell k} (P : K.Trajectory V σ β) (S : K.StepTrajectory V β τ) :
    (P.appendStep S).length = P.length + S.length := P.length_append S.init

/-! ### 2. Co-`V`-trajectories and codimension-one step co-`V`-trajectories -/

/-- Same-dimension Forman co-`V`-trajectory between `q`-dimensional realization cells of `K`. -/
inductive CoTrajectory (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {q : ℕ} :
    K.RealizationCell q → K.RealizationCell q → Type u
  /-- Trivial zero-step co-`V`-trajectory at `α`. -/
  | nil {α : K.RealizationCell q} : K.CoTrajectory V α α
  /-- Prepend a single co-`V`-step `α₀ ⊆ γ ∋_V α₁` to a co-`V`-trajectory from `α₁` to `α₂`. -/
  | cons {α₀ α₁ α₂ : K.RealizationCell q} (γ : K.RealizationCell (q + 1))
      (hsub : α₀.val.val ⊆ γ.val.val) (hunpaired : (α₀.val, γ.val) ∉ V)
      (hpaired : (α₁.val, γ.val) ∈ V) (rest : K.CoTrajectory V α₁ α₂) : K.CoTrajectory V α₀ α₂
namespace CoTrajectory
variable {q : ℕ}
/-- Number of co-`V`-steps in a co-`V`-trajectory. -/
@[expose]
def length {α₀ α₁} : K.CoTrajectory V (q := q) α₀ α₁ → ℕ
  | .nil => 0 | .cons _ _ _ _ r => r.length + 1

/-- Concatenation of compatible co-`V`-trajectories. -/
@[expose]
def append {α₀ α₁ α₂ : K.RealizationCell q} :
    K.CoTrajectory V α₀ α₁ → K.CoTrajectory V α₁ α₂ → K.CoTrajectory V α₀ α₂
  | .nil, Q => Q | .cons γ hs hu hp r, Q => .cons γ hs hu hp (r.append Q)

/-- Ordered list of `q`-dimensional lower cells visited by `Q`. -/
@[expose]
def lowerCells {α₀ α₁ : K.RealizationCell q} : K.CoTrajectory V α₀ α₁ → List (K.RealizationCell q)
  | .nil => [α₀] | .cons _ _ _ _ r => α₀ :: r.lowerCells

/-- Ordered list of `(q + 1)`-dimensional upper cells traversed by `Q`. -/
@[expose]
def upperCells {α₀ α₁ : K.RealizationCell q} :
    K.CoTrajectory V α₀ α₁ → List (K.RealizationCell (q + 1))
  | .nil => [] | .cons γ _ _ _ r => γ :: r.upperCells

/-- Ordered list of `V`-pairs `(α_{i + 1}, γ_i)` traversed by `Q`. -/
@[expose]
def stepPairs {α₀ α₁ : K.RealizationCell q} : K.CoTrajectory V α₀ α₁ → List K.FacePair
  | .nil => [] | .cons (α₁ := β) γ _ _ _ r => (β.val, γ.val) :: r.stepPairs
variable {α α₀ α₁ α₂ α₃ : K.RealizationCell q}
@[simp] theorem length_nil : (nil : K.CoTrajectory V α α).length = 0 := rfl
section ConsAPI
variable (γ : K.RealizationCell (q + 1)) (hs : α₀.val.val ⊆ γ.val.val) (hu : (α₀.val, γ.val) ∉ V)
  (hp : (α₁.val, γ.val) ∈ V)
@[simp] theorem length_cons (r : K.CoTrajectory V α₁ α₂) :
    (cons γ hs hu hp r).length = r.length + 1 := rfl

@[simp] theorem cons_append (P : K.CoTrajectory V α₁ α₂) (Q : K.CoTrajectory V α₂ α₃) :
    (cons γ hs hu hp P).append Q = cons γ hs hu hp (P.append Q) := rfl
end ConsAPI
private theorem stepPairs_inj {Q₁ : K.CoTrajectory V α₀ α₁} {Q₂ : K.CoTrajectory V α₀ α₂}
    (h : Q₁.stepPairs = Q₂.stepPairs) : HEq Q₁ Q₂ ∧ α₁ = α₂ := by induction Q₁ with
  | nil => cases Q₂ with | nil => exact ⟨.rfl, rfl⟩ | cons => simp [stepPairs] at h
  | cons _ _ _ _ _ ih => cases Q₂ with | nil => simp [stepPairs] at h | cons =>
    obtain ⟨hh, ht⟩ := List.cons.inj h; obtain ⟨hα, hγ⟩ := Prod.mk.inj hh; cases Subtype.ext hα
    cases Subtype.ext hγ; obtain ⟨hq, rfl⟩ := ih ht; cases eq_of_heq hq; exact ⟨.rfl, rfl⟩

/-- A co-`V`-trajectory with fixed endpoints is uniquely determined by `stepPairs`. -/
theorem ext_stepPairs {Q₁ Q₂ : K.CoTrajectory V α₀ α₁} (h : Q₁.stepPairs = Q₂.stepPairs) :
    Q₁ = Q₂ := eq_of_heq (stepPairs_inj h).1
variable (P : K.CoTrajectory V α₀ α₁) (Q : K.CoTrajectory V α₁ α₂)
@[simp] theorem length_append : (P.append Q).length = P.length + Q.length := by
  induction P <;> simp [append, *, Nat.add_right_comm]

/-- Append a single co-`V`-step at the right endpoint of a co-`V`-trajectory. -/
@[expose]
def snoc (γ : K.RealizationCell (q + 1)) (hs : α₁.val.val ⊆ γ.val.val) (hu : (α₁.val, γ.val) ∉ V)
    (hp : (α₂.val, γ.val) ∈ V) : K.CoTrajectory V α₀ α₂ := P.append (cons γ hs hu hp nil)

@[simp] theorem length_snoc (γ : K.RealizationCell (q + 1)) (hs : α₁.val.val ⊆ γ.val.val)
    (hu : (α₁.val, γ.val) ∉ V) (hp : (α₂.val, γ.val) ∈ V) :
    (P.snoc γ hs hu hp).length = P.length + 1 := by simp [snoc]

@[simp] theorem length_lowerCells : P.lowerCells.length = P.length + 1 := by
  induction P <;> simp [lowerCells, *]

@[simp] theorem length_stepPairs : P.stepPairs.length = P.length := by
  induction P <;> simp [stepPairs, *]
end CoTrajectory
/-- Codimension-one step co-`V`-trajectory from a `k`-cell `τ` to a `(k + 1)`-cell `σ`. -/
structure StepCoTrajectory (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    (τ : K.RealizationCell k) (σ : K.RealizationCell (k + 1)) : Type u where
  /-- Final `k`-dimensional lower cell before ascending to `σ`. -/
  lastLower : K.RealizationCell k
  /-- Initial `k`-dimensional co-`V`-trajectory from `τ` to `lastLower`. -/
  init : K.CoTrajectory V τ lastLower
  /-- Codimension-one inclusion of `lastLower` in `σ`. -/
  subset_last : lastLower.val.val ⊆ σ.val.val
  /-- Unpaired condition `(lastLower, σ) ∉ V` on the final coboundary step. -/
  unpaired_last : (lastLower.val, σ.val) ∉ V
namespace StepCoTrajectory
variable {k : ℕ} {τ : K.RealizationCell k} {σ : K.RealizationCell (k + 1)}
/-- A codimension-one step co-`V`-trajectory is uniquely determined by `init.stepPairs`. -/
theorem ext_stepPairs {Q₁ Q₂ : K.StepCoTrajectory V τ σ}
    (h : Q₁.init.stepPairs = Q₂.init.stepPairs) : Q₁ = Q₂ := by
  rcases Q₁ with ⟨_, _, _, _⟩; rcases Q₂ with ⟨_, _, _, _⟩
  obtain ⟨hq, rfl⟩ := CoTrajectory.stepPairs_inj h; cases eq_of_heq hq; rfl

/-- Number of `V`-pairs traversed by a `StepCoTrajectory`. -/
@[expose]
def length (Q : K.StepCoTrajectory V τ σ) : ℕ := Q.init.length
end StepCoTrajectory
/-! ### 3. Alternating trajectory weights and step-trajectory reversal duality -/
section Weights
variable [LinearOrder ι]
private theorem int_unit_mul {a b : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

private theorem int_neg_unit_mul {a b c : ℤ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hc : c = 1 ∨ c = -1) : -(a * b) * c = 1 ∨ -(a * b) * c = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide

private theorem ring_sq_eq_one {R : Type v} [Ring R] {z : ℤ} {w : R} (hw : (z : R) = w)
    (hz : z = 1 ∨ z = -1) : w * w = 1 := by
  rw [← hw, ← Int.cast_mul]; rcases hz with rfl | rfl <;> simp
namespace Trajectory
variable {k : ℕ}
/-- Ring-valued Forman alternating weight of a `(k + 1)`-dimensional `V`-trajectory over `R`. -/
@[expose]
def weight (R : Type v) [Ring R] {β₀ β₁ : K.RealizationCell (k + 1)} : K.Trajectory V β₀ β₁ → R
  | .nil => 1 | .cons (β₀ := b₀) (β₁ := γ) α _ hc _ _ r =>
    let α' : K.RealizationCell k := ⟨α, Nat.succ.inj (hc.symm.trans b₀.property)⟩
    (-(b₀.incidence R α' * γ.incidence R α')) * r.weight R

/-- Universal integral Forman weight `P.weight ℤ ∈ {-1, 0, 1}` of a `(k + 1)`-trajectory `P`. -/
@[expose]
def intWeight {β₀ β₁ : K.RealizationCell (k + 1)} (P : K.Trajectory V β₀ β₁) : ℤ := P.weight ℤ
variable {β β₀ β₁ β₂ : K.RealizationCell (k + 1)}
theorem intWeight_eq_one_or_neg_one (hV : K.IsDiscreteVectorField V) (P : K.Trajectory V β₀ β₁) :
    P.intWeight = 1 ∨ P.intWeight = -1 := by induction P with
  | nil => exact Or.inl rfl | @cons b₀ b₁ _ α hs hc _ hp _ ih =>
    let α' : K.RealizationCell k := ⟨α, Nat.succ.inj (hc.symm.trans b₀.property)⟩
    exact int_neg_unit_mul (b₀.intIncidence_eq_one_or_neg_one_of_subset (τ := α') hs)
      (b₁.intIncidence_eq_one_or_neg_one_of_subset (τ := α') (hV.subset_of_mem hp)) ih
variable (R : Type v) [Ring R]
@[simp] theorem weight_nil : (nil : K.Trajectory V β β).weight R = 1 := rfl

@[simp] theorem weight_cons {β₀ β₁ β₂ : K.RealizationCell (k + 1)} (α : Face K)
    (hs : α.val ⊆ β₀.val.val) (hc : β₀.val.val.card = α.val.card + 1) (hu : (α, β₀.val) ∉ V)
    (hp : (α, β₁.val) ∈ V) (r : K.Trajectory V β₁ β₂) :
    (cons α hs hc hu hp r).weight R =
      (-(β₀.incidence R ⟨α, Nat.succ.inj (hc.symm.trans β₀.property)⟩ *
        β₁.incidence R ⟨α, Nat.succ.inj (hc.symm.trans β₀.property)⟩)) * r.weight R := rfl

@[simp] theorem weight_consCell (α : K.RealizationCell k) (hs : α.val.val ⊆ β₀.val.val)
    (hu : (α.val, β₀.val) ∉ V) (hp : (α.val, β₁.val) ∈ V) (r : K.Trajectory V β₁ β₂) :
    (consCell α hs hu hp r).weight R = (-(β₀.incidence R α * β₁.incidence R α)) * r.weight R := rfl

@[simp] theorem intCast_intWeight (P : K.Trajectory V β₀ β₁) : (P.intWeight : R) = P.weight R := by
  induction P with | nil => exact Int.cast_one | @cons b₀ _ _ α _ hc _ _ _ ih =>
    dsimp only [intWeight, weight] at *; simp only [Int.cast_mul, Int.cast_neg,
      ← RealizationCell.intIncidence_def, RealizationCell.intCast_intIncidence, ih]

theorem commute_weight (P : K.Trajectory V β₀ β₁) (r : R) : Commute (P.weight R) r := by
  rw [← P.intCast_intWeight R]; exact Int.cast_commute P.intWeight r

theorem weight_mul_self (hV : K.IsDiscreteVectorField V) (P : K.Trajectory V β₀ β₁) :
    P.weight R * P.weight R = 1 :=
  ring_sq_eq_one (P.intCast_intWeight R) (P.intWeight_eq_one_or_neg_one hV)

@[simp] theorem weight_append (P : K.Trajectory V β₀ β₁) (Q : K.Trajectory V β₁ β₂) :
    (P.append Q).weight R = P.weight R * Q.weight R := by induction P with
  | nil => exact (one_mul _).symm | cons _ _ _ _ _ _ ih =>
    dsimp only [cons_append, weight]; rw [ih, mul_assoc]

theorem weight_snoc (P : K.Trajectory V β₀ β₁) (α : Face K) (hs : α.val ⊆ β₁.val.val)
    (hc : β₁.val.val.card = α.val.card + 1) (hu : (α, β₁.val) ∉ V) (hp : (α, β₂.val) ∈ V) :
    (P.snoc α hs hc hu hp).weight R =
      P.weight R * (-(β₁.incidence R ⟨α, Nat.succ.inj (hc.symm.trans β₁.property)⟩ *
        β₂.incidence R ⟨α, Nat.succ.inj (hc.symm.trans β₁.property)⟩)) := by
  rw [snoc, weight_append]; dsimp only [weight]; rw [mul_one]
end Trajectory
namespace StepTrajectory
variable {k : ℕ} {σ β : K.RealizationCell (k + 1)} {τ : K.RealizationCell k}
/-- Ring-valued Forman weight `P.init.weight R * ⟨P.lastUpper, τ⟩_R` of a `StepTrajectory`. -/
@[expose]
def weight (R : Type v) [Ring R] (P : K.StepTrajectory V σ τ) : R :=
  P.init.weight R * P.lastUpper.incidence R τ

/-- Definitional unfolding of `StepTrajectory.weight`. -/
theorem weight_def (R : Type v) [Ring R] (P : K.StepTrajectory V σ τ) :
    P.weight R = P.init.weight R * P.lastUpper.incidence R τ := rfl

/-- Universal integral Forman weight `P.weight ℤ ∈ {-1, 0, 1}` of a `StepTrajectory`. -/
@[expose]
def intWeight (P : K.StepTrajectory V σ τ) : ℤ := P.weight ℤ

theorem intWeight_eq_one_or_neg_one (hV : K.IsDiscreteVectorField V) (P : K.StepTrajectory V σ τ) :
    P.intWeight = 1 ∨ P.intWeight = -1 := int_unit_mul (P.init.intWeight_eq_one_or_neg_one hV)
  (P.lastUpper.intIncidence_eq_one_or_neg_one_of_subset P.subset_last)
variable (R : Type v) [Ring R]
@[simp] theorem intCast_intWeight (P : K.StepTrajectory V σ τ) :
    (P.intWeight : R) = P.weight R := by
  dsimp only [intWeight, weight]; rw [Int.cast_mul, ← Trajectory.intWeight,
    Trajectory.intCast_intWeight, ← RealizationCell.intIncidence_def,
    RealizationCell.intCast_intIncidence]

theorem commute_weight (P : K.StepTrajectory V σ τ) (r : R) : Commute (P.weight R) r := by
  rw [← P.intCast_intWeight R]; exact Int.cast_commute P.intWeight r

theorem weight_mul_self (hV : K.IsDiscreteVectorField V) (P : K.StepTrajectory V σ τ) :
    P.weight R * P.weight R = 1 :=
  ring_sq_eq_one (P.intCast_intWeight R) (P.intWeight_eq_one_or_neg_one hV)

@[simp] theorem weight_single (hs : τ.val.val ⊆ σ.val.val) (hu : (τ.val, σ.val) ∉ V) :
    (single σ τ hs hu).weight R = σ.incidence R τ := one_mul _

@[simp] theorem weight_consCell (α : K.RealizationCell k) (hs : α.val.val ⊆ σ.val.val)
    (hu : (α.val, σ.val) ∉ V) (hp : (α.val, β.val) ∈ V) (r : K.StepTrajectory V β τ) :
    (consCell α hs hu hp r).weight R = (-(σ.incidence R α * β.incidence R α)) * r.weight R :=
  mul_assoc _ _ _
end StepTrajectory
@[simp] theorem Trajectory.weight_appendStep (R : Type v) [Ring R] {k : ℕ}
    {σ β : K.RealizationCell (k + 1)} {τ : K.RealizationCell k} (P : K.Trajectory V σ β)
    (S : K.StepTrajectory V β τ) : (P.appendStep S).weight R = P.weight R * S.weight R := by
  simp [StepTrajectory.weight, Trajectory.appendStep, mul_assoc]
namespace CoTrajectory
variable {q : ℕ}
/-- Ring-valued Forman alternating weight of a co-`V`-trajectory over `R`. -/
@[expose]
def weight (R : Type v) [Ring R] {α₀ α₁ : K.RealizationCell q} : K.CoTrajectory V α₀ α₁ → R
  | .nil => 1 | .cons (α₀ := a₀) (α₁ := β) γ _ _ _ r =>
    (-(γ.incidence R a₀ * γ.incidence R β)) * r.weight R

/-- Universal integral Forman weight `Q.weight ℤ ∈ {-1, 0, 1}` of a co-`V`-trajectory `Q`. -/
@[expose]
def intWeight {α₀ α₁ : K.RealizationCell q} (Q : K.CoTrajectory V α₀ α₁) : ℤ := Q.weight ℤ
variable {α α₀ α₁ α₂ : K.RealizationCell q}
theorem intWeight_eq_one_or_neg_one (hV : K.IsDiscreteVectorField V) (Q : K.CoTrajectory V α₀ α₁) :
    Q.intWeight = 1 ∨ Q.intWeight = -1 := by induction Q with
  | nil => exact Or.inl rfl | @cons _ _ _ γ hs _ hp _ ih =>
    exact int_neg_unit_mul (γ.intIncidence_eq_one_or_neg_one_of_subset hs)
      (γ.intIncidence_eq_one_or_neg_one_of_subset (hV.subset_of_mem hp)) ih
variable (R : Type v) [Ring R]
@[simp] theorem weight_nil : (nil : K.CoTrajectory V α α).weight R = 1 := rfl

@[simp] theorem weight_cons (γ : K.RealizationCell (q + 1)) (hs : α₀.val.val ⊆ γ.val.val)
    (hu : (α₀.val, γ.val) ∉ V) (hp : (α₁.val, γ.val) ∈ V) (r : K.CoTrajectory V α₁ α₂) :
    (cons γ hs hu hp r).weight R = (-(γ.incidence R α₀ * γ.incidence R α₁)) * r.weight R := rfl

@[simp] theorem intCast_intWeight (Q : K.CoTrajectory V α₀ α₁) :
    (Q.intWeight : R) = Q.weight R := by induction Q with
  | nil => exact Int.cast_one | @cons _ _ _ _ _ _ _ _ ih =>
    dsimp only [intWeight, weight] at *; simp only [Int.cast_mul, Int.cast_neg,
      ← RealizationCell.intIncidence_def, RealizationCell.intCast_intIncidence, ih]

theorem commute_weight (Q : K.CoTrajectory V α₀ α₁) (r : R) : Commute (Q.weight R) r := by
  rw [← Q.intCast_intWeight R]; exact Int.cast_commute Q.intWeight r

theorem weight_mul_self (hV : K.IsDiscreteVectorField V) (Q : K.CoTrajectory V α₀ α₁) :
    Q.weight R * Q.weight R = 1 :=
  ring_sq_eq_one (Q.intCast_intWeight R) (Q.intWeight_eq_one_or_neg_one hV)

@[simp] theorem weight_append (P : K.CoTrajectory V α₀ α₁) (Q : K.CoTrajectory V α₁ α₂) :
    (P.append Q).weight R = P.weight R * Q.weight R := by induction P with
  | nil => exact (one_mul _).symm | cons _ _ _ _ _ ih =>
    rw [cons_append, weight_cons, ih, weight_cons, mul_assoc]

@[simp] theorem weight_snoc (Q : K.CoTrajectory V α₀ α₁) (γ : K.RealizationCell (q + 1))
    (hs : α₁.val.val ⊆ γ.val.val) (hu : (α₁.val, γ.val) ∉ V) (hp : (α₂.val, γ.val) ∈ V) :
    (Q.snoc γ hs hu hp).weight R = Q.weight R * (-(γ.incidence R α₁ * γ.incidence R α₂)) := by
  simp [snoc]
end CoTrajectory
namespace StepCoTrajectory
variable {k : ℕ} {τ : K.RealizationCell k} {σ : K.RealizationCell (k + 1)}
/-- Ring-valued Forman weight `Q.init.weight R * ⟨σ, Q.lastLower⟩_R` of a `StepCoTrajectory`. -/
@[expose]
def weight (R : Type v) [Ring R] (Q : K.StepCoTrajectory V τ σ) : R :=
  Q.init.weight R * σ.incidence R Q.lastLower

/-- Universal integral Forman weight `Q.weight ℤ ∈ {-1, 0, 1}` of a `StepCoTrajectory`. -/
@[expose]
def intWeight (Q : K.StepCoTrajectory V τ σ) : ℤ := Q.weight ℤ

theorem intWeight_eq_one_or_neg_one (hV : K.IsDiscreteVectorField V)
    (Q : K.StepCoTrajectory V τ σ) : Q.intWeight = 1 ∨ Q.intWeight = -1 := int_unit_mul
  (Q.init.intWeight_eq_one_or_neg_one hV) (σ.intIncidence_eq_one_or_neg_one_of_subset Q.subset_last)
variable (R : Type v) [Ring R]
@[simp] theorem intCast_intWeight (Q : K.StepCoTrajectory V τ σ) :
    (Q.intWeight : R) = Q.weight R := by dsimp only [intWeight, weight]; rw [Int.cast_mul,
  ← CoTrajectory.intWeight, CoTrajectory.intCast_intWeight, ← RealizationCell.intIncidence_def,
  RealizationCell.intCast_intIncidence]

theorem commute_weight (Q : K.StepCoTrajectory V τ σ) (r : R) : Commute (Q.weight R) r := by
  rw [← Q.intCast_intWeight R]; exact Int.cast_commute Q.intWeight r

theorem weight_mul_self (hV : K.IsDiscreteVectorField V) (Q : K.StepCoTrajectory V τ σ) :
    Q.weight R * Q.weight R = 1 :=
  ring_sq_eq_one (Q.intCast_intWeight R) (Q.intWeight_eq_one_or_neg_one hV)
end StepCoTrajectory
end Weights
/-- Reverse a `(k + 1)`-trajectory `P` with `τ ⊆ β` unpaired into `K.StepCoTrajectory V τ σ`. -/
@[expose]
def Trajectory.revStep {k : ℕ} {τ : K.RealizationCell k} {σ β : K.RealizationCell (k + 1)} :
    K.Trajectory V σ β → τ.val.val ⊆ β.val.val → (τ.val, β.val) ∉ V → K.StepCoTrajectory V τ σ
  | .nil, hs, hu => ⟨τ, .nil, hs, hu⟩ | .cons (β₁ := β₁) α hs₀ hc₀ hu₀ hp₀ r, hs, hu =>
    let Q := r.revStep hs hu
    let α' : K.RealizationCell k := ⟨α, Nat.succ.inj (hc₀.symm.trans σ.property)⟩
    ⟨α', Q.init.snoc (α₂ := α') β₁ Q.subset_last Q.unpaired_last hp₀, hs₀, hu₀⟩

/-- Reverse a `k`-co-trajectory `Q` with `α ⊆ σ` unpaired into `K.StepTrajectory V σ τ`. -/
@[expose]
def CoTrajectory.revStep {k : ℕ} {σ : K.RealizationCell (k + 1)} {τ α : K.RealizationCell k} :
    K.CoTrajectory V τ α → α.val.val ⊆ σ.val.val → (α.val, σ.val) ∉ V → K.StepTrajectory V σ τ
  | .nil, hs, hu => .single σ τ hs hu | .cons (α₁ := α₁) γ hs₀ hu₀ hp₀ r, hs, hu =>
    let P := r.revStep hs hu
    ⟨γ, P.init.snoc α₁.val P.subset_last
      (P.lastUpper.property.trans (congrArg (· + 1) α₁.property.symm))
      P.unpaired_last hp₀, hs₀, hu₀⟩

private def stepCoCons {k : ℕ} {τ α : K.RealizationCell k} {σ γ : K.RealizationCell (k + 1)}
    (hs : τ.val.val ⊆ γ.val.val) (hu : (τ.val, γ.val) ∉ V) (hp : (α.val, γ.val) ∈ V)
    (Q : K.StepCoTrajectory V α σ) : K.StepCoTrajectory V τ σ :=
  ⟨Q.lastLower, .cons γ hs hu hp Q.init, Q.subset_last, Q.unpaired_last⟩

private def stepSnoc {k : ℕ} {σ γ : K.RealizationCell (k + 1)} {α τ : K.RealizationCell k}
    (hp : (α.val, γ.val) ∈ V) (hs : τ.val.val ⊆ γ.val.val) (hu : (τ.val, γ.val) ∉ V)
    (P : K.StepTrajectory V σ α) : K.StepTrajectory V σ τ := ⟨γ, P.init.snoc α.val P.subset_last
  (P.lastUpper.property.trans (congrArg (· + 1) α.property.symm)) P.unpaired_last hp, hs, hu⟩

private theorem revStep_snoc {k : ℕ} {σ β γ : K.RealizationCell (k + 1)}
    {α₁ τ : K.RealizationCell k} (P : K.Trajectory V σ β) (hs₁ : α₁.val.val ⊆ β.val.val)
    (hc₁ : β.val.val.card = α₁.val.val.card + 1) (hu₁ : (α₁.val, β.val) ∉ V)
    (hp₀ : (α₁.val, γ.val) ∈ V) (hs₀ : τ.val.val ⊆ γ.val.val) (hu₀ : (τ.val, γ.val) ∉ V) :
    (P.snoc α₁.val hs₁ hc₁ hu₁ hp₀).revStep hs₀ hu₀ =
      stepCoCons hs₀ hu₀ hp₀ (P.revStep hs₁ hu₁) := by induction P with
  | nil => rfl | cons α₀ s₀ c₀ u₀ hp' r ih =>
    change ((Trajectory.cons α₀ s₀ c₀ u₀ hp' (r.snoc α₁.val hs₁ hc₁ hu₁ hp₀)).revStep hs₀ hu₀) = _
    dsimp only [Trajectory.revStep]; rw [ih hs₁ hc₁ hu₁]; rfl

private theorem revCoStep_snoc {k : ℕ} {σ γ : K.RealizationCell (k + 1)}
    {τ α₁ α₂ : K.RealizationCell k} (Q : K.CoTrajectory V τ α₁) (hs₁ : α₁.val.val ⊆ γ.val.val)
    (hu₁ : (α₁.val, γ.val) ∉ V) (hp₀ : (α₂.val, γ.val) ∈ V)
    (hs₀ : α₂.val.val ⊆ σ.val.val) (hu₀ : (α₂.val, σ.val) ∉ V) :
    (Q.snoc γ hs₁ hu₁ hp₀).revStep hs₀ hu₀ =
      StepTrajectory.consCell α₂ hs₀ hu₀ hp₀ (Q.revStep hs₁ hu₁) := by induction Q with
  | nil => rfl | cons γ₀ s₀ u₀ hp' r ih =>
    change stepSnoc hp' s₀ u₀ ((r.snoc γ hs₁ hu₁ hp₀).revStep hs₀ hu₀) = _
    rw [ih hs₁ hu₁]; rfl

/-- Canonical reversal bijection between `K.StepTrajectory V σ τ` and `K.StepCoTrajectory V τ σ`. -/
@[expose]
def stepTrajectoryRevEquiv (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    (σ : K.RealizationCell (k + 1)) (τ : K.RealizationCell k) :
    K.StepTrajectory V σ τ ≃ K.StepCoTrajectory V τ σ where
  toFun P := P.init.revStep P.subset_last P.unpaired_last
  invFun Q := Q.init.revStep Q.subset_last Q.unpaired_last
  left_inv P := by rcases P with ⟨_, init, hs, hu⟩; induction init with
    | nil => rfl | cons _ _ _ _ _ _ ih =>
      dsimp only [Trajectory.revStep]; rw [revCoStep_snoc]; exact congrArg _ (ih hs hu)
  right_inv Q := by rcases Q with ⟨_, init, hs, hu⟩; induction init with
    | nil => rfl | cons _ s₀ u₀ hp' r ih =>
      change ((stepSnoc hp' s₀ u₀ (r.revStep hs hu)).init.revStep s₀ u₀) = _
      dsimp only [stepSnoc]; rw [revStep_snoc]; exact congrArg (stepCoCons s₀ u₀ hp') (ih hs hu)

@[simp] theorem length_stepTrajectoryRevEquiv (K : AbstractSimplicialComplex ι)
    (V : Set K.FacePair) {k : ℕ} (σ : K.RealizationCell (k + 1)) (τ : K.RealizationCell k)
    (P : K.StepTrajectory V σ τ) : (K.stepTrajectoryRevEquiv V σ τ P).length = P.length := by
  rcases P with ⟨_, init, hs, hu⟩; induction init with | nil => rfl | cons _ _ _ _ _ _ ih =>
    dsimp only [stepTrajectoryRevEquiv, Equiv.coe_fn_mk, Trajectory.revStep,
      StepCoTrajectory.length, StepTrajectory.length, Trajectory.length_cons]
    rw [CoTrajectory.length_snoc]; exact congrArg (· + 1) (ih hs hu)

/-- Step-trajectory reversal preserves `R`-valued Forman weights over every unital ring `R`. -/
@[simp] theorem weight_stepTrajectoryRevEquiv [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (R : Type v) [Ring R] {k : ℕ}
    (σ : K.RealizationCell (k + 1)) (τ : K.RealizationCell k) (P : K.StepTrajectory V σ τ) :
    (K.stepTrajectoryRevEquiv V σ τ P).weight R = P.weight R := by
  rw [← StepCoTrajectory.intCast_intWeight R, ← StepTrajectory.intCast_intWeight R]; congr 1
  rcases P with ⟨_, init, hs, hu⟩; induction init with
  | nil => rfl | @cons σ β₁ β₂ α hs₀ hc₀ hu₀ hp₀ rest ih =>
    let α' : K.RealizationCell k := ⟨α, Nat.succ.inj (hc₀.symm.trans σ.property)⟩
    have hQ : (rest.revStep hs hu).init.weight ℤ * β₁.incidence ℤ (rest.revStep hs hu).lastLower =
        rest.weight ℤ * β₂.incidence ℤ τ := ih hs hu
    dsimp only [stepTrajectoryRevEquiv, Equiv.coe_fn_mk, Trajectory.revStep,
      StepCoTrajectory.intWeight, StepCoTrajectory.weight, StepTrajectory.intWeight,
      StepTrajectory.weight, Trajectory.weight]
    rw [CoTrajectory.weight_snoc]; linear_combination -(σ.incidence ℤ α' * β₁.incidence ℤ α') * hQ

/-! ### 4. Closed-trajectory duality, gradient vector fields, acyclicity, and finiteness -/

/-- Cyclic shift-reversal duality between nontrivial closed trajectories and co-trajectories. -/
theorem exists_nontrivialClosed_trajectory_iff_coTrajectory
    (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) :
    (∃ (q : ℕ) (β : K.RealizationCell q) (P : K.Trajectory V β β), 0 < P.length) ↔
      (∃ (q : ℕ) (α : K.RealizationCell q) (Q : K.CoTrajectory V α α), 0 < Q.length) := by
  refine ⟨fun ⟨q, β, P, hpos⟩ ↦ ?_, fun ⟨k, α, Q, hpos⟩ ↦ ?_⟩
  · cases q with | zero => simp at hpos | succ k => cases P with
    | nil => simp at hpos | @cons _ β₁ _ α hs hc hu hp r =>
      let α' : K.RealizationCell k := ⟨α, Nat.succ.inj (hc.symm.trans β.property)⟩
      let Qs := K.stepTrajectoryRevEquiv V β₁ α' ⟨β, r, hs, hu⟩
      exact ⟨k, α', Qs.init.snoc (α₂ := α') β₁ Qs.subset_last Qs.unpaired_last hp, by simp⟩
  · cases Q with | nil => simp at hpos | @cons _ α₁ _ γ hs hu hp r =>
    let Ps := (K.stepTrajectoryRevEquiv V γ α₁).symm ⟨α, r, hs, hu⟩
    exact ⟨k + 1, γ, Ps.init.snoc α₁.val Ps.subset_last
      (Ps.lastUpper.property.trans (congrArg (· + 1) α₁.property.symm))
      Ps.unpaired_last hp, by simp⟩

/-- Forman gradient discrete vector field on `K`: a discrete vector field without closed loops. -/
@[expose]
def IsGradientVectorField (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) : Prop :=
  K.IsDiscreteVectorField V ∧ ∀ {q} (β : K.RealizationCell q) (P : K.Trajectory V β β), P.length = 0

theorem isGradientVectorField_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) :
    K.IsGradientVectorField V ↔ K.IsDiscreteVectorField V ∧
      ∀ {q} (β : K.RealizationCell q) (P : K.Trajectory V β β), P.length = 0 := Iff.rfl

@[simp] theorem isGradientVectorField_iff : K.IsGradientVectorField V ↔ K.IsDiscreteVectorField V ∧
    ∀ {q} (β : K.RealizationCell q) (P : K.Trajectory V β β), P.length = 0 := Iff.rfl

/-- Co-trajectory characterization of `IsGradientVectorField`. -/
theorem isGradientVectorField_iff_coTrajectory :
    K.IsGradientVectorField V ↔ K.IsDiscreteVectorField V ∧
      ∀ {q : ℕ} (α : K.RealizationCell q) (Q : K.CoTrajectory V α α), Q.length = 0 := by
  refine and_congr_right' ⟨fun h q α Q ↦ ?_, fun h q β P ↦ ?_⟩ <;> by_contra hne
  · obtain ⟨_, β, P, hp⟩ := (K.exists_nontrivialClosed_trajectory_iff_coTrajectory V).mpr
      ⟨q, α, Q, Nat.pos_of_ne_zero hne⟩; exact hp.ne' (h β P)
  · obtain ⟨_, α, Q, hp⟩ := (K.exists_nontrivialClosed_trajectory_iff_coTrajectory V).mp
      ⟨q, β, P, Nat.pos_of_ne_zero hne⟩; exact hp.ne' (h α Q)

/-- The empty discrete vector field is a gradient discrete vector field on `K`. -/
theorem isGradientVectorField_empty (K : AbstractSimplicialComplex ι) :
    K.IsGradientVectorField ∅ := ⟨K.isDiscreteVectorField_empty, fun _ P ↦ by
  cases P with | nil => rfl | cons _ _ _ _ hp => exact False.elim hp⟩

private def mapSubsetAux {V' : Set K.FacePair} (hV : K.IsDiscreteVectorField V) (hsV : V' ⊆ V)
    {q} {β₀ β₁ : K.RealizationCell q} :
    (P : K.Trajectory V' β₀ β₁) → {Q : K.Trajectory V β₀ β₁ // Q.length = P.length}
  | .nil => ⟨.nil, rfl⟩ | .cons α hs hc hu' hp' r => let ⟨R, hR⟩ := mapSubsetAux hV hsV r
    ⟨.cons α hs hc (fun hb ↦ hu' (by simpa [hV.eq_of_mem_left hb (hsV hp')] using hp'))
      (hsV hp') R, congrArg (· + 1) hR⟩

/-- Every subset of a gradient discrete vector field is a gradient discrete vector field. -/
theorem IsGradientVectorField.mono {V' : Set K.FacePair} (hV : K.IsGradientVectorField V)
    (hsub : V' ⊆ V) : K.IsGradientVectorField V' :=
  ⟨hV.1.mono hsub, fun β P ↦ let ⟨Q, hQ⟩ := mapSubsetAux hV.1 hsub P; hQ.symm.trans (hV.2 β Q)⟩
namespace Trajectory
variable {q : ℕ} {β β₀ β₁ : K.RealizationCell q}
private theorem uzero (P : K.Trajectory V β₀ β₁) (h : ∀ x, (x, β₁.val) ∉ V) :
    β₀ = β₁ ∧ P.length = 0 := by induction P with
  | nil => exact ⟨rfl, rfl⟩ | cons x _ _ _ hp _ ih => obtain ⟨rfl, _⟩ := ih h; exact absurd hp (h x)

private theorem unil (P : K.Trajectory V β β) (h : ∀ x, (x, β.val) ∉ V) : P = .nil :=
  ext_stepPairs (List.length_eq_zero_iff.mp (P.length_stepPairs.trans (P.uzero h).2))

theorem eq_of_isCritical_right (P : K.Trajectory V β₀ β₁) (hc : K.IsFieldCritical V β₁.val) : β₀ =
    β₁ :=
  (P.uzero hc.2).1

theorem length_eq_zero_of_isCritical_right (P : K.Trajectory V β₀ β₁)
    (hc : K.IsFieldCritical V β₁.val) :
    P.length = 0 := (P.uzero hc.2).2

theorem subsingleton_of_isCritical_right (hc : K.IsFieldCritical V β.val) :
    Subsingleton (K.Trajectory V β β) := ⟨fun P₁ P₂ ↦ (P₁.unil hc.2).trans (P₂.unil hc.2).symm⟩

theorem isEmpty_of_isCritical_right (hne : β₀ ≠ β₁) (hc : K.IsFieldCritical V β₁.val) :
    IsEmpty (K.Trajectory V β₀ β₁) := ⟨fun P ↦ hne (P.eq_of_isCritical_right hc)⟩

theorem eq_of_mem_left_right (hV : K.IsDiscreteVectorField V) {γ : Face K}
    (P : K.Trajectory V β₀ β₁) (hm : (β₁.val, γ) ∈ V) : β₀ = β₁ :=
  (P.uzero fun _ ↦ hV.not_mem_right_of_mem_left hm).1

theorem length_eq_zero_of_mem_left_right (hV : K.IsDiscreteVectorField V) {γ : Face K}
    (P : K.Trajectory V β₀ β₁) (hm : (β₁.val, γ) ∈ V) : P.length = 0 :=
  (P.uzero fun _ ↦ hV.not_mem_right_of_mem_left hm).2
end Trajectory
namespace CoTrajectory
variable {q : ℕ} {β β₀ β₁ : K.RealizationCell q}
private theorem uzero {α₀ α₁ : K.RealizationCell q} (Q : K.CoTrajectory V α₀ α₁)
    (h : ∀ y, (α₁.val, y) ∉ V) : α₀ = α₁ ∧ Q.length = 0 := by induction Q with
  | nil => exact ⟨rfl, rfl⟩
  | cons γ _ _ hp _ ih => obtain ⟨rfl, _⟩ := ih h; exact absurd hp (h γ.val)

private theorem unil (Q : K.CoTrajectory V β β) (h : ∀ y, (β.val, y) ∉ V) : Q = .nil :=
  ext_stepPairs (List.length_eq_zero_iff.mp (Q.length_stepPairs.trans (Q.uzero h).2))

theorem eq_of_isCritical_right (Q : K.CoTrajectory V β₀ β₁) (hc : K.IsFieldCritical V β₁.val) : β₀ =
    β₁ :=
  (Q.uzero hc.1).1

theorem length_eq_zero_of_isCritical_right (Q : K.CoTrajectory V β₀ β₁)
    (hc : K.IsFieldCritical V β₁.val) :
    Q.length = 0 := (Q.uzero hc.1).2

theorem subsingleton_of_isCritical_right (hc : K.IsFieldCritical V β.val) :
    Subsingleton (K.CoTrajectory V β β) := ⟨fun Q₁ Q₂ ↦ (Q₁.unil hc.1).trans (Q₂.unil hc.1).symm⟩

theorem isEmpty_of_isCritical_right (hne : β₀ ≠ β₁) (hc : K.IsFieldCritical V β₁.val) :
    IsEmpty (K.CoTrajectory V β₀ β₁) := ⟨fun Q ↦ hne (Q.eq_of_isCritical_right hc)⟩

theorem eq_of_mem_right_right (hV : K.IsDiscreteVectorField V) {δ : Face K}
    (Q : K.CoTrajectory V β₀ β₁) (hm : (δ, β₁.val) ∈ V) : β₀ = β₁ :=
  (Q.uzero fun _ ↦ hV.not_mem_left_of_mem_right hm).1

theorem length_eq_zero_of_mem_right_right (hV : K.IsDiscreteVectorField V) {δ : Face K}
    (Q : K.CoTrajectory V β₀ β₁) (hm : (δ, β₁.val) ∈ V) : Q.length = 0 :=
  (Q.uzero fun _ ↦ hV.not_mem_left_of_mem_right hm).2
end CoTrajectory
namespace IsGradientVectorField
section Acyclicity
variable {q : ℕ} {β₀ β₁ : K.RealizationCell q}
private theorem exists_prefix_of_mem_upperCells {γ : K.RealizationCell q}
    (P : K.Trajectory V β₀ β₁) (h : γ ∈ P.upperCells) : Nonempty (K.Trajectory V β₀ γ) := by
  induction P with | nil => exact List.mem_singleton.mp h ▸ ⟨.nil⟩ | cons x hs hc hu hp _ ih =>
    rcases List.mem_cons.mp h with rfl | hm; · exact ⟨.nil⟩
    obtain ⟨R⟩ := ih hm; exact ⟨.cons x hs hc hu hp R⟩

private theorem exists_upperCell_tail_of_mem_lowerFaces {x : Face K}
    (P : K.Trajectory V β₀ β₁) (hx : x ∈ P.lowerFaces) :
    ∃ γ ∈ P.upperCells.tail, (x, γ.val) ∈ V ∧ Nonempty (K.Trajectory V γ β₁) := by induction P with
  | nil => simp [Trajectory.lowerFaces] at hx | @cons _ γ _ _ _ _ _ hp r ih =>
    rcases List.mem_cons.mp hx with rfl | hm; · exact ⟨γ, r.mem_upperCells_of_left, hp, ⟨r⟩⟩
    obtain ⟨δ, hδ, hpδ, hR⟩ := ih hm; exact ⟨δ, List.mem_of_mem_tail hδ, hpδ, hR⟩

private theorem exists_prefix_of_mem_lowerCells {δ : K.RealizationCell q}
    (Q : K.CoTrajectory V β₀ β₁) (h : δ ∈ Q.lowerCells) : Nonempty (K.CoTrajectory V β₀ δ) := by
  induction Q with | nil => exact List.mem_singleton.mp h ▸ ⟨.nil⟩ | cons γ hs hu hp _ ih =>
    rcases List.mem_cons.mp h with rfl | hm; · exact ⟨.nil⟩
    obtain ⟨R⟩ := ih hm; exact ⟨.cons γ hs hu hp R⟩

/-- Visited upper cells of any `V`-trajectory along a gradient vector field are `Nodup`. -/
theorem nodup_upperCells (hV : K.IsGradientVectorField V) (P : K.Trajectory V β₀ β₁) :
    P.upperCells.Nodup := by induction P with
  | nil => exact List.nodup_singleton _ | cons x hs hc hu hp r ih =>
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ih⟩; obtain ⟨R⟩ := exists_prefix_of_mem_upperCells r hm
    have hz := hV.2 _ (.cons x hs hc hu hp R); simp at hz

/-- Traversed lower faces of any `V`-trajectory along a gradient vector field are `Nodup`. -/
theorem nodup_lowerFaces (hV : K.IsGradientVectorField V) (P : K.Trajectory V β₀ β₁) :
    P.lowerFaces.Nodup := by induction P with
  | nil => exact List.nodup_nil | @cons _ γ _ _ _ _ _ hp r ih =>
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ih⟩
    obtain ⟨δ, hδ, hpδ, _⟩ := exists_upperCell_tail_of_mem_lowerFaces r hm
    have hn := hV.nodup_upperCells r
    rw [← List.cons_head_tail r.upperCells_ne_nil, Trajectory.head_upperCells] at hn
    exact (List.nodup_cons.mp hn).1 (Subtype.ext (hV.1.eq_of_mem_left hp hpδ) ▸ hδ)

/-- Visited lower cells of any co-`V`-trajectory along a gradient vector field are `Nodup`. -/
theorem nodup_lowerCells_coTrajectory (hV : K.IsGradientVectorField V)
    (Q : K.CoTrajectory V β₀ β₁) : Q.lowerCells.Nodup := by
  have hco : ∀ {q : ℕ} (c : K.RealizationCell q) (R : K.CoTrajectory V c c), R.length = 0 :=
    (K.isGradientVectorField_iff_coTrajectory.mp hV).2
  induction Q with | nil => exact List.nodup_singleton _ | cons γ hs hu hp r ih =>
    refine List.nodup_cons.mpr ⟨fun hm ↦ ?_, ih⟩; obtain ⟨R⟩ := exists_prefix_of_mem_lowerCells r hm
    have hz := hco _ (.cons γ hs hu hp R); simp at hz

/-- Every `V`-trajectory along a gradient vector field has length `< |C_q(K)|`. -/
theorem length_lt_card (hV : K.IsGradientVectorField V) (P : K.Trajectory V β₀ β₁)
    [Fintype (K.RealizationCell q)] : P.length < Fintype.card (K.RealizationCell q) := by
  classical
  have hle := Finset.card_le_univ P.upperCells.toFinset
  rw [List.toFinset_card_of_nodup (hV.nodup_upperCells P), P.length_upperCells] at hle; omega

/-- Every co-`V`-trajectory along a gradient vector field has length `< |C_q(K)|`. -/
theorem length_coTrajectory_lt_card (hV : K.IsGradientVectorField V) (Q : K.CoTrajectory V β₀ β₁)
    [Fintype (K.RealizationCell q)] : Q.length < Fintype.card (K.RealizationCell q) := by
  classical
  have hle := Finset.card_le_univ Q.lowerCells.toFinset
  rw [List.toFinset_card_of_nodup (hV.nodup_lowerCells_coTrajectory Q),
    Q.length_lowerCells] at hle; omega
end Acyclicity
/-- All lower faces visited by a `StepTrajectory` along a gradient vector field are `Nodup`. -/
theorem nodup_lowerFaces_stepTrajectory (hV : K.IsGradientVectorField V) {k : ℕ}
    {σ : K.RealizationCell (k + 1)} {τ : K.RealizationCell k} (P : K.StepTrajectory V σ τ) :
    P.lowerFaces.Nodup := by
  rw [StepTrajectory.lowerFaces, List.nodup_append]
  refine ⟨hV.nodup_lowerFaces P.init, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
  rcases List.mem_singleton.mp hy with rfl; subst hxy
  obtain ⟨γ, _, hpγ, ⟨R⟩⟩ := exists_upperCell_tail_of_mem_lowerFaces P.init hx
  have hz := hV.2 P.lastUpper (.consCell τ P.subset_last P.unpaired_last hpγ R); simp at hz
variable [Finite ι]
private theorem finite_of_stepPairs {X C : Type u} [Finite C] (f : X → List K.FacePair)
    (hf : Function.Injective f) (hb : ∀ [Fintype C] (x : X), (f x).length < Fintype.card C) :
    Finite X := by
  let := Fintype.ofFinite C; refine Finite.of_injective
    (fun x (i : Fin (Fintype.card C)) ↦ (f x)[i.val]?) fun x y h ↦ hf <| List.ext_getElem? fun n ↦
      if hn : n < Fintype.card C then congrFun h ⟨n, hn⟩ else (List.getElem?_eq_none
        (by have := hb x; omega)).trans (List.getElem?_eq_none (by have := hb y; omega)).symm

/-- Finiteness of `K.Trajectory V β₀ β₁` on a `Finite` vertex type for gradient `V`. -/
theorem finite_trajectory (hV : K.IsGradientVectorField V) {q : ℕ} (β₀ β₁ : K.RealizationCell q) :
    Finite (K.Trajectory V β₀ β₁) :=
  finite_of_stepPairs (C := K.RealizationCell q) Trajectory.stepPairs
    (fun _ _ ↦ Trajectory.ext_stepPairs) fun P ↦ P.length_stepPairs.trans_lt (hV.length_lt_card P)

/-- Finiteness of `K.StepTrajectory V σ τ` on a `Finite` vertex type for gradient `V`. -/
theorem finite_stepTrajectory (hV : K.IsGradientVectorField V) {k : ℕ}
    (σ : K.RealizationCell (k + 1)) (τ : K.RealizationCell k) : Finite (K.StepTrajectory V σ τ) :=
  finite_of_stepPairs (C := K.RealizationCell (k + 1)) (fun P ↦ P.init.stepPairs)
    (fun _ _ ↦ StepTrajectory.ext_stepPairs)
    fun P ↦ P.init.length_stepPairs.trans_lt (hV.length_lt_card P.init)

/-- Finiteness of `K.CoTrajectory V α₀ α₁` on a `Finite` vertex type for gradient `V`. -/
theorem finite_coTrajectory (hV : K.IsGradientVectorField V) {q : ℕ} (α₀ α₁ : K.RealizationCell q) :
    Finite (K.CoTrajectory V α₀ α₁) :=
  finite_of_stepPairs (C := K.RealizationCell q) CoTrajectory.stepPairs
    (fun _ _ ↦ CoTrajectory.ext_stepPairs)
    fun Q ↦ Q.length_stepPairs.trans_lt (hV.length_coTrajectory_lt_card Q)

/-- Finiteness of `K.StepCoTrajectory V τ σ` on a `Finite` vertex type for gradient `V`. -/
theorem finite_stepCoTrajectory (hV : K.IsGradientVectorField V) {k : ℕ} (τ : K.RealizationCell k)
    (σ : K.RealizationCell (k + 1)) : Finite (K.StepCoTrajectory V τ σ) :=
  have := hV.finite_stepTrajectory σ τ; Finite.of_equiv _ (K.stepTrajectoryRevEquiv V σ τ)
end IsGradientVectorField
end General
/-! ### 5. Positive and negative `Fin 3` gradient vector field witnesses -/
section FinThreeWitnesses
private abbrev K3 : AbstractSimplicialComplex (Fin 3) := ⊤

private def f3 (s : Finset (Fin 3)) (hs : s.Nonempty := by decide) : Face K3 :=
  ⟨s, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hs⟩

private def pot3 (s : Finset (Fin 3)) : ℕ := if s = {1, 2} then 0 else if s = {0, 1} then 1 else 2

private theorem isDVF3 {a b c d e f : Face K3} (ha : a.val ⊆ b.val ∧ b.val.card = a.val.card + 1)
    (hc : c.val ⊆ d.val ∧ d.val.card = c.val.card + 1)
    (he : e.val ⊆ f.val ∧ f.val.card = e.val.card + 1)
    (hdisj : List.Nodup [a.val, b.val, c.val, d.val, e.val, f.val]) :
    K3.IsDiscreteVectorField {(a, b), (c, d), (e, f)} := by
  refine isDiscreteVectorField_iff.mpr
    ⟨by rintro _ (rfl | rfl | rfl); exacts [ha, hc, he], fun γ p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rcases hp₁ with ⟨rfl | rfl | rfl, h₁ | h₁⟩ <;> rcases hp₂ with ⟨rfl | rfl | rfl, h₂ | h₂⟩ <;>
    first | rfl | (have hv := congrArg Subtype.val (h₁.trans h₂.symm)
                   simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hdisj
                   tauto)

/-- Positive `Fin 3` witness: `⊤` admits a nonempty gradient discrete vector field. -/
theorem exists_nonempty_isGradientVectorField_fin_three :
    ∃ V : Set (⊤ : AbstractSimplicialComplex (Fin 3)).FacePair,
      V.Nonempty ∧ (⊤ : AbstractSimplicialComplex (Fin 3)).IsGradientVectorField V := by
  let V : Set K3.FacePair := {(f3 {0}, f3 {0, 1}), (f3 {1}, f3 {1, 2}), (f3 {0, 2}, f3 {0, 1, 2})}
  have hdec : ∀ {q : ℕ} {b₀ b₁ : K3.RealizationCell q} (P : K3.Trajectory V b₀ b₁),
      P.length + pot3 b₁.val.val ≤ pot3 b₀.val.val := by
    intro q b₀ b₁ P; induction P with | nil => simp | @cons d₀ d₁ _ α hs hc hu hp _ ih =>
      have hlt : pot3 d₁.val.val < pot3 d₀.val.val := by
        have hf (s) (e : d₀.val.val = s) (h : s.Nonempty := by decide) :
            d₀.val = f3 s h := Subtype.ext e
        rcases hp with h | h | h <;> obtain ⟨rfl, hd₁⟩ := Prod.mk.inj h
        · have hd : ∀ s, {0} ⊆ s → s.card = 2 → s ≠ {0, 1} → pot3 {0, 1} < pot3 s := by decide
          exact congrArg (pot3 ·.val) hd₁ ▸
            hd d₀.val.val hs hc fun e ↦ hu (by simp [V, hf {0, 1} e])
        · have hd : ∀ s, {1} ⊆ s → s.card = 2 → s ≠ {1, 2} → pot3 {1, 2} < pot3 s := by decide
          exact congrArg (pot3 ·.val) hd₁ ▸
            hd d₀.val.val hs hc fun e ↦ hu (by simp [V, hf {1, 2} e])
        · exact absurd (by simp [V, hf {0, 1, 2} (Finset.eq_univ_of_card _ hc)]) hu
      simp only [Trajectory.length_cons]; omega
  refine ⟨V, ⟨(f3 {0}, f3 {0, 1}), by simp [V]⟩,
    isDVF3 (by decide) (by decide) (by decide) (by decide), fun β P ↦ by have := hdec P; omega⟩

/-- Negative `Fin 3` witness: a cyclic `3`-pair discrete vector field on `⊤` is not gradient. -/
theorem exists_isDiscreteVectorField_not_isGradientVectorField_fin_three :
    ∃ V : Set (⊤ : AbstractSimplicialComplex (Fin 3)).FacePair,
      (⊤ : AbstractSimplicialComplex (Fin 3)).IsDiscreteVectorField V ∧
        ¬ (⊤ : AbstractSimplicialComplex (Fin 3)).IsGradientVectorField V := by
  let V : Set K3.FacePair := {(f3 {0}, f3 {0, 1}), (f3 {1}, f3 {1, 2}), (f3 {2}, f3 {0, 2})}
  refine ⟨V, isDVF3 (by decide) (by decide) (by decide) (by decide), fun hgrad ↦ ?_⟩
  let c (q : ℕ) (s : Finset (Fin 3)) (h : s.Nonempty := by decide)
      (hc : s.card = q + 1 := by decide) : K3.RealizationCell q := ⟨f3 s h, hc⟩
  have hnot : ∀ p : K3.FacePair, (p.1.val, p.2.val) ∉
      ([({0}, {0, 1}), ({1}, {1, 2}), ({2}, {0, 2})] : List (Finset (Fin 3) × Finset (Fin 3))) →
      p ∉ V := by rintro p h (rfl | rfl | rfl) <;> exact h (by decide)
  let loop : K3.Trajectory V (c 1 {0, 1}) (c 1 {0, 1}) :=
    .consCell (β₁ := c 1 {1, 2}) (c 0 {1}) (by decide) (hnot _ (by decide)) (by simp [V, c])
      (.consCell (β₁ := c 1 {0, 2}) (c 0 {2}) (by decide) (hnot _ (by decide)) (by simp [V, c])
        (.consCell (β₁ := c 1 {0, 1}) (c 0 {0}) (by decide) (hnot _ (by decide))
          (by simp [V, c]) .nil))
  have hlen := hgrad.2 (c 1 {0, 1}) loop; simp [loop] at hlen
end FinThreeWitnesses
end AbstractSimplicialComplex
