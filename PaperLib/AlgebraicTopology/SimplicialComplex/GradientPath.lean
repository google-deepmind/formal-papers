module

public import PaperLib.AlgebraicTopology.SimplicialComplex.DiscreteGradientField
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

/-!
# Critical Cells, Simplicial Incidence Signs, and Acyclic Gradient Paths

Combinatorial foundations for Forman's discrete Morse chain complex on abstract simplicial complexes
`K : AbstractSimplicialComplex ι`:

1. **Critical cells and incidence signs**:
   `CriticalCell`, `criticalCellEquivCriticalCells` identifying gradient critical cells with
   Morse-function critical cells, and the ordered simplicial incidence coefficient `incidenceSign`
   with orthogonality (`incidenceSign_sq_eq_one`) and boundary-square vanishing
   (`sum_incidenceSign_mul_eq_zero`).
2. **Alternating gradient paths and acyclicity finiteness**:
   acyclic inductive paths `DownUpPath` and `UpDownPath` together with boundary paths
   `MorseBoundaryPath`, their Forman multiplicative weights, injective simple-path embeddings into
   `hasseGradientDigraph`, length bounds, and finiteness on finite simplicial complexes.

## Main declarations

- `AbstractSimplicialComplex.CriticalCell`,
  `AbstractSimplicialComplex.criticalCellEquivCriticalCells`,
  `AbstractSimplicialComplex.incidenceSign`,
  `AbstractSimplicialComplex.incidenceSign_mul_self`,
  `AbstractSimplicialComplex.incidenceSign_sq_eq_one`,
  `AbstractSimplicialComplex.sum_incidenceSign_mul_face_eq_zero`,
  `AbstractSimplicialComplex.sum_incidenceSign_mul_eq_zero`.
- `AbstractSimplicialComplex.DownUpPath`, `AbstractSimplicialComplex.UpDownPath`,
  `AbstractSimplicialComplex.MorseBoundaryPath`.

## References

* Chong Zheng, *Connecting Discrete Morse Functions via Birth-Death Transitions*,
  arXiv:2508.15736 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

universe u v

namespace AbstractSimplicialComplex

/-! ### 1. Critical cells and incidence signs -/

section CriticalAndIncidence

/-- The `q`-dimensional critical cells of `K` with respect to a discrete gradient vector field
`V`: `q`-simplices whose underlying face participates in no pair of `V`. -/
abbrev CriticalCell {ι : Type u} (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) :=
  {c : K.RealizationCell q // K.IsCriticalFace V c.val}

/-- Extensionality for `AbstractSimplicialComplex.CriticalCell`. -/
@[ext]
theorem CriticalCell.ext {ι : Type u} {K : AbstractSimplicialComplex ι}
    {V : K.DiscreteGradientField} {q : ℕ} {a b : K.CriticalCell V q}
    (h : a.val.val.val = b.val.val.val) : a = b :=
  Subtype.ext (RealizationCell.ext h)

/-- Canonical equivalence between critical cells of the gradient field `K.gradientFieldOfMorse hf`
and the critical cells of the discrete Morse function `f`. -/
def criticalCellEquivCriticalCells {ι : Type u} (K : AbstractSimplicialComplex ι)
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (q : ℕ) :
    K.CriticalCell (K.gradientFieldOfMorse hf) q ≃ K.criticalCells f q :=
  Equiv.subtypeEquivRight fun c : K.RealizationCell q ↦
    K.isCriticalFace_gradientFieldOfMorse_iff hf c.val

/-- Definitional unfolding of `criticalCellEquivCriticalCells`. -/
theorem criticalCellEquivCriticalCells_def {ι : Type u} (K : AbstractSimplicialComplex ι)
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) (q : ℕ) :
    K.criticalCellEquivCriticalCells hf q =
      Equiv.subtypeEquivRight fun c : K.RealizationCell q ↦
        K.isCriticalFace_gradientFieldOfMorse_iff hf c.val := by
  rfl

/-- Evaluation of `criticalCellEquivCriticalCells` on underlying realization cells. -/
@[simp]
theorem criticalCellEquivCriticalCells_apply_coe {ι : Type u} (K : AbstractSimplicialComplex ι)
    {f : TauCeti.SetLike.Face K → ℝ} (hf : K.IsDiscreteMorse f) {q : ℕ}
    (c : K.CriticalCell (K.gradientFieldOfMorse hf) q) :
    ((K.criticalCellEquivCriticalCells hf q c : K.criticalCells f q) : K.RealizationCell q) =
      c.val := by
  rfl

/-- Evaluation of `(criticalCellEquivCriticalCells).symm` on underlying realization cells. -/
@[simp]
theorem criticalCellEquivCriticalCells_symm_apply_coe {ι : Type u}
    (K : AbstractSimplicialComplex ι) {f : TauCeti.SetLike.Face K → ℝ}
    (hf : K.IsDiscreteMorse f) {q : ℕ} (c : K.criticalCells f q) :
    (((K.criticalCellEquivCriticalCells hf q).symm c :
        K.CriticalCell (K.gradientFieldOfMorse hf) q) : K.RealizationCell q) = c.val := by
  rfl

variable {ι : Type u} [LinearOrder ι]

/-- The ordered simplicial incidence sign `⟨σ, α⟩ ∈ {0, 1, -1} ⊆ R` between a `(q + 1)`-cell
`σ` and a `q`-cell `α`, defined as the coefficient of `α` in `boundaryCell R σ`. -/
def incidenceSign (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {q : ℕ}
    (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) : R :=
  TauCeti.OrderedSimplicialChain.boundaryCell R σ α

/-- Definitional unfolding of `AbstractSimplicialComplex.incidenceSign`. -/
theorem incidenceSign_def (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {q : ℕ}
    (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) :
    K.incidenceSign R σ α = TauCeti.OrderedSimplicialChain.boundaryCell R σ α := by
  rfl

/-- The incidence sign on the `j`-th deleted-vertex face of `σ` equals `(-1)^j`. -/
@[simp]
theorem incidenceSign_apply_face (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {q : ℕ}
    (σ : K.RealizationCell (q + 1)) (j : Fin (q + 2)) :
    K.incidenceSign R σ (σ.face j) = (-1 : R) ^ (j : ℕ) := by
  rw [incidenceSign_def]
  exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_face R σ j

/-- The incidence sign vanishes whenever `α` is not a face of `σ`. -/
theorem incidenceSign_eq_zero_of_not_subset (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {q : ℕ} (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q)
    (h : ¬ α.val.val ⊆ σ.val.val) : K.incidenceSign R σ α = 0 := by
  rw [incidenceSign_def]
  exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset R σ α h

/-- Over a nontrivial ring, the incidence sign is nonzero iff `α` is a subface of `σ`. -/
@[simp]
theorem incidenceSign_ne_zero_iff (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    [Nontrivial R] {q : ℕ} (σ : K.RealizationCell (q + 1)) (α : K.RealizationCell q) :
    K.incidenceSign R σ α ≠ 0 ↔ α.val.val ⊆ σ.val.val := by
  rw [incidenceSign_def]
  exact TauCeti.OrderedSimplicialChain.boundaryCell_apply_ne_zero_iff R σ α

/-- When `α` is a codimension-one face of `σ`, the incidence sign squares to `1`. -/
theorem incidenceSign_mul_self (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {α : K.RealizationCell q} (h : α.val.val ⊆ σ.val.val) :
    K.incidenceSign R σ α * K.incidenceSign R σ α = 1 := by
  obtain ⟨j, rfl⟩ := (σ.exists_face_eq_iff_subset α).mpr h
  rw [incidenceSign_apply_face, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- Exponential square form of `incidenceSign_mul_self`. -/
theorem incidenceSign_sq_eq_one (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R] {q : ℕ}
    {σ : K.RealizationCell (q + 1)} {α : K.RealizationCell q} (h : α.val.val ⊆ σ.val.val) :
    K.incidenceSign R σ α ^ 2 = 1 := by
  rw [sq]
  exact K.incidenceSign_mul_self R h

/-- Boundary-squared identity summed over the deleted-vertex faces of a `(q + 2)`-cell `τ`,
requiring no finiteness hypothesis on `K`. -/
theorem sum_incidenceSign_mul_face_eq_zero (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {q : ℕ} (τ : K.RealizationCell (q + 2)) (α : K.RealizationCell q) :
    ∑ i : Fin (q + 3), K.incidenceSign R τ (τ.face i) * K.incidenceSign R (τ.face i) α = 0 := by
  have hbb := congrFun (congrArg DFunLike.coe
    (LinearMap.congr_fun (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) R q)
      (Finsupp.single τ 1))) α
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.zero_apply,
    FunLike.coe_zero, Pi.zero_apply] at hbb
  rw [TauCeti.OrderedSimplicialChain.boundary_single_one,
    TauCeti.OrderedSimplicialChain.boundaryCell_def, map_sum, sum_apply] at hbb
  simp only [map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hbb
  simpa [incidenceSign_def, incidenceSign_apply_face] using hbb

/-- Boundary-squared identity summed over all `(q + 1)`-cells of a finite complex. -/
theorem sum_incidenceSign_mul_eq_zero (K : AbstractSimplicialComplex ι) (R : Type v) [Ring R]
    {q : ℕ} [Fintype (K.RealizationCell (q + 1))] (τ : K.RealizationCell (q + 2))
    (α : K.RealizationCell q) :
    ∑ σ : K.RealizationCell (q + 1), K.incidenceSign R τ σ * K.incidenceSign R σ α = 0 := by
  classical
  have hsub : Finset.univ.image τ.face ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun i _ j _ hij ↦ τ.face_injective hij)]
    exact K.sum_incidenceSign_mul_face_eq_zero R τ α
  · intro σ _ hσ
    have hnot : ¬ σ.val.val ⊆ τ.val.val := by
      intro hs
      obtain ⟨i, rfl⟩ := (τ.exists_face_eq_iff_subset σ).mpr hs
      exact hσ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [K.incidenceSign_eq_zero_of_not_subset R τ σ hnot, zero_mul]

end CriticalAndIncidence

/-! ### 2. Alternating gradient paths and acyclicity finiteness -/

section GradientPaths

private lemma finite_list_length_le (X : Type*) [Finite X] :
    ∀ N : ℕ, Finite {l : List X // l.length ≤ N}
  | 0 => Finite.of_equiv Unit
      { toFun := fun _ ↦ ⟨[], Nat.zero_le 0⟩
        invFun := fun _ ↦ ()
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨l, hl⟩ ↦
          Subtype.ext (List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)).symm }
  | N + 1 =>
    let _ := finite_list_length_le X N
    Finite.of_surjective
      (Sum.elim (fun _ : Unit ↦ (⟨[], Nat.zero_le (N + 1)⟩ : {l : List X // l.length ≤ N + 1}))
        (fun p : X × {l : List X // l.length ≤ N} ↦
          ⟨p.1 :: p.2.val, Nat.succ_le_succ p.2.property⟩))
      (fun ⟨l, hl⟩ ↦ by
        cases l with
        | nil => exact ⟨.inl (), rfl⟩
        | cons x xs => exact ⟨.inr ⟨x, xs, Nat.le_of_succ_le_succ hl⟩, rfl⟩)

section DownUp

/-- Alternating down-up gradient path in `K` at dimension `q`: starting at `α`, each step pairs
`(γ, β) ∈ V.pairs` up to dimension `q + 1` and drops to a distinct face `δ ≠ γ` of `β`. -/
inductive DownUpPath {ι : Type u} (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) (α : K.RealizationCell q) :
    K.RealizationCell q → Type u
  | nil : DownUpPath K V q α α
  | cons {γ δ : K.RealizationCell q} (p : DownUpPath K V q α γ)
      (β : K.RealizationCell (q + 1))
      (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = β.val)
      (hface : δ.val.val ⊆ β.val.val) (hne : δ ≠ γ) : DownUpPath K V q α δ

namespace DownUpPath

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : K.DiscreteGradientField} {q : ℕ}

/-- Number of alternating up-down steps in a `DownUpPath`. -/
def length {α β : K.RealizationCell q} : K.DownUpPath V q α β → ℕ
  | .nil => 0
  | .cons p _ _ _ _ => p.length + 1

/-- Definitional unfolding of `DownUpPath.length`. -/
theorem length_def {α β : K.RealizationCell q} (p : K.DownUpPath V q α β) :
    p.length = match p with | .nil => 0 | .cons p' _ _ _ _ => p'.length + 1 := by
  cases p <;> rfl

/-- The length of the trivial `DownUpPath` is `0`. -/
@[simp]
theorem length_nil (α : K.RealizationCell q) :
    (DownUpPath.nil : K.DownUpPath V q α α).length = 0 := by
  rfl

/-- Appending a step increases `DownUpPath.length` by `1`. -/
@[simp]
theorem length_cons {α γ δ : K.RealizationCell q} (p : K.DownUpPath V q α γ)
    (β : K.RealizationCell (q + 1)) (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = β.val)
    (hface : δ.val.val ⊆ β.val.val) (hne : δ ≠ γ) :
    (p.cons β hpair hface hne).length = p.length + 1 := by
  rfl

/-- Multiplicative Forman weight of a `DownUpPath` with coefficients in `R`. -/
def weight [LinearOrder ι] (R : Type v) [Ring R] {α β : K.RealizationCell q} :
    K.DownUpPath V q α β → R
  | .nil => 1
  | .cons (γ := γ) (δ := δ) p β _ _ _ =>
      p.weight R * (- K.incidenceSign R β γ * K.incidenceSign R β δ)

/-- Definitional unfolding of `DownUpPath.weight`. -/
theorem weight_def [LinearOrder ι] (R : Type v) [Ring R] {α β : K.RealizationCell q}
    (p : K.DownUpPath V q α β) :
    p.weight R = match p with
      | .nil => 1
      | .cons (γ := γ) (δ := δ) p' β _ _ _ =>
          p'.weight R * (- K.incidenceSign R β γ * K.incidenceSign R β δ) := by
  cases p <;> rfl

/-- The trivial `DownUpPath` has weight `1`. -/
@[simp]
theorem weight_nil [LinearOrder ι] (R : Type v) [Ring R] (α : K.RealizationCell q) :
    (DownUpPath.nil : K.DownUpPath V q α α).weight R = 1 := by
  rfl

/-- Multiplicative step law for `DownUpPath.weight`. -/
@[simp]
theorem weight_cons [LinearOrder ι] (R : Type v) [Ring R] {α γ δ : K.RealizationCell q}
    (p : K.DownUpPath V q α γ) (β : K.RealizationCell (q + 1))
    (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = β.val)
    (hface : δ.val.val ⊆ β.val.val) (hne : δ ≠ γ) :
    (p.cons β hpair hface hne).weight R =
      p.weight R * (- K.incidenceSign R β γ * K.incidenceSign R β δ) := by
  rfl

private lemma not_pair_of_ne {γ δ : K.RealizationCell q} {β : K.RealizationCell (q + 1)}
    (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = β.val) (hne : δ ≠ γ) :
    ¬ ∃ u ∈ V.pairs, u.lower = δ.val ∧ u.upper = β.val := by
  rintro ⟨u, hu, hlow, hup⟩
  obtain ⟨u', hu', hlow', hup'⟩ := hpair
  have hu_eq : u = u' := V.isMatching.eq_of_upper_eq hu hu' (hup.trans hup'.symm)
  exact hne (RealizationCell.ext (by
    rw [← congrArg Subtype.val hlow, ← congrArg Subtype.val hlow', hu_eq]))

/-- Embed a `DownUpPath` into a directed walk in `K.hasseGradientDigraph V.pairs`. -/
def toArrowWalk {α β : K.RealizationCell q} :
    K.DownUpPath V q α β →
      TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom α.val β.val
  | .nil => .nil α.val
  | .cons (γ := γ) (δ := δ) p β hpair hface hne =>
      ((p.toArrowWalk).cons ⟨K.hasseGradientDigraph_adj.mpr (Or.inl hpair)⟩).cons
        ⟨K.hasseGradientDigraph_adj_down hface (by rw [β.property, δ.property])
            (not_pair_of_ne hpair hne)⟩

/-- Definitional unfolding of `DownUpPath.toArrowWalk` on the trivial path. -/
@[simp]
theorem toArrowWalk_nil (α : K.RealizationCell q) :
    (DownUpPath.nil : K.DownUpPath V q α α).toArrowWalk = TauCeti.ArrowWalk.nil α.val := by
  rfl

/-- Definitional unfolding of `DownUpPath.toArrowWalk` on a step. -/
theorem toArrowWalk_cons {α γ δ : K.RealizationCell q} (p : K.DownUpPath V q α γ)
    (β : K.RealizationCell (q + 1)) (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = β.val)
    (hface : δ.val.val ⊆ β.val.val) (hne : δ ≠ γ)
    (hnot : ¬ ∃ u ∈ V.pairs, u.lower = δ.val ∧ u.upper = β.val) :
    (p.cons β hpair hface hne).toArrowWalk =
      ((p.toArrowWalk).cons ⟨K.hasseGradientDigraph_adj.mpr (Or.inl hpair)⟩).cons
        ⟨K.hasseGradientDigraph_adj_down hface (by rw [β.property, δ.property]) hnot⟩ := by
  rfl

/-- Definitional match unfolding of `DownUpPath.toArrowWalk`. -/
theorem toArrowWalk_def {α β : K.RealizationCell q} (p : K.DownUpPath V q α β) :
    p.toArrowWalk = match p with
      | .nil => .nil α.val
      | .cons (γ := γ) (δ := δ) p' β hpair hface hne =>
          ((p'.toArrowWalk).cons ⟨K.hasseGradientDigraph_adj.mpr (Or.inl hpair)⟩).cons
            ⟨K.hasseGradientDigraph_adj_down hface (by rw [β.property, δ.property])
              (by
                rintro ⟨u, hu, hlow, hup⟩
                obtain ⟨u', hu', hlow', hup'⟩ := hpair
                have hu_eq := V.isMatching.eq_of_upper_eq hu hu' (hup.trans hup'.symm)
                exact hne (RealizationCell.ext (by
                  rw [← congrArg Subtype.val hlow, ← congrArg Subtype.val hlow', hu_eq])))⟩ := by
  cases p <;> rfl

/-- The directed walk underlying a `DownUpPath` is always a simple path. -/
theorem isPath_toArrowWalk {α β : K.RealizationCell q} (p : K.DownUpPath V q α β) :
    p.toArrowWalk.IsPath :=
  V.isAcyclic.isPath_arrowWalk p.toArrowWalk

private lemma vertices_toArrowWalk_cons {α γ δ : K.RealizationCell q}
    (p : K.DownUpPath V q α γ) (β : K.RealizationCell (q + 1))
    (hpair : ∃ u ∈ V.pairs, u.lower = γ.val ∧ u.upper = β.val)
    (hface : δ.val.val ⊆ β.val.val) (hne : δ ≠ γ) :
    (p.cons β hpair hface hne).toArrowWalk.vertices =
      p.toArrowWalk.vertices ++ [β.val, δ.val] := by
  rw [toArrowWalk_cons (hnot := not_pair_of_ne hpair hne)]
  simp [List.concat_eq_append, List.append_assoc]

private lemma length_vertices_toArrowWalk {α β : K.RealizationCell q}
    (p : K.DownUpPath V q α β) :
    p.toArrowWalk.vertices.length = 2 * p.length + 1 := by
  induction p with
  | nil => simp
  | cons p β hpair hface hne ih =>
    rw [vertices_toArrowWalk_cons, List.length_append, ih, length_cons]
    simp; omega

private def qCells {α β : K.RealizationCell q} :
    K.DownUpPath V q α β → List (K.RealizationCell q)
  | .nil => [α]
  | .cons (δ := δ) p _ _ _ _ => p.qCells ++ [δ]

private lemma length_qCells {α β : K.RealizationCell q} (p : K.DownUpPath V q α β) :
    p.qCells.length = p.length + 1 := by
  induction p with
  | nil => simp [qCells]
  | cons p _ _ _ _ ih => simp [qCells, ih]

private lemma qCells_sublist_vertices {α β : K.RealizationCell q} (p : K.DownUpPath V q α β) :
    List.Sublist (p.qCells.map Subtype.val) p.toArrowWalk.vertices := by
  induction p with
  | nil => simp [qCells]
  | cons p γ hpair hface hne ih =>
    rw [qCells, List.map_append, vertices_toArrowWalk_cons]
    exact ih.append (by simp [List.Sublist.cons])

private lemma nodup_qCells {α β : K.RealizationCell q} (p : K.DownUpPath V q α β) :
    p.qCells.Nodup := by
  have hnodup : p.toArrowWalk.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p.toArrowWalk).mp p.isPath_toArrowWalk
  exact List.Nodup.of_map Subtype.val (hnodup.sublist p.qCells_sublist_vertices)

/-- On a finite simplicial complex, every `DownUpPath` at dimension `q` has length strictly less
than the number of `q`-cells. -/
theorem length_lt_card [Finite (TauCeti.SetLike.Face K)] {α β : K.RealizationCell q}
    (p : K.DownUpPath V q α β) : p.length < Nat.card (K.RealizationCell q) := by
  let _ := Fintype.ofFinite (K.RealizationCell q)
  rw [Nat.card_eq_fintype_card, Nat.lt_iff_add_one_le, ← length_qCells p]
  exact p.nodup_qCells.length_le_card

/-- On a finite simplicial complex, `2 * p.length + 1 ≤ Nat.card (TauCeti.SetLike.Face K)`. -/
theorem two_mul_length_add_one_le_card [Finite (TauCeti.SetLike.Face K)]
    {α β : K.RealizationCell q} (p : K.DownUpPath V q α β) :
    2 * p.length + 1 ≤ Nat.card (TauCeti.SetLike.Face K) := by
  let _ := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [Nat.card_eq_fintype_card, ← p.length_vertices_toArrowWalk]
  exact ((TauCeti.ArrowWalk.isPath_def p.toArrowWalk).mp p.isPath_toArrowWalk).length_le_card

private lemma heq_of_vertices_eq {α : K.RealizationCell q} :
    ∀ {β₁ β₂ : K.RealizationCell q} (p₁ : K.DownUpPath V q α β₁)
      (p₂ : K.DownUpPath V q α β₂),
      p₁.toArrowWalk.vertices = p₂.toArrowWalk.vertices → HEq p₁ p₂
  | _, _, .nil, .nil, _ => HEq.rfl
  | _, _, .nil, .cons p₂ β₂ _ _ _, h => by
    have hl := congrArg List.length h
    rw [toArrowWalk_nil, vertices_toArrowWalk_cons, List.length_append] at hl
    simp at hl
  | _, _, .cons p₁ β₁ _ _ _, .nil, h => by
    have hl := congrArg List.length h
    rw [vertices_toArrowWalk_cons, toArrowWalk_nil, List.length_append] at hl
    simp at hl
  | _, _, .cons (γ := γ₁) (δ := δ₁) p₁ β₁ hp₁ hf₁ hn₁,
      .cons (γ := γ₂) (δ := δ₂) p₂ β₂ hp₂ hf₂ hn₂, h => by
    rw [vertices_toArrowWalk_cons, vertices_toArrowWalk_cons] at h
    have hlen : ([β₁.val, δ₁.val] : List (TauCeti.SetLike.Face K)).length =
        [β₂.val, δ₂.val].length := rfl
    obtain ⟨hv, htail⟩ := List.append_inj' h hlen
    simp only [List.cons.injEq, and_true] at htail
    obtain ⟨hβval, hδval⟩ := htail
    have hβ : β₁ = β₂ := RealizationCell.ext (congrArg Subtype.val hβval)
    have hδ : δ₁ = δ₂ := RealizationCell.ext (congrArg Subtype.val hδval)
    have hlast₁ : p₁.toArrowWalk.vertices.getLast? = some γ₁.val :=
      p₁.toArrowWalk.vertices_getLast?
    have hlast₂ : p₂.toArrowWalk.vertices.getLast? = some γ₂.val :=
      p₂.toArrowWalk.vertices_getLast?
    rw [hv, hlast₂, Option.some.injEq] at hlast₁
    have hγ : γ₁ = γ₂ := RealizationCell.ext (congrArg Subtype.val hlast₁.symm)
    subst hβ hδ hγ
    have hp := heq_of_vertices_eq p₁ p₂ hv
    obtain rfl := eq_of_heq hp
    exact HEq.rfl

/-- `DownUpPath.toArrowWalk` is injective. -/
theorem toArrowWalk_injective {α β : K.RealizationCell q} :
    Function.Injective (toArrowWalk : K.DownUpPath V q α β → _) := fun p₁ p₂ h ↦
  eq_of_heq (heq_of_vertices_eq p₁ p₂ (congrArg TauCeti.ArrowWalk.vertices h))

/-- On a finite simplicial complex, there are only finitely many `DownUpPath`s between any two
`q`-cells. -/
instance instFinite [Finite (TauCeti.SetLike.Face K)] (α β : K.RealizationCell q) :
    Finite (K.DownUpPath V q α β) := by
  let _ := finite_list_length_le (TauCeti.SetLike.Face K) (Nat.card (TauCeti.SetLike.Face K))
  refine Finite.of_injective (fun p : K.DownUpPath V q α β ↦
    (⟨p.toArrowWalk.vertices, by
      rw [p.length_vertices_toArrowWalk]; exact p.two_mul_length_add_one_le_card⟩ :
      {l : List (TauCeti.SetLike.Face K) // l.length ≤ Nat.card (TauCeti.SetLike.Face K)}))
    fun p₁ p₂ h ↦ eq_of_heq (heq_of_vertices_eq p₁ p₂ (congrArg Subtype.val h))

end DownUpPath

end DownUp

section UpDown

/-- Alternating up-down gradient path in `K` at dimension `q + 1`: starting at `σ`, each step
drops along an unpaired downward arc `τ ≻ α` and follows a paired upward arc `(α, υ) ∈ V.pairs`.
-/
inductive UpDownPath {ι : Type u} (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) (σ : K.RealizationCell (q + 1)) :
    K.RealizationCell (q + 1) → Type u
  | nil : UpDownPath K V q σ σ
  | cons {τ υ : K.RealizationCell (q + 1)} (p : UpDownPath K V q σ τ)
      (α : K.RealizationCell q) (hface : α.val.val ⊆ τ.val.val)
      (hunpaired : ¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)
      (hpair : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) :
      UpDownPath K V q σ υ

namespace UpDownPath

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : K.DiscreteGradientField} {q : ℕ}

/-- Number of alternating down-up steps in an `UpDownPath`. -/
def length {σ τ : K.RealizationCell (q + 1)} : K.UpDownPath V q σ τ → ℕ
  | .nil => 0
  | .cons p _ _ _ _ => p.length + 1

/-- Definitional unfolding of `UpDownPath.length`. -/
theorem length_def {σ τ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ) :
    p.length = match p with | .nil => 0 | .cons p' _ _ _ _ => p'.length + 1 := by
  cases p <;> rfl

/-- The length of the trivial `UpDownPath` is `0`. -/
@[simp]
theorem length_nil (σ : K.RealizationCell (q + 1)) :
    (UpDownPath.nil : K.UpDownPath V q σ σ).length = 0 := by
  rfl

/-- Appending a step increases `UpDownPath.length` by `1`. -/
@[simp]
theorem length_cons {σ τ υ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ)
    (α : K.RealizationCell q) (hface : α.val.val ⊆ τ.val.val)
    (hunpaired : ¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)
    (hpair : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) :
    (p.cons α hface hunpaired hpair).length = p.length + 1 := by
  rfl

/-- Multiplicative Forman weight of an `UpDownPath` with coefficients in `R`. -/
def weight [LinearOrder ι] (R : Type v) [Ring R] {σ τ : K.RealizationCell (q + 1)} :
    K.UpDownPath V q σ τ → R
  | .nil => 1
  | .cons (τ := τ) (υ := υ) p α _ _ _ =>
      p.weight R * (- K.incidenceSign R τ α * K.incidenceSign R υ α)

/-- Definitional unfolding of `UpDownPath.weight`. -/
theorem weight_def [LinearOrder ι] (R : Type v) [Ring R] {σ τ : K.RealizationCell (q + 1)}
    (p : K.UpDownPath V q σ τ) :
    p.weight R = match p with
      | .nil => 1
      | .cons (τ := τ) (υ := υ) p' α _ _ _ =>
          p'.weight R * (- K.incidenceSign R τ α * K.incidenceSign R υ α) := by
  cases p <;> rfl

/-- The trivial `UpDownPath` has weight `1`. -/
@[simp]
theorem weight_nil [LinearOrder ι] (R : Type v) [Ring R] (σ : K.RealizationCell (q + 1)) :
    (UpDownPath.nil : K.UpDownPath V q σ σ).weight R = 1 := by
  rfl

/-- Multiplicative step law for `UpDownPath.weight`. -/
@[simp]
theorem weight_cons [LinearOrder ι] (R : Type v) [Ring R] {σ τ υ : K.RealizationCell (q + 1)}
    (p : K.UpDownPath V q σ τ) (α : K.RealizationCell q) (hface : α.val.val ⊆ τ.val.val)
    (hunpaired : ¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)
    (hpair : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) :
    (p.cons α hface hunpaired hpair).weight R =
      p.weight R * (- K.incidenceSign R τ α * K.incidenceSign R υ α) := by
  rfl

/-- Embed an `UpDownPath` into a directed walk in `K.hasseGradientDigraph V.pairs`. -/
def toArrowWalk {σ τ : K.RealizationCell (q + 1)} :
    K.UpDownPath V q σ τ →
      TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom σ.val τ.val
  | .nil => .nil σ.val
  | .cons (τ := τ) p α hface hunpaired hpair =>
      ((p.toArrowWalk).cons
        ⟨K.hasseGradientDigraph_adj_down hface (by rw [τ.property, α.property]) hunpaired⟩).cons
        ⟨K.hasseGradientDigraph_adj.mpr (Or.inl hpair)⟩

/-- Definitional unfolding of `UpDownPath.toArrowWalk` on the trivial path. -/
@[simp]
theorem toArrowWalk_nil (σ : K.RealizationCell (q + 1)) :
    (UpDownPath.nil : K.UpDownPath V q σ σ).toArrowWalk = TauCeti.ArrowWalk.nil σ.val := by
  rfl

/-- Definitional unfolding of `UpDownPath.toArrowWalk` on a step. -/
theorem toArrowWalk_cons {σ τ υ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ)
    (α : K.RealizationCell q) (hface : α.val.val ⊆ τ.val.val)
    (hunpaired : ¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)
    (hpair : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) :
    (p.cons α hface hunpaired hpair).toArrowWalk =
      ((p.toArrowWalk).cons
        ⟨K.hasseGradientDigraph_adj_down hface (by rw [τ.property, α.property]) hunpaired⟩).cons
        ⟨K.hasseGradientDigraph_adj.mpr (Or.inl hpair)⟩ := by
  rfl

/-- Definitional match unfolding of `UpDownPath.toArrowWalk`. -/
theorem toArrowWalk_def {σ τ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ) :
    p.toArrowWalk = match p with
      | .nil => .nil σ.val
      | .cons (τ := τ) p' α hface hunpaired hpair =>
          ((p'.toArrowWalk).cons
            ⟨K.hasseGradientDigraph_adj_down hface (by rw [τ.property, α.property]) hunpaired⟩).cons
            ⟨K.hasseGradientDigraph_adj.mpr (Or.inl hpair)⟩ := by
  cases p <;> rfl

/-- The directed walk underlying an `UpDownPath` is always a simple path. -/
theorem isPath_toArrowWalk {σ τ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ) :
    p.toArrowWalk.IsPath :=
  V.isAcyclic.isPath_arrowWalk p.toArrowWalk

private lemma vertices_toArrowWalk_cons {σ τ υ : K.RealizationCell (q + 1)}
    (p : K.UpDownPath V q σ τ) (α : K.RealizationCell q) (hface : α.val.val ⊆ τ.val.val)
    (hunpaired : ¬ ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = τ.val)
    (hpair : ∃ u ∈ V.pairs, u.lower = α.val ∧ u.upper = υ.val) :
    (p.cons α hface hunpaired hpair).toArrowWalk.vertices =
      p.toArrowWalk.vertices ++ [α.val, υ.val] := by
  rw [toArrowWalk_cons]
  simp [List.concat_eq_append, List.append_assoc]

private lemma length_vertices_toArrowWalk {σ τ : K.RealizationCell (q + 1)}
    (p : K.UpDownPath V q σ τ) :
    p.toArrowWalk.vertices.length = 2 * p.length + 1 := by
  induction p with
  | nil => simp
  | cons p α hface hunpaired hpair ih =>
    rw [vertices_toArrowWalk_cons, List.length_append, ih, length_cons]
    simp; omega

private def q1Cells {σ τ : K.RealizationCell (q + 1)} :
    K.UpDownPath V q σ τ → List (K.RealizationCell (q + 1))
  | .nil => [σ]
  | .cons (υ := υ) p _ _ _ _ => p.q1Cells ++ [υ]

private lemma length_q1Cells {σ τ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ) :
    p.q1Cells.length = p.length + 1 := by
  induction p with
  | nil => simp [q1Cells]
  | cons p _ _ _ _ ih => simp [q1Cells, ih]

private lemma q1Cells_sublist_vertices {σ τ : K.RealizationCell (q + 1)}
    (p : K.UpDownPath V q σ τ) :
    List.Sublist (p.q1Cells.map Subtype.val) p.toArrowWalk.vertices := by
  induction p with
  | nil => simp [q1Cells]
  | cons p α hface hunpaired hpair ih =>
    rw [q1Cells, List.map_append, vertices_toArrowWalk_cons]
    exact ih.append (by simp [List.Sublist.cons])

private lemma nodup_q1Cells {σ τ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ) :
    p.q1Cells.Nodup := by
  have hnodup : p.toArrowWalk.vertices.Nodup :=
    (TauCeti.ArrowWalk.isPath_def p.toArrowWalk).mp p.isPath_toArrowWalk
  exact List.Nodup.of_map Subtype.val (hnodup.sublist p.q1Cells_sublist_vertices)

/-- On a finite simplicial complex, every `UpDownPath` at dimension `q + 1` has length strictly
less than the number of `(q + 1)`-cells. -/
theorem length_lt_card [Finite (TauCeti.SetLike.Face K)] {σ τ : K.RealizationCell (q + 1)}
    (p : K.UpDownPath V q σ τ) : p.length < Nat.card (K.RealizationCell (q + 1)) := by
  let _ := Fintype.ofFinite (K.RealizationCell (q + 1))
  rw [Nat.card_eq_fintype_card, Nat.lt_iff_add_one_le, ← length_q1Cells p]
  exact p.nodup_q1Cells.length_le_card

/-- On a finite simplicial complex, `2 * p.length + 1 ≤ Nat.card (TauCeti.SetLike.Face K)`. -/
theorem two_mul_length_add_one_le_card [Finite (TauCeti.SetLike.Face K)]
    {σ τ : K.RealizationCell (q + 1)} (p : K.UpDownPath V q σ τ) :
    2 * p.length + 1 ≤ Nat.card (TauCeti.SetLike.Face K) := by
  let _ := Fintype.ofFinite (TauCeti.SetLike.Face K)
  rw [Nat.card_eq_fintype_card, ← p.length_vertices_toArrowWalk]
  exact ((TauCeti.ArrowWalk.isPath_def p.toArrowWalk).mp p.isPath_toArrowWalk).length_le_card

private lemma heq_of_vertices_eq {σ : K.RealizationCell (q + 1)} :
    ∀ {τ₁ τ₂ : K.RealizationCell (q + 1)} (p₁ : K.UpDownPath V q σ τ₁)
      (p₂ : K.UpDownPath V q σ τ₂),
      p₁.toArrowWalk.vertices = p₂.toArrowWalk.vertices → HEq p₁ p₂
  | _, _, .nil, .nil, _ => HEq.rfl
  | _, _, .nil, .cons p₂ α₂ _ _ _, h => by
    have hl := congrArg List.length h
    rw [toArrowWalk_nil, vertices_toArrowWalk_cons, List.length_append] at hl
    simp at hl
  | _, _, .cons p₁ α₁ _ _ _, .nil, h => by
    have hl := congrArg List.length h
    rw [vertices_toArrowWalk_cons, toArrowWalk_nil, List.length_append] at hl
    simp at hl
  | _, _, .cons (τ := τ₁) (υ := υ₁) p₁ α₁ hf₁ hu₁ hp₁,
      .cons (τ := τ₂) (υ := υ₂) p₂ α₂ hf₂ hu₂ hp₂, h => by
    rw [vertices_toArrowWalk_cons, vertices_toArrowWalk_cons] at h
    have hlen : ([α₁.val, υ₁.val] : List (TauCeti.SetLike.Face K)).length =
        [α₂.val, υ₂.val].length := rfl
    obtain ⟨hv, htail⟩ := List.append_inj' h hlen
    simp only [List.cons.injEq, and_true] at htail
    obtain ⟨hαval, hυval⟩ := htail
    have hα : α₁ = α₂ := RealizationCell.ext (congrArg Subtype.val hαval)
    have hυ : υ₁ = υ₂ := RealizationCell.ext (congrArg Subtype.val hυval)
    have hlast₁ : p₁.toArrowWalk.vertices.getLast? = some τ₁.val :=
      p₁.toArrowWalk.vertices_getLast?
    have hlast₂ : p₂.toArrowWalk.vertices.getLast? = some τ₂.val :=
      p₂.toArrowWalk.vertices_getLast?
    rw [hv, hlast₂, Option.some.injEq] at hlast₁
    have hτ : τ₁ = τ₂ := RealizationCell.ext (congrArg Subtype.val hlast₁.symm)
    subst hα hυ hτ
    have hp := heq_of_vertices_eq p₁ p₂ hv
    obtain rfl := eq_of_heq hp
    exact HEq.rfl

/-- `UpDownPath.toArrowWalk` is injective. -/
theorem toArrowWalk_injective {σ τ : K.RealizationCell (q + 1)} :
    Function.Injective (toArrowWalk : K.UpDownPath V q σ τ → _) := fun p₁ p₂ h ↦
  eq_of_heq (heq_of_vertices_eq p₁ p₂ (congrArg TauCeti.ArrowWalk.vertices h))

/-- On a finite simplicial complex, there are only finitely many `UpDownPath`s between any two
`(q + 1)`-cells. -/
instance instFinite [Finite (TauCeti.SetLike.Face K)] (σ τ : K.RealizationCell (q + 1)) :
    Finite (K.UpDownPath V q σ τ) := by
  let _ := finite_list_length_le (TauCeti.SetLike.Face K) (Nat.card (TauCeti.SetLike.Face K))
  refine Finite.of_injective (fun p : K.UpDownPath V q σ τ ↦
    (⟨p.toArrowWalk.vertices, by
      rw [p.length_vertices_toArrowWalk]; exact p.two_mul_length_add_one_le_card⟩ :
      {l : List (TauCeti.SetLike.Face K) // l.length ≤ Nat.card (TauCeti.SetLike.Face K)}))
    fun p₁ p₂ h ↦ eq_of_heq (heq_of_vertices_eq p₁ p₂ (congrArg Subtype.val h))

end UpDownPath

end UpDown

section MorseBoundaryPath

/-- A discrete Morse boundary path from a `(q + 1)`-cell `σ` to a `q`-cell `α`: an initial
codimension-one face `startFace ⊆ σ` followed by an alternating gradient path
`DownUpPath K V q startFace α`. -/
@[ext]
structure MorseBoundaryPath {ι : Type u} (K : AbstractSimplicialComplex ι)
    (V : K.DiscreteGradientField) (q : ℕ) (σ : K.RealizationCell (q + 1))
    (α : K.RealizationCell q) : Type u where
  /-- The initial codimension-one face of `σ`. -/
  startFace : K.RealizationCell q
  /-- Inclusion of `startFace` inside `σ`. -/
  subset : startFace.val.val ⊆ σ.val.val
  /-- The alternating gradient path from `startFace` to `α`. -/
  path : K.DownUpPath V q startFace α

namespace MorseBoundaryPath

variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : K.DiscreteGradientField} {q : ℕ}

/-- Total step count of a `MorseBoundaryPath` (one initial drop plus `path.length` steps). -/
def length {σ : K.RealizationCell (q + 1)} {α : K.RealizationCell q}
    (m : K.MorseBoundaryPath V q σ α) : ℕ :=
  m.path.length + 1

/-- Definitional unfolding of `MorseBoundaryPath.length`. -/
theorem length_def {σ : K.RealizationCell (q + 1)} {α : K.RealizationCell q}
    (m : K.MorseBoundaryPath V q σ α) : m.length = m.path.length + 1 := by
  rfl

/-- Forman weight of a `MorseBoundaryPath` with coefficients in `R`. -/
def weight [LinearOrder ι] (R : Type v) [Ring R] {σ : K.RealizationCell (q + 1)}
    {α : K.RealizationCell q} (m : K.MorseBoundaryPath V q σ α) : R :=
  K.incidenceSign R σ m.startFace * m.path.weight R

/-- Definitional unfolding of `MorseBoundaryPath.weight`. -/
theorem weight_def [LinearOrder ι] (R : Type v) [Ring R] {σ : K.RealizationCell (q + 1)}
    {α : K.RealizationCell q} (m : K.MorseBoundaryPath V q σ α) :
    m.weight R = K.incidenceSign R σ m.startFace * m.path.weight R := by
  rfl

/-- When the initial face `m.startFace` is not paired with `σ` (in particular whenever `σ` is
critical), `m` embeds as a directed walk in `K.hasseGradientDigraph V.pairs`. -/
def toArrowWalk {σ : K.RealizationCell (q + 1)} {α : K.RealizationCell q}
    (m : K.MorseBoundaryPath V q σ α)
    (hunpaired : ¬ ∃ u ∈ V.pairs, u.lower = m.startFace.val ∧ u.upper = σ.val) :
    TauCeti.ArrowWalk (K.hasseGradientDigraph V.pairs).AdjHom σ.val α.val :=
  ((TauCeti.ArrowWalk.nil σ.val).cons
    ⟨K.hasseGradientDigraph_adj_down m.subset
        (by rw [σ.property, m.startFace.property]) hunpaired⟩).comp
    m.path.toArrowWalk

/-- Every directed walk induced by a `MorseBoundaryPath` is a simple path. -/
theorem isPath_toArrowWalk {σ : K.RealizationCell (q + 1)} {α : K.RealizationCell q}
    (m : K.MorseBoundaryPath V q σ α)
    (hunpaired : ¬ ∃ u ∈ V.pairs, u.lower = m.startFace.val ∧ u.upper = σ.val) :
    (m.toArrowWalk hunpaired).IsPath :=
  V.isAcyclic.isPath_arrowWalk (m.toArrowWalk hunpaired)

/-- On a finite complex, `m.length ≤ Nat.card (K.RealizationCell q)`. -/
theorem length_le_card [Finite (TauCeti.SetLike.Face K)] {σ : K.RealizationCell (q + 1)}
    {α : K.RealizationCell q} (m : K.MorseBoundaryPath V q σ α) :
    m.length ≤ Nat.card (K.RealizationCell q) :=
  m.path.length_lt_card

/-- On a finite complex, there are finitely many `MorseBoundaryPath`s from `σ` to `α`. -/
instance instFinite [Finite (TauCeti.SetLike.Face K)] (σ : K.RealizationCell (q + 1))
    (α : K.RealizationCell q) : Finite (K.MorseBoundaryPath V q σ α) :=
  Finite.of_injective (fun m : K.MorseBoundaryPath V q σ α ↦
    (⟨m.startFace, m.path⟩ : Σ γ : K.RealizationCell q, K.DownUpPath V q γ α))
    fun m₁ m₂ h ↦ by
      cases m₁; cases m₂
      simp only [Sigma.mk.injEq] at h
      obtain ⟨rfl, hp⟩ := h
      obtain rfl := eq_of_heq hp
      rfl

end MorseBoundaryPath

end MorseBoundaryPath

end GradientPaths

end AbstractSimplicialComplex
