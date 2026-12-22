module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Trajectory
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Forman Single-Pair and Hersh Simultaneous Cancellation of Critical Simplices

Reversal of gradient discrete vector fields along codimension-one step `V`-trajectories, Forman
single-pair cancellation, critical-cell/step-trajectory bijections, and Hersh simultaneous
cancellation.

## References

* Anupam Mondal, Sajal Mukherjee, Pritam Chandra Pramanik, *Cancellation of a critical pair in
  discrete Morse theory and its effect on (co)boundary operators*, arXiv:2502.06520 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section
open TauCeti.SetLike (Face)
universe u v w
namespace AbstractSimplicialComplex
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}
private theorem card_eq_of_cell_eq {q₀ q₁ : ℕ} {c : K.RealizationCell q₀} {d : K.RealizationCell q₁}
    (h : c.val = d.val) : q₀ = q₁ :=
        Nat.succ.inj ((c.property.symm.trans (congrArg (·.val.card) h)).trans d.property)
namespace Trajectory
/-- Ordered list of unpaired downward steps `(α_i, β_i)` along a trajectory plus `(τ, β_r)`. -/
def unpairedListAux {q} {β₀ β₁ : K.RealizationCell q} :
    K.Trajectory V β₀ β₁ → Face K → List K.FacePair
  | .nil, τ => [(τ, β₀.val)] | .cons (β₀ := b₀) α _ _ _ _ r, τ => (α, b₀.val) :: r.unpairedListAux τ

/-- Prefix trajectory from `β₀` to `T.upperCells[s]` for `s ≤ T.length`. -/
def prefixAt {q} : ∀ {β₀ β₁ : K.RealizationCell q} (T : K.Trajectory V β₀ β₁) (s : ℕ)
    (_ : s ≤ T.length), K.Trajectory V β₀ (T.upperCells[s]'(by simp; omega))
  | _, _, .nil, 0, _ | _, _, .cons .., 0, _ => .nil
  | _, _, .nil, s + 1, hs => absurd hs (Nat.not_succ_le_zero s)
  | _, _, .cons α hs hc hu hp r, _ + 1, h => .cons α hs hc hu hp (r.prefixAt _ (Nat.pred_le_pred h))

/-- Suffix trajectory from `T.upperCells[s]` to `β₁` for `s ≤ T.length`. -/
def suffixAt {q} : ∀ {β₀ β₁ : K.RealizationCell q} (T : K.Trajectory V β₀ β₁) (s : ℕ)
    (_ : s ≤ T.length), K.Trajectory V (T.upperCells[s]'(by simp; omega)) β₁
  | _, _, .nil, 0, _ => .nil | _, _, .nil, s + 1, hs => absurd hs (Nat.not_succ_le_zero s)
  | _, _, T@(.cons ..), 0, _ => T
  | _, _, .cons _ _ _ _ _ r, _ + 1, h => r.suffixAt _ (Nat.le_of_succ_le_succ h)

private theorem len_prefixAt {q} {b₀ b₁ : K.RealizationCell q} : ∀ (T : K.Trajectory V b₀ b₁)
    (s) (hs : s ≤ T.length), (T.prefixAt s hs).length = s
  | .nil, 0, _ | .cons .., 0, _ => rfl | .nil, _ + 1, hs => absurd hs (Nat.not_succ_le_zero _)
  | .cons _ _ _ _ _ r, _ + 1, h => congrArg (· + 1) (len_prefixAt r _ (Nat.le_of_succ_le_succ h))

private theorem pre_app_suf {q} {b₀ b₁ : K.RealizationCell q} : ∀ (T : K.Trajectory V b₀ b₁)
    (s) (hs : s ≤ T.length), (T.prefixAt s hs).append (T.suffixAt s hs) = T
  | .nil, 0, _ | .cons .., 0, _ => rfl | .nil, _ + 1, hs => absurd hs (Nat.not_succ_le_zero _)
  | .cons α hs hc hu hp r, _ + 1, h =>
    congrArg (cons α hs hc hu hp) (pre_app_suf r _ (Nat.le_of_succ_le_succ h))

private theorem exists_seg {q} {b₀ b₁ : K.RealizationCell q} : ∀ (T : K.Trajectory V b₀ b₁)
    {a b : ℕ} (_ : b ≤ T.length) (_ : a ≤ b), Nonempty
      (K.Trajectory V (T.upperCells[a]'(by simp; omega)) (T.upperCells[b]'(by simp; omega)))
  | .nil, 0, 0, _, _ | .cons .., 0, 0, _, _ => ⟨.nil⟩
  | .nil, _, _ + 1, hb, _ => absurd hb (by simp) | _, _ + 1, 0, _, h => by cases h
  | .cons α hs hc hu hp r, 0, b + 1, hb, _ =>
    ⟨.cons α hs hc hu hp (r.prefixAt b (Nat.le_of_succ_le_succ hb))⟩
  | .cons _ _ _ _ _ r, _ + 1, _ + 1, hb, h =>
    exists_seg r (Nat.le_of_succ_le_succ hb) (Nat.le_of_succ_le_succ h)

private theorem stepPairs_append {q} {b₀ b₁ b₂ : K.RealizationCell q} (T₁ : K.Trajectory V b₀ b₁)
    (T₂ : K.Trajectory V b₁ b₂) : (T₁.append T₂).stepPairs = T₁.stepPairs ++ T₂.stepPairs := by
  induction T₁ with
  | nil => rfl | cons _ _ _ _ _ _ ih => rw [cons_append]; exact congrArg (_ :: ·) (ih T₂)

/-- Transport a `q`-dimensional trajectory across vector fields agreeing on `q`-faces. -/
def mapOfEq {V₁ V₂ : Set K.FacePair} {q : ℕ}
    (heq : ∀ p : K.FacePair, p.1.val.card = q → (p ∈ V₁ ↔ p ∈ V₂))
    {β₀ β₁ : K.RealizationCell q} : K.Trajectory V₁ β₀ β₁ → K.Trajectory V₂ β₀ β₁
  | .nil => .nil
  | .cons (β₀ := c₀) α hs hc hu hp r => have h : α.val.card = q := by have := c₀.property; omega
    .cons α hs hc ((heq _ h).not.mp hu) ((heq _ h).mp hp) (r.mapOfEq heq)

/-- `Trajectory.mapOfEq` preserves ordered step pairs. -/
@[simp] theorem stepPairs_mapOfEq {V₁ V₂ : Set K.FacePair} {q : ℕ}
    (heq : ∀ p : K.FacePair, p.1.val.card = q → (p ∈ V₁ ↔ p ∈ V₂)) {β₀ β₁ : K.RealizationCell q}
    (Q : K.Trajectory V₁ β₀ β₁) : (Q.mapOfEq heq).stepPairs = Q.stepPairs := by
  induction Q with | nil => rfl | cons _ _ _ _ _ _ ih => exact congrArg (_ :: ·) ih
end Trajectory
namespace StepTrajectory
variable {k : ℕ} {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k}
private theorem st_len_lo (P : K.StepTrajectory V σ₀ τ₀) : P.lowerFaces.length = P.length + 1 := by
  change (P.init.lowerFaces ++ [τ₀.val]).length = P.init.length + 1; simp

private theorem st_lo_app {b₀ b₁ : K.RealizationCell (k + 1)} (T : K.Trajectory V b₀ b₁)
    (S : K.StepTrajectory V b₁ τ₀) : (T.appendStep S).lowerFaces = T.lowerFaces ++ S.lowerFaces :=
  (congrArg (· ++ [τ₀.val]) (T.lowerFaces_append S.init)).trans (List.append_assoc _ _ _)

/-- Set of `V`-pairs `(α_i, β_{i + 1})` traversed along `P₀.init`. -/
def pairedSet (P₀ : K.StepTrajectory V σ₀ τ₀) : Set K.FacePair := {p | p ∈ P₀.init.stepPairs}

/-- Ordered list of `r + 1` unpaired downward steps along `P₀`, ending with `(τ₀, lastUpper)`. -/
def unpairedList (P₀ : K.StepTrajectory V σ₀ τ₀) : List K.FacePair := P₀.init.unpairedListAux τ₀.val

/-- Set of the `r + 1` unpaired downward face pairs along `P₀`. -/
def unpairedSet (P₀ : K.StepTrajectory V σ₀ τ₀) : Set K.FacePair := {p | p ∈ P₀.unpairedList}

/-- Set of all `(k + 1)`- and `k`-faces visited along `P₀`. -/
def allFacesSet (P₀ : K.StepTrajectory V σ₀ τ₀) : Set (Face K) :=
  {γ | ∃ β ∈ P₀.upperCells, β.val = γ} ∪ {γ | γ ∈ P₀.lowerFaces}

/-- The `s`-th `(k + 1)`-dimensional upper cell along `P₀`. -/
def upperGet (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) :
    K.RealizationCell (k + 1) :=
  P₀.init.upperCells[s.val]'(by rw [Trajectory.length_upperCells]; exact s.isLt)

/-- The `s`-th `k`-dimensional lower cell along `P₀`. -/
def lowerGet (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) : K.RealizationCell k :=
  have hb : s.val < (P₀.init.lowerFaces ++ [τ₀.val]).length := by
    rw [List.length_append, Trajectory.length_lowerFaces, List.length_singleton]; exact s.isLt
  let rec lfc {b₀ b₁ : K.RealizationCell (k + 1)} : ∀ (T : K.Trajectory V b₀ b₁) {α},
      α ∈ T.lowerFaces → α.val.card = k + 1
    | .nil, _, h => by cases h | .cons (β₀ := c₀) _ _ hc _ _ r, _, h =>
      (List.mem_cons.mp h).elim (· ▸ Nat.succ.inj (hc.symm.trans c₀.property)) (lfc r)
  ⟨(P₀.init.lowerFaces ++ [τ₀.val])[s.val]'hb, (List.mem_append.mp (List.getElem_mem hb)).elim
    (lfc P₀.init) fun h ↦ (List.mem_singleton.mp h).symm ▸ τ₀.property⟩

/-- The initial upper cell of `P₀` is `σ₀`. -/
@[simp] theorem upperGet_zero (P₀ : K.StepTrajectory V σ₀ τ₀) : P₀.upperGet 0 = σ₀ := by
  rcases P₀ with ⟨_, i, _, _⟩; cases i <;> rfl

/-- The final lower cell of `P₀` is `τ₀`. -/
@[simp] theorem lowerGet_last (P₀ : K.StepTrajectory V σ₀ τ₀) :
    P₀.lowerGet (Fin.last P₀.length) = τ₀ := Subtype.ext <| by
  dsimp only [lowerGet]
  rw [List.getElem_append_right (by rw [Trajectory.length_lowerFaces, Fin.val_last]; rfl)]; simp

/-- Prefix `V`-trajectory of `P₀` from `σ₀` to `P₀.upperGet s`. -/
def prefixTrajectory (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) :
    K.Trajectory V σ₀ (P₀.upperGet s) := P₀.init.prefixAt s.val (Nat.le_of_lt_succ s.isLt)

/-- Suffix `StepTrajectory` of `P₀` from `P₀.upperGet s` to `τ₀`. -/
def suffixStepTrajectory (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) :
    K.StepTrajectory V (P₀.upperGet s) τ₀ :=
  ⟨P₀.lastUpper, P₀.init.suffixAt s.val
      (Nat.le_of_lt_succ s.isLt), P₀.subset_last, P₀.unpaired_last⟩

/-- Concatenating the `s`-th prefix and suffix reconstructs `P₀`. -/
@[simp] theorem prefixTrajectory_appendStep_suffixStepTrajectory (P₀ : K.StepTrajectory V σ₀ τ₀)
    (s : Fin (P₀.length + 1)) :
    (P₀.prefixTrajectory s).appendStep (P₀.suffixStepTrajectory s) = P₀ := by
  rcases P₀ with ⟨_, i, _, _⟩; exact congrArg (StepTrajectory.mk _ · _ _) (i.pre_app_suf _ _)

/-- Length of `P₀.prefixTrajectory s` equals `s`. -/
@[simp] theorem length_prefixTrajectory (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) :
    (P₀.prefixTrajectory s).length = s.val := P₀.init.len_prefixAt s.val (Nat.le_of_lt_succ s.isLt)

private theorem mem_unp (P₀ : K.StepTrajectory V σ₀ τ₀) {p : K.FacePair} : p ∈ P₀.unpairedSet ↔
    ∃ s : Fin (P₀.length + 1), p = ((P₀.lowerGet s).val, (P₀.upperGet s).val) := by
  have ul {b₀ b₁ : K.RealizationCell (k + 1)} (T : K.Trajectory V b₀ b₁) (τ) : (T.unpairedListAux
      τ).length = T.length + 1 := by induction T <;> simp [Trajectory.unpairedListAux, *]
  let rec ug {b₀ b₁ : K.RealizationCell (k + 1)} : ∀ (T : K.Trajectory V b₀ b₁) (τ s)
      (hs : s < T.length + 1), (T.unpairedListAux τ)[s]'(ul T τ ▸ hs) =
        ((T.lowerFaces ++ [τ])[s]'(by simp [hs]), (T.upperCells[s]'(by simp [hs])).val)
    | .nil, _, 0, _ | .cons .., _, 0, _ => rfl | .nil, _, _ + 1, hs => absurd hs (by simp)
    | .cons .., τ, s + 1, hs => ug _ τ s (Nat.lt_of_succ_lt_succ hs)
  simp only [unpairedSet, unpairedList, Set.mem_ofPred_eq, List.mem_iff_getElem, ul]
  exact ⟨fun ⟨i, hi, e⟩ ↦ ⟨⟨i, hi⟩, e.symm.trans (ug _ _ i hi)⟩,
    fun ⟨⟨i, hi⟩, e⟩ ↦ ⟨i, hi, (ug _ _ i hi).trans e.symm⟩⟩

private theorem mem_prd (P₀ : K.StepTrajectory V σ₀ τ₀) {p : K.FacePair} : p ∈ P₀.pairedSet ↔
    ∃ (s : ℕ) (hs : s < P₀.length), p = ((P₀.lowerGet ⟨s, Nat.lt_succ_of_lt hs⟩).val,
      (P₀.upperGet ⟨s + 1, Nat.succ_lt_succ hs⟩).val) := by
  let rec sg {b₀ b₁ : K.RealizationCell (k + 1)} : ∀ (T : K.Trajectory V b₀ b₁) (τ s)
      (hs : s < T.length), T.stepPairs[s]'(by simp [hs]) =
        ((T.lowerFaces ++ [τ])[s]'(by simp; omega), (T.upperCells[s + 1]'(by simp; omega)).val)
    | .nil, _, _, hs => absurd hs (by simp) | .cons _ _ _ _ _ r, _, 0, _ => by cases r <;> rfl
    | .cons .., τ, s + 1, hs => sg _ τ s (Nat.lt_of_succ_lt_succ hs)
  simp only [pairedSet, Set.mem_ofPred_eq, List.mem_iff_getElem, Trajectory.length_stepPairs]
  exact ⟨fun ⟨s, hs, e⟩ ↦ ⟨s, hs, e.symm.trans (sg _ τ₀.val s hs)⟩,
    fun ⟨s, hs, e⟩ ↦ ⟨s, hs, (sg _ τ₀.val s hs).trans e.symm⟩⟩

private theorem mem_all (P₀ : K.StepTrajectory V σ₀ τ₀) {γ : Face K} : γ ∈ P₀.allFacesSet ↔
    (∃ s, (P₀.upperGet s).val = γ) ∨ (∃ s, (P₀.lowerGet s).val = γ) := by
  refine or_congr ?_ ?_ <;> simp only [Set.mem_ofPred_eq, List.mem_iff_getElem]
  · exact ⟨fun ⟨_, ⟨s, hs, rfl⟩, h⟩ ↦ ⟨⟨s, P₀.init.length_upperCells ▸ hs⟩, h⟩,
      fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨_, ⟨s, P₀.init.length_upperCells.symm ▸ hs, rfl⟩, h⟩⟩
  · exact ⟨fun ⟨s, hs, h⟩ ↦ ⟨⟨s, st_len_lo P₀ ▸ hs⟩, h⟩,
      fun ⟨⟨s, hs⟩, h⟩ ↦ ⟨s, (st_len_lo P₀).symm ▸ hs, h⟩⟩

/-- Every pair in `P₀.pairedSet` belongs to `V`. -/
theorem pairedSet_subset (P₀ : K.StepTrajectory V σ₀ τ₀) : P₀.pairedSet ⊆ V :=
  let rec sub {q} {b₀ b₁ : K.RealizationCell q} :
      ∀ (T : K.Trajectory V b₀ b₁) {p}, p ∈ T.stepPairs → p ∈ V
    | .nil, _, h => by cases h
    | .cons _ _ _ _ hp₀ r, _, hp => (List.mem_cons.mp hp).elim (· ▸ hp₀) (sub r)
  fun _ hp ↦ sub P₀.init hp

private theorem unp_spec (P₀ : K.StepTrajectory V σ₀ τ₀) {p : K.FacePair}
    (hp : p ∈ P₀.unpairedSet) : p.1.val ⊆ p.2.val ∧ p.2.val.card = p.1.val.card + 1 ∧ p ∉ V ∧
      p.1.val.card = k + 1 ∧ p.1 ∈ P₀.allFacesSet ∧ p.2 ∈ P₀.allFacesSet := by
  let rec usub {b₀ b₁ : K.RealizationCell (k + 1)} {τ : Face K} (hs : τ.val ⊆ b₁.val.val) (hu : (τ,
      b₁.val) ∉ V) : ∀ (T : K.Trajectory V b₀ b₁) {p}, p ∈ T.unpairedListAux τ →
          p.1.val ⊆ p.2.val ∧ p ∉ V
    | .nil, _, h => List.mem_singleton.mp h ▸ ⟨hs, hu⟩
    | .cons _ hs₀ _ hu₀ _ r, _, h => (List.mem_cons.mp h).elim (· ▸ ⟨hs₀, hu₀⟩) (usub hs hu r)
  obtain ⟨hsub, hnV⟩ := usub P₀.subset_last P₀.unpaired_last P₀.init hp
  obtain ⟨s, rfl⟩ := P₀.mem_unp.mp hp
  exact ⟨hsub, by rw [(P₀.upperGet s).property, (P₀.lowerGet s).property], hnV,
      (P₀.lowerGet s).property,
    P₀.mem_all.mpr (.inr ⟨s, rfl⟩), P₀.mem_all.mpr (.inl ⟨s, rfl⟩)⟩

private theorem prd_spec (P₀ : K.StepTrajectory V σ₀ τ₀) {p : K.FacePair} (hp : p ∈ P₀.pairedSet) :
    p ∈ V ∧ p.1.val.card = k + 1 ∧ p.1 ∈ P₀.allFacesSet ∧ p.2 ∈ P₀.allFacesSet := by
  obtain ⟨s, _, rfl⟩ :=
      P₀.mem_prd.mp hp; exact ⟨P₀.pairedSet_subset hp, (P₀.lowerGet ⟨s, _⟩).property,
    P₀.mem_all.mpr (.inr ⟨_, rfl⟩), P₀.mem_all.mpr (.inl ⟨_, rfl⟩)⟩

/-- `P₀.pairedSet` and `P₀.unpairedSet` are disjoint. -/
theorem disjoint_pairedSet_unpairedSet (P₀ : K.StepTrajectory V σ₀ τ₀) :
    Disjoint P₀.pairedSet P₀.unpairedSet :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (P₀.unp_spec h₂).2.2.1 (P₀.pairedSet_subset h₁)

/-- `V \ P₀.pairedSet` and `P₀.unpairedSet` are disjoint. -/
theorem disjoint_sdiff_unpairedSet (P₀ : K.StepTrajectory V σ₀ τ₀) :
    Disjoint (V \ P₀.pairedSet) P₀.unpairedSet :=
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ (P₀.unp_spec h₂).2.2.1 h₁.1

private theorem up_inj (hV : K.IsGradientVectorField V) (P₀ : K.StepTrajectory V σ₀ τ₀) :
    Function.Injective P₀.upperGet := fun ⟨i, hi⟩ ⟨j, hj⟩ e ↦ Fin.ext (Fin.mk.inj
  ((List.nodup_iff_injective_getElem.mp (hV.nodup_upperCells P₀.init))
    (a₁ := ⟨i, P₀.init.length_upperCells ▸ hi⟩) (a₂ := ⟨j, P₀.init.length_upperCells ▸ hj⟩) e))

private theorem lo_inj (hV : K.IsGradientVectorField V) (P₀ : K.StepTrajectory V σ₀ τ₀) :
    Function.Injective (fun s ↦ (P₀.lowerGet s).val) := fun ⟨i, hi⟩ ⟨j, hj⟩ e ↦ Fin.ext (Fin.mk.inj
  ((List.nodup_iff_injective_getElem.mp (hV.nodup_lowerFaces_stepTrajectory P₀))
    (a₁ := ⟨i, st_len_lo P₀ ▸ hi⟩) (a₂ := ⟨j, st_len_lo P₀ ▸ hj⟩) e))

private theorem lo_or_eq (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) :
    (∃ hs : s.val < P₀.length, ((P₀.lowerGet s).val, (P₀.upperGet ⟨s.val + 1,
      Nat.succ_lt_succ hs⟩).val) ∈ P₀.pairedSet) ∨ (P₀.lowerGet s).val = τ₀.val :=
  if hs : s.val < P₀.length then .inl ⟨hs, P₀.mem_prd.mpr ⟨s.val, hs, rfl⟩⟩ else
    .inr ((Fin.ext (by simp; omega) : s = Fin.last _) ▸ congrArg Subtype.val P₀.lowerGet_last)

private theorem up_or_eq (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) :
    (∃ (m : ℕ) (hm : m < P₀.length), ((P₀.lowerGet ⟨m, Nat.lt_succ_of_lt hm⟩).val,
      (P₀.upperGet s).val) ∈ P₀.pairedSet) ∨ (P₀.upperGet s).val = σ₀.val := match s with
  | ⟨0, _⟩ => .inr (congrArg Subtype.val P₀.upperGet_zero)
  | ⟨m + 1, hm⟩ => .inl ⟨m, Nat.lt_of_succ_lt_succ hm, P₀.mem_prd.mpr ⟨m, by omega, rfl⟩⟩

private theorem prd_of_r (hV : K.IsDiscreteVectorField V) (hσ₀ : K.IsFieldCritical V σ₀.val)
    (P₀ : K.StepTrajectory V σ₀ τ₀) {s : Fin (P₀.length + 1)} {δ : Face K}
    (hp : (δ, (P₀.upperGet s).val) ∈ V) : (δ, (P₀.upperGet s).val) ∈ P₀.pairedSet :=
  (P₀.up_or_eq s).elim (fun ⟨_, _, h⟩ ↦ hV.eq_of_mem_right hp (P₀.pairedSet_subset h) ▸ h)
    fun e ↦ absurd (e ▸ hp) (hσ₀.2 δ)

private theorem no_r_lo (hV : K.IsDiscreteVectorField V) (hτ₀ : K.IsFieldCritical V τ₀.val)
    (P₀ : K.StepTrajectory V σ₀ τ₀) (s : Fin (P₀.length + 1)) (δ : Face K) :
    (δ, (P₀.lowerGet s).val) ∉ V := (P₀.lo_or_eq s).elim
  (fun ⟨_, h⟩ ↦ hV.not_mem_right_of_mem_left (P₀.pairedSet_subset h)) fun e ↦ e ▸ hτ₀.2 δ

private theorem tail_st (P₀ : K.StepTrajectory V σ₀ τ₀) {c : K.RealizationCell (k + 1)}
    {u : Fin (P₀.length + 1)} (E : K.StepTrajectory V c (P₀.lowerGet u)) :
    ∃ T : K.StepTrajectory V c τ₀, T.lowerFaces.head? = E.lowerFaces.head? := by
  rcases u with ⟨u, huLt⟩; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ huLt) with hu | rfl
  · refine ⟨E.init.appendStep (.consCell (P₀.lowerGet ⟨u, huLt⟩) E.subset_last E.unpaired_last
      (P₀.pairedSet_subset (P₀.mem_prd.mpr ⟨u, hu, rfl⟩))
      (P₀.suffixStepTrajectory ⟨u + 1, Nat.succ_lt_succ hu⟩)), ?_⟩
    rw [st_lo_app]; change (E.init.lowerFaces ++ _ :: _).head? = (E.init.lowerFaces ++ [_]).head?
    cases E.init.lowerFaces <;> rfl
  · have hτ : P₀.lowerGet ⟨P₀.length, huLt⟩ = τ₀ := P₀.lowerGet_last
    refine ⟨⟨E.lastUpper, E.init, congrArg (·.val.val) hτ ▸ E.subset_last,
      congrArg Subtype.val hτ ▸ E.unpaired_last⟩, ?_⟩
    change (E.init.lowerFaces ++ [_]).head? = (E.init.lowerFaces ++ [_]).head?
    cases E.init.lowerFaces <;> simp [hτ]

/-- Bijection between codimension-one step trajectories when two fields agree on `(q + 1)`-faces. -/
def equivOfEq {V₁ V₂ : Set K.FacePair} {q : ℕ} (heq : ∀ p : K.FacePair, p.1.val.card = q + 1 →
    (p ∈ V₁ ↔ p ∈ V₂)) (β : K.RealizationCell (q + 1)) (α : K.RealizationCell q) :
    K.StepTrajectory V₁ β α ≃ K.StepTrajectory V₂ β α :=
  ⟨fun S ↦ ⟨S.lastUpper, S.init.mapOfEq heq, S.subset_last,
      (heq _ α.property).not.mp S.unpaired_last⟩,
   fun S ↦ ⟨S.lastUpper, S.init.mapOfEq fun p hc ↦ (heq p hc).symm, S.subset_last,
     (heq _ α.property).not.mpr S.unpaired_last⟩,
   fun _ ↦ StepTrajectory.ext_stepPairs (by simp), fun _ ↦ StepTrajectory.ext_stepPairs (by simp)⟩

/-- `StepTrajectory.equivOfEq` preserves algebraic trajectory weights. -/
@[simp] theorem weight_equivOfEq [LinearOrder ι] (R : Type v) [Ring R] {V₁ V₂ : Set K.FacePair}
    {q : ℕ} (heq : ∀ p : K.FacePair, p.1.val.card = q + 1 → (p ∈ V₁ ↔ p ∈ V₂))
    (β : K.RealizationCell (q + 1)) (α : K.RealizationCell q) (S : K.StepTrajectory V₁ β α) :
    (equivOfEq heq β α S).weight R = S.weight R :=
  let rec hw {b₀ b₁} : ∀ T : K.Trajectory V₁ b₀ b₁, (T.mapOfEq heq).weight R = T.weight R
    | .nil => rfl | .cons .. => congrArg (_ * ·) (hw _)
  congrArg (· * S.lastUpper.incidence R α) (hw S.init)
end StepTrajectory
/-- Reverse `V` along a codimension-one step `V`-trajectory `P₀`. -/
def reverseAlong (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k} (P₀ : K.StepTrajectory V σ₀ τ₀) :
    Set K.FacePair := (V \ P₀.pairedSet) ∪ P₀.unpairedSet

theorem reverseAlong_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k} (P₀ : K.StepTrajectory V σ₀ τ₀) :
    K.reverseAlong V P₀ = (V \ P₀.pairedSet) ∪ P₀.unpairedSet := rfl
section ReverseAlongProps
variable {k : ℕ} {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k}
@[simp] theorem mem_reverseAlong_iff {P₀ : K.StepTrajectory V σ₀ τ₀} {p : K.FacePair} :
    p ∈ K.reverseAlong V P₀ ↔ (p ∈ V ∧ p ∉ P₀.pairedSet) ∨ p ∈ P₀.unpairedSet := Iff.rfl

/-- Face pairs with lower face cardinality `≠ k + 1` are unchanged by `reverseAlong`. -/
theorem mem_reverseAlong_iff_of_card_ne (P₀ : K.StepTrajectory V σ₀ τ₀) {p : K.FacePair}
    (hc : p.1.val.card ≠ k + 1) : p ∈ K.reverseAlong V P₀ ↔ p ∈ V := ⟨fun h ↦ h.elim And.left
  fun hU ↦ absurd (P₀.unp_spec hU).2.2.2.1 hc, fun hV ↦ .inl ⟨hV, fun hP ↦ hc (P₀.prd_spec hP).2.1⟩⟩

/-- Face pairs not contained in `P₀.allFacesSet` are unchanged by `reverseAlong`. -/
theorem mem_reverseAlong_iff_of_not_mem_allFacesSet (P₀ : K.StepTrajectory V σ₀ τ₀) {p : K.FacePair}
    (h : p.1 ∉ P₀.allFacesSet ∨ p.2 ∉ P₀.allFacesSet) : p ∈ K.reverseAlong V P₀ ↔ p ∈ V :=
  ⟨fun hr ↦ hr.elim And.left fun hu ↦
    absurd (P₀.unp_spec hu).2.2.2.2 (fun ⟨h₁, h₂⟩ ↦ h.elim (· h₁) (· h₂)), fun hV ↦ .inl ⟨hV,
    fun hp ↦ h.elim (· (P₀.prd_spec hp).2.2.1) (· (P₀.prd_spec hp).2.2.2)⟩⟩

/-- Reversing a gradient vector field along `P₀` between critical cells yields a discrete field. -/
theorem isDiscreteVectorField_reverseAlong (hV : K.IsGradientVectorField V)
    (hσ₀ : K.IsFieldCritical V σ₀.val) (hτ₀ : K.IsFieldCritical V τ₀.val)
      (P₀ : K.StepTrajectory V σ₀ τ₀) :
    K.IsDiscreteVectorField (K.reverseAlong V P₀) := by
  have hV' := isDiscreteVectorField_iff.mp hV.1
  refine isDiscreteVectorField_iff.mpr ⟨fun p hp ↦ hp.elim (fun h ↦ hV'.1 p h.1) fun h ↦
    ⟨(P₀.unp_spec h).1, (P₀.unp_spec h).2.1⟩, fun γ p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  have nb {q₁ q₂} (hq₁ : q₁ ∈ V \ P₀.pairedSet) (hq₂ : q₂ ∈ P₀.unpairedSet)
      (hγ₁ : q₁.1 = γ ∨ q₁.2 = γ) (hγ₂ : q₂.1 = γ ∨ q₂.2 = γ) : False := by
    rcases q₁ with ⟨a₁, b₁⟩; obtain ⟨s, rfl⟩ := P₀.mem_unp.mp hq₂
    rcases hγ₂ with rfl | rfl <;> rcases hγ₁ with rfl | rfl
    exacts [(P₀.lo_or_eq s).elim (fun ⟨_, h⟩ ↦ hq₁.2 (hV.1.eq_of_mem_left hq₁.1
        (P₀.pairedSet_subset h) ▸ h)) fun e ↦ hτ₀.1 b₁ (e ▸ hq₁.1), P₀.no_r_lo hV.1 hτ₀ s a₁ hq₁.1,
      (P₀.up_or_eq s).elim (fun ⟨_, _, h⟩ ↦ hV.1.not_mem_left_of_mem_right (P₀.pairedSet_subset h)
        hq₁.1) fun e ↦ hσ₀.1 b₁ (e ▸ hq₁.1), hq₁.2 (P₀.prd_of_r hV.1 hσ₀ hq₁.1)]
  rcases hp₁.1 with h₁ | h₁ <;> rcases hp₂.1 with h₂ | h₂
  exacts [hV'.2 γ ⟨h₁.1, hp₁.2⟩ ⟨h₂.1, hp₂.2⟩, (nb h₁ h₂ hp₁.2 hp₂.2).elim,
    (nb h₂ h₁ hp₂.2 hp₁.2).elim, by
    obtain ⟨_, rfl⟩ := P₀.mem_unp.mp h₁; obtain ⟨_, rfl⟩ := P₀.mem_unp.mp h₂
    rcases hp₁.2 with rfl | rfl <;> rcases hp₂.2 with h | h <;> first
      | (cases P₀.lo_inj hV h.symm; rfl) | (cases P₀.up_inj hV (Subtype.ext h.symm); rfl)
      | exact absurd (card_eq_of_cell_eq h) (by omega)]

/-- Critical-face characterization after reversing `V` along `P₀`. -/
theorem isCritical_reverseAlong_iff (P₀ : K.StepTrajectory V σ₀ τ₀) (γ : Face K) :
    K.IsFieldCritical (K.reverseAlong V P₀) γ ↔ K.IsFieldCritical V γ ∧ γ ≠ σ₀.val ∧ γ ≠ τ₀.val :=
  ⟨fun hc ↦ let nL s (h : (P₀.lowerGet s).val = γ) := hc.1 _ (.inr (h ▸ P₀.mem_unp.mpr ⟨s, rfl⟩))
    let nU s (h : (P₀.upperGet s).val = γ) := hc.2 _ (.inr (h ▸ P₀.mem_unp.mpr ⟨s, rfl⟩))
    ⟨⟨fun β hβ ↦ hc.1 β (.inl ⟨hβ, fun hp ↦ let ⟨s, _, e⟩ := P₀.mem_prd.mp hp
        nL ⟨s, _⟩ (congrArg (·.1) e).symm⟩), fun α hα ↦ hc.2 α (.inl ⟨hα, fun hp ↦
        let ⟨s, _, e⟩ := P₀.mem_prd.mp hp; nU ⟨s + 1, _⟩ (congrArg (·.2) e).symm⟩)⟩,
      fun h ↦ nU 0 ((congrArg Subtype.val P₀.upperGet_zero).trans h.symm),
      fun h ↦ nL (Fin.last _) ((congrArg Subtype.val P₀.lowerGet_last).trans h.symm)⟩,
   fun ⟨hc, hneσ, hneτ⟩ ↦ ⟨fun β hβ ↦ hβ.elim (fun h ↦ hc.1 β h.1) fun hU ↦
      let ⟨s, e⟩ := P₀.mem_unp.mp hU; (P₀.lo_or_eq s).elim (fun ⟨_, h⟩ ↦ hc.1 _
        ((Prod.mk.inj e).1.symm ▸ P₀.pairedSet_subset h)) fun h ↦ hneτ ((Prod.mk.inj e).1.trans h),
    fun α hα ↦ hα.elim (fun h ↦ hc.2 α h.1) fun hU ↦ let ⟨s, e⟩ := P₀.mem_unp.mp hU
      (P₀.up_or_eq s).elim (fun ⟨_, _, h⟩ ↦ hc.2 _ ((Prod.mk.inj e).2.symm ▸ P₀.pairedSet_subset h))
        fun h ↦ hneσ ((Prod.mk.inj e).2.trans h)⟩⟩
end ReverseAlongProps
/-- Forman cancellable critical pair `(σ₀, τ₀)`. -/
def IsCancellablePair (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    (σ₀ : K.RealizationCell (k + 1)) (τ₀ : K.RealizationCell k) : Prop :=
  K.IsFieldCritical V σ₀.val ∧ K.IsFieldCritical V τ₀.val ∧
    ∃ P : K.StepTrajectory V σ₀ τ₀, ∀ P' : K.StepTrajectory V σ₀ τ₀, P' = P

theorem isCancellablePair_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    (σ₀ : K.RealizationCell (k + 1)) (τ₀ : K.RealizationCell k) : K.IsCancellablePair V σ₀ τ₀ ↔
      K.IsFieldCritical V σ₀.val ∧ K.IsFieldCritical V τ₀.val ∧
        ∃ P : K.StepTrajectory V σ₀ τ₀, ∀ P' : K.StepTrajectory V σ₀ τ₀, P' = P := Iff.rfl

@[simp] theorem isCancellablePair_iff {k : ℕ} {σ₀ : K.RealizationCell (k + 1)}
    {τ₀ : K.RealizationCell k} : K.IsCancellablePair V σ₀ τ₀ ↔ K.IsFieldCritical V σ₀.val ∧
      K.IsFieldCritical V τ₀.val ∧ ∃ P : K.StepTrajectory V σ₀ τ₀, ∀ P', P' = P := Iff.rfl
namespace IsCancellablePair
variable {k : ℕ} {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k}
theorem isCritical_upper (hpair : K.IsCancellablePair V σ₀ τ₀) : K.IsFieldCritical V σ₀.val :=
    hpair.1

theorem isCritical_lower (hpair : K.IsCancellablePair V σ₀ τ₀) : K.IsFieldCritical V τ₀.val :=
    hpair.2.1

/-- The unique `StepTrajectory` from `σ₀` to `τ₀` of a cancellable pair. -/
def uniqueTrajectory (hpair : K.IsCancellablePair V σ₀ τ₀) : K.StepTrajectory V σ₀ τ₀ :=
  hpair.2.2.choose

theorem eq_uniqueTrajectory (hpair : K.IsCancellablePair V σ₀ τ₀) (P : K.StepTrajectory V σ₀ τ₀) :
    P = hpair.uniqueTrajectory := hpair.2.2.choose_spec P
end IsCancellablePair
/-- Cancel a Forman cancellable critical pair `(σ₀, τ₀)` by reversing `hpair.uniqueTrajectory`. -/
def cancelPair (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k}
    (hpair : K.IsCancellablePair V σ₀ τ₀) : Set K.FacePair :=
  K.reverseAlong V hpair.uniqueTrajectory

theorem cancelPair_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {k : ℕ}
    {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k} (hpair : K.IsCancellablePair V σ₀
      τ₀) : K.cancelPair V hpair = K.reverseAlong V hpair.uniqueTrajectory := rfl

/-- Hersh simultaneously cancellable (acyclic) family of critical pairs indexed by `J`. -/
def IsSimultaneouslyCancellable (K : AbstractSimplicialComplex ι) (V : Set K.FacePair)
    {J : Type w} (deg : J → ℕ) (σ : (j : J) → K.RealizationCell (deg j + 1))
    (τ : (j : J) → K.RealizationCell (deg j)) : Prop :=
  Disjoint (Set.range fun j ↦ (σ j).val) (Set.range fun j ↦ (τ j).val) ∧
    (∀ j : J, K.IsCancellablePair V (σ j) (τ j)) ∧ ¬ ∃ π : Equiv.Perm J, π ≠ 1 ∧
      ∀ j : J, ∃ h : deg j = deg (π j), Nonempty (K.StepTrajectory V (σ j) (h ▸ τ (π j)))

theorem isSimultaneouslyCancellable_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair)
    {J : Type w} (deg : J → ℕ) (σ : (j : J) → K.RealizationCell (deg j + 1))
    (τ : (j : J) → K.RealizationCell (deg j)) : K.IsSimultaneouslyCancellable V deg σ τ ↔
      Disjoint (Set.range fun j ↦ (σ j).val) (Set.range fun j ↦ (τ j).val) ∧
        (∀ j : J, K.IsCancellablePair V (σ j) (τ j)) ∧ ¬ ∃ π : Equiv.Perm J, π ≠ 1 ∧ ∀ j : J,
          ∃ h : deg j = deg (π j), Nonempty (K.StepTrajectory V (σ j) (h ▸ τ (π j))) := Iff.rfl

@[simp] theorem isSimultaneouslyCancellable_iff {J : Type w} {deg : J → ℕ}
    {σ : (j : J) → K.RealizationCell (deg j + 1)} {τ : (j : J) → K.RealizationCell (deg j)} :
    K.IsSimultaneouslyCancellable V deg σ τ ↔
      Disjoint (Set.range fun j ↦ (σ j).val) (Set.range fun j ↦ (τ j).val) ∧
        (∀ j : J, K.IsCancellablePair V (σ j) (τ j)) ∧ ¬ ∃ π : Equiv.Perm J, π ≠ 1 ∧ ∀ j : J,
          ∃ h : deg j = deg (π j), Nonempty (K.StepTrajectory V (σ j) (h ▸ τ (π j))) := Iff.rfl

private theorem step_of_eq_upper {q₁ q₂ : ℕ} {b₁ : K.RealizationCell (q₁ + 1)}
    {b₂ : K.RealizationCell (q₂ + 1)} {a : K.RealizationCell q₂} (hb : b₁.val = b₂.val)
    (P : K.StepTrajectory V b₂ a) : ∃ h : q₁ = q₂, Nonempty (K.StepTrajectory V b₁ (h ▸ a)) := by
  obtain rfl := Nat.succ.inj (card_eq_of_cell_eq hb); cases Subtype.ext hb; exact ⟨rfl, ⟨P⟩⟩

private theorem step_of_eq_lower {q₁ q₂ : ℕ} {b : K.RealizationCell (q₁ + 1)}
    {a₁ : K.RealizationCell q₁} {a₂ : K.RealizationCell q₂} (ha : a₁.val = a₂.val)
    (P : K.StepTrajectory V b a₁) : ∃ h : q₁ = q₂, Nonempty (K.StepTrajectory V b (h ▸ a₂)) := by
  obtain rfl := card_eq_of_cell_eq ha; cases Subtype.ext ha; exact ⟨rfl, ⟨P⟩⟩
namespace IsSimultaneouslyCancellable
variable {J : Type w} {deg : J → ℕ} {σ : (j : J) → K.RealizationCell (deg j + 1)}
  {τ : (j : J) → K.RealizationCell (deg j)}
private abbrev uTraj (hsim : K.IsSimultaneouslyCancellable V deg σ τ) (j : J) :=
  (hsim.2.1 j).uniqueTrajectory

theorem disjoint_ranges (hsim : K.IsSimultaneouslyCancellable V deg σ τ) :
    Disjoint (Set.range fun j ↦ (σ j).val) (Set.range fun j ↦ (τ j).val) := hsim.1

theorem cancellable (hsim : K.IsSimultaneouslyCancellable V deg σ τ) (j : J) :
    K.IsCancellablePair V (σ j) (τ j) := hsim.2.1 j

theorem not_exists_perm (hsim : K.IsSimultaneouslyCancellable V deg σ τ) :
    ¬ ∃ π : Equiv.Perm J, π ≠ 1 ∧ ∀ j : J, ∃ h : deg j = deg (π j),
      Nonempty (K.StepTrajectory V (σ j) (h ▸ τ (π j))) := hsim.2.2

private theorem swap_witness (hsim : K.IsSimultaneouslyCancellable V deg σ τ) {u v : J}
    (huv : u ≠ v) (h₁ : ∃ h : deg u = deg v, Nonempty (K.StepTrajectory V (σ u) (h ▸ τ v)))
    (h₂ : ∃ h : deg v = deg u, Nonempty (K.StepTrajectory V (σ v) (h ▸ τ u))) : False := by
  classical
  refine hsim.not_exists_perm ⟨Equiv.swap u v, fun e ↦ huv ((Equiv.swap_apply_left u v).symm.trans
    (Equiv.Perm.ext_iff.mp e u)).symm, fun j ↦ ?_⟩
  by_cases hju : j = u; · subst hju; rw [Equiv.swap_apply_left]; exact h₁
  by_cases hjv : j = v; · subst hjv; rw [Equiv.swap_apply_right]; exact h₂
  rw [Equiv.swap_apply_of_ne_of_ne hju hjv]; exact ⟨rfl, ⟨hsim.uTraj j⟩⟩

/-- Upper critical faces `(σ j).1` of a simultaneously cancellable family are distinct. -/
theorem injective_upper (hsim : K.IsSimultaneouslyCancellable V deg σ τ) :
    Function.Injective (fun j ↦ (σ j).val) := fun _ _ e ↦ by_contra fun h ↦
  hsim.swap_witness h (step_of_eq_upper e (hsim.uTraj _)) (step_of_eq_upper e.symm (hsim.uTraj _))

/-- Lower critical faces `(τ j).1` of a simultaneously cancellable family are distinct. -/
theorem injective_lower (hsim : K.IsSimultaneouslyCancellable V deg σ τ) :
    Function.Injective (fun j ↦ (τ j).val) := fun _ _ e ↦ by_contra fun h ↦
  hsim.swap_witness h (step_of_eq_lower e (hsim.uTraj _)) (step_of_eq_lower e.symm (hsim.uTraj _))

/-- Unique step trajectories of a simultaneously cancellable family are pairwise face-disjoint. -/
theorem pairwise_disjoint_allFacesSet (hV : K.IsGradientVectorField V)
    (hsim : K.IsSimultaneouslyCancellable V deg σ τ) : Pairwise fun j₁ j₂ ↦
      Disjoint (hsim.cancellable j₁).uniqueTrajectory.allFacesSet
        (hsim.cancellable j₂).uniqueTrajectory.allFacesSet := by
  let P := hsim.uTraj; intro u v huv; rw [Set.disjoint_left]; intro γ h₁ h₂
  have cross {a b : J} (hab : a ≠ b) {sa sb} (e : ((P a).upperGet sa).val =
      ((P b).upperGet sb).val) :
      False := let ⟨hd, ⟨Sab⟩⟩ := step_of_eq_upper e ((P b).suffixStepTrajectory sb)
    let ⟨_, ⟨Sba⟩⟩ := step_of_eq_upper e.symm ((P a).suffixStepTrajectory sa)
    hsim.swap_witness hab ⟨hd, ⟨((P a).prefixTrajectory sa).appendStep Sab⟩⟩
      ⟨hd.symm, ⟨((P b).prefixTrajectory sb).appendStep Sba⟩⟩
  have lower_disj {a b : J} (hab : a ≠ b) {sa sb} (e : ((P a).lowerGet sa).val =
      ((P b).lowerGet sb).val) : False := ((P a).lo_or_eq sa).elim (fun ⟨_, hpa⟩ ↦
    ((P b).lo_or_eq sb).elim (fun ⟨_, hpb⟩ ↦ cross hab (hV.1.eq_of_mem_left
      ((P a).pairedSet_subset hpa) (e ▸ (P b).pairedSet_subset hpb))) fun eb ↦
    (hsim.2.1 b).2.1.1 _ ((e.trans eb) ▸ (P a).pairedSet_subset hpa)) fun ea ↦ ((P b).lo_or_eq
    sb).elim (fun ⟨_, hpb⟩ ↦ (hsim.2.1 a).2.1.1 _ ((e.symm.trans ea) ▸ (P b).pairedSet_subset
      hpb)) fun eb ↦ hab (hsim.injective_lower (ea.symm.trans (e.trans eb)))
  have mixed {a b : J} (sa sb) (e : ((P a).upperGet sa).val = ((P b).lowerGet sb).val) : False :=
    ((P a).up_or_eq sa).elim (fun ⟨_, _, h⟩ ↦ (P b).no_r_lo hV.1 (hsim.2.1 b).2.1 sb _
      (e ▸ (P a).pairedSet_subset h)) fun ea ↦ ((P b).lo_or_eq sb).elim (fun ⟨_, h⟩ ↦
      (hsim.2.1 a).1.1 _ ((e.symm.trans ea) ▸ (P b).pairedSet_subset h)) fun eb ↦
      Set.disjoint_left.mp hsim.1 ⟨a, rfl⟩ ⟨b, (ea.symm.trans (e.trans eb)).symm⟩
  rcases (P u).mem_all.mp h₁ with ⟨s₁, rfl⟩ | ⟨s₁, rfl⟩ <;>
    rcases (P v).mem_all.mp h₂ with ⟨s₂, h⟩ | ⟨s₂, h⟩
  exacts [cross huv h.symm, mixed s₁ s₂ h.symm, mixed s₂ s₁ h, lower_disj huv h.symm]
end IsSimultaneouslyCancellable
/-- Simultaneously cancel a family of Forman cancellable critical pairs. -/
def simultaneousCancel (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) {J : Type w}
    {deg : J → ℕ} {σ : (j : J) → K.RealizationCell (deg j + 1)}
    {τ : (j : J) → K.RealizationCell (deg j)} (hsim : K.IsSimultaneouslyCancellable V deg σ τ) :
    Set K.FacePair := (V \ ⋃ j, (hsim.cancellable j).uniqueTrajectory.pairedSet) ∪
  ⋃ j, (hsim.cancellable j).uniqueTrajectory.unpairedSet

theorem simultaneousCancel_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair)
    {J : Type w} {deg : J → ℕ} {σ : (j : J) → K.RealizationCell (deg j + 1)}
    {τ : (j : J) → K.RealizationCell (deg j)} (hsim : K.IsSimultaneouslyCancellable V deg σ τ) :
    K.simultaneousCancel V hsim = (V \ ⋃ j, (hsim.cancellable j).uniqueTrajectory.pairedSet) ∪
      ⋃ j, (hsim.cancellable j).uniqueTrajectory.unpairedSet := rfl
namespace IsSimultaneouslyCancellable
variable {J : Type w} {deg : J → ℕ} {σ : (j : J) → K.RealizationCell (deg j + 1)}
  {τ : (j : J) → K.RealizationCell (deg j)}
private abbrev simC (hsim : K.IsSimultaneouslyCancellable V deg σ τ) := K.simultaneousCancel V hsim

private theorem local_sim (hV : K.IsGradientVectorField V) (hsim : K.IsSimultaneouslyCancellable
    V deg σ τ) (γ : Face K) : (∃ j₀, γ ∈ (hsim.uTraj j₀).allFacesSet ∧ ∀ p, (p.1 = γ ∨ p.2 = γ)
    → (p ∈ hsim.simC ↔ p ∈ K.reverseAlong V (hsim.uTraj j₀))) ∨ ((∀ j,
    γ ∉ (hsim.uTraj j).allFacesSet) ∧ ∀ p, (p.1 = γ ∨ p.2 = γ) → (p ∈ hsim.simC ↔ p ∈ V)) := by
  let P := hsim.uTraj
  have inc {j} {p : K.FacePair} (hp : p.1 = γ ∨ p.2 = γ)
      (h : p ∈ (P j).pairedSet ∨ p ∈ (P j).unpairedSet) : γ ∈ (P j).allFacesSet := h.elim
    (fun h ↦ hp.elim (· ▸ ((P j).prd_spec h).2.2.1) (· ▸ ((P j).prd_spec h).2.2.2))
    fun h ↦ hp.elim (· ▸ ((P j).unp_spec h).2.2.2.2.1) (· ▸ ((P j).unp_spec h).2.2.2.2.2)
  by_cases hex : ∃ j₀, γ ∈ (P j₀).allFacesSet
  · obtain ⟨j₀, hj₀⟩ := hex; refine .inl ⟨j₀, hj₀, fun p hpγ ↦ ?_⟩
    have eqj {j} (h) : j = j₀ := by_contra fun hj ↦
      Set.disjoint_left.mp (hsim.pairwise_disjoint_allFacesSet hV hj) (inc hpγ h) hj₀
    simp only [simC, simultaneousCancel, reverseAlong, Set.mem_union, Set.mem_sdiff, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun ⟨hV, hn⟩ ↦ .inl ⟨hV, fun h0 ↦ hn ⟨j₀, h0⟩⟩)
      (fun ⟨j, hU⟩ ↦ eqj (.inr hU) ▸ .inr hU), fun h ↦ h.elim (fun ⟨hV, hn0⟩ ↦
      .inl ⟨hV, fun ⟨j, hP⟩ ↦ hn0 (eqj (.inl hP) ▸ hP)⟩) fun h0 ↦ .inr ⟨j₀, h0⟩⟩
  · refine .inr ⟨fun j hj ↦ hex ⟨j, hj⟩, fun p hpγ ↦ ⟨fun h ↦ h.elim And.left fun hU ↦
      let ⟨j, hj⟩ := Set.mem_iUnion.mp hU; absurd ⟨j, inc hpγ (.inr hj)⟩ hex, fun hpV ↦
      .inl ⟨hpV, fun hP ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp hP; hex ⟨j, inc hpγ (.inl hj)⟩⟩⟩⟩

/-- Critical-face characterization after Hersh simultaneous cancellation. -/
theorem isCritical_simultaneousCancel_iff (hV : K.IsGradientVectorField V)
    (hsim : K.IsSimultaneouslyCancellable V deg σ τ) (γ : Face K) :
    K.IsFieldCritical (K.simultaneousCancel V hsim) γ ↔
      K.IsFieldCritical V γ ∧ (∀ j : J, γ ≠ (σ j).val) ∧ (∀ j : J, γ ≠ (τ j).val) := by
  let P := hsim.uTraj
  have hσm (j) : (σ j).val ∈ (P j).allFacesSet := (P j).mem_all.mpr (.inl ⟨0, by simp⟩)
  have hτm (j) : (τ j).val ∈ (P j).allFacesSet := (P j).mem_all.mpr (.inr ⟨Fin.last _, by simp⟩)
  have cgr {W₂ : Set K.FacePair} (h : ∀ p, (p.1 = γ ∨ p.2 = γ) → (p ∈ hsim.simC ↔ p ∈ W₂)) :
      K.IsFieldCritical hsim.simC γ ↔ K.IsFieldCritical W₂ γ :=
    and_congr (forall_congr' fun _ ↦ not_congr (h _ (.inl rfl)))
      (forall_congr' fun _ ↦ not_congr (h _ (.inr rfl)))
  rcases hsim.local_sim hV γ with ⟨j₀, hj₀, hloc⟩ | ⟨hno, hloc⟩
  · have hdisj := hsim.pairwise_disjoint_allFacesSet hV; rw [cgr hloc, isCritical_reverseAlong_iff]
    exact ⟨fun ⟨hcV, hσ₀, hτ₀⟩ ↦ ⟨hcV, fun j hj ↦ (eq_or_ne j j₀).elim (fun e ↦ hσ₀ (e ▸ hj))
        fun e ↦ Set.disjoint_left.mp (hdisj e) (hj ▸ hσm j) hj₀, fun j hj ↦ (eq_or_ne j j₀).elim
        (fun e ↦ hτ₀ (e ▸ hj)) fun e ↦ Set.disjoint_left.mp (hdisj e) (hj ▸ hτm j) hj₀⟩,
      fun ⟨hcV, hσ, hτ⟩ ↦ ⟨hcV, hσ j₀, hτ j₀⟩⟩
  · rw [cgr hloc]; exact ⟨fun hcV ↦ ⟨hcV, fun j hj ↦ hno j (hj ▸ hσm j),
      fun j hj ↦ hno j (hj ▸ hτm j)⟩, And.left⟩

private theorem sim_dvd (hV : K.IsGradientVectorField V)
    (hsim : K.IsSimultaneouslyCancellable V deg σ τ) : K.IsDiscreteVectorField hsim.simC :=
  isDiscreteVectorField_iff.mpr
    ⟨fun _ hp ↦ hp.elim (fun h ↦ (isDiscreteVectorField_iff.mp hV.1).1 _ h.1) fun h ↦
        let ⟨j, hj⟩ := Set.mem_iUnion.mp h; let m := (hsim.uTraj j).unp_spec hj; ⟨m.1, m.2.1⟩,
     fun γ p₁ hp₁ p₂ hp₂ ↦ (hsim.local_sim hV γ).elim (fun ⟨j₀, _, hl⟩ ↦
      (isDiscreteVectorField_iff.mp
        (isDiscreteVectorField_reverseAlong hV (hsim.2.1 j₀).1 (hsim.2.1 j₀).2.1 _)).2 γ
        ⟨(hl p₁ hp₁.2).mp hp₁.1, hp₁.2⟩ ⟨(hl p₂ hp₂.2).mp hp₂.1, hp₂.2⟩)
      fun ⟨_, hl⟩ ↦ (isDiscreteVectorField_iff.mp hV.1).2 γ
        ⟨(hl p₁ hp₁.2).mp hp₁.1, hp₁.2⟩ ⟨(hl p₂ hp₂.2).mp hp₂.1, hp₂.2⟩⟩

private theorem v_bad (hV : K.IsGradientVectorField V)
    (hsim : K.IsSimultaneouslyCancellable V deg σ τ) {d} {c₀ c₁ : K.RealizationCell d} {α : Face K}
    (huW : (α, c₀.val) ∉ hsim.simC) (hpW : (α, c₁.val) ∈ hsim.simC) (hαV : (α, c₀.val) ∈ V) :
    ∃ (a : J) (s : ℕ) (hs : s < (hsim.uTraj a).length),
      α = ((hsim.uTraj a).lowerGet ⟨s, Nat.lt_succ_of_lt hs⟩).val ∧
          c₀.val = ((hsim.uTraj a).upperGet
      ⟨s + 1, Nat.succ_lt_succ hs⟩).val ∧ (α, c₁.val) ∈ (hsim.uTraj a).unpairedSet := by
  obtain ⟨a, haP⟩ := Set.mem_iUnion.mp (by_contra fun hn ↦ huW (.inl ⟨hαV, hn⟩))
  obtain ⟨s, hs, e⟩ := (hsim.uTraj a).mem_prd.mp haP; have hα := congrArg Prod.fst e
  have hU : (α, ((hsim.uTraj a).upperGet ⟨s, Nat.lt_succ_of_lt hs⟩).val) ∈
      (hsim.uTraj a).unpairedSet := (hsim.uTraj a).mem_unp.mpr ⟨⟨s, _⟩, Prod.ext hα rfl⟩
  exact ⟨a, s, hs, hα, congrArg Prod.snd e,
    ((hsim.sim_dvd hV).eq_of_mem_left hpW (.inr (Set.mem_iUnion.mpr ⟨a, hU⟩))).symm ▸ hU⟩

private theorem splitW_unpaired (hsim : K.IsSimultaneouslyCancellable V deg σ τ) {d} :
    ∀ {b₀ b₁ : K.RealizationCell d} (T : K.Trajectory hsim.simC b₀ b₁) {j₀ p₀}, p₀ ∈ T.stepPairs →
      p₀ ∈ (hsim.uTraj j₀).unpairedSet → ∃ (hd : d = deg j₀ + 1) (u : Fin ((hsim.uTraj j₀).length
        + 1)) (c : K.RealizationCell d) (T₁ : K.Trajectory hsim.simC b₀ c) (T₂ : K.Trajectory
        hsim.simC (hd ▸ (hsim.uTraj j₀).upperGet u) b₁) (_ : ((hsim.uTraj j₀).lowerGet u).val.val ⊆
        c.val.val) (_ : (((hsim.uTraj j₀).lowerGet u).val, c.val) ∉ hsim.simC), T.stepPairs =
            T₁.stepPairs
          ++ (((hsim.uTraj j₀).lowerGet u).val, ((hsim.uTraj j₀).upperGet u).val) :: T₂.stepPairs
  | _, _, .nil, _, _, hp, _ => by cases hp
  | _, _, .cons (β₀ := c₀) α hs hc huW hpW r, j₀, _, hp, hU => by
    rcases List.mem_cons.mp hp with rfl | hm
    · obtain ⟨u, heq⟩ := (hsim.uTraj j₀).mem_unp.mp hU; obtain ⟨hα, hc₁⟩ := Prod.mk.inj heq
      obtain rfl := card_eq_of_cell_eq hc₁; cases Subtype.ext hc₁
      exact ⟨rfl, u, c₀, .nil, r, hα ▸ hs, hα ▸ huW, congrArg (· :: _) (Prod.ext hα rfl)⟩
    · obtain ⟨hd, u, c, T₁, T₂, hs', hu', hsp⟩ := splitW_unpaired hsim r hm hU
      exact ⟨hd, u, c, .cons α hs hc huW hpW T₁, T₂, hs', hu', congrArg (_ :: ·) hsp⟩

private theorem excVis (hV : K.IsGradientVectorField V)
    (hsim : K.IsSimultaneouslyCancellable V deg σ τ) {k₀} :
    ∀ {c₀ c₁ : K.RealizationCell (k₀ + 1)} (S : K.Trajectory hsim.simC c₀ c₁), (∃ j, ∃ p ∈
      S.stepPairs, p ∈ (hsim.uTraj j).unpairedSet) → (∀ j (s : Fin (hsim.uTraj j).length), c₀.val =
        ((hsim.uTraj j).upperGet s.succ).val → S.lowerFaces.head? ≠ some ((hsim.uTraj j).lowerGet
        s.castSucc).val) → ∃ (ℓ : J) (hd : k₀ = deg ℓ) (u : Fin ((hsim.uTraj ℓ).length + 1))
        (E : K.StepTrajectory V (hd ▸ c₀) ((hsim.uTraj ℓ).lowerGet u)), (∃ p ∈ S.stepPairs, p ∈
          (hsim.uTraj ℓ).unpairedSet) ∧ E.lowerFaces.head? = S.lowerFaces.head?
  | _, _, .nil, hex, _ => by obtain ⟨_, _, hp, _⟩ := hex; cases hp
  | d₀, _, .cons (β₁ := d₁) γ hs' hc' huW' hpW' r', hex, hnot => by
    let P := hsim.uTraj; by_cases hpU' : ∃ ℓ, (γ, d₁.val) ∈ (P ℓ).unpairedSet
    · obtain ⟨ℓ, hℓU⟩ := hpU'; obtain ⟨u, heq⟩ := (P ℓ).mem_unp.mp hℓU
      obtain ⟨hγ, hd₁⟩ := Prod.mk.inj heq; obtain rfl := Nat.succ.inj (card_eq_of_cell_eq hd₁)
      exact ⟨ℓ, rfl, u, .single d₀ ((P ℓ).lowerGet u) (hγ ▸ hs') fun h ↦
          let ⟨a, s, hs, hγa, hd₀a, _⟩ := hsim.v_bad hV huW' hpW' (hγ ▸ h)
          hnot a ⟨s, hs⟩ hd₀a (congrArg some hγa),
        ⟨(γ, d₁.val), List.mem_cons_self .., hℓU⟩, congrArg some hγ.symm⟩
    · let hpS := hpW'.resolve_right fun h ↦ hpU' (Set.mem_iUnion.mp h)
      obtain ⟨ℓ, rfl, u, T', ⟨p, hpR, hpU⟩, _⟩ := hsim.excVis hV r' (let ⟨j, p, hp, hU⟩ := hex
        ⟨j, p, (List.mem_cons.mp hp).resolve_left fun h ↦ hpU' ⟨j, h ▸ hU⟩, hU⟩) fun a _ hd₁ ↦
        (hpS.2 (Set.mem_iUnion.mpr ⟨a, hd₁ ▸ (P a).prd_of_r hV.1 (hsim.2.1 a).1
          (hd₁ ▸ hpS.1)⟩)).elim
      exact ⟨ℓ, rfl, u, .consCell ⟨γ, Nat.succ.inj (hc'.symm.trans d₀.property)⟩ hs' (fun h ↦
        let ⟨a, _, _, _, _, hU⟩ := hsim.v_bad hV huW' hpW' h; hpU' ⟨a, hU⟩) hpS.1 T',
        ⟨p, .tail _ hpR, hpU⟩, rfl⟩

/-- Hersh's simultaneous cancellation theorem: simultaneously reversing an acyclic family of
Forman cancellable critical pairs preserves `IsGradientVectorField`. -/
theorem isGradientVectorField_simultaneousCancel [Finite J] (hV : K.IsGradientVectorField V)
    (hsim : K.IsSimultaneouslyCancellable V deg σ τ) :
    K.IsGradientVectorField (K.simultaneousCancel V hsim) := by
  classical
  let P := hsim.uTraj; let W := hsim.simC; have hdvd := hsim.sim_dvd hV
  refine ⟨hdvd, fun {q} β Q ↦ by_contra fun hne ↦ ?_⟩
  let Vis : Set J := {i | ∃ p ∈ Q.stepPairs, p ∈ (P i).unpairedSet}
  have hex : ∃ i₀, i₀ ∈ Vis := by_contra fun hn ↦
    let rec pureV {d} {b₀ b₁ : K.RealizationCell d} : ∀ (T : K.Trajectory W b₀ b₁), (∀ j, ∀ p ∈
        T.stepPairs, p ∉ (P j).unpairedSet) → ∃ R : K.Trajectory V b₀ b₁, R.length = T.length
      | .nil, _ => ⟨.nil, rfl⟩ | .cons α hs hc huW hpW r, hno =>
        let ⟨R, hlR⟩ := pureV r fun j p hp ↦ hno j p (.tail _ hp)
        let hnU (j) : (α, _) ∉ (P j).unpairedSet := hno j _ (List.mem_cons_self ..)
        ⟨.cons α hs hc (fun hα ↦ let ⟨a, _, _, _, _, hU⟩ := hsim.v_bad hV huW hpW hα; hnU a hU)
          (hpW.elim And.left fun h ↦ let ⟨j, hj⟩ := Set.mem_iUnion.mp h; absurd hj (hnU j))
          R, congrArg (· + 1) hlR⟩
    (pureV Q fun _ _ h hU ↦ hn ⟨_, _, h, hU⟩).elim fun R e ↦ hne (e.symm.trans (hV.2 β R))
  have hstep {i : J} (hi : i ∈ Vis) : ∃ ℓ ∈ Vis, ℓ ≠ i ∧
      ∃ h : deg i = deg ℓ, Nonempty (K.StepTrajectory V (σ i) (h ▸ τ ℓ)) := by
    let ⟨_, h₁, h₂⟩ := hi; obtain ⟨rfl, u₀, c, Q₁, Q₂, hs, hu, hsp⟩ := hsim.splitW_unpaired Q h₁ h₂
    let pl : K.FacePair := (((P i).lowerGet u₀).val, ((P i).upperGet u₀).val)
    have hpU₀ : pl ∈ (P i).unpairedSet := (P i).mem_unp.mpr ⟨u₀, rfl⟩
    let Qrot := Q₂.append (Q₁.append (.cons ((P i).lowerGet u₀).val hs (c.property.trans
        (congrArg (· + 1)
      ((P i).lowerGet u₀).property.symm)) hu (.inr (Set.mem_iUnion.mpr ⟨i, hpU₀⟩)) .nil))
    let rec hsub_vis {b₀ b₁ : K.RealizationCell (deg i + 1)} : ∀ (T : K.Trajectory W b₀ b₁)
        {s₀ : Fin ((P i).length + 1)}, (∀ p ∈ T.stepPairs, p ∈ Q.stepPairs) → T.stepPairs.getLast? =
        some pl → b₀ = (P i).upperGet s₀ → b₁ = (P i).upperGet u₀ → s₀.val ≤ u₀.val →
        ∃ ℓ ∈ Vis, ℓ ≠ i ∧ ∃ h : deg i = deg ℓ, Nonempty (K.StepTrajectory V (σ i) (h ▸ τ ℓ))
      | .nil, _, _, hlast, _, _, _ => by cases hlast
      | .cons (β₁ := c₁) α hs hc huW hpW r, ⟨s₀, hs₀Lt⟩, hsubT, hlast, hb₀, hb₁, hle => by
        by_cases hrev : ∃ _ : 0 < s₀,
            α = ((P i).lowerGet ⟨s₀ - 1, by omega⟩).val ∧ c₁ = (P i).upperGet ⟨s₀ - 1, by omega⟩
        · obtain ⟨hs0, _, hc₁⟩ := hrev; have hlast' : r.stepPairs.getLast? = some pl := by
            cases r <;> [exact absurd (Fin.mk.inj ((P i).up_inj hV (hc₁.symm.trans hb₁)))
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hs0 one_pos) hle)); exact hlast]
          exact hsub_vis r (fun _ hp ↦ hsubT _ (.tail _ hp)) hlast' hc₁ hb₁
            ((Nat.sub_le s₀ 1).trans hle)
        · cases hb₀; let s : Fin (P i).length.succ := ⟨s₀, hs₀Lt⟩
          have hnot (j) (t : Fin (P j).length) (hu : ((P i).upperGet s).val =
              ((P j).upperGet t.succ).val) : some α ≠ some ((P j).lowerGet t.castSucc).val := by
            obtain rfl : j = i := by_contra fun hij ↦ Set.disjoint_left.mp
              (hsim.pairwise_disjoint_allFacesSet hV hij) ((P j).mem_all.mpr (.inl ⟨t.succ,
                hu.symm⟩)) ((P i).mem_all.mpr (.inl ⟨s, rfl⟩))
            obtain rfl : s₀ = t.val + 1 := Fin.mk.inj ((P j).up_inj hV (Subtype.ext hu))
            exact fun hα ↦ let hα' := Option.some.inj hα; hrev ⟨Nat.succ_pos t.val, hα',
              Subtype.ext (hdvd.eq_of_mem_left hpW (.inr (Set.mem_iUnion.mpr ⟨j, (P j).mem_unp.mpr
                ⟨t.castSucc, Prod.ext hα' rfl⟩⟩)))⟩
          obtain ⟨ℓ, hd, u, E, ⟨p, hpS, hpU⟩, hhd⟩ := hsim.excVis hV (.cons α hs hc huW hpW r)
            ⟨i, pl, List.mem_of_getLast? hlast, hpU₀⟩ hnot; refine ⟨ℓ, ⟨p, hsubT p hpS, hpU⟩, ?_⟩
          by_cases heq : i = ℓ
          · subst heq; exfalso; let Pa := P i; obtain ⟨tail, hthd⟩ := Pa.tail_st E
            by_cases hus : u.val < s.val
            · have hu_lt : u.val < Pa.length := Nat.lt_of_lt_of_le hus (Nat.le_of_lt_succ s.isLt)
              obtain ⟨seg⟩ := Pa.init.exists_seg (Nat.le_of_lt_succ s.isLt) (Nat.succ_le_of_lt hus)
              have hpV : ((Pa.lowerGet u).val, (Pa.upperGet ⟨u.val +
                  1, Nat.succ_lt_succ hu_lt⟩).val) ∈
                  V := Pa.pairedSet_subset (Pa.mem_prd.mpr ⟨u.val, hu_lt, rfl⟩)
              have seg' : K.Trajectory V (Pa.upperGet ⟨u.val + 1, by omega⟩) (Pa.upperGet s) := seg
              have hcz := hV.2 _ (E.init.append (.consCell (Pa.lowerGet u) E.subset_last
                E.unpaired_last hpV seg'))
              rw [Trajectory.length_append, Trajectory.length_consCell] at hcz; omega
            · have hl : (Pa.prefixTrajectory s).lowerFaces.length = s.val := by simp
              have hsr : (Pa.lowerFaces.drop s.val).head? = some (Pa.lowerGet s).val := by
                rw [List.head?_drop, List.getElem?_eq_getElem (Pa.st_len_lo ▸ s.isLt)]; rfl
              have hPeq := congrArg (·.lowerFaces)
                ((hsim.2.1 i).eq_uniqueTrajectory ((Pa.prefixTrajectory s).appendStep tail))
              rw [← hPeq, StepTrajectory.st_lo_app, ← hl, List.drop_left, hthd, hhd] at hsr
              exact huW (.inr (Set.mem_iUnion.mpr ⟨i, Pa.mem_unp.mpr ⟨s, Prod.ext
                (Option.some.inj hsr) rfl⟩⟩))
          · obtain ⟨S_b, _⟩ := (P ℓ).tail_st E; refine ⟨Ne.symm heq, hd, (fun {d₁ d₂} (h : d₁ = d₂)
              {c₁ c₂ : K.RealizationCell (d₁ + 1)} {t₂ : K.RealizationCell d₂}
              (T : K.Trajectory V c₁ c₂) (S : K.StepTrajectory V (h ▸ c₂) t₂) ↦
              (by cases h; exact ⟨T.appendStep S⟩ : Nonempty (K.StepTrajectory V c₁ (h ▸ t₂))))
              hd ((P i).prefixTrajectory s) S_b⟩
    have hQr : Qrot.stepPairs = Q₂.stepPairs ++ (Q₁.stepPairs ++ [pl]) := by
      dsimp only [Qrot]; rw [Trajectory.stepPairs_append, Trajectory.stepPairs_append]; rfl
    refine hsub_vis Qrot (fun p hp ↦ ?_) (by rw [hQr]; simp) rfl rfl le_rfl
    rw [hQr] at hp; rw [hsp]; simpa [or_comm, or_left_comm, or_assoc] using hp
  let nxt (j : J) : J := if hj : j ∈ Vis then (hstep hj).choose else j
  have hnxt {j} (hj : j ∈ Vis) := (dite_eq_left hj : nxt j = _).symm ▸ (hstep hj).choose_spec
  obtain ⟨i₀, hi₀⟩ := hex; let rec hit : ∀ k : ℕ, nxt^[k] i₀ ∈ Vis
    | 0 => hi₀ | k + 1 => (Function.iterate_succ_apply' nxt k i₀).symm ▸ (hnxt (hit k)).1
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (nxt^[·] i₀)
  obtain ⟨x₀, hx₀, d, hd, hper⟩ : ∃ x₀ ∈ Vis, ∃ d > 0, Function.IsPeriodicPt nxt d x₀ := by
    rcases hab.lt_or_gt with h | h <;> exact ⟨_, hit _, _, Nat.sub_pos_of_lt h,
      (Function.iterate_add_apply nxt _ _ i₀).symm.trans ((congrArg (nxt^[·] i₀)
        (Nat.sub_add_cancel h.le)).trans (by first | exact heq.symm | exact heq))⟩
  let S := Function.ptsOfPeriod nxt d; have hbij := Function.bijOn_ptsOfPeriod nxt hd
  let f (j : J) : J := if j ∈ S then nxt j else j
  refine hsim.2.2 ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y hxy ↦ by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp only [f, hx, hy, ↓reduceIte] at hxy
    exacts [hbij.injOn hx hy hxy, absurd (hxy ▸ hbij.mapsTo hx) hy,
      absurd (hxy.symm ▸ hbij.mapsTo hy) hx, hxy]), fun h1 ↦ (hnxt hx₀).2.1
    ((ite_eq_left (show x₀ ∈ S from hper) : f x₀ = nxt x₀).symm.trans
      (Equiv.Perm.ext_iff.mp h1 x₀)), fun j ↦ ?_⟩
  have aux {y} (e : y = f j) (h : ∃ h : deg j = deg y, Nonempty (K.StepTrajectory V (σ j)
      (h ▸ τ y))) : ∃ h : deg j = deg (f j), Nonempty (K.StepTrajectory V (σ j) (h ▸ τ (f j))) := by
    cases e; exact h
  exact if hj : j ∈ S then if hjV : j ∈ Vis then aux ((ite_eq_left hj).trans (dite_eq_left
    hjV)).symm (hstep hjV).choose_spec.2.2 else aux ((ite_eq_left hj).trans (dite_eq_right
      hjV)).symm ⟨rfl, ⟨hsim.uTraj j⟩⟩ else aux (ite_eq_right hj).symm ⟨rfl, ⟨hsim.uTraj j⟩⟩
end IsSimultaneouslyCancellable
/-- Constant-degree specialization of `IsSimultaneouslyCancellable`. -/
theorem isSimultaneouslyCancellable_const_iff {J : Type w} {k : ℕ}
    {σ : J → K.RealizationCell (k + 1)} {τ : J → K.RealizationCell k} :
    K.IsSimultaneouslyCancellable V (fun _ ↦ k) σ τ ↔
      (∀ j : J, K.IsCancellablePair V (σ j) (τ j)) ∧
        ¬ ∃ π : Equiv.Perm J, π ≠ 1 ∧ ∀ j : J, Nonempty (K.StepTrajectory V (σ j) (τ (π j))) := by
  have hd : Disjoint (Set.range fun j ↦ (σ j).val) (Set.range fun j ↦ (τ j).val) :=
    Set.disjoint_left.mpr fun _ ⟨_, hi⟩ ⟨_, hℓ⟩ ↦
      absurd (card_eq_of_cell_eq (hi.trans hℓ.symm)) (by omega)
  simp [IsSimultaneouslyCancellable, hd]
namespace IsCancellablePair
variable {k : ℕ} {σ₀ : K.RealizationCell (k + 1)} {τ₀ : K.RealizationCell k}
/-- Forman single-pair cancellation: cancelling `(σ₀, τ₀)` preserves `IsGradientVectorField`. -/
theorem isGradientVectorField_cancelPair (hV : K.IsGradientVectorField V)
    (hpair : K.IsCancellablePair V σ₀ τ₀) : K.IsGradientVectorField (K.cancelPair V hpair) :=
  have hsim : K.IsSimultaneouslyCancellable V (fun _ : Unit ↦ k) (fun _ ↦ σ₀) (fun _ ↦ τ₀) :=
    isSimultaneouslyCancellable_const_iff.mpr ⟨fun _ ↦ hpair, fun ⟨_, hne, _⟩ ↦ hne (by ext)⟩
  (show K.simultaneousCancel V hsim = K.cancelPair V hpair by ext; simp [simultaneousCancel,
    cancelPair, reverseAlong, hpair.eq_uniqueTrajectory (hsim.cancellable ()).uniqueTrajectory]) ▸
    hsim.isGradientVectorField_simultaneousCancel hV

/-- Critical-face characterization after single-pair cancellation. -/
theorem isCritical_cancelPair_iff (hpair : K.IsCancellablePair V σ₀ τ₀) (γ : Face K) :
    K.IsFieldCritical (K.cancelPair V hpair) γ ↔ K.IsFieldCritical V γ ∧ γ ≠ σ₀.val ∧ γ ≠ τ₀.val :=
  isCritical_reverseAlong_iff hpair.uniqueTrajectory γ

/-- Critical-cell bijection in degrees `q ≠ k, k + 1` after single-pair cancellation. -/
def criticalCellEquivOfNe (hpair : K.IsCancellablePair V σ₀ τ₀) {q : ℕ} (hq₁ : q ≠ k)
    (hq₂ : q ≠ k + 1) : K.FieldCriticalCell (K.cancelPair V hpair) q ≃ K.FieldCriticalCell V q :=
  ⟨fun c ↦ ⟨c.val, ((hpair.isCritical_cancelPair_iff c.val.val).mp c.property).1⟩, fun c ↦ ⟨c.val,
    (hpair.isCritical_cancelPair_iff c.val.val).mpr ⟨c.property, fun h ↦ absurd
        ((c.val.property.symm.trans
      (congrArg (·.val.card) h)).trans σ₀.property) (by omega), fun h ↦ absurd
          ((c.val.property.symm.trans
      (congrArg (·.val.card) h)).trans τ₀.property) (by omega)⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Critical `(k + 1)`-cell bijection removing `σ₀` after single-pair cancellation. -/
def criticalCellUpperEquiv (hpair : K.IsCancellablePair V σ₀ τ₀) :
    K.FieldCriticalCell (K.cancelPair V hpair) (k + 1) ≃ {c : K.FieldCriticalCell V (k +
        1) // c.val ≠
      σ₀} :=
  ⟨fun c ↦ ⟨⟨c.val, ((hpair.isCritical_cancelPair_iff c.val.val).mp c.property).1⟩, fun h ↦
      ((hpair.isCritical_cancelPair_iff c.val.val).mp c.property).2.1 (congrArg Subtype.val h)⟩,
   fun c ↦ ⟨c.val.val, (hpair.isCritical_cancelPair_iff _).mpr ⟨c.val.property, fun h ↦ c.property
       (Subtype.ext h),
     fun h ↦ absurd ((c.val.val.property.symm.trans (congrArg (·.val.card) h)).trans τ₀.property)
         (by omega)⟩⟩,
   fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Critical `k`-cell bijection removing `τ₀` after single-pair cancellation. -/
def criticalCellLowerEquiv (hpair : K.IsCancellablePair V σ₀ τ₀) :
    K.FieldCriticalCell (K.cancelPair V hpair) k ≃ {c : K.FieldCriticalCell V k // c.val ≠ τ₀} :=
  ⟨fun c ↦ ⟨⟨c.val, ((hpair.isCritical_cancelPair_iff c.val.val).mp c.property).1⟩, fun h ↦
      ((hpair.isCritical_cancelPair_iff c.val.val).mp c.property).2.2 (congrArg Subtype.val h)⟩,
   fun c ↦ ⟨c.val.val, (hpair.isCritical_cancelPair_iff c.val.val.val).mpr ⟨c.val.property,
      fun h ↦ absurd ((c.val.val.property.symm.trans (congrArg
          (·.val.card) h)).trans σ₀.property) (by omega),
      fun h ↦ c.property (Subtype.ext h)⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Off-degree (`q ≠ k`) step-trajectory bijection between `K.cancelPair V hpair` and `V`. -/
def stepTrajectoryEquivOfNe (hpair : K.IsCancellablePair V σ₀ τ₀) {q : ℕ} (hq : q ≠ k)
    (β : K.RealizationCell (q + 1)) (α : K.RealizationCell q) :
    K.StepTrajectory (K.cancelPair V hpair) β α ≃ K.StepTrajectory V β α := StepTrajectory.equivOfEq
  (fun _ _ ↦ mem_reverseAlong_iff_of_card_ne hpair.uniqueTrajectory (by omega)) β α

/-- `IsCancellablePair.stepTrajectoryEquivOfNe` preserves algebraic trajectory weights. -/
@[simp] theorem weight_stepTrajectoryEquivOfNe [LinearOrder ι] (R : Type v) [Ring R]
    (hpair : K.IsCancellablePair V σ₀ τ₀) {q : ℕ} (hq : q ≠ k) (β : K.RealizationCell (q + 1))
    (α : K.RealizationCell q) (S : K.StepTrajectory (K.cancelPair V hpair) β α) :
    (hpair.stepTrajectoryEquivOfNe hq β α S).weight R = S.weight R :=
  StepTrajectory.weight_equivOfEq R _ β α S
end IsCancellablePair
private abbrev K3 : AbstractSimplicialComplex (Fin 3) := ⊤

private def cell3 (q : ℕ) (s : Finset (Fin 3)) (h : s.Nonempty := by decide)
    (hc : s.card = q + 1 := by decide) : K3.RealizationCell q :=
  ⟨⟨s, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr h⟩, hc⟩

private theorem single_unique_empty {k : ℕ} {σ : K.RealizationCell (k + 1)}
    {τ : K.RealizationCell k} (hs : τ.val.val ⊆ σ.val.val) : K.IsCancellablePair ∅ σ τ :=
  ⟨K.isFieldCritical_empty σ.val, K.isFieldCritical_empty τ.val, .single σ τ hs
      (Set.notMem_empty _),
    fun | ⟨_, .nil, _, _⟩ => rfl | ⟨_, .cons _ _ _ _ hp _, _, _⟩ => False.elim hp⟩

/-- Positive `Fin 3` witness: two cancellable pairs yielding a nonempty gradient field. -/
theorem exists_isSimultaneouslyCancellable_fin_three :
    ∃ (σ : Fin 2 → (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 1)
      (τ : Fin 2 → (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 0)
      (hsim : (⊤ : AbstractSimplicialComplex (Fin 3)).IsSimultaneouslyCancellable ∅ (fun _ ↦ 0)
        σ τ), ((⊤ : AbstractSimplicialComplex (Fin 3)).simultaneousCancel ∅ hsim).Nonempty ∧
        (⊤ : AbstractSimplicialComplex (Fin 3)).IsGradientVectorField
          ((⊤ : AbstractSimplicialComplex (Fin 3)).simultaneousCancel ∅ hsim) := by
  let σ : Fin 2 → K3.RealizationCell 1 := ![cell3 1 {0, 1}, cell3 1 {1, 2}]
  let τ : Fin 2 → K3.RealizationCell 0 := ![cell3 0 {0}, cell3 0 {2}]
  have hsim : K3.IsSimultaneouslyCancellable ∅ (fun _ ↦ 0) σ τ := by
    rw [isSimultaneouslyCancellable_const_iff]
    refine ⟨fun j ↦ by fin_cases j <;> exact single_unique_empty (by decide), fun ⟨π, hne, hs⟩ ↦ ?_⟩
    obtain ⟨_, init, hsub, _⟩ := (hs 0).some
    rw [(by decide : ∀ p : Equiv.Perm (Fin 2), p ≠ 1 → p 0 = 1) π hne] at hsub
    cases init with | nil => exact absurd hsub (by decide) | cons _ _ _ _ hp _ => exact hp
  exact ⟨σ, τ, hsim, ⟨((τ 0).val, (σ 0).val), .inr (Set.mem_iUnion.mpr ⟨0,
    (hsim.2.1 0).eq_uniqueTrajectory (.single _ _ (by decide) (by simp)) ▸ List.Mem.head _⟩)⟩,
    hsim.isGradientVectorField_simultaneousCancel K3.isGradientVectorField_empty⟩

/-- Negative `Fin 3` witness: three individually cancellable pairs forming a `3`-cycle. -/
theorem exists_cancellable_not_isSimultaneouslyCancellable_fin_three :
    ∃ (σ : Fin 3 → (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 1)
      (τ : Fin 3 → (⊤ : AbstractSimplicialComplex (Fin 3)).RealizationCell 0),
      Function.Injective σ ∧ Function.Injective τ ∧
        (∀ j : Fin 3, (⊤ : AbstractSimplicialComplex (Fin 3)).IsCancellablePair ∅ (σ j) (τ j)) ∧
        ¬ (⊤ : AbstractSimplicialComplex (Fin 3)).IsSimultaneouslyCancellable ∅
          (fun _ ↦ 0) σ τ := by
  let σ : Fin 3 → K3.RealizationCell 1 := ![cell3 1 {0, 1}, cell3 1 {1, 2}, cell3 1 {0, 2}]
  let τ : Fin 3 → K3.RealizationCell 0 := ![cell3 0 {0}, cell3 0 {1}, cell3 0 {2}]
  refine ⟨σ, τ, .of_comp (f := fun x : K3.RealizationCell _ ↦ x.val.val) (by decide),
    .of_comp (f := fun x : K3.RealizationCell _ ↦ x.val.val) (by decide),
    fun j ↦ by fin_cases j <;> exact single_unique_empty (by decide), fun hsim ↦
      (isSimultaneouslyCancellable_const_iff.mp hsim).2 ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1),
        fun h1 ↦ absurd (Equiv.Perm.ext_iff.mp h1 0) (by decide), fun j ↦ by
          fin_cases j <;> exact ⟨.single _ _ (by decide) (Set.notMem_empty _)⟩⟩⟩
end AbstractSimplicialComplex
