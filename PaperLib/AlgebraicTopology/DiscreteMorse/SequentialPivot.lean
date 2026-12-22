module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Trajectory

/-!
# Sequential Vertex-Pivot Discrete Vector Fields and Acyclicity

Single-vertex pivot extensions and sequential vertex-pivot discrete vector fields on abstract
simplicial complexes, universal gradient acyclicity of sequential vertex pivots, critical-simplex
characterizations, full-simplex cone-collapse and boundary-sphere critical witnesses, and
computable `Finset` counterparts on finite complexes.

## Main declarations

- `AbstractSimplicialComplex.pivotPairs`, `pivotStep`, `IsDiscreteVectorField.pivotStep`,
  `sequentialPivot`, `isDiscreteVectorField_sequentialPivot`,
  `isGradientVectorField_sequentialPivot`.
- `AbstractSimplicialComplex.isCritical_pivotStep_iff`,
  `isCritical_top_sequentialPivot_singleton_iff`, `uniqueCriticalCellTopSequentialPivotSingleton`,
  `isCritical_boundary_sequentialPivot_singleton_iff`.
- `AbstractSimplicialComplex.criticalFacesFinset`, `pivotPairsFinset`, `pivotStepFinset`,
  `sequentialPivotFinset`, and coercion compatibility theorems.

## References

* Anupam Mondal, Sajal Mukherjee, Pritam Chandra Pramanik, *Cancellation of a critical pair in
  discrete Morse theory and its effect on (co)boundary operators*, arXiv:2502.06520 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section
open TauCeti.SetLike (Face)
universe u
namespace AbstractSimplicialComplex
/-! ### 1. Single-vertex pivot extensions and sequential vertex-pivot vector fields -/
section PivotStep
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}
/-- New codimension-one face pairs `(α, β)` added when pivoting `V` on `K` along `p`: pairs of
`V`-critical faces `α, β` of `K` with `p ∉ α` and `(β : Set ι) = (α : Set ι) ∪ {p}`. -/
def pivotPairs (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (p : ι) : Set K.FacePair :=
  {pair | p ∉ pair.1.val ∧ (pair.2.val : Set ι) = (pair.1.val : Set ι) ∪ {p} ∧
    K.IsFieldCritical V pair.1 ∧ K.IsFieldCritical V pair.2}

theorem pivotPairs_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (p : ι) :
    K.pivotPairs V p =
      {pair | p ∉ pair.1.val ∧ (pair.2.val : Set ι) = (pair.1.val : Set ι) ∪ {p} ∧
        K.IsFieldCritical V pair.1 ∧ K.IsFieldCritical V pair.2} := rfl

@[simp, grind =] theorem mem_pivotPairs_iff {p : ι} {pair : K.FacePair} :
    pair ∈ K.pivotPairs V p ↔
      p ∉ pair.1.val ∧ (pair.2.val : Set ι) = (pair.1.val : Set ι) ∪ {p} ∧
        K.IsFieldCritical V pair.1 ∧ K.IsFieldCritical V pair.2 := Iff.rfl

/-- Characterization of `K.pivotPairs V p` via `insert p` under `[DecidableEq ι]`. -/
theorem mem_pivotPairs_insert_iff [DecidableEq ι] {p : ι} {pair : K.FacePair} :
    pair ∈ K.pivotPairs V p ↔ p ∉ pair.1.val ∧ pair.2.val = insert p pair.1.val ∧
      K.IsFieldCritical V pair.1 ∧ K.IsFieldCritical V pair.2 := by
  refine and_congr_right' (and_congr_left' ?_)
  rw [← Finset.coe_inj, Finset.coe_insert, Set.insert_eq, Set.union_comm]

/-- Characterization of `K.pivotPairs V p` via `pair.1.val ∪ {p}` under `[DecidableEq ι]`. -/
theorem mem_pivotPairs_union_iff [DecidableEq ι] {p : ι} {pair : K.FacePair} :
    pair ∈ K.pivotPairs V p ↔ p ∉ pair.1.val ∧ pair.2.val = pair.1.val ∪ {p} ∧
      K.IsFieldCritical V pair.1 ∧ K.IsFieldCritical V pair.2 := by
  refine and_congr_right' (and_congr_left' ?_)
  rw [← Finset.coe_inj, Finset.coe_union, Finset.coe_singleton]

theorem mem_snd_of_mem_pivotPairs {p : ι} {α β : Face K} (h : (α, β) ∈ K.pivotPairs V p) :
    p ∈ β.val := by
  have hp : p ∈ (β.val : Set ι) := by rw [h.2.1]; exact Or.inr rfl
  exact hp

theorem subset_of_mem_pivotPairs {p : ι} {α β : Face K} (h : (α, β) ∈ K.pivotPairs V p) :
    α.val ⊆ β.val := by rw [← Finset.coe_subset, h.2.1]; exact Set.subset_union_left

theorem card_snd_of_mem_pivotPairs {p : ι} {α β : Face K} (h : (α, β) ∈ K.pivotPairs V p) :
    β.val.card = α.val.card + 1 := by
  classical
  obtain ⟨hp, hins, _, _⟩ := (mem_pivotPairs_insert_iff (pair := (α, β))).mp h
  rw [hins, Finset.card_insert_of_notMem hp]

/-- Existing pairs in `V` are disjoint from newly added pivot pairs `K.pivotPairs V p`. -/
theorem disjoint_pivotPairs (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (p : ι) :
    Disjoint V (K.pivotPairs V p) :=
  Set.disjoint_left.mpr fun _ hxV hxp ↦ hxp.2.2.1.not_mem_left hxV

/-- Single-vertex pivot extension `V ∪ K.pivotPairs V p` of a face-pair set `V` along `p`. -/
def pivotStep (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (p : ι) : Set K.FacePair :=
  V ∪ K.pivotPairs V p

theorem pivotStep_def (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (p : ι) :
    K.pivotStep V p = V ∪ K.pivotPairs V p := rfl

@[simp, grind =] theorem mem_pivotStep_iff {p : ι} {pair : K.FacePair} :
    pair ∈ K.pivotStep V p ↔ pair ∈ V ∨ pair ∈ K.pivotPairs V p := Iff.rfl

theorem subset_pivotStep (K : AbstractSimplicialComplex ι) (V : Set K.FacePair) (p : ι) :
    V ⊆ K.pivotStep V p := Set.subset_union_left

theorem pivotPairs_subset_pivotStep (K : AbstractSimplicialComplex ι) (V : Set K.FacePair)
    (p : ι) : K.pivotPairs V p ⊆ K.pivotStep V p := Set.subset_union_right

private theorem not_mem_incident_of_pivot {p : ι} {x y : K.FacePair} {γ : Face K}
    (hx : x ∈ V) (hxγ : x.1 = γ ∨ x.2 = γ) (hy : y ∈ K.pivotPairs V p)
    (hyγ : y.1 = γ ∨ y.2 = γ) : False := by
  have hc : K.IsFieldCritical V γ := by rcases hyγ with rfl | rfl; exacts [hy.2.2.1, hy.2.2.2]
  rcases hxγ with rfl | rfl; exacts [hc.not_mem_left hx, hc.not_mem_right hx]

/-- Extending a Forman discrete vector field `V` by a single vertex pivot `p` yields a discrete
vector field `K.pivotStep V p`. -/
theorem IsDiscreteVectorField.pivotStep (hV : K.IsDiscreteVectorField V) (p : ι) :
    K.IsDiscreteVectorField (K.pivotStep V p) := by
  classical
  have hV' := isDiscreteVectorField_iff.mp hV
  refine isDiscreteVectorField_iff.mpr ⟨fun x hx ↦ ?_, fun γ x hx y hy ↦ ?_⟩
  · rcases hx with hxV | hxp
    · exact hV'.1 x hxV
    · exact ⟨K.subset_of_mem_pivotPairs hxp, K.card_snd_of_mem_pivotPairs hxp⟩
  · rcases hx.1 with hxV | hxp <;> rcases hy.1 with hyV | hyp
    · exact hV'.2 γ ⟨hxV, hx.2⟩ ⟨hyV, hy.2⟩
    · exact False.elim (not_mem_incident_of_pivot hxV hx.2 hyp hy.2)
    · exact False.elim (not_mem_incident_of_pivot hyV hy.2 hxp hx.2)
    · obtain ⟨hpx, hinsx, _, _⟩ := mem_pivotPairs_insert_iff.mp hxp
      obtain ⟨hpy, hinsy, _, _⟩ := mem_pivotPairs_insert_iff.mp hyp
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with h1 | h2
      · exact Prod.ext h1.symm (Subtype.ext (hinsx.trans (h1 ▸ hinsy.symm)))
      · exact False.elim (hpx (h2 ▸ K.mem_snd_of_mem_pivotPairs hyp))
      · exact False.elim (hpy (h1 ▸ K.mem_snd_of_mem_pivotPairs hxp))
      · refine Prod.ext (Subtype.ext ?_) h2.symm
        have heq : insert p x.1.val = insert p y.1.val := hinsx.symm.trans (h2.symm ▸ hinsy)
        simpa [Finset.erase_insert hpx, Finset.erase_insert hpy] using
          congrArg (fun s : Finset ι ↦ s.erase p) heq

/-- Iterating `K.pivotStep` along any list of pivot vertices preserves `IsDiscreteVectorField`. -/
theorem IsDiscreteVectorField.foldl_pivotStep (hV : K.IsDiscreteVectorField V) (ps : List ι) :
    K.IsDiscreteVectorField (ps.foldl K.pivotStep V) := by
  induction ps generalizing V with | nil => exact hV | cons p ps ih => exact ih (hV.pivotStep p)

/-- Sequential vertex-pivot discrete vector field obtained by folding `K.pivotStep` from `∅` along
an ordered list of pivot vertices `ps : List ι`. -/
def sequentialPivot (K : AbstractSimplicialComplex ι) (ps : List ι) : Set K.FacePair :=
  ps.foldl K.pivotStep ∅

theorem sequentialPivot_def (K : AbstractSimplicialComplex ι) (ps : List ι) :
    K.sequentialPivot ps = ps.foldl K.pivotStep ∅ := rfl

@[simp, grind =] theorem sequentialPivot_nil (K : AbstractSimplicialComplex ι) :
    K.sequentialPivot [] = ∅ := rfl

@[simp, grind =] theorem sequentialPivot_cons (K : AbstractSimplicialComplex ι) (p : ι)
    (ps : List ι) : K.sequentialPivot (p :: ps) = ps.foldl K.pivotStep (K.pivotStep ∅ p) := rfl

theorem sequentialPivot_singleton (K : AbstractSimplicialComplex ι) (p : ι) :
    K.sequentialPivot [p] = K.pivotStep ∅ p := rfl

theorem sequentialPivot_append (K : AbstractSimplicialComplex ι) (ps₁ ps₂ : List ι) :
    K.sequentialPivot (ps₁ ++ ps₂) = ps₂.foldl K.pivotStep (K.sequentialPivot ps₁) :=
  List.foldl_append

theorem sequentialPivot_append_singleton (K : AbstractSimplicialComplex ι) (ps : List ι) (p : ι) :
    K.sequentialPivot (ps ++ [p]) = K.pivotStep (K.sequentialPivot ps) p := by
  rw [sequentialPivot_append, List.foldl_cons, List.foldl_nil]

theorem subset_sequentialPivot_append (K : AbstractSimplicialComplex ι) (ps₁ ps₂ : List ι) :
    K.sequentialPivot ps₁ ⊆ K.sequentialPivot (ps₁ ++ ps₂) := by
  rw [sequentialPivot_append]; generalize K.sequentialPivot ps₁ = W
  induction ps₂ generalizing W with
  | nil => exact Set.Subset.rfl
  | cons p ps ih => exact (K.subset_pivotStep W p).trans (ih (K.pivotStep W p))

/-- Stepwise recurrence for prefix stages `K.sequentialPivot (ps.take (s + 1))`. -/
theorem sequentialPivot_take_succ (K : AbstractSimplicialComplex ι) (ps : List ι) {s : ℕ}
    (hs : s < ps.length) :
    K.sequentialPivot (ps.take (s + 1)) = K.pivotStep (K.sequentialPivot (ps.take s)) ps[s] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hs, Option.toList_some,
    sequentialPivot_append_singleton]

/-- Prefix stages `s ↦ K.sequentialPivot (ps.take s)` form a monotone sequence of sets. -/
theorem sequentialPivot_take_mono (K : AbstractSimplicialComplex ι) (ps : List ι) :
    Monotone fun s ↦ K.sequentialPivot (ps.take s) :=
  monotone_nat_of_le_succ fun s ↦ by
    by_cases hs : s < ps.length
    · rw [K.sequentialPivot_take_succ ps hs]; exact K.subset_pivotStep _ _
    · have hle : ps.length ≤ s := Nat.le_of_not_lt hs
      rw [List.take_of_length_le hle, List.take_of_length_le (Nat.le_succ_of_le hle)]

/-- Every sequential vertex-pivot set `K.sequentialPivot ps` is a Forman discrete vector field. -/
theorem isDiscreteVectorField_sequentialPivot (K : AbstractSimplicialComplex ι) (ps : List ι) :
    K.IsDiscreteVectorField (K.sequentialPivot ps) :=
  K.isDiscreteVectorField_empty.foldl_pivotStep ps

/-! ### 2. Universal gradient acyclicity of sequential vertex pivots -/

private theorem mem_of_mem_stepPairs {q : ℕ} {β₀ β₁ : K.RealizationCell q}
    (P : K.Trajectory V β₀ β₁) {pair : K.FacePair} (hp : pair ∈ P.stepPairs) : pair ∈ V := by
  induction P with | nil => exact False.elim (List.not_mem_nil hp) | cons _ _ _ _ hpaired _ ih =>
    rcases List.mem_cons.mp hp with rfl | hrest; exacts [hpaired, ih hrest]

private theorem stepPairs_zero_rel {q : ℕ} {β₀ β₁ : K.RealizationCell q}
    (P : K.Trajectory V β₀ β₁) (hpos : 0 < P.stepPairs.length) :
    (P.stepPairs[0]).1.val ⊆ β₀.val.val ∧ β₀.val.val.card = (P.stepPairs[0]).1.val.card + 1 ∧
      ((P.stepPairs[0]).1, β₀.val) ∉ V := by
  cases P with
  | nil => nomatch hpos | cons _ hs hc hu _ _ => exact ⟨hs, hc, hu⟩

private theorem stepPairs_last_snd {q : ℕ} {β₀ β₁ : K.RealizationCell q}
    (P : K.Trajectory V β₀ β₁) (hpos : 0 < P.stepPairs.length) :
    (P.stepPairs[P.stepPairs.length - 1]).2 = β₁.val := by
  induction P with | nil => nomatch hpos | cons _ _ _ _ _ r ih =>
    cases r with | nil => rfl | cons _ _ _ _ _ _ => exact ih (Nat.zero_lt_succ _)

private theorem stepPairs_succ_rel {q : ℕ} {β₀ β₁ : K.RealizationCell q}
    (P : K.Trajectory V β₀ β₁) {i : ℕ} (hi : i + 1 < P.stepPairs.length) :
    (P.stepPairs[i + 1]).1.val ⊆ (P.stepPairs[i]).2.val ∧
      (P.stepPairs[i]).2.val.card = (P.stepPairs[i + 1]).1.val.card + 1 ∧
      ((P.stepPairs[i + 1]).1, (P.stepPairs[i]).2) ∉ V := by
  induction P generalizing i with
  | nil => nomatch hi
  | cons _ _ _ _ _ r ih => cases i with
    | zero => cases r with
      | nil => nomatch hi | cons _ hs hc hu _ _ => exact ⟨hs, hc, hu⟩
    | succ j => exact ih (Nat.succ_lt_succ_iff.mp hi)

private theorem closed_stepPairs_cyclic_rel {q : ℕ} {β₀ : K.RealizationCell q}
    (P : K.Trajectory V β₀ β₀) (hr : 0 < P.stepPairs.length) (i : Fin P.stepPairs.length) :
    let j : ℕ := (i.val + 1) % P.stepPairs.length
    have hj : j < P.stepPairs.length := Nat.mod_lt _ hr
    (P.stepPairs[j]'hj).1.val ⊆ (P.stepPairs[i.val]).2.val ∧
      (P.stepPairs[i.val]).2.val.card = (P.stepPairs[j]'hj).1.val.card + 1 ∧
      ((P.stepPairs[j]'hj).1, (P.stepPairs[i.val]).2) ∉ V := by
  dsimp only; by_cases hlt : i.val + 1 < P.stepPairs.length
  · simp only [Nat.mod_eq_of_lt hlt]; exact stepPairs_succ_rel P hlt
  · have hi_eq : i.val = P.stepPairs.length - 1 := by omega
    simp only [hi_eq, Nat.sub_add_cancel hr, Nat.mod_self, stepPairs_last_snd P hr]
    exact stepPairs_zero_rel P hr

private theorem exists_stage_of_mem_take {ps : List ι} {k : ℕ} (hk : k ≤ ps.length)
    {pair : K.FacePair} (hmem : pair ∈ K.sequentialPivot (ps.take k)) :
    ∃ s : Fin ps.length, s.val < k ∧
      pair ∈ K.pivotPairs (K.sequentialPivot (ps.take s.val)) ps[s] := by
  induction k with
  | zero => simp [sequentialPivot] at hmem
  | succ n ih =>
    have hn : n < ps.length := Nat.lt_of_succ_le hk
    rw [K.sequentialPivot_take_succ ps hn] at hmem; rcases hmem with hprev | hpiv
    · obtain ⟨s, hsk, hs⟩ := ih (Nat.le_of_succ_le hk) hprev; exact ⟨s, Nat.lt_succ_of_lt hsk, hs⟩
    · exact ⟨⟨n, hn⟩, Nat.lt_succ_self n, hpiv⟩

/-- Every sequential vertex-pivot vector field `K.sequentialPivot ps` on an abstract simplicial
complex `K` is a Forman gradient discrete vector field. -/
theorem isGradientVectorField_sequentialPivot (K : AbstractSimplicialComplex ι) (ps : List ι) :
    K.IsGradientVectorField (K.sequentialPivot ps) := by
  classical
  refine ⟨K.isDiscreteVectorField_sequentialPivot ps, fun {q} β₀ P ↦ ?_⟩; by_contra hne
  have hr : 0 < P.stepPairs.length := P.length_stepPairs.symm ▸ Nat.pos_of_ne_zero hne
  have hmemV : ∀ i : Fin P.stepPairs.length, P.stepPairs[i.val] ∈ K.sequentialPivot ps := fun i ↦
    mem_of_mem_stepPairs P (List.getElem_mem _)
  have hexStage : ∀ i : Fin P.stepPairs.length, ∃ s : Fin ps.length,
      P.stepPairs[i.val] ∈ K.pivotPairs (K.sequentialPivot (ps.take s.val)) ps[s] := fun i ↦
    let ⟨s, _, hs⟩ := exists_stage_of_mem_take le_rfl (by simpa using hmemV i); ⟨s, hs⟩
  choose stage hstage using hexStage
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin P.stepPairs.length ↦ (stage i).val) ⟨⟨0, hr⟩, Finset.mem_univ _⟩
  let sStar := stage i₀; let p := ps[sStar]; let VStar := K.sequentialPivot (ps.take sStar.val)
  have hsub_star : K.pivotPairs VStar p ⊆ K.sequentialPivot ps := by
    have h1 : K.pivotPairs VStar p ⊆ K.sequentialPivot (ps.take (sStar.val + 1)) :=
      (K.sequentialPivot_take_succ ps sStar.isLt).symm ▸ K.pivotPairs_subset_pivotStep VStar p
    simpa using h1.trans (K.sequentialPivot_take_mono ps (Nat.succ_le_of_lt sStar.isLt))
  let next (i : Fin P.stepPairs.length) : Fin P.stepPairs.length :=
    ⟨(i.val + 1) % P.stepPairs.length, Nat.mod_lt _ hr⟩
  have hstep_mem : ∀ i : Fin P.stepPairs.length,
      p ∈ (P.stepPairs[i.val]).2.val → p ∈ (P.stepPairs[(next i).val]).1.val := by
    intro i hp_snd; obtain ⟨hsub_ji, hcard_ji, hunp_ji⟩ := closed_stepPairs_cyclic_rel P hr i
    by_contra hp_not_fst
    have hins : (P.stepPairs[i.val]).2.val = insert p (P.stepPairs[(next i).val]).1.val :=
      (Finset.eq_of_subset_of_card_le (Finset.insert_subset hp_snd hsub_ji)
        (by rw [Finset.card_insert_of_notMem hp_not_fst, hcard_ji])).symm
    have hcj := (hstage (next i)).2.2.1.anti
      (K.sequentialPivot_take_mono ps (hmin (next i) (Finset.mem_univ _)))
    have hci := (hstage i).2.2.2.anti (K.sequentialPivot_take_mono ps (hmin i (Finset.mem_univ _)))
    exact hunp_ji (hsub_star (mem_pivotPairs_insert_iff.mpr ⟨hp_not_fst, hins, hcj, hci⟩))
  let idx (t : ℕ) : Fin P.stepPairs.length :=
    ⟨(i₀.val + t) % P.stepPairs.length, Nat.mod_lt _ hr⟩
  have hidx_next (t : ℕ) : next (idx t) = idx (t + 1) :=
    Fin.ext (by dsimp only [next, idx]; rw [Nat.mod_add_mod, Nat.add_assoc])
  have hall_snd (t : ℕ) : p ∈ (P.stepPairs[(idx t).val]).2.val := by
    induction t with
    | zero =>
      rw [show idx 0 = i₀ from Fin.ext (by dsimp [idx]; rw [Nat.mod_eq_of_lt i₀.isLt])]
      exact K.mem_snd_of_mem_pivotPairs (hstage i₀)
    | succ t ih =>
      exact (K.isDiscreteVectorField_sequentialPivot ps).subset_of_mem (hmemV (idx (t + 1)))
        (hidx_next t ▸ hstep_mem (idx t) ih)
  have hp_fst_succ : p ∈ (P.stepPairs[(idx (P.stepPairs.length - 1 + 1)).val]).1.val :=
    hidx_next (P.stepPairs.length - 1) ▸
      hstep_mem (idx (P.stepPairs.length - 1)) (hall_snd (P.stepPairs.length - 1))
  have hidx_r : idx (P.stepPairs.length - 1 + 1) = i₀ := Fin.ext (by
    dsimp only [idx]; rw [Nat.sub_add_cancel hr, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.isLt])
  rw [hidx_r] at hp_fst_succ; exact (hstage i₀).1 hp_fst_succ
end PivotStep

/-! ### 3. Critical-simplex characterizations and cone and sphere witnesses -/

section CriticalCharacterization
variable {ι : Type u} {K : AbstractSimplicialComplex ι} {V : Set K.FacePair}

/-- Characterization of `(K.pivotStep V p)`-critical simplices on `K`. -/
theorem isCritical_pivotStep_iff {p : ι} {γ : Face K} :
    K.IsFieldCritical (K.pivotStep V p) γ ↔ K.IsFieldCritical V γ ∧
      (p ∉ γ.val → ∀ β : Face K, (β.val : Set ι) = (γ.val : Set ι) ∪ {p} →
        ¬ K.IsFieldCritical V β) ∧
      (∀ α : Face K, p ∉ α.val → (γ.val : Set ι) = (α.val : Set ι) ∪ {p} →
        ¬ K.IsFieldCritical V α) := by
  rw [isFieldCritical_iff]; simp only [mem_pivotStep_iff, mem_pivotPairs_iff, not_or]
  refine ⟨fun ⟨hl, hr⟩ ↦ ?_, fun ⟨hc, hup, hdown⟩ ↦ ?_⟩
  · have hc : K.IsFieldCritical V γ := ⟨fun β ↦ (hl β).1, fun α ↦ (hr α).1⟩
    exact ⟨hc, fun hp β hβ hcritβ ↦ (hl β).2 ⟨hp, hβ, hc, hcritβ⟩,
      fun α hp hα hcritα ↦ (hr α).2 ⟨hp, hα, hcritα, hc⟩⟩
  · exact ⟨fun β ↦ ⟨hc.1 β, fun ⟨hp, hβ, _, hcritβ⟩ ↦ hup hp β hβ hcritβ⟩,
      fun α ↦ ⟨hc.2 α, fun ⟨hp, hα, hcritα, _⟩ ↦ hdown α hp hα hcritα⟩⟩

/-- Insert-form characterization of `K.IsFieldCritical (K.pivotStep V p) γ` under
`[DecidableEq ι]`. -/
theorem isCritical_pivotStep_insert_iff [DecidableEq ι] {p : ι} {γ : Face K} :
    K.IsFieldCritical (K.pivotStep V p) γ ↔ K.IsFieldCritical V γ ∧
      (p ∉ γ.val → ∀ hβ : insert p γ.val ∈ K, ¬ K.IsFieldCritical V ⟨insert p γ.val, hβ⟩) ∧
      (p ∈ γ.val → ∀ hα : γ.val.erase p ∈ K, ¬ K.IsFieldCritical V ⟨γ.val.erase p, hα⟩) := by
  rw [isCritical_pivotStep_iff]; refine and_congr_right' (and_congr ?_ ?_)
  · refine imp_congr_right fun _ ↦ ⟨fun h hβ ↦ h ⟨insert p γ.val, hβ⟩ ?_, fun h β hβ ↦ ?_⟩
    · dsimp only; rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]
    · have hb : β.val = insert p γ.val := Finset.coe_inj.mp
        (by rw [hβ, Finset.coe_insert, Set.insert_eq, Set.union_comm])
      rw [show β = ⟨insert p γ.val, hb ▸ β.property⟩ from Subtype.ext hb]; exact h _
  · refine ⟨fun h hp hα ↦ h ⟨γ.val.erase p, hα⟩ (Finset.notMem_erase p γ.val) ?_,
      fun h α hp hα ↦ ?_⟩
    · dsimp only; rw [Set.union_comm, ← Set.insert_eq, ← Finset.coe_insert, Finset.insert_erase hp]
    · have hγp : p ∈ γ.val := by
        have hm : p ∈ (γ.val : Set ι) := by rw [hα]; exact Or.inr rfl
        exact hm
      have hins : γ.val = insert p α.val := Finset.coe_inj.mp
        (by rw [hα, Finset.coe_insert, Set.insert_eq, Set.union_comm])
      have ha : α.val = γ.val.erase p := by rw [hins, Finset.erase_insert hp]
      rw [show α = ⟨γ.val.erase p, ha ▸ α.property⟩ from Subtype.ext ha]; exact h hγp _

/-- The vertex singleton `{p}` is `(K.pivotStep V p)`-critical if and only if it is `V`-critical. -/
theorem isCritical_pivotStep_of_eq_singleton {p : ι} {γ : Face K} (hγ : γ.val = {p}) :
    K.IsFieldCritical (K.pivotStep V p) γ ↔ K.IsFieldCritical V γ := by
  classical
  rw [isCritical_pivotStep_insert_iff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hp ↦ False.elim (hp (by simp [hγ])), fun _ hα ↦ ?_⟩⟩
  have hne : (γ.val.erase p).Nonempty := K.isRelLowerSet_faces.prop_of_mem hα; simp [hγ] at hne

private theorem erase_nonempty_of_mem_of_ne_singleton [DecidableEq ι] {s : Finset ι} {p : ι}
    (hp : p ∈ s) (hne : s ≠ {p}) : (s.erase p).Nonempty := by
  by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
  refine hne (Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun x hx ↦ by_contra fun hxp ↦ ?_⟩)
  have hmem : x ∈ s.erase p := Finset.mem_erase.mpr ⟨hxp, hx⟩
  rw [hemp] at hmem; exact Finset.notMem_empty x hmem

/-- On the full simplex `⊤ : AbstractSimplicialComplex ι` over any vertex type `ι`, `{p}` is the
unique critical face of `(⊤ : AbstractSimplicialComplex ι).sequentialPivot [p]`. -/
theorem isCritical_top_sequentialPivot_singleton_iff (p : ι)
    (γ : Face (⊤ : AbstractSimplicialComplex ι)) :
    (⊤ : AbstractSimplicialComplex ι).IsFieldCritical
      ((⊤ : AbstractSimplicialComplex ι).sequentialPivot [p]) γ ↔ γ.val = {p} := by
  classical
  rw [sequentialPivot_singleton]
  refine ⟨fun hcrit ↦ ?_, fun hγ ↦ (isCritical_pivotStep_of_eq_singleton hγ).mpr
    ((⊤ : AbstractSimplicialComplex ι).isFieldCritical_empty γ)⟩
  by_contra hne; obtain ⟨_, hup, hdown⟩ := isCritical_pivotStep_insert_iff.mp hcrit
  by_cases hp : p ∈ γ.val
  · exact hdown hp (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr
      (erase_nonempty_of_mem_of_ne_singleton hp hne))
      ((⊤ : AbstractSimplicialComplex ι).isFieldCritical_empty _)
  · exact hup hp
      (TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.insert_nonempty p γ.val))
      ((⊤ : AbstractSimplicialComplex ι).isFieldCritical_empty _)

/-- Canonical `Unique` structure on `0`-dimensional critical cells of
`(⊤ : AbstractSimplicialComplex ι).sequentialPivot [p]`, inhabited solely by `{p}`. -/
@[instance_reducible] noncomputable def uniqueCriticalCellTopSequentialPivotSingleton (p : ι) :
    Unique ((⊤ : AbstractSimplicialComplex ι).FieldCriticalCell
      ((⊤ : AbstractSimplicialComplex ι).sequentialPivot [p]) 0) where
  default :=
    ⟨⟨⟨{p}, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr (Finset.singleton_nonempty p)⟩,
      Finset.card_singleton p⟩, (isCritical_top_sequentialPivot_singleton_iff p _).mpr rfl⟩
  uniq c := Subtype.ext <| Subtype.ext <| Subtype.ext <|
    (isCritical_top_sequentialPivot_singleton_iff p c.val.val).mp c.property

/-- Every positive-degree critical cell type of
`(⊤ : AbstractSimplicialComplex ι).sequentialPivot [p]` is empty. -/
theorem isEmpty_criticalCell_top_sequentialPivot_succ (p : ι) (k : ℕ) :
    IsEmpty ((⊤ : AbstractSimplicialComplex ι).FieldCriticalCell
      ((⊤ : AbstractSimplicialComplex ι).sequentialPivot [p]) (k + 1)) :=
  ⟨fun c ↦ by
    have hc := c.val.property
    rw [(isCritical_top_sequentialPivot_singleton_iff p c.val.val).mp c.property,
      Finset.card_singleton] at hc
    omega⟩

/-- On the combinatorial `d`-sphere `standardSuccSimplexBoundary d`, a single pivot along `p`
leaves exactly two critical simplices: `{p}` and the opposite `d`-facet `Finset.univ.erase p`. -/
theorem isCritical_boundary_sequentialPivot_singleton_iff (d : ℕ) (p : Fin (d + 2))
    (γ : Face (standardSuccSimplexBoundary d)) :
    (standardSuccSimplexBoundary d).IsFieldCritical
      ((standardSuccSimplexBoundary d).sequentialPivot [p]) γ ↔
      γ.val = {p} ∨ γ.val = Finset.univ.erase p := by
  let K := standardSuccSimplexBoundary d
  rw [sequentialPivot_singleton, isCritical_pivotStep_insert_iff]
  have hγ_mem := mem_standardSuccSimplexBoundary_iff.mp γ.property
  refine ⟨fun ⟨_, hup, hdown⟩ ↦ ?_, ?_⟩
  · by_cases hp : p ∈ γ.val
    · refine Or.inl (by_contra fun hne ↦ hdown hp (mem_standardSuccSimplexBoundary_iff.mpr
        ⟨erase_nonempty_of_mem_of_ne_singleton hp hne,
          (Finset.erase_subset p γ.val).trans_ssubset hγ_mem.2⟩) (K.isFieldCritical_empty _))
    · refine Or.inr (by_contra fun hne ↦ ?_)
      have hssub : insert p γ.val ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr fun huniv ↦
        hne (by rw [← huniv, Finset.erase_insert hp])
      exact hup hp
        (mem_standardSuccSimplexBoundary_iff.mpr ⟨Finset.insert_nonempty p γ.val, hssub⟩)
        (K.isFieldCritical_empty _)
  · rintro (hsingle | hfacet)
    · exact isCritical_pivotStep_insert_iff.mp
        ((isCritical_pivotStep_of_eq_singleton hsingle).mpr (K.isFieldCritical_empty γ))
    · refine ⟨K.isFieldCritical_empty γ, fun _ hβ ↦ ?_, fun hp ↦ ?_⟩
      · have hss := (mem_standardSuccSimplexBoundary_iff.mp hβ).2
        rw [hfacet, Finset.insert_erase (Finset.mem_univ p)] at hss; exact False.elim (hss.ne rfl)
      · rw [hfacet] at hp; exact False.elim (Finset.notMem_erase p Finset.univ hp)
end CriticalCharacterization

/-! ### 4. Computable `Finset` sequential pivot vector fields on finite complexes -/

section ComputableFinset
private theorem forall_ne_iff_isCritical {ι : Type u} {K : AbstractSimplicialComplex ι}
    {V : Finset K.FacePair} {γ : Face K} :
    (∀ q ∈ V, q.1 ≠ γ ∧ q.2 ≠ γ) ↔ K.IsFieldCritical (↑V : Set K.FacePair) γ := by
  rw [isFieldCritical_iff]; simp only [Finset.mem_coe]
  exact ⟨fun h ↦ ⟨fun β hβ ↦ (h (γ, β) hβ).1 rfl, fun α hα ↦ (h (α, γ) hα).2 rfl⟩,
    fun ⟨hl, hr⟩ ⟨α, β⟩ hq ↦ ⟨fun h1 ↦ hl β (h1 ▸ hq), fun h2 ↦ hr α (h2 ▸ hq)⟩⟩

variable {ι : Type u} [DecidableEq ι] (K : AbstractSimplicialComplex ι) [Fintype (Face K)]

/-- Computable `Finset` of `V`-critical faces of `K` for `V : Finset K.FacePair`. -/
def criticalFacesFinset (V : Finset K.FacePair) : Finset (Face K) :=
  Finset.univ.filter fun γ ↦ ∀ q ∈ V, q.1 ≠ γ ∧ q.2 ≠ γ

theorem criticalFacesFinset_def (V : Finset K.FacePair) :
    K.criticalFacesFinset V = Finset.univ.filter fun γ ↦ ∀ q ∈ V, q.1 ≠ γ ∧ q.2 ≠ γ := rfl

@[simp] theorem mem_criticalFacesFinset_iff {V : Finset K.FacePair} {γ : Face K} :
    γ ∈ K.criticalFacesFinset V ↔ K.IsFieldCritical (↑V : Set K.FacePair) γ := by
  rw [criticalFacesFinset_def, Finset.mem_filter, forall_ne_iff_isCritical]; simp

@[simp] theorem coe_criticalFacesFinset (V : Finset K.FacePair) :
    (↑(K.criticalFacesFinset V) : Set (Face K)) = {γ | K.IsFieldCritical (↑V : Set K.FacePair) γ} :=
  Set.ext fun _ ↦ K.mem_criticalFacesFinset_iff

/-- Computable `Finset` of new face pairs added when pivoting `V : Finset K.FacePair` along `p`. -/
def pivotPairsFinset (V : Finset K.FacePair) (p : ι) : Finset K.FacePair :=
  (K.criticalFacesFinset V ×ˢ K.criticalFacesFinset V).filter fun pair ↦
    p ∉ pair.1.val ∧ pair.2.val = insert p pair.1.val

theorem pivotPairsFinset_def (V : Finset K.FacePair) (p : ι) :
    K.pivotPairsFinset V p = (K.criticalFacesFinset V ×ˢ K.criticalFacesFinset V).filter
      fun pair ↦ p ∉ pair.1.val ∧ pair.2.val = insert p pair.1.val := rfl

@[simp] theorem mem_pivotPairsFinset_iff {V : Finset K.FacePair} {p : ι} {pair : K.FacePair} :
    pair ∈ K.pivotPairsFinset V p ↔ pair ∈ K.pivotPairs (↑V : Set K.FacePair) p := by
  rw [pivotPairsFinset_def, Finset.mem_filter, Finset.mem_product, mem_criticalFacesFinset_iff,
    mem_criticalFacesFinset_iff, mem_pivotPairs_insert_iff]; tauto

@[simp] theorem coe_pivotPairsFinset (V : Finset K.FacePair) (p : ι) :
    (↑(K.pivotPairsFinset V p) : Set K.FacePair) = K.pivotPairs (↑V : Set K.FacePair) p :=
  Set.ext fun _ ↦ K.mem_pivotPairsFinset_iff

/-- Computable single-vertex `Finset` pivot extension `V ∪ K.pivotPairsFinset V p`. -/
def pivotStepFinset (V : Finset K.FacePair) (p : ι) : Finset K.FacePair :=
  V ∪ K.pivotPairsFinset V p

theorem pivotStepFinset_def (V : Finset K.FacePair) (p : ι) :
    K.pivotStepFinset V p = V ∪ K.pivotPairsFinset V p := rfl

@[simp] theorem mem_pivotStepFinset_iff {V : Finset K.FacePair} {p : ι} {pair : K.FacePair} :
    pair ∈ K.pivotStepFinset V p ↔ pair ∈ K.pivotStep (↑V : Set K.FacePair) p := by
  simp [pivotStepFinset_def, pivotStep_def]

@[simp] theorem coe_pivotStepFinset (V : Finset K.FacePair) (p : ι) :
    (↑(K.pivotStepFinset V p) : Set K.FacePair) = K.pivotStep (↑V : Set K.FacePair) p := by
  rw [pivotStepFinset_def, Finset.coe_union, coe_pivotPairsFinset, pivotStep_def]

/-- Computable `Finset` sequential vertex-pivot vector field on a finite simplicial complex `K`. -/
def sequentialPivotFinset (ps : List ι) : Finset K.FacePair := ps.foldl K.pivotStepFinset ∅

theorem sequentialPivotFinset_def (ps : List ι) :
    K.sequentialPivotFinset ps = ps.foldl K.pivotStepFinset ∅ := rfl

@[simp] theorem sequentialPivotFinset_nil : K.sequentialPivotFinset [] = ∅ := rfl

@[simp] theorem sequentialPivotFinset_cons (p : ι) (ps : List ι) :
    K.sequentialPivotFinset (p :: ps) = ps.foldl K.pivotStepFinset (K.pivotStepFinset ∅ p) := rfl

theorem sequentialPivotFinset_append (ps₁ ps₂ : List ι) :
    K.sequentialPivotFinset (ps₁ ++ ps₂) =
      ps₂.foldl K.pivotStepFinset (K.sequentialPivotFinset ps₁) := List.foldl_append

/-- Coercing `K.sequentialPivotFinset ps` to `Set K.FacePair` recovers `K.sequentialPivot ps`. -/
@[simp] theorem coe_sequentialPivotFinset (ps : List ι) :
    (↑(K.sequentialPivotFinset ps) : Set K.FacePair) = K.sequentialPivot ps := by
  rw [sequentialPivotFinset_def, sequentialPivot_def,
    ← (Finset.coe_empty : (↑(∅ : Finset K.FacePair) : Set K.FacePair) = ∅)]
  generalize (∅ : Finset K.FacePair) = V
  induction ps generalizing V with
  | nil => rfl
  | cons p ps ih => simp only [List.foldl_cons, ih, coe_pivotStepFinset]

@[simp] theorem mem_sequentialPivotFinset_iff {ps : List ι} {pair : K.FacePair} :
    pair ∈ K.sequentialPivotFinset ps ↔ pair ∈ K.sequentialPivot ps := by
  rw [← Finset.mem_coe, coe_sequentialPivotFinset]

/-- Coercing `K.sequentialPivotFinset ps` yields a Forman discrete vector field on `K`. -/
theorem isDiscreteVectorField_coe_sequentialPivotFinset (ps : List ι) :
    K.IsDiscreteVectorField (↑(K.sequentialPivotFinset ps) : Set K.FacePair) := by
  rw [coe_sequentialPivotFinset]; exact K.isDiscreteVectorField_sequentialPivot ps

/-- Coercing `K.sequentialPivotFinset ps` yields a Forman gradient discrete vector field on `K`. -/
theorem isGradientVectorField_coe_sequentialPivotFinset (ps : List ι) :
    K.IsGradientVectorField (↑(K.sequentialPivotFinset ps) : Set K.FacePair) := by
  rw [coe_sequentialPivotFinset]; exact K.isGradientVectorField_sequentialPivot ps
end ComputableFinset
end AbstractSimplicialComplex
