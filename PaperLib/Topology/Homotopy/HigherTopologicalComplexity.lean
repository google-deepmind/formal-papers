module

public import PaperLib.Topology.Homotopy.HomotopicDistance
public import TauCeti.Topology.Homotopy.FiberHomotopyEquiv.Basic

import TauCeti.Topology.Homotopy.OpenBoxLifting

/-!
# Higher Topological Complexity and Map Topological Complexity

This module develops Rudyak's *higher (sequential) topological complexity*
(`TauCeti.higherTopologicalComplexityCount`, `TauCeti.higherTopologicalComplexity`) of a
topological space $X$, Pavešić's *topological complexity of a map*
(`TauCeti.mapTopologicalComplexityCount`, `TauCeti.mapTopologicalComplexity`) for a continuous map
$g \colon X \to Y$, and *higher topological complexity of a fibration* in both homotopic-distance
(`TauCeti.fibrationHigherTopologicalComplexityDistCount`) and Schwarz sectional-category
(`TauCeti.fibrationHigherTopologicalComplexitySecatCount`) models.

## Main declarations

- `TauCeti.higherTopologicalComplexityCount`, `TauCeti.higherTopologicalComplexity`,
  `TauCeti.higherTopologicalComplexityCount_eq_homotopicDistanceCount`,
  `TauCeti.higherTopologicalComplexityCount_two_eq`,
  `TauCeti.higherTopologicalComplexityCount_one`, `TauCeti.higherTopologicalComplexityCount_mono`,
  `TauCeti.homotopicDistanceCount_le_higherTopologicalComplexityCount`,
  `TauCeti.lsCategoryCount_fin_le_higherTopologicalComplexityCount`,
  `TauCeti.higherTopologicalComplexityCount_le_lsCategoryCount_fin`,
  `TauCeti.higherTopologicalComplexityCount_eq_one_of_contractibleSpace`,
  `ContinuousMap.HomotopyEquiv.higherTopologicalComplexityCount_eq`,
  `TauCeti.higherTopologicalComplexityCount_prod_le`: Rudyak's higher topological complexity,
  homotopic distance characterization, specialization at $n = 2$, monotonicity, LS sandwich
  bounds, contractibility and homotopy-equivalence invariance, and product subadditivity.
- `TauCeti.mapPathEndpoints`, `TauCeti.isHurewiczFibration_mapPathEndpoints`,
  `TauCeti.mapTopologicalComplexityCount`, `TauCeti.mapTopologicalComplexity`,
  `TauCeti.mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount`,
  `TauCeti.mapTopologicalComplexityCount_le_comp_right_of_right_inv`,
  `TauCeti.mapTopologicalComplexityCount_comp_right_le`,
  `TauCeti.mapTopologicalComplexityCount_eq_of_fiberHomotopyEquiv`,
  `TauCeti.mapTopologicalComplexityCount_id_eq`,
  `TauCeti.mapTopologicalComplexityCount_le_topologicalComplexityCount_target`,
  `TauCeti.mapTopologicalComplexityCount_le_topologicalComplexityCount_source`: Pavešić's
  topological complexity of a map, fibration endpoint property, binary homotopic distance
  characterization, composition inequalities, fiber homotopy invariance, and target/source bounds.
- `TauCeti.fibrationHigherTopologicalComplexityDistCount`,
  `TauCeti.fibrationHigherTopologicalComplexityDist`, `TauCeti.inducedMultiPathEndpoints`,
  `TauCeti.isHurewiczFibration_inducedMultiPathEndpoints`,
  `TauCeti.fibrationHigherTopologicalComplexitySecatCount`,
  `TauCeti.fibrationHigherTopologicalComplexitySecat`, `TauCeti.InducedMultiPathPullback`,
  `TauCeti.InducedMultiPathPullback.proj`,
  `TauCeti.InducedMultiPathPullback.isHurewiczFibration_proj`,
  `TauCeti.fibrationHigherTopologicalComplexitySecatCount_eq_pullback`: homotopic-distance and
  Schwarz-genus models for higher topological complexity of a fibration, pullback fiber homotopy
  equivalence, and concrete witnesses on $\mathbb{R}$, $S^1$, and $\mathrm{Bool}$.

## References

* Melih Is, Ismet Karaca, *Higher Topological Complexity For Fibrations*, arXiv:2107.04465
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set ContinuousMap TopologicalSpace Topology Function
open scoped unitInterval

namespace TauCeti

/-! ### 1. Rudyak's Higher Topological Complexity of a Space -/

section HigherTopologicalComplexity
universe w u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- Unnormalized Rudyak `n`-th sequential topological complexity count
`TC_{n, 0}(X) := secat_0(multiPathEndpoints X (Fin n), univ) ∈ ℕ∞`. -/
noncomputable def higherTopologicalComplexityCount (n : ℕ) : ℕ∞ :=
  sectionalCategoryCount (multiPathEndpoints X (Fin n)) univ

variable (X) in
/-- Normalized Rudyak `n`-th sequential topological complexity
`TC_n(X) := TC_{n, 0}(X) - 1 ∈ ℕ∞`. -/
noncomputable def higherTopologicalComplexity (n : ℕ) : ℕ∞ :=
  higherTopologicalComplexityCount X n - 1

variable (X) in
/-- Definitional unfolding of `higherTopologicalComplexityCount X n`. -/
theorem higherTopologicalComplexityCount_def (n : ℕ) :
    higherTopologicalComplexityCount X n =
      sectionalCategoryCount (multiPathEndpoints X (Fin n)) univ := rfl

variable (X) in
/-- Definitional unfolding of `higherTopologicalComplexity X n`. -/
theorem higherTopologicalComplexity_def (n : ℕ) :
    higherTopologicalComplexity X n = higherTopologicalComplexityCount X n - 1 := rfl

/-- On a nonempty space `X`,
`higherTopologicalComplexityCount X n = higherTopologicalComplexity X n + 1`. -/
theorem higherTopologicalComplexityCount_eq_add_one [Nonempty X] (n : ℕ) :
    higherTopologicalComplexityCount X n = higherTopologicalComplexity X n + 1 :=
  sectionalCategoryCount_univ_eq_sectionalCategory_add_one (multiPathEndpoints X (Fin n))

/-- On an empty space `X`, the normalized `n`-th topological complexity vanishes:
`higherTopologicalComplexity X n = 0`. -/
@[simp, grind =] theorem higherTopologicalComplexity_of_isEmpty [IsEmpty X] (n : ℕ) :
    higherTopologicalComplexity X n = 0 := by
  cases n with
  | zero =>
    have h1 : higherTopologicalComplexityCount X 0 = 1 := by
      refine le_antisymm ?_ (Order.one_le_iff_pos.mpr (sectionalCategoryCount_pos_iff.mpr
        (univ_nonempty (α := Fin 0 → X))))
      let α₀ : MultiPathSpace X (Fin 0) := ⟨Fin.elim0, fun i ↦ i.elim0⟩
      exact (sectionalCategoryCount_le_lsCategoryCount (multiPathEndpoints X (Fin 0))
        fun b _ ↦ ⟨α₀, by rw [Subsingleton.elim ((multiPathEndpoints X (Fin 0)) α₀) b]⟩).trans
        (by simp)
    rw [higherTopologicalComplexity_def, h1]
    rfl
  | succ m =>
    have : IsEmpty (Fin (m + 1) → X) := ⟨fun f ↦ IsEmpty.false (f 0)⟩
    exact sectionalCategory_of_isEmpty (multiPathEndpoints X (Fin (m + 1)))

variable (X) in
private def multiPathSpaceHomeomorphProjPullback (n : ℕ) :
    MultiPathSpace X (Fin n) ≃ₜ
      MultiPathPullback (fun i : Fin n ↦ (ContinuousMap.eval i : C(Fin n → X, X))) where
  toFun β := ⟨((fun i ↦ β.val i 1), β), fun _ ↦ rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    ext i
    · simpa using p.property i
    · rfl
  continuous_toFun :=
    ((continuous_pi fun i ↦ (continuous_eval_const 1).comp
      ((continuous_apply i).comp continuous_subtypeVal)).prodMk continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtypeVal

variable (X) in
/-- **Homotopic distance characterization of higher topological complexity (unnormalized)**:
`higherTopologicalComplexityCount X n` equals the unnormalized higher homotopic distance count of
the `n` coordinate evaluations `Fin n → X → X`. -/
theorem higherTopologicalComplexityCount_eq_homotopicDistanceCount (n : ℕ) :
    higherTopologicalComplexityCount X n =
      homotopicDistanceCount (fun i : Fin n ↦ (ContinuousMap.eval i : C(Fin n → X, X))) univ := by
  rw [higherTopologicalComplexityCount_def, homotopicDistanceCount_eq_sectionalCategoryCount]
  exact sectionalCategoryCount_univ_eq_of_homotopyEquiv
    (multiPathSpaceHomeomorphProjPullback X n).toHomotopyEquiv (HomotopyEquiv.refl (Fin n → X))
    (Homotopic.refl _)

variable (X) in
/-- **Homotopic distance characterization of higher topological complexity (normalized)**:
`higherTopologicalComplexity X n` equals the normalized higher homotopic distance of the `n`
coordinate evaluations `Fin n → X → X`. -/
theorem higherTopologicalComplexity_eq_homotopicDistance (n : ℕ) :
    higherTopologicalComplexity X n =
      homotopicDistance (fun i : Fin n ↦ (ContinuousMap.eval i : C(Fin n → X, X))) := by
  rw [higherTopologicalComplexity_def, homotopicDistance_def,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount]

variable (X) in
private def freePathHomeomorphProjPullback :
    C(I, X) ≃ₜ BinaryPathPullback (ContinuousMap.fst : C(X × X, X)) ContinuousMap.snd where
  toFun γ := ⟨((γ 0, γ 1), γ), rfl, rfl⟩
  invFun p := p.val.2
  left_inv _ := rfl
  right_inv p := by
    ext <;> [simpa using p.property.1; simpa using p.property.2; rfl]
  continuous_toFun :=
    (((continuous_eval_const 0).prodMk (continuous_eval_const 1)).prodMk
      continuous_id).subtype_mk _
  continuous_invFun := continuous_snd.comp continuous_subtypeVal

variable (X) in
private theorem topologicalComplexityCount_eq_binaryHomotopicDistanceCount_proj :
    topologicalComplexityCount X =
      binaryHomotopicDistanceCount (ContinuousMap.fst : C(X × X, X)) ContinuousMap.snd univ := by
  rw [topologicalComplexityCount_def, binaryHomotopicDistanceCount_eq_sectionalCategoryCount]
  exact sectionalCategoryCount_univ_eq_of_homotopyEquiv
    (freePathHomeomorphProjPullback X).toHomotopyEquiv (HomotopyEquiv.refl (X × X))
    (Homotopic.refl _)

variable (X) in
private def finTwoProdHomeomorph :
    (Fin 2 → X) ≃ₜ X × X where
  toFun x := (x 0, x 1)
  invFun q := ![q.1, q.2]
  left_inv x := by
    funext i
    fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
  continuous_invFun :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

variable (X) in
/-- **Specialization at `n = 2` (unnormalized)**:
`higherTopologicalComplexityCount X 2 = topologicalComplexityCount X`. -/
@[simp, grind =] theorem higherTopologicalComplexityCount_two_eq :
    higherTopologicalComplexityCount X 2 = topologicalComplexityCount X := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount,
    topologicalComplexityCount_eq_binaryHomotopicDistanceCount_proj,
    binaryHomotopicDistanceCount_def]
  let eFin := finTwoProdHomeomorph X
  have h1 := homotopicDistanceCount_eq_of_homotopyEquiv
    (f := fun i : Fin 2 ↦ (ContinuousMap.eval i : C(Fin 2 → X, X)))
    (f' := fun i : Fin 2 ↦
      (ContinuousMap.eval i : C(Fin 2 → X, X)).comp eFin.symm.toContinuousMap)
    (HomotopyEquiv.refl X) eFin.symm.toHomotopyEquiv (fun _ ↦ Homotopic.refl _)
  rw [h1]
  let τ : Fin 2 → Bool := fun i ↦ if i = 1 then true else false
  let idxOfBool : Bool → Fin 2 := fun b ↦ cond b 1 0
  have hL : (fun b : Bool ↦ cond b (ContinuousMap.snd : C(X × X, X)) ContinuousMap.fst) =
      (fun i : Fin 2 ↦
        (ContinuousMap.eval i : C(Fin 2 → X, X)).comp eFin.symm.toContinuousMap) ∘ idxOfBool := by
    funext b
    cases b <;> ext q <;> rfl
  have hR : (fun i : Fin 2 ↦
        (ContinuousMap.eval i : C(Fin 2 → X, X)).comp eFin.symm.toContinuousMap) =
      (fun b : Bool ↦ cond b (ContinuousMap.snd : C(X × X, X)) ContinuousMap.fst) ∘ τ := by
    funext i
    fin_cases i <;> ext q <;> rfl
  refine le_antisymm ?_ ?_
  · rw [hR]
    exact homotopicDistanceCount_reparam_le _ τ univ
  · rw [hL]
    exact homotopicDistanceCount_reparam_le _ idxOfBool univ

variable (X) in
/-- **Specialization at `n = 2` (normalized)**:
`higherTopologicalComplexity X 2 = topologicalComplexity X`. -/
@[simp, grind =] theorem higherTopologicalComplexity_two_eq :
    higherTopologicalComplexity X 2 = topologicalComplexity X := by
  rw [higherTopologicalComplexity_def, topologicalComplexity_def, sectionalCategory_def,
    ← topologicalComplexityCount_def, higherTopologicalComplexityCount_two_eq]

variable (X) in
/-- On a nonempty space `X`, `higherTopologicalComplexityCount X 1 = 1`. -/
@[simp, grind =] theorem higherTopologicalComplexityCount_one [Nonempty X] :
    higherTopologicalComplexityCount X 1 = 1 := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  exact homotopicDistanceCount_eq_one_of_subsingleton _ univ_nonempty

variable (X) in
/-- On every topological space `X`, `higherTopologicalComplexity X 1 = 0`. -/
@[simp, grind =] theorem higherTopologicalComplexity_one :
    higherTopologicalComplexity X 1 = 0 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact higherTopologicalComplexity_of_isEmpty 1
  · rw [higherTopologicalComplexity_def, higherTopologicalComplexityCount_one]
    rfl

/-- **Monotonicity in arity (unnormalized)**: on a nonempty space `X`, `m ≤ n` implies
`higherTopologicalComplexityCount X m ≤ higherTopologicalComplexityCount X n`. -/
theorem higherTopologicalComplexityCount_mono [Nonempty X] {m n : ℕ} (h : m ≤ n) :
    higherTopologicalComplexityCount X m ≤ higherTopologicalComplexityCount X n := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  let x₀ : X := Classical.arbitrary X
  let ι : C(Fin m → X, Fin n → X) :=
    ⟨fun x i ↦ if hi : (i : ℕ) < m then x ⟨i, hi⟩ else x₀,
      continuous_pi fun i ↦ by
        by_cases hi : (i : ℕ) < m
        · simp only [hi, ↓reduceDIte]
          exact continuous_apply (⟨i, hi⟩ : Fin m)
        · simp only [hi, ↓reduceDIte]
          exact continuous_const⟩
  have hproj : (fun j : Fin m ↦ (ContinuousMap.eval j : C(Fin m → X, X))) =
      fun j : Fin m ↦ (ContinuousMap.eval (Fin.castLE h j) : C(Fin n → X, X)).comp ι := by
    funext j
    ext x
    simp only [ContinuousMap.comp_apply, ContinuousMap.eval_apply, Function.eval_apply,
      ContinuousMap.coe_mk, ι, Fin.val_castLE, Fin.is_lt, ↓reduceDIte]
  rw [hproj]
  have hpre : (univ : Set (Fin m → X)) = ι ⁻¹' univ := (preimage_univ (f := ι)).symm
  rw [hpre]
  exact (homotopicDistanceCount_comp_right_le
    (fun j : Fin m ↦ (ContinuousMap.eval (Fin.castLE h j) : C(Fin n → X, X))) ι univ).trans
    (homotopicDistanceCount_comp_finCastLE_le
      (f := fun i : Fin n ↦ (ContinuousMap.eval i : C(Fin n → X, X))) h univ)

/-- **Monotonicity in arity (normalized)**: `m ≤ n` implies
`higherTopologicalComplexity X m ≤ higherTopologicalComplexity X n`. -/
theorem higherTopologicalComplexity_mono {m n : ℕ} (h : m ≤ n) :
    higherTopologicalComplexity X m ≤ higherTopologicalComplexity X n := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp
  · exact tsub_le_tsub_right (higherTopologicalComplexityCount_mono h) 1

/-- **Universal property of higher topological complexity**: for every finite family
`f : Fin n → C(X, Y)`, `homotopicDistanceCount f univ ≤ higherTopologicalComplexityCount Y n`. -/
theorem homotopicDistanceCount_le_higherTopologicalComplexityCount {n : ℕ} (f : Fin n → C(X, Y)) :
    homotopicDistanceCount f univ ≤ higherTopologicalComplexityCount Y n := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  let F : C(X, Fin n → Y) := ⟨fun x i ↦ f i x, continuous_pi fun i ↦ (f i).continuous⟩
  have hf : f = fun i : Fin n ↦ (ContinuousMap.eval i : C(Fin n → Y, Y)).comp F := by
    funext i; ext x; rfl
  rw [hf]
  have hpre : (univ : Set X) = F ⁻¹' univ := (preimage_univ (f := F)).symm
  rw [hpre]
  exact homotopicDistanceCount_comp_right_le _ F univ

variable (X) in
/-- **Rudyak lower bound (unnormalized)**: on a path-connected space `X`,
`lsCategoryCount (Fin n → X) univ ≤ higherTopologicalComplexityCount X (n + 1)`. -/
theorem lsCategoryCount_fin_le_higherTopologicalComplexityCount [PathConnectedSpace X] (n : ℕ) :
    lsCategoryCount (Fin n → X) univ ≤ higherTopologicalComplexityCount X (n + 1) := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  refine le_iInf₂ fun k ⟨c⟩ ↦ ?_
  let x₀ : X := Classical.arbitrary X
  let ins : C(Fin n → X, Fin (n + 1) → X) :=
    ⟨fun x ↦ Fin.cons x₀ x, continuous_pi fun j ↦ Fin.cases continuous_const continuous_apply j⟩
  refine LSCategoricalCover.lsCategoryCount_le
    { opens := fun m ↦ Opens.comap ins (c.opens m)
      subset_iUnion := fun x _ ↦ by simpa using c.subset_iUnion (mem_univ (ins x))
      nullhomotopic := fun m ↦ ?_ }
  let V := Opens.comap ins (c.opens m)
  let insV : C(V, c.opens m) := ⟨fun v ↦ ⟨ins v.val, v.property⟩, by fun_prop⟩
  have hcomp : ∀ i : Fin n,
      ((ContinuousMap.eval i : C(Fin n → X, X)).comp (subtypeVal (V : Set (Fin n → X)))).Homotopic
        (ContinuousMap.const V x₀) := fun i ↦ by
    have hpair := (c.pairwise_homotopic m (Fin.succ i) 0).comp (Homotopic.refl insV)
    have hL : ((ContinuousMap.eval (Fin.succ i) : C(Fin (n + 1) → X, X)).comp
        (subtypeVal (c.opens m : Set (Fin (n + 1) → X)))).comp insV =
        (ContinuousMap.eval i : C(Fin n → X, X)).comp (subtypeVal (V : Set (Fin n → X))) := by
      ext v; rfl
    have hR : ((ContinuousMap.eval 0 : C(Fin (n + 1) → X, X)).comp
        (subtypeVal (c.opens m : Set (Fin (n + 1) → X)))).comp insV =
        ContinuousMap.const V x₀ := by
      ext v; rfl
    rwa [hL, hR] at hpair
  let H : ∀ i : Fin n,
      ((ContinuousMap.eval i : C(Fin n → X, X)).comp (subtypeVal (V : Set (Fin n → X)))).Homotopy
        (ContinuousMap.const V x₀) := fun i ↦ Classical.choice (hcomp i)
  refine ⟨fun _ ↦ x₀, ⟨{
    toFun := fun q : I × V ↦ fun i : Fin n ↦ H i q
    continuous_toFun := continuous_pi fun i ↦ (H i).continuous
    map_zero_left := fun v ↦ funext fun i ↦ (H i).apply_zero v
    map_one_left := fun v ↦ funext fun i ↦ (H i).apply_one v }⟩⟩

variable (X) in
/-- **Rudyak upper bound (unnormalized)**: on a path-connected space `X`,
`higherTopologicalComplexityCount X n ≤ lsCategoryCount (Fin n → X) univ`. -/
theorem higherTopologicalComplexityCount_le_lsCategoryCount_fin [PathConnectedSpace X] (n : ℕ) :
    higherTopologicalComplexityCount X n ≤ lsCategoryCount (Fin n → X) univ := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  exact homotopicDistanceCount_le_lsCategoryCount _ univ

variable (X) in
/-- On a contractible space `X`, `higherTopologicalComplexityCount X n = 1` for every `n : ℕ`. -/
@[simp, grind =] theorem higherTopologicalComplexityCount_eq_one_of_contractibleSpace
    [ContractibleSpace X] (n : ℕ) : higherTopologicalComplexityCount X n = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic X
    have hcontr : ContractibleSpace (Fin n → X) :=
      (contractible_iff_id_nullhomotopic (Fin n → X)).mpr ⟨fun _ ↦ x₀, ⟨{
        toFun := fun q : I × (Fin n → X) ↦ fun i : Fin n ↦ H (q.1, q.2 i)
        continuous_toFun :=
          continuous_pi fun i ↦ H.continuous.comp
            (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
        map_zero_left := fun x ↦ funext fun i ↦ H.apply_zero (x i)
        map_one_left := fun x ↦ funext fun i ↦ H.apply_one (x i) }⟩⟩
    have hle := higherTopologicalComplexityCount_le_lsCategoryCount_fin X n
    rwa [lsCategoryCount_univ_eq_normalizedLSCategory_add_one,
      normalizedLSCategory_of_contractibleSpace] at hle
  · rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount]
    exact Order.one_le_iff_pos.mpr (homotopicDistanceCount_pos_iff.mpr univ_nonempty)

variable (X) in
/-- On a contractible space `X`, `higherTopologicalComplexity X n = 0` for every `n : ℕ`. -/
@[simp, grind =] theorem higherTopologicalComplexity_eq_zero_of_contractibleSpace
    [ContractibleSpace X] (n : ℕ) : higherTopologicalComplexity X n = 0 := by
  rw [higherTopologicalComplexity_def, higherTopologicalComplexityCount_eq_one_of_contractibleSpace]
  rfl

private def piHomotopyEquiv (e : X ≃ₕ Y) (n : ℕ) : (Fin n → X) ≃ₕ (Fin n → Y) where
  toFun :=
    ⟨fun x i ↦ e.toFun (x i), continuous_pi fun i ↦ e.toFun.continuous.comp (continuous_apply i)⟩
  invFun :=
    ⟨fun y i ↦ e.invFun (y i), continuous_pi fun i ↦ e.invFun.continuous.comp (continuous_apply i)⟩
  left_inv := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨{
      toFun := fun q : I × (Fin n → X) ↦ fun i : Fin n ↦ H (q.1, q.2 i)
      continuous_toFun :=
        continuous_pi fun i ↦ H.continuous.comp
          (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
      map_zero_left := fun x ↦ funext fun i ↦ H.apply_zero (x i)
      map_one_left := fun x ↦ funext fun i ↦ H.apply_one (x i) }⟩
  right_inv := by
    obtain ⟨H⟩ := e.right_inv
    exact ⟨{
      toFun := fun q : I × (Fin n → Y) ↦ fun i : Fin n ↦ H (q.1, q.2 i)
      continuous_toFun :=
        continuous_pi fun i ↦ H.continuous.comp
          (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
      map_zero_left := fun y ↦ funext fun i ↦ H.apply_zero (y i)
      map_one_left := fun y ↦ funext fun i ↦ H.apply_one (y i) }⟩

/-- **Homotopy invariance of higher topological complexity (unnormalized)**: `X ≃ₕ Y` implies
`higherTopologicalComplexityCount X n = higherTopologicalComplexityCount Y n`. -/
theorem _root_.ContinuousMap.HomotopyEquiv.higherTopologicalComplexityCount_eq
    (e : X ≃ₕ Y) (n : ℕ) :
    higherTopologicalComplexityCount X n = higherTopologicalComplexityCount Y n := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  refine homotopicDistanceCount_eq_of_homotopyEquiv e (piHomotopyEquiv e n).symm fun i ↦ ?_
  have heq : e.toFun.comp
      ((ContinuousMap.eval i : C(Fin n → X, X)).comp (piHomotopyEquiv e n).symm.toFun) =
      (e.toFun.comp e.invFun).comp (ContinuousMap.eval i : C(Fin n → Y, Y)) := rfl
  rw [heq]
  simpa [ContinuousMap.id_comp] using
    e.right_inv.comp (Homotopic.refl (ContinuousMap.eval i : C(Fin n → Y, Y)))

/-- **Homotopy invariance of higher topological complexity (normalized)**: `X ≃ₕ Y` implies
`higherTopologicalComplexity X n = higherTopologicalComplexity Y n`. -/
theorem _root_.ContinuousMap.HomotopyEquiv.higherTopologicalComplexity_eq (e : X ≃ₕ Y) (n : ℕ) :
    higherTopologicalComplexity X n = higherTopologicalComplexity Y n := by
  rw [higherTopologicalComplexity_def, higherTopologicalComplexity_def,
    e.higherTopologicalComplexityCount_eq]

variable (X Y) in
private def piProdHomeomorph
    (n : ℕ) : (Fin n → X) × (Fin n → Y) ≃ₜ (Fin n → X × Y) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i ↦ (z i).1, fun i ↦ (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    continuous_pi fun i ↦ ((continuous_apply i).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)
  continuous_invFun :=
    (continuous_pi fun i ↦ continuous_fst.comp (continuous_apply i)).prodMk
      (continuous_pi fun i ↦ continuous_snd.comp (continuous_apply i))

/-- **Product subadditivity for higher topological complexity**: whenever
`(Fin n → X) × (Fin n → Y)` is normal,
`higherTopologicalComplexityCount (X × Y) n ≤ higherTopologicalComplexityCount X n +
higherTopologicalComplexityCount Y n`. -/
theorem higherTopologicalComplexityCount_prod_le (n : ℕ)
    [NormalSpace ((Fin n → X) × (Fin n → Y))] :
    higherTopologicalComplexityCount (X × Y) n ≤
      higherTopologicalComplexityCount X n + higherTopologicalComplexityCount Y n := by
  rw [higherTopologicalComplexityCount_eq_homotopicDistanceCount,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  let e := piProdHomeomorph X Y n
  have h1 := homotopicDistanceCount_eq_of_homotopyEquiv
    (f := fun i : Fin n ↦
      ((ContinuousMap.eval i : C(Fin n → X, X)).prodMap
        (ContinuousMap.eval i : C(Fin n → Y, Y))))
    (f' := fun i : Fin n ↦ (ContinuousMap.eval i : C(Fin n → X × Y, X × Y)))
    (HomotopyEquiv.refl (X × Y)) e.symm.toHomotopyEquiv (fun _ ↦ Homotopic.refl _)
  rw [← h1]
  exact homotopicDistanceCount_prodMap_le _ _
end HigherTopologicalComplexity

/-! ### 2. Pavešić's Topological Complexity of a Map -/

section MapTopologicalComplexity
universe w u v z
variable {X : Type u} {Y : Type v} {Z : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Map-endpoint projection `mapPathEndpoints g : C(C(I, X), X × Y)` sending `γ ↦ (γ 0, g (γ 1))`.
-/
def mapPathEndpoints (g : C(X, Y)) : C(C(I, X), X × Y) where
  toFun γ := (γ 0, g (γ 1))
  continuous_toFun :=
    (continuous_eval_const 0).prodMk (g.continuous.comp (continuous_eval_const 1))

/-- Evaluation of `mapPathEndpoints g γ`. -/
@[simp, grind =] theorem mapPathEndpoints_apply (g : C(X, Y)) (γ : C(I, X)) :
    mapPathEndpoints g γ = (γ 0, g (γ 1)) := rfl

/-- **Fibration endpoint theorem**: if `g : C(X, Y)` is a Hurewicz fibration, then
`mapPathEndpoints g : C(C(I, X), X × Y)` is a Hurewicz fibration. -/
theorem isHurewiczFibration_mapPathEndpoints {g : C(X, Y)} (hg : IsHurewiczFibration.{w} g) :
    IsHurewiczFibration.{w} (mapPathEndpoints g) := by
  have hid : IsHurewiczFibration.{w} (id : X → X) := (Homeomorph.refl X).isHurewiczFibration
  have hcomp := (hid.prodMap hg).comp (isHurewiczFibration_freePathEndpoints.{w} X)
  have hfun : ⇑(mapPathEndpoints g) = (Prod.map id ⇑g) ∘ ⇑(freePathEndpoints X) := rfl
  rwa [← hfun] at hcomp

/-- Unnormalized Pavešić topological complexity count `TC_0(g) := secat_0(mapPathEndpoints g, univ)`
of a continuous map `g : C(X, Y)`. -/
noncomputable def mapTopologicalComplexityCount (g : C(X, Y)) : ℕ∞ :=
  sectionalCategoryCount (mapPathEndpoints g) univ

/-- Normalized Pavešić topological complexity `TC(g) := TC_0(g) - 1` of `g : C(X, Y)`. -/
noncomputable def mapTopologicalComplexity (g : C(X, Y)) : ℕ∞ :=
  mapTopologicalComplexityCount g - 1

/-- Definitional unfolding of `mapTopologicalComplexityCount g`. -/
theorem mapTopologicalComplexityCount_def (g : C(X, Y)) :
    mapTopologicalComplexityCount g = sectionalCategoryCount (mapPathEndpoints g) univ := rfl

/-- Definitional unfolding of `mapTopologicalComplexity g`. -/
theorem mapTopologicalComplexity_def (g : C(X, Y)) :
    mapTopologicalComplexity g = mapTopologicalComplexityCount g - 1 := rfl

/-- When both `X` and `Y` are nonempty,
`mapTopologicalComplexityCount g = mapTopologicalComplexity g + 1`. -/
theorem mapTopologicalComplexityCount_eq_add_one [Nonempty X] [Nonempty Y] (g : C(X, Y)) :
    mapTopologicalComplexityCount g = mapTopologicalComplexity g + 1 :=
  sectionalCategoryCount_univ_eq_sectionalCategory_add_one (mapPathEndpoints g)

/-- When `X` is empty, `mapTopologicalComplexity g = 0`. -/
@[simp, grind =] theorem mapTopologicalComplexity_of_isEmpty_left [IsEmpty X] (g : C(X, Y)) :
    mapTopologicalComplexity g = 0 :=
  sectionalCategory_of_isEmpty (mapPathEndpoints g)

/-- When `Y` is empty, `mapTopologicalComplexity g = 0`. -/
@[simp, grind =] theorem mapTopologicalComplexity_of_isEmpty_right [IsEmpty Y] (g : C(X, Y)) :
    mapTopologicalComplexity g = 0 :=
  sectionalCategory_of_isEmpty (mapPathEndpoints g)

private abbrev MapPathSpace (g : C(X, Y)) : Type (max u v) :=
  {q : X × C(I, Y) // q.2 0 = g q.1}

private def mapPathProj (g : C(X, Y)) : C(MapPathSpace g, Y) where
  toFun q := q.val.2 1
  continuous_toFun :=
    (continuous_eval_const 1).comp (continuous_snd.comp continuous_subtypeVal)

private def mapPathHomeomorphPullback (g : C(X, Y)) :
    MapPathSpace g ≃ₜ
      {q : (X × Y) × C(I, Y) //
        (g.prodMap (ContinuousMap.id Y)) q.1 = freePathEndpoints Y q.2} where
  toFun q := ⟨((q.val.1, q.val.2 1), q.val.2), Prod.ext q.property.symm rfl⟩
  invFun q := ⟨(q.val.1.1, q.val.2), (congrArg Prod.fst q.property).symm⟩
  left_inv _ := rfl
  right_inv q := Subtype.ext (Prod.ext (Prod.ext rfl (congrArg Prod.snd q.property).symm) rfl)
  continuous_toFun :=
    (((continuous_fst.comp continuous_subtypeVal).prodMk
      ((continuous_eval_const 1).comp (continuous_snd.comp continuous_subtypeVal))).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _

private theorem isHurewiczFibration_mapPathProj (g : C(X, Y)) :
    IsHurewiczFibration.{w} (mapPathProj g) := by
  have hpb := (isHurewiczFibration_freePathEndpoints.{w} Y).pullback
    (g.prodMap (ContinuousMap.id Y))
  have hsnd : IsHurewiczFibration.{w} (Prod.snd : X × Y → Y) :=
    (isHurewiczFibration_fst.{w} X).comp_homeomorph (Homeomorph.prodComm X Y)
  have hcomp := (hsnd.comp hpb).comp_homeomorph (mapPathHomeomorphPullback g)
  have hfun : ⇑(mapPathProj g) =
      (Prod.snd ∘ fun q : {q : (X × Y) × C(I, Y) //
        (g.prodMap (ContinuousMap.id Y)) q.1 = freePathEndpoints Y q.2} ↦ q.val.1) ∘
        ⇑(mapPathHomeomorphPullback g) := funext fun _ ↦ rfl
  rwa [← hfun] at hcomp

private def mapPathInclude (g : C(X, Y)) : C(X, MapPathSpace g) where
  toFun x := ⟨(x, ContinuousMap.const I (g x)), rfl⟩
  continuous_toFun :=
    (continuous_id.prodMk ((ContinuousMap.const' (X := I)).comp g).continuous).subtype_mk _

private def mapPathFst (g : C(X, Y)) : C(MapPathSpace g, X) where
  toFun q := q.val.1
  continuous_toFun := continuous_fst.comp continuous_subtypeVal

private def scaleUnitInterval : C(I × I, I) where
  toFun p := ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ),
    mul_nonneg (sub_nonneg.mpr p.1.property.2) p.2.property.1,
    (mul_le_mul_of_nonneg_right (sub_le_self 1 p.1.property.1) p.2.property.1).trans
        (by simp [p.2.property.2])⟩
  continuous_toFun :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul
      (continuous_subtypeVal.comp continuous_snd)).subtype_mk _

private def mapPathHomotopyEquiv (g : C(X, Y)) : X ≃ₕ MapPathSpace g where
  toFun := mapPathInclude g
  invFun := mapPathFst g
  left_inv := ⟨{
    toContinuousMap := ContinuousMap.snd
    map_zero_left := fun _ ↦ rfl
    map_one_left := fun _ ↦ rfl }⟩
  right_inv := ⟨{
    toFun := fun p : I × MapPathSpace g ↦
      ⟨(p.2.val.1,
        ⟨fun t ↦ p.2.val.2 (scaleUnitInterval (unitInterval.symm p.1, t)),
          p.2.val.2.continuous.comp (scaleUnitInterval.continuous.comp
            (continuous_const.prodMk continuous_id))⟩),
        by simp [scaleUnitInterval, p.2.property]⟩
    continuous_toFun := by
      refine Continuous.subtype_mk (Continuous.prodMk
        (continuous_fst.comp (continuous_subtypeVal.comp continuous_snd)) ?_) _
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      change Continuous fun r : (I × MapPathSpace g) × I ↦
        r.1.2.val.2 (scaleUnitInterval (unitInterval.symm r.1.1, r.2))
      exact continuous_eval.comp
        ((continuous_snd.comp
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_fst))).prodMk
          (scaleUnitInterval.continuous.comp
            ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
              continuous_snd)))
    map_zero_left := fun q ↦ by
      ext t
      · rfl
      · dsimp only [ContinuousMap.comp_apply, mapPathInclude, mapPathFst, ContinuousMap.coe_mk,
          ContinuousMap.const_apply]
        have h1 : scaleUnitInterval (unitInterval.symm 0, t) = 0 :=
          Subtype.ext (by simp [scaleUnitInterval])
        rw [h1, q.property]; rfl
    map_one_left := fun q ↦ by
      ext t
      · rfl
      · dsimp only [ContinuousMap.id_apply, ContinuousMap.coe_mk]
        have h0 : scaleUnitInterval (unitInterval.symm 1, t) = t :=
          Subtype.ext (by simp [scaleUnitInterval])
        rw [h0] }⟩

private def pathSpaceHomotopyPostcompMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {f₁ f₂ : C(A, B)} (H : f₁.Homotopy f₂) :
    (⟨fun γ : C(I, A) ↦ f₁.comp γ, continuous_postcomp f₁⟩ : C(C(I, A), C(I, B))).Homotopy
      ⟨fun γ : C(I, A) ↦ f₂.comp γ, continuous_postcomp f₂⟩ where
  toContinuousMap :=
    (H.toContinuousMap.comp
      ⟨fun p : (I × C(I, A)) × I ↦ (p.1.1, p.1.2 p.2),
        (continuous_fst.comp continuous_fst).prodMk
          (continuous_eval.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩).curry
  map_zero_left γ := by ext t; exact H.apply_zero (γ t)
  map_one_left γ := by ext t; exact H.apply_one (γ t)

private def pathSpaceHomotopyEquivMap {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₕ B) : C(I, A) ≃ₕ C(I, B) where
  toFun := ⟨fun γ ↦ e.toFun.comp γ, continuous_postcomp e.toFun⟩
  invFun := ⟨fun δ ↦ e.invFun.comp δ, continuous_postcomp e.invFun⟩
  left_inv := let ⟨H⟩ := e.left_inv; ⟨pathSpaceHomotopyPostcompMap H⟩
  right_inv := let ⟨H⟩ := e.right_inv; ⟨pathSpaceHomotopyPostcompMap H⟩

private theorem mapTopologicalComplexityCount_eq_mapPathProj (g : C(X, Y)) :
    mapTopologicalComplexityCount g = mapTopologicalComplexityCount (mapPathProj g) := by
  rw [mapTopologicalComplexityCount_def, mapTopologicalComplexityCount_def]
  let e := mapPathHomotopyEquiv g
  have hsq : ((e.prodCongr (HomotopyEquiv.refl Y)).toFun.comp (mapPathEndpoints g)).Homotopic
      ((mapPathEndpoints (mapPathProj g)).comp (pathSpaceHomotopyEquivMap e).toFun) := by
    have heq : (e.prodCongr (HomotopyEquiv.refl Y)).toFun.comp (mapPathEndpoints g) =
        (mapPathEndpoints (mapPathProj g)).comp (pathSpaceHomotopyEquivMap e).toFun := by
      ext γ <;> rfl
    exact heq ▸ Homotopic.refl _
  exact sectionalCategoryCount_univ_eq_of_homotopyEquiv
    (pathSpaceHomotopyEquivMap e) (e.prodCongr (HomotopyEquiv.refl Y)) hsq

private def mapEndpointsLiftBase {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd, A) where
  toFun q := q.val.1.1
  continuous_toFun := continuous_fst.comp (continuous_fst.comp continuous_subtypeVal)

private def mapEndpointsLiftHomotopy {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    C(I × BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd, B) where
  toFun r := r.2.val.2 r.1
  continuous_toFun :=
    continuous_eval.comp
      ((continuous_snd.comp (continuous_subtypeVal.comp continuous_snd)).prodMk continuous_fst)

private noncomputable def mapEndpointsLift {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)}
    (hf : IsHurewiczFibration.{max u v} f) :
    C(BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd, C(I, A)) :=
  let PB := BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd
  let L := Classical.choose (hf.hasHomotopyLiftingProperty PB
    (mapEndpointsLiftBase f) (mapEndpointsLiftHomotopy f) fun q ↦ q.property.1)
  (L.comp ContinuousMap.prodSwap).curry

private theorem mapEndpointsLift_apply_zero {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)}
    (hf : IsHurewiczFibration.{max u v} f)
    (q : BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd) :
    mapEndpointsLift hf q 0 = q.val.1.1 := by
  let PB := BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd
  exact (Classical.choose_spec (hf.hasHomotopyLiftingProperty PB
    (mapEndpointsLiftBase f) (mapEndpointsLiftHomotopy f) fun q ↦ q.property.1)).2 q

private theorem apply_mapEndpointsLift {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)}
    (hf : IsHurewiczFibration.{max u v} f)
    (q : BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd) (t : I) :
    f (mapEndpointsLift hf q t) = q.val.2 t := by
  let PB := BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd
  exact congrFun (Classical.choose_spec (hf.hasHomotopyLiftingProperty PB
    (mapEndpointsLiftBase f) (mapEndpointsLiftHomotopy f) fun q ↦ q.property.1)).1 (t, q)

private noncomputable def mapEndpointsFiberHomotopyEquiv {A : Type u} {B : Type v}
    [TopologicalSpace A] [TopologicalSpace B] {f : C(A, B)}
    (hf : IsHurewiczFibration.{max u v} f) :
    FiberHomotopyEquiv (mapPathEndpoints f)
      (BinaryPathPullback.proj (f.comp ContinuousMap.fst) ContinuousMap.snd) where
  toFun :=
    ⟨fun γ ↦ ⟨((γ 0, f (γ 1)), f.comp γ), rfl, rfl⟩,
      (((continuous_eval_const 0).prodMk (f.continuous.comp (continuous_eval_const 1))).prodMk
        (continuous_postcomp f)).subtype_mk _⟩
  invFun := mapEndpointsLift hf
  comp_toFun := rfl
  comp_invFun := ContinuousMap.ext fun q ↦ Prod.ext (mapEndpointsLift_apply_zero hf q)
    ((apply_mapEndpointsLift hf q 1).trans q.property.2)
  left_inv := by
    let toPB : C(C(I, A), BinaryPathPullback (f.comp ContinuousMap.fst) ContinuousMap.snd) :=
      ⟨fun γ ↦ ⟨((γ 0, f (γ 1)), f.comp γ), rfl, rfl⟩,
        (((continuous_eval_const 0).prodMk (f.continuous.comp (continuous_eval_const 1))).prodMk
          (continuous_postcomp f)).subtype_mk _⟩
    let uMap : C(ULift.{v} C(I, A) × I, C(I, A) × I) :=
      ⟨fun q ↦ (q.1.down, q.2), (continuous_induced_dom.comp continuous_fst).prodMk continuous_snd⟩
    let γbase : C(ULift.{v} C(I, A) × I, B) :=
      (⟨fun p : C(I, A) × I ↦ f (p.1 p.2),
        f.continuous.comp (continuous_eval.comp (continuous_fst.prodMk continuous_snd))⟩ :
        C(C(I, A) × I, B)).comp uMap
    let α₁ : C(ULift.{v} C(I, A) × I, A) :=
      ({ toFun := fun p : C(I, A) × I ↦ mapEndpointsLift hf (toPB p.1) p.2
         continuous_toFun := continuous_eval.comp
           (((mapEndpointsLift hf).continuous.comp
             (toPB.continuous.comp continuous_fst)).prodMk continuous_snd) } :
        C(C(I, A) × I, A)).comp uMap
    let α₂ : C(ULift.{v} C(I, A) × I, A) :=
      (⟨fun p : C(I, A) × I ↦ p.1 p.2,
        continuous_eval.comp (continuous_fst.prodMk continuous_snd)⟩ :
        C(C(I, A) × I, A)).comp uMap
    obtain ⟨G, hG₀, hG₁, hGbot, hGover⟩ := hf.exists_homotopy_lifts γbase α₁ α₂
      (fun y t ↦ apply_mapEndpointsLift hf (toPB y.down) t) (fun _ _ ↦ rfl)
      (fun y ↦ mapEndpointsLift_apply_zero hf (toPB y.down))
    let invMap : C((I × C(I, A)) × I, ULift.{v} C(I, A) × (I × I)) :=
      ⟨fun q ↦ (ULift.up q.1.2, (q.1.1, q.2)),
        ((@Homeomorph.ulift C(I, A)).continuous_symm.comp
          (continuous_snd.comp continuous_fst)).prodMk
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)⟩
    refine ⟨{
      toContinuousMap := (G.comp invMap).curry
      map_zero_left := fun γ ↦ ContinuousMap.ext fun t ↦ hG₀ (ULift.up γ) t
      map_one_left := fun γ ↦ ContinuousMap.ext fun t ↦ hG₁ (ULift.up γ) t
      prop' := fun s ↦ ContinuousMap.ext fun γ ↦
        Prod.ext ((hGbot (ULift.up γ) s).trans (mapEndpointsLift_apply_zero hf (toPB γ)))
          (hGover (ULift.up γ) s 1) }⟩
  right_inv := ⟨(HomotopyWith.refl (.id _)
    (BinaryPathPullback.proj (f.comp ContinuousMap.fst) ContinuousMap.snd).comp_id).cast
    (ContinuousMap.ext fun q ↦ Subtype.ext (Prod.ext
      (Prod.ext (mapEndpointsLift_apply_zero hf q)
          ((apply_mapEndpointsLift hf q 1).trans q.property.2))
      (ContinuousMap.ext fun t ↦ apply_mapEndpointsLift hf q t)).symm) rfl⟩

/-- **Binary homotopic distance characterization of map topological complexity**: for every
continuous map `g : C(X, Y)`,
`mapTopologicalComplexityCount g = binaryHomotopicDistanceCount (g.comp ContinuousMap.fst)
ContinuousMap.snd univ`. -/
theorem mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount (g : C(X, Y)) :
    mapTopologicalComplexityCount g =
      binaryHomotopicDistanceCount (g.comp ContinuousMap.fst) ContinuousMap.snd univ := by
  rw [mapTopologicalComplexityCount_eq_mapPathProj g, mapTopologicalComplexityCount_def]
  have hfib : IsHurewiczFibration.{max (max u v) v} (mapPathProj g) :=
    isHurewiczFibration_mapPathProj.{max (max u v) v} g
  let Φ := mapEndpointsFiberHomotopyEquiv hfib
  have hsq : ((HomotopyEquiv.refl (MapPathSpace g × Y)).toFun.comp
      (mapPathEndpoints (mapPathProj g))).Homotopic
      ((BinaryPathPullback.proj ((mapPathProj g).comp ContinuousMap.fst)
        ContinuousMap.snd).comp Φ.toHomotopyEquiv.toFun) := by
    have heq : (HomotopyEquiv.refl (MapPathSpace g × Y)).toFun.comp
        (mapPathEndpoints (mapPathProj g)) =
        (BinaryPathPullback.proj ((mapPathProj g).comp ContinuousMap.fst)
          ContinuousMap.snd).comp Φ.toHomotopyEquiv.toFun := by
      ext γ <;> simp [Φ, mapEndpointsFiberHomotopyEquiv]
    exact heq ▸ Homotopic.refl _
  rw [sectionalCategoryCount_univ_eq_of_homotopyEquiv Φ.toHomotopyEquiv
      (HomotopyEquiv.refl (MapPathSpace g × Y)) hsq,
    ← binaryHomotopicDistanceCount_eq_sectionalCategoryCount]
  let e := mapPathHomotopyEquiv g
  exact homotopicDistanceCount_eq_of_homotopyEquiv
    (f := fun b : Bool ↦ cond b (ContinuousMap.snd : C(MapPathSpace g × Y, Y))
      ((mapPathProj g).comp ContinuousMap.fst))
    (f' := fun b : Bool ↦ cond b (ContinuousMap.snd : C(X × Y, Y))
      (g.comp ContinuousMap.fst))
    (HomotopyEquiv.refl Y) (e.prodCongr (HomotopyEquiv.refl Y))
    (fun b ↦ by cases b <;> exact Homotopic.refl _)

/-- **Normalized binary homotopic distance characterization**: for every continuous map
`g : C(X, Y)`,
`mapTopologicalComplexity g = binaryHomotopicDistance (g.comp ContinuousMap.fst) ContinuousMap.snd`.
-/
theorem mapTopologicalComplexity_eq_binaryHomotopicDistance (g : C(X, Y)) :
    mapTopologicalComplexity g =
      binaryHomotopicDistance (g.comp ContinuousMap.fst) ContinuousMap.snd := by
  rw [mapTopologicalComplexity_def, binaryHomotopicDistance_def,
    mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount]

/-- **General precomposition monotonicity**: for all continuous maps `g : C(X, Y)` and
`k : C(X', X)`, `mapTopologicalComplexityCount (g.comp k) ≤ mapTopologicalComplexityCount g`. -/
theorem mapTopologicalComplexityCount_comp_right_le {X' : Type*} [TopologicalSpace X']
    (g : C(X, Y)) (k : C(X', X)) :
    mapTopologicalComplexityCount (g.comp k) ≤ mapTopologicalComplexityCount g := by
  rw [mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
    mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
    binaryHomotopicDistanceCount_def, binaryHomotopicDistanceCount_def]
  let φ : C(X' × Y, X × Y) := k.prodMap (ContinuousMap.id Y)
  have hcomp : (fun b : Bool ↦ cond b (ContinuousMap.snd : C(X' × Y, Y))
      ((g.comp k).comp ContinuousMap.fst)) =
      fun b : Bool ↦ (cond b (ContinuousMap.snd : C(X × Y, Y))
        (g.comp ContinuousMap.fst)).comp φ := by
    funext b
    cases b <;> ext q <;> rfl
  rw [hcomp]
  have hpre : (univ : Set (X' × Y)) = φ ⁻¹' univ := (preimage_univ (f := φ)).symm
  rw [hpre]
  exact homotopicDistanceCount_comp_right_le _ φ univ

/-- **Left-invertible precomposition inequality**: if `(k'.comp k).Homotopic (ContinuousMap.id X')`,
then `mapTopologicalComplexityCount (g.comp k) ≤ mapTopologicalComplexityCount g`. -/
theorem mapTopologicalComplexityCount_comp_right_le_of_left_inv {X' : Type*} [TopologicalSpace X']
    (g : C(X, Y)) {k : C(X', X)} {k' : C(X, X')}
    (_hk : (k'.comp k).Homotopic (ContinuousMap.id X')) :
    mapTopologicalComplexityCount (g.comp k) ≤ mapTopologicalComplexityCount g :=
  mapTopologicalComplexityCount_comp_right_le g k

/-- **Fibration precomposition inequality**: for any surjective Hurewicz fibration `k : C(X', X)`
and continuous map `g : C(X, Y)`,
`mapTopologicalComplexityCount (g.comp k) ≤ mapTopologicalComplexityCount g`. -/
theorem mapTopologicalComplexityCount_comp_right_le_of_fibration {X' : Type*} [TopologicalSpace X']
    (g : C(X, Y)) {k : C(X', X)} (_hk : IsHurewiczFibration.{w} k)
    (_hsurj : Function.Surjective k) :
    mapTopologicalComplexityCount (g.comp k) ≤ mapTopologicalComplexityCount g :=
  mapTopologicalComplexityCount_comp_right_le g k

/-- **Right-invertible precomposition inequality**: if `(k.comp k').Homotopic (ContinuousMap.id X)`,
then `mapTopologicalComplexityCount g ≤ mapTopologicalComplexityCount (g.comp k)`. -/
theorem mapTopologicalComplexityCount_le_comp_right_of_right_inv {X' : Type*} [TopologicalSpace X']
    (g : C(X, Y)) {k : C(X', X)} {k' : C(X, X')}
    (hk : (k.comp k').Homotopic (ContinuousMap.id X)) :
    mapTopologicalComplexityCount g ≤ mapTopologicalComplexityCount (g.comp k) := by
  have hhom : g.Homotopic ((g.comp k).comp k') := by
    have h1 : (g.comp (ContinuousMap.id X)).Homotopic (g.comp (k.comp k')) :=
      (Homotopic.refl g).comp hk.symm
    simpa [ContinuousMap.comp_id, ContinuousMap.comp_assoc] using h1
  have hcongr :
      mapTopologicalComplexityCount g = mapTopologicalComplexityCount ((g.comp k).comp k') := by
    rw [mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
      mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount]
    exact binaryHomotopicDistanceCount_congr
      (hhom.comp (Homotopic.refl (ContinuousMap.fst : C(X × Y, X))))
      (Homotopic.refl ContinuousMap.snd) univ
  rw [hcongr]
  exact mapTopologicalComplexityCount_comp_right_le (g.comp k) k'

/-- **Fiber homotopy equivalence invariance of map topological complexity**: given homotopy
inverse maps `u : C(Y, Z)` and `v : C(Z, Y)` intertwining `g : C(X, Y)` and `g' : C(X, Z)`
(`u.comp g = g'` and `v.comp g' = g`),
`mapTopologicalComplexityCount g = mapTopologicalComplexityCount g'`. -/
theorem mapTopologicalComplexityCount_eq_of_fiberHomotopyEquiv {g : C(X, Y)} {g' : C(X, Z)}
    (u : C(Y, Z)) (v : C(Z, Y)) (hug : u.comp g = g') (_hvg : v.comp g' = g)
    (huv : (u.comp v).Homotopic (ContinuousMap.id Z))
    (hvu : (v.comp u).Homotopic (ContinuousMap.id Y)) :
    mapTopologicalComplexityCount g = mapTopologicalComplexityCount g' := by
  rw [mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
    mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
    binaryHomotopicDistanceCount_def, binaryHomotopicDistanceCount_def]
  let eYZ : Y ≃ₕ Z := ⟨u, v, hvu, huv⟩
  exact homotopicDistanceCount_eq_of_homotopyEquiv
    (f := fun b : Bool ↦ cond b (ContinuousMap.snd : C(X × Y, Y)) (g.comp ContinuousMap.fst))
    (f' := fun b : Bool ↦ cond b (ContinuousMap.snd : C(X × Z, Z)) (g'.comp ContinuousMap.fst))
    eYZ ((HomotopyEquiv.refl X).prodCongr eYZ.symm)
    (fun b ↦ by
      cases b with
      | false =>
        dsimp only [eYZ, cond]
        have heq : u.comp ((g.comp ContinuousMap.fst).comp
            ((HomotopyEquiv.refl X).prodCongr eYZ.symm).toFun) =
            g'.comp ContinuousMap.fst := by
          ext q
          exact congrArg (fun h : C(X, Z) ↦ h q.1) hug
        rw [heq]
      | true =>
        dsimp only [eYZ, cond]
        have heq : u.comp ((ContinuousMap.snd : C(X × Y, Y)).comp
            ((HomotopyEquiv.refl X).prodCongr eYZ.symm).toFun) =
            (u.comp v).comp ContinuousMap.snd := rfl
        rw [heq]
        exact (huv.comp (Homotopic.refl ContinuousMap.snd)).trans
          (by rw [ContinuousMap.id_comp]))

variable (Y) in
/-- **Identity specialization**: `mapTopologicalComplexityCount (ContinuousMap.id Y)` equals
`topologicalComplexityCount Y`. -/
@[simp, grind =] theorem mapTopologicalComplexityCount_id_eq :
    mapTopologicalComplexityCount (ContinuousMap.id Y) = topologicalComplexityCount Y :=
  rfl

variable (Y) in
/-- **Normalized identity specialization**: `mapTopologicalComplexity (ContinuousMap.id Y)` equals
`topologicalComplexity Y`. -/
@[simp, grind =] theorem mapTopologicalComplexity_id_eq :
    mapTopologicalComplexity (ContinuousMap.id Y) = topologicalComplexity Y :=
  rfl

/-- **Target-space upper bound**: for every continuous map `g : C(X, Y)`,
`mapTopologicalComplexityCount g ≤ topologicalComplexityCount Y`. -/
theorem mapTopologicalComplexityCount_le_topologicalComplexityCount_target (g : C(X, Y)) :
    mapTopologicalComplexityCount g ≤ topologicalComplexityCount Y := by
  have h := mapTopologicalComplexityCount_comp_right_le (ContinuousMap.id Y) g
  simpa [ContinuousMap.id_comp, mapTopologicalComplexityCount_id_eq] using h

/-- **Source-space upper bound**: whenever `g : C(X, Y)` admits a global homotopy right inverse
`sec : C(Y, X)` with `(g.comp sec).Homotopic (ContinuousMap.id Y)`,
`mapTopologicalComplexityCount g ≤ topologicalComplexityCount X`. -/
theorem mapTopologicalComplexityCount_le_topologicalComplexityCount_source (g : C(X, Y))
    (sec : C(Y, X)) (hsec : (g.comp sec).Homotopic (ContinuousMap.id Y)) :
    mapTopologicalComplexityCount g ≤ topologicalComplexityCount X := by
  rw [mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
    topologicalComplexityCount_eq_binaryHomotopicDistanceCount_proj]
  have hright : (ContinuousMap.snd : C(X × Y, Y)).Homotopic
      (g.comp (sec.comp ContinuousMap.snd)) := by
    have h1 : ((ContinuousMap.id Y).comp (ContinuousMap.snd : C(X × Y, Y))).Homotopic
        ((g.comp sec).comp ContinuousMap.snd) :=
      hsec.symm.comp (Homotopic.refl ContinuousMap.snd)
    simpa [ContinuousMap.id_comp, ContinuousMap.comp_assoc] using h1
  rw [binaryHomotopicDistanceCount_congr (Homotopic.refl _) hright univ,
    binaryHomotopicDistanceCount_def, binaryHomotopicDistanceCount_def]
  have hleft : (fun b : Bool ↦ cond b (g.comp (sec.comp ContinuousMap.snd))
      (g.comp ContinuousMap.fst)) =
      fun b : Bool ↦ g.comp (cond b (sec.comp ContinuousMap.snd) ContinuousMap.fst) := by
    funext b; cases b <;> rfl
  rw [hleft]
  refine (homotopicDistanceCount_comp_left_le _ g (fun _ ↦ Homotopic.refl g) univ).trans ?_
  let ψ : C(X × Y, X × X) := (ContinuousMap.id X).prodMap sec
  have hcomp : (fun b : Bool ↦ cond b (sec.comp (ContinuousMap.snd : C(X × Y, Y)))
      ContinuousMap.fst) =
      fun b : Bool ↦ (cond b (ContinuousMap.snd : C(X × X, X)) ContinuousMap.fst).comp ψ := by
    funext b; cases b <;> ext q <;> rfl
  rw [hcomp]
  have hpre : (univ : Set (X × Y)) = ψ ⁻¹' univ := (preimage_univ (f := ψ)).symm
  rw [hpre]
  exact homotopicDistanceCount_comp_right_le _ ψ univ
end MapTopologicalComplexity

/-! ### 3. Higher Topological Complexity of a Fibration -/

section FibrationHigherTopologicalComplexity
universe w u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Unnormalized `n`-th topological complexity count of a fibration `f : C(X, Y)` in the
homotopic-distance model:
`homotopicDistanceCount (fun i : Fin n ↦ f.comp (ContinuousMap.eval i)) univ`. -/
noncomputable def fibrationHigherTopologicalComplexityDistCount (n : ℕ) (f : C(X, Y)) : ℕ∞ :=
  homotopicDistanceCount (fun i : Fin n ↦ f.comp (ContinuousMap.eval i)) univ

/-- Normalized `n`-th topological complexity of a fibration `f : C(X, Y)` in the
homotopic-distance model. -/
noncomputable def fibrationHigherTopologicalComplexityDist (n : ℕ) (f : C(X, Y)) : ℕ∞ :=
  fibrationHigherTopologicalComplexityDistCount n f - 1

/-- Definitional unfolding of `fibrationHigherTopologicalComplexityDistCount n f`. -/
theorem fibrationHigherTopologicalComplexityDistCount_def (n : ℕ) (f : C(X, Y)) :
    fibrationHigherTopologicalComplexityDistCount n f =
      homotopicDistanceCount (fun i : Fin n ↦ f.comp (ContinuousMap.eval i)) univ := rfl

/-- Definitional unfolding of `fibrationHigherTopologicalComplexityDist n f`. -/
theorem fibrationHigherTopologicalComplexityDist_def (n : ℕ) (f : C(X, Y)) :
    fibrationHigherTopologicalComplexityDist n f =
      fibrationHigherTopologicalComplexityDistCount n f - 1 := rfl

/-- Target-space upper bound for `fibrationHigherTopologicalComplexityDistCount`. -/
theorem fibrationHigherTopologicalComplexityDistCount_le_target (n : ℕ) (f : C(X, Y)) :
    fibrationHigherTopologicalComplexityDistCount n f ≤ higherTopologicalComplexityCount Y n := by
  rw [fibrationHigherTopologicalComplexityDistCount_def,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  let F : C(Fin n → X, Fin n → Y) :=
    ⟨fun x i ↦ f (x i), continuous_pi fun i ↦ f.continuous.comp (continuous_apply i)⟩
  have hcomp : (fun i : Fin n ↦ f.comp (ContinuousMap.eval i)) =
      fun i : Fin n ↦ (ContinuousMap.eval i : C(Fin n → Y, Y)).comp F := by
    funext i; ext x; rfl
  rw [hcomp]
  have hpre : (univ : Set (Fin n → X)) = F ⁻¹' univ := (preimage_univ (f := F)).symm
  rw [hpre]
  exact homotopicDistanceCount_comp_right_le _ F univ

/-- Source-space upper bound for `fibrationHigherTopologicalComplexityDistCount`. -/
theorem fibrationHigherTopologicalComplexityDistCount_le_source (n : ℕ) (f : C(X, Y)) :
    fibrationHigherTopologicalComplexityDistCount n f ≤ higherTopologicalComplexityCount X n := by
  rw [fibrationHigherTopologicalComplexityDistCount_def,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  exact homotopicDistanceCount_comp_left_le _ f (fun _ ↦ Homotopic.refl f) univ

/-- Identity specialization of `fibrationHigherTopologicalComplexityDistCount`. -/
@[simp, grind =] theorem fibrationHigherTopologicalComplexityDistCount_id_eq (n : ℕ) :
    fibrationHigherTopologicalComplexityDistCount n (ContinuousMap.id X) =
      higherTopologicalComplexityCount X n := by
  rw [fibrationHigherTopologicalComplexityDistCount_def,
    higherTopologicalComplexityCount_eq_homotopicDistanceCount]
  congr 1

/-- Induced multi-path endpoint projection `MultiPathSpace X (Fin n) → (Fin n → Y)` sending
`α ↦ fun i ↦ f (α.1 i 1)`. -/
def inducedMultiPathEndpoints (n : ℕ) (f : C(X, Y)) :
    C(MultiPathSpace X (Fin n), Fin n → Y) where
  toFun α i := f (α.val i 1)
  continuous_toFun :=
    continuous_pi fun i ↦ f.continuous.comp ((continuous_eval_const 1).comp
      ((continuous_apply i).comp continuous_subtypeVal))

/-- Evaluation of `inducedMultiPathEndpoints n f α`. -/
@[simp, grind =] theorem inducedMultiPathEndpoints_apply (n : ℕ) (f : C(X, Y))
    (α : MultiPathSpace X (Fin n)) :
    inducedMultiPathEndpoints n f α = fun i ↦ f (α.val i 1) := rfl

private def finSuccProdHomeomorph (Z : Type*) [TopologicalSpace Z] (m : ℕ) :
    (Fin (m + 1) → Z) ≃ₜ Z × (Fin m → Z) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv x := Fin.cons_self_tail x
  right_inv _ := rfl
  continuous_toFun :=
    (continuous_apply 0).prodMk (continuous_pi fun i ↦ continuous_apply i.succ)
  continuous_invFun :=
    continuous_pi fun j ↦ Fin.cases continuous_fst (fun i ↦ (continuous_apply i).comp
      continuous_snd) j

private theorem isHurewiczFibration_piFin (n : ℕ) {f : C(X, Y)}
    (hf : IsHurewiczFibration.{w} f) :
    IsHurewiczFibration.{w} (fun x : Fin n → X ↦ fun i : Fin n ↦ f (x i)) := by
  induction n with
  | zero => exact isHurewiczFibration_of_subsingleton
  | succ m ih =>
    let eX := finSuccProdHomeomorph X m
    let eY := finSuccProdHomeomorph Y m
    have hprod : IsHurewiczFibration.{w}
        (Prod.map (⇑f) (fun x : Fin m → X ↦ fun i : Fin m ↦ f (x i))) :=
      hf.prodMap ih
    have hcomp := (eY.symm.isHurewiczFibration.comp hprod).comp_homeomorph eX
    have heq : (fun x : Fin (m + 1) → X ↦ fun i : Fin (m + 1) ↦ f (x i)) =
        (⇑eY.symm ∘ Prod.map (⇑f) (fun x : Fin m → X ↦ fun i : Fin m ↦ f (x i))) ∘ ⇑eX := by
      funext x i
      refine Fin.cases rfl (fun _ ↦ rfl) i
    rwa [← heq] at hcomp

/-- **Induced multi-path endpoint fibration**: whenever `f : C(X, Y)` is a Hurewicz fibration,
`inducedMultiPathEndpoints n f : MultiPathSpace X (Fin n) → (Fin n → Y)` is a Hurewicz fibration.
-/
theorem isHurewiczFibration_inducedMultiPathEndpoints (n : ℕ) {f : C(X, Y)}
    (hf : IsHurewiczFibration.{w} f) :
    IsHurewiczFibration.{w} (inducedMultiPathEndpoints n f) := by
  have hcomp := (isHurewiczFibration_piFin.{w} n hf).comp
    (isHurewiczFibration_multiPathEndpoints.{w} X (Fin n))
  have hfun : ⇑(inducedMultiPathEndpoints n f) =
      (fun x : Fin n → X ↦ fun i : Fin n ↦ f (x i)) ∘ ⇑(multiPathEndpoints X (Fin n)) := rfl
  rwa [← hfun] at hcomp

/-- Unnormalized `n`-th topological complexity count of `f : C(X, Y)` in the Schwarz-genus
model: `sectionalCategoryCount (inducedMultiPathEndpoints n f) univ`. -/
noncomputable def fibrationHigherTopologicalComplexitySecatCount (n : ℕ) (f : C(X, Y)) : ℕ∞ :=
  sectionalCategoryCount (inducedMultiPathEndpoints n f) univ

/-- Normalized `n`-th topological complexity of `f : C(X, Y)` in the Schwarz-genus model. -/
noncomputable def fibrationHigherTopologicalComplexitySecat (n : ℕ) (f : C(X, Y)) : ℕ∞ :=
  fibrationHigherTopologicalComplexitySecatCount n f - 1

/-- Definitional unfolding of `fibrationHigherTopologicalComplexitySecatCount n f`. -/
theorem fibrationHigherTopologicalComplexitySecatCount_def (n : ℕ) (f : C(X, Y)) :
    fibrationHigherTopologicalComplexitySecatCount n f =
      sectionalCategoryCount (inducedMultiPathEndpoints n f) univ := rfl

/-- Definitional unfolding of `fibrationHigherTopologicalComplexitySecat n f`. -/
theorem fibrationHigherTopologicalComplexitySecat_def (n : ℕ) (f : C(X, Y)) :
    fibrationHigherTopologicalComplexitySecat n f =
      fibrationHigherTopologicalComplexitySecatCount n f - 1 := rfl

/-- The induced multi-path pullback space
`{(x, β) ∈ X × MultiPathSpace Y (Fin n) | ∀ i, β.1 i 0 = f x}` of a map `f : C(X, Y)`. -/
abbrev InducedMultiPathPullback (n : ℕ) (f : C(X, Y)) : Type (max u v) :=
  {p : X × MultiPathSpace Y (Fin n) // ∀ i, p.2.val i 0 = f p.1}

namespace InducedMultiPathPullback

/-- Extensionality for points of `InducedMultiPathPullback n f`. -/
@[ext] theorem ext {n : ℕ} {f : C(X, Y)} {p q : InducedMultiPathPullback n f}
    (h₁ : p.val.1 = q.val.1) (h₂ : p.val.2 = q.val.2) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- Terminal endpoint projection `InducedMultiPathPullback n f → (Fin n → Y)` sending
`(x, β) ↦ fun i ↦ β.1 i 1`. -/
def proj (n : ℕ) (f : C(X, Y)) : C(InducedMultiPathPullback n f, Fin n → Y) where
  toFun p i := p.val.2.val i 1
  continuous_toFun :=
    continuous_pi fun i ↦ (continuous_eval_const 1).comp ((continuous_apply i).comp
      (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal)))

/-- Evaluation of `InducedMultiPathPullback.proj n f p`. -/
@[simp, grind =] theorem proj_apply (n : ℕ) (f : C(X, Y)) (p : InducedMultiPathPullback n f) :
    proj n f p = fun i ↦ p.val.2.val i 1 := rfl

private def baseProdMap (n : ℕ) (f : C(X, Y)) :
    C(X × (Fin n → Y), (Fin n → Y) × (Fin n → Y)) :=
  (⟨fun x _ ↦ f x, continuous_pi fun _ ↦ f.continuous⟩ : C(X, Fin n → Y)).comp ContinuousMap.fst
    |>.prodMk ContinuousMap.snd

private def homeomorphFreePathPullback (n : ℕ) (f : C(X, Y)) :
    InducedMultiPathPullback n f ≃ₜ
      {q : (X × (Fin n → Y)) × C(I, Fin n → Y) //
        baseProdMap n f q.1 = freePathEndpoints (Fin n → Y) q.2} where
  toFun p :=
    ⟨((p.val.1, fun i ↦ p.val.2.val i 1),
      ⟨fun t i ↦ p.val.2.val i t, continuous_pi fun i ↦ (p.val.2.val i).continuous⟩),
      Prod.ext (funext fun i ↦ (p.property i).symm) rfl⟩
  invFun q :=
    ⟨(q.val.1.1,
      ⟨fun i ↦ (ContinuousMap.eval i).comp q.val.2, fun i j ↦
        (congrFun (congrArg Prod.fst q.property) i).symm.trans
          (congrFun (congrArg Prod.fst q.property) j)⟩),
      fun i ↦ (congrFun (congrArg Prod.fst q.property) i).symm⟩
  left_inv _ := ext rfl (MultiPathSpace.ext fun _ ↦ ContinuousMap.ext fun _ ↦ rfl)
  right_inv q := by
    apply Subtype.ext
    refine Prod.ext (Prod.ext rfl ?_) (ContinuousMap.ext fun _ ↦ funext fun _ ↦ rfl)
    funext i
    exact (congrFun (congrArg Prod.snd q.property) i).symm
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_
      (ContinuousMap.continuous_of_continuous_uncurry _ ?_)) _
    · exact (continuous_fst.comp continuous_subtypeVal).prodMk
        (continuous_pi fun i ↦ (continuous_eval_const 1).comp ((continuous_apply i).comp
          (continuous_subtypeVal.comp (continuous_snd.comp continuous_subtypeVal))))
    · change Continuous fun r : InducedMultiPathPullback n f × I ↦ fun i : Fin n ↦ r.1.val.2.val i
        r.2
      exact continuous_pi fun i ↦ continuous_eval.comp (((continuous_apply i).comp
        (continuous_subtypeVal.comp
          (continuous_snd.comp (continuous_subtypeVal.comp continuous_fst)))).prodMk
        continuous_snd)
  continuous_invFun := by
    refine Continuous.subtype_mk
      ((continuous_fst.comp (continuous_fst.comp continuous_subtypeVal)).prodMk
        (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _)) _
    exact (continuous_postcomp (ContinuousMap.eval i)).comp
      (continuous_snd.comp continuous_subtypeVal)

/-- **Induced multi-path pullback Hurewicz fibration**: for every continuous map `f : C(X, Y)`,
`InducedMultiPathPullback.proj n f : InducedMultiPathPullback n f → (Fin n → Y)` is a Hurewicz
fibration. -/
theorem isHurewiczFibration_proj (n : ℕ) (f : C(X, Y)) :
    IsHurewiczFibration.{w} (proj n f) := by
  have hpb := (isHurewiczFibration_freePathEndpoints.{w} (Fin n → Y)).pullback (baseProdMap n f)
  have hfun : ⇑(proj n f) =
      (Prod.snd ∘ fun q : {q : (X × (Fin n → Y)) × C(I, Fin n → Y) //
        baseProdMap n f q.1 = freePathEndpoints (Fin n → Y) q.2} ↦ q.val.1) ∘
        ⇑(homeomorphFreePathPullback n f) := by funext x; rfl
  have hsnd : IsHurewiczFibration.{w} (Prod.snd : X × (Fin n → Y) → (Fin n → Y)) :=
    (isHurewiczFibration_fst.{w} X).comp_homeomorph (Homeomorph.prodComm X (Fin n → Y))
  have htot := (hsnd.comp hpb).comp_homeomorph (homeomorphFreePathPullback n f)
  rwa [← hfun] at htot
end InducedMultiPathPullback

private def inducedMultiPathLiftBase (n : ℕ) (f : C(X, Y)) :
    C(InducedMultiPathPullback n f × Fin n, X) where
  toFun r := r.1.val.1
  continuous_toFun := continuous_fst.comp (continuous_subtypeVal.comp continuous_fst)

private def inducedMultiPathLiftHomotopy (n : ℕ) (f : C(X, Y)) :
    C(I × (InducedMultiPathPullback n f × Fin n), Y) where
  toFun q := q.2.1.val.2.val q.2.2 q.1
  continuous_toFun := by
    have h_apply : Continuous (fun p : (Fin n → C(I, Y)) × Fin n ↦ p.1 p.2) :=
      continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i
    exact continuous_eval.comp
      ((h_apply.comp
        ((continuous_subtypeVal.comp
          (continuous_snd.comp
            (continuous_subtypeVal.comp (continuous_fst.comp continuous_snd)))).prodMk
          (continuous_snd.comp continuous_snd))).prodMk continuous_fst)

private noncomputable def inducedMultiPathLiftMap {n : ℕ} {f : C(X, Y)}
    (hf : IsHurewiczFibration.{max u v} f) :
    C(I × (InducedMultiPathPullback n f × Fin n), X) :=
  Classical.choose (hf.hasHomotopyLiftingProperty (InducedMultiPathPullback n f × Fin n)
    (inducedMultiPathLiftBase n f) (inducedMultiPathLiftHomotopy n f)
    fun r ↦ r.1.property r.2)

private theorem apply_inducedMultiPathLiftMap {n : ℕ} {f : C(X, Y)}
    (hf : IsHurewiczFibration.{max u v} f) (t : I) (p : InducedMultiPathPullback n f) (i : Fin n) :
    f (inducedMultiPathLiftMap hf (t, (p, i))) = p.val.2.val i t :=
  congrFun (Classical.choose_spec (hf.hasHomotopyLiftingProperty
    (InducedMultiPathPullback n f × Fin n)
    (inducedMultiPathLiftBase n f) (inducedMultiPathLiftHomotopy n f)
    fun r ↦ r.1.property r.2)).1 (t, (p, i))

private theorem inducedMultiPathLiftMap_zero {n : ℕ} {f : C(X, Y)}
    (hf : IsHurewiczFibration.{max u v} f) (p : InducedMultiPathPullback n f) (i : Fin n) :
    inducedMultiPathLiftMap hf (0, (p, i)) = p.val.1 :=
  (Classical.choose_spec (hf.hasHomotopyLiftingProperty (InducedMultiPathPullback n f × Fin n)
    (inducedMultiPathLiftBase n f) (inducedMultiPathLiftHomotopy n f)
    fun r ↦ r.1.property r.2)).2 (p, i)

private noncomputable def inducedMultiPathEndpoints_fiberHomotopyEquiv {n : ℕ} (hn : 0 < n)
    {f : C(X, Y)} (hf : IsHurewiczFibration.{max u v} f) :
    FiberHomotopyEquiv (inducedMultiPathEndpoints n f) (InducedMultiPathPullback.proj n f) where
  toFun :=
    { toFun := fun α ↦
        ⟨(α.val ⟨0, hn⟩ 0, ⟨fun i ↦ f.comp (α.val i), fun i j ↦ congrArg f (α.property i j)⟩),
          fun i ↦ congrArg f (α.property i ⟨0, hn⟩)⟩
      continuous_toFun := by
        let i₀ : Fin n := ⟨0, hn⟩
        refine Continuous.subtype_mk (Continuous.prodMk
          ((continuous_eval_const 0).comp ((continuous_apply i₀).comp continuous_subtypeVal))
          (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _)) _
        exact (continuous_postcomp f).comp ((continuous_apply i).comp continuous_subtypeVal) }
  invFun :=
    { toFun := fun p ↦
        ⟨fun i ↦ ⟨fun t ↦ inducedMultiPathLiftMap hf (t, (p, i)),
          (inducedMultiPathLiftMap hf).continuous.comp
            (continuous_id.prodMk (continuous_const.prodMk continuous_const))⟩,
          fun i j ↦ (inducedMultiPathLiftMap_zero hf p i).trans
            (inducedMultiPathLiftMap_zero hf p j).symm⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun i ↦
          ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
        change Continuous fun q : InducedMultiPathPullback n f × I ↦
          inducedMultiPathLiftMap hf (q.2, (q.1, i))
        exact (inducedMultiPathLiftMap hf).continuous.comp
          (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)) }
  comp_toFun := rfl
  comp_invFun := ContinuousMap.ext fun p ↦ funext fun i ↦
    apply_inducedMultiPathLiftMap hf 1 p i
  left_inv := by
    let i₀ : Fin n := ⟨0, hn⟩
    let toPB : C(MultiPathSpace X (Fin n), InducedMultiPathPullback n f) :=
      { toFun := fun α ↦
          ⟨(α.val i₀ 0, ⟨fun i ↦ f.comp (α.val i), fun i j ↦ congrArg f (α.property i j)⟩),
            fun i ↦ congrArg f (α.property i i₀)⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk
            ((continuous_eval_const 0).comp ((continuous_apply i₀).comp continuous_subtypeVal))
            (Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _)) _
          exact (continuous_postcomp f).comp ((continuous_apply i).comp continuous_subtypeVal) }
    let uMap : C(ULift.{v} (MultiPathSpace X (Fin n) × Fin n) × I,
        (MultiPathSpace X (Fin n) × Fin n) × I) :=
      ⟨fun q ↦ (q.1.down, q.2), (continuous_induced_dom.comp continuous_fst).prodMk continuous_snd⟩
    let evalPath0 : C((MultiPathSpace X (Fin n) × Fin n) × I, X) :=
      { toFun := fun q ↦ q.1.1.val q.1.2 q.2
        continuous_toFun := by
          have h_apply : Continuous (fun p : (Fin n → C(I, X)) × Fin n ↦ p.1 p.2) :=
            continuous_prod_of_discrete_right.mpr fun i ↦ continuous_apply i
          exact continuous_eval.comp
            ((h_apply.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
              continuous_snd)).comp continuous_fst |>.prodMk continuous_snd) }
    let α₁0 : C((MultiPathSpace X (Fin n) × Fin n) × I, X) :=
      { toFun := fun q ↦ inducedMultiPathLiftMap hf (q.2, (toPB q.1.1, q.1.2))
        continuous_toFun := (inducedMultiPathLiftMap hf).continuous.comp
          (continuous_snd.prodMk
            ((toPB.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
              (continuous_snd.comp continuous_fst))) }
    obtain ⟨G, hG₀, hG₁, hGbot, hGover⟩ := hf.exists_homotopy_lifts ((f.comp evalPath0).comp uMap)
      (α₁0.comp uMap) (evalPath0.comp uMap)
      (fun r t ↦ apply_inducedMultiPathLiftMap hf t (toPB r.down.1) r.down.2)
      (fun _ _ ↦ rfl)
      (fun r ↦ (inducedMultiPathLiftMap_zero hf (toPB r.down.1) r.down.2).trans
        (r.down.1.property r.down.2 i₀).symm)
    let hUp : Continuous (ULift.up :
        MultiPathSpace X (Fin n) × Fin n → ULift.{v} (MultiPathSpace X (Fin n) × Fin n)) :=
      (@Homeomorph.ulift (MultiPathSpace X (Fin n) × Fin n)).continuous_symm
    let H : C(I × MultiPathSpace X (Fin n), MultiPathSpace X (Fin n)) :=
      ⟨fun p ↦
        ⟨fun i ↦ ⟨fun t ↦ G (ULift.up (p.2, i), (p.1, t)),
          G.continuous.comp
            ((hUp.comp continuous_const).prodMk (continuous_const.prodMk continuous_id))⟩,
          fun i j ↦
            ((hGbot (ULift.up (p.2, i)) p.1).trans
              (inducedMultiPathLiftMap_zero hf (toPB p.2) i)).trans
            ((hGbot (ULift.up (p.2, j)) p.1).trans
              (inducedMultiPathLiftMap_zero hf (toPB p.2) j)).symm⟩,
        by
          refine Continuous.subtype_mk (continuous_pi fun i ↦
            ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
          change Continuous fun q : (I × MultiPathSpace X (Fin n)) × I ↦
            G (ULift.up (q.1.2, i), (q.1.1, q.2))
          exact G.continuous.comp
            ((hUp.comp ((continuous_snd.comp continuous_fst).prodMk continuous_const)).prodMk
              ((continuous_fst.comp continuous_fst).prodMk continuous_snd))⟩
    refine ⟨{
      toContinuousMap := H
      map_zero_left := fun α ↦ MultiPathSpace.ext fun i ↦ ContinuousMap.ext fun t ↦
        hG₀ (ULift.up (α, i)) t
      map_one_left := fun α ↦ MultiPathSpace.ext fun i ↦ ContinuousMap.ext fun t ↦
        hG₁ (ULift.up (α, i)) t
      prop' := fun s ↦ ContinuousMap.ext fun α ↦ funext fun i ↦
        hGover (ULift.up (α, i)) s 1 }⟩
  right_inv := ⟨(HomotopyWith.refl (.id _) (InducedMultiPathPullback.proj n f).comp_id).cast
    (ContinuousMap.ext fun p ↦ InducedMultiPathPullback.ext
      (inducedMultiPathLiftMap_zero hf p ⟨0, hn⟩).symm
      (MultiPathSpace.ext fun i ↦ ContinuousMap.ext fun t ↦
        (apply_inducedMultiPathLiftMap hf t p i).symm)) rfl⟩

/-- **Pullback identification of fibration higher topological complexity**: for any positive
arity `0 < n` and Hurewicz fibration `f : C(X, Y)`,
`fibrationHigherTopologicalComplexitySecatCount n f = sectionalCategoryCount
(InducedMultiPathPullback.proj n f) univ`. -/
theorem fibrationHigherTopologicalComplexitySecatCount_eq_pullback {n : ℕ} (hn : 0 < n)
    {f : C(X, Y)} (hf : IsHurewiczFibration.{max u v} f) :
    fibrationHigherTopologicalComplexitySecatCount n f =
      sectionalCategoryCount (InducedMultiPathPullback.proj n f) univ := by
  let Φ := inducedMultiPathEndpoints_fiberHomotopyEquiv hn hf
  have hsq : ((HomotopyEquiv.refl (Fin n → Y)).toFun.comp (inducedMultiPathEndpoints n f)).Homotopic
      ((InducedMultiPathPullback.proj n f).comp Φ.toHomotopyEquiv.toFun) := by
    have heq : (HomotopyEquiv.refl (Fin n → Y)).toFun.comp (inducedMultiPathEndpoints n f) =
        (InducedMultiPathPullback.proj n f).comp Φ.toHomotopyEquiv.toFun := by
      ext α; simp [Φ, inducedMultiPathEndpoints_fiberHomotopyEquiv]
    exact heq ▸ Homotopic.refl _
  exact sectionalCategoryCount_univ_eq_of_homotopyEquiv Φ.toHomotopyEquiv
    (HomotopyEquiv.refl (Fin n → Y)) hsq

/-- **Normalized pullback identification**: for `0 < n` and Hurewicz fibration `f : C(X, Y)`,
`fibrationHigherTopologicalComplexitySecat n f = sectionalCategory
(InducedMultiPathPullback.proj n f)`. -/
theorem fibrationHigherTopologicalComplexitySecat_eq_pullback {n : ℕ} (hn : 0 < n)
    {f : C(X, Y)} (hf : IsHurewiczFibration.{max u v} f) :
    fibrationHigherTopologicalComplexitySecat n f =
      sectionalCategory (InducedMultiPathPullback.proj n f) := by
  rw [fibrationHigherTopologicalComplexitySecat_def, sectionalCategory_def,
    fibrationHigherTopologicalComplexitySecatCount_eq_pullback hn hf]
end FibrationHigherTopologicalComplexity

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/
section Witnesses
/-- On `ℝ`, `higherTopologicalComplexityCount ℝ n = 1` for every `n : ℕ`. -/
theorem higherTopologicalComplexityCount_real (n : ℕ) :
    higherTopologicalComplexityCount ℝ n = 1 :=
  higherTopologicalComplexityCount_eq_one_of_contractibleSpace ℝ n

/-- On `ℝ`, `higherTopologicalComplexity ℝ n = 0` for every `n : ℕ`. -/
theorem higherTopologicalComplexity_real (n : ℕ) :
    higherTopologicalComplexity ℝ n = 0 :=
  higherTopologicalComplexity_eq_zero_of_contractibleSpace ℝ n

/-- On `S¹`, `higherTopologicalComplexityCount Circle 2 = 2`. -/
theorem higherTopologicalComplexityCount_circle_two :
    higherTopologicalComplexityCount Circle 2 = 2 := by
  rw [higherTopologicalComplexityCount_two_eq,
    topologicalComplexityCount_eq_topologicalComplexity_add_one, topologicalComplexity_circle]; rfl

/-- On `S¹`, `higherTopologicalComplexity Circle 2 = 1`. -/
theorem higherTopologicalComplexity_circle_two :
    higherTopologicalComplexity Circle 2 = 1 := by
  rw [higherTopologicalComplexity_two_eq, topologicalComplexity_circle]

/-- Monotonicity lower bound on `Circle`: `2 ≤ higherTopologicalComplexityCount Circle n` for
`2 ≤ n`. -/
theorem higherTopologicalComplexityCount_circle_ge_two {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ higherTopologicalComplexityCount Circle n :=
  higherTopologicalComplexityCount_circle_two ▸ higherTopologicalComplexityCount_mono hn

/-- Monotonicity lower bound on `Circle`: `1 ≤ higherTopologicalComplexity Circle n` (`2 ≤ n`). -/
theorem higherTopologicalComplexity_circle_ge_one {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ higherTopologicalComplexity Circle n :=
  higherTopologicalComplexity_circle_two ▸ higherTopologicalComplexity_mono hn

/-- Explicit map topological complexity count of `id ℝ`: `1`. -/
theorem mapTopologicalComplexityCount_id_real :
    mapTopologicalComplexityCount (ContinuousMap.id ℝ) = 1 := by
  rw [mapTopologicalComplexityCount_id_eq,
    topologicalComplexityCount_eq_topologicalComplexity_add_one, topologicalComplexity_real]; rfl

/-- Explicit normalized map topological complexity of `id ℝ`: `0`. -/
theorem mapTopologicalComplexity_id_real :
    mapTopologicalComplexity (ContinuousMap.id ℝ) = 0 := by
  rw [mapTopologicalComplexity_id_eq, topologicalComplexity_real]

/-- Explicit map topological complexity count of `id Circle`: `2`. -/
theorem mapTopologicalComplexityCount_id_circle :
    mapTopologicalComplexityCount (ContinuousMap.id Circle) = 2 := by
  rw [mapTopologicalComplexityCount_id_eq,
    topologicalComplexityCount_eq_topologicalComplexity_add_one, topologicalComplexity_circle]; rfl

/-- Explicit normalized map topological complexity of `id Circle`: `1`. -/
theorem mapTopologicalComplexity_id_circle :
    mapTopologicalComplexity (ContinuousMap.id Circle) = 1 := by
  rw [mapTopologicalComplexity_id_eq, topologicalComplexity_circle]

/-- Disconnected-target sharpness witness on `Unit → Bool`. -/
theorem mapTopologicalComplexityCount_const_bool :
    mapTopologicalComplexityCount (ContinuousMap.const Unit false : C(Unit, Bool)) = ⊤ := by
  rw [mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
    binaryHomotopicDistanceCount_def, homotopicDistanceCount_eq_top_iff]
  refine fun n ↦ ⟨fun c ↦ ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp (c.subset_iUnion (mem_univ ((), true)))
  obtain ⟨H⟩ := c.pairwise_homotopic j false true
  let γ : I → Bool := fun t ↦ H (t, ⟨((), true), hj⟩)
  have hconst : γ 0 = γ 1 :=
    (H.continuous.comp (continuous_id.prodMk continuous_const)).isConst_of_preconnectedSpace 0 1
  dsimp only [γ] at hconst
  rw [H.apply_zero ⟨((), true), hj⟩, H.apply_one ⟨((), true), hj⟩] at hconst
  exact Bool.false_ne_true hconst

/-- Source-bound sharpness witness: based path-space evaluation `ev₁` on `Circle` has `TC_0 = 2`
while its contractible domain has `TC_0 = 1`. -/
theorem mapTopologicalComplexityCount_pathSpaceEval_circle :
    let P₀ := {γ : C(I, Circle) // γ 0 = 1}
    let ev₁ : C(P₀, Circle) :=
      ⟨fun γ ↦ γ.val 1, (continuous_eval_const 1).comp continuous_subtypeVal⟩
    topologicalComplexityCount P₀ = 1 ∧ mapTopologicalComplexityCount ev₁ = 2 := by
  intro P₀ ev₁
  let c₁ : P₀ := ⟨ContinuousMap.const I 1, rfl⟩
  let e : P₀ ≃ₕ Unit :=
    { toFun := ContinuousMap.const P₀ ()
      invFun := ContinuousMap.const Unit c₁
      left_inv := ⟨{
        toFun := fun p : I × P₀ ↦
          ⟨⟨fun t ↦ p.2.val (scaleUnitInterval (unitInterval.symm p.1, t)),
            p.2.val.continuous.comp (scaleUnitInterval.continuous.comp
              (continuous_const.prodMk continuous_id))⟩,
            by simp [scaleUnitInterval, p.2.property]⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
          change Continuous fun r : (I × P₀) × I ↦
            r.1.2.val (scaleUnitInterval (unitInterval.symm r.1.1, r.2))
          exact continuous_eval.comp
            ((continuous_subtypeVal.comp (continuous_snd.comp continuous_fst)).prodMk
              (scaleUnitInterval.continuous.comp
                ((unitInterval.continuous_symm.comp (continuous_fst.comp continuous_fst)).prodMk
                  continuous_snd)))
        map_zero_left := fun γ ↦ by
          ext t
          dsimp only [ContinuousMap.comp_apply, ContinuousMap.const_apply, ContinuousMap.coe_mk]
          have h1 : scaleUnitInterval (unitInterval.symm 0, t) = 0 :=
            Subtype.ext (by simp [scaleUnitInterval])
          rw [h1, γ.property]; rfl
        map_one_left := fun γ ↦ by
          ext t
          dsimp only [ContinuousMap.id_apply, ContinuousMap.coe_mk]
          have h0 : scaleUnitInterval (unitInterval.symm 1, t) = t :=
            Subtype.ext (by simp [scaleUnitInterval])
          rw [h0] }⟩
      right_inv := Homotopic.refl (ContinuousMap.id Unit) }
  have hP₀ : topologicalComplexityCount P₀ = 1 := by
    rw [e.topologicalComplexityCount_eq,
      topologicalComplexityCount_eq_topologicalComplexity_add_one,
      topologicalComplexity_eq_zero_iff.mpr inferInstance]; rfl
  refine ⟨hP₀, ?_⟩
  rw [mapTopologicalComplexityCount_eq_binaryHomotopicDistanceCount,
    binaryHomotopicDistanceCount_def]
  have hinv := homotopicDistanceCount_eq_of_homotopyEquiv
    (f := fun b : Bool ↦ cond b (ContinuousMap.snd : C(P₀ × Circle, Circle))
      (ev₁.comp ContinuousMap.fst))
    (f' := fun b : Bool ↦ cond b (ContinuousMap.id Circle) (ContinuousMap.const Circle 1))
    (HomotopyEquiv.refl Circle)
    ((e.prodCongr (HomotopyEquiv.refl Circle)).trans
      { toFun := ContinuousMap.snd
        invFun := (ContinuousMap.const Circle ()).prodMk (ContinuousMap.id Circle)
        left_inv := Homotopic.refl _
        right_inv := Homotopic.refl _ }).symm
    (fun b ↦ by cases b <;> exact Homotopic.refl _)
  rw [hinv, ← binaryHomotopicDistanceCount_def, binaryHomotopicDistanceCount_symm]
  exact binaryHomotopicDistanceCount_id_const_circle

/-- Normalized higher topological complexity of any map `f : C(ℝ, ℝ)` in the distance model: `0`. -/
@[simp, grind =] theorem fibrationHigherTopologicalComplexityDist_real (n : ℕ) (f : C(ℝ, ℝ)) :
    fibrationHigherTopologicalComplexityDist n f = 0 := by
  have h1 : fibrationHigherTopologicalComplexityDistCount n f = 1 :=
    le_antisymm ((fibrationHigherTopologicalComplexityDistCount_le_target n f).trans
        (higherTopologicalComplexityCount_real n).le)
      (Order.one_le_iff_pos.mpr (homotopicDistanceCount_pos_iff.mpr univ_nonempty))
  rw [fibrationHigherTopologicalComplexityDist_def, h1]; rfl

/-- Normalized higher topological complexity of `id ℝ` in the Schwarz-genus model: `0`. -/
@[simp, grind =] theorem fibrationHigherTopologicalComplexitySecat_id_real (n : ℕ) :
    fibrationHigherTopologicalComplexitySecat n (ContinuousMap.id ℝ) = 0 := by
  rw [fibrationHigherTopologicalComplexitySecat_def,
    fibrationHigherTopologicalComplexitySecatCount_def]
  exact higherTopologicalComplexity_real n

/-- Normalized higher topological complexity of `id Circle` at `n = 2` in the distance model: `1`.
-/
@[simp, grind =] theorem fibrationHigherTopologicalComplexityDist_id_circle_two :
    fibrationHigherTopologicalComplexityDist 2 (ContinuousMap.id Circle) = 1 := by
  rw [fibrationHigherTopologicalComplexityDist_def,
    fibrationHigherTopologicalComplexityDistCount_id_eq, ← higherTopologicalComplexity_def,
    higherTopologicalComplexity_circle_two]

/-- Normalized higher topological complexity of `id Circle` at `n = 2` in the genus model: `1`. -/
@[simp, grind =] theorem fibrationHigherTopologicalComplexitySecat_id_circle_two :
    fibrationHigherTopologicalComplexitySecat 2 (ContinuousMap.id Circle) = 1 := by
  rw [fibrationHigherTopologicalComplexitySecat_def,
    fibrationHigherTopologicalComplexitySecatCount_def]
  exact higherTopologicalComplexity_circle_two
end Witnesses
end TauCeti
