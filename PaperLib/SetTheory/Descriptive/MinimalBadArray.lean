module

public import PaperLib.SetTheory.Descriptive.BetterQuasiOrder

/-!
# Discrete Borel Bad Arrays and Nash-Williams's Minimal Bad Array Lemma

This module develops discrete Borel bad arrays on the Ramsey space $[\omega]^\infty$
(`Descriptive.InfSubNat`) and proves Nash-Williams's **Minimal Bad Array Lemma** in pure
$\mathrm{ZFC}$:

1. Discrete Borel measurability (`Descriptive.IsDiscreteMeasurable`) for maps
   $\varphi : [\omega]^\infty \to Q$ into arbitrary types $Q$, post-composition and shift-pair
   closure (`Descriptive.IsDiscreteMeasurable.comp`,
   `Descriptive.IsDiscreteMeasurable.comp₂_shiftMap`), and homogeneous Ramsey-cube extraction for
   better-binary-relations on countable types
   (`Descriptive.IsBetterBinaryRelation.exists_infSubCube_forall_of_isDiscreteMeasurable`).
2. Bad arrays on Ramsey cubes (`Descriptive.IsBadArrayOn`) and **Nash-Williams's Minimal Bad Array
   Lemma** (`Descriptive.exists_minimal_isBadArrayOn`): for any countable type $Q$, transitive
   well-founded relation `prec` on $Q$, and binary relation $R$ on $Q$ right-compatible with `prec`
   (`∀ a b c, R a b → prec b c → R a c`), every discrete-measurable bad array `(Y₀, φ₀)` for $R$
   restricts on some $Z \subseteq Y_0$ to a minimal bad array `(Z, φ)` admitting no bad array
   `(V, ψ)` on $V \subseteq Z$ with `prec (ψ X) (φ X)` for all $X \in [V]^\infty$.

## Main declarations

- `Descriptive.IsDiscreteMeasurable`, `Descriptive.IsDiscreteMeasurable.comp`,
  `Descriptive.IsDiscreteMeasurable.comp₂_shiftMap`: discrete Borel measurability on `InfSubNat`
  and countable-domain composition closure.
- `Descriptive.IsBetterBinaryRelation.exists_infSubCube_forall_of_isDiscreteMeasurable`:
  homogeneous Ramsey-cube extraction for better-binary-relations on countable types.
- `Descriptive.IsBadArrayOn`, `Descriptive.isBadArrayOn_ge_nat_min`,
  `Descriptive.not_isBadArrayOn_le_nat_min`,
  `Descriptive.exists_minimal_isBadArrayOn`: discrete-measurable bad arrays on Ramsey cubes,
  concrete positive and negative witnesses, and Nash-Williams's Minimal Bad Array Lemma.
-/

@[expose] public section

namespace Descriptive

section MinimalBadArray

open Set

/-- A map $\varphi : [\omega]^\infty \to Q$ is **discrete-measurable** if every singleton fiber
$\varphi^{-1}(\{q\})$ is Borel measurable in `InfSubNat`. -/
def IsDiscreteMeasurable {Q : Type*} (φ : InfSubNat → Q) : Prop :=
  ∀ q : Q, MeasurableSet (φ ⁻¹' {q})

/-- Definitional unfolding of `IsDiscreteMeasurable`. -/
lemma isDiscreteMeasurable_def {Q : Type*} (φ : InfSubNat → Q) :
    IsDiscreteMeasurable φ = ∀ q : Q, MeasurableSet (φ ⁻¹' {q}) :=
  rfl

/-- Characterization of `IsDiscreteMeasurable`. -/
@[simp, grind =]
lemma isDiscreteMeasurable_iff {Q : Type*} {φ : InfSubNat → Q} :
    IsDiscreteMeasurable φ ↔ ∀ q : Q, MeasurableSet (φ ⁻¹' {q}) :=
  Iff.rfl

/-- Every map $\varphi : [\omega]^\infty \to Q$ with Cantor-open singleton fibers is
discrete-measurable. -/
lemma IsDiscreteMeasurable.of_forall_isOpen {Q : Type*} {φ : InfSubNat → Q}
    (hφ : ∀ q : Q, IsOpen (φ ⁻¹' {q})) : IsDiscreteMeasurable φ :=
  fun q ↦ (hφ q).measurableSet

/-- Post-composing a discrete-measurable map into a countable type `Q₁` with an arbitrary function
`f : Q₁ → Q₂` preserves `IsDiscreteMeasurable`. -/
theorem IsDiscreteMeasurable.comp {Q₁ Q₂ : Type*} [Countable Q₁] {φ : InfSubNat → Q₁}
    (hφ : IsDiscreteMeasurable φ) (f : Q₁ → Q₂) : IsDiscreteMeasurable (fun X ↦ f (φ X)) := by
  intro q₂
  have hEq : (fun X ↦ f (φ X)) ⁻¹' {q₂} = ⋃ q₁ : {q₁ : Q₁ // f q₁ = q₂}, φ ⁻¹' {q₁.val} := by
    ext X
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, Subtype.exists]
    exact ⟨fun h ↦ ⟨φ X, h, rfl⟩, fun ⟨_, h, hEq⟩ ↦ hEq.symm ▸ h⟩
  rw [hEq]
  have : Countable {q₁ : Q₁ // f q₁ = q₂} := Subtype.countable
  exact MeasurableSet.iUnion fun q₁ ↦ hφ q₁.val

/-- Combining `(φ X, φ (shiftMap X))` under `f : Q₁ → Q₁ → Q₂` for countable `Q₁` preserves
`IsDiscreteMeasurable`. -/
theorem IsDiscreteMeasurable.comp₂_shiftMap {Q₁ Q₂ : Type*} [Countable Q₁] {φ : InfSubNat → Q₁}
    (hφ : IsDiscreteMeasurable φ) (f : Q₁ → Q₁ → Q₂) :
    IsDiscreteMeasurable (fun X ↦ f (φ X) (φ (shiftMap X))) := by
  intro q₂
  have hEq :
      (fun X ↦ f (φ X) (φ (shiftMap X))) ⁻¹' {q₂} =
        ⋃ p : {p : Q₁ × Q₁ // f p.1 p.2 = q₂},
          (φ ⁻¹' {p.val.1}) ∩ shiftMap ⁻¹' (φ ⁻¹' {p.val.2}) := by
    ext X
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, Subtype.exists,
      Prod.exists]
    exact ⟨fun h ↦ ⟨φ X, φ (shiftMap X), h, rfl, rfl⟩,
      fun ⟨_, _, h, h₁, h₂⟩ ↦ h₁.symm ▸ h₂.symm ▸ h⟩
  rw [hEq]
  have : Countable {p : Q₁ × Q₁ // f p.1 p.2 = q₂} := Subtype.countable
  exact MeasurableSet.iUnion fun p ↦ (hφ p.val.1).inter ((hφ p.val.2).preimage measurable_shiftMap)

private lemma exists_infSubCube_const_initialFinset_of_isDiscreteMeasurable
    {Q : Type*} [Countable Q] {ψ : InfSubNat → Q} (hψ : IsDiscreteMeasurable ψ) (Y : InfSubNat) :
    ∃ (V₁ : InfSubNat) (k : ℕ),
      (V₁ : Set ℕ) ⊆ (Y : Set ℕ) ∧
      ∀ X ∈ ellentuckSet (V₁.initialFinset k) (V₁.dropFinset (V₁.initialFinset k)),
        ψ X = ψ V₁ := by
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  have _ : SecondCountableTopology Q := DiscreteTopology.secondCountableTopology_of_countable
  let _ : MeasurableSpace Q := ⊤
  have _ : OpensMeasurableSpace Q := ⟨fun _ _ ↦ trivial⟩
  have hmeas : Measurable ψ := by
    intro s _
    have hs : ψ ⁻¹' s = ⋃ q : s, ψ ⁻¹' {q.val} := by ext; simp
    rw [hs]
    have : Countable s := Subtype.countable
    exact MeasurableSet.iUnion fun q ↦ hψ q.val
  obtain ⟨V₁, hV₁Y, hContOn⟩ := hmeas.exists_infSubCube_continuousOn Y
  have hopen_sub :
      IsOpen ((Subtype.val : infSubCube V₁ → InfSubNat) ⁻¹' (ψ ⁻¹' {ψ V₁})) := by
    rw [continuousOn_iff_continuous_domRestrict] at hContOn
    exact (isOpen_discrete ({ψ V₁} : Set Q)).preimage hContOn
  obtain ⟨U, hU_open, hU_eq⟩ := isOpen_induced_iff.mp hopen_sub
  have hV₁_mem_U : V₁ ∈ U := by
    have hmem : (⟨V₁, self_mem_infSubCube V₁⟩ : infSubCube V₁) ∈ Subtype.val ⁻¹' U := by
      rw [hU_eq]
      rfl
    exact hmem
  obtain ⟨k, -, hk_sub⟩ := hU_open.exists_initialFinset_infSubCylinder_subset hV₁_mem_U 0
  refine ⟨V₁, k, hV₁Y, fun X hX ↦ ?_⟩
  rw [← ellentuckSet_eq_ellentuckSet_dropFinset] at hX
  have hXV₁ : X ∈ infSubCube V₁ := fun n hnX ↦
    (em (n ∈ (V₁.initialFinset k : Set ℕ))).elim
      (fun hns ↦ (InfSubNat.mem_initialFinset.mp hns).1) (fun hns ↦ hX.2 ⟨hnX, hns⟩)
  have hmem : (⟨X, hXV₁⟩ : infSubCube V₁) ∈ Subtype.val ⁻¹' U := hk_sub hX.1
  rw [hU_eq] at hmem
  exact hmem

private lemma exists_continuous_comp_of_isDiscreteMeasurable {Q : Type*} [Countable Q]
    {φ : InfSubNat → Q} (hφ : IsDiscreteMeasurable φ) (Y : InfSubNat) :
    ∃ W : InfSubNat, (W : Set ℕ) ⊆ (Y : Set ℕ) ∧
      ∀ q : Q, IsOpen ((fun X : InfSubNat ↦ φ (infSubCubeHomeomorph W X)) ⁻¹' {q}) := by
  let _ : TopologicalSpace Q := ⊥
  have _ : DiscreteTopology Q := ⟨rfl⟩
  have _ : SecondCountableTopology Q := DiscreteTopology.secondCountableTopology_of_countable
  let _ : MeasurableSpace Q := ⊤
  have _ : OpensMeasurableSpace Q := ⟨fun _ _ ↦ trivial⟩
  have hmeas : Measurable φ := by
    intro s _
    have hs : φ ⁻¹' s = ⋃ q : s, φ ⁻¹' {q.val} := by ext; simp
    rw [hs]
    have : Countable s := Subtype.countable
    exact MeasurableSet.iUnion fun q ↦ hφ q.val
  obtain ⟨W, hWY, hCont⟩ := hmeas.exists_continuous_comp_infSubCubeHomeomorph Y
  exact ⟨W, hWY, fun q ↦ (isOpen_discrete ({q} : Set Q)).preimage hCont⟩

/-- Homogeneous cube extraction for a better-binary-relation `r` on a countable type `S`: for any
discrete-measurable `φ : InfSubNat → S` and any `Z : InfSubNat`, some `V ⊆ Z` satisfies
`r (φ X) (φ (shiftMap X))` for all `X ∈ infSubCube V`. -/
theorem IsBetterBinaryRelation.exists_infSubCube_forall_of_isDiscreteMeasurable
    {S : Type*} [Countable S] {r : S → S → Prop} (hr : IsBetterBinaryRelation r)
    {φ : InfSubNat → S} (hφ : IsDiscreteMeasurable φ) (Z : InfSubNat) :
    ∃ V : InfSubNat, (V : Set ℕ) ⊆ (Z : Set ℕ) ∧
      ∀ X ∈ infSubCube V, r (φ X) (φ (shiftMap X)) := by
  classical
  have hind : IsDiscreteMeasurable (fun X ↦ decide (r (φ X) (φ (shiftMap X)))) :=
    hφ.comp₂_shiftMap fun a b ↦ decide (r a b)
  obtain ⟨V, hVZ, hVG⟩ := (hind true).exists_infSubCube_subset_or_subset_compl Z
  rcases hVG with hsub | hsubc
  · exact ⟨V, hVZ, fun X hX ↦ of_decide_eq_true (hsub hX)⟩
  · exfalso
    obtain ⟨W, hWV, hOpen⟩ := exists_continuous_comp_of_isDiscreteMeasurable hφ V
    obtain ⟨X, hX⟩ := hr (fun U ↦ φ (infSubCubeHomeomorph W U)) hOpen
    let U₀ : InfSubNat := (infSubCubeHomeomorph W X).val
    have hU₀V : U₀ ∈ infSubCube V := infSubCube_mono hWV (infSubCubeHomeomorph W X).property
    have hU₀_true : decide (r (φ U₀) (φ (shiftMap U₀))) = true := by
      rw [decide_eq_true_eq]
      simpa only [U₀, shiftMap_coe_infSubCubeHomeomorph] using hX
    exact hsubc hU₀V hU₀_true

/-- A map $\varphi : [\omega]^\infty \to Q$ is a **bad array** for $R$ on the Ramsey cube
$[M]^\infty$ if $\varphi$ is discrete-measurable and $\neg R(\varphi(X), \varphi(\mathsf{S}(X)))$
for every $X \in [M]^\infty$. -/
def IsBadArrayOn {Q : Type*} (R : Q → Q → Prop) (M : InfSubNat) (φ : InfSubNat → Q) : Prop :=
  IsDiscreteMeasurable φ ∧ ∀ X ∈ infSubCube M, ¬ R (φ X) (φ (shiftMap X))

/-- Definitional unfolding of `IsBadArrayOn`. -/
lemma isBadArrayOn_def {Q : Type*} (R : Q → Q → Prop) (M : InfSubNat) (φ : InfSubNat → Q) :
    IsBadArrayOn R M φ =
      (IsDiscreteMeasurable φ ∧ ∀ X ∈ infSubCube M, ¬ R (φ X) (φ (shiftMap X))) :=
  rfl

/-- Characterization of `IsBadArrayOn`. -/
@[simp, grind =]
lemma isBadArrayOn_iff {Q : Type*} {R : Q → Q → Prop} {M : InfSubNat} {φ : InfSubNat → Q} :
    IsBadArrayOn R M φ ↔
      IsDiscreteMeasurable φ ∧ ∀ X ∈ infSubCube M, ¬ R (φ X) (φ (shiftMap X)) :=
  Iff.rfl

/-- Restricting a bad array from $[M]^\infty$ to $[N]^\infty$ for $N \subseteq M$ preserves
`IsBadArrayOn`. -/
lemma IsBadArrayOn.mono {Q : Type*} {R : Q → Q → Prop} {M N : InfSubNat} {φ : InfSubNat → Q}
    (hbad : IsBadArrayOn R M φ) (hNM : (N : Set ℕ) ⊆ (M : Set ℕ)) :
    IsBadArrayOn R N φ :=
  ⟨hbad.1, fun X hX ↦ hbad.2 X (infSubCube_mono hNM hX)⟩

/-- Concrete non-vacuity witness for `IsBadArrayOn`: `InfSubNat.min` is a discrete-measurable bad
array for `(· ≥ ·)` on `InfSubNat.univ`. -/
theorem isBadArrayOn_ge_nat_min :
    IsBadArrayOn (fun m n : ℕ ↦ n ≤ m) InfSubNat.univ InfSubNat.min :=
  ⟨fun n ↦ (InfSubNat.continuous_min.isOpen_preimage {n} (isOpen_discrete _)).measurableSet,
    fun X _ ↦ (min_lt_min_shiftMap X).not_ge⟩

/-- Concrete negative witness for `IsBadArrayOn`: `InfSubNat.min` is not a bad array for `(· ≤ ·)`
on `InfSubNat.univ`. -/
theorem not_isBadArrayOn_le_nat_min :
    ¬ IsBadArrayOn ((· ≤ ·) : ℕ → ℕ → Prop) InfSubNat.univ InfSubNat.min :=
  fun h ↦ h.2 InfSubNat.univ (self_mem_infSubCube InfSubNat.univ)
    (min_lt_min_shiftMap InfSubNat.univ).le

private def precEq {Q : Type*} (prec : Q → Q → Prop) (a b : Q) : Prop :=
  a = b ∨ prec a b

private lemma precEq_refl {Q : Type*} (prec : Q → Q → Prop) (a : Q) : precEq prec a a :=
  Or.inl rfl

private lemma precEq_trans {Q : Type*} {prec : Q → Q → Prop} [IsTrans Q prec] {a b c : Q}
    (hab : precEq prec a b) (hbc : precEq prec b c) : precEq prec a c := by
  rcases hab with rfl | hab
  · exact hbc
  · rcases hbc with rfl | hbc
    · exact Or.inr hab
    · exact Or.inr (trans_of prec hab hbc)

private lemma prec_of_prec_of_precEq {Q : Type*} {prec : Q → Q → Prop} [IsTrans Q prec] {a b c : Q}
    (hab : prec a b) (hbc : precEq prec b c) : prec a c := by
  rcases hbc with rfl | hbc
  · exact hab
  · exact trans_of prec hab hbc

private lemma preimage_ite_singleton {α β : Type*} (P : Set α) [DecidablePred (· ∈ P)]
    (f g : α → β) (b : β) :
    (fun x ↦ if x ∈ P then f x else g x) ⁻¹' {b} =
      (P ∩ f ⁻¹' {b}) ∪ (Pᶜ ∩ g ⁻¹' {b}) := by
  ext x
  by_cases hx : x ∈ P
  · simp only [mem_preimage, mem_singleton_iff, hx, ↓reduceIte, mem_union, mem_inter_iff,
      mem_compl_iff, not_true_eq_false, false_and, or_false, true_and]
  · simp only [mem_preimage, mem_singleton_iff, hx, ↓reduceIte, mem_union, mem_inter_iff,
      mem_compl_iff, not_false_eq_true, true_and, false_and, false_or]

private lemma exists_stabilize_of_precEq {Q : Type*} {prec : Q → Q → Prop}
    (hwf : WellFounded prec) {seq : ℕ → Q} (hstep : ∀ n : ℕ, precEq prec (seq (n + 1)) (seq n)) :
    let q₀ := hwf.min (range seq) ⟨seq 0, 0, rfl⟩
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → seq m = q₀ := by
  intro q₀
  obtain ⟨N, hN⟩ := hwf.min_mem (range seq) ⟨seq 0, 0, rfl⟩
  refine ⟨N, fun m hm ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    rcases hstep (N + k) with hEq | hlt
    · rw [← Nat.add_assoc]
      exact hEq.trans ih
    · rw [ih] at hlt
      exact False.elim (hwf.not_lt_min (range seq) ⟨N + k + 1, rfl⟩ hlt)

private lemma precEq_of_le_of_step {Q : Type*} {prec : Q → Q → Prop} [IsTrans Q prec]
    {seq : ℕ → Q} (hstep : ∀ n : ℕ, precEq prec (seq (n + 1)) (seq n)) {n m : ℕ} (hnm : n ≤ m) :
    precEq prec (seq m) (seq n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  clear hnm
  induction k with
  | zero => exact precEq_refl prec (seq n)
  | succ k ih =>
    rw [← Nat.add_assoc]
    exact precEq_trans (hstep (n + k)) ih

private structure BadTail {Q : Type*} (R : Q → Q → Prop) (F : Finset ℕ) where
  tail : InfSubNat
  arr : InfSubNat → Q
  lt_tail : FinsetLtInfSub F tail
  bad : IsBadArrayOn R (InfSubNat.appendFinset F tail) arr

private abbrev refineCand {Q : Type*} (R prec : Q → Q → Prop) (F s : Finset ℕ)
    (st : BadTail R F) : Set Q :=
  {q : Q | ∃ (W' : InfSubNat) (h : InfSubNat → Q),
    (W' : Set ℕ) ⊆ (st.tail : Set ℕ) ∧
    IsBadArrayOn R (InfSubNat.appendFinset F W') h ∧
    (∀ X ∈ infSubCube (InfSubNat.appendFinset F W'), precEq prec (h X) (st.arr X)) ∧
    (∀ X ∈ ellentuckSet s W', h X = q)}

private noncomputable def refineOne {Q : Type*} (R prec : Q → Q → Prop) (hwf : WellFounded prec)
    (F s : Finset ℕ) (st : BadTail R F) : BadTail R F := by
  classical
  exact if hS : (refineCand R prec F s st).Nonempty then
    let hq := hwf.min_mem (refineCand R prec F s st) hS
    let W' := Classical.choose hq
    let hW' := Classical.choose_spec hq
    let h := Classical.choose hW'
    let hh := Classical.choose_spec hW'
    ⟨W', h, st.lt_tail.mono_right hh.1, hh.2.1⟩
  else st

private lemma refineOne_subset {Q : Type*} {R prec : Q → Q → Prop} (hwf : WellFounded prec)
    (F s : Finset ℕ) (st : BadTail R F) :
    ((refineOne R prec hwf F s st).tail : Set ℕ) ⊆ (st.tail : Set ℕ) := by
  classical
  by_cases hS : (refineCand R prec F s st).Nonempty
  · simp only [refineOne, hS, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec (hwf.min_mem _ hS))).1
  · simp only [refineOne, hS, ↓reduceDIte]
    exact Subset.rfl

private lemma refineOne_precEq {Q : Type*} {R prec : Q → Q → Prop} (hwf : WellFounded prec)
    (F s : Finset ℕ) (st : BadTail R F) {X : InfSubNat}
    (hX : X ∈ infSubCube (InfSubNat.appendFinset F (refineOne R prec hwf F s st).tail)) :
    precEq prec ((refineOne R prec hwf F s st).arr X) (st.arr X) := by
  classical
  by_cases hS : (refineCand R prec F s st).Nonempty
  · simp only [refineOne, hS, ↓reduceDIte] at hX ⊢
    exact (Classical.choose_spec (Classical.choose_spec (hwf.min_mem _ hS))).2.2.1 X hX
  · simp only [refineOne, hS, ↓reduceDIte]
    exact precEq_refl prec (st.arr X)

private lemma refineOne_not_prec {Q : Type*} {R prec : Q → Q → Prop} (hwf : WellFounded prec)
    [IsTrans Q prec] (F s : Finset ℕ) (st : BadTail R F) {q : Q} {Wstar : InfSubNat}
    {ψ : InfSubNat → Q}
    (hW : (Wstar : Set ℕ) ⊆ ((refineOne R prec hwf F s st).tail : Set ℕ))
    (hbad : IsBadArrayOn R (InfSubNat.appendFinset F Wstar) ψ)
    (hle : ∀ X ∈ infSubCube (InfSubNat.appendFinset F Wstar),
      precEq prec (ψ X) ((refineOne R prec hwf F s st).arr X))
    (hconst : ∀ X ∈ ellentuckSet s Wstar, ψ X = q)
    {X₀ : InfSubNat} (hX₀ : X₀ ∈ ellentuckSet s Wstar) :
    ¬ prec q ((refineOne R prec hwf F s st).arr X₀) := by
  classical
  have hsub_st : (Wstar : Set ℕ) ⊆ (st.tail : Set ℕ) := hW.trans (refineOne_subset hwf F s st)
  have happ_sub :
      (InfSubNat.appendFinset F Wstar : Set ℕ) ⊆
        (InfSubNat.appendFinset F (refineOne R prec hwf F s st).tail : Set ℕ) := by
    simp only [InfSubNat.coe_appendFinset]
    exact union_subset_union_right _ hW
  have hle_st : ∀ X ∈ infSubCube (InfSubNat.appendFinset F Wstar), precEq prec (ψ X) (st.arr X) :=
    fun X hX ↦ precEq_trans (hle X hX) (refineOne_precEq hwf F s st (infSubCube_mono happ_sub hX))
  have hq_cand : q ∈ refineCand R prec F s st := ⟨Wstar, ψ, hsub_st, hbad, hle_st, hconst⟩
  have hS : (refineCand R prec F s st).Nonempty := ⟨q, hq_cand⟩
  have hout_eq :
      (refineOne R prec hwf F s st).arr X₀ = hwf.min (refineCand R prec F s st) hS := by
    let hq := hwf.min_mem (refineCand R prec F s st) hS
    let Wmin : InfSubNat := Classical.choose hq
    have hW' : (Wstar : Set ℕ) ⊆ (Wmin : Set ℕ) := by
      simpa only [Wmin, hq, refineOne, hS, ↓reduceDIte] using hW
    simp only [refineOne, hS, ↓reduceDIte]
    exact (Classical.choose_spec (Classical.choose_spec hq)).2.2.2 X₀
      (ellentuckSet_mono_right s hW' hX₀)
  rw [hout_eq]
  exact hwf.not_lt_min (refineCand R prec F s st) hq_cand

private noncomputable def refineList {Q : Type*} (R prec : Q → Q → Prop) (hwf : WellFounded prec)
    (F : Finset ℕ) : List (Finset ℕ) → BadTail R F → BadTail R F
  | [], st => st
  | s :: L, st => refineList R prec hwf F L (refineOne R prec hwf F s st)

private lemma refineList_subset {Q : Type*} {R prec : Q → Q → Prop} (hwf : WellFounded prec)
    (F : Finset ℕ) (L : List (Finset ℕ)) (st : BadTail R F) :
    ((refineList R prec hwf F L st).tail : Set ℕ) ⊆ (st.tail : Set ℕ) := by
  induction L generalizing st with
  | nil => exact Subset.rfl
  | cons s L ih => exact (ih (refineOne R prec hwf F s st)).trans (refineOne_subset hwf F s st)

private lemma refineList_precEq {Q : Type*} {R prec : Q → Q → Prop} (hwf : WellFounded prec)
    [IsTrans Q prec] (F : Finset ℕ) (L : List (Finset ℕ)) (st : BadTail R F) {X : InfSubNat}
    (hX : X ∈ infSubCube (InfSubNat.appendFinset F (refineList R prec hwf F L st).tail)) :
    precEq prec ((refineList R prec hwf F L st).arr X) (st.arr X) := by
  induction L generalizing st with
  | nil => exact precEq_refl prec (st.arr X)
  | cons s L ih =>
    have hsub :
        (InfSubNat.appendFinset F
            (refineList R prec hwf F L (refineOne R prec hwf F s st)).tail : Set ℕ) ⊆
          (InfSubNat.appendFinset F (refineOne R prec hwf F s st).tail : Set ℕ) := by
      simp only [InfSubNat.coe_appendFinset]
      exact union_subset_union_right _ (refineList_subset hwf F L _)
    exact precEq_trans (ih (refineOne R prec hwf F s st) hX)
      (refineOne_precEq hwf F s st (infSubCube_mono hsub hX))

private lemma refineList_not_prec {Q : Type*} {R prec : Q → Q → Prop} (hwf : WellFounded prec)
    [IsTrans Q prec] (F : Finset ℕ) {s : Finset ℕ} {q : Q} {Wstar : InfSubNat}
    {ψ : InfSubNat → Q}
    (hbad : IsBadArrayOn R (InfSubNat.appendFinset F Wstar) ψ)
    (hconst : ∀ X ∈ ellentuckSet s Wstar, ψ X = q)
    {X₀ : InfSubNat} (hX₀ : X₀ ∈ ellentuckSet s Wstar)
    (L : List (Finset ℕ)) (hLF : ∀ u ∈ L, u ⊆ F) (st : BadTail R F) (hsL : s ∈ L)
    (hW : (Wstar : Set ℕ) ⊆ ((refineList R prec hwf F L st).tail : Set ℕ))
    (hle : ∀ X ∈ infSubCube (InfSubNat.appendFinset F Wstar),
      precEq prec (ψ X) ((refineList R prec hwf F L st).arr X)) :
    ¬ prec q ((refineList R prec hwf F L st).arr X₀) := by
  induction L generalizing st with
  | nil => cases hsL
  | cons t L ih =>
    rcases List.mem_cons.mp hsL with rfl | hsL'
    · let st₁ := refineOne R prec hwf F s st
      let st₂ := refineList R prec hwf F L st₁
      have hW₁ : (Wstar : Set ℕ) ⊆ (st₁.tail : Set ℕ) :=
        hW.trans (refineList_subset hwf F L st₁)
      have happ₂ :
          (InfSubNat.appendFinset F Wstar : Set ℕ) ⊆
            (InfSubNat.appendFinset F st₂.tail : Set ℕ) := by
        simp only [InfSubNat.coe_appendFinset]
        exact union_subset_union_right _ hW
      have hle₁ : ∀ X ∈ infSubCube (InfSubNat.appendFinset F Wstar),
          precEq prec (ψ X) (st₁.arr X) :=
        fun X hX ↦ precEq_trans (hle X hX)
          (refineList_precEq hwf F L st₁ (infSubCube_mono happ₂ hX))
      have hnot₁ : ¬ prec q (st₁.arr X₀) :=
        refineOne_not_prec hwf F s st hW₁ hbad hle₁ hconst hX₀
      have hsF : (s : Set ℕ) ⊆ (F : Set ℕ) :=
        Finset.coe_subset.mpr (hLF s List.mem_cons_self)
      intro hlt₂
      have hX₀_sW : X₀ ∈ infSubCube (InfSubNat.appendFinset s Wstar) :=
        ((ellentuckSet_eq_inter_infSubCylinder_infSubCube s Wstar).subset hX₀).2
      have hsub_sF :
          (InfSubNat.appendFinset s Wstar : Set ℕ) ⊆
            (InfSubNat.appendFinset F st₂.tail : Set ℕ) := by
        simp only [InfSubNat.coe_appendFinset]
        exact union_subset_union hsF hW
      have h₂₁ : precEq prec (st₂.arr X₀) (st₁.arr X₀) :=
        refineList_precEq hwf F L st₁ (infSubCube_mono hsub_sF hX₀_sW)
      exact hnot₁ (prec_of_prec_of_precEq hlt₂ h₂₁)
    · exact ih (fun u hu ↦ hLF u (List.mem_cons_of_mem t hu))
        (refineOne R prec hwf F t st) hsL' hW hle

private structure FullBadStage {Q : Type*} (R : Q → Q → Prop) where
  fin : Finset ℕ
  tail : InfSubNat
  arr : InfSubNat → Q
  lt_tail : FinsetLtInfSub fin tail
  bad : IsBadArrayOn R (InfSubNat.appendFinset fin tail) arr

private lemma appendFinset_insert_min_dropUpTo (F : Finset ℕ) (U : InfSubNat) :
    InfSubNat.appendFinset (insert U.min F) (U.dropUpTo U.min) =
      InfSubNat.appendFinset F U := by
  refine SetLike.ext fun m ↦ ?_
  simp only [InfSubNat.mem_appendFinset_iff, Finset.mem_insert, InfSubNat.mem_dropUpTo_iff]
  constructor
  · rintro ((rfl | hmF) | ⟨hmU, -⟩)
    · exact Or.inr U.min_mem
    · exact Or.inl hmF
    · exact Or.inr hmU
  · rintro (hmF | hmU)
    · exact Or.inl (Or.inr hmF)
    · rcases (U.min_le hmU).eq_or_lt with hEq | hlt
      · exact Or.inl (Or.inl hEq.symm)
      · exact Or.inr ⟨hmU, hlt⟩

private lemma finsetLtInfSub_insert_min_dropUpTo {F : Finset ℕ} {U : InfSubNat}
    (hlt : FinsetLtInfSub F U) :
    FinsetLtInfSub (insert U.min F) (U.dropUpTo U.min) := by
  intro a ha b hb
  rw [InfSubNat.mem_dropUpTo_iff] at hb
  rcases Finset.mem_insert.mp ha with rfl | haF
  · exact hb.2
  · exact (hlt a haF U.min U.min_mem).trans hb.2

private noncomputable def nextBadStage {Q : Type*} (R prec : Q → Q → Prop)
    (hwf : WellFounded prec) (st : FullBadStage R) : FullBadStage R := by
  classical
  let ref :=
    refineList R prec hwf st.fin st.fin.powerset.toList ⟨st.tail, st.arr, st.lt_tail, st.bad⟩
  refine
    { fin := insert ref.tail.min st.fin
      tail := ref.tail.dropUpTo ref.tail.min
      arr := ref.arr
      lt_tail := finsetLtInfSub_insert_min_dropUpTo ref.lt_tail
      bad := ?_ }
  rw [appendFinset_insert_min_dropUpTo]
  exact ref.bad

private noncomputable def badStageSeq {Q : Type*} (R prec : Q → Q → Prop) (hwf : WellFounded prec)
    (Y₀ : InfSubNat) (φ₀ : InfSubNat → Q) (hbad₀ : IsBadArrayOn R Y₀ φ₀) :
    ℕ → FullBadStage R
  | 0 =>
    { fin := ∅
      tail := Y₀
      arr := φ₀
      lt_tail := finsetLtInfSub_empty Y₀
      bad := by
        have hEq : InfSubNat.appendFinset ∅ Y₀ = Y₀ := by
          refine SetLike.ext fun m ↦ ?_
          simp [InfSubNat.mem_appendFinset_iff]
        rw [hEq]
        exact hbad₀ }
  | n + 1 => nextBadStage R prec hwf (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n)

private noncomputable def badStageRef {Q : Type*} (R prec : Q → Q → Prop) (hwf : WellFounded prec)
    (Y₀ : InfSubNat) (φ₀ : InfSubNat → Q) (hbad₀ : IsBadArrayOn R Y₀ φ₀) (n : ℕ) :
    BadTail R (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).fin := by
  classical
  let st := badStageSeq R prec hwf Y₀ φ₀ hbad₀ n
  exact refineList R prec hwf st.fin st.fin.powerset.toList ⟨st.tail, st.arr, st.lt_tail, st.bad⟩

private noncomputable def badStageMin {Q : Type*} (R prec : Q → Q → Prop) (hwf : WellFounded prec)
    (Y₀ : InfSubNat) (φ₀ : InfSubNat → Q) (hbad₀ : IsBadArrayOn R Y₀ φ₀) (n : ℕ) : ℕ :=
  (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail.min

private lemma exists_limit_badArray_of_stages {Q : Type*} {R prec : Q → Q → Prop}
    (hwf : WellFounded prec) [IsTrans Q prec]
    {Y₀ : InfSubNat} {φ₀ : InfSubNat → Q} (hbad₀ : IsBadArrayOn R Y₀ φ₀) :
    ∃ (hy : StrictMono (badStageMin R prec hwf Y₀ φ₀ hbad₀)) (φ : InfSubNat → Q),
      let Z := InfSubNat.ofStrictMono (badStageMin R prec hwf Y₀ φ₀ hbad₀) hy
      (Z : Set ℕ) ⊆ (Y₀ : Set ℕ) ∧
      IsBadArrayOn R Z φ ∧
      (∀ n : ℕ, (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).fin =
        (Finset.range n).image (badStageMin R prec hwf Y₀ φ₀ hbad₀)) ∧
      (∀ {n j : ℕ}, n ≤ j →
        badStageMin R prec hwf Y₀ φ₀ hbad₀ j ∈ (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail) ∧
      (∀ {X : InfSubNat}, X ∈ infSubCube Z → ∀ n : ℕ,
        precEq prec (φ X) ((badStageRef R prec hwf Y₀ φ₀ hbad₀ n).arr X)) := by
  classical
  have href_sub (n : ℕ) :
      ((badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail : Set ℕ) ⊆
        ((badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).tail : Set ℕ) :=
    refineList_subset hwf _ _ _
  have hst_succ_tail (n : ℕ) :
      (badStageSeq R prec hwf Y₀ φ₀ hbad₀ (n + 1)).tail =
        (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail.dropUpTo
          (badStageMin R prec hwf Y₀ φ₀ hbad₀ n) := rfl
  have hst_succ_fin (n : ℕ) :
      (badStageSeq R prec hwf Y₀ φ₀ hbad₀ (n + 1)).fin =
        insert (badStageMin R prec hwf Y₀ φ₀ hbad₀ n)
          (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).fin := rfl
  have hst_succ_arr (n : ℕ) :
      (badStageSeq R prec hwf Y₀ φ₀ hbad₀ (n + 1)).arr =
        (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).arr := rfl
  have hy_mem_ref (n : ℕ) :
      badStageMin R prec hwf Y₀ φ₀ hbad₀ n ∈ (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail :=
    (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail.min_mem
  have hy_lt_succ (n : ℕ) :
      badStageMin R prec hwf Y₀ φ₀ hbad₀ n < badStageMin R prec hwf Y₀ φ₀ hbad₀ (n + 1) := by
    have hmem := href_sub (n + 1) (hy_mem_ref (n + 1))
    rw [hst_succ_tail, SetLike.mem_coe, InfSubNat.mem_dropUpTo_iff] at hmem
    exact hmem.2
  have hy_strict : StrictMono (badStageMin R prec hwf Y₀ φ₀ hbad₀) :=
    strictMono_nat_of_lt_succ hy_lt_succ
  have hy_mem_st_tail : ∀ {n j : ℕ}, n ≤ j →
      badStageMin R prec hwf Y₀ φ₀ hbad₀ j ∈ (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).tail := by
    intro n j hnj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnj
    clear hnj
    induction k generalizing n with
    | zero => exact href_sub n (hy_mem_ref n)
    | succ k ih =>
      have hmem : badStageMin R prec hwf Y₀ φ₀ hbad₀ (n + 1 + k) ∈
          (badStageSeq R prec hwf Y₀ φ₀ hbad₀ (n + 1)).tail := ih
      rw [hst_succ_tail, InfSubNat.mem_dropUpTo_iff] at hmem
      have hEq : n + (k + 1) = n + 1 + k := by omega
      rw [hEq]
      exact href_sub n hmem.1
  have hy_mem_ref_ge : ∀ {n j : ℕ}, n ≤ j →
      badStageMin R prec hwf Y₀ φ₀ hbad₀ j ∈ (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail := by
    intro n j hnj
    rcases hnj.eq_or_lt with rfl | hlt
    · exact hy_mem_ref n
    · have hmem := hy_mem_st_tail (Nat.succ_le_of_lt hlt)
      rw [hst_succ_tail, InfSubNat.mem_dropUpTo_iff] at hmem
      exact hmem.1
  have hfin_eq : ∀ n : ℕ, (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).fin =
      (Finset.range n).image (badStageMin R prec hwf Y₀ φ₀ hbad₀) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hst_succ_fin, ih, Finset.range_add_one, Finset.image_insert]
  let Z : InfSubNat := InfSubNat.ofStrictMono (badStageMin R prec hwf Y₀ φ₀ hbad₀) hy_strict
  have hZ_coe : (Z : Set ℕ) = range (badStageMin R prec hwf Y₀ φ₀ hbad₀) :=
    InfSubNat.coe_ofStrictMono _ hy_strict
  have hZ_sub_Y₀ : (Z : Set ℕ) ⊆ (Y₀ : Set ℕ) := by
    rw [hZ_coe]
    rintro _ ⟨j, rfl⟩
    exact hy_mem_st_tail (Nat.zero_le j)
  have hZ_sub_app (n : ℕ) :
      (Z : Set ℕ) ⊆
        (InfSubNat.appendFinset (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).fin
          (badStageRef R prec hwf Y₀ φ₀ hbad₀ n).tail : Set ℕ) := by
    rw [hZ_coe]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, InfSubNat.mem_appendFinset_iff]
    rcases lt_or_ge j n with hlt | hge
    · exact Or.inl ((hfin_eq n).symm ▸ Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hlt, rfl⟩)
    · exact Or.inr (hy_mem_ref_ge hge)
  have hstep_Z : ∀ {X : InfSubNat}, X ∈ infSubCube Z → ∀ n : ℕ,
      precEq prec ((badStageSeq R prec hwf Y₀ φ₀ hbad₀ (n + 1)).arr X)
        ((badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).arr X) := by
    intro X hX n
    rw [hst_succ_arr]
    exact refineList_precEq hwf _ _ _ (infSubCube_mono (hZ_sub_app n) hX)
  let φlim : InfSubNat → Q := fun X ↦
    hwf.min (range fun n ↦ (badStageSeq R prec hwf Y₀ φ₀ hbad₀ n).arr X) ⟨_, 0, rfl⟩
  let φ : InfSubNat → Q := fun X ↦ if X ∈ infSubCube Z then φlim X else φ₀ X
  have hφlim_stab : ∀ {X : InfSubNat}, X ∈ infSubCube Z →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (badStageSeq R prec hwf Y₀ φ₀ hbad₀ m).arr X = φlim X :=
    fun hX ↦ exists_stabilize_of_precEq hwf (hstep_Z hX)
  have hφ_stab : ∀ {X : InfSubNat}, X ∈ infSubCube Z →
      ∃ N : ℕ, ∀ m : ℕ, N ≤ m → (badStageSeq R prec hwf Y₀ φ₀ hbad₀ m).arr X = φ X := by
    intro X hX
    have hEq : φ X = φlim X := by simp only [φ, hX, ↓reduceIte]
    rw [hEq]
    exact hφlim_stab hX
  have hφ_meas : IsDiscreteMeasurable φ := by
    intro q
    rw [preimage_ite_singleton (infSubCube Z) φlim φ₀ q]
    have hlim_eq :
        infSubCube Z ∩ φlim ⁻¹' {q} =
          infSubCube Z ∩ ⋃ N : ℕ, ⋂ k : ℕ,
            (badStageSeq R prec hwf Y₀ φ₀ hbad₀ (N + k)).arr ⁻¹' {q} := by
      ext X
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_iInter]
      refine and_congr_right fun hXZ ↦ ?_
      constructor
      · intro hEq
        obtain ⟨N, hN⟩ := hφlim_stab hXZ
        exact ⟨N, fun k ↦ (hN (N + k) (Nat.le_add_right N k)).trans hEq⟩
      · rintro ⟨N, hN⟩
        obtain ⟨N', hN'⟩ := hφlim_stab hXZ
        have h1 := hN N'
        have h2 := hN' (N + N') (Nat.le_add_left N' N)
        exact h2.symm.trans h1
    rw [hlim_eq]
    have hZ_meas : MeasurableSet (infSubCube Z) := (isClosed_infSubCube Z).measurableSet
    have h_lim_meas :
        MeasurableSet (⋃ N : ℕ, ⋂ k : ℕ,
          (badStageSeq R prec hwf Y₀ φ₀ hbad₀ (N + k)).arr ⁻¹' {q}) :=
      MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun k ↦
        (badStageSeq R prec hwf Y₀ φ₀ hbad₀ (N + k)).bad.1 q
    exact (hZ_meas.inter h_lim_meas).union (hZ_meas.compl.inter (hbad₀.1 q))
  have hφ_bad : IsBadArrayOn R Z φ := by
    refine ⟨hφ_meas, fun X hXZ ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := hφ_stab hXZ
    obtain ⟨N₂, hN₂⟩ := hφ_stab (InfSubNat.isShiftInvariant_infSubCube Z hXZ)
    let M := max N₁ N₂ + 1
    rw [← hN₁ M (Nat.le_succ_of_le (le_max_left N₁ N₂)),
      ← hN₂ M (Nat.le_succ_of_le (le_max_right N₁ N₂)), hst_succ_arr (max N₁ N₂)]
    exact (badStageRef R prec hwf Y₀ φ₀ hbad₀ (max N₁ N₂)).bad.2 X
      (infSubCube_mono (hZ_sub_app (max N₁ N₂)) hXZ)
  refine ⟨hy_strict, φ, hZ_sub_Y₀, hφ_bad, hfin_eq, hy_mem_ref_ge, fun {X} hX n ↦ ?_⟩
  rw [← hst_succ_arr n]
  obtain ⟨N, hN⟩ := hφ_stab hX
  rw [← hN (max N (n + 1)) (le_max_left N (n + 1))]
  exact precEq_of_le_of_step (seq := fun k ↦ (badStageSeq R prec hwf Y₀ φ₀ hbad₀ k).arr X)
    (hstep_Z hX) (le_max_right N (n + 1))

/-- **Minimal Bad Array Lemma** (Nash-Williams 1965; Simpson 1985): let $Q$ be a countable type,
`prec` a transitive well-founded relation on $Q$, and $R$ a binary relation on $Q$ right-compatible
with `prec` (`∀ a b c, R a b → prec b c → R a c`). Every discrete-measurable bad array
`(Y₀, φ₀)` for $R$ restricts on some $Z \subseteq Y_0$ to a minimal bad array `(Z, φ)` admitting
no bad array `(V, ψ)` on $V \subseteq Z$ with `prec (ψ X) (φ X)` for all $X \in [V]^\infty$. -/
theorem exists_minimal_isBadArrayOn {Q : Type*} [Countable Q] {R prec : Q → Q → Prop}
    (hwf : WellFounded prec) [IsTrans Q prec]
    (hcompat : ∀ ⦃a b c : Q⦄, R a b → prec b c → R a c)
    {Y₀ : InfSubNat} {φ₀ : InfSubNat → Q} (hbad₀ : IsBadArrayOn R Y₀ φ₀) :
    ∃ (Z : InfSubNat) (φ : InfSubNat → Q),
      (Z : Set ℕ) ⊆ (Y₀ : Set ℕ) ∧
      IsBadArrayOn R Z φ ∧
      ¬ ∃ (V : InfSubNat) (ψ : InfSubNat → Q),
        (V : Set ℕ) ⊆ (Z : Set ℕ) ∧
        IsBadArrayOn R V ψ ∧
        ∀ X ∈ infSubCube V, prec (ψ X) (φ X) := by
  classical
  obtain ⟨hy_strict, φ, hZ_sub_Y₀, hφ_bad, hfin_eq, hy_mem_ref_ge, hφ_precEq⟩ :=
    exists_limit_badArray_of_stages hwf hbad₀
  let y := badStageMin R prec hwf Y₀ φ₀ hbad₀
  let Z : InfSubNat := InfSubNat.ofStrictMono y hy_strict
  have hZ_coe : (Z : Set ℕ) = range y := InfSubNat.coe_ofStrictMono y hy_strict
  refine ⟨Z, φ, hZ_sub_Y₀, hφ_bad, ?_⟩
  rintro ⟨Vstar, ψstar, hVZ, hψ_bad, hψ_prec⟩
  obtain ⟨V₁, k, hV₁V, hconst_sW⟩ :=
    exists_infSubCube_const_initialFinset_of_isDiscreteMeasurable hψ_bad.1 Vstar
  have hV₁Z : (V₁ : Set ℕ) ⊆ (Z : Set ℕ) := hV₁V.trans hVZ
  let s : Finset ℕ := V₁.initialFinset k
  let Wstar : InfSubNat := V₁.dropFinset s
  let qstar : Q := ψstar V₁
  have happ_sW : InfSubNat.appendFinset s Wstar = V₁ := by
    refine SetLike.ext fun m ↦ ?_
    simp only [InfSubNat.mem_appendFinset_iff, s, Wstar, InfSubNat.mem_dropFinset_iff,
      InfSubNat.mem_initialFinset]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hmV ↦
      (lt_or_ge m (V₁.enum k)).imp (fun hlt ↦ ⟨hmV, hlt⟩)
        (fun hge ↦ ⟨hmV, fun _ ha ↦ ha.2.trans_le hge⟩)⟩
  have hV₁_ell : V₁ ∈ ellentuckSet s Wstar := by
    rw [ellentuckSet_eq_inter_infSubCylinder_infSubCube, happ_sW]
    exact ⟨mem_infSubCylinder_iff.mpr (V₁.isNatInitialSegment_initialFinset k),
      self_mem_infSubCube V₁⟩
  have hW_sub_V₁ : (Wstar : Set ℕ) ⊆ (V₁ : Set ℕ) := V₁.dropFinset_subset s
  obtain ⟨r, hr⟩ : Wstar.min ∈ range y := hZ_coe ▸ hV₁Z (hW_sub_V₁ Wstar.min_mem)
  let st_r := badStageSeq R prec hwf Y₀ φ₀ hbad₀ r
  let ref_r := badStageRef R prec hwf Y₀ φ₀ hbad₀ r
  have hs_sub_fin : s ⊆ st_r.fin := by
    intro a ha
    obtain ⟨i, rfl⟩ : a ∈ range y := hZ_coe ▸ hV₁Z ((InfSubNat.mem_initialFinset.mp ha).1)
    have hlt_min : y i < y r := by
      rw [hr]
      exact V₁.finsetLtInfSub_dropFinset s (y i) ha Wstar.min Wstar.min_mem
    rw [hfin_eq r]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (hy_strict.lt_iff_lt.mp hlt_min), rfl⟩
  have hW_sub_ref : (Wstar : Set ℕ) ⊆ (ref_r.tail : Set ℕ) := by
    intro b hb
    obtain ⟨j, rfl⟩ : b ∈ range y := hZ_coe ▸ hV₁Z (hW_sub_V₁ hb)
    have hle_min : y r ≤ y j := by rw [hr]; exact Wstar.min_le hb
    exact hy_mem_ref_ge (hy_strict.le_iff_le.mp hle_min)
  have hprec_ref : ∀ X ∈ infSubCube V₁, prec (ψstar X) (ref_r.arr X) := fun X hXV₁ ↦
    prec_of_prec_of_precEq (hψ_prec X (infSubCube_mono hV₁V hXV₁))
      (hφ_precEq (infSubCube_mono hV₁Z hXV₁) r)
  let ψtilde : InfSubNat → Q := fun X ↦ if X ∈ infSubCube V₁ then ψstar X else ref_r.arr X
  have hψtilde_meas : IsDiscreteMeasurable ψtilde := fun q ↦ by
    rw [preimage_ite_singleton (infSubCube V₁) ψstar ref_r.arr q]
    have hV₁_meas : MeasurableSet (infSubCube V₁) := (isClosed_infSubCube V₁).measurableSet
    exact (hV₁_meas.inter (hψ_bad.1 q)).union (hV₁_meas.compl.inter (ref_r.bad.1 q))
  have happ_W_ref :
      (InfSubNat.appendFinset st_r.fin Wstar : Set ℕ) ⊆
        (InfSubNat.appendFinset st_r.fin ref_r.tail : Set ℕ) := by
    simp only [InfSubNat.coe_appendFinset]
    exact union_subset_union_right _ hW_sub_ref
  have hψtilde_bad : IsBadArrayOn R (InfSubNat.appendFinset st_r.fin Wstar) ψtilde := by
    refine ⟨hψtilde_meas, fun X hX ↦ ?_⟩
    by_cases hXV₁ : X ∈ infSubCube V₁
    · have hSXV₁ : shiftMap X ∈ infSubCube V₁ := InfSubNat.isShiftInvariant_infSubCube V₁ hXV₁
      have h1 : ψtilde X = ψstar X := by simp only [ψtilde, hXV₁, ↓reduceIte]
      have h2 : ψtilde (shiftMap X) = ψstar (shiftMap X) := by simp only [ψtilde, hSXV₁, ↓reduceIte]
      rw [h1, h2]
      exact hψ_bad.2 X (infSubCube_mono hV₁V hXV₁)
    · have h1 : ψtilde X = ref_r.arr X := by simp only [ψtilde, hXV₁, ↓reduceIte]
      rw [h1]
      by_cases hSXV₁ : shiftMap X ∈ infSubCube V₁
      · have h2 : ψtilde (shiftMap X) = ψstar (shiftMap X) := by
          simp only [ψtilde, hSXV₁, ↓reduceIte]
        rw [h2]
        exact fun hR_step ↦ ref_r.bad.2 X (infSubCube_mono happ_W_ref hX)
          (hcompat hR_step (hprec_ref (shiftMap X) hSXV₁))
      · have h2 : ψtilde (shiftMap X) = ref_r.arr (shiftMap X) := by
          simp only [ψtilde, hSXV₁, ↓reduceIte]
        rw [h2]
        exact ref_r.bad.2 X (infSubCube_mono happ_W_ref hX)
  have hψtilde_le :
      ∀ X ∈ infSubCube (InfSubNat.appendFinset st_r.fin Wstar),
        precEq prec (ψtilde X) (ref_r.arr X) := fun X _ ↦ by
    by_cases hXV₁ : X ∈ infSubCube V₁
    · have h1 : ψtilde X = ψstar X := by simp only [ψtilde, hXV₁, ↓reduceIte]
      rw [h1]
      exact Or.inr (hprec_ref X hXV₁)
    · have h1 : ψtilde X = ref_r.arr X := by simp only [ψtilde, hXV₁, ↓reduceIte]
      rw [h1]
      exact precEq_refl prec _
  have hψtilde_const : ∀ X ∈ ellentuckSet s Wstar, ψtilde X = qstar := fun X hX ↦ by
    have hXV₁ : X ∈ infSubCube V₁ :=
      happ_sW ▸ ((ellentuckSet_eq_inter_infSubCylinder_infSubCube s Wstar).subset hX).2
    have h1 : ψtilde X = ψstar X := by simp only [ψtilde, hXV₁, ↓reduceIte]
    rw [h1]
    exact hconst_sW X hX
  exact refineList_not_prec hwf st_r.fin hψtilde_bad hψtilde_const hV₁_ell
    st_r.fin.powerset.toList (fun u hu ↦ Finset.mem_powerset.mp (Finset.mem_toList.mp hu))
    ⟨st_r.tail, st_r.arr, st_r.lt_tail, st_r.bad⟩
    (Finset.mem_toList.mpr (Finset.mem_powerset.mpr hs_sub_fin)) hW_sub_ref hψtilde_le
    (hprec_ref V₁ (self_mem_infSubCube V₁))

end MinimalBadArray

end Descriptive
