/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.AnalyticFamily
public import PaperLib.Analysis.AnalyticOMinimality.AnalyticOMinimal
public import PaperLib.Analysis.AnalyticOMinimality.AnalyticUniform
public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiBound
public import PaperLib.ModelTheory.Algebra.ModelCompleteness

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Restricted Exponential Family, Model-Completeness Bridge, and Open-Cube Homeomorphism

Defines the restricted exponential function family `Real.rexpFunctionFamily` (`exp` restricted to
`[-1, 1]`), proves its o-minimality and polynomial boundedness via `Real.anDivOMinimalStructure`,
proves the general equivalence between existential definable-set elimination and model completeness
for `realExpansionTheory F`, and introduces `Real.evalRexpPoly`, `Real.wOpenCube`,
`Real.IsBasicExpOpenCubeSet`, and the rational homeomorphism `Real.cubeToReal` (`v ↦ v / (1 - v²)`)
between `(-1, 1)` and `ℝ`.

## Main declarations

* `Real.rexpUnaryFun`, `Real.rexpFunctionFamily`, `Real.rexpOMinimalStructure`,
  `Real.isPolynomiallyBounded_rexpOMinimalStructure`,
  `Real.definableExponents_rexpOMinimalStructure`.
* `FirstOrder.Language.isModelComplete_realExpansionTheory_of_hasExistentialDefinableElimination`,
  `FirstOrder.Language.hasExistentialDefinableElimination_of_isModelComplete_realExpansionTheory`.
* `Real.analyticOnNhd_evalExpPoly`, `Real.evalRexpPoly`, `Real.wOpenCube`,
  `Real.IsBasicExpOpenCubeSet`, `Real.cubeToReal`, `Real.realToCube`, `Real.cubeToRealVec`,
  `Real.realToCubeVec`.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

/-! ### Section 1: The Restricted Exponential Family and Its O-Minimal Structure -/

/-- The restricted unary exponential function on `Fin 1 → ℝ`: equal to `Real.exp (x 0)` on
`unitCube 1` (`[-1, 1]`) and `0` outside. -/
noncomputable def rexpUnaryFun (x : Fin 1 → ℝ) : ℝ :=
  Set.indicator (unitCube 1) (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) x

lemma rexpUnaryFun_def :
    rexpUnaryFun = Set.indicator (unitCube 1) (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) := rfl

@[simp, grind =] lemma rexpUnaryFun_apply (x : Fin 1 → ℝ) :
    rexpUnaryFun x = Set.indicator (unitCube 1) (fun x : Fin 1 → ℝ ↦ Real.exp (x 0)) x := rfl

lemma rexpUnaryFun_of_mem_Icc {x : Fin 1 → ℝ} (hx : x 0 ∈ Set.Icc (-1 : ℝ) 1) :
    rexpUnaryFun x = Real.exp (x 0) := by
  have hmem : x ∈ unitCube 1 := by
    rw [mem_unitCube_iff]
    intro i; fin_cases i; exact hx
  rw [rexpUnaryFun_apply, Set.indicator_of_mem hmem]

lemma rexpUnaryFun_of_notMem_Icc {x : Fin 1 → ℝ} (hx : x 0 ∉ Set.Icc (-1 : ℝ) 1) :
    rexpUnaryFun x = 0 := by
  have hnot : x ∉ unitCube 1 := fun hmem ↦ hx ((mem_unitCube_iff.mp hmem) 0)
  rw [rexpUnaryFun_apply, Set.indicator_of_notMem hnot]

/-- The arity-graded restricted exponential function family `ℱ_{rexp}`. -/
noncomputable def rexpFunctionFamily : Real.FunctionFamily
  | 1 => {rexpUnaryFun}
  | _ => ∅

lemma rexpFunctionFamily_def :
    rexpFunctionFamily = fun | 1 => {rexpUnaryFun} | _ => ∅ := rfl

@[simp, grind =] lemma rexpFunctionFamily_zero : rexpFunctionFamily 0 = ∅ := rfl

@[simp, grind =] lemma rexpFunctionFamily_add_two (n : ℕ) : rexpFunctionFamily (n + 2) = ∅ := rfl

@[simp, grind =] lemma mem_rexpFunctionFamily_one_iff {f : (Fin 1 → ℝ) → ℝ} :
    f ∈ rexpFunctionFamily 1 ↔ f = rexpUnaryFun := Iff.rfl

lemma rexpUnaryFun_mem_rexpFunctionFamily : rexpUnaryFun ∈ rexpFunctionFamily 1 := rfl

lemma rexpUnaryFun_mem_restrictedAnalyticFamily :
    rexpUnaryFun ∈ restrictedAnalyticFamily 1 :=
  indicator_unitCube_mem_restrictedAnalyticFamily fun x _ ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).analyticAt x).rexp

lemma rexpFunctionFamily_subset_restrictedAnalyticFamily (n : ℕ) :
    rexpFunctionFamily n ⊆ restrictedAnalyticFamily n := by
  rcases n with _ | _ | n
  · exact Set.empty_subset _
  · rintro _ rfl; exact rexpUnaryFun_mem_restrictedAnalyticFamily
  · exact Set.empty_subset _

lemma rexpFunctionFamily_subset_anDivFamily (n : ℕ) :
    rexpFunctionFamily n ⊆ anDivFamily n :=
  (rexpFunctionFamily_subset_restrictedAnalyticFamily n).trans
    (restrictedAnalyticFamily_subset_anDivFamily n)

lemma rexpFunctionFamily_subset_anDivRootFamily (n : ℕ) :
    rexpFunctionFamily n ⊆ anDivRootFamily n :=
  (rexpFunctionFamily_subset_anDivFamily n).trans (anDivFamily_subset_anDivRootFamily n)

end Real

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

/-- First-order o-minimality of `ℝ_{rexp}` on `ℝ`. -/
theorem isOMinimal_realExpansion_rexp :
    (realExpansion Real.rexpFunctionFamily).IsOMinimal ℝ := by
  rw [isOMinimal_iff]
  intro s hs
  exact isOMinimal_realExpansion_anDivRootFamily.isFiniteUnionOfPointsAndIntervals_of_definable₁
    (realExpansion_definable_mono Real.rexpFunctionFamily_subset_anDivRootFamily hs)

end FirstOrder.Language

namespace Real

open FirstOrder FirstOrder.Language

/-- The canonical geometric o-minimal structure `ℝ_{rexp}` on `ℝ`. -/
noncomputable def rexpOMinimalStructure : OMinimalStructure :=
  toOMinimalStructureOfRealExpansion isOMinimal_realExpansion_rexp

lemma rexpOMinimalStructure_def :
    rexpOMinimalStructure = toOMinimalStructureOfRealExpansion isOMinimal_realExpansion_rexp := rfl

lemma rexpOMinimalStructure_isDefinable_iff {n : ℕ} {S : Set (Fin n → ℝ)} :
    rexpOMinimalStructure.IsDefinable S ↔
      (Set.univ : Set ℝ).Definable (realExpansion rexpFunctionFamily) S := by
  rw [rexpOMinimalStructure_def, toOMinimalStructureOfRealExpansion_isDefinable_iff]

lemma rexpOMinimalStructure_le_anDiv :
    rexpOMinimalStructure ≤ anDivOMinimalStructure := by
  intro n S hS
  rw [rexpOMinimalStructure_def, mem_toOMinimalStructureOfRealExpansion_definableSets_iff] at hS
  rw [anDivOMinimalStructure_def, mem_toOMinimalStructureOfRealExpansion_definableSets_iff]
  exact realExpansion_definable_mono rexpFunctionFamily_subset_anDivRootFamily hS

theorem isPolynomiallyBounded_rexpOMinimalStructure :
    rexpOMinimalStructure.IsPolynomiallyBounded := by
  intro f ⟨a, ha⟩
  exact isPolynomiallyBounded_anDivOMinimalStructure f
    ⟨a, rexpOMinimalStructure_le_anDiv 2 ha⟩

theorem definableExponents_rexpOMinimalStructure :
    rexpOMinimalStructure.definableExponents = Set.range (Rat.cast : ℚ → ℝ) := by
  refine Set.Subset.antisymm ?_ ?_
  · rw [← definableExponents_anDivOMinimalStructure]
    exact OMinimalStructure.definableExponents_mono rexpOMinimalStructure_le_anDiv
  · rintro _ ⟨q, rfl⟩
    exact OMinimalStructure.ratCast_mem_definableExponents rexpOMinimalStructure q

lemma isDefinable_anDiv_of_isQFDefinableIn_rexp {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsQFDefinableIn rexpFunctionFamily S) :
    anDivOMinimalStructure.IsDefinable S :=
  anDivOMinimalStructure_isDefinable_iff_isQFDefinableIn_anDivFamily.mpr
    (hS.mono rexpFunctionFamily_subset_anDivFamily)

lemma isDefinable_anDiv_of_isExistentialDefinableIn_rexp {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn rexpFunctionFamily S) :
    anDivOMinimalStructure.IsDefinable S := by
  rw [anDivOMinimalStructure_isDefinable_iff]
  exact realExpansion_definable_mono rexpFunctionFamily_subset_anDivRootFamily hS.definable_univ

end Real

/-! ### Section 2: Existential Elimination ↔ Model Completeness Bridge and Closure Lemmas -/

namespace FirstOrder.Language

open FirstOrder Structure BoundedFormula

private def exsN {L : Language} {α : Type*} {n : ℕ} :
    ∀ (m : ℕ), L.BoundedFormula α (n + m) → L.BoundedFormula α n
  | 0, φ => φ
  | m + 1, φ => exsN m φ.ex

private lemma isExistential_exsN {L : Language} {α : Type*} {n : ℕ} :
    ∀ (m : ℕ) {φ : L.BoundedFormula α (n + m)}, φ.IsExistential → (exsN m φ).IsExistential
  | 0, _, hφ => hφ
  | m + 1, _, hφ => isExistential_exsN m hφ.ex

private lemma finAppend_snoc_eq {M : Type*} {n m : ℕ} (xs : Fin n → M) (ys : Fin m → M) (a : M) :
    Fin.append xs (Fin.snoc ys a) = Fin.snoc (Fin.append xs ys) a := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have h1 : Fin.castAdd (m + 1) j = (Fin.castAdd m j).castSucc := by ext; rfl
    rw [Fin.append_left, h1, Fin.snoc_castSucc, Fin.append_left]
  · rw [Fin.append_right]
    refine Fin.lastCases ?_ (fun k ↦ ?_) j
    · have h2 : Fin.natAdd n (Fin.last m) = Fin.last (n + m) := by ext; simp
      rw [Fin.snoc_last, h2]
      exact (Fin.snoc_last (α := fun _ ↦ M) a (Fin.append xs ys)).symm
    · have h3 : Fin.natAdd n k.castSucc = (Fin.natAdd n k).castSucc := by ext; simp
      rw [Fin.snoc_castSucc, h3]
      exact ((Fin.snoc_castSucc (α := fun _ ↦ M) a (Fin.append xs ys) (Fin.natAdd n k)).trans
        (Fin.append_right xs ys k)).symm

private lemma realize_exsN {L : Language} {M : Type*} [L.Structure M] {α : Type*} {n : ℕ} :
    ∀ (m : ℕ) (φ : L.BoundedFormula α (n + m)) (v : α → M) (xs : Fin n → M),
      (exsN m φ).Realize v xs ↔ ∃ ys : Fin m → M, φ.Realize v (Fin.append xs ys)
  | 0, φ, v, xs => by
    have h0 : ∀ ys : Fin 0 → M, Fin.append xs ys = xs := fun ys ↦ funext (Fin.append_left xs ys)
    simp [exsN, h0]
  | m + 1, φ, v, xs => by
    rw [exsN, realize_exsN m φ.ex v xs]
    simp only [BoundedFormula.realize_ex]
    constructor
    · rintro ⟨ys, a, h⟩
      exact ⟨Fin.snoc ys a, by rwa [finAppend_snoc_eq]⟩
    · rintro ⟨ys, h⟩
      refine ⟨Fin.init ys, ys (Fin.last m), ?_⟩
      rwa [← finAppend_snoc_eq, Fin.snoc_init_self]

private lemma isQF_mapFreeVar_rexp {L : Language} {α β : Type*} (g : α → β) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsQF) : (φ.mapFreeVar g).IsQF := by
  induction hφ with
  | falsum => exact isQF_bot
  | of_isAtomic hA =>
    cases hA with
    | equal _ _ => exact (IsAtomic.equal _ _).isQF
    | rel _ _ => exact (IsAtomic.rel _ _).isQF
  | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂

private lemma isExistential_mapFreeVar_rexp {L : Language} {α β : Type*} (g : α → β) {n : ℕ}
    {φ : L.BoundedFormula α n} (hφ : φ.IsExistential) : (φ.mapFreeVar g).IsExistential := by
  induction hφ with
  | of_isQF hq => exact (isQF_mapFreeVar_rexp g hq).isExistential
  | ex _ ih => exact ih.ex

private lemma realize_alls_relabel_sumInr_rexp {L : Language} {P : Type*} [L.Structure P]
    {k n : ℕ} (θ₀ : L.BoundedFormula (Fin k) n) :
    P ⊨ (θ₀.relabel (Sum.inr : Fin k → Empty ⊕ Fin k)).alls ↔
      ∀ (w : Fin k → P) (xs : Fin n → P), θ₀.Realize w xs := by
  simp only [Sentence.Realize, BoundedFormula.realize_alls, BoundedFormula.realize_relabel,
    Sum.elim_comp_inr]
  refine ⟨fun h w xs ↦ ?_, fun h tup ↦ h (tup ∘ Fin.castAdd n) (tup ∘ Fin.natAdd k)⟩
  have hwx := h (Fin.append w xs)
  have hl : Fin.append w xs ∘ Fin.castAdd n = w := funext (Fin.append_left w xs)
  have hr : Fin.append w xs ∘ Fin.natAdd k = xs := funext (Fin.append_right w xs)
  rwa [hl, hr] at hwx

private lemma completeTheory_modelsBoundedFormula_of_realize {L : Language} {M : Type*}
    [L.Structure M] [hne : Nonempty M] {α : Type*} {n : ℕ} {θ : L.BoundedFormula α n}
    (hM : ∀ (v : α → M) (xs : Fin n → M), θ.Realize v xs) :
    L.completeTheory M ⊨ᵇ θ := by
  classical
  let s : Finset α := θ.freeVarFinset
  let e : ↥s ≃ Fin s.card := s.equivFin
  let θ₀ : L.BoundedFormula (Fin s.card) n := θ.restrictFreeVar e
  let σ : L.Sentence := (θ₀.relabel (Sum.inr : Fin s.card → Empty ⊕ Fin s.card)).alls
  have hσM : M ⊨ σ := by
    rw [realize_alls_relabel_sumInr_rexp]
    intro w xs
    obtain ⟨m₀⟩ := hne
    let v : α → M := fun a ↦ if ha : a ∈ s then w (e ⟨a, ha⟩) else m₀
    exact (BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [v])).mpr (hM v xs)
  intro N v xs
  have hσN : (N : Type _) ⊨ σ := Theory.realize_sentence_of_mem (L.completeTheory M) hσM
  let g : Fin s.card → α := fun k ↦ (e.symm k).val
  exact (BoundedFormula.realize_restrictFreeVar v (f := e) (v := v ∘ g)
    (fun a ↦ by simp [g])).mp ((realize_alls_relabel_sumInr_rexp θ₀).mp hσN (v ∘ g) xs)

/-- Existential definable-set elimination for `F` implies model completeness of
`realExpansionTheory F`. -/
theorem isModelComplete_realExpansionTheory_of_hasExistentialDefinableElimination
    {F : Real.FunctionFamily} (hElim : HasExistentialDefinableElimination F) :
    (realExpansionTheory F).IsModelComplete := by
  refine ((Theory.isModelComplete_tfae (realExpansionTheory F)).out 1 3).mpr ?_
  intro α n φ
  classical
  let s : Finset α := φ.freeVarFinset
  let k : ℕ := s.card
  let e : ↥s ≃ Fin k := s.equivFin
  let φ₀ : (realExpansion F).BoundedFormula (Fin k) n := φ.restrictFreeVar e
  let φ₁ : (realExpansion F).Formula (Fin (k + n)) :=
    φ₀.toFormula.relabel finSumFinEquiv
  let S : Set (Fin (k + n) → ℝ) := {z | φ₁.Realize z}
  have hS_def : (Set.univ : Set ℝ).Definable (realExpansion F) S :=
    (Set.empty_definable_iff.mpr ⟨φ₁, rfl⟩).mono (Set.empty_subset _)
  obtain ⟨m, A, hA_qf, hS_eq⟩ := hElim (k + n) S hS_def
  obtain ⟨θ₀, hθ₀_qf, hA_eq⟩ := Set.empty_isQFDefinable_iff.mp
    ((realExpansion_isQFDefinable_iff_isQFDefinableIn (∅ : Set ℝ)).mpr hA_qf)
  let gIdx : Fin ((k + n) + m) → Fin k ⊕ Fin (n + m) :=
    Fin.addCases (Fin.addCases Sum.inl (fun j ↦ Sum.inr (Fin.castAdd m j)))
      (fun j ↦ Sum.inr (Fin.natAdd n j))
  let θ : (realExpansion F).BoundedFormula (Fin k) (n + m) :=
    (BoundedFormula.relabel gIdx θ₀).castLE (Nat.add_zero (n + m)).le
  have hθ_qf : θ.IsQF := (BoundedFormula.IsQF.relabel hθ₀_qf gIdx).castLE
  let ψ₀ : (realExpansion F).BoundedFormula (Fin k) n := exsN m θ
  have hψ₀_ex : ψ₀.IsExistential := isExistential_exsN m hθ_qf.isExistential
  have hψ₀_iff : ∀ (v : Fin k → ℝ) (xs : Fin n → ℝ), φ₀.Realize v xs ↔ ψ₀.Realize v xs := by
    intro v xs
    have hφ₁ : φ₁.Realize (Fin.append v xs) ↔ φ₀.Realize v xs := by
      dsimp only [φ₁]
      rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
      have hl : (Fin.append v xs ∘ finSumFinEquiv) ∘ Sum.inl = v := by
        ext i; simp [finSumFinEquiv]
      have hr : (Fin.append v xs ∘ finSumFinEquiv) ∘ Sum.inr = xs := by
        ext j; simp [finSumFinEquiv]
      rw [hl, hr]
    have hmemS : Fin.append v xs ∈ S ↔ ∃ y : Fin m → ℝ, Fin.append (Fin.append v xs) y ∈ A := by
      simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hS_eq (Fin.append v xs)
    rw [← hφ₁]
    change Fin.append v xs ∈ S ↔ ψ₀.Realize v xs
    rw [hmemS, realize_exsN]
    refine exists_congr fun ys ↦ ?_
    have hmemA : Fin.append (Fin.append v xs) ys ∈ A ↔
        Formula.Realize θ₀ (Fin.append (Fin.append v xs) ys) := by
      simpa only [Set.mem_ofPred_eq] using Set.ext_iff.mp hA_eq (Fin.append (Fin.append v xs) ys)
    rw [hmemA]
    dsimp only [θ]
    rw [BoundedFormula.realize_castLE_of_eq (Nat.add_zero (n + m)), BoundedFormula.realize_relabel,
      Formula.Realize]
    have hcomp : Sum.elim v (((Fin.append xs ys) ∘ Fin.cast (Nat.add_zero (n + m))) ∘
        Fin.castAdd 0) ∘ gIdx = Fin.append (Fin.append v xs) ys := by
      ext u
      refine Fin.addCases (fun u₁ ↦ ?_) (fun j ↦ ?_) u
      · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u₁ <;> simp [gIdx]
      · simp [gIdx]
    rw [hcomp]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  let liftVar : Fin k → α := fun i ↦ (e.symm i).val
  refine ⟨ψ₀.mapFreeVar liftVar, isExistential_mapFreeVar_rexp liftVar hψ₀_ex, ?_⟩
  rw [realExpansionTheory_def]
  refine completeTheory_modelsBoundedFormula_of_realize fun v xs ↦ ?_
  rw [BoundedFormula.realize_iff, BoundedFormula.realize_mapFreeVar]
  exact (BoundedFormula.realize_restrictFreeVar v (fun a ↦ by simp [liftVar])).symm.trans
    (hψ₀_iff (v ∘ liftVar) xs)

private lemma isExistentialDefinableIn_of_isExistential_boundedFormula
    {F : Real.FunctionFamily} {n : ℕ} {θ : (realExpansion F).BoundedFormula Empty n}
    (hθ : θ.IsExistential) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | θ.Realize Empty.elim x} := by
  induction hθ with
  | of_isQF hq =>
    exact IsExistentialDefinableIn.of_isQFDefinableIn (isQFDefinableIn_of_isQF_boundedFormula hq)
  | ex _ ih =>
    exact ih.proj_snoc.of_eq (by ext x; simp [BoundedFormula.realize_ex])

/-- Model completeness of `realExpansionTheory F` implies existential definable-set elimination
for `F`. -/
theorem hasExistentialDefinableElimination_of_isModelComplete_realExpansionTheory
    {F : Real.FunctionFamily} (hMC : (realExpansionTheory F).IsModelComplete) :
    HasExistentialDefinableElimination F := by
  intro n S hS
  obtain ⟨φ, rfl⟩ := Set.empty_definable_iff.mp ((realExpansion_definable_iff_empty _).mp hS)
  obtain ⟨ψ, hψ_ex, hiff⟩ := hMC.exists_isExistential φ
  have hreal : ∀ x : Fin n → ℝ, φ.Realize x ↔ ψ.Realize x Fin.elim0 := fun x ↦ by
    have _ : ℝ ⊨ realExpansionTheory F := by rw [realExpansionTheory_def]; infer_instance
    rw [Formula.Realize]
    have h0 := BoundedFormula.realize_iff.mp
      (@Theory.ModelsBoundedFormula.realize_boundedFormula _ _ _ _ _ hiff ℝ _ _ inferInstance x
        Fin.elim0)
    exact (iff_of_eq (congrArg _ (Subsingleton.elim _ _))).trans h0
  have hrel_ex : (ψ.relabel (fun i : Fin n ↦ (Sum.inr i : Empty ⊕ Fin n))).IsExistential :=
    hψ_ex.relabel _
  refine (isExistentialDefinableIn_of_isExistential_boundedFormula hrel_ex).of_eq ?_
  ext x
  simp only [Set.mem_ofPred_eq, Nat.add_zero, BoundedFormula.realize_relabel, hreal x]
  change BoundedFormula.Realize ψ (Sum.elim Empty.elim x ∘ Sum.inr) _ ↔
    BoundedFormula.Realize ψ x Fin.elim0
  rw [Sum.elim_comp_inr]
  exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))

section ExistentialExtraClosure

variable {F F₁ F₂ : Real.FunctionFamily}

/-- Monotonicity of `IsExistentialDefinableIn` under family inclusion. -/
theorem IsExistentialDefinableIn.mono (hF : ∀ n, F₁ n ⊆ F₂ n) {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsExistentialDefinableIn F₁ S) : IsExistentialDefinableIn F₂ S := by
  rcases hS with ⟨m, A, hA, rfl⟩
  exact ⟨m, A, hA.mono hF, rfl⟩

/-- Preimage of an existentially definable set under coordinate reindexing is existentially
definable. -/
theorem IsExistentialDefinableIn.rexp_coord {n k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : IsExistentialDefinableIn F S) (σ : Fin k → Fin n) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | x ∘ σ ∈ S} := by
  rcases hS with ⟨m, A, hA, rfl⟩
  let σ' : Fin (k + m) → Fin (n + m) :=
    Fin.addCases (fun i ↦ Fin.castAdd m (σ i)) (fun j ↦ Fin.natAdd n j)
  refine ⟨m, {z : Fin (n + m) → ℝ | z ∘ σ' ∈ A}, hA.preimage_coord σ', ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ iff_of_eq (congrArg (· ∈ A) ?_)
  ext u
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u <;> simp [σ']

/-- Preimage of an existentially definable set under a tuple of term functions is existentially
definable. -/
theorem IsExistentialDefinableIn.comp {n k : ℕ} {S : Set (Fin k → ℝ)}
    (hS : IsExistentialDefinableIn F S) (g : Fin k → (Fin n → ℝ) → ℝ)
    (hg : ∀ j, IsTermFun F (g j)) :
    IsExistentialDefinableIn F {x : Fin n → ℝ | (fun j ↦ g j x) ∈ S} := by
  rcases hS with ⟨m, A, hA, rfl⟩
  let g' : Fin (k + m) → (Fin (n + m) → ℝ) → ℝ :=
    Fin.addCases (fun i z ↦ g i (z ∘ Fin.castAdd m)) (fun j z ↦ z (Fin.natAdd n j))
  have hg' : ∀ u, IsTermFun F (g' u) := fun u ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
    · simpa only [g', Fin.addCases_left] using (hg i).comp_coord (Fin.castAdd m)
    · simpa only [g', Fin.addCases_right] using IsTermFun.proj (Fin.natAdd n j)
  refine ⟨m, {z : Fin (n + m) → ℝ | (fun u ↦ g' u z) ∈ A}, hA.comp g' hg', ?_⟩
  ext x
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun y ↦ iff_of_eq (congrArg (· ∈ A) ?_)
  ext u
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
  · simp [g', show Fin.append x y ∘ Fin.castAdd m = x from funext (Fin.append_left x y)]
  · simp [g']

/-- Finite union of existentially definable sets is existentially definable. -/
theorem IsExistentialDefinableIn.biUnion {ι : Type*} {n : ℕ} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, IsExistentialDefinableIn F (A i)) :
    IsExistentialDefinableIn F (⋃ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsExistentialDefinableIn.empty.of_eq (by ext; simp)
  | insert a s _ ih =>
    exact ((hA a (Finset.mem_insert_self a s)).union
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))).of_eq (by ext; simp)

/-- Finite intersection of existentially definable sets is existentially definable. -/
theorem IsExistentialDefinableIn.biInter {ι : Type*} {n : ℕ} (s : Finset ι)
    (A : ι → Set (Fin n → ℝ)) (hA : ∀ i ∈ s, IsExistentialDefinableIn F (A i)) :
    IsExistentialDefinableIn F (⋂ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsExistentialDefinableIn.univ.of_eq (by ext; simp)
  | insert a s _ ih =>
    exact ((hA a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))).of_eq (by ext; simp)

/-- Indexed finite union of existentially definable sets is existentially definable. -/
theorem IsExistentialDefinableIn.iUnion {ι : Type*} [Finite ι] {n : ℕ} (A : ι → Set (Fin n → ℝ))
    (hA : ∀ i, IsExistentialDefinableIn F (A i)) : IsExistentialDefinableIn F (⋃ i, A i) := by
  let _ := Fintype.ofFinite ι
  exact (IsExistentialDefinableIn.biUnion Finset.univ A fun i _ ↦ hA i).of_eq (by ext; simp)

/-- Indexed finite intersection of existentially definable sets is existentially definable. -/
theorem IsExistentialDefinableIn.iInter {ι : Type*} [Finite ι] {n : ℕ} (A : ι → Set (Fin n → ℝ))
    (hA : ∀ i, IsExistentialDefinableIn F (A i)) : IsExistentialDefinableIn F (⋂ i, A i) := by
  let _ := Fintype.ofFinite ι
  exact (IsExistentialDefinableIn.biInter Finset.univ A fun i _ ↦ hA i).of_eq (by ext; simp)

end ExistentialExtraClosure

end FirstOrder.Language

/-! ### Section 3: Analyticity, `evalRexpPoly`, Open Unit Cubes, and Homeomorphism -/

namespace Real

open FirstOrder.Language

/-- Every exponential polynomial `evalExpPoly hr P` is real-analytic everywhere on `Fin n → ℝ`. -/
theorem analyticOnNhd_evalExpPoly {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    AnalyticOnNhd ℝ (evalExpPoly hr P) Set.univ := by
  intro x _
  induction P using MvPolynomial.induction_on with
  | C c =>
    have heq : evalExpPoly hr (MvPolynomial.C c) = fun _ ↦ c := funext fun _ ↦ evalExpPoly_C hr c _
    rw [heq]; exact analyticAt_const
  | add p q ihp ihq =>
    have heq : evalExpPoly hr (p + q) = fun y ↦ evalExpPoly hr p y + evalExpPoly hr q y :=
      funext fun y ↦ evalExpPoly_add hr p q y
    rw [heq]; exact ihp.add ihq
  | mul_X p s ihp =>
    have heq : evalExpPoly hr (p * MvPolynomial.X s) =
        fun y ↦ evalExpPoly hr p y * evalExpPoly hr (MvPolynomial.X s) y :=
      funext fun y ↦ evalExpPoly_mul hr p (MvPolynomial.X s) y
    rw [heq]
    refine ihp.mul ?_
    rcases s with i | j
    · have hX : evalExpPoly hr (MvPolynomial.X (Sum.inl i)) = fun y ↦ y i :=
        funext fun y ↦ evalExpPoly_X_inl hr i y
      rw [hX]; exact (ContinuousLinearMap.proj (R := ℝ) i).analyticAt x
    · have hX : evalExpPoly hr (MvPolynomial.X (Sum.inr j)) =
          fun y ↦ Real.exp (y ⟨j.val, lt_of_lt_of_le j.isLt hr⟩) :=
        funext fun y ↦ evalExpPoly_X_inr hr j y
      rw [hX]
      exact ((ContinuousLinearMap.proj (R :=
          ℝ) ⟨j.val, lt_of_lt_of_le j.isLt hr⟩).analyticAt x).rexp

/-- Evaluation of `P : MvPolynomial (Fin n ⊕ Fin r) ℝ` with `rexpUnaryFun` in place of `Real.exp`.
Always a `rexpFunctionFamily` term function, agreeing with `evalExpPoly hr P` wherever the first
`r` coordinates lie in `[-1, 1]`. -/
noncomputable def evalRexpPoly {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) : ℝ :=
  MvPolynomial.eval
    (Sum.elim x (fun j : Fin r ↦ rexpUnaryFun ![x ⟨j.val, lt_of_lt_of_le j.isLt hr⟩])) P

lemma evalRexpPoly_def {n r : ℕ} (hr : r ≤ n)
    (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) (x : Fin n → ℝ) :
    evalRexpPoly hr P x =
      MvPolynomial.eval
        (Sum.elim x (fun j : Fin r ↦ rexpUnaryFun ![x ⟨j.val, lt_of_lt_of_le j.isLt hr⟩])) P := rfl

lemma isTermFun_evalRexpPoly {n r : ℕ} (hr : r ≤ n) (P : MvPolynomial (Fin n ⊕ Fin r) ℝ) :
    IsTermFun rexpFunctionFamily (evalRexpPoly hr P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact (IsTermFun.const c).of_eq
      (funext fun x ↦ by simp only [evalRexpPoly_def, MvPolynomial.eval_C])
  | add p q ihp ihq =>
    exact (ihp.add ihq).of_eq (funext fun x ↦ by simp only [evalRexpPoly_def, map_add])
  | mul_X p s ihp =>
    have hX : IsTermFun rexpFunctionFamily (evalRexpPoly hr (MvPolynomial.X s)) := by
      rcases s with i | j
      · exact (IsTermFun.proj i).of_eq (funext fun x ↦ by
          simp only [evalRexpPoly_def, MvPolynomial.eval_X, Sum.elim_inl])
      · refine (IsTermFun.apply rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily
          ![fun x : Fin n → ℝ ↦ x ⟨j.val, lt_of_lt_of_le j.isLt hr⟩] fun u ↦ by
            fin_cases u; exact IsTermFun.proj _).of_eq (funext fun x ↦ ?_)
        simp only [evalRexpPoly_def, MvPolynomial.eval_X, Sum.elim_inr]
        congr 1; ext u; fin_cases u; rfl
    exact (ihp.mul hX).of_eq (funext fun x ↦ by simp only [evalRexpPoly_def, map_mul])

lemma evalRexpPoly_eq_evalExpPoly {n r : ℕ} (hr : r ≤ n) (P : MvPolynomial (Fin n ⊕ Fin r) ℝ)
    {x : Fin n → ℝ} (hx : ∀ j : Fin r, x ⟨j.val, lt_of_lt_of_le j.isLt hr⟩ ∈ Set.Icc (-1 : ℝ) 1) :
    evalRexpPoly hr P x = evalExpPoly hr P x := by
  rw [evalRexpPoly_def, evalExpPoly_def]
  refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun s ↦ ?_)
  rcases s with i | j
  · rfl
  · simp only [Sum.elim_inr]
    exact rexpUnaryFun_of_mem_Icc (hx j)

/-- The open unit cube `(-1, 1)^n ⊆ (Fin n → ℝ)`. -/
def wOpenCube (n : ℕ) : Set (Fin n → ℝ) :=
  Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1

lemma wOpenCube_def (n : ℕ) :
    wOpenCube n = Set.pi Set.univ fun _ ↦ Set.Ioo (-1 : ℝ) 1 := rfl

@[simp, grind =] lemma mem_wUnitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ wOpenCube n ↔ ∀ i : Fin n, -1 < x i ∧ x i < 1 := by
  simp [wOpenCube, Set.mem_Ioo]

lemma wOpenCube_subset_unitCube (n : ℕ) : wOpenCube n ⊆ unitCube n := fun _ hx ↦
  mem_unitCube_iff.mpr fun i ↦ ⟨(mem_wUnitCube_iff.mp hx i).1.le,
    (mem_wUnitCube_iff.mp hx i).2.le⟩

lemma openUnitCube_append_iff {r₁ r₂ : ℕ} {z₁ : Fin r₁ → ℝ} {z₂ : Fin r₂ → ℝ} :
    Fin.append z₁ z₂ ∈ wOpenCube (r₁ + r₂) ↔
      z₁ ∈ wOpenCube r₁ ∧ z₂ ∈ wOpenCube r₂ := by
  simp only [mem_wUnitCube_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ by simpa using h (Fin.castAdd r₂ i),
      fun j ↦ by simpa using h (Fin.natAdd r₁ j)⟩
  · rintro ⟨h₁, h₂⟩ u
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) u
    · simpa using h₁ i
    · simpa using h₂ j

lemma isOpen_wOpenCube (n : ℕ) : IsOpen (wOpenCube n) :=
  isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo

lemma isQFDefinableIn_openUnitCube (F : FunctionFamily) (n : ℕ) :
    IsQFDefinableIn F (wOpenCube n) := by
  have heq : wOpenCube n =
      ⋂ i : Fin n, ({x : Fin n → ℝ | (-1 : ℝ) < x i} ∩ {x : Fin n → ℝ | x i < 1}) := by
    ext x; simp [mem_wUnitCube_iff]
  rw [heq]
  exact IsQFDefinableIn.iInter _ fun i ↦
    (IsQFDefinableIn.ltLocus (IsTermFun.const (-1)) (IsTermFun.proj i)).inter
      (IsQFDefinableIn.ltLocus (IsTermFun.proj i) (IsTermFun.const 1))

/-- A basic exponential-polynomial subset of the open unit cube `(-1, 1)^n`. -/
def IsBasicExpOpenCubeSet {n : ℕ} (S : Set (Fin n → ℝ)) : Prop :=
  ∃ (p q : ℕ) (P : Fin p → MvPolynomial (Fin n ⊕ Fin n) ℝ)
    (Q : Fin q → MvPolynomial (Fin n ⊕ Fin n) ℝ),
    S = {x : Fin n → ℝ | x ∈ wOpenCube n ∧
      (∀ i : Fin p, evalExpPoly le_rfl (P i) x = 0) ∧
      (∀ j : Fin q, 0 < evalExpPoly le_rfl (Q j) x)}

lemma isBasicExpOpenCubeSet_def {n : ℕ} (S : Set (Fin n → ℝ)) :
    IsBasicExpOpenCubeSet S =
      (∃ (p q : ℕ) (P : Fin p → MvPolynomial (Fin n ⊕ Fin n) ℝ)
        (Q : Fin q → MvPolynomial (Fin n ⊕ Fin n) ℝ),
        S = {x : Fin n → ℝ | x ∈ wOpenCube n ∧
          (∀ i : Fin p, evalExpPoly le_rfl (P i) x = 0) ∧
          (∀ j : Fin q, 0 < evalExpPoly le_rfl (Q j) x)}) := rfl

lemma isQFDefinableIn_rexp_of_isBasicExpOpenCubeSet {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : IsBasicExpOpenCubeSet S) : IsQFDefinableIn rexpFunctionFamily S := by
  rcases hS with ⟨p, q, P, Q, rfl⟩
  have h1 : IsQFDefinableIn rexpFunctionFamily (wOpenCube n) :=
    isQFDefinableIn_openUnitCube rexpFunctionFamily n
  have h2 : IsQFDefinableIn rexpFunctionFamily
      (⋂ i : Fin p, {x : Fin n → ℝ | evalRexpPoly le_rfl (P i) x = 0}) :=
    IsQFDefinableIn.iInter _ fun i ↦
      IsQFDefinableIn.eqLocus (isTermFun_evalRexpPoly le_rfl (P i)) IsTermFun.zero
  have h3 : IsQFDefinableIn rexpFunctionFamily
      (⋂ j : Fin q, {x : Fin n → ℝ | 0 < evalRexpPoly le_rfl (Q j) x}) :=
    IsQFDefinableIn.iInter _ fun j ↦
      IsQFDefinableIn.ltLocus IsTermFun.zero (isTermFun_evalRexpPoly le_rfl (Q j))
  refine ((h1.inter h2).inter h3).of_eq (Set.ext fun x ↦ ?_)
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun ⟨⟨hx, hP⟩, hQ⟩ ↦ ⟨hx, fun i ↦ ?_, fun j ↦ ?_⟩,
    fun ⟨hx, hP, hQ⟩ ↦ ⟨⟨hx, fun i ↦ ?_⟩, fun j ↦ ?_⟩⟩
  · rw [← evalRexpPoly_eq_evalExpPoly le_rfl (P i) (fun a ↦
      mem_unitCube_iff.mp (wOpenCube_subset_unitCube n hx) a)]; exact hP i
  · rw [← evalRexpPoly_eq_evalExpPoly le_rfl (Q j) (fun a ↦
      mem_unitCube_iff.mp (wOpenCube_subset_unitCube n hx) a)]; exact hQ j
  · rw [evalRexpPoly_eq_evalExpPoly le_rfl (P i) (fun a ↦
      mem_unitCube_iff.mp (wOpenCube_subset_unitCube n hx) a)]; exact hP i
  · rw [evalRexpPoly_eq_evalExpPoly le_rfl (Q j) (fun a ↦
      mem_unitCube_iff.mp (wOpenCube_subset_unitCube n hx) a)]; exact hQ j

/-- Rational homeomorphism `(-1, 1) → ℝ`, `v ↦ v / (1 - v ^ 2)`. -/
noncomputable def cubeToReal (v : ℝ) : ℝ := v / (1 - v ^ 2)

lemma cubeToReal_def (v : ℝ) : cubeToReal v = v / (1 - v ^ 2) := rfl

/-- Inverse homeomorphism `ℝ → (-1, 1)`, `t ↦ 2 t / (1 + √(1 + 4 t ^ 2))`. -/
noncomputable def realToCube (t : ℝ) : ℝ := 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2))

lemma realToCube_def (t : ℝ) : realToCube t = 2 * t / (1 + Real.sqrt (1 + 4 * t ^ 2)) := rfl

private lemma one_sub_sq_pos_of_mem_Ioo {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) : 0 < 1 - v ^ 2 := by
  nlinarith [hv.1, hv.2]

lemma realToCube_mem_Ioo (t : ℝ) : realToCube t ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hs_nonneg : 0 ≤ Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_nonneg _
  have hden_pos : 0 < 1 + Real.sqrt (1 + 4 * t ^ 2) := by linarith
  have hsq : (2 * t) ^ 2 < (1 + Real.sqrt (1 + 4 * t ^ 2)) ^ 2 := by
    have h1 : (Real.sqrt (1 + 4 * t ^ 2)) ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
    nlinarith [hs_nonneg]
  have habs : |2 * t| < 1 + Real.sqrt (1 + 4 * t ^ 2) := by
    have h := sq_lt_sq.mp hsq
    rwa [abs_of_pos hden_pos] at h
  rw [abs_lt] at habs
  rw [realToCube_def]
  exact ⟨(lt_div_iff₀ hden_pos).mpr (by linarith [habs.1]),
    (div_lt_iff₀ hden_pos).mpr (by linarith [habs.2])⟩

lemma cubeToReal_realToCube (t : ℝ) : cubeToReal (realToCube t) = t := by
  set s := Real.sqrt (1 + 4 * t ^ 2)
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hden_pos : 0 < 1 + s := by linarith
  have hden_ne : 1 + s ≠ 0 := hden_pos.ne'
  have hs2 : s ^ 2 = 1 + 4 * t ^ 2 := Real.sq_sqrt (by positivity)
  have hsub : 1 - (2 * t / (1 + s)) ^ 2 = 2 / (1 + s) := by
    field_simp [hden_ne]
    nlinarith [hs2]
  rw [cubeToReal_def, realToCube_def]
  change (2 * t / (1 + s)) / (1 - (2 * t / (1 + s)) ^ 2) = t
  rw [hsub]
  field_simp [hden_ne]

lemma realToCube_cubeToReal {v : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    realToCube (cubeToReal v) = v := by
  have hpos : 0 < 1 - v ^ 2 := one_sub_sq_pos_of_mem_Ioo hv
  have hne : 1 - v ^ 2 ≠ 0 := hpos.ne'
  have h1 : 1 + 4 * (v / (1 - v ^ 2)) ^ 2 = ((1 + v ^ 2) / (1 - v ^ 2)) ^ 2 := by
    field_simp [hne]; ring
  have hsqrt : Real.sqrt (1 + 4 * (v / (1 - v ^ 2)) ^ 2) = (1 + v ^ 2) / (1 - v ^ 2) := by
    rw [h1, Real.sqrt_sq (div_nonneg (by positivity) hpos.le)]
  rw [realToCube_def, cubeToReal_def, hsqrt]
  field_simp [hne]
  ring

lemma continuousOn_cubeToReal : ContinuousOn cubeToReal (Set.Ioo (-1 : ℝ) 1) := by
  intro v hv
  exact (continuousAt_id.div (continuousAt_const.sub (continuous_pow 2).continuousAt)
    (one_sub_sq_pos_of_mem_Ioo hv).ne').continuousWithinAt

lemma continuous_realToCube : Continuous realToCube := by
  refine (continuous_const.mul continuous_id).div
    (continuous_const.add (Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul (continuous_pow 2))))) fun t ↦ ?_
  have : 0 ≤ Real.sqrt (1 + 4 * t ^ 2) := Real.sqrt_nonneg _
  linarith

/-- Coordinatewise `cubeToReal` on `Fin n → ℝ`. -/
noncomputable def cubeToRealVec {n : ℕ} (v : Fin n → ℝ) : Fin n → ℝ := fun i ↦ cubeToReal (v i)

/-- Coordinatewise `realToCube` on `Fin n → ℝ`. -/
noncomputable def realToCubeVec {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ realToCube (x i)

lemma cubeToRealVec_def {n : ℕ} (v : Fin n → ℝ) : cubeToRealVec v = fun i ↦ cubeToReal (v i) := rfl

lemma realToCubeVec_def {n : ℕ} (x : Fin n → ℝ) : realToCubeVec x = fun i ↦ realToCube (x i) := rfl

@[simp, grind =] lemma cubeToRealVec_apply {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    cubeToRealVec v i = cubeToReal (v i) := rfl

@[simp, grind =] lemma realToCubeVec_apply {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    realToCubeVec x i = realToCube (x i) := rfl

lemma realToCubeVec_mem_openUnitCube {n : ℕ} (x : Fin n → ℝ) :
    realToCubeVec x ∈ wOpenCube n :=
  mem_wUnitCube_iff.mpr fun i ↦ realToCube_mem_Ioo (x i)

lemma cubeToRealVec_realToCubeVec {n : ℕ} (x : Fin n → ℝ) :
    cubeToRealVec (realToCubeVec x) = x :=
  funext fun i ↦ cubeToReal_realToCube (x i)

lemma realToCubeVec_cubeToRealVec {n : ℕ} {v : Fin n → ℝ} (hv : v ∈ wOpenCube n) :
    realToCubeVec (cubeToRealVec v) = v :=
  funext fun i ↦ realToCube_cubeToReal (mem_wUnitCube_iff.mp hv i)

lemma cubeToReal_eq_iff {v t : ℝ} (hv : v ∈ Set.Ioo (-1 : ℝ) 1) :
    cubeToReal v = t ↔ t * (1 - v ^ 2) = v := by
  rw [cubeToReal_def, div_eq_iff (one_sub_sq_pos_of_mem_Ioo hv).ne', eq_comm]

end Real
