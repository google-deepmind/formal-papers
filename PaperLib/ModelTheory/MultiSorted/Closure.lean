module

public import PaperLib.ModelTheory.MultiSorted.CompleteType
public import PaperLib.ModelTheory.MultiSorted.ElementaryMap
public import Mathlib.Order.Closure

/-!
# Multi-Sorted Definable and Algebraic Closure Operators

This module constructs the model-theoretic definable closure `FirstOrder.MSLanguage.dcl` and
algebraic closure `FirstOrder.MSLanguage.acl` on a multi-sorted structure `M` as
`ClosureOperator (∀ s, Set (M s))` instances, together with bundled substructures, finite
character, language monotonicity, and invariance along elementary embeddings and elementary
substructures.

## Main declarations

- `FirstOrder.MSLanguage.dcl`, `FirstOrder.MSLanguage.acl`: model-theoretic definable and algebraic
  closure operators on `∀ s, Set (M s)`.
- `FirstOrder.MSLanguage.dclSubstructure`, `FirstOrder.MSLanguage.aclSubstructure`: `dcl` and `acl`
  bundled as `L`-substructures of `M`.
- `FirstOrder.MSLanguage.mem_dcl_iff_exists_finite`,
  `FirstOrder.MSLanguage.mem_acl_iff_exists_finite`,
  `FirstOrder.MSLanguage.LHom.dcl_le`, `FirstOrder.MSLanguage.LHom.acl_le`,
  `FirstOrder.MSLanguage.ElementaryEmbedding.image_dcl`,
  `FirstOrder.MSLanguage.ElementaryEmbedding.image_acl`,
  `FirstOrder.MSLanguage.ElementarySubstructure.dcl_eq`,
  `FirstOrder.MSLanguage.ElementarySubstructure.acl_eq`: finite character, language monotonicity,
  and elementary invariance of `dcl` and `acl`.
-/

@[expose] public section

section FormulaCombinators

/- Explicit universe variables parameterize symbol, sort, carrier, and index universes. -/
universe u v w w₁ z₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w}

/-- Case analysis splitting `BVar (Δ₁ ++ Δ₂)` into `BVar.inlAppend` or `BVar.inrAppend`. -/
def BVar.splitAppend : ∀ {Δ₁ Δ₂ : List S} {r : S}, BVar (Δ₁ ++ Δ₂) r → BVar Δ₁ r ⊕ BVar Δ₂ r
  | [], _, _, u => Sum.inr u
  | _ :: _, _, _, .zero => Sum.inl .zero
  | _ :: _, _, _, .succ w => (splitAppend w).map .succ id

/-- Every bound variable in `Δ₁ ++ Δ₂` arises either via `BVar.inlAppend` or via `BVar.inrAppend`,
matching the two branches of `BVar.splitAppend`. -/
lemma BVar.splitAppend_cases {Δ₁ Δ₂ : List S} {r : S} (w : BVar (Δ₁ ++ Δ₂) r) :
    (∃ u : BVar Δ₁ r, w = BVar.inlAppend u ∧ BVar.splitAppend w = Sum.inl u) ∨
    (∃ v : BVar Δ₂ r, w = BVar.inrAppend Δ₁ v ∧ BVar.splitAppend w = Sum.inr v) := by
  induction Δ₁ with
  | nil => exact Or.inr ⟨w, rfl, rfl⟩
  | cons _ Δ₁ ih =>
    cases w with
    | zero => exact Or.inl ⟨.zero, rfl, rfl⟩
    | succ z =>
      rcases ih z with ⟨u, rfl, hz⟩ | ⟨v, rfl, hz⟩
      · exact Or.inl ⟨u.succ, rfl, by simp [BVar.splitAppend, hz]⟩
      · exact Or.inr ⟨v, rfl, by simp [BVar.splitAppend, hz]⟩

/-- Lists all `(r, u)` pairs in `BVar Δ`. -/
def BVar.sigmaList : ∀ (Δ : List S), List (Σ r, BVar Δ r)
  | [] => []
  | r₀ :: Δ => ⟨r₀, .zero⟩ :: (sigmaList Δ).map (fun ⟨r, u⟩ ↦ ⟨r, u.succ⟩)

/-- Every sort-indexed bound variable in `Δ` appears in `BVar.sigmaList Δ`. -/
@[simp] lemma BVar.mem_sigmaList : ∀ {Δ : List S} (p : Σ r, BVar Δ r), p ∈ BVar.sigmaList Δ
  | _ :: _, ⟨_, .zero⟩ => List.mem_cons_self
  | _ :: _, ⟨r, .succ u⟩ =>
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨r, u⟩, mem_sigmaList ⟨r, u⟩, rfl⟩)

/-- Canonical injection `Fin k → BVar (List.replicate k s) s`. -/
def finToBVarReplicate (s : S) : ∀ {k : ℕ}, Fin k → BVar (List.replicate k s) s
  | _ + 1, ⟨0, _⟩ => BVar.zero
  | _ + 1, ⟨i + 1, hi⟩ => BVar.succ (finToBVarReplicate s ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

/-- Evaluates a bound context `List.replicate k s` along `f : Fin k → α s`. -/
def bvarReplicateVal {α : S → Type*} {s : S} :
    ∀ {k : ℕ}, (Fin k → α s) → ∀ r, BVar (List.replicate k s) r → α r
  | 0, _, _, u => nomatch u
  | _ + 1, f, _, .zero => f 0
  | _ + 1, f, r, .succ w => bvarReplicateVal (fun i ↦ f i.succ) r w

/-- Evaluating `bvarReplicateVal f` at `finToBVarReplicate s j` recovers `f j`. -/
@[simp, grind =] lemma bvarReplicateVal_finToBVarReplicate {α : S → Type*} {s : S} :
    ∀ {k : ℕ} (f : Fin k → α s) (j : Fin k),
      bvarReplicateVal f s (finToBVarReplicate s j) = f j
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, f, ⟨i + 1, hi⟩ =>
    bvarReplicateVal_finToBVarReplicate (fun j ↦ f j.succ) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

variable {L : MSLanguage.{u, v, w} S} {M : S → Type w₁} [L.MSStructure M]

/-- Semantics of iterated universal quantification `MSBoundedFormula.alls Δ`. -/
@[simp] lemma MSBoundedFormula.realize_alls {α : S → Type z₁} {Γ : List S} :
    ∀ (Δ : List S) (φ : L.MSBoundedFormula α (Δ ++ Γ))
      (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
      (φ.alls Δ).Realize v xs ↔
        ∀ ys : (∀ s, BVar Δ s → M s),
          φ.Realize v (fun ⦃s⦄ u ↦ BVar.appendVals ys (fun _ w ↦ xs w) s u)
  | [], _, _, _ => ⟨fun h _ ↦ h, fun h ↦ h (fun _ u ↦ nomatch u)⟩
  | s₀ :: Δ, φ, v, xs => by
    change ((φ.all s₀).alls Δ).Realize v xs ↔ _
    simp only [realize_alls Δ (φ.all s₀) v xs, MSBoundedFormula.realize_all]
    refine ⟨fun h ys ↦ ?_, fun h ys' a ↦ ?_⟩
    · have h' := h (fun r w ↦ ys r w.succ) (ys s₀ .zero)
      exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) rfl
        (bvarVal_ext fun u ↦ by cases u <;> rfl)) h'
    · have h' := h (fun r w ↦ BVar.cons a (fun ⦃q⦄ z ↦ ys' q z) w)
      exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) rfl
        (bvarVal_ext fun u ↦ by cases u <;> rfl)) h'

/-- Semantics of iterated existential quantification `MSBoundedFormula.exs Δ`. -/
@[simp] lemma MSBoundedFormula.realize_exs {α : S → Type z₁} {Γ : List S} :
    ∀ (Δ : List S) (φ : L.MSBoundedFormula α (Δ ++ Γ))
      (v : ∀ s, α s → M s) (xs : ∀ ⦃s⦄, BVar Γ s → M s),
      (φ.exs Δ).Realize v xs ↔
        ∃ ys : (∀ s, BVar Δ s → M s),
          φ.Realize v (fun ⦃s⦄ u ↦ BVar.appendVals ys (fun _ w ↦ xs w) s u)
  | [], _, _, _ => ⟨fun h ↦ Exists.intro (fun _ u ↦ nomatch u) h, fun ⟨_, h⟩ ↦ h⟩
  | s₀ :: Δ, φ, v, xs => by
    change ((φ.ex s₀).exs Δ).Realize v xs ↔ _
    simp only [realize_exs Δ (φ.ex s₀) v xs, MSBoundedFormula.realize_ex]
    refine ⟨fun ⟨ys', a, h⟩ ↦ ⟨fun r w ↦ BVar.cons a (fun ⦃q⦄ z ↦ ys' q z) w, ?_⟩,
      fun ⟨ys, h⟩ ↦ ⟨fun r w ↦ ys r w.succ, ys s₀ .zero, ?_⟩⟩
    · exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) rfl
        (bvarVal_ext fun u ↦ by cases u <;> rfl)) h
    · exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize φ) rfl
        (bvarVal_ext fun u ↦ by cases u <;> rfl)) h

/-- Shifts `ψ₀ : L.MSBoundedFormula (BVar Δ) Γ` to context `Δ ++ Γ` with empty free variables. -/
def MSBoundedFormula.freeBVarToBound {Δ Γ : List S} (ψ₀ : L.MSBoundedFormula (BVar Δ) Γ) :
    L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ Γ) :=
  ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ Sum.inr (BVar.inlAppend u))
    (fun w ↦ Sum.inr (BVar.inrAppend Δ w))

/-- Definitional unfolding of `MSBoundedFormula.freeBVarToBound`. -/
lemma MSBoundedFormula.freeBVarToBound_def {Δ Γ : List S} (ψ₀ : L.MSBoundedFormula (BVar Δ) Γ) :
    ψ₀.freeBVarToBound = ψ₀.mapVars fun ⦃_⦄ x ↦ x.elim (fun u ↦ Sum.inr (BVar.inlAppend u))
      (fun w ↦ Sum.inr (BVar.inrAppend Δ w)) := rfl

/-- `ψ₀.freeBVarToBound` realized on `BVar.appendVals ys xs` agrees with `ψ₀.Realize ys xs`. -/
@[simp, grind =] lemma MSBoundedFormula.realize_freeBVarToBound {Δ Γ : List S}
    (ψ₀ : L.MSBoundedFormula (BVar Δ) Γ)
    (ys : ∀ r, BVar Δ r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    ψ₀.freeBVarToBound.Realize (fun _ ↦ Empty.elim)
        (fun ⦃s⦄ u ↦ BVar.appendVals ys (fun _ w ↦ xs w) s u) ↔
      ψ₀.Realize ys xs := by
  dsimp [MSBoundedFormula.freeBVarToBound]; rw [MSBoundedFormula.realize_mapVars]
  exact Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize ψ₀)
    (funext fun _ ↦ funext fun _ ↦ by simp) (bvarVal_ext fun _ ↦ by simp))

/-- Evaluates a `1`-variable formula `φ` in context `[r]` at `w : BVar Γ r`. -/
def placeAtBVar {Γ : List S} {r : S} (w : BVar Γ r)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [r]) : L.MSBoundedFormula (fun _ ↦ Empty) Γ :=
  φ.mapVars fun ⦃_⦄ x ↦ match x with
    | Sum.inl e => e.elim | Sum.inr .zero => Sum.inr w

/-- Definitional unfolding of `placeAtBVar`. -/
lemma placeAtBVar_def {Γ : List S} {r : S} (w : BVar Γ r)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [r]) :
    placeAtBVar w φ = φ.mapVars fun ⦃_⦄ x ↦ match x with
      | Sum.inl e => e.elim | Sum.inr .zero => Sum.inr w := rfl

/-- Realization of `placeAtBVar w φ` on `zs` agrees with realizing `φ` at `zs w`. -/
@[simp, grind =] lemma realize_placeAtBVar {Γ : List S} {r : S} (w : BVar Γ r)
    (φ : L.MSBoundedFormula (fun _ ↦ Empty) [r]) (zs : ∀ ⦃s⦄, BVar Γ s → M s) :
    (placeAtBVar w φ).Realize (fun _ ↦ Empty.elim) zs ↔
      φ.Realize (fun _ ↦ Empty.elim) (BVar.cons (zs w) BVar.elimNil) := by
  dsimp [placeAtBVar]; rw [MSBoundedFormula.realize_mapVars]
  exact Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize φ)
    (funext fun _ ↦ funext fun e ↦ e.elim)
    (bvarVal_ext fun u ↦ match u with | .zero => rfl))

/-- Conjoins `1`-variable formulas `χ u` in context `[r]` across `u : BVar Δ r` inside `Δ ++ Γ`. -/
def conjBVar (Δ : List S) {Γ : List S}
    (χ : ∀ ⦃r⦄, BVar Δ r → L.MSBoundedFormula (fun _ ↦ Empty) [r]) :
    L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ Γ) :=
  MSBoundedFormula.listInf ((BVar.sigmaList Δ).map fun ⟨_, u⟩ ↦
    placeAtBVar (BVar.inlAppend u) (χ u))

/-- Definitional unfolding of `conjBVar`. -/
lemma conjBVar_def (Δ : List S) {Γ : List S}
    (χ : ∀ ⦃r⦄, BVar Δ r → L.MSBoundedFormula (fun _ ↦ Empty) [r]) :
    conjBVar Δ (Γ := Γ) χ = MSBoundedFormula.listInf ((BVar.sigmaList Δ).map fun ⟨_, u⟩ ↦
      placeAtBVar (BVar.inlAppend u) (χ u)) := rfl

/-- Realization of `conjBVar Δ χ` holds iff each `χ u` holds at `ys r u`. -/
@[simp] lemma realize_conjBVar (Δ : List S) {Γ : List S}
    (χ : ∀ ⦃r⦄, BVar Δ r → L.MSBoundedFormula (fun _ ↦ Empty) [r])
    (ys : ∀ r, BVar Δ r → M r) (xs : ∀ ⦃r⦄, BVar Γ r → M r) :
    (conjBVar Δ χ).Realize (fun _ ↦ Empty.elim)
        (fun ⦃s⦄ u ↦ BVar.appendVals ys (fun _ w ↦ xs w) s u) ↔
      ∀ ⦃r⦄ (u : BVar Δ r),
        (χ u).Realize (fun _ ↦ Empty.elim) (BVar.cons (ys r u) BVar.elimNil) := by
  simp only [conjBVar, MSBoundedFormula.realize_listInf, List.mem_map]
  refine ⟨fun h r u ↦ ?_, fun h φ ⟨⟨r, u⟩, _, hφ⟩ ↦ ?_⟩
  · have hu := h _ ⟨⟨r, u⟩, BVar.mem_sigmaList ⟨r, u⟩, rfl⟩
    rwa [realize_placeAtBVar, BVar.appendVals_inlAppend] at hu
  · subst hφ; rw [realize_placeAtBVar, BVar.appendVals_inlAppend]; exact h u

/-- First-order Pigeonhole formula asserting `{y : M s | θ(ys, y)}` has size at most `m`. -/
def atMostCardFormula {Δ : List S} {s : S} (m : ℕ)
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ [s])) :
    L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ [s]) :=
  let Γm := List.replicate (m + 1) s
  let θj : Fin (m + 1) → L.MSBoundedFormula (fun _ ↦ Empty) (Γm ++ (Δ ++ [s])) := fun j ↦
    θ.mapVars fun ⦃_⦄ x ↦
      match x with
      | Sum.inl e => e.elim
      | Sum.inr w =>
        match BVar.splitAppend (Δ₁ := Δ) (Δ₂ := [s]) w with
        | Sum.inl u => Sum.inr (BVar.inrAppend Γm (BVar.inlAppend u))
        | Sum.inr .zero => Sum.inr (BVar.inlAppend (finToBVarReplicate s j))
  let pairs := ((List.finRange (m + 1)).product (List.finRange (m + 1))).filter
    (fun p ↦ decide (p.1 ≠ p.2))
  let eqPair : Fin (m + 1) × Fin (m + 1) →
      L.MSBoundedFormula (fun _ ↦ Empty) (Γm ++ (Δ ++ [s])) := fun p ↦
    .equal (.var (Sum.inr (BVar.inlAppend (finToBVarReplicate s p.1))))
      (.var (Sum.inr (BVar.inlAppend (finToBVarReplicate s p.2))))
  ((MSBoundedFormula.listInf ((List.finRange (m + 1)).map θj)).imp
    (MSBoundedFormula.listSup (pairs.map eqPair))).alls Γm

/-- Semantics of `atMostCardFormula m θ`: any `m + 1` witnesses of `θ(ys, -)` include a repeat. -/
@[grind =] lemma realize_atMostCardFormula {Δ : List S} {s : S} (m : ℕ)
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ [s]))
    (ys : ∀ r, BVar Δ r → M r) (x : M s) :
    (atMostCardFormula m θ).Realize (fun _ ↦ Empty.elim)
        (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons x BVar.elimNil w) r u) ↔
      ∀ zs : (∀ r, BVar (List.replicate (m + 1) s) r → M r),
        (∀ j : Fin (m + 1), θ.Realize (fun _ ↦ Empty.elim)
          (fun ⦃r⦄ u ↦ BVar.appendVals ys
            (fun _ w ↦ BVar.cons (zs s (finToBVarReplicate s j)) BVar.elimNil w) r u)) →
        ∃ j₁ j₂ : Fin (m + 1), j₁ ≠ j₂ ∧
          zs s (finToBVarReplicate s j₁) = zs s (finToBVarReplicate s j₂) := by
  dsimp [atMostCardFormula]; rw [MSBoundedFormula.realize_alls]
  refine forall_congr' fun zs ↦ ?_
  simp only [MSBoundedFormula.realize_imp, MSBoundedFormula.realize_listInf,
    MSBoundedFormula.realize_listSup, List.mem_map, List.mem_finRange, true_and,
    forall_exists_index, forall_apply_eq_imp_iff]
  refine imp_congr (forall_congr' fun j ↦ ?_) ⟨?_, ?_⟩
  · rw [MSBoundedFormula.realize_mapVars]
    refine Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize θ)
      (funext fun _ ↦ funext fun e ↦ e.elim) (bvarVal_ext fun w ↦ ?_))
    rcases BVar.splitAppend_cases w with ⟨u, rfl, hw⟩ | ⟨v, rfl, hw⟩
    · simp [hw]
    · cases v with | zero => simp [hw] | succ z => exact nomatch z
  · rintro ⟨_, ⟨⟨j₁, j₂⟩, hmem, rfl⟩, heq⟩
    simp only [List.mem_filter, decide_eq_true_eq] at hmem
    simp only [MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr,
      BVar.appendVals_inlAppend] at heq
    exact ⟨j₁, j₂, hmem.2, heq⟩
  · rintro ⟨j₁, j₂, hne, heq⟩
    refine ⟨_, ⟨(j₁, j₂), ?_, rfl⟩, ?_⟩
    · simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨List.mem_product.mpr ⟨List.mem_finRange j₁, List.mem_finRange j₂⟩, hne⟩
    · simp only [MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inr,
        BVar.appendVals_inlAppend]
      exact heq

/-- If `atMostCardFormula m θ` holds at `ys`, no injective family `Fin (m + 1) → M s` can satisfy
`θ(ys, -)`. -/
lemma realize_atMostCardFormula_imp_not_injective {Δ : List S} {s : S} (m : ℕ)
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ [s]))
    (ys : ∀ r, BVar Δ r → M r) (x : M s)
    (hat : (atMostCardFormula m θ).Realize (fun _ ↦ Empty.elim)
      (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons x BVar.elimNil w) r u))
    (f : Fin (m + 1) → M s)
    (hf : ∀ j, θ.Realize (fun _ ↦ Empty.elim)
      (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons (f j) BVar.elimNil w) r u)) :
    ¬ Function.Injective f := by
  rw [realize_atMostCardFormula] at hat
  obtain ⟨j₁, j₂, hne, heq⟩ := hat (bvarReplicateVal f) fun j ↦ by
    simpa only [bvarReplicateVal_finToBVarReplicate] using hf j
  rw [bvarReplicateVal_finToBVarReplicate, bvarReplicateVal_finToBVarReplicate] at heq
  exact fun hinj ↦ hne (hinj heq)

/-- If every witness of `θ(ys, -)` lies in a finite set `F : Finset (M s)`, then
`atMostCardFormula F.card θ` holds at `ys`. -/
lemma realize_atMostCardFormula_of_finset {Δ : List S} {s : S}
    (θ : L.MSBoundedFormula (fun _ ↦ Empty) (Δ ++ [s]))
    (ys : ∀ r, BVar Δ r → M r) (x : M s) (F : Finset (M s))
    (hF : ∀ y : M s, θ.Realize (fun _ ↦ Empty.elim)
      (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons y BVar.elimNil w) r u) → y ∈ F) :
    (atMostCardFormula F.card θ).Realize (fun _ ↦ Empty.elim)
      (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons x BVar.elimNil w) r u) := by
  rw [realize_atMostCardFormula]; intro zs hall
  let g : Fin (F.card + 1) → ↥F := fun j ↦ ⟨zs s (finToBVarReplicate s j), hF _ (hall j)⟩
  have hnotinj : ¬ Function.Injective g := fun hinj ↦ by
    have hcard := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hcard; omega
  simp only [Function.Injective, not_forall] at hnotinj
  obtain ⟨j₁, j₂, hge, hne⟩ := hnotinj
  exact ⟨j₁, j₂, hne, Subtype.ext_iff.mp hge⟩

end FirstOrder.MSLanguage

end FormulaCombinators

section ClosureOperators

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v u' v' w w₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} (L : MSLanguage.{u, v, w} S) (M : S → Type w₁) [L.MSStructure M]

/-- Model-theoretic definable closure `L.dcl M : ClosureOperator (∀ s, Set (M s))`: `x : M s` lies
in `L.dcl M A s` iff `{x}` is `A`-definable in `M`. -/
def dcl : ClosureOperator (∀ s, Set (M s)) where
  toFun A s := { x : M s | L.MSDefinable₁ A s {x} }
  monotone' _ _ hAB _ _ hx := hx.mono hAB
  le_closure' _ _ _ hx := MSDefinable₁.singleton_of_mem hx
  idempotent' A := by
    funext s; refine Set.Subset.antisymm (fun b hb ↦ ?_) fun _ hx ↦ MSDefinable₁.singleton_of_mem hx
    obtain ⟨Δ, c, hc, ψ₀, hX⟩ := msDefinable₁_iff_exists_bvar_tuple.mp hb
    choose χ hχ using fun r (u : BVar Δ r) ↦ (hc u : L.MSDefinable₁ A r {c u})
    let ψA := (L.lhomWithConstants (fun q ↦ ↥(A q))).onBoundedFormula ψ₀
    let Φ := (conjBVar Δ (fun ⦃r⦄ u ↦ χ r u) ⊓ ψA.freeBVarToBound).exs Δ
    refine ⟨Φ, Set.ext fun x ↦ ?_⟩
    rw [Set.ext_iff.mp hX x]; symm
    rw [Set.mem_ofPred, Set.mem_ofPred, MSBoundedFormula.realize_exs]
    simp only [MSBoundedFormula.realize_inf, realize_conjBVar,
      MSBoundedFormula.realize_freeBVarToBound]
    have hψA : ∀ ys : (∀ r, BVar Δ r → M r),
        ψA.Realize ys (BVar.cons x BVar.elimNil) ↔ ψ₀.Realize ys (BVar.cons x BVar.elimNil) :=
      fun ys ↦ (L.lhomWithConstants (fun q ↦ ↥(A q))).realize_onBoundedFormula ψ₀
        ys (BVar.cons x BVar.elimNil)
    refine ⟨fun ⟨ys, hys, hψ⟩ ↦ ?_,
      fun hψ ↦ ⟨fun r u ↦ c u, fun r u ↦ (Set.ext_iff.mp (hχ r u) (c u)).mp rfl, (hψA _).mpr hψ⟩⟩
    have heq : ys = fun r u ↦ c u := funext fun r ↦ funext fun u ↦
      Set.mem_singleton_iff.mp ((Set.ext_iff.mp (hχ r u) (ys r u)).mpr (hys u))
    subst heq; exact (hψA _).mp hψ

/-- Model-theoretic algebraic closure `L.acl M : ClosureOperator (∀ s, Set (M s))`: `x : M s` lies
in `L.acl M A s` iff `x` belongs to a finite `A`-definable subset of `M s`. -/
def acl : ClosureOperator (∀ s, Set (M s)) where
  toFun A s := { x : M s | ∃ X : Set (M s), X.Finite ∧ L.MSDefinable₁ A s X ∧ x ∈ X }
  monotone' _ _ hAB _ _ := fun ⟨X, hfin, hdef, hx⟩ ↦ ⟨X, hfin, hdef.mono hAB, hx⟩
  le_closure' _ _ x hx := ⟨{x}, Set.finite_singleton x, MSDefinable₁.singleton_of_mem hx, rfl⟩
  idempotent' A := by
    classical
    funext s; refine Set.Subset.antisymm ?_
      fun x hx ↦ ⟨{x}, Set.finite_singleton x, MSDefinable₁.singleton_of_mem hx, rfl⟩
    rintro b ⟨X, hXfin, hXdef, hbX⟩
    obtain ⟨Δ, c, hc, ψ₀, hXeq⟩ := msDefinable₁_iff_exists_bvar_tuple.mp hXdef
    have hY : ∀ r (u : BVar Δ r),
        ∃ (Y : Set (M r)) (χ : L[[fun q ↦ ↥(A q)]].MSBoundedFormula (fun _ ↦ Empty) [r]),
          Y.Finite ∧ c u ∈ Y ∧
            Y = { z : M r | χ.Realize (fun _ ↦ Empty.elim) (BVar.cons z BVar.elimNil) } :=
      fun _ u ↦ let ⟨Y, hYf, ⟨χ, hχ⟩, hcu⟩ := hc u; ⟨Y, χ, hYf, hcu, hχ⟩
    choose Y χ hYfin hcY hYeq using hY
    let F := hXfin.toFinset
    let ψA := (L.lhomWithConstants (fun q ↦ ↥(A q))).onBoundedFormula ψ₀
    let θ := ψA.freeBVarToBound
    let Φ := (conjBVar Δ (fun ⦃r⦄ u ↦ χ r u) ⊓ θ ⊓ atMostCardFormula F.card θ).exs Δ
    let W : Set (M s) := { x : M s | Φ.Realize (fun _ ↦ Empty.elim) (BVar.cons x BVar.elimNil) }
    have hθ : ∀ (ys : ∀ r, BVar Δ r → M r) (y : M s),
        θ.Realize (fun _ ↦ Empty.elim)
          (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons y BVar.elimNil w) r u) ↔
          ψ₀.Realize ys (BVar.cons y BVar.elimNil) := fun ys y ↦
      (MSBoundedFormula.realize_freeBVarToBound ψA ys (BVar.cons y BVar.elimNil)).trans
        ((L.lhomWithConstants (fun q ↦ ↥(A q))).realize_onBoundedFormula ψ₀
          ys (BVar.cons y BVar.elimNil))
    have hbW : b ∈ W := by
      rw [Set.mem_ofPred, MSBoundedFormula.realize_exs]
      simp only [MSBoundedFormula.realize_inf, realize_conjBVar]
      refine ⟨fun r u ↦ c u, ⟨⟨fun r u ↦ (Set.ext_iff.mp (hYeq r u) (c u)).mp (hcY r u),
        (hθ _ b).mpr ((Set.ext_iff.mp hXeq b).mp hbX)⟩,
        realize_atMostCardFormula_of_finset θ (fun r u ↦ c u) b F fun y hy ↦
          hXfin.mem_toFinset.mpr ((Set.ext_iff.mp hXeq y).mpr ((hθ _ y).mp hy))⟩⟩
    have hWfin : W.Finite := by
      let Idx := ∀ p : (Σ r, BVar Δ r), ↥(Y p.1 p.2)
      have : ∀ p : (Σ r, BVar Δ r), Finite ↥(Y p.1 p.2) := fun p ↦ (hYfin p.1 p.2).to_subtype
      have : Finite Idx := Pi.finite
      let fiber : Idx → Set (M s) := fun idx ↦
        let ys : ∀ r, BVar Δ r → M r := fun r u ↦ (idx ⟨r, u⟩).val
        { x : M s | θ.Realize (fun _ ↦ Empty.elim)
            (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons x BVar.elimNil w) r u) ∧
          (atMostCardFormula F.card θ).Realize (fun _ ↦ Empty.elim)
            (fun ⦃r⦄ u ↦ BVar.appendVals ys (fun _ w ↦ BVar.cons x BVar.elimNil w) r u) }
      have hfib : ∀ idx : Idx, (fiber idx).Finite := fun idx ↦ by
        by_cases hne : (fiber idx).Nonempty
        · obtain ⟨x₀, _, hat₀⟩ := hne
          by_contra hinf
          have : Infinite ↥(fiber idx) := Set.infinite_coe_iff.mpr hinf
          let emb := Infinite.natEmbedding ↥(fiber idx)
          exact realize_atMostCardFormula_imp_not_injective F.card θ
            (fun r u ↦ (idx ⟨r, u⟩).val) x₀ hat₀ (fun j ↦ (emb j.val).val) (fun j ↦
                (emb j.val).property.1)
            (fun _ _ heq ↦ Fin.ext (emb.injective (Subtype.ext heq)))
        · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty
      refine (Set.finite_iUnion hfib).subset fun x hx ↦ ?_
      rw [Set.mem_ofPred, MSBoundedFormula.realize_exs] at hx
      simp only [MSBoundedFormula.realize_inf, realize_conjBVar] at hx
      obtain ⟨ys, ⟨⟨hysY, hθx⟩, hatx⟩⟩ := hx
      exact Set.mem_iUnion.mpr ⟨fun ⟨r, u⟩ ↦ ⟨ys r u, (Set.ext_iff.mp (hYeq r u) (ys r u)).mpr
        (hysY u)⟩, hθx, hatx⟩
    exact ⟨W, hWfin, ⟨Φ, rfl⟩, hbW⟩

variable {L M}

/-- Membership in `L.dcl M A s` is equivalent to single-sort `A`-definability of `{x}`. -/
@[simp, grind =] theorem mem_dcl_iff {A : ∀ s, Set (M s)} {s : S} {x : M s} :
    x ∈ L.dcl M A s ↔ L.MSDefinable₁ A s {x} := Iff.rfl

/-- Set-builder description of `L.dcl M A s`. -/
lemma dcl_apply (A : ∀ s, Set (M s)) (s : S) :
    L.dcl M A s = { x : M s | L.MSDefinable₁ A s {x} } := rfl

/-- Membership in `L.acl M A s` is equivalent to belonging to a finite `A`-definable set. -/
@[grind =] theorem mem_acl_iff {A : ∀ s, Set (M s)} {s : S} {x : M s} :
    x ∈ L.acl M A s ↔ ∃ X : Set (M s), X.Finite ∧ L.MSDefinable₁ A s X ∧ x ∈ X := Iff.rfl

/-- Set-builder description of `L.acl M A s`. -/
lemma acl_apply (A : ∀ s, Set (M s)) (s : S) :
    L.acl M A s = { x : M s | ∃ X : Set (M s), X.Finite ∧ L.MSDefinable₁ A s X ∧ x ∈ X } := rfl

/-- Extensivity of definable closure: `A ≤ L.dcl M A`. -/
lemma le_dcl (A : ∀ s, Set (M s)) : A ≤ L.dcl M A := (L.dcl M).le_closure A

/-- Monotonicity of definable closure with respect to parameter sets. -/
lemma dcl_mono {A B : ∀ s, Set (M s)} (h : A ≤ B) : L.dcl M A ≤ L.dcl M B := (L.dcl M).monotone h

/-- Idempotence of definable closure. -/
lemma dcl_idem (A : ∀ s, Set (M s)) : L.dcl M (L.dcl M A) = L.dcl M A := (L.dcl M).idempotent A

/-- Definable closure is contained in algebraic closure in every sort. -/
theorem dcl_le_acl (A : ∀ s, Set (M s)) : L.dcl M A ≤ L.acl M A :=
  fun _ x hx ↦ ⟨{x}, Set.finite_singleton x, hx, rfl⟩

/-- Extensivity of algebraic closure: `A ≤ L.acl M A`. -/
lemma le_acl (A : ∀ s, Set (M s)) : A ≤ L.acl M A := (L.acl M).le_closure A

/-- Monotonicity of algebraic closure with respect to parameter sets. -/
lemma acl_mono {A B : ∀ s, Set (M s)} (h : A ≤ B) : L.acl M A ≤ L.acl M B := (L.acl M).monotone h

/-- Idempotence of algebraic closure. -/
lemma acl_idem (A : ∀ s, Set (M s)) : L.acl M (L.acl M A) = L.acl M A := (L.acl M).idempotent A

/-- Taking definable closure after algebraic closure yields algebraic closure. -/
@[simp] lemma dcl_acl (A : ∀ s, Set (M s)) : L.dcl M (L.acl M A) = L.acl M A :=
  le_antisymm ((dcl_le_acl (L.acl M A)).trans_eq (acl_idem A)) (le_dcl (L.acl M A))

/-- Taking algebraic closure after definable closure yields algebraic closure. -/
@[simp] lemma acl_dcl (A : ∀ s, Set (M s)) : L.acl M (L.dcl M A) = L.acl M A :=
  le_antisymm ((acl_mono (dcl_le_acl A)).trans_eq (acl_idem A)) (acl_mono (le_dcl A))

variable (L M) in
/-- `L.dcl M A` bundled as an `L`-substructure of `M`. -/
def dclSubstructure (A : ∀ s, Set (M s)) : L.Substructure M where
  carrier := L.dcl M A
  fun_mem {n σ s} f x hx := by
    let B : ∀ r, Set (M r) := fun r ↦ { m | ∃ (i : Fin n) (h : σ i = r), h ▸ x i = m }
    have hBdcl : B ≤ L.dcl M A := by rintro _ _ ⟨i, rfl, rfl⟩; exact hx i
    have hmemB : MSStructure.funMap f x ∈ L.dcl M B s := by
      refine ⟨.equal (.var (Sum.inr .zero))
        (.func (Sum.inl f) (fun i ↦ conTerm (⟨x i, i, rfl, rfl⟩ : ↥(B (σ i))))),
        Set.ext fun y ↦ ?_⟩
      change y = MSStructure.funMap f (fun i ↦ x i) ↔ y ∈ ({MSStructure.funMap f x} : Set (M s))
      exact Set.mem_singleton_iff.symm
    exact dcl_idem (L := L) A ▸ dcl_mono (L := L) hBdcl s hmemB

/-- The underlying carrier of `L.dclSubstructure M A` is `L.dcl M A`. -/
@[simp, grind =] lemma dclSubstructure_carrier (A : ∀ s, Set (M s)) :
    (L.dclSubstructure M A).carrier = L.dcl M A := rfl

variable (L M) in
/-- `L.acl M A` bundled as an `L`-substructure of `M`. -/
def aclSubstructure (A : ∀ s, Set (M s)) : L.Substructure M where
  carrier := L.acl M A
  fun_mem f x hx := by
    have h := (L.dclSubstructure M (L.acl M A)).fun_mem f x fun i ↦ le_dcl (L.acl M A) _ (hx i)
    rwa [dclSubstructure_carrier, dcl_acl] at h

/-- The underlying carrier of `L.aclSubstructure M A` is `L.acl M A`. -/
@[simp, grind =] lemma aclSubstructure_carrier (A : ∀ s, Set (M s)) :
    (L.aclSubstructure M A).carrier = L.acl M A := rfl

/-- Substructure closure is contained in definable closure. -/
theorem substructure_closure_le_dcl (A : ∀ s, Set (M s)) :
    (Substructure.closure L A).carrier ≤ L.dcl M A :=
  (Substructure.closure_le (A := dclSubstructure L M A)).mpr (le_dcl A)

/-- Finite character of `dcl`: `x ∈ L.dcl M A s` iff `x ∈ L.dcl M B s` for a finite `B ≤ A`. -/
theorem mem_dcl_iff_exists_finite {A : ∀ s, Set (M s)} {s : S} {x : M s} :
    x ∈ L.dcl M A s ↔ ∃ B ≤ A, Finite (Σ r, ↥(B r)) ∧ x ∈ L.dcl M B s :=
  msDefinable₁_iff_finitely_msDefinable₁

/-- Finite character of `acl`: `x ∈ L.acl M A s` iff `x ∈ L.acl M B s` for a finite `B ≤ A`. -/
theorem mem_acl_iff_exists_finite {A : ∀ s, Set (M s)} {s : S} {x : M s} :
    x ∈ L.acl M A s ↔ ∃ B ≤ A, Finite (Σ r, ↥(B r)) ∧ x ∈ L.acl M B s := by
  refine ⟨fun ⟨X, hfin, hdef, hx⟩ ↦ ?_, fun ⟨B, hBA, _, hB⟩ ↦ acl_mono hBA s hB⟩
  obtain ⟨B, hBA, hBfin, hBdef⟩ := msDefinable₁_iff_finitely_msDefinable₁.mp hdef
  exact ⟨B, hBA, hBfin, X, hfin, hBdef, hx⟩

/-- Monotonicity of `dcl` under language expansions. -/
theorem LHom.dcl_le {L' : MSLanguage.{u', v', w} S} [MSStructure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] (A : ∀ s, Set (M s)) : L.dcl M A ≤ L'.dcl M A :=
  fun _ _ hx ↦ ϕ.msDefinable₁_of_isExpansionOn hx

/-- Monotonicity of `acl` under language expansions. -/
theorem LHom.acl_le {L' : MSLanguage.{u', v', w} S} [MSStructure L' M]
    (ϕ : L →ᴸ L') [ϕ.IsExpansionOn M] (A : ∀ s, Set (M s)) : L.acl M A ≤ L'.acl M A :=
  fun _ _ ⟨X, hfin, hdef, hx⟩ ↦ ⟨X, hfin, ϕ.msDefinable₁_of_isExpansionOn hdef, hx⟩

end FirstOrder.MSLanguage

end ClosureOperators

section ElementaryInvariance

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁ w₂

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

variable {S : Type w} {L : MSLanguage.{u, v, w} S}

private def uniqueRealizeFormula {Δ : List S} {s : S} (ψ₀ : L.MSBoundedFormula (BVar Δ) [s]) :
    L.MSBoundedFormula (fun r ↦ BVar Δ r ⊕ BVar [s] r) [] :=
  .all s <| (ψ₀.mapVars fun ⦃_⦄ z ↦
      match z with
      | Sum.inl u => Sum.inl (Sum.inl u) | Sum.inr .zero => Sum.inr BVar.zero).iff
    (.equal (.var (Sum.inr BVar.zero)) (.var (Sum.inl (Sum.inr BVar.zero))))

private lemma realize_uniqueRealizeFormula {M₀ : S → Type*} [L.MSStructure M₀] {Δ : List S} {s : S}
    (ψ₀ : L.MSBoundedFormula (BVar Δ) [s]) (c : ∀ ⦃r⦄, BVar Δ r → M₀ r) (x : M₀ s) :
    (uniqueRealizeFormula ψ₀).Realize
      (fun _ z ↦ z.elim (fun u ↦ c u) fun w ↦ BVar.cons x BVar.elimNil w) BVar.elimNil ↔
      {x} = { y : M₀ s | ψ₀.Realize (fun _ u ↦ c u) (BVar.cons y BVar.elimNil) } := by
  dsimp [uniqueRealizeFormula]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_iff,
    MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_equal, MSTerm.realize_var,
    Sum.elim_inl, Sum.elim_inr, BVar.cons_zero, Set.ext_iff, Set.mem_singleton_iff]
  refine forall_congr' fun y ↦ ?_
  change _ ↔ (y = x ↔ ψ₀.Realize (fun _ u ↦ c u) (BVar.cons y BVar.elimNil))
  refine (iff_congr (Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize ψ₀) rfl ?_)) Iff.rfl).trans
    Iff.comm
  exact bvarVal_ext fun u ↦ match u with | .zero => rfl

private def finiteCoverFormula {α₀ : Type w₁} {Δ : List S} {s : S} (l : List α₀)
    (ψ₀ : L.MSBoundedFormula (BVar Δ) [s]) :
    L.MSBoundedFormula (fun r ↦ BVar Δ r ⊕ { _p : α₀ // r = s }) [] :=
  .all s <| (ψ₀.mapVars fun ⦃_⦄ z ↦
      match z with | Sum.inl u => Sum.inl (Sum.inl u) | Sum.inr .zero => Sum.inr BVar.zero).imp
    (MSBoundedFormula.listSup (l.map fun a ↦
      MSBoundedFormula.equal (.var (Sum.inr BVar.zero))
        (.var (Sum.inl (Sum.inr ⟨a, rfl⟩)))))

private lemma realize_finiteCoverFormula_iff {α₀ : Type w₁} {M₀ : S → Type*} [L.MSStructure M₀]
    {Δ : List S} {s : S} (l : List α₀) (ψ₀ : L.MSBoundedFormula (BVar Δ) [s])
    (c : ∀ r, BVar Δ r → M₀ r) (h : α₀ → M₀ s) :
    (finiteCoverFormula l ψ₀).Realize
      (fun r z ↦ z.elim (c r) (fun ⟨a, hr⟩ ↦ hr ▸ h a)) BVar.elimNil ↔
      ∀ y : M₀ s, ψ₀.Realize c (BVar.cons y BVar.elimNil) →
        ∃ a ∈ l, y = h a := by
  dsimp [finiteCoverFormula]
  simp only [MSBoundedFormula.realize_all, MSBoundedFormula.realize_imp,
    MSBoundedFormula.realize_mapVars, MSBoundedFormula.realize_listSup, List.mem_map,
    exists_exists_and_eq_and, MSBoundedFormula.realize_equal, MSTerm.realize_var, Sum.elim_inl,
    Sum.elim_inr, BVar.cons_zero]
  exact forall_congr' fun _ ↦ imp_congr_left (Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize ψ₀)
    rfl (bvarVal_ext fun u ↦ match u with | .zero => rfl)))

variable {M : S → Type w₁} [L.MSStructure M] {N : S → Type w₂} [L.MSStructure N]

private lemma ElementaryEmbedding.forall_realize_mem_image_of_finite (f : M ↪ₑ[L] N)
    {Δ : List S} {s : S} (ψ₀ : L.MSBoundedFormula (BVar Δ) [s]) (c : ∀ r, BVar Δ r → M r)
    {X : Set (M s)} (hXfin : X.Finite)
    (hX : ∀ y : M s, ψ₀.Realize c (BVar.cons y BVar.elimNil) → y ∈ X) :
    ∀ b : N s, ψ₀.Realize (fun r u ↦ f r (c r u)) (BVar.cons b BVar.elimNil) →
      b ∈ f s '' X := by
  classical
  let l := hXfin.toFinset.toList
  have hcovM : (finiteCoverFormula l ψ₀).Realize
      (fun r z ↦ z.elim (c r) (fun ⟨a, hr⟩ ↦ hr ▸ a)) BVar.elimNil :=
    (realize_finiteCoverFormula_iff l ψ₀ c id).mpr fun y hy ↦
      ⟨y, Finset.mem_toList.mpr (hXfin.mem_toFinset.mpr (hX y hy)), rfl⟩
  have hcovN : (finiteCoverFormula l ψ₀).Realize
      (fun r z ↦ z.elim (fun u ↦ f r (c r u)) (fun ⟨a, hr⟩ ↦ hr ▸ f s a)) BVar.elimNil :=
    Eq.mp (congrArg₂ (MSBoundedFormula.Realize (finiteCoverFormula l ψ₀))
      (funext fun _ ↦ funext fun z ↦ by
        cases z with | inl _ => rfl | inr p => cases p.property; rfl)
      (bvarVal_ext fun q ↦ nomatch q))
      ((f.map_boundedFormula (finiteCoverFormula l ψ₀) _ BVar.elimNil).mpr hcovM)
  intro b hb
  obtain ⟨a, hal, rfl⟩ :=
    (realize_finiteCoverFormula_iff l ψ₀ (fun r u ↦ f r (c r u)) (f s)).mp hcovN b hb
  exact ⟨a, hXfin.mem_toFinset.mp (Finset.mem_toList.mp hal), rfl⟩

/-- Elementary embeddings preserve and reflect membership in `dcl`. -/
theorem ElementaryEmbedding.mem_dcl_iff (f : M ↪ₑ[L] N) (A : ∀ s, Set (M s)) {s : S} (x : M s) :
    f s x ∈ L.dcl N (fun r ↦ f r '' A r) s ↔ x ∈ L.dcl M A s := by
  simp only [MSLanguage.mem_dcl_iff, msDefinable₁_iff_exists_bvar_tuple]
  refine ⟨fun ⟨Δ, d, hd, ψ₀, hN⟩ ↦ ?_, fun ⟨Δ, c, hc, ψ₀, hM⟩ ↦ ?_⟩
  · choose c hcA hfc using fun r (u : BVar Δ r) ↦ hd u
    have hrealN : (uniqueRealizeFormula ψ₀).Realize
        (fun r z ↦ z.elim (fun u ↦ f r (c r u))
          fun w ↦ BVar.cons (f s x) BVar.elimNil w) BVar.elimNil := by
      rw [realize_uniqueRealizeFormula, hN]
      exact Set.ext fun _ ↦ Eq.to_iff (congrArg₂ (MSBoundedFormula.Realize ψ₀)
        (funext fun r ↦ funext fun u ↦ (hfc r u).symm) rfl)
    have hrealM : (uniqueRealizeFormula ψ₀).Realize
        (fun r z ↦ z.elim (fun u ↦ c r u)
          fun w ↦ BVar.cons x BVar.elimNil w) BVar.elimNil := by
      refine (f.map_boundedFormula (uniqueRealizeFormula ψ₀) _ BVar.elimNil).mp ?_
      exact Eq.mp (congrArg₂ (MSBoundedFormula.Realize (uniqueRealizeFormula ψ₀))
        (funext fun _ ↦ funext fun z ↦ by cases z with
          | inl _ => rfl | inr w => cases w with | zero => rfl | succ q => exact nomatch q)
        (bvarVal_ext fun q ↦ nomatch q)) hrealN
    exact ⟨Δ, fun ⦃r⦄ u ↦ c r u, fun ⦃r⦄ u ↦ hcA r u, ψ₀,
      (realize_uniqueRealizeFormula ψ₀ _ x).mp hrealM⟩
  · have hrealN := (f.map_boundedFormula (uniqueRealizeFormula ψ₀)
      (fun r z ↦ z.elim (fun u ↦ c u) fun w ↦ BVar.cons x BVar.elimNil w) BVar.elimNil).mpr
      ((realize_uniqueRealizeFormula ψ₀ c x).mpr hM)
    have hrealN' : (uniqueRealizeFormula ψ₀).Realize
        (fun r z ↦ z.elim (fun u ↦ f r (c u))
          fun w ↦ BVar.cons (f s x) BVar.elimNil w) BVar.elimNil :=
      Eq.mp (congrArg₂ (MSBoundedFormula.Realize (uniqueRealizeFormula ψ₀))
        (funext fun _ ↦ funext fun z ↦ by cases z with
          | inl _ => rfl | inr w => cases w with | zero => rfl | succ q => exact nomatch q)
        (bvarVal_ext fun q ↦ nomatch q)) hrealN
    exact ⟨Δ, fun ⦃r⦄ u ↦ f r (c u), fun ⦃r⦄ u ↦ ⟨c u, hc u, rfl⟩, ψ₀,
      (realize_uniqueRealizeFormula ψ₀ _ (f s x)).mp hrealN'⟩

/-- Elementary embeddings commute with `dcl`: `f s '' (L.dcl M A s) = L.dcl N (f '' A) s`. -/
theorem ElementaryEmbedding.image_dcl (f : M ↪ₑ[L] N) (A : ∀ s, Set (M s)) (s : S) :
    f s '' (L.dcl M A s) = L.dcl N (fun r ↦ f r '' A r) s := by
  ext b
  refine ⟨fun ⟨x, hx, hfx⟩ ↦ hfx ▸ (f.mem_dcl_iff A x).mpr hx, fun hb ↦ ?_⟩
  rw [MSLanguage.mem_dcl_iff, msDefinable₁_iff_exists_bvar_tuple] at hb
  obtain ⟨Δ, d, hd, ψ₀, hN⟩ := hb
  choose c _ hfc using fun r (u : BVar Δ r) ↦ hd u
  have hexN : (ψ₀.ex s).Realize (fun r u ↦ f r (c r u)) BVar.elimNil := by
    rw [MSBoundedFormula.realize_ex]
    exact ⟨b, Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀)
      (funext fun r ↦ funext fun u ↦ (hfc r u).symm) rfl) ((Set.ext_iff.mp hN b).mp rfl)⟩
  have hexM : (ψ₀.ex s).Realize (fun r u ↦ c r u) BVar.elimNil :=
    (f.map_boundedFormula (ψ₀.ex s) (fun r u ↦ c r u) BVar.elimNil).mp
      (Eq.mp (congrArg₂ (MSBoundedFormula.Realize (ψ₀.ex s)) rfl
        (bvarVal_ext fun q ↦ nomatch q)) hexN)
  rw [MSBoundedFormula.realize_ex] at hexM
  obtain ⟨x, hx⟩ := hexM
  have hfx : f s x = b := by
    have hxN := (f.map_boundedFormula ψ₀ (fun r u ↦ c r u) (BVar.cons x BVar.elimNil)).mpr hx
    exact Set.mem_singleton_iff.mp ((Set.ext_iff.mp hN (f s x)).mpr
      (Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀) (funext fun r ↦ funext fun u ↦ hfc r u)
        (bvar_map_cons (fun r ↦ f r) x)) hxN))
  subst hfx
  exact ⟨x, (f.mem_dcl_iff A x).mp (by
    rw [MSLanguage.mem_dcl_iff, msDefinable₁_iff_exists_bvar_tuple]
    exact ⟨Δ, d, hd, ψ₀, hN⟩), rfl⟩

/-- Elementary embeddings commute with `acl`: `f s '' (L.acl M A s) = L.acl N (f '' A) s`. -/
theorem ElementaryEmbedding.image_acl (f : M ↪ₑ[L] N) (A : ∀ s, Set (M s)) (s : S) :
    f s '' (L.acl M A s) = L.acl N (fun r ↦ f r '' A r) s := by
  ext b
  refine ⟨fun ⟨x, ⟨X, hXfin, hXdef, hxX⟩, hfx⟩ ↦ ?_, fun ⟨XN, hXNfin, hXNdef, hbXN⟩ ↦ ?_⟩
  · subst hfx
    obtain ⟨Δ, c, hc, ψ₀, hXeq⟩ := msDefinable₁_iff_exists_bvar_tuple.mp hXdef
    let XN : Set (N s) :=
      { y : N s | ψ₀.Realize (fun r u ↦ f r (c u)) (BVar.cons y BVar.elimNil) }
    have hXNsub : XN ⊆ f s '' X :=
      f.forall_realize_mem_image_of_finite ψ₀ (fun r u ↦ c u) hXfin
        fun y hy ↦ (Set.ext_iff.mp hXeq y).mpr hy
    have hfxXN : f s x ∈ XN :=
      Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀) rfl (bvar_map_cons (fun r ↦ f r) x))
        ((f.map_boundedFormula ψ₀ (fun r u ↦ c u) (BVar.cons x BVar.elimNil)).mpr
          ((Set.ext_iff.mp hXeq x).mp hxX))
    exact ⟨XN, (hXfin.image (f s)).subset hXNsub, msDefinable₁_iff_exists_bvar_tuple.mpr
      ⟨Δ, fun ⦃r⦄ u ↦ f r (c u), fun ⦃r⦄ u ↦ ⟨c u, hc u, rfl⟩, ψ₀, rfl⟩, hfxXN⟩
  · obtain ⟨Δ, d, hd, ψ₀, hXNeq⟩ := msDefinable₁_iff_exists_bvar_tuple.mp hXNdef
    choose c hcA hfc using fun r (u : BVar Δ r) ↦ hd u
    let XM : Set (M s) := { y : M s | ψ₀.Realize (fun r u ↦ c r u) (BVar.cons y BVar.elimNil) }
    have hXMfin : XM.Finite := (hXNfin.preimage (f.injective s).injOn).subset fun y hy ↦
      (Set.ext_iff.mp hXNeq (f s y)).mpr (Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀)
        (funext fun r ↦ funext fun u ↦ hfc r u) (bvar_map_cons (fun r ↦ f r) y))
        ((f.map_boundedFormula ψ₀ (fun r u ↦ c r u) (BVar.cons y BVar.elimNil)).mpr hy))
    have hbψ : ψ₀.Realize (fun r u ↦ f r (c r u)) (BVar.cons b BVar.elimNil) :=
      Eq.mp (congrArg₂ (MSBoundedFormula.Realize ψ₀)
        (funext fun r ↦ funext fun u ↦ (hfc r u).symm) rfl) ((Set.ext_iff.mp hXNeq b).mp hbXN)
    obtain ⟨a, haXM, hfa⟩ :=
      f.forall_realize_mem_image_of_finite ψ₀ (fun r u ↦ c r u) hXMfin (fun _ hy ↦ hy) b hbψ
    exact ⟨a, ⟨XM, hXMfin, msDefinable₁_iff_exists_bvar_tuple.mpr
      ⟨Δ, fun ⦃r⦄ u ↦ c r u, fun ⦃r⦄ u ↦ hcA r u, ψ₀, rfl⟩, haXM⟩, hfa⟩

/-- Every elementary substructure `E` of `M` is `acl`-closed (`L.acl M E.carrier = E.carrier`). -/
@[simp] theorem ElementarySubstructure.acl_eq (E : L.ElementarySubstructure M) :
    L.acl M E.carrier = E.carrier := by
  refine le_antisymm (fun s b hb ↦ ?_) (le_acl E.carrier)
  have himg : E.carrier = fun r ↦ E.subtype r '' (Set.univ : Set (E.Carrier r)) := by
    funext r; ext x; exact ⟨fun hx ↦ ⟨⟨x, hx⟩, trivial, rfl⟩, fun ⟨y, _, hy⟩ ↦ hy ▸ y.property⟩
  rw [himg, ← E.subtype.image_acl (fun _ ↦ Set.univ) s] at hb
  obtain ⟨y, _, rfl⟩ := hb; exact y.property

/-- Every elementary substructure `E` of `M` is `dcl`-closed (`L.dcl M E.carrier = E.carrier`). -/
@[simp] theorem ElementarySubstructure.dcl_eq (E : L.ElementarySubstructure M) :
    L.dcl M E.carrier = E.carrier :=
  le_antisymm ((dcl_le_acl E.carrier).trans_eq E.acl_eq) (le_dcl E.carrier)

end FirstOrder.MSLanguage

end ElementaryInvariance

section ClosureNonVacuity

/- Explicit universe variables parameterize symbol, sort, and carrier universes. -/
universe u v w w₁

namespace FirstOrder.MSLanguage

open scoped FirstOrder.MSLanguage

/-- Positive witness for `dcl`: over `unaryFuncLang` with successor on `ULift ℕ`, `1 ∉ {0}` lies
in `dcl({0})`. -/
theorem exists_mem_dcl :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (A : ∀ s, Set (M s)) (s : S) (x : M s) (_ : x ∉ A s), x ∈ L.dcl M A s := by
  let S₀ := ULift.{w} ℕ
  let L₀ := unaryFuncLang.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let inst₀ : L₀.MSStructure M₀ :=
    ⟨fun {n σ _} f x ↦ match n, σ, f.down.down, x with
      | _, _, rfl, x => ULift.up ((x 0).down + 1), fun {_ _} r ↦ r.elim⟩
  let : L₀.MSStructure M₀ := inst₀
  let s₀ : S₀ := ULift.up 0
  let A₀ : ∀ r : S₀, Set (M₀ r) := fun _ ↦ {ULift.up 0}
  have h1not : (ULift.up 1 : M₀ s₀) ∉ A₀ s₀ := fun h ↦ by cases ULift.up.inj h
  have h1dcl : (ULift.up 1 : M₀ s₀) ∈ L₀.dcl M₀ A₀ s₀ :=
    (dclSubstructure L₀ M₀ A₀).fun_mem (n := 1) (σ := fun _ ↦ s₀) (s := s₀) ⟨PLift.up rfl⟩
      (fun _ ↦ ULift.up 0) (fun _ ↦ le_dcl A₀ s₀ rfl)
  exact ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat, inst₀, A₀, s₀,
    ULift.up 1, h1not, h1dcl⟩

/-- Positive witness for `acl`: over `unaryFuncLang` with successor on `ULift ℕ`, `1 ∉ {0}` lies
in `acl({0})`. -/
theorem exists_mem_acl :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (A : ∀ s, Set (M s)) (s : S) (x : M s) (_ : x ∉ A s), x ∈ L.acl M A s := by
  obtain ⟨S₀, hS₀, L₀, M₀, hM₀, inst₀, A₀, s₀, x, hxnot, hxdcl⟩ := exists_mem_dcl.{u, v, w, w₁}
  let : L₀.MSStructure M₀ := inst₀
  exact ⟨S₀, hS₀, L₀, M₀, hM₀, inst₀, A₀, s₀, x, hxnot, dcl_le_acl A₀ s₀ hxdcl⟩

/-- Negative witness for `acl`: over `MSLanguage.empty` on `ULift ℕ`, `1 ∉ acl({0})`. -/
theorem exists_not_mem_acl :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (A : ∀ s, Set (M s)) (s : S) (y : M s), y ∉ L.acl M A s := by
  classical
  let S₀ := ULift.{w} ℕ
  let L₀ := MSLanguage.empty.{u, v, w} S₀
  let M₀ : S₀ → Type w₁ := fun _ ↦ ULift.{w₁} ℕ
  let inst₀ : L₀.MSStructure M₀ := ⟨fun {_ _ _} f ↦ f.elim, fun {_ _} r ↦ r.elim⟩
  let : L₀.MSStructure M₀ := inst₀
  let s₀ : S₀ := ULift.up 0
  let A₀ : ∀ r : S₀, Set (M₀ r) := fun _ ↦ {ULift.up 0}
  refine ⟨S₀, nontrivial_ulift_nat, L₀, M₀, fun _ ↦ nontrivial_ulift_nat, inst₀, A₀, s₀,
    ULift.up 1, ?_⟩
  rintro ⟨X, hXfin, hXdef, h1X⟩
  have hall : ∀ k : ℕ, ULift.up (k + 1) ∈ X := fun k ↦ by
    let perm : _root_.Equiv.Perm (ULift.{w₁} ℕ) :=
      _root_.Equiv.ulift.trans ((_root_.Equiv.swap 1 (k + 1)).trans _root_.Equiv.ulift.symm)
    let g : M₀ ≃[L₀] M₀ :=
      { toEquiv := fun _ ↦ perm
        map_fun' := fun {_ _ _} f _ ↦ f.elim
        map_rel' := fun {_ _} r _ ↦ r.elim }
    have hfix : ∀ r (a : M₀ r), a ∈ A₀ r → g r a = a := by
      intro _ a ha; subst ha
      change ULift.up (_root_.Equiv.swap 1 (k + 1) 0) = ULift.up 0
      rw [_root_.Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
    have hmem := g.mem_of_msDefinable₁ hfix hXdef h1X
    change ULift.up (_root_.Equiv.swap 1 (k + 1) 1) ∈ X at hmem
    rwa [_root_.Equiv.swap_apply_left] at hmem
  have : Infinite ↥X := Infinite.of_injective
    (fun k : ℕ ↦ (⟨ULift.up (k + 1), hall k⟩ : ↥X))
    (fun _ _ h ↦ by
      have := ULift.up.inj (Subtype.ext_iff.mp h); dsimp at this; omega)
  exact Set.infinite_coe_iff.mp inferInstance hXfin

/-- Negative witness for `dcl`: over `MSLanguage.empty` on `ULift ℕ`, `1 ∉ dcl({0})`. -/
theorem exists_not_mem_dcl :
    ∃ (S : Type w) (_ : Nontrivial S) (L : MSLanguage.{u, v, w} S)
      (M : S → Type w₁) (_ : ∀ s, Nontrivial (M s)) (_ : L.MSStructure M)
      (A : ∀ s, Set (M s)) (s : S) (y : M s), y ∉ L.dcl M A s := by
  obtain ⟨S₀, hS₀, L₀, M₀, hM₀, inst₀, A₀, s₀, y, hynot⟩ := exists_not_mem_acl.{u, v, w, w₁}
  let : L₀.MSStructure M₀ := inst₀
  exact ⟨S₀, hS₀, L₀, M₀, hM₀, inst₀, A₀, s₀, y, fun hd ↦ hynot (dcl_le_acl A₀ s₀ hd)⟩

end FirstOrder.MSLanguage

end ClosureNonVacuity
