module

public import PaperLib.Analysis.AnalyticOMinimality.ExpValuation
public import PaperLib.Analysis.AnalyticOMinimality.KhovanskiiInduction

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.ModelTheory.ElementarySubstructures

/-!
# Definable Closure, Steinitz Exchange, Value Group Inequality, and Nonsingular Reflection

Develops the model-theoretic dimension and valuation-rank machinery for models of `Th(ℝ_rexp)`:

1. **Definable closure (`Real.rexpDcl`) and elementary substructures (`Real.rexpDclSub`)**:
   proves monotonicity, idempotence, definable-choice closure (`MeetsDefinable`), and canonical
   embeddings `Real.rexpDclSubEmb`, `Real.rexpDclSubInc`, `Real.rexpEmbToDclSub`.
2. **1-generator representation and Steinitz exchange (`Real.mem_rexpDcl_exchange`)**:
   uses o-minimal differentiability and strict monotonicity on `M`-open intervals to prove the
   exchange property for `rexpDcl`, plus finset exchange (`exists_exchange_finset_of_mem_rexpDcl`).
3. **Value group inequality (`Real.finrank_valGroup_quot_rexpDclSub_le`)**:
   combines `Real.valuation_property_rexp` with the ultrametric triangle inequality to bound
   `Module.finrank ℚ (ValGroup K_S ⧸ (valMap e_S).range) ≤ S.card` (and `= 0` for immediate
   1-generator extensions).
4. **Unified nonsingular `L_rexp`-polynomial reflection
   (`Real.exists_mem_range_of_nonsingular_rexpPoly_system`)**:
   combines `Real.exists_khovanskii_nonsingular_bound` with elementary transfer `M ≺_{L_rexp} K`
   to reflect every nonsingular solution of a square `L_rexp`-polynomial system on
   `(-1, 1)^s × K^{n - s}` back into `M`.
-/

open FirstOrder FirstOrder.Language

namespace Real

private noncomputable abbrev Lr : Language := realExpansion rexpFunctionFamily

private lemma snoc1_map {α β : Type*} (f : α → β) {k : ℕ} (a : Fin k → α) (x : α) :
    (fun j : Fin (k + 1) ↦ f (Fin.snoc (α := fun _ ↦ α) a x j)) =
      Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x) :=
  Fin.comp_snoc f a x

private lemma snoc2_map {α β : Type*} (f : α → β) {k : ℕ} (a : Fin k → α) (x y : α) :
    (fun j : Fin (k + 2) ↦
      f (Fin.snoc (α := fun _ ↦ α) (Fin.snoc (α := fun _ ↦ α) a x) y j)) =
      Fin.snoc (α := fun _ ↦ β)
        (Fin.snoc (α := fun _ ↦ β) (fun i ↦ f (a i)) (f x)) (f y) := by
  rw [snoc1_map, snoc1_map]

private lemma snoc1_0 {α : Type*} (xs : Fin 0 → α) (x0 : α) :
    Fin.snoc (α := fun _ ↦ α) xs x0 (0 : Fin 1) = x0 := by
  change Fin.snoc (α := fun _ ↦ α) xs x0 (Fin.last 0) = x0
  exact Fin.snoc_last (α := fun _ ↦ α) x0 xs

/-! ### Section 1: Definable Closure `rexpDcl` and Elementary Substructures `rexpDclSub` -/

/-- **Definable closure in `RexpCarrier K`**: the set of elements `y ∈ RexpCarrier K` that are
uniquely defined by an `L_rexp`-formula with finitely many parameters in `A`. -/
public def rexpDcl {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    (A : Set (RexpCarrier K)) : Set (RexpCarrier K) :=
  {y | ∃ (k : ℕ) (φ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 1)))
    (a : Fin k → RexpCarrier K), (∀ i, a i ∈ A) ∧
    φ.Realize (Fin.snoc a y) ∧ ∀ z, φ.Realize (Fin.snoc a z) → z = y}

/-- Every element of `A` lies in `rexpDcl A`. -/
public theorem subset_rexpDcl {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    (A : Set (RexpCarrier K)) : A ⊆ rexpDcl A := by
  intro x hx
  refine ⟨1, (Term.var (Sum.inl (0 : Fin 2))).bdEqual (Term.var (Sum.inl (1 : Fin 2))), ![x],
    fun i ↦ by fin_cases i; exact hx, ?_, ?_⟩
  · simp [Formula.Realize, BoundedFormula.realize_bdEqual]
  · intro z hz
    simp only [Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl] at hz
    have h0 : Fin.snoc (α := fun _ ↦ RexpCarrier K) ![x] z (0 : Fin 2) = x := by
      change Fin.snoc (α := fun _ ↦ RexpCarrier K) ![x] z (0 : Fin 1).castSucc = x
      rw [Fin.snoc_castSucc]; rfl
    have h1 : Fin.snoc (α := fun _ ↦ RexpCarrier K) ![x] z (1 : Fin 2) = z := by
      change Fin.snoc (α := fun _ ↦ RexpCarrier K) ![x] z (Fin.last 1) = z
      exact Fin.snoc_last (α := fun _ ↦ RexpCarrier K) z ![x]
    rw [h0, h1] at hz
    exact hz.symm

/-- Monotonicity of `rexpDcl`. -/
public theorem rexpDcl_mono {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    {A B : Set (RexpCarrier K)} (hAB : A ⊆ B) : rexpDcl A ⊆ rexpDcl B := by
  rintro y ⟨k, φ, a, ha, hy, huniq⟩
  exact ⟨k, φ, a, fun i ↦ hAB (ha i), hy, huniq⟩

private lemma rexpDcl_insert_subset {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    {A B : Set (RexpCarrier K)} {c : RexpCarrier K} (hc : c ∈ rexpDcl B) :
    rexpDcl (insert c A) ⊆ rexpDcl (A ∪ B) := by
  classical
  obtain ⟨m, ψ, b, hb, hc_real, hc_uniq⟩ := hc
  rintro y ⟨k, φ, a, ha, hy_real, hy_uniq⟩
  let I := {i : Fin k // a i ≠ c}
  let k' := Fintype.card I
  let eI : Fin k' ≃ I := (Fintype.equivFin I).symm
  let p : Fin (k' + m) → RexpCarrier K := Fin.append (fun r ↦ a (eI r).val) b
  have hp : ∀ j : Fin (k' + m), p j ∈ A ∪ B := fun j ↦ by
    cases j using Fin.addCases with
    | left r =>
      simp only [p, Fin.append_left]
      exact Or.inl ((Set.mem_insert_iff.mp (ha (eI r).val)).resolve_left (eI r).property)
    | right s =>
      simp only [p, Fin.append_right]
      exact Or.inr (hb s)
  let tψ : Fin (m + 1) → Lr.Term (Fin (k' + m + 1) ⊕ Fin 1) :=
    Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k' + m + 1) ⊕ Fin 1))
      (Term.var (Sum.inr 0))
      (fun j : Fin m ↦ Term.var (Sum.inl (Fin.natAdd k' j).castSucc))
  let tφ : Fin (k + 1) → Lr.Term (Fin (k' + m + 1) ⊕ Fin 1) :=
    Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin (k' + m + 1) ⊕ Fin 1))
      (Term.var (Sum.inl (Fin.last (k' + m))))
      (fun i : Fin k ↦
        if h : a i = c then Term.var (Sum.inr 0)
        else Term.var (Sum.inl (Fin.castAdd m (eI.symm ⟨i, h⟩)).castSucc))
  let χ : Lr.Formula (Fin (k' + m + 1)) :=
    (BoundedFormula.unshiftFormula (ψ.subst tψ) ⊓
      BoundedFormula.unshiftFormula (φ.subst tφ)).ex
  have hχ_iff : ∀ z : RexpCarrier K,
      χ.Realize (Fin.snoc p z) ↔ φ.Realize (Fin.snoc a z) := fun z ↦ by
    rw [Formula.Realize]
    simp only [χ, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      BoundedFormula.realize_unshiftFormula]
    constructor
    · rintro ⟨w, hψw, hφw⟩
      rw [Formula.Realize, BoundedFormula.realize_subst] at hψw hφw
      have hψ_arg : (fun j : Fin (m + 1) ↦ (tψ j).realize (Sum.elim (Fin.snoc p z)
          (Fin.snoc default w))) = Fin.snoc b w := by
        ext j
        cases j using Fin.lastCases with
        | last => simp [tψ, snoc1_0]
        | cast s =>
          simp only [tψ, Fin.lastCases_castSucc, Term.realize_var, Sum.elim_inl,
            Fin.snoc_castSucc, p, Fin.append_right]
      change ψ.Realize _ at hψw
      rw [hψ_arg] at hψw
      have hw : w = c := hc_uniq w hψw
      have hφ_arg : (fun i : Fin (k + 1) ↦ (tφ i).realize (Sum.elim (Fin.snoc p z)
          (Fin.snoc default w))) = Fin.snoc a z := by
        ext i
        cases i using Fin.lastCases with
        | last => simp [tφ]
        | cast s =>
          simp only [tφ, Fin.lastCases_castSucc, Fin.snoc_castSucc]
          split_ifs with hs
          · simp [snoc1_0, hw, hs]
          · simp [p, Fin.snoc_castSucc, Fin.append_left]
      change φ.Realize _ at hφw
      rwa [hφ_arg] at hφw
    · intro hφz
      refine ⟨c, ?_, ?_⟩
      · rw [Formula.Realize, BoundedFormula.realize_subst]
        have hψ_arg : (fun j : Fin (m + 1) ↦ (tψ j).realize (Sum.elim (Fin.snoc p z)
            (Fin.snoc default c))) = Fin.snoc b c := by
          ext j
          cases j using Fin.lastCases with
          | last => simp [tψ, snoc1_0]
          | cast s =>
            simp only [tψ, Fin.lastCases_castSucc, Term.realize_var, Sum.elim_inl,
              Fin.snoc_castSucc, p, Fin.append_right]
        change ψ.Realize _
        rwa [hψ_arg]
      · rw [Formula.Realize, BoundedFormula.realize_subst]
        have hφ_arg : (fun i : Fin (k + 1) ↦ (tφ i).realize (Sum.elim (Fin.snoc p z)
            (Fin.snoc default c))) = Fin.snoc a z := by
          ext i
          cases i using Fin.lastCases with
          | last => simp [tφ]
          | cast s =>
            simp only [tφ, Fin.lastCases_castSucc, Fin.snoc_castSucc]
            split_ifs with hs
            · simp [snoc1_0, hs]
            · simp [p, Fin.snoc_castSucc, Fin.append_left]
        change φ.Realize _
        rwa [hφ_arg]
  exact ⟨k' + m, χ, p, hp, (hχ_iff y).mpr hy_real, fun z hz ↦ hy_uniq z ((hχ_iff z).mp hz)⟩

private lemma rexpDcl_finset_subset {K : Type*} [(realExpansion rexpFunctionFamily).Structure K]
    {A : Set (RexpCarrier K)}
    (S : Finset (RexpCarrier K)) (hS : (S : Set (RexpCarrier K)) ⊆ rexpDcl A) :
    rexpDcl (S : Set (RexpCarrier K)) ⊆ rexpDcl A := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.coe_empty]; exact rexpDcl_mono (Set.empty_subset A)
  | @insert c S _ ih =>
    have hc : c ∈ rexpDcl A := hS (Finset.mem_coe.mpr (Finset.mem_insert_self c S))
    have hS' : (S : Set (RexpCarrier K)) ⊆ rexpDcl A :=
      (Finset.coe_subset.mpr (Finset.subset_insert c S)).trans hS
    rw [Finset.coe_insert]
    intro y hy
    have h1 : y ∈ rexpDcl ((S : Set (RexpCarrier K)) ∪ A) := rexpDcl_insert_subset hc hy
    clear hy
    have h2 : rexpDcl ((S : Set (RexpCarrier K)) ∪ A) ⊆ rexpDcl A := by
      have : ∀ T : Finset (RexpCarrier K), (T : Set (RexpCarrier K)) ⊆ rexpDcl A →
          rexpDcl ((T : Set (RexpCarrier K)) ∪ A) ⊆ rexpDcl A := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; simp
        | @insert x T' _ ihT =>
          intro hT'
          have hx : x ∈ rexpDcl A := hT' (Finset.mem_coe.mpr (Finset.mem_insert_self x T'))
          have hsub : (T' : Set (RexpCarrier K)) ⊆ rexpDcl A :=
            (Finset.coe_subset.mpr (Finset.subset_insert x T')).trans hT'
          rw [Finset.coe_insert, Set.insert_union]
          refine (rexpDcl_insert_subset hx).trans ?_
          rw [Set.union_assoc, Set.union_self]
          exact ihT hsub
      exact this S hS'
    exact h2 h1

/-- Idempotence of definable closure: `rexpDcl (rexpDcl A) = rexpDcl A`. -/
@[simp] public theorem rexpDcl_rexpDcl {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] (A : Set (RexpCarrier K)) :
    rexpDcl (rexpDcl A) = rexpDcl A := by
  classical
  refine Set.Subset.antisymm ?_ (subset_rexpDcl _)
  rintro y ⟨k, φ, a, ha, hy, huniq⟩
  let S : Finset (RexpCarrier K) := Finset.univ.image a
  have hS : (S : Set (RexpCarrier K)) ⊆ rexpDcl A := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨i, _, rfl⟩ := hx
    exact ha i
  exact rexpDcl_finset_subset S hS
    ⟨k, φ, a, fun i ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem a (Finset.mem_univ i)),
      hy, huniq⟩

private noncomputable def exLastFormula {k : ℕ} (φ : Lr.Formula (Fin (k + 1))) :
    Lr.Formula (Fin k) :=
  (BoundedFormula.unshiftFormula
    (φ.subst (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin k ⊕ Fin 1))
      (Term.var (Sum.inr 0)) (fun i : Fin k ↦ Term.var (Sum.inl i))))).ex

private lemma realize_exLastFormula {P : Type*} [Lr.Structure P] {k : ℕ}
    (φ : Lr.Formula (Fin (k + 1))) (p : Fin k → P) :
    (exLastFormula φ).Realize p ↔ ∃ z : P, φ.Realize (Fin.snoc p z) := by
  rw [Formula.Realize]
  simp only [exLastFormula, BoundedFormula.realize_ex, BoundedFormula.realize_unshiftFormula]
  refine exists_congr fun z ↦ ?_
  rw [Formula.Realize, BoundedFormula.realize_subst]
  have harg : (fun j : Fin (k + 1) ↦
      (Fin.lastCases (motive := fun _ ↦ Lr.Term (Fin k ⊕ Fin 1))
        (Term.var (Sum.inr 0)) (fun i : Fin k ↦ Term.var (Sum.inl i)) j).realize
        (Sum.elim p (Fin.snoc default z))) = Fin.snoc p z := by
    ext j
    cases j using Fin.lastCases with
    | last => simp [snoc1_0]
    | cast i => simp
  change φ.Realize _ ↔ _
  rw [harg]

/-- The image of any `L_rexp`-embedding is definably closed. -/
@[simp] public theorem rexpDcl_range_eq {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) :
    rexpDcl (Set.range (rexpCarrierHom e)) = Set.range (rexpCarrierHom e) := by
  refine Set.Subset.antisymm ?_ (subset_rexpDcl _)
  rintro y ⟨k, φ, a, ha, hy, huniq⟩
  choose am ham using ha
  have ha_eq : a = fun i ↦ rexpCarrierHom e (am i) := funext fun i ↦ (ham i).symm
  rw [ha_eq] at hy huniq
  have hK : (exLastFormula φ).Realize (fun i ↦ rexpCarrierHom e (am i)) :=
    (realize_exLastFormula φ _).mpr ⟨y, hy⟩
  have hM := (rexpCarrierHom_realize_iff e (exLastFormula φ) am).mp hK
  obtain ⟨m, hm⟩ := (realize_exLastFormula φ am).mp hM
  have hmK : φ.Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (am i)) (rexpCarrierHom e m)) := by
    rw [← snoc1_map (rexpCarrierHom e) am m]
    exact (rexpCarrierHom_realize_iff e φ (Fin.snoc am m)).mpr hm
  exact ⟨m, huniq _ hmK⟩

/-- Definable closure meets every nonempty `(rexpDcl A)`-definable subset, via definable choice
(`Real.rexpChoiceFormula_exists_unique`). -/
public theorem rexpDcl_meetsDefinable {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K)) :
    (realExpansion rexpFunctionFamily).MeetsDefinable (rexpDcl A) := by
  classical
  rintro D ⟨x₀, hx₀⟩ hD
  obtain ⟨S, hSA, hDS⟩ := Set.definable_iff_finitely_definable.mp hD
  obtain ⟨φ₀, hφ₀⟩ := Set.definable_iff_exists_formula_sum.mp hDS
  let k := Fintype.card S
  let eS : Fin k ≃ S := (Fintype.equivFin S).symm
  let a : Fin k → RexpCarrier K := fun i ↦ (eS i).val
  have ha : ∀ i, a i ∈ rexpDcl A := fun i ↦ hSA (eS i).property
  let relab : (S : Type _) ⊕ Fin 1 → Fin (k + 1) :=
    Sum.elim (fun s ↦ (eS.symm s).castSucc) (fun _ ↦ Fin.last k)
  let φ : Lr.Formula (Fin (k + 1)) := φ₀.relabel relab
  have hφ_iff : ∀ y : RexpCarrier K, φ.Realize (Fin.snoc a y) ↔ y ∈ D := fun y ↦ by
    have hmem : y ∈ D ↔ φ₀.Realize (Sum.elim Subtype.val ![y]) := by
      change ![y] ∈ {v : Fin 1 → RexpCarrier K | v 0 ∈ D} ↔ _
      rw [hφ₀]; rfl
    rw [hmem]
    simp only [φ, Formula.realize_relabel]
    have hcomp : Fin.snoc a y ∘ relab = Sum.elim Subtype.val ![y] := by
      ext s
      rcases s with s | j
      · simp [relab, a, Fin.snoc_castSucc]
      · fin_cases j; simp [relab]
    rw [hcomp]
    exact Iff.rfl
  obtain ⟨y, hy_ch, hy_uniq⟩ :=
    rexpChoiceFormula_exists_unique (M := RexpCarrier K) φ a ⟨x₀, (hφ_iff x₀).mpr hx₀⟩
  have hyD : y ∈ D := (hφ_iff y).mp (rexpChoiceFormula_sound (M := RexpCarrier K) φ a y hy_ch)
  have hy_dcl : y ∈ rexpDcl (rexpDcl A) := ⟨k, rexpChoiceFormula φ, a, ha, hy_ch, hy_uniq⟩
  rw [rexpDcl_rexpDcl] at hy_dcl
  exact ⟨y, hyD, hy_dcl⟩

/-- **Definable-closure elementary substructure**: `rexpDcl A` bundled as an elementary
substructure of `RexpCarrier K`. -/
public noncomputable def rexpDclSub {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K)) :
    (realExpansion rexpFunctionFamily).ElementarySubstructure (RexpCarrier K) :=
  (rexpDcl_meetsDefinable A).toElementarySubstructure

/-- The underlying set of `rexpDclSub A` is `rexpDcl A`. -/
@[simp] public lemma coe_rexpDclSub {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K)) :
    (rexpDclSub A : Set (RexpCarrier K)) = rexpDcl A :=
  (rexpDcl_meetsDefinable A).closure_eq_self

/-- `rexpDclSub A` is a model of `Th(ℝ_rexp)`. -/
public instance rexpDclSub_models {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K)) :
    (rexpDclSub A) ⊨ realExpansionTheory rexpFunctionFamily :=
  ((RexpCarrier.equiv K).symm.toElementaryEmbedding.comp
    (rexpDclSub A).subtype).elementarilyEquivalent.symm.theory_model

/-- Canonical `L_rexp`-embedding `rexpDclSub A ↪[L_rexp] K`. -/
public noncomputable def rexpDclSubEmb {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K)) :
    (rexpDclSub A) ↪[realExpansion rexpFunctionFamily] K :=
  ((RexpCarrier.equiv K).symm.toElementaryEmbedding.comp (rexpDclSub A).subtype).toEmbedding

/-- Value of `rexpCarrierHom (rexpDclSubEmb A)`. -/
@[simp] public lemma rexpCarrierHom_rexpDclSubEmb {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K))
    (x : RexpCarrier (rexpDclSub A)) :
    rexpCarrierHom (rexpDclSubEmb A) x = x.val.val := by
  apply RexpCarrier.ext
  rw [rexpCarrierHom_apply_val]
  rfl

/-- The range of `rexpCarrierHom (rexpDclSubEmb A)` is `rexpDcl A`. -/
@[simp] public lemma range_rexpCarrierHom_rexpDclSubEmb {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K)) :
    Set.range (rexpCarrierHom (rexpDclSubEmb A)) = rexpDcl A := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rw [rexpCarrierHom_rexpDclSubEmb]
    have hx := x.val.property
    change x.val.val ∈ (rexpDclSub A : Set (RexpCarrier K)) at hx
    rwa [coe_rexpDclSub] at hx
  · intro hy
    have hy' : y ∈ rexpDclSub A := by
      change y ∈ (rexpDclSub A : Set (RexpCarrier K))
      rw [coe_rexpDclSub]; exact hy
    exact ⟨⟨⟨y, hy'⟩⟩, rexpCarrierHom_rexpDclSubEmb A ⟨⟨y, hy'⟩⟩⟩

/-- `rexpCarrierHom` respects composition of `L_rexp`-embeddings. -/
@[simp] public lemma rexpCarrierHom_comp {M₁ M₂ M₃ : Type*}
    [(realExpansion rexpFunctionFamily).Structure M₁]
    [M₁ ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure M₂]
    [M₂ ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure M₃]
    [M₃ ⊨ realExpansionTheory rexpFunctionFamily]
    (e₂ : M₂ ↪[realExpansion rexpFunctionFamily] M₃)
    (e₁ : M₁ ↪[realExpansion rexpFunctionFamily] M₂) (x : RexpCarrier M₁) :
    rexpCarrierHom (e₂.comp e₁) x = rexpCarrierHom e₂ (rexpCarrierHom e₁ x) :=
  RexpCarrier.ext (by simp only [rexpCarrierHom_apply_val, Embedding.comp_apply])

/-- `valMap` respects composition of `L_rexp`-embeddings. -/
@[simp] public lemma valMap_comp {M₁ M₂ M₃ : Type*}
    [(realExpansion rexpFunctionFamily).Structure M₁]
    [M₁ ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure M₂]
    [M₂ ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure M₃]
    [M₃ ⊨ realExpansionTheory rexpFunctionFamily]
    (e₂ : M₂ ↪[realExpansion rexpFunctionFamily] M₃)
    (e₁ : M₁ ↪[realExpansion rexpFunctionFamily] M₂) :
    valMap (e₂.comp e₁) = (valMap e₂).comp (valMap e₁) := by
  ext γ; refine Quotient.inductionOn γ fun x ↦ ?_
  change valMap (e₂.comp e₁) (valPos x.val x.property) =
      valMap e₂ (valMap e₁ (valPos x.val x.property))
  simp only [valMap_valPos, rexpCarrierHom_comp]

/-- Canonical inclusion `rexpDclSub A ↪[L_rexp] rexpDclSub B` when `rexpDcl A ⊆ rexpDcl B`. -/
public noncomputable def rexpDclSubInc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {A B : Set (RexpCarrier K)}
    (hAB : rexpDcl A ⊆ rexpDcl B) :
    (rexpDclSub A) ↪[realExpansion rexpFunctionFamily] (rexpDclSub B) where
  toFun x := ⟨x.val, by
    have hx : x.val ∈ (rexpDclSub A : Set (RexpCarrier K)) := x.property
    rw [coe_rexpDclSub] at hx
    change x.val ∈ (rexpDclSub B : Set (RexpCarrier K))
    rw [coe_rexpDclSub]; exact hAB hx⟩
  inj' x y h := Subtype.ext (congrArg (fun z : rexpDclSub B ↦ z.val) h)
  map_fun' f x := by
    apply Subtype.ext
    have hA := (rexpDclSub A).subtype.map_fun f x
    have hB := (rexpDclSub B).subtype.map_fun f (fun i ↦ ⟨(x i).val, by
      have hx : (x i).val ∈ (rexpDclSub A : Set (RexpCarrier K)) := (x i).property
      rw [coe_rexpDclSub] at hx
      change (x i).val ∈ (rexpDclSub B : Set (RexpCarrier K))
      rw [coe_rexpDclSub]; exact hAB hx⟩)
    exact hA.trans hB.symm
  map_rel' r x := by
    have hA := (rexpDclSub A).subtype.map_rel r x
    have hB := (rexpDclSub B).subtype.map_rel r (fun i ↦ ⟨(x i).val, by
      have hx : (x i).val ∈ (rexpDclSub A : Set (RexpCarrier K)) := (x i).property
      rw [coe_rexpDclSub] at hx
      change (x i).val ∈ (rexpDclSub B : Set (RexpCarrier K))
      rw [coe_rexpDclSub]; exact hAB hx⟩)
    exact hB.trans hA.symm

/-- Composition of `rexpDclSubEmb B` with `rexpDclSubInc` equals `rexpDclSubEmb A`. -/
@[simp] public lemma rexpDclSubEmb_comp_inc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {A B : Set (RexpCarrier K)}
    (hAB : rexpDcl A ⊆ rexpDcl B) :
    (rexpDclSubEmb B).comp (rexpDclSubInc hAB) = rexpDclSubEmb A := by
  ext x; rfl

/-- Factorization of an `L_rexp`-embedding `e : M ↪[L_rexp] K` through `rexpDclSub A` whenever
`Set.range (rexpCarrierHom e) ⊆ rexpDcl A`. -/
public noncomputable def rexpEmbToDclSub {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {A : Set (RexpCarrier K)}
    (h : Set.range (rexpCarrierHom e) ⊆ rexpDcl A) :
    M ↪[realExpansion rexpFunctionFamily] (rexpDclSub A) where
  toFun m := ⟨rexpCarrierHom e ⟨m⟩, by
    change rexpCarrierHom e ⟨m⟩ ∈ (rexpDclSub A : Set (RexpCarrier K))
    rw [coe_rexpDclSub]; exact h ⟨⟨m⟩, rfl⟩⟩
  inj' m₁ m₂ hm := e.injective (by
    have h1 := congrArg (fun z : rexpDclSub A ↦ z.val.val) hm
    simpa only [rexpCarrierHom_apply_val] using h1)
  map_fun' f x := by
    apply Subtype.ext
    have hSub := (rexpDclSub A).subtype.map_fun f (fun i ↦ ⟨rexpCarrierHom e ⟨x i⟩, by
      change rexpCarrierHom e ⟨x i⟩ ∈ (rexpDclSub A : Set (RexpCarrier K))
      rw [coe_rexpDclSub]; exact h ⟨⟨x i⟩, rfl⟩⟩)
    change rexpCarrierHom e ⟨Structure.funMap f x⟩ =
      (rexpDclSub A).subtype (Structure.funMap f (fun i ↦ ⟨rexpCarrierHom e ⟨x i⟩, _⟩))
    rw [hSub]
    have hK := (RexpCarrier.equiv K).map_fun f (e ∘ x)
    have hE := e.map_fun f x
    apply RexpCarrier.ext
    have h1 : (rexpCarrierHom e ⟨Structure.funMap f x⟩).val = e (Structure.funMap f x) :=
      rexpCarrierHom_apply_val e _
    have h2 : (Structure.funMap f (fun i ↦ rexpCarrierHom e ⟨x i⟩)).val =
        Structure.funMap f (e ∘ x) := by
      have hfn : (fun i ↦ rexpCarrierHom e ⟨x i⟩) = (RexpCarrier.equiv K) ∘ (e ∘ x) := by
        ext i; exact rexpCarrierHom_apply_val e ⟨x i⟩
      rw [hfn, ← hK]; rfl
    exact h1.trans (hE.trans h2.symm)
  map_rel' r x := by
    let y : Fin _ → rexpDclSub A := fun i ↦ ⟨rexpCarrierHom e ⟨x i⟩, by
      change rexpCarrierHom e ⟨x i⟩ ∈ (rexpDclSub A : Set (RexpCarrier K))
      rw [coe_rexpDclSub]; exact h ⟨⟨x i⟩, rfl⟩⟩
    have hSub := (rexpDclSub A).subtype.map_rel r y
    change Structure.RelMap r y ↔ Structure.RelMap r x
    rw [← hSub]
    have hK := (RexpCarrier.equiv K).map_rel r (e ∘ x)
    have hE := e.map_rel r x
    have hfn : (fun i ↦ rexpCarrierHom e ⟨x i⟩) = (RexpCarrier.equiv K) ∘ (e ∘ x) := by
      ext i; exact rexpCarrierHom_apply_val e ⟨x i⟩
    change Structure.RelMap r (fun i ↦ rexpCarrierHom e ⟨x i⟩) ↔ _
    rw [hfn, hK, hE]

/-- Composition of `rexpDclSubEmb A` with `rexpEmbToDclSub e h` recovers `e`. -/
@[simp] public lemma rexpDclSubEmb_comp_embToDclSub {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {A : Set (RexpCarrier K)}
    (h : Set.range (rexpCarrierHom e) ⊆ rexpDcl A) :
    (rexpDclSubEmb A).comp (rexpEmbToDclSub e h) = e := by
  ext m
  change (rexpCarrierHom e ⟨m⟩).val = e m
  exact rexpCarrierHom_apply_val e ⟨m⟩

/-! ### Section 2: 1-Generator `evalTot` Representation and Steinitz Exchange -/

/-- **1-Generator Representation**: every element of `rexpDcl (insert t (range (rexpCarrierHom e)))`
is the value `evalTot ψ (e ∘ a) t` of an `M`-definable total function at `t`. -/
public theorem exists_evalTot_of_mem_rexpDcl_insert {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (t y : RexpCarrier K)
    (hy : y ∈ rexpDcl (insert t (Set.range (rexpCarrierHom e)))) :
    ∃ (k : ℕ) (ψ : (realExpansion rexpFunctionFamily).Formula (Fin (k + 2)))
      (a : Fin k → RexpCarrier M),
      evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t = y := by
  classical
  obtain ⟨k', φ, p, hp, hy_real, hy_uniq⟩ := hy
  let I := {i : Fin k' // p i ≠ t}
  let k := Fintype.card I
  let eI : Fin k ≃ I := (Fintype.equivFin I).symm
  have hmem : ∀ r : Fin k, p (eI r).val ∈ Set.range (rexpCarrierHom e) := fun r ↦
    (Set.mem_insert_iff.mp (hp (eI r).val)).resolve_left (eI r).property
  choose a ha using hmem
  let fsub : Fin (k' + 1) → Fin (k + 2) :=
    Fin.lastCases (Fin.last (k + 1)) fun i : Fin k' ↦
      if h : p i = t then (Fin.last k).castSucc else (eI.symm ⟨i, h⟩).castSucc.castSucc
  let ψ : Lr.Formula (Fin (k + 2)) := φ.relabel fsub
  have hψ_iff : ∀ z : RexpCarrier K,
      ψ.Realize (Fin.snoc (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) t) z) ↔
        φ.Realize (Fin.snoc p z) := fun z ↦ by
    simp only [ψ, Formula.realize_relabel]
    have hcomp : Fin.snoc (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) t) z ∘ fsub =
        Fin.snoc p z := by
      ext j
      cases j using Fin.lastCases with
      | last => simp [fsub]
      | cast i =>
        simp only [Function.comp_apply, fsub, Fin.lastCases_castSucc, Fin.snoc_castSucc]
        split_ifs with hi
        · simp [hi]
        · simp only [Fin.snoc_castSucc, ha, Equiv.apply_symm_apply]
    rw [hcomp]
  refine ⟨k, ψ, a, evalTot_eq_of_unique ψ _ t y ((hψ_iff y).mpr hy_real) fun z hz ↦
    hy_uniq z ((hψ_iff z).mp hz)⟩

/-- **Steinitz Exchange for `rexpDcl`**: if `w ∈ rexpDcl (insert t A)` and `w ∉ rexpDcl A`, then
`t ∈ rexpDcl (insert w A)`. -/
public theorem mem_rexpDcl_exchange {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] {A : Set (RexpCarrier K)}
    {t w : RexpCarrier K} (hw : w ∈ rexpDcl (insert t A)) (hw_not : w ∉ rexpDcl A) :
    t ∈ rexpDcl (insert w A) := by
  let M := rexpDclSub A
  let e : M ↪[Lr] K := rexpDclSubEmb A
  have hrange : Set.range (rexpCarrierHom e) = rexpDcl A := range_rexpCarrierHom_rexpDclSubEmb A
  have ht_not : t ∉ Set.range (rexpCarrierHom e) := by
    intro ht
    have hsub : insert t A ⊆ Set.range (rexpCarrierHom e) := by
      intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxA
      · exact ht
      · rw [hrange]; exact subset_rexpDcl A hxA
    have hw' := rexpDcl_mono hsub hw
    rw [rexpDcl_range_eq, hrange] at hw'
    exact hw_not hw'
  have hw_ins : w ∈ rexpDcl (insert t (Set.range (rexpCarrierHom e))) :=
    rexpDcl_mono (Set.insert_subset_insert (hrange.symm ▸ subset_rexpDcl A)) hw
  obtain ⟨k, ψ, a, hψt⟩ := exists_evalTot_of_mem_rexpDcl_insert e t w hw_ins
  obtain ⟨I_d, hI_d, ht_d, hdiff⟩ := exists_MOpenInterval_forall_of_dense_real e
    (isDiffAtForm ψ) (realize_isDiffAtForm_dense_real ψ) a ht_not
  have hmono_case : ∀ {I : Set (RexpCarrier K)}, IsMOpenInterval e I → t ∈ I →
      (∀ s ∈ I, evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s = w → s = t) →
      t ∈ rexpDcl (insert w A) := by
    intro I hI htI hinj
    obtain ⟨cLo, u₀, cHi, v₀, hI_par⟩ := hI.exists_openBound_params
    let params : Fin (k + 5) → RexpCarrier K :=
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc
        (fun i ↦ rexpCarrierHom e (a i)) (rexpCarrierHom e cLo))
        (rexpCarrierHom e u₀)) (rexpCarrierHom e cHi)) (rexpCarrierHom e v₀)) w
    have hparams : ∀ j : Fin (k + 5), params j ∈ insert w (rexpDcl A) := fun j ↦ by
      refine Fin.lastCases ?_ (fun j1 ↦ ?_) j
      · simp [params]
      · refine Fin.lastCases ?_ (fun j2 ↦ ?_) j1
        · simp [params, ← hrange]
        · refine Fin.lastCases ?_ (fun j3 ↦ ?_) j2
          · simp [params, ← hrange]
          · refine Fin.lastCases ?_ (fun j4 ↦ ?_) j3
            · simp [params, ← hrange]
            · refine Fin.lastCases ?_ (fun i ↦ ?_) j4
              · simp [params, ← hrange]
              · simp [params, ← hrange]
    let va : Fin k → Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
      fun i ↦ Term.var (Sum.inl i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
    let vcLo : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.last k).castSucc.castSucc.castSucc.castSucc.castSucc)
    let vu0 : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.last (k + 1)).castSucc.castSucc.castSucc.castSucc)
    let vcHi : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.last (k + 2)).castSucc.castSucc.castSucc)
    let vv0 : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.last (k + 3)).castSucc.castSucc)
    let vw : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.last (k + 4)).castSucc)
    let vs : Lr.Term (Fin (k + 6) ⊕ Fin 0) :=
      Term.var (Sum.inl (Fin.last (k + 5)))
    let z0 : Lr.Term (Fin (k + 6) ⊕ Fin 0) := reConstTerm rexpFunctionFamily 0
    let φt : Lr.Formula (Fin (k + 6)) :=
      (reLeForm rexpFunctionFamily vcLo z0 ⊔ reLtForm rexpFunctionFamily vu0 vs) ⊓
      (reLeForm rexpFunctionFamily vcHi z0 ⊔ reLtForm rexpFunctionFamily vs vv0) ⊓
      substLast2Formula (totGraphForm ψ) va vs vw
    have hφt_iff : ∀ s : RexpCarrier K,
        φt.Realize (Fin.snoc params s) ↔
          s ∈ I ∧ evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) s = w := fun s ↦ by
      rw [Formula.Realize]
      simp only [φt, BoundedFormula.realize_inf, BoundedFormula.realize_sup, realize_reLeForm,
        realize_reLtForm, realize_substLast2Formula, realize_reConstTerm, Term.realize_var,
        Sum.elim_inl, rc_funMap_const, map_zero, rc_relMap_le, not_le,
        Fin.snoc_last, Fin.snoc_castSucc, va, vcLo, vu0, vcHi, vv0, vw, vs, z0,
        params, ← evalTot_eq_iff, hI_par]
    have ht_dcl : t ∈ rexpDcl (insert w (rexpDcl A)) :=
      ⟨k + 5, φt, params, hparams, (hφt_iff t).mpr ⟨htI, hψt⟩, fun s hs ↦
        let ⟨hsI, hsw⟩ := (hφt_iff s).mp hs
        hinj s hsI hsw⟩
    have hsub : insert w (rexpDcl A) ⊆ rexpDcl (insert w A) :=
      Set.insert_subset (subset_rexpDcl _ (Set.mem_insert w A))
        (rexpDcl_mono (Set.subset_insert w A))
    rw [← rexpDcl_rexpDcl (insert w A)]
    exact rexpDcl_mono hsub ht_dcl
  rcases lt_trichotomy (derivTot ψ (fun i ↦ rexpCarrierHom e (a i)) t) 0 with
      hneg | hzero | hpos
  · have hneg' : 0 < derivTot (negFuncForm ψ) (fun i ↦ rexpCarrierHom e (a i)) t := by
      rw [(derivTot_negFuncForm_rc ψ _ (hdiff t ht_d)).2]; exact neg_pos.mpr hneg
    obtain ⟨I_n, hI_n, ht_n, hpos_n⟩ :=
      exists_MOpenInterval_derivTot_pos e (negFuncForm ψ) a ht_not hneg'
    have hI : IsMOpenInterval e (I_d ∩ I_n) := hI_d.inter hI_n ht_d ht_n
    refine hmono_case hI ⟨ht_d, ht_n⟩ fun s hs hsw ↦ ?_
    have hdn : ∀ u ∈ I_d ∩ I_n,
        (isDiffAtForm (negFuncForm ψ)).Realize (Fin.snoc (fun i ↦ rexpCarrierHom e (a i)) u) :=
      fun u hu ↦ (derivTot_negFuncForm_rc ψ _ (hdiff u hu.1)).1
    have hdp : ∀ u ∈ I_d ∩ I_n,
        0 < derivTot (negFuncForm ψ) (fun i ↦ rexpCarrierHom e (a i)) u :=
      fun u hu ↦ hpos_n u hu.2
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have h1 := evalTot_strictMonoOn_I hI (negFuncForm ψ) (fun i ↦ rexpCarrierHom e (a i))
        hs ⟨ht_d, ht_n⟩ hlt hdn hdp
      rw [evalTot_negFuncForm_rc, evalTot_negFuncForm_rc, hsw, hψt] at h1
      exact (lt_irrefl _ h1).elim
    · rfl
    · have h1 := evalTot_strictMonoOn_I hI (negFuncForm ψ) (fun i ↦ rexpCarrierHom e (a i))
        ⟨ht_d, ht_n⟩ hs hgt hdn hdp
      rw [evalTot_negFuncForm_rc, evalTot_negFuncForm_rc, hsw, hψt] at h1
      exact (lt_irrefl _ h1).elim
  · obtain ⟨I_z, hI_z, ht_z, hzero_I⟩ := exists_MOpenInterval_derivTot_zero e ψ a ht_not hzero
    have hI : IsMOpenInterval e (I_d ∩ I_z) := hI_d.inter hI_z ht_d ht_z
    obtain ⟨m, hmI⟩ := hI.exists_mem_range
    have heq := evalTot_eq_const_on_I hI ψ (fun i ↦ rexpCarrierHom e (a i)) ⟨ht_d, ht_z⟩ hmI
      (fun s hs ↦ hdiff s hs.1) (fun s hs ↦ hzero_I s hs.2)
    rw [hψt, evalTot_comm_hom e ψ a m] at heq
    exact (hw_not (hrange ▸ ⟨evalTot ψ a m, heq.symm⟩)).elim
  · obtain ⟨I_p, hI_p, ht_p, hpos_I⟩ := exists_MOpenInterval_derivTot_pos e ψ a ht_not hpos
    have hI : IsMOpenInterval e (I_d ∩ I_p) := hI_d.inter hI_p ht_d ht_p
    refine hmono_case hI ⟨ht_d, ht_p⟩ fun s hs hsw ↦ ?_
    rcases lt_trichotomy s t with hlt | rfl | hgt
    · have h1 := evalTot_strictMonoOn_I hI ψ (fun i ↦ rexpCarrierHom e (a i))
        hs ⟨ht_d, ht_p⟩ hlt (fun u hu ↦ hdiff u hu.1) (fun u hu ↦ hpos_I u hu.2)
      rw [hsw, hψt] at h1; exact (lt_irrefl _ h1).elim
    · rfl
    · have h1 := evalTot_strictMonoOn_I hI ψ (fun i ↦ rexpCarrierHom e (a i))
        ⟨ht_d, ht_p⟩ hs hgt (fun u hu ↦ hdiff u hu.1) (fun u hu ↦ hpos_I u hu.2)
      rw [hsw, hψt] at h1; exact (lt_irrefl _ h1).elim

/-- **Finset Steinitz Exchange**: if `w ∈ rexpDcl (A ∪ T) \ rexpDcl A` for a finset `T`, then
some `t₀ ∈ T` satisfies `rexpDcl (A ∪ T) = rexpDcl (insert w (A ∪ T.erase t₀))`. -/
public theorem exists_exchange_finset_of_mem_rexpDcl {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K]
    [K ⊨ realExpansionTheory rexpFunctionFamily] (A : Set (RexpCarrier K))
    (T : Finset (RexpCarrier K)) {w : RexpCarrier K}
    (hw : w ∈ rexpDcl (A ∪ (T : Set (RexpCarrier K)))) (hw_not : w ∉ rexpDcl A) :
    ∃ t₀ ∈ T, rexpDcl (A ∪ (T : Set (RexpCarrier K))) =
      rexpDcl (insert w (A ∪ (T.erase t₀ : Set (RexpCarrier K)))) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.union_empty] at hw
    exact (hw_not hw).elim
  | @insert x S hxS ih =>
    rw [Finset.coe_insert, Set.union_insert] at hw
    by_cases hwS : w ∈ rexpDcl (A ∪ (S : Set (RexpCarrier K)))
    · obtain ⟨t₀, ht₀S, heq⟩ := ih hwS
      have ht₀_ne : x ≠ t₀ := fun h ↦ hxS (h.symm ▸ ht₀S)
      refine ⟨t₀, Finset.mem_insert_of_mem ht₀S, ?_⟩
      rw [Finset.erase_insert_of_ne ht₀_ne, Finset.coe_insert, Finset.coe_insert,
        Set.union_insert, Set.union_insert, Set.insert_comm w x]
      refine Set.Subset.antisymm ?_ ?_
      · rw [← rexpDcl_rexpDcl (insert x (insert w (A ∪ (S.erase t₀ : Set _))))]
        refine rexpDcl_mono (Set.insert_subset
          (subset_rexpDcl _ (Set.mem_insert x _)) ?_)
        refine (subset_rexpDcl _).trans ?_
        rw [heq]
        exact rexpDcl_mono (Set.subset_insert x _)
      · rw [← rexpDcl_rexpDcl (insert x (A ∪ (S : Set _)))]
        refine rexpDcl_mono (Set.insert_subset
          (subset_rexpDcl _ (Set.mem_insert x _)) ?_)
        refine (subset_rexpDcl _).trans ?_
        rw [← heq]
        exact rexpDcl_mono (Set.subset_insert x _)
    · have hx_ex : x ∈ rexpDcl (insert w (A ∪ (S : Set (RexpCarrier K)))) :=
        mem_rexpDcl_exchange hw hwS
      refine ⟨x, Finset.mem_insert_self x S, ?_⟩
      rw [Finset.erase_insert hxS, Finset.coe_insert, Set.union_insert]
      refine Set.Subset.antisymm ?_ ?_
      · rw [← rexpDcl_rexpDcl (insert w (A ∪ (S : Set _)))]
        exact rexpDcl_mono (Set.insert_subset hx_ex
          ((Set.subset_insert w _).trans (subset_rexpDcl _)))
      · rw [← rexpDcl_rexpDcl (insert x (A ∪ (S : Set _)))]
        exact rexpDcl_mono (Set.insert_subset hw
          ((Set.subset_insert x _).trans (subset_rexpDcl _)))

/-! ### Section 3: Ultrametric Miracle and Value Group Inequality -/

private lemma moduleFinite_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℚ V]
    [Subsingleton V] : Module.Finite ℚ V :=
  Module.Finite.of_fg_top (by
    have htb : (⊤ : Submodule ℚ V) = ⊥ :=
      eq_bot_iff.mpr fun x _ ↦ by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _
    rw [htb]
    exact Submodule.fg_bot)

/-- **Immediate 1-Generator Value Group Preservation**: if every shift `t - e a₀` has value in
`(valMap e).range`, then `rexpDclSub (insert t (range e))` has the same value group as `M`. -/
public theorem valGroup_range_eq_top_of_forall_sub_mem {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (t : RexpCarrier K)
    (hsub : ∀ a₀ : RexpCarrier M, valAbs (t - rexpCarrierHom e a₀) ∈ (valMap e).range) :
    let A := insert t (Set.range (rexpCarrierHom e))
    let e₁ : M ↪[realExpansion rexpFunctionFamily] rexpDclSub A :=
      rexpEmbToDclSub e ((Set.subset_insert t _).trans (subset_rexpDcl A))
    (valMap e₁).range = ⊤ := by
  intro A e₁
  rw [eq_top_iff]
  intro γ _
  obtain ⟨⟨y, hy_pos⟩, rfl⟩ := Quotient.exists_rep γ
  let j : rexpDclSub A ↪[Lr] K := rexpDclSubEmb A
  have hcomp : j.comp e₁ = e := rexpDclSubEmb_comp_embToDclSub e _
  have hyA : rexpCarrierHom j y ∈ rexpDcl A := by
    rw [← range_rexpCarrierHom_rexpDclSubEmb A]; exact ⟨y, rfl⟩
  obtain ⟨k, ψ, a, hψ⟩ := exists_evalTot_of_mem_rexpDcl_insert e t (rexpCarrierHom j y) hyA
  have hy_posK : 0 < rexpCarrierHom j y := by
    simpa only [map_zero] using rexpCarrierHom_strictMono j hy_pos
  have hy_ne : evalTot ψ (fun i ↦ rexpCarrierHom e (a i)) t ≠ 0 := by
    rw [hψ]; exact hy_posK.ne'
  have hmemK : valAbs (rexpCarrierHom j y) ∈ (valMap e).range := by
    by_contra hnot
    rw [← hψ] at hnot
    obtain ⟨a₀, _, ha₀_not, _⟩ := valuation_property_rexp e ψ a t hy_ne hnot
    exact ha₀_not (hsub a₀)
  obtain ⟨γM, hγM⟩ := hmemK
  refine ⟨γM, valMap_injective j ?_⟩
  change valMap j (valMap e₁ γM) = valMap j (valPos y hy_pos)
  rw [← LinearMap.comp_apply, ← valMap_comp, hcomp, hγM, valMap_valPos, valAbs_of_pos hy_posK]

/-- **1-Generator Value Group Bound**: adjoining a single element `t` increases the `ℚ`-rank of
the value group by at most `1`. -/
public theorem valGroup_quot_rexpDclSub_insert_le_one {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (t : RexpCarrier K) :
    let A := insert t (Set.range (rexpCarrierHom e))
    let e₁ : M ↪[realExpansion rexpFunctionFamily] rexpDclSub A :=
      rexpEmbToDclSub e ((Set.subset_insert t _).trans (subset_rexpDcl A))
    Module.Finite ℚ (ValGroup (rexpDclSub A) ⧸ (valMap e₁).range) ∧
      Module.finrank ℚ (ValGroup (rexpDclSub A) ⧸ (valMap e₁).range) ≤ 1 := by
  intro A e₁
  by_cases hall : ∀ a₀ : RexpCarrier M, valAbs (t - rexpCarrierHom e a₀) ∈ (valMap e).range
  · have htop : (valMap e₁).range = ⊤ := valGroup_range_eq_top_of_forall_sub_mem e t hall
    have hsub : Subsingleton (ValGroup (rexpDclSub A) ⧸ (valMap e₁).range) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact ⟨moduleFinite_of_subsingleton, by rw [Module.finrank_zero_of_subsingleton]; omega⟩
  · push Not at hall
    obtain ⟨a₀, ha₀_not⟩ := hall
    let j : rexpDclSub A ↪[Lr] K := rexpDclSubEmb A
    have hcomp : j.comp e₁ = e := rexpDclSubEmb_comp_embToDclSub e _
    have hu₀_mem : t - rexpCarrierHom e a₀ ∈ Set.range (rexpCarrierHom j) := by
      have ht_mem : t ∈ Set.range (rexpCarrierHom j) := by
        rw [range_rexpCarrierHom_rexpDclSubEmb]; exact subset_rexpDcl A (Set.mem_insert t _)
      have ha₀_mem : rexpCarrierHom e a₀ ∈ Set.range (rexpCarrierHom j) := by
        rw [← hcomp]; exact ⟨rexpCarrierHom e₁ a₀, (rexpCarrierHom_comp j e₁ a₀).symm⟩
      obtain ⟨t₁, ht₁⟩ := ht_mem
      obtain ⟨m₁, hm₁⟩ := ha₀_mem
      exact ⟨t₁ - m₁, by rw [map_sub, ht₁, hm₁]⟩
    obtain ⟨u₀, hu₀⟩ := hu₀_mem
    let γ₀ : ValGroup (rexpDclSub A) ⧸ (valMap e₁).range :=
      Submodule.Quotient.mk (valAbs u₀)
    have hspan_top : Submodule.span ℚ ({γ₀} : Set _) = ⊤ := by
      rw [eq_top_iff]
      intro qx _
      obtain ⟨γ, rfl⟩ := Submodule.Quotient.mk_surjective _ qx
      by_cases hγ : γ ∈ (valMap e₁).range
      · rw [(Submodule.Quotient.mk_eq_zero _).mpr hγ]; exact Submodule.zero_mem _
      · obtain ⟨⟨y, hy_pos⟩, rfl⟩ := Quotient.exists_rep γ
        have hyA : rexpCarrierHom j y ∈ rexpDcl A := by
          rw [← range_rexpCarrierHom_rexpDclSubEmb A]; exact ⟨y, rfl⟩
        obtain ⟨k, ψ, a, hψ⟩ :=
          exists_evalTot_of_mem_rexpDcl_insert e t (rexpCarrierHom j y) hyA
        have hy_posK : 0 < rexpCarrierHom j y := by
          simpa only [map_zero] using rexpCarrierHom_strictMono j hy_pos
        have hnotK : valAbs (rexpCarrierHom j y) ∉ (valMap e).range := by
          rintro ⟨γM, hγM⟩
          apply hγ
          refine ⟨γM, valMap_injective j ?_⟩
          change valMap j (valMap e₁ γM) = valMap j (valPos y hy_pos)
          rw [← LinearMap.comp_apply, ← valMap_comp, hcomp, hγM, valMap_valPos,
            valAbs_of_pos hy_posK]
        rw [← hψ] at hnotK
        obtain ⟨a₁, q, ha₁_not, hdiff⟩ :=
          valuation_property_rexp e ψ a t (hψ.symm ▸ hy_posK.ne') hnotK
        -- Ultrametric Miracle: `valAbs (t - ι a₁) = valAbs (t - ι a₀)`.
        have hultra : valAbs (t - rexpCarrierHom e a₁) = valAbs (t - rexpCarrierHom e a₀) := by
          by_cases ha_eq : a₀ = a₁
          · rw [ha_eq]
          · have hdecomp : t - rexpCarrierHom e a₁ =
                (t - rexpCarrierHom e a₀) + rexpCarrierHom e (a₀ - a₁) := by
              rw [map_sub]; ring
            have hm_mem : valAbs (rexpCarrierHom e (a₀ - a₁)) ∈ (valMap e).range :=
              ⟨valAbs (a₀ - a₁), valMap_valAbs e _⟩
            have ht0_ne : t - rexpCarrierHom e a₀ ≠ 0 := fun h ↦ ha₀_not (by
              rw [h]; exact ⟨valAbs 0, by rw [valMap_valAbs, map_zero]⟩)
            have hm_ne : rexpCarrierHom e (a₀ - a₁) ≠ 0 := fun h ↦ ha_eq (sub_eq_zero.mp
              ((rexpCarrierHom_strictMono e).injective (by rwa [map_zero])))
            rcases lt_trichotomy (valAbs (rexpCarrierHom e (a₀ - a₁)))
                (valAbs (t - rexpCarrierHom e a₀)) with hlt | heq | hgt
            · rw [hdecomp, (valAbs_add_eq_left_of_lt ht0_ne hm_ne hlt).2]
            · exact (ha₀_not (heq ▸ hm_mem)).elim
            · rw [hdecomp, add_comm, (valAbs_add_eq_left_of_lt hm_ne ht0_ne hgt).2] at ha₁_not
              exact (ha₁_not hm_mem).elim
        rw [hψ, hultra, ← hu₀, ← valMap_valAbs j u₀, ← valMap_valAbs j y,
          ← map_smul, ← map_sub] at hdiff
        obtain ⟨γM, hγM⟩ := hdiff
        have hsub_mem : valAbs y - q • valAbs u₀ ∈ (valMap e₁).range := by
          refine ⟨γM, valMap_injective j ?_⟩
          rw [← LinearMap.comp_apply, ← valMap_comp, hcomp, hγM]
        have hmk_eq : Submodule.Quotient.mk (p := (valMap e₁).range) (valPos y hy_pos) =
            q • γ₀ := by
          rw [← valAbs_of_pos hy_pos]
          change Submodule.Quotient.mk (p := (valMap e₁).range) (valAbs y) =
            Submodule.Quotient.mk (p := (valMap e₁).range) (q • valAbs u₀)
          rw [Submodule.Quotient.eq]; exact hsub_mem
        change Submodule.Quotient.mk (p := (valMap e₁).range) (valPos y hy_pos) ∈ _
        rw [hmk_eq]
        exact Submodule.smul_mem _ q (Submodule.subset_span (Set.mem_singleton γ₀))
    have hfin : Module.Finite ℚ (ValGroup (rexpDclSub A) ⧸ (valMap e₁).range) :=
      Module.Finite.of_fg_top (by rw [← hspan_top]; exact Submodule.fg_span_singleton γ₀)
    have hrank : Module.finrank ℚ (ValGroup (rexpDclSub A) ⧸ (valMap e₁).range) ≤ 1 := by
      have h1 := finrank_span_le_card (R := ℚ)
        ({γ₀} : Set (ValGroup (rexpDclSub A) ⧸ (valMap e₁).range))
      rw [hspan_top, finrank_top, Set.toFinset_singleton, Finset.card_singleton] at h1
      exact h1
    exact ⟨hfin, hrank⟩

private lemma valGroup_quot_lift {A B : Type*} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] (f : A →ₗ[ℚ] B) {d : ℕ}
    (b : Module.Basis (Fin d) ℚ (B ⧸ f.range)) (v : Fin d → B)
    (hv : ∀ i, Submodule.Quotient.mk (v i) = b i) (x : B) :
    ∃ y : A, f y = x - ∑ i, b.repr (Submodule.Quotient.mk x) i • v i := by
  have hmem : x - ∑ i, b.repr (Submodule.Quotient.mk x) i • v i ∈ f.range := by
    rw [← Submodule.Quotient.eq]
    change Submodule.mkQ f.range x = Submodule.mkQ f.range _
    rw [map_sum]
    conv_lhs => rw [Submodule.mkQ_apply, ← b.sum_repr (Submodule.Quotient.mk x)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Submodule.mkQ_apply, hv i]
  exact hmem

/-- Subadditivity of `ℚ`-rank of value-group quotients under composition of embeddings. -/
public theorem valGroup_quot_comp_le {M₁ M₂ M₃ : Type*}
    [(realExpansion rexpFunctionFamily).Structure M₁]
    [M₁ ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure M₂]
    [M₂ ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure M₃]
    [M₃ ⊨ realExpansionTheory rexpFunctionFamily]
    (e₁ : M₁ ↪[realExpansion rexpFunctionFamily] M₂)
    (e₂ : M₂ ↪[realExpansion rexpFunctionFamily] M₃)
    (h1 : Module.Finite ℚ (ValGroup M₂ ⧸ (valMap e₁).range))
    (h2 : Module.Finite ℚ (ValGroup M₃ ⧸ (valMap e₂).range)) :
    Module.Finite ℚ (ValGroup M₃ ⧸ (valMap (e₂.comp e₁)).range) ∧
      Module.finrank ℚ (ValGroup M₃ ⧸ (valMap (e₂.comp e₁)).range) ≤
        Module.finrank ℚ (ValGroup M₂ ⧸ (valMap e₁).range) +
          Module.finrank ℚ (ValGroup M₃ ⧸ (valMap e₂).range) := by
  classical
  let _ := h1; let _ := h2
  let d₁ := Module.finrank ℚ (ValGroup M₂ ⧸ (valMap e₁).range)
  let d₂ := Module.finrank ℚ (ValGroup M₃ ⧸ (valMap e₂).range)
  let b₁ := Module.finBasis ℚ (ValGroup M₂ ⧸ (valMap e₁).range)
  let b₂ := Module.finBasis ℚ (ValGroup M₃ ⧸ (valMap e₂).range)
  choose v₁ hv₁ using fun i : Fin d₁ ↦
    Submodule.Quotient.mk_surjective (valMap e₁).range (b₁ i)
  choose v₂ hv₂ using fun j : Fin d₂ ↦
    Submodule.Quotient.mk_surjective (valMap e₂).range (b₂ j)
  let Q := ValGroup M₃ ⧸ (valMap (e₂.comp e₁)).range
  let g : Fin d₁ ⊕ Fin d₂ → Q :=
    Sum.elim (fun i ↦ Submodule.Quotient.mk (valMap e₂ (v₁ i)))
      (fun j ↦ Submodule.Quotient.mk (v₂ j))
  have hspan : Submodule.span ℚ (Set.range g) = ⊤ := by
    rw [eq_top_iff]; intro qx _
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ qx
    let c₂ := b₂.repr (Submodule.Quotient.mk x)
    obtain ⟨y, hy⟩ := valGroup_quot_lift (valMap e₂) b₂ v₂ hv₂ x
    let c₁ := b₁.repr (Submodule.Quotient.mk y)
    obtain ⟨z, hz⟩ := valGroup_quot_lift (valMap e₁) b₁ v₁ hv₁ y
    let s : ValGroup M₃ :=
      ∑ j : Fin d₂, c₂ j • v₂ j + ∑ i : Fin d₁, c₁ i • valMap e₂ (v₁ i)
    have hx_eq : x - s = valMap (e₂.comp e₁) z := by
      rw [valMap_comp, LinearMap.comp_apply, hz, map_sub, map_sum]
      simp only [map_smul, hy, s]; abel
    have hmk : Submodule.Quotient.mk (p := (valMap (e₂.comp e₁)).range) x =
        ∑ j : Fin d₂, c₂ j • g (Sum.inr j) +
          ∑ i : Fin d₁, c₁ i • g (Sum.inl i) := by
      have h0 : Submodule.mkQ (valMap (e₂.comp e₁)).range (x - s) = 0 := by
        change Submodule.Quotient.mk _ = 0
        rw [hx_eq, Submodule.Quotient.mk_eq_zero]; exact ⟨z, rfl⟩
      rw [map_sub, map_add, map_sum, map_sum, sub_eq_zero] at h0
      simpa only [map_smul, Submodule.mkQ_apply, g, Sum.elim_inl, Sum.elim_inr] using h0
    rw [hmk]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun j _ ↦ ?_)
      (Submodule.sum_mem _ fun i _ ↦ ?_)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr j, rfl⟩)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
  have hfin : Module.Finite ℚ Q :=
    Module.Finite.of_fg_top (by rw [← hspan]; exact Submodule.fg_span (Set.finite_range g))
  have hrank : Module.finrank ℚ Q ≤ d₁ + d₂ := by
    have h1 := finrank_span_le_card (R := ℚ) (Set.range g)
    rw [hspan, finrank_top] at h1
    refine h1.trans ?_
    have h2 : (Set.range g).toFinset.card ≤ Fintype.card (Fin d₁ ⊕ Fin d₂) := by
      rw [Set.toFinset_range, ← Finset.card_univ]; exact Finset.card_image_le
    simpa only [Fintype.card_sum, Fintype.card_fin] using h2
  exact ⟨hfin, hrank⟩

/-- **Value Group Inequality for `Th(ℝ_rexp)`**: adjoining a finite set `S` of generators to `M`
inside `K` increases the `ℚ`-rank of the value group by at most `S.card`. -/
public theorem finrank_valGroup_quot_rexpDclSub_le {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) (S : Finset (RexpCarrier K)) :
    let A := Set.range (rexpCarrierHom e) ∪ (S : Set (RexpCarrier K))
    let eS : M ↪[realExpansion rexpFunctionFamily] rexpDclSub A :=
      rexpEmbToDclSub e (Set.subset_union_left.trans (subset_rexpDcl A))
    Module.Finite ℚ (ValGroup (rexpDclSub A) ⧸ (valMap eS).range) ∧
      Module.finrank ℚ (ValGroup (rexpDclSub A) ⧸ (valMap eS).range) ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro A eS
    have htop : (valMap eS).range = ⊤ := by
      rw [eq_top_iff]; intro γ _
      obtain ⟨⟨y, hy_pos⟩, rfl⟩ := Quotient.exists_rep γ
      have hy_range : rexpCarrierHom (rexpDclSubEmb A) y ∈ Set.range (rexpCarrierHom e) := by
        have hmem : rexpCarrierHom (rexpDclSubEmb A) y ∈ rexpDcl A := by
          rw [← range_rexpCarrierHom_rexpDclSubEmb A]; exact ⟨y, rfl⟩
        simpa only [A, Finset.coe_empty, Set.union_empty, rexpDcl_range_eq] using hmem
      obtain ⟨m, hm⟩ := hy_range
      have hcomp : (rexpDclSubEmb A).comp eS = e := rexpDclSubEmb_comp_embToDclSub e _
      have hy_eq : rexpCarrierHom eS m = y := by
        apply (rexpCarrierHom_strictMono (rexpDclSubEmb A)).injective
        rw [← rexpCarrierHom_comp, hcomp, hm]
      have hm_pos : 0 < m := by
        have h1 : (0 : RexpCarrier (rexpDclSub A)) < rexpCarrierHom eS m := hy_eq.symm ▸ hy_pos
        rw [← map_zero (rexpCarrierHom eS)] at h1
        exact (rexpCarrierHom_strictMono eS).lt_iff_lt.mp h1
      exact ⟨valPos m hm_pos, by rw [valMap_valPos]; congr 1⟩
    have hsub : Subsingleton (ValGroup (rexpDclSub A) ⧸ (valMap eS).range) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    exact ⟨moduleFinite_of_subsingleton, by rw [Module.finrank_zero_of_subsingleton]; omega⟩
  | @insert t S' htS' ih =>
    intro A eS
    let A' := Set.range (rexpCarrierHom e) ∪ (S' : Set (RexpCarrier K))
    let eS' : M ↪[Lr] rexpDclSub A' :=
      rexpEmbToDclSub e (Set.subset_union_left.trans (subset_rexpDcl A'))
    obtain ⟨hfin', hrank'⟩ := ih
    let e' : rexpDclSub A' ↪[Lr] K := rexpDclSubEmb A'
    let B := insert t (Set.range (rexpCarrierHom e'))
    let step : rexpDclSub A' ↪[Lr] rexpDclSub B :=
      rexpEmbToDclSub e' ((Set.subset_insert t _).trans (subset_rexpDcl B))
    obtain ⟨hfin_step, hrank_step⟩ := valGroup_quot_rexpDclSub_insert_le_one e' t
    have hAB_eq : rexpDcl A = rexpDcl B := by
      have hA_eq : A = insert t A' := by simp only [A, A', Finset.coe_insert, Set.union_insert]
      have hB_eq : B = insert t (rexpDcl A') := by
        simp only [B, e', range_rexpCarrierHom_rexpDclSubEmb]
      rw [hA_eq, hB_eq]
      refine Set.Subset.antisymm (rexpDcl_mono (Set.insert_subset_insert (subset_rexpDcl A'))) ?_
      rw [← rexpDcl_rexpDcl (insert t A')]
      exact rexpDcl_mono (Set.insert_subset (subset_rexpDcl _ (Set.mem_insert t _))
        (rexpDcl_mono (Set.subset_insert t _)))
    let iso : rexpDclSub B ↪[Lr] rexpDclSub A := rexpDclSubInc hAB_eq.symm.subset
    have hstep_comp : (iso.comp step).comp eS' = eS := by
      ext m
      change (rexpDclSubEmb A) (((iso.comp step).comp eS') m) = (rexpDclSubEmb A) (eS m)
      have h1 : (rexpDclSubEmb A) ((iso.comp step) (eS' m)) = e' (eS' m) := by
        change ((rexpDclSubEmb A).comp (iso.comp step)) (eS' m) = _
        have hiso : (rexpDclSubEmb A).comp iso = rexpDclSubEmb B :=
          rexpDclSubEmb_comp_inc hAB_eq.symm.subset
        rw [← Embedding.comp_assoc, hiso, rexpDclSubEmb_comp_embToDclSub]
      have h2 : e' (eS' m) = e m := congrFun (congrArg DFunLike.coe
        (rexpDclSubEmb_comp_embToDclSub e _)) m
      have h3 : (rexpDclSubEmb A) (eS m) = e m := congrFun (congrArg DFunLike.coe
        (rexpDclSubEmb_comp_embToDclSub e _)) m
      exact h1.trans (h2.trans h3.symm)
    have hcomp_step := valGroup_quot_comp_le eS' step hfin' hfin_step
    have hiso_surj : Function.Surjective (valMap iso) := by
      intro γ; obtain ⟨⟨y, hy_pos⟩, rfl⟩ := Quotient.exists_rep γ
      have hyB : y.val.val ∈ rexpDcl B := by
        rw [← hAB_eq]
        have hyA : y.val.val ∈ (rexpDclSub A : Set (RexpCarrier K)) := y.val.property
        rwa [coe_rexpDclSub] at hyA
      let yB : RexpCarrier (rexpDclSub B) := ⟨⟨y.val.val, by
        change y.val.val ∈ (rexpDclSub B : Set (RexpCarrier K))
        rw [coe_rexpDclSub]; exact hyB⟩⟩
      have hyB_eq : rexpCarrierHom iso yB = y :=
        RexpCarrier.ext (by rw [rexpCarrierHom_apply_val]; rfl)
      have hyB_pos : 0 < yB := by
        have h1 : (0 : RexpCarrier (rexpDclSub A)) < rexpCarrierHom iso yB := hyB_eq.symm ▸ hy_pos
        rw [← map_zero (rexpCarrierHom iso)] at h1
        exact (rexpCarrierHom_strictMono iso).lt_iff_lt.mp h1
      exact ⟨valPos yB hyB_pos, by rw [valMap_valPos]; congr 1⟩
    have hiso_top : (valMap iso).range = ⊤ := LinearMap.range_eq_top.mpr hiso_surj
    have hsub_iso : Subsingleton (ValGroup (rexpDclSub A) ⧸ (valMap iso).range) :=
      Submodule.Quotient.subsingleton_iff.mpr hiso_top
    have hfin_iso : Module.Finite ℚ (ValGroup (rexpDclSub A) ⧸ (valMap iso).range) :=
      moduleFinite_of_subsingleton
    have hfinal := valGroup_quot_comp_le (step.comp eS') iso hcomp_step.1 hfin_iso
    rw [← Embedding.comp_assoc, hstep_comp] at hfinal
    refine ⟨hfinal.1, ?_⟩
    have hzero_iso : Module.finrank ℚ (ValGroup (rexpDclSub A) ⧸ (valMap iso).range) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hzero_iso, add_zero] at hfinal
    rw [Finset.card_insert_of_notMem htS']
    exact hfinal.2.trans (hcomp_step.2.trans (Nat.add_le_add hrank' hrank_step))

/-! ### Section 4: Unified Nonsingular `L_rexp`-Polynomial Reflection -/

/-- Evaluation of a parametric `L_rexp`-polynomial `P(a, z, rexp(z_{<s}))` in `RexpCarrier K`. -/
public noncomputable def evalParamRexpPoly {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {p n s : ℕ} (hs : s ≤ n) (P : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ)
    (a : Fin p → RexpCarrier K) (z : Fin n → RexpCarrier K) : RexpCarrier K :=
  MvPolynomial.eval
    (Sum.elim a (Sum.elim z (fun j : Fin s ↦ rexpOp (z (Fin.castLE hs j)))))
    (MvPolynomial.map (rexpRealHom K) P)

/-- Formal `z`-Jacobian matrix of an `L_rexp`-polynomial system `P(a, z, rexp(z_{<s}))` on
`(-1, 1)^s × K^{n - s}`, using `d/dz_j rexp(z_j) = rexp(z_j)` for `j < s`. -/
public noncomputable def rexpPolyJac {p n s : ℕ} (_hs : s ≤ n)
    (P : Fin n → MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) :=
  Matrix.of fun i j ↦
    MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (P i) +
      if hj : j.val < s then
        MvPolynomial.X (Sum.inr (Sum.inr ⟨j.val, hj⟩)) *
          MvPolynomial.pderiv (Sum.inr (Sum.inr ⟨j.val, hj⟩)) (P i)
      else 0

/-- `evalParamRexpPoly` maps the zero polynomial to `0`. -/
@[simp] public lemma evalParamRexpPoly_zero {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {p n s : ℕ} (hs : s ≤ n) (a : Fin p → RexpCarrier K) (z : Fin n → RexpCarrier K) :
    evalParamRexpPoly hs (0 : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) a z = 0 := by
  simp [evalParamRexpPoly]

/-- Unfolding lemma for `evalParamRexpPoly`. -/
public lemma evalParamRexpPoly_def {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {p n s : ℕ} (hs : s ≤ n) (P : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ)
    (a : Fin p → RexpCarrier K) (z : Fin n → RexpCarrier K) :
    evalParamRexpPoly hs P a z =
      MvPolynomial.eval
        (Sum.elim a (Sum.elim z (fun j : Fin s ↦ rexpOp (z (Fin.castLE hs j)))))
        (MvPolynomial.map (rexpRealHom K) P) := by
  rfl

/-- Entry formula for the formal `L_rexp`-polynomial Jacobian `rexpPolyJac`. -/
public lemma rexpPolyJac_apply {p n s : ℕ} (hs : s ≤ n)
    (P : Fin n → MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) (i j : Fin n) :
    rexpPolyJac hs P i j =
      MvPolynomial.pderiv (Sum.inr (Sum.inl j)) (P i) +
        if hj : j.val < s then
          MvPolynomial.X (Sum.inr (Sum.inr ⟨j.val, hj⟩)) *
            MvPolynomial.pderiv (Sum.inr (Sum.inr ⟨j.val, hj⟩)) (P i)
        else 0 := by
  rfl

private noncomputable def rexpPolyTerm {p n s : ℕ} (hs : s ≤ n)
    (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) :
    Lr.Term (Fin (p + n)) :=
  let v : Fin p ⊕ Fin n ⊕ Fin s → Lr.Term (Fin (p + n)) :=
    Sum.elim (fun i ↦ Term.var (Fin.castAdd n i))
      (Sum.elim (fun j ↦ Term.var (Fin.natAdd p j))
        (fun j ↦ reRexpAppTerm (Term.var (Fin.natAdd p (Fin.castLE hs j)))))
  let monTerm (d : Fin p ⊕ Fin n ⊕ Fin s →₀ ℕ) (c : ℝ) : Lr.Term (Fin (p + n)) :=
    reMulTerm rexpFunctionFamily (reConstTerm rexpFunctionFamily c)
      ((Finset.univ : Finset (Fin p ⊕ Fin n ⊕ Fin s)).toList.foldr
        (fun idx acc ↦
          reMulTerm rexpFunctionFamily (rePowTerm rexpFunctionFamily (v idx) (d idx)) acc)
        (reConstTerm rexpFunctionFamily 1))
  Q.support.toList.foldr
    (fun d acc ↦ reAddTerm rexpFunctionFamily (monTerm d (Q.coeff d)) acc)
    (reConstTerm rexpFunctionFamily 0)

private noncomputable def specializeParam {p n s : ℕ}
    (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) (a : Fin p → ℝ) :
    MvPolynomial (Fin n ⊕ Fin s) ℝ :=
  MvPolynomial.aeval (Sum.elim (fun i ↦ MvPolynomial.C (a i)) MvPolynomial.X) Q

private lemma realize_rexpPolyTerm_rc {K : Type*}
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    {p n s : ℕ} (hs : s ≤ n) (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ)
    (a : Fin p → RexpCarrier K) (z : Fin n → RexpCarrier K) :
    (rexpPolyTerm hs Q).realize (Fin.append a z) = evalParamRexpPoly hs Q a z := by
  let env : Fin p ⊕ Fin n ⊕ Fin s → RexpCarrier K :=
    Sum.elim a (Sum.elim z (fun j : Fin s ↦ rexpOp (z (Fin.castLE hs j))))
  let v : Fin p ⊕ Fin n ⊕ Fin s → Lr.Term (Fin (p + n)) :=
    Sum.elim (fun i ↦ Term.var (Fin.castAdd n i))
      (Sum.elim (fun j ↦ Term.var (Fin.natAdd p j))
        (fun j ↦ reRexpAppTerm (Term.var (Fin.natAdd p (Fin.castLE hs j)))))
  have hv : ∀ idx, (v idx).realize (Fin.append a z) = env idx := fun idx ↦ by
    rcases idx with i | j | j <;>
      simp [v, env, Fin.append_left, Fin.append_right, realize_reRexpAppTerm, rc_funMap_rexp]
  have hprod : ∀ (d : Fin p ⊕ Fin n ⊕ Fin s →₀ ℕ)
      (l : List (Fin p ⊕ Fin n ⊕ Fin s)),
      (l.foldr (fun idx acc ↦
          reMulTerm rexpFunctionFamily (rePowTerm rexpFunctionFamily (v idx) (d idx)) acc)
          (reConstTerm rexpFunctionFamily 1)).realize (Fin.append a z) =
        (l.map fun idx ↦ (env idx) ^ (d idx)).prod := fun d l ↦ by
    induction l with
    | nil => simp [realize_reConstTerm, rc_funMap_const]
    | cons x tl ih =>
      simp only [List.foldr_cons, realize_reMulTerm, rc_funMap_mul, realize_rePowTerm_rc,
        hv, ih, List.map_cons, List.prod_cons]
  have hmon : ∀ d : Fin p ⊕ Fin n ⊕ Fin s →₀ ℕ,
      (reMulTerm rexpFunctionFamily (reConstTerm rexpFunctionFamily (Q.coeff d))
        ((Finset.univ : Finset (Fin p ⊕ Fin n ⊕ Fin s)).toList.foldr
          (fun idx acc ↦
            reMulTerm rexpFunctionFamily (rePowTerm rexpFunctionFamily (v idx) (d idx)) acc)
          (reConstTerm rexpFunctionFamily 1))).realize (Fin.append a z) =
        rexpRealHom K (Q.coeff d) * ∏ idx : Fin p ⊕ Fin n ⊕ Fin s, (env idx) ^ (d idx) :=
    fun d ↦ by
      rw [realize_reMulTerm, rc_funMap_mul, realize_reConstTerm, rc_funMap_const, hprod,
        Finset.prod_map_toList]
  have hsum : ∀ l : List (Fin p ⊕ Fin n ⊕ Fin s →₀ ℕ),
      (l.foldr (fun d acc ↦
          reAddTerm rexpFunctionFamily
            (reMulTerm rexpFunctionFamily (reConstTerm rexpFunctionFamily (Q.coeff d))
              ((Finset.univ : Finset (Fin p ⊕ Fin n ⊕ Fin s)).toList.foldr
                (fun idx acc ↦
                  reMulTerm rexpFunctionFamily (rePowTerm rexpFunctionFamily (v idx) (d idx)) acc)
                (reConstTerm rexpFunctionFamily 1))) acc)
          (reConstTerm rexpFunctionFamily 0)).realize (Fin.append a z) =
        (l.map fun d ↦ rexpRealHom K (Q.coeff d) *
          ∏ idx : Fin p ⊕ Fin n ⊕ Fin s, (env idx) ^ (d idx)).sum := by
    intro l
    induction l with
    | nil => simp [realize_reConstTerm, rc_funMap_const]
    | cons d tl ih =>
      simp only [List.foldr_cons, realize_reAddTerm, rc_funMap_add, hmon, ih,
        List.map_cons, List.sum_cons]
  change _ = evalParamRexpPoly hs Q a z
  rw [rexpPolyTerm, hsum, Finset.sum_map_toList, evalParamRexpPoly,
    MvPolynomial.eval_map, MvPolynomial.eval₂_eq']

private lemma realize_rexpPolyTerm_real {p n s : ℕ} (hs : s ≤ n)
    (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) (a : Fin p → ℝ) (z : Fin n → ℝ)
    (hz : ∀ j : Fin s, -1 < z (Fin.castLE hs j) ∧ z (Fin.castLE hs j) < 1) :
    (rexpPolyTerm hs Q).realize (Fin.append a z) = evalExpPoly hs (specializeParam Q a) z := by
  have _ : ℝ ⊨ realExpansionTheory rexpFunctionFamily := by
    rw [realExpansionTheory_def]; infer_instance
  have hreal : ∀ r : ℝ, (RexpCarrier.equiv ℝ) r = rexpRealHom ℝ r := fun r ↦ by
    rw [rexpRealHom_apply]
    exact RexpCarrier.ext (real_funMap_const rexpFunctionFamily r).symm
  have hrexp : ∀ j : Fin s,
      rexpOp (rexpRealHom ℝ (z (Fin.castLE hs j))) =
        rexpRealHom ℝ (Real.exp (z (Fin.castLE hs j))) := fun j ↦ by
    rw [← hreal, ← hreal]
    apply RexpCarrier.ext
    change Structure.funMap (L := Lr)
      (RealExpansionFunc.familySym rexpUnaryFun rexpUnaryFun_mem_rexpFunctionFamily)
      ![z (Fin.castLE hs j)] = Real.exp (z (Fin.castLE hs j))
    exact rexpUnaryFun_of_mem_Icc ⟨(hz j).1.le, (hz j).2.le⟩
  apply (rexpRealHom_strictMono ℝ).injective
  rw [← hreal, ← HomClass.realize_term (RexpCarrier.equiv ℝ)]
  have hcomp : (RexpCarrier.equiv ℝ) ∘ Fin.append a z =
      Fin.append (fun i ↦ rexpRealHom ℝ (a i)) (fun j ↦ rexpRealHom ℝ (z j)) := by
    ext idx; cases idx using Fin.addCases <;> simp [Fin.append_left, Fin.append_right, hreal]
  rw [hcomp, realize_rexpPolyTerm_rc, evalParamRexpPoly, MvPolynomial.eval_map, evalExpPoly_def,
    specializeParam, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂,
    MvPolynomial.hom_eval₂]
  have hcomp_hom : (rexpRealHom ℝ).comp
      ((MvPolynomial.eval (Sum.elim z
        (fun j : Fin s ↦ Real.exp (z ⟨j.val, lt_of_lt_of_le j.isLt hs⟩)))).comp
        (algebraMap ℝ (MvPolynomial (Fin n ⊕ Fin s) ℝ))) = rexpRealHom ℝ := by
    ext r; simp
  rw [hcomp_hom]
  refine congrArg (fun g ↦ MvPolynomial.eval₂ (rexpRealHom ℝ) g Q) (funext fun idx ↦ ?_)
  rcases idx with i | j | j
  · simp
  · simp
  · simp only [Sum.elim_inr, MvPolynomial.eval_X]; exact hrexp j

private lemma totalDegree_specializeParam_le {p n s : ℕ}
    (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) (a : Fin p → ℝ) :
    (specializeParam Q a).totalDegree ≤ Q.totalDegree := by
  rw [specializeParam, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [show (algebraMap ℝ (MvPolynomial (Fin n ⊕ Fin s) ℝ) (Q.coeff d)).totalDegree = 0 from
    MvPolynomial.totalDegree_C _, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have h1 : ∑ idx ∈ d.support,
      ((Sum.elim (fun i ↦ MvPolynomial.C (a i)) MvPolynomial.X idx :
        MvPolynomial (Fin n ⊕ Fin s) ℝ) ^ d idx).totalDegree ≤
      ∑ idx ∈ d.support, d idx := by
    refine Finset.sum_le_sum fun idx _ ↦ ?_
    rcases idx with i | v
    · simp only [Sum.elim_inl, ← map_pow, MvPolynomial.totalDegree_C, Nat.zero_le]
    · simp only [Sum.elim_inr, MvPolynomial.totalDegree_X_pow, le_rfl]
  have hsup : ∑ idx : Fin p ⊕ Fin n ⊕ Fin s,
      ((Sum.elim (fun i ↦ MvPolynomial.C (a i)) MvPolynomial.X idx :
        MvPolynomial (Fin n ⊕ Fin s) ℝ) ^ d idx).totalDegree =
      ∑ idx ∈ d.support,
      ((Sum.elim (fun i ↦ MvPolynomial.C (a i)) MvPolynomial.X idx :
        MvPolynomial (Fin n ⊕ Fin s) ℝ) ^ d idx).totalDegree := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun idx _ hnot ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hnot, pow_zero, MvPolynomial.totalDegree_one]
  rw [hsup]
  exact h1.trans (Finset.le_sup (f := fun m : Fin p ⊕ Fin n ⊕ Fin s →₀ ℕ ↦
    m.sum fun _ e ↦ e) hd)

private lemma specializeParam_pderiv {p n s : ℕ}
    (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) (a : Fin p → ℝ) (v : Fin n ⊕ Fin s) :
    specializeParam (MvPolynomial.pderiv (Sum.inr v) Q) a =
      MvPolynomial.pderiv v (specializeParam Q a) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [specializeParam]
  | add P₁ P₂ ih₁ ih₂ =>
    simp only [specializeParam, map_add] at ih₁ ih₂ ⊢; rw [ih₁, ih₂]
  | mul_X P idx ih =>
    simp only [specializeParam] at ih ⊢
    rcases idx with i | w
    · simp only [Derivation.leibniz, map_mul, MvPolynomial.aeval_X,
        Sum.elim_inl, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne Sum.inl_ne_inr,
        smul_eq_mul, mul_zero, zero_add, ih]
    · by_cases hw : w = v
      · subst hw
        simp only [Derivation.leibniz, map_add, map_mul, MvPolynomial.aeval_X,
          Sum.elim_inr, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one, ih]
      · simp only [Derivation.leibniz, map_mul, MvPolynomial.aeval_X,
          Sum.elim_inr, MvPolynomial.pderiv_X_of_ne (fun h ↦ hw (Sum.inr.inj h)),
          MvPolynomial.pderiv_X_of_ne hw, smul_eq_mul, mul_zero, zero_add, ih]

private lemma evalExpPoly_specializeParam_jacDet {p n s : ℕ} (hs : s ≤ n)
    (P : Fin n → MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ)
    (a : Fin p → ℝ) (z : Fin n → ℝ) :
    evalExpPoly hs (specializeParam (rexpPolyJac hs P).det a) z =
      (expJacobian hs (fun i ↦ specializeParam (P i) a) z).det := by
  rw [evalExpPoly_def]
  let g : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ →+* MvPolynomial (Fin n ⊕ Fin s) ℝ :=
    (MvPolynomial.aeval (R := ℝ)
      (Sum.elim (fun i ↦ MvPolynomial.C (a i)) MvPolynomial.X)).toRingHom
  have hmap : specializeParam (rexpPolyJac hs P).det a =
      ((rexpPolyJac hs P).map (specializeParam · a)).det := g.map_det (rexpPolyJac hs P)
  have hadd : ∀ Q₁ Q₂,
      specializeParam (Q₁ + Q₂) a = specializeParam Q₁ a + specializeParam Q₂ a :=
    fun Q₁ Q₂ ↦ g.map_add Q₁ Q₂
  have hmul : ∀ Q₁ Q₂,
      specializeParam (Q₁ * Q₂) a = specializeParam Q₁ a * specializeParam Q₂ a :=
    fun Q₁ Q₂ ↦ g.map_mul Q₁ Q₂
  rw [hmap, RingHom.map_det]
  congr 1; ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, rexpPolyJac, Matrix.of_apply,
    expJacobian_def, partialExpPoly_def, evalExpPoly_def]
  congr 1; rw [hadd, specializeParam_pderiv]; congr 1
  split_ifs with hj
  · rw [hmul, specializeParam_pderiv]; congr 1
    simp only [specializeParam, MvPolynomial.aeval_X, Sum.elim_inr]
  · exact g.map_zero

private def allsFormula {L : Language} {α : Type*} :
    ∀ {m : ℕ}, L.BoundedFormula α m → L.Formula α
  | 0, φ => φ
  | _ + 1, φ => allsFormula φ.all

private lemma realize_allsFormula {L : Language} {M : Type*} [L.Structure M] {α : Type*} :
    ∀ {m : ℕ} (φ : L.BoundedFormula α m) (v : α → M),
      (allsFormula φ).Realize v ↔ ∀ xs : Fin m → M, φ.Realize v xs
  | 0, φ, v => by
    simp only [allsFormula, Formula.Realize]
    exact ⟨fun h _ ↦ by convert h, fun h ↦ h default⟩
  | m + 1, φ, v => by
    rw [allsFormula, realize_allsFormula φ.all v]
    exact ⟨fun h xs ↦ by
        rw [← Fin.snoc_init_self xs]; exact h (Fin.init xs) (xs (Fin.last m)),
      fun h xs x ↦ h (Fin.snoc xs x)⟩

private def bigOrFin {L : Language} {α : Type*} {n : ℕ} :
    ∀ {N : ℕ}, (Fin N → L.BoundedFormula α n) → L.BoundedFormula α n
  | 0, _ => ⊥
  | _ + 1, f => f 0 ⊔ bigOrFin (fun i ↦ f i.succ)

private lemma realize_bigOrFin {L : Language} {M : Type*} [L.Structure M] {α : Type*} {n : ℕ} :
    ∀ {N : ℕ} (f : Fin N → L.BoundedFormula α n) (v : α → M) (xs : Fin n → M),
      (bigOrFin f).Realize v xs ↔ ∃ i : Fin N, (f i).Realize v xs
  | 0, _, _, _ => by simp [bigOrFin]
  | _ + 1, f, v, xs => by
    simp only [bigOrFin, BoundedFormula.realize_sup, realize_bigOrFin]
    exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩),
      fun ⟨i, hi⟩ ↦ Fin.cases (motive := fun j ↦ (f j).Realize v xs → _)
        (fun h0 ↦ Or.inl h0) (fun j hj ↦ Or.inr ⟨j, hj⟩) i hi⟩

private noncomputable def exAppendFormula {p q : ℕ} (φ : Lr.Formula (Fin (p + q))) :
    Lr.Formula (Fin p) :=
  exsFormula (BoundedFormula.unshiftFormula
    (φ.subst (Fin.addCases (fun i ↦ Term.var (Sum.inl i)) (fun k ↦ Term.var (Sum.inr k)))))

private lemma realize_exAppendFormula {P₀ : Type*} [Lr.Structure P₀] {p q : ℕ}
    (φ : Lr.Formula (Fin (p + q))) (aP : Fin p → P₀) :
    (exAppendFormula φ).Realize aP ↔ ∃ cP : Fin q → P₀, φ.Realize (Fin.append aP cP) := by
  dsimp only [exAppendFormula]; rw [realize_exsFormula]
  refine exists_congr fun cP ↦ ?_
  rw [BoundedFormula.realize_unshiftFormula, Formula.Realize, BoundedFormula.realize_subst]
  have harg : (fun idx : Fin (p + q) ↦
      (Fin.addCases (motive := fun _ ↦ Lr.Term (Fin p ⊕ Fin q))
        (fun i ↦ Term.var (Sum.inl i)) (fun k ↦ Term.var (Sum.inr k)) idx).realize
        (Sum.elim aP cP)) = Fin.append aP cP := by
    ext idx; cases idx using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  change φ.Realize _ ↔ _; rw [harg]

private noncomputable def allSentence {p : ℕ} (φ : Lr.Formula (Fin p)) : Lr.Sentence :=
  allsFormula (BoundedFormula.unshiftFormula
    (φ.relabel (fun i : Fin p ↦ (Sum.inr i : Empty ⊕ Fin p))))

private lemma realize_allSentence {P₀ : Type*} [Lr.Structure P₀] {p : ℕ}
    (φ : Lr.Formula (Fin p)) :
    P₀ ⊨ allSentence φ ↔ ∀ aP : Fin p → P₀, φ.Realize aP := by
  dsimp only [allSentence]; rw [Sentence.Realize, realize_allsFormula]
  exact forall_congr' fun aP ↦ by
    rw [BoundedFormula.realize_unshiftFormula, Formula.realize_relabel]; rfl

private lemma realize_liftRexpPolyTerm {A : Type*} [Lr.Structure A] {p q n s : ℕ} (hs : s ≤ n)
    (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) (aA : Fin p → A) (cA : Fin q → A)
    (zA : Fin n → A) :
    ((rexpPolyTerm hs Q).relabel (Fin.addCases (fun i ↦ Sum.inl (Fin.castAdd q i))
        (fun j ↦ Sum.inr j))).realize (Sum.elim (Fin.append aA cA) zA) =
      (rexpPolyTerm hs Q).realize (Fin.append aA zA) := by
  simp only [Term.realize_relabel]; congr 1
  ext idx; cases idx using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]

/-- **Unified Nonsingular `L_rexp`-Polynomial Reflection**:
for any `L_rexp`-embedding `e : M ↪[L_rexp] K` between models of `Th(ℝ_rexp)` and any square
`L_rexp`-polynomial system `P(a, z, rexp(z_{<s})) = 0` (`s ≤ n`) with parameters `a ∈ M^p`,
every nonsingular solution `z ∈ (-1, 1)^s × K^{n - s}` lies in `M^n`. -/
public theorem exists_mem_range_of_nonsingular_rexpPoly_system {M K : Type*}
    [(realExpansion rexpFunctionFamily).Structure M] [M ⊨ realExpansionTheory rexpFunctionFamily]
    [(realExpansion rexpFunctionFamily).Structure K] [K ⊨ realExpansionTheory rexpFunctionFamily]
    (e : M ↪[realExpansion rexpFunctionFamily] K) {p n s : ℕ} (hs : s ≤ n)
    (P : Fin n → MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ)
    (a : Fin p → RexpCarrier M) (z : Fin n → RexpCarrier K)
    (hopen : ∀ j : Fin s, -1 < z (Fin.castLE hs j) ∧ z (Fin.castLE hs j) < 1)
    (hzero : ∀ i : Fin n, evalParamRexpPoly hs (P i) (fun k ↦ rexpCarrierHom e (a k)) z = 0)
    (hdet : evalParamRexpPoly hs (rexpPolyJac hs P).det
      (fun k ↦ rexpCarrierHom e (a k)) z ≠ 0) :
    ∃ c : Fin n → RexpCarrier M, (fun j ↦ rexpCarrierHom e (c j)) = z := by
  classical
  let d : ℕ := Finset.univ.sup fun i : Fin n ↦ (P i).totalDegree
  obtain ⟨B, hB⟩ := exists_khovanskii_nonsingular_bound n s d hs
  let eIdx : Fin B × Fin n ≃ Fin (B * n) := finProdFinEquiv
  let liftT (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) :
      Lr.Term (Fin (p + B * n) ⊕ Fin n) :=
    (rexpPolyTerm hs Q).relabel (Fin.addCases (fun i ↦ Sum.inl (Fin.castAdd (B * n) i))
      (fun j ↦ Sum.inr j))
  let vz (j : Fin n) : Lr.Term (Fin (p + B * n) ⊕ Fin n) := Term.var (Sum.inr j)
  let vc (u : Fin B) (j : Fin n) : Lr.Term (Fin (p + B * n) ⊕ Fin n) :=
    Term.var (Sum.inl (Fin.natAdd p (eIdx (u, j))))
  let cm1 : Lr.Term (Fin (p + B * n) ⊕ Fin n) := reConstTerm rexpFunctionFamily (-1)
  let c0 : Lr.Term (Fin (p + B * n) ⊕ Fin n) := reConstTerm rexpFunctionFamily 0
  let c1 : Lr.Term (Fin (p + B * n) ⊕ Fin n) := reConstTerm rexpFunctionFamily 1
  let sysB : Lr.BoundedFormula (Fin (p + B * n)) n :=
    bigAndFin (fun j : Fin s ↦
      reLtForm rexpFunctionFamily cm1 (vz (Fin.castLE hs j)) ⊓
      reLtForm rexpFunctionFamily (vz (Fin.castLE hs j)) c1) ⊓
    bigAndFin (fun i : Fin n ↦ (liftT (P i)).bdEqual c0) ⊓
    ∼((liftT (rexpPolyJac hs P).det).bdEqual c0)
  let eqCover : Lr.BoundedFormula (Fin (p + B * n)) n :=
    bigOrFin fun u : Fin B ↦ bigAndFin fun j : Fin n ↦ (vz j).bdEqual (vc u j)
  let coverForm : Lr.Formula (Fin (p + B * n)) := allsFormula (sysB ⟹ eqCover)
  have hlift_real : ∀ (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ) (aR : Fin p → ℝ)
      (cR : Fin (B * n) → ℝ) (zR : Fin n → ℝ),
      (liftT Q).realize (Sum.elim (Fin.append aR cR) zR) =
        (rexpPolyTerm hs Q).realize (Fin.append aR zR) := fun Q aR cR zR ↦
    realize_liftRexpPolyTerm hs Q aR cR zR
  have hlift_rc : ∀ (Q : MvPolynomial (Fin p ⊕ Fin n ⊕ Fin s) ℝ)
      (aP : Fin p → RexpCarrier K) (cP : Fin (B * n) → RexpCarrier K)
      (zP : Fin n → RexpCarrier K),
      (liftT Q).realize (Sum.elim (Fin.append aP cP) zP) = evalParamRexpPoly hs Q aP zP := by
    intro Q aP cP zP; rw [realize_liftRexpPolyTerm, realize_rexpPolyTerm_rc]
  have hcover_real : ∀ (aR : Fin p → ℝ) (cR : Fin (B * n) → ℝ),
      coverForm.Realize (Fin.append aR cR) ↔
        ∀ zR : Fin n → ℝ,
          ((∀ j : Fin s, -1 < zR (Fin.castLE hs j) ∧ zR (Fin.castLE hs j) < 1) ∧
            (∀ i : Fin n, (rexpPolyTerm hs (P i)).realize (Fin.append aR zR) = 0) ∧
            (rexpPolyTerm hs (rexpPolyJac hs P).det).realize (Fin.append aR zR) ≠ 0) →
          ∃ u : Fin B, ∀ j : Fin n, zR j = cR (eIdx (u, j)) := fun aR cR ↦ by
    dsimp only [coverForm]
    rw [realize_allsFormula]
    refine forall_congr' fun zR ↦ ?_
    simp only [sysB, eqCover, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_bigAndFin,
      realize_bigOrFin, realize_reLtForm, realize_reConstTerm, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, real_funMap_const, real_relMap_le, not_le,
      Fin.append_right, vz, vc, cm1, c0, c1, hlift_real, and_assoc]
  have hcover_K : ∀ (aP : Fin p → RexpCarrier K) (cP : Fin (B * n) → RexpCarrier K),
      coverForm.Realize (Fin.append aP cP) ↔
        ∀ zP : Fin n → RexpCarrier K,
          ((∀ j : Fin s, -1 < zP (Fin.castLE hs j) ∧ zP (Fin.castLE hs j) < 1) ∧
            (∀ i : Fin n, evalParamRexpPoly hs (P i) aP zP = 0) ∧
            evalParamRexpPoly hs (rexpPolyJac hs P).det aP zP ≠ 0) →
          ∃ u : Fin B, ∀ j : Fin n, zP j = cP (eIdx (u, j)) := fun aP cP ↦ by
    dsimp only [coverForm]
    rw [realize_allsFormula]
    refine forall_congr' fun zP ↦ ?_
    simp only [sysB, eqCover, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_not, BoundedFormula.realize_bdEqual, realize_bigAndFin,
      realize_bigOrFin, realize_reLtForm, realize_reConstTerm, Term.realize_var,
      Sum.elim_inl, Sum.elim_inr, rc_funMap_const, map_neg, map_zero, map_one,
      rc_relMap_le, not_le, Fin.append_right, vz, vc, cm1, c0, c1, hlift_rc, and_assoc]
  let sent : Lr.Sentence := allSentence (exAppendFormula coverForm)
  have hsent_real : ℝ ⊨ sent := by
    rw [realize_allSentence]
    intro aR
    rw [realize_exAppendFormula]
    let Z : Set (Fin n → ℝ) :=
      {zR | (∀ j : Fin s, -1 < zR (Fin.castLE hs j) ∧ zR (Fin.castLE hs j) < 1) ∧
        (∀ i : Fin n, (rexpPolyTerm hs (P i)).realize (Fin.append aR zR) = 0) ∧
        (rexpPolyTerm hs (rexpPolyJac hs P).det).realize (Fin.append aR zR) ≠ 0}
    let Pa : Fin n → MvPolynomial (Fin n ⊕ Fin s) ℝ := fun i ↦ specializeParam (P i) aR
    have hPa_deg : ∀ i, (Pa i).totalDegree ≤ d := fun i ↦
      (totalDegree_specializeParam_le (P i) aR).trans
        (Finset.le_sup (f := fun j : Fin n ↦ (P j).totalDegree) (Finset.mem_univ i))
    obtain ⟨hZbig_fin, hZbig_card⟩ := hB Pa hPa_deg
    have hZ_sub : Z ⊆ {zR | (∀ i, evalExpPoly hs (Pa i) zR = 0) ∧
        (expJacobian hs Pa zR).det ≠ 0} := by
      intro zR ⟨hopenR, hzeroR, hdetR⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [← realize_rexpPolyTerm_real hs (P i) aR zR hopenR]; exact hzeroR i
      · rw [← evalExpPoly_specializeParam_jacDet hs P aR zR,
          ← realize_rexpPolyTerm_real hs (rexpPolyJac hs P).det aR zR hopenR]
        exact hdetR
    have hZ_fin : Z.Finite := hZbig_fin.subset hZ_sub
    have hZ_card : Z.ncard ≤ B := (Set.ncard_le_ncard hZ_sub hZbig_fin).trans hZbig_card
    by_cases hZ_empty : Z = ∅
    · refine ⟨0, (hcover_real aR 0).mpr fun zR hzR ↦ ?_⟩
      have : zR ∈ Z := hzR
      rw [hZ_empty] at this
      exact this.elim
    · obtain ⟨z₀, hz₀⟩ := Set.ne_empty_iff_nonempty.mp hZ_empty
      let Zfs : Finset (Fin n → ℝ) := hZ_fin.toFinset
      have hZfs_card : Zfs.card ≤ B := by
        rwa [← Set.ncard_eq_toFinset_card Z hZ_fin]
      let eZ : Fin Zfs.card ≃ Zfs := (Fintype.equivFinOfCardEq (Fintype.card_coe Zfs)).symm
      let pick : Fin B → Fin n → ℝ := fun u ↦
        if hu : u.val < Zfs.card then (eZ ⟨u.val, hu⟩).val else z₀
      let cR : Fin (B * n) → ℝ := fun idx ↦ pick (eIdx.symm idx).1 (eIdx.symm idx).2
      refine ⟨cR, (hcover_real aR cR).mpr fun zR hzR ↦ ?_⟩
      have hzZfs : zR ∈ Zfs := hZ_fin.mem_toFinset.mpr hzR
      let k := eZ.symm ⟨zR, hzZfs⟩
      refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hZfs_card⟩, fun j ↦ ?_⟩
      simp only [cR, Equiv.symm_apply_apply, pick, k.isLt, ↓reduceDIte]
      have h1 : (eZ k).val = zR := congrArg Subtype.val (eZ.apply_symm_apply ⟨zR, hzZfs⟩)
      exact (congrFun h1 j).symm
  -- Transfer `sent` from `ℝ` to `RexpCarrier M`, then use `M ≺_{L_rexp} K`.
  have hsent_M : RexpCarrier M ⊨ sent :=
    Theory.realize_sentence_of_mem (realExpansionTheory rexpFunctionFamily) hsent_real
  obtain ⟨c, hcM⟩ :=
    (realize_exAppendFormula coverForm a).mp ((realize_allSentence _).mp hsent_M a)
  have hcK : coverForm.Realize (Fin.append (fun k ↦ rexpCarrierHom e (a k))
      (fun idx ↦ rexpCarrierHom e (c idx))) := by
    have hfn : (fun idx : Fin (p + B * n) ↦ rexpCarrierHom e (Fin.append a c idx)) =
        Fin.append (fun k ↦ rexpCarrierHom e (a k)) (fun idx ↦ rexpCarrierHom e (c idx)) := by
      ext idx
      cases idx using Fin.addCases with
      | left i => simp [Fin.append_left]
      | right k => simp [Fin.append_right]
    rw [← hfn]
    exact (rexpCarrierHom_realize_iff e coverForm (Fin.append a c)).mpr hcM
  obtain ⟨u, hu⟩ := ((hcover_K _ _).mp hcK) z ⟨hopen, hzero, hdet⟩
  exact ⟨fun j ↦ c (eIdx (u, j)), funext fun j ↦ (hu j).symm⟩

end Real
