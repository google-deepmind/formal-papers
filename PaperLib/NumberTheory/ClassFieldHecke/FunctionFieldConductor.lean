/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.RingTheory.ClassGroup.Basic
public import TauCeti.FieldTheory.FunctionField.AffineModel.Prime
public import TauCeti.FieldTheory.FunctionField.Place.Approximation
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.AffineClassNumber
public import TauCeti.NumberTheory.LocalField.UnitFiltration.Graded
public import TauCeti.NumberTheory.LocalField.Units.Decomposition
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldHecke
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdele
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldLocal
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldRay
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldSupport

import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.RingTheory.DedekindDomain.Factorization

/-!
# Idelic Hecke Characters of Global Function Fields: Conductors and Ideal Characters

Local components, congruence open subgroups, conductor exponents, full conductor divisors, finite
conductors, weak approximation in completions, and the forward direction of the idelic-to-ideal
correspondence for global function fields $K / \mathbb{F}_q$.

The converse bijection, extensions from $P(\mathfrak{f})$ to $I(\mathfrak{f})$, place values,
and norm-twist reduction live in `FunctionFieldIdelic.lean`.

## Main declarations

* `TauCeti.FunctionField.localComponent`,
  `TauCeti.FunctionField.continuous_ofPlaceCompletionUnits`,
  `TauCeti.FunctionField.continuous_localComponent`, `TauCeti.FunctionField.IsIdelicHeckeChar`.
* `TauCeti.FunctionField.isOpen_ideleCongruenceSubgroup`,
  `TauCeti.FunctionField.exists_finset_ker_basicOpen_of_continuous`.
* `TauCeti.FunctionField.localCharConductorExp`, `TauCeti.FunctionField.localConductorExp`,
  `TauCeti.FunctionField.IsUnramifiedAt`, `TauCeti.FunctionField.conductorDivisor`,
  `TauCeti.FunctionField.degree_conductorDivisor`,
  `TauCeti.FunctionField.idelic_eq_prod_localComponent`,
  `TauCeti.FunctionField.exists_principal_mul_mem_unitFiltration`.
* `TauCeti.FunctionField.finiteConductor`, `TauCeti.FunctionField.ideleToCoprimeFracIdeal`,
  `TauCeti.FunctionField.heckeIdealCharOfIdelic`,
  `TauCeti.FunctionField.heckeIdealCharOfIdelic_prime`,
  `TauCeti.FunctionField.heckeIdealCharOfIdelic_principal`,
  `TauCeti.FunctionField.exists_dirichletChar_of_idelic`.
-/

@[expose] public section

open TauCeti IsDedekindDomain Filter Topology
open scoped nonZeroDivisors BigOperators WithZero ValuativeRel RestrictedProduct

namespace TauCeti.FunctionField

/-! ### Local components, conductors, and idelic decomposition -/

section IdelicBasics

variable {Fq K : Type*} [Field Fq] [Field K] [Algebra Fq K]

@[simp, grind =] lemma coe_ideleCoordUnit (P : Place Fq K) (z : FunctionFieldIdeleGroup Fq K) :
    ((ideleCoordUnit P z : P.Completionˣ) : P.Completion) = z.val P := rfl

@[simp] lemma ideleCoordUnit_principal (hK : IsFunctionField Fq K) (P : Place Fq K) (α : Kˣ) :
    ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α) =
      Units.map P.completionEmbedding.toMonoidHom α := Units.ext rfl

lemma continuous_ideleCoordUnit (P : Place Fq K) :
    Continuous (ideleCoordUnit (k := Fq) (F := K) P) :=
  Units.continuous_iff.mpr
    ⟨(RestrictedProduct.continuous_eval P).comp Units.continuous_val, by
      have hinv : (fun z : FunctionFieldIdeleGroup Fq K ↦
          (((ideleCoordUnit P z)⁻¹ : P.Completionˣ) : P.Completion)) =
          (fun z : FunctionFieldIdeleGroup Fq K ↦ (z⁻¹ : FunctionFieldIdeleGroup Fq K).val P) := by
        ext z
        exact mul_left_cancel₀ (ideleCoordUnit P z).ne_zero (by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
          exact (congrArg (fun a : FunctionFieldAdeleRing Fq K ↦ a P) z.val_inv).symm)
      rw [hinv]
      exact (RestrictedProduct.continuous_eval P).comp Units.continuous_coe_inv⟩

private lemma isOpen_completionIntegers (P : Place Fq K) :
    IsOpen (P.completionPlace.integers : Set P.Completion) := by
  convert Valued.isOpen_valuationSubring P.Completion
  ext x; simp [Place.mem_integers_iff, Valuation.mem_valuationSubring_iff]

lemma ord_eq_zero_of_idele_mem_integers {P : Place Fq K}
    {y : FunctionFieldIdeleGroup Fq K}
    (h1 : y.val P ∈ P.completionPlace.integers) (h2 : y⁻¹.val P ∈ P.completionPlace.integers) :
    P.completionPlace.ord (y.val P) = 0 := by
  have ha := P.completionPlace.mem_integers_iff_ord_nonneg.mp h1
  have hb := P.completionPlace.mem_integers_iff_ord_nonneg.mp h2
  have hm : ((ideleCoordUnit P y : P.Completionˣ) : P.Completion) *
      ((ideleCoordUnit P y⁻¹ : P.Completionˣ) : P.Completion) = 1 :=
    congrArg (fun a : FunctionFieldAdeleRing Fq K ↦ a P) y.val_inv
  have hsum := P.completionPlace.ord_mul (ideleCoordUnit P y).ne_zero (ideleCoordUnit P y⁻¹).ne_zero
  rw [hm, P.completionPlace.ord_one, coe_ideleCoordUnit, coe_ideleCoordUnit] at hsum; omega

/-- Local component $\xi_P = \xi \circ \iota_P : K_P^\times \to^* \mathbb{T}$ of an idelic
character. -/
noncomputable def localComponent (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) :
    P.Completionˣ →* Circle :=
  ξ.comp (ofPlaceCompletionUnits P)

lemma localComponent_def (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) :
    localComponent ξ P = ξ.comp (ofPlaceCompletionUnits P) := rfl

@[simp, grind =] lemma localComponent_apply (ξ : FunctionFieldIdeleGroup Fq K →* Circle)
    (P : Place Fq K) (u : P.Completionˣ) :
    localComponent ξ P u = ξ (ofPlaceCompletionUnits P u) := rfl

/-- Continuity of the single-place inclusion `ofPlaceCompletionUnits P`. -/
theorem continuous_ofPlaceCompletionUnits (P : Place Fq K) :
    Continuous (ofPlaceCompletionUnits (k := Fq) (F := K) P) := by
  classical
  have hS : cofinite ≤ 𝓟 ({P}ᶜ : Set (Place Fq K)) :=
    Filter.le_principal_iff.mpr (Filter.mem_cofinite.mpr (by simp))
  let inc := RestrictedProduct.inclusion (fun Q : Place Fq K ↦ Q.Completion)
    (fun Q : Place Fq K ↦ Q.completionPlace.integers) hS
  let f : P.Completion → Πʳ Q : Place Fq K, [Q.Completion, Q.completionPlace.integers]_[𝓟 {P}ᶜ] :=
    fun x ↦ ⟨fun Q ↦ if h : Q = P then h ▸ x else 1, by
      simp only [Filter.eventually_principal, Set.mem_compl_iff, Set.mem_singleton_iff]
      intro Q hQP; rw [dite_eq_right hQP]; exact one_mem _⟩
  have hf_cont : Continuous f := by
    rw [RestrictedProduct.continuous_rng_of_principal_iff_forall]
    intro Q; change Continuous fun x : P.Completion ↦ if h : Q = P then h ▸ x else 1
    by_cases hQP : Q = P
    · subst hQP; simp only [↓reduceDIte]; exact continuous_id
    · simp only [dite_eq_right hQP]; exact continuous_const
  have hrp : Continuous (fun x : P.Completion ↦
      RestrictedProduct.mulSingle (fun Q : Place Fq K ↦ Q.completionPlace.integers) P x) := by
    have heq : (fun x : P.Completion ↦
        RestrictedProduct.mulSingle (fun Q : Place Fq K ↦ Q.completionPlace.integers) P x) =
        inc ∘ f := by
      ext x Q; by_cases hQP : Q = P
      · subst hQP
        rw [RestrictedProduct.mulSingle_eq_same (fun R : Place Fq K ↦ R.completionPlace.integers)
          Q x, Function.comp_apply, RestrictedProduct.inclusion_apply]; simp [f]
      · rw [RestrictedProduct.mulSingle_eq_of_ne (fun R : Place Fq K ↦ R.completionPlace.integers)
          x hQP, Function.comp_apply, RestrictedProduct.inclusion_apply]; simp [f, hQP]
    rw [heq]; exact (RestrictedProduct.continuous_inclusion hS).comp hf_cont
  refine Units.continuous_iff.mpr ⟨hrp.comp Units.continuous_val, ?_⟩
  have hinv : (fun u : P.Completionˣ ↦ ((ofPlaceCompletionUnits P u)⁻¹).val) =
      (fun x : P.Completion ↦
        RestrictedProduct.mulSingle (fun Q : Place Fq K ↦ Q.completionPlace.integers) P x) ∘
          (fun u : P.Completionˣ ↦ ((u⁻¹ : P.Completionˣ) : P.Completion)) := by
    ext u Q; change ((ofPlaceCompletionUnits P u)⁻¹).val Q = _; rw [← map_inv]; rfl
  rw [hinv]; exact hrp.comp (Units.continuous_val.comp continuous_inv)

lemma continuous_localComponent {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ)
    (P : Place Fq K) : Continuous (localComponent ξ P) :=
  hξ.comp (continuous_ofPlaceCompletionUnits P)

/-- An idelic Hecke character is a continuous character $\mathbb{A}_K^\times \to^* \mathbb{T}$
trivial on $K^\times$. -/
def IsIdelicHeckeChar (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : Prop :=
  Continuous ξ ∧ ∀ α : Kˣ, ξ (functionFieldPrincipalIdeleHom hK α) = 1

lemma isIdelicHeckeChar_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    IsIdelicHeckeChar hK ξ ↔
      Continuous ξ ∧ ∀ α : Kˣ, ξ (functionFieldPrincipalIdeleHom hK α) = 1 := Iff.rfl

lemma IsIdelicHeckeChar.continuous {hK : IsFunctionField Fq K}
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ) :
    Continuous ξ := hξ.1

lemma IsIdelicHeckeChar.map_principal {hK : IsFunctionField Fq K}
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ) (α : Kˣ) :
    ξ (functionFieldPrincipalIdeleHom hK α) = 1 := hξ.2 α

/-- Basic congruence open subgroup $U_{S, m} \le \mathbb{A}_K^\times$ is open. -/
theorem isOpen_ideleCongruenceSubgroup [Finite Fq] (hK : IsFunctionField Fq K)
    (S : Finset (Place Fq K)) (m : Place Fq K → ℕ) :
    IsOpen {y : FunctionFieldIdeleGroup Fq K |
      (∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
        ideleCoordUnit P y ∈ unitFiltration P.Completion (m P)) ∧
      (∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers)} := by
  have hemb := RestrictedProduct.isOpenEmbedding_structureMap
    (R := fun P : Place Fq K ↦ P.Completion)
    (A := fun P : Place Fq K ↦ P.completionPlace.integers) isOpen_completionIntegers
  have hint_open : IsOpen {y : FunctionFieldIdeleGroup Fq K |
      ∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers} := by
    have heq : {y : FunctionFieldIdeleGroup Fq K |
        ∀ P, y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers} =
        ((fun y : FunctionFieldIdeleGroup Fq K ↦ y.val) ⁻¹'
          Set.range (RestrictedProduct.structureMap (fun P : Place Fq K ↦ P.Completion)
            (fun P : Place Fq K ↦ P.completionPlace.integers) cofinite)) ∩
        ((fun y : FunctionFieldIdeleGroup Fq K ↦ y⁻¹.val) ⁻¹'
          Set.range (RestrictedProduct.structureMap (fun P : Place Fq K ↦ P.Completion)
            (fun P : Place Fq K ↦ P.completionPlace.integers) cofinite)) := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
      exact ⟨fun h ↦ ⟨⟨fun P ↦ ⟨y.val P, (h P).1⟩, Subtype.ext (funext fun _ ↦ rfl)⟩,
          ⟨fun P ↦ ⟨y⁻¹.val P, (h P).2⟩, Subtype.ext (funext fun _ ↦ rfl)⟩⟩,
        fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ P ↦
          ⟨by have h : ((a P : P.completionPlace.integers) : P.Completion) = y.val P :=
                congrArg (fun x : FunctionFieldAdeleRing Fq K ↦ x P) ha
              rw [← h]; exact (a P).property,
           by have h : ((b P : P.completionPlace.integers) : P.Completion) = y⁻¹.val P :=
                congrArg (fun x : FunctionFieldAdeleRing Fq K ↦ x P) hb
              rw [← h]; exact (b P).property⟩⟩
    rw [heq]
    exact (hemb.isOpen_range.preimage Units.continuous_val).inter
      (hemb.isOpen_range.preimage Units.continuous_coe_inv)
  have hS_open : IsOpen {y : FunctionFieldIdeleGroup Fq K |
      ∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
        ideleCoordUnit P y ∈ unitFiltration P.Completion (m P)} := by
    rw [show {y : FunctionFieldIdeleGroup Fq K |
        ∀ P ∈ S, let _ := isNonarchimedeanLocalField_completion hK P
          ideleCoordUnit P y ∈ unitFiltration P.Completion (m P)} =
        ⋂ P ∈ S, ideleCoordUnit P ⁻¹' (by
          let _ := isNonarchimedeanLocalField_completion hK P
          exact (unitFiltration P.Completion (m P) : Set P.Completionˣ)) by ext y; simp]
    exact S.finite_toSet.isOpen_biInter fun P _ ↦ by
      let _ := isNonarchimedeanLocalField_completion hK P
      exact (isOpen_unitFiltration (K := P.Completion) (m P)).preimage (continuous_ideleCoordUnit P)
  exact hS_open.inter hint_open

/-- Every continuous idele character is trivial on an open basic subgroup. -/
theorem exists_finset_ker_basicOpen_of_continuous {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : Continuous ξ) :
    ∃ S₀ : Finset (Place Fq K), ∀ y : FunctionFieldIdeleGroup Fq K,
      (∀ P ∈ S₀, (y.val P) = 1) →
      (∀ P ∉ S₀, (y.val P) ∈ P.completionPlace.integers ∧
        (y⁻¹.val P) ∈ P.completionPlace.integers) →
      ξ y = 1 := by
  classical
  have hUcircle : {z : Circle | ‖(z : ℂ) - 1‖ < 1} ∈ 𝓝 (1 : Circle) :=
    (isOpen_lt ((continuous_subtypeVal.sub continuous_const).norm) continuous_const).mem_nhds
      (show ‖((1 : Circle) : ℂ) - 1‖ < 1 by simp)
  let ιMap : (Π P : Place Fq K, P.completionPlace.integers) → FunctionFieldAdeleRing Fq K :=
    RestrictedProduct.structureMap _ _ cofinite
  have hemb := RestrictedProduct.isOpenEmbedding_structureMap
    (R := fun P : Place Fq K ↦ P.Completion)
    (A := fun P : Place Fq K ↦ P.completionPlace.integers) isOpen_completionIntegers
  let unitSubHom : (Π P : Place Fq K, (P.completionPlace.integers.toSubring)ˣ) →*
      FunctionFieldIdeleGroup Fq K :=
    { toFun := fun u ↦
        { val := ιMap fun P ↦ ⟨((u P).val : P.Completion), (u P).val.property⟩
          inv := ιMap fun P ↦ ⟨((u P)⁻¹.val : P.Completion), (u P)⁻¹.val.property⟩
          val_inv := Subtype.ext <| funext fun P ↦ by
            change ((u P).val : P.Completion) * ((u P)⁻¹.val : P.Completion) = 1
            rw [← Subring.coe_mul, Units.mul_inv, OneMemClass.coe_one]
          inv_val := Subtype.ext <| funext fun P ↦ by
            change ((u P)⁻¹.val : P.Completion) * ((u P).val : P.Completion) = 1
            rw [← Subring.coe_mul, Units.inv_mul, OneMemClass.coe_one] }
      map_one' := Units.ext (Subtype.ext (funext fun _ ↦ rfl))
      map_mul' := fun _ _ ↦ Units.ext (Subtype.ext (funext fun _ ↦ rfl)) }
  have hunitSub_cont : Continuous unitSubHom := Units.continuous_iff.mpr
    ⟨hemb.continuous.comp (continuous_pi fun P ↦ continuous_induced_rng.mpr
        (continuous_subtypeVal.comp (Units.continuous_val.comp (continuous_apply P)))),
     hemb.continuous.comp (continuous_pi fun P ↦ continuous_induced_rng.mpr
        (continuous_subtypeVal.comp (Units.continuous_coe_inv.comp (continuous_apply P))))⟩
  have h1mem : unitSubHom ⁻¹' (ξ ⁻¹' {z : Circle | ‖(z : ℂ) - 1‖ < 1}) ∈
      𝓝 (1 : Π P : Place Fq K, (P.completionPlace.integers.toSubring)ˣ) := by
    have h1 := (hξ.comp hunitSub_cont).continuousAt (x := 1)
    change Tendsto (ξ ∘ unitSubHom) (𝓝 1) (𝓝 (ξ (unitSubHom 1))) at h1
    rw [map_one, map_one] at h1; exact h1 hUcircle
  rw [nhds_pi] at h1mem
  obtain ⟨I, hIfin, t, ht, hsub⟩ := Filter.mem_pi.mp h1mem
  let S₀ : Finset (Place Fq K) := hIfin.toFinset
  have hsub_triv : ∀ u : Π P : Place Fq K, (P.completionPlace.integers.toSubring)ˣ,
      (∀ P ∈ S₀, u P = 1) → ξ (unitSubHom u) = 1 := fun u hu ↦ by
    let H : Subgroup (Π P : Place Fq K, (P.completionPlace.integers.toSubring)ˣ) :=
      { carrier := {w | ∀ P ∈ S₀, w P = 1}
        mul_mem' := fun ha hb P hP ↦ by simp [ha P hP, hb P hP]
        one_mem' := fun _ _ ↦ rfl
        inv_mem' := fun ha P hP ↦ by simp [ha P hP] }
    have himg : H.map (ξ.comp unitSubHom) = ⊥ :=
      subgroup_eq_bot_of_forall_norm_sub_one_lt_one _ (by
        rintro _ ⟨w, hw, rfl⟩
        exact hsub fun P hPI ↦ by
          change w P ∈ t P; rw [hw P (hIfin.mem_toFinset.mpr hPI)]; exact mem_of_mem_nhds (ht P))
    exact Subgroup.mem_bot.mp (himg ▸ ⟨u, hu, rfl⟩)
  refine ⟨S₀, fun y hy1 hyint ↦ ?_⟩
  have hPunit : ∀ P : Place Fq K,
      ∃ u : (P.completionPlace.integers.toSubring)ˣ,
        (P ∈ S₀ → u = 1) ∧ ((u : P.completionPlace.integers.toSubring) : P.Completion) =
          y.val P := fun P ↦ by
    by_cases hP : P ∈ S₀
    · exact ⟨1, fun _ ↦ rfl, (hy1 P hP).symm⟩
    · exact ⟨{ val := ⟨y.val P, (hyint P hP).1⟩, inv := ⟨y⁻¹.val P, (hyint P hP).2⟩
               val_inv := Subtype.ext
                 (congrArg (fun a : FunctionFieldAdeleRing Fq K ↦ a P) y.val_inv)
               inv_val := Subtype.ext
                 (congrArg (fun a : FunctionFieldAdeleRing Fq K ↦ a P) y.inv_val) },
        fun h ↦ absurd h hP, rfl⟩
  choose u hu1 huv using hPunit
  rw [show y = unitSubHom u from Units.ext (Subtype.ext (funext fun P ↦ (huv P).symm))]
  exact hsub_triv u hu1

/-- Conductor exponent $c_P(\chi) = \inf \{m \in \mathbb{N} : U_P^{(m)} \le \ker \chi\}$ of a
local character `χ : P.Completionˣ →* Circle`. -/
noncomputable def localCharConductorExp [Finite Fq] (hK : IsFunctionField Fq K) (P : Place Fq K)
    (χ : P.Completionˣ →* Circle) : ℕ :=
  let _ := Classical.decPred fun m : ℕ ↦
    let _ := isNonarchimedeanLocalField_completion hK P
    unitFiltration P.Completion m ≤ χ.ker
  sInf {m : ℕ |
    let _ := isNonarchimedeanLocalField_completion hK P
    unitFiltration P.Completion m ≤ χ.ker}

lemma localCharConductorExp_le_iff [Finite Fq] (hK : IsFunctionField Fq K) (P : Place Fq K)
    {χ : P.Completionˣ →* Circle} (hχ : Continuous χ) (m : ℕ) :
    localCharConductorExp hK P χ ≤ m ↔
      let _ := isNonarchimedeanLocalField_completion hK P
      unitFiltration P.Completion m ≤ χ.ker := by
  let _ := isNonarchimedeanLocalField_completion hK P
  obtain ⟨m₀, _, hm₀⟩ := exists_unitFiltration_le_ker_of_continuous hχ
  have hmem : unitFiltration P.Completion (localCharConductorExp hK P χ) ≤ χ.ker :=
    Nat.sInf_mem (s := {n : ℕ | unitFiltration P.Completion n ≤ χ.ker}) ⟨m₀, hm₀⟩
  exact ⟨fun hle ↦ (unitFiltration_antitone hle).trans hmem, fun hm ↦ Nat.sInf_le hm⟩

lemma localCharConductorExp_inv [Finite Fq] (hK : IsFunctionField Fq K) (P : Place Fq K)
    (χ : P.Completionˣ →* Circle) :
    localCharConductorExp hK P χ⁻¹ = localCharConductorExp hK P χ := by
  simp only [localCharConductorExp]; congr 1; ext m
  let _ := isNonarchimedeanLocalField_completion hK P
  have hker : (χ⁻¹).ker = χ.ker := by ext u; simp
  rw [hker]

/-- Conductor exponent $c_P(\xi) = \inf \{m \in \mathbb{N} : U_P^{(m)} \le \ker \xi_P\}$. -/
noncomputable def localConductorExp [Finite Fq] (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) : ℕ :=
  localCharConductorExp hK P (localComponent ξ P)

lemma localConductorExp_def [Finite Fq] (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) :
    localConductorExp hK ξ P = localCharConductorExp hK P (localComponent ξ P) := rfl

lemma localConductorExp_le_iff [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (P : Place Fq K) (m : ℕ) :
    localConductorExp hK ξ P ≤ m ↔
      let _ := isNonarchimedeanLocalField_completion hK P
      unitFiltration P.Completion m ≤ (localComponent ξ P).ker :=
  localCharConductorExp_le_iff hK P (continuous_localComponent hξ P) m

lemma unitFiltration_localConductorExp_le_ker [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (P : Place Fq K) :
    let _ := isNonarchimedeanLocalField_completion hK P
    unitFiltration P.Completion (localConductorExp hK ξ P) ≤ (localComponent ξ P).ker :=
  (localConductorExp_le_iff hK hξ P _).mp le_rfl

/-- A character $\xi$ is unramified at $P$ iff $c_P(\xi) = 0$. -/
def IsUnramifiedAt [Finite Fq] (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) : Prop :=
  localConductorExp hK ξ P = 0

lemma isUnramifiedAt_def [Finite Fq] (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) :
    IsUnramifiedAt hK ξ P ↔ localConductorExp hK ξ P = 0 := Iff.rfl

lemma isUnramifiedAt_iff [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (P : Place Fq K) :
    IsUnramifiedAt hK ξ P ↔
      let _ := isNonarchimedeanLocalField_completion hK P
      unitFiltration P.Completion 0 ≤ (localComponent ξ P).ker := by
  rw [isUnramifiedAt_def, ← Nat.le_zero, localConductorExp_le_iff hK hξ P 0]

lemma localConductorExp_eq_zero_of_not_mem [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) :
    ∃ S₀ : Finset (Place Fq K), ∀ P ∉ S₀, localConductorExp hK ξ P = 0 := by
  obtain ⟨S₀, hS₀⟩ := exists_finset_ker_basicOpen_of_continuous hξ
  refine ⟨S₀, fun P hPS ↦ (isUnramifiedAt_iff hK hξ P).mpr ?_⟩
  let _ := isNonarchimedeanLocalField_completion hK P
  dsimp only; rw [le_iff_mem_imp_mem]; intro u hu
  rw [MonoidHom.mem_ker, localComponent_apply]
  refine hS₀ (ofPlaceCompletionUnits P u)
    (fun Q hQ ↦ ofPlaceCompletionUnits_val_of_ne (by rintro rfl; exact hPS hQ) u) (fun Q _ ↦ ?_)
  by_cases hQP : Q = P
  · subst hQP
    have h0 := (mem_unitFiltration_zero_completion_iff_ord_eq_zero Q).mp hu
    rw [ofPlaceCompletionUnits_val_same,
      show ((ofPlaceCompletionUnits Q u)⁻¹.val Q) = ((u⁻¹ : Q.Completionˣ) : Q.Completion) by
        rw [← map_inv]; exact ofPlaceCompletionUnits_val_same Q u⁻¹]
    exact ⟨Q.completionPlace.mem_integers_iff_ord_nonneg.mpr (by omega),
      Q.completionPlace.mem_integers_iff_ord_nonneg.mpr (by
        rw [Units.val_inv_eq_inv_val, Q.completionPlace.ord_inv]; omega)⟩
  · rw [ofPlaceCompletionUnits_val_of_ne hQP u,
      show ((ofPlaceCompletionUnits P u)⁻¹.val Q) = 1 by
        rw [← map_inv]; exact ofPlaceCompletionUnits_val_of_ne hQP u⁻¹]
    exact ⟨one_mem _, one_mem _⟩

/-- Full conductor divisor $\mathfrak{m}(\xi) = \sum_P c_P(\xi)\, P$ of an idelic character. -/
noncomputable def conductorDivisor [Finite Fq] (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : Divisor Fq K :=
  let _ := Classical.dec {P : Place Fq K | localConductorExp hK ξ P ≠ 0}.Finite
  if h : {P : Place Fq K | localConductorExp hK ξ P ≠ 0}.Finite then
    rayModulus h.toFinset (localConductorExp hK ξ)
  else 0

lemma conductorDivisor_def [Finite Fq] (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    conductorDivisor hK ξ =
      let _ := Classical.dec {P : Place Fq K | localConductorExp hK ξ P ≠ 0}.Finite
      if h : {P : Place Fq K | localConductorExp hK ξ P ≠ 0}.Finite then
        rayModulus h.toFinset (localConductorExp hK ξ)
      else 0 := rfl

lemma finite_ramifiedPlaces [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) :
    {P : Place Fq K | localConductorExp hK ξ P ≠ 0}.Finite := by
  obtain ⟨S₀, hS₀⟩ := localConductorExp_eq_zero_of_not_mem hK hξ
  exact S₀.finite_toSet.subset fun P hP ↦ by_contra fun hnot ↦ hP (hS₀ P hnot)

@[simp] theorem coeff_conductorDivisor [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (P : Place Fq K) :
    (conductorDivisor hK ξ).coeff P = (localConductorExp hK ξ P : ℤ) := by
  classical
  have hfin := finite_ramifiedPlaces hK hξ
  rw [conductorDivisor_def, dite_eq_left hfin, coeff_rayModulus]
  split_ifs with hP
  · rfl
  · simp [by_contra fun hne ↦ hP ((Set.Finite.mem_toFinset hfin).mpr hne)]

theorem conductorDivisor_nonneg [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) :
    0 ≤ conductorDivisor hK ξ := fun P ↦ by
  change (0 : ℤ) ≤ (conductorDivisor hK ξ).coeff P
  rw [coeff_conductorDivisor hK hξ P]; exact Int.natCast_nonneg _

theorem degree_conductorDivisor [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ)
    {S : Finset (Place Fq K)} (hS : ∀ P ∉ S, localConductorExp hK ξ P = 0) :
    Divisor.degree (conductorDivisor hK ξ) =
      ∑ P ∈ S, (localConductorExp hK ξ P : ℤ) * (P.degree : ℤ) := by
  classical
  have hfin := finite_ramifiedPlaces hK hξ
  rw [conductorDivisor_def, dite_eq_left hfin, degree_rayModulus]
  refine Finset.sum_subset (fun P hP ↦ by_contra fun hnot ↦
    (Set.Finite.mem_toFinset hfin).mp hP (hS P hnot)) fun P _ hPn ↦ ?_
  simp [by_contra fun hne ↦ hPn ((Set.Finite.mem_toFinset hfin).mpr hne)]

/-- Evaluation of a continuous idele character as a finite product over a finite set containing
all ramified and non-unit coordinates. -/
theorem idelic_eq_prod_localComponent [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ)
    (z : FunctionFieldIdeleGroup Fq K) :
    ∃ S : Finset (Place Fq K),
      (∀ P ∉ S, localConductorExp hK ξ P = 0 ∧
        z.val P ∈ P.completionPlace.integers ∧ z⁻¹.val P ∈ P.completionPlace.integers) ∧
      ξ z = ∏ P ∈ S, localComponent ξ P (ideleCoordUnit P z) := by
  classical
  obtain ⟨S₀, hS₀⟩ := exists_finset_ker_basicOpen_of_continuous hξ
  obtain ⟨S₁, hS₁⟩ := localConductorExp_eq_zero_of_not_mem hK hξ
  have hfin_int : {P : Place Fq K |
      ¬ (z.val P ∈ P.completionPlace.integers ∧ z⁻¹.val P ∈ P.completionPlace.integers)}.Finite :=
    ((Filter.eventually_cofinite.mp z.val.property).union
        (Filter.eventually_cofinite.mp z⁻¹.val.property)).subset
      fun P hP ↦ by simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  let S : Finset (Place Fq K) := S₀ ∪ S₁ ∪ hfin_int.toFinset
  let tail : FunctionFieldIdeleGroup Fq K :=
    z * (∏ P ∈ S, ofPlaceCompletionUnits P (ideleCoordUnit P z))⁻¹
  have hprod_coord : ∀ P : Place Fq K,
      ideleCoordUnit P (∏ Q ∈ S, ofPlaceCompletionUnits Q (ideleCoordUnit Q z)) =
        if P ∈ S then ideleCoordUnit P z else 1 := fun P ↦ by
    rw [map_prod]
    by_cases hPS : P ∈ S
    · rw [ite_eq_left hPS, Finset.prod_eq_single P
        (fun Q _ hQP ↦ ideleCoordUnit_ofPlaceCompletionUnits_of_ne hQP.symm _)
        (fun h ↦ absurd hPS h), ideleCoordUnit_ofPlaceCompletionUnits_same]
    · rw [ite_eq_right hPS]
      exact Finset.prod_eq_one fun Q hQ ↦
        ideleCoordUnit_ofPlaceCompletionUnits_of_ne (by rintro rfl; exact hPS hQ) _
  have htail_one : ξ tail = 1 := by
    refine hS₀ tail (fun P hP ↦ ?_) (fun P _ ↦ ?_)
    · have hPS : P ∈ S := Finset.mem_union_left _ (Finset.mem_union_left _ hP)
      have hc : ideleCoordUnit P tail = 1 := by
        dsimp only [tail]; rw [map_mul, map_inv, hprod_coord P, ite_eq_left hPS, mul_inv_cancel]
      exact congrArg Units.val hc
    · by_cases hPS : P ∈ S
      · have hc : ideleCoordUnit P tail = 1 := by
          dsimp only [tail]; rw [map_mul, map_inv, hprod_coord P, ite_eq_left hPS, mul_inv_cancel]
        have hc' : ideleCoordUnit P tail⁻¹ = 1 := by rw [map_inv, hc, inv_one]
        rw [show tail.val P = 1 from congrArg Units.val hc,
          show tail⁻¹.val P = 1 from congrArg Units.val hc']
        exact ⟨one_mem _, one_mem _⟩
      · have hzi : z.val P ∈ P.completionPlace.integers ∧ z⁻¹.val P ∈ P.completionPlace.integers :=
          by_contra fun hc ↦
            hPS (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfin_int).mpr hc))
        have hc : ideleCoordUnit P tail = ideleCoordUnit P z := by
          dsimp only [tail]
          rw [map_mul, map_inv, hprod_coord P, ite_eq_right hPS, inv_one, mul_one]
        have hc' : ideleCoordUnit P tail⁻¹ = ideleCoordUnit P z⁻¹ := by
          rw [map_inv, hc, ← map_inv]
        rw [show tail.val P = z.val P from congrArg Units.val hc,
          show tail⁻¹.val P = z⁻¹.val P from congrArg Units.val hc']
        exact hzi
  refine ⟨S, fun P hPnS ↦ ⟨hS₁ P fun h ↦
        hPnS (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
      by_contra fun hc ↦
        hPnS (Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfin_int).mpr hc))⟩, ?_⟩
  have hmul : ξ tail = ξ z * (∏ P ∈ S, localComponent ξ P (ideleCoordUnit P z))⁻¹ := by
    dsimp only [tail]; rw [map_mul, map_inv, map_prod]; rfl
  rw [htail_one] at hmul; exact mul_inv_eq_one.mp hmul.symm

/-- At an unramified place, `localComponent ξ P x = localComponent ξ P ϖ ^ ord_P(x)`. -/
lemma localComponent_eq_uniformizer_zpow_of_unramified [Finite Fq] (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) {P : Place Fq K}
    (hc0 : localConductorExp hK ξ P = 0) {ϖ : P.Completionˣ}
    (hϖ : P.completionPlace.ord (ϖ : P.Completion) = 1) (x : P.Completionˣ) :
    localComponent ξ P x = localComponent ξ P ϖ ^ P.completionPlace.ord (x : P.Completion) := by
  let _ := isNonarchimedeanLocalField_completion hK P
  have hU0 := (isUnramifiedAt_iff hK hξ P).mp hc0
  let n := P.completionPlace.ord (x : P.Completion)
  have hu : x * ϖ ^ (-n) ∈ unitFiltration P.Completion 0 := by
    rw [mem_unitFiltration_zero_completion_iff_ord_eq_zero P, Units.val_mul,
      P.completionPlace.ord_mul x.ne_zero (ϖ ^ (-n)).ne_zero, Units.val_zpow_eq_zpow_val,
      P.completionPlace.ord_zpow, hϖ, mul_one]; omega
  have hker := hU0 hu
  rw [MonoidHom.mem_ker, map_mul, map_zpow] at hker
  exact mul_inv_eq_one.mp (by simpa [zpow_neg] using hker)

/-- Weak approximation in completions: for any finite set $S$, positive depths $m(P)$, and
idele $x$, there exists $\beta \in K^\times$ with $\beta x_P \in U_P^{(m(P))}$ for all $P \in S$. -/
theorem exists_principal_mul_mem_unitFiltration [Finite Fq] (hK : IsFunctionField Fq K)
    (S : Finset (Place Fq K)) (m : Place Fq K → ℕ) (hm : ∀ P ∈ S, 1 ≤ m P)
    (x : FunctionFieldIdeleGroup Fq K) :
    ∃ β : Kˣ, ∀ P ∈ S,
      let _ := isNonarchimedeanLocalField_completion hK P
      Units.map P.completionEmbedding.toMonoidHom β * ideleCoordUnit P x ∈
        unitFiltration P.Completion (m P) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · exact ⟨1, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  let r : Place Fq K → ℤ := fun P ↦
    max ((m P : ℤ) - P.completionPlace.ord (x.val P)) (1 - P.completionPlace.ord (x.val P))
  have happrox : ∀ P : Place Fq K, ∃ a : K,
      ((ideleCoordUnit P x)⁻¹ : P.Completion) - P.completionEmbedding a ∈
        P.completionPlace.filtration (r P) := fun P ↦
    P.exists_sub_completionEmbedding_mem_filtration _ _
  choose a ha using happrox
  obtain ⟨β, hβ⟩ := Place.exists_forall_mem_ord_sub_eq S a r
  have hβ_sub : ∀ P ∈ S, P.completionEmbedding β * x.val P - 1 ∈
      P.completionPlace.filtration (m P) := fun P hPS ↦ by
    have h1 : P.completionEmbedding (β - a P) ∈ P.completionPlace.filtration (r P) := by
      rw [P.completionEmbedding_mem_filtration_iff]
      by_cases h0 : β - a P = 0
      · rw [h0]; exact Submodule.zero_mem _
      · rw [P.mem_filtration_iff_le_ord h0, hβ P hPS]
    have h2 : P.completionEmbedding β - ((ideleCoordUnit P x)⁻¹ : P.Completion) ∈
        P.completionPlace.filtration (r P) := by
      rw [show P.completionEmbedding β - ((ideleCoordUnit P x)⁻¹ : P.Completion) =
          P.completionEmbedding (β - a P) -
            (((ideleCoordUnit P x)⁻¹ : P.Completion) - P.completionEmbedding (a P)) by
        rw [map_sub]; ring]
      exact Submodule.sub_mem _ h1 (ha P)
    have hmul := P.completionPlace.mul_mem_filtration h2
      ((P.completionPlace.mem_filtration_iff_le_ord (ideleCoordUnit P x).ne_zero).mpr le_rfl)
    rw [sub_mul, inv_mul_cancel₀ (ideleCoordUnit P x).ne_zero] at hmul
    exact P.completionPlace.filtration_antitone
      (by dsimp only [r]; rw [coe_ideleCoordUnit]; omega) hmul
  have hβ_ne : β ≠ 0 := fun h0 ↦ by
    have hneg1 : (-1 : P₀.Completion) ∈ P₀.completionPlace.filtration (m P₀) := by
      have h := hβ_sub P₀ hP₀
      rw [h0, map_zero, zero_mul, zero_sub] at h; exact h
    have h1mem := (P₀.completionPlace.filtration (m P₀)).neg_mem hneg1
    rw [neg_neg, P₀.completionPlace.mem_filtration_iff_le_ord one_ne_zero,
      P₀.completionPlace.ord_one] at h1mem
    have := hm P₀ hP₀; omega
  refine ⟨Units.mk0 β hβ_ne, fun P hPS ↦ ?_⟩
  let _ := isNonarchimedeanLocalField_completion hK P
  have hmne : m P ≠ 0 := by have := hm P hPS; omega
  exact (mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero P hmne).mpr
    (hβ_sub P hPS)

end IdelicBasics

/-! ### Finite conductor, ideal character, and -/

section AffineIdelic

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]
variable (hK : IsFunctionField Fq K) (O : Type*) [CommRing O] [IsDedekindDomain O]
  [Algebra O K] [Algebra Fq O] [IsScalarTower Fq O K] [IsFractionRing O K]

/-- Finite conductor ideal
$\mathfrak{f}(\xi) = \prod_{\mathfrak{p}} \mathfrak{p}^{c_\mathfrak{p}(\xi)}$. -/
noncomputable def finiteConductor (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : Ideal O :=
  ∏ᶠ p : HeightOneSpectrum O, p.asIdeal ^ localConductorExp hK ξ (Place.ofPrime Fq K p)

lemma finiteConductor_def (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    finiteConductor hK O ξ =
      ∏ᶠ p : HeightOneSpectrum O, p.asIdeal ^ localConductorExp hK ξ (Place.ofPrime Fq K p) := rfl

lemma finite_mulSupport_finiteConductor {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : Continuous ξ) :
    (Function.mulSupport fun p : HeightOneSpectrum O ↦
      p.asIdeal ^ localConductorExp hK ξ (Place.ofPrime Fq K p)).Finite := by
  classical
  obtain ⟨S₀, hS₀⟩ := localConductorExp_eq_zero_of_not_mem hK hξ
  refine ((S₀.preimage (Place.ofPrime Fq K)
    (fun _ _ _ _ h ↦ Place.ofPrime_injective Fq K h)).finite_toSet).subset fun p hp ↦ ?_
  by_contra hnot
  exact hp (by dsimp only; rw [hS₀ _ fun h ↦ hnot (Finset.mem_preimage.mpr h), pow_zero])

lemma finiteConductor_ne_bot {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) :
    finiteConductor hK O ξ ≠ ⊥ := by
  rw [finiteConductor_def, finprod_eq_prod _ (finite_mulSupport_finiteConductor hK O hξ)]
  exact Finset.prod_ne_zero_iff.mpr fun p _ ↦ pow_ne_zero _ p.ne_bot

lemma count_finiteConductor_eq_localConductorExp {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : Continuous ξ) (p : HeightOneSpectrum O) :
    FractionalIdeal.count K p (finiteConductor hK O ξ : FractionalIdeal O⁰ K) =
      localConductorExp hK ξ (Place.ofPrime Fq K p) := by
  have hne : finiteConductor hK O ξ ≠ 0 := by
    rw [Ideal.zero_eq_bot]; exact finiteConductor_ne_bot hK O hξ
  rw [FractionalIdeal.count_coeIdeal K p hne, finiteConductor_def,
    Ideal.count_finprod_asIdeal_pow (finite_mulSupport_finiteConductor hK O hξ) p]

lemma finiteConductor_le_prime_iff {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : Continuous ξ) (p : HeightOneSpectrum O) :
    finiteConductor hK O ξ ≤ p.asIdeal ↔ localConductorExp hK ξ (Place.ofPrime Fq K p) ≠ 0 := by
  classical
  have hfin := finite_mulSupport_finiteConductor hK O hξ
  rw [finiteConductor_def, finprod_eq_prod _ hfin]
  constructor
  · intro hle hc0
    obtain ⟨q, hq, hqp⟩ := (p.isPrime.prod_le).mp hle
    have hq_ne : localConductorExp hK ξ (Place.ofPrime Fq K q) ≠ 0 := fun h0 ↦
      (Set.Finite.mem_toFinset hfin).mp hq (by dsimp only; rw [h0, pow_zero])
    have hqp_eq : q = p := HeightOneSpectrum.ext (q.isMaximal.eq_of_le p.isPrime.ne_top
      fun x hx ↦ p.isPrime.mem_of_pow_mem _ (hqp (Ideal.pow_mem_pow hx _)))
    exact absurd (hqp_eq ▸ hc0) hq_ne
  · intro hne
    have hp_mem : p ∈ hfin.toFinset := (Set.Finite.mem_toFinset hfin).mpr fun h1 ↦
      p.isMaximal.ne_top ((Ideal.pow_eq_top_iff.mp (by simpa using h1)).resolve_right hne)
    exact (Ideal.prod_le_inf.trans (Finset.inf_le hp_mem)).trans (Ideal.pow_le_self hne)

omit [Finite Fq] hK in
lemma eventually_cofinite_ideleOrd_zero (f : Ideal O) (y : FunctionFieldIdeleGroup Fq K) :
    ∀ᶠ p : HeightOneSpectrum O in Filter.cofinite,
      (let _ := Classical.dec (f ≤ p.asIdeal)
       if f ≤ p.asIdeal then (0 : ℤ)
       else (Place.ofPrime Fq K p).completionPlace.ord (y.val (Place.ofPrime Fq K p))) = 0 := by
  classical
  rw [Filter.eventually_cofinite]
  have hfin : {P : Place Fq K |
      ¬ (y.val P ∈ P.completionPlace.integers ∧ y⁻¹.val P ∈ P.completionPlace.integers)}.Finite :=
    ((Filter.eventually_cofinite.mp y.val.property).union
      (Filter.eventually_cofinite.mp y⁻¹.val.property)).subset fun P hP ↦ by
      simp only [Set.mem_union, Set.mem_ofPred_eq]; tauto
  refine ((hfin.toFinset.preimage (Place.ofPrime Fq K)
    (fun _ _ _ _ h ↦ Place.ofPrime_injective Fq K h)).finite_toSet).subset fun p hp ↦ ?_
  by_contra hnot
  have hint : y.val (Place.ofPrime Fq K p) ∈ (Place.ofPrime Fq K p).completionPlace.integers ∧
      y⁻¹.val (Place.ofPrime Fq K p) ∈ (Place.ofPrime Fq K p).completionPlace.integers :=
    by_contra fun hc ↦ hnot (Finset.mem_preimage.mpr (hfin.mem_toFinset.mpr hc))
  exact hp (by
    dsimp only; split_ifs <;> [rfl; exact ord_eq_zero_of_idele_mem_integers hint.1 hint.2])

omit [Finite Fq] hK in
/-- Homomorphism sending an idele to its finite fractional ideal away from `f`. -/
noncomputable def ideleToCoprimeFracIdeal (f : Ideal O) :
    FunctionFieldIdeleGroup Fq K →* coprimeFracIdeals O K f := by
  let e (y : FunctionFieldIdeleGroup Fq K) (p : HeightOneSpectrum O) : ℤ :=
    let _ := Classical.dec (f ≤ p.asIdeal)
    if f ≤ p.asIdeal then 0
    else (Place.ofPrime Fq K p).completionPlace.ord (y.val (Place.ofPrime Fq K p))
  let toIdeal (y : FunctionFieldIdeleGroup Fq K) : coprimeFracIdeals O K f :=
    have hsupp : (Function.mulSupport fun p : HeightOneSpectrum O ↦
        (p.asIdeal : FractionalIdeal O⁰ K) ^ e y p).Finite :=
      (Filter.eventually_cofinite.mp (eventually_cofinite_ideleOrd_zero O f y)).subset
        fun p hp h0 ↦ hp (by dsimp only; rw [show e y p = 0 from h0, zpow_zero])
    have hne : (∏ᶠ p : HeightOneSpectrum O, (p.asIdeal : FractionalIdeal O⁰ K) ^ e y p) ≠ 0 := by
      rw [finprod_eq_prod _ hsupp]
      exact Finset.prod_ne_zero_iff.mpr fun p _ ↦
        zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot)
    ⟨Units.mk0 _ hne, fun p hp ↦ by
      rw [Units.val_mk0, FractionalIdeal.count_finprod K p (e y)
        (eventually_cofinite_ideleOrd_zero O f y)]
      exact ite_eq_left hp⟩
  have hcount : ∀ y p, FractionalIdeal.count K p
      ((toIdeal y : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) = e y p :=
    fun y p ↦ FractionalIdeal.count_finprod K p (e y) (eventually_cofinite_ideleOrd_zero O f y)
  refine
    { toFun := toIdeal
      map_one' := by
        apply Subtype.ext; apply Units.ext
        change ((toIdeal 1 : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) = 1
        rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
          (toIdeal 1).val.ne_zero]
        refine finprod_eq_one_of_forall_eq_one fun p ↦ ?_
        rw [hcount 1 p]; dsimp only [e]; split_ifs
        · simp
        · rw [show (1 : FunctionFieldIdeleGroup Fq K).val (Place.ofPrime Fq K p) = 1 from rfl,
            (Place.ofPrime Fq K p).completionPlace.ord_one, zpow_zero]
      map_mul' := fun y₁ y₂ ↦ by
        apply Subtype.ext; apply Units.ext
        change ((toIdeal (y₁ * y₂) : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) =
          ((toIdeal y₁ : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) *
            ((toIdeal y₂ : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K)
        rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
            (toIdeal (y₁ * y₂)).val.ne_zero,
          ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
            (mul_ne_zero (toIdeal y₁).val.ne_zero (toIdeal y₂).val.ne_zero)]
        refine finprod_congr fun p ↦ ?_
        rw [FractionalIdeal.count_mul K p (toIdeal y₁).val.ne_zero (toIdeal y₂).val.ne_zero,
          hcount (y₁ * y₂) p, hcount y₁ p, hcount y₂ p]
        dsimp only [e]; split_ifs
        · simp
        · congr 1
          exact (Place.ofPrime Fq K p).completionPlace.ord_mul
            (ideleCoordUnit (Place.ofPrime Fq K p) y₁).ne_zero
            (ideleCoordUnit (Place.ofPrime Fq K p) y₂).ne_zero }

omit [Finite Fq] hK in
lemma count_ideleToCoprimeFracIdeal_of_le (f : Ideal O) (y : FunctionFieldIdeleGroup Fq K)
    {p : HeightOneSpectrum O} (hfp : f ≤ p.asIdeal) :
    FractionalIdeal.count K p ((ideleToCoprimeFracIdeal O f y : (FractionalIdeal O⁰ K)ˣ) :
      FractionalIdeal O⁰ K) = 0 :=
  (ideleToCoprimeFracIdeal O f y).property p hfp

omit [Finite Fq] hK in
lemma count_ideleToCoprimeFracIdeal_of_not_le (f : Ideal O) (y : FunctionFieldIdeleGroup Fq K)
    {p : HeightOneSpectrum O} (hfp : ¬ f ≤ p.asIdeal) :
    FractionalIdeal.count K p ((ideleToCoprimeFracIdeal O f y : (FractionalIdeal O⁰ K)ˣ) :
      FractionalIdeal O⁰ K) =
      (Place.ofPrime Fq K p).completionPlace.ord (y.val (Place.ofPrime Fq K p)) := by
  have h := FractionalIdeal.count_finprod K p _ (eventually_cofinite_ideleOrd_zero O f y)
  exact h.trans (ite_eq_right hfp)

omit [Finite Fq] in
lemma ideleToCoprimeFracIdeal_principal_of_coprime {f : Ideal O} {δ : Kˣ}
    (hδ : δ ∈ coprimeUnits O K f) :
    ideleToCoprimeFracIdeal O f (functionFieldPrincipalIdeleHom hK δ) =
      ⟨toPrincipalIdeal O K δ, (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr hδ⟩ := by
  apply Subtype.ext; apply Units.ext
  change ((ideleToCoprimeFracIdeal O f (functionFieldPrincipalIdeleHom hK δ) :
      (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K) =
    (toPrincipalIdeal O K δ : FractionalIdeal O⁰ K)
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
      (ideleToCoprimeFracIdeal O f (functionFieldPrincipalIdeleHom hK δ)).val.ne_zero,
    ← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
      (toPrincipalIdeal O K δ).ne_zero]
  refine finprod_congr fun p ↦ ?_
  by_cases hfp : f ≤ p.asIdeal
  · rw [count_ideleToCoprimeFracIdeal_of_le O f _ hfp,
      (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr hδ p hfp]
  · rw [count_ideleToCoprimeFracIdeal_of_not_le O f _ hfp]
    congr 1
    rw [FractionalIdeal.count_toPrincipalIdeal_eq_neg_log_valuation K p δ,
      ← Place.valuation_ofPrime Fq K p, ← Place.ord_def,
      ← (Place.ofPrime Fq K p).ord_completionEmbedding]; rfl

omit [Finite Fq] hK in
lemma ideleToCoprimeFracIdeal_ofPlaceCompletionUnits_eq_one (f : Ideal O) {P : Place Fq K}
    (u : P.Completionˣ)
    (h : ∀ p : HeightOneSpectrum O, ¬ f ≤ p.asIdeal → Place.ofPrime Fq K p = P →
      P.completionPlace.ord (u : P.Completion) = 0) :
    ideleToCoprimeFracIdeal O f (ofPlaceCompletionUnits P u) = 1 := by
  apply Subtype.ext; apply Units.ext
  change ((ideleToCoprimeFracIdeal O f (ofPlaceCompletionUnits P u) : (FractionalIdeal O⁰ K)ˣ) :
    FractionalIdeal O⁰ K) = 1
  rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' (K := K)
    (ideleToCoprimeFracIdeal O f (ofPlaceCompletionUnits P u)).val.ne_zero]
  refine finprod_eq_one_of_forall_eq_one fun p ↦ ?_
  by_cases hfp : f ≤ p.asIdeal
  · rw [count_ideleToCoprimeFracIdeal_of_le O f _ hfp, zpow_zero]
  · rw [count_ideleToCoprimeFracIdeal_of_not_le O f _ hfp]
    by_cases hP : Place.ofPrime Fq K p = P
    · rw [hP, ofPlaceCompletionUnits_val_same, h p hfp hP, zpow_zero]
    · rw [ofPlaceCompletionUnits_val_of_ne hP, (Place.ofPrime Fq K p).completionPlace.ord_one,
        zpow_zero]

/-- Ideal Hecke character on `coprimeFracIdeals O K (finiteConductor hK O ξ)` induced by an idelic
character $\xi$. -/
noncomputable def heckeIdealCharOfIdelic (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    coprimeFracIdeals O K (finiteConductor hK O ξ) →* Circle where
  toFun I := ∏ᶠ p : HeightOneSpectrum O,
    let _ := isNonarchimedeanLocalField_completion hK (Place.ofPrime Fq K p)
    let hϖ := exists_isUniformizer (Place.ofPrime Fq K p).Completion
    (localComponent ξ (Place.ofPrime Fq K p) hϖ.choose) ^
      (FractionalIdeal.count K p ((I : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K))
  map_one' := finprod_eq_one_of_forall_eq_one fun p ↦ by
    rw [OneMemClass.coe_one, Units.val_one, FractionalIdeal.count_one, zpow_zero]
  map_mul' I J := by
    classical
    have hsupp : ∀ A : (FractionalIdeal O⁰ K)ˣ,
        (Function.mulSupport fun p : HeightOneSpectrum O ↦
          let _ := isNonarchimedeanLocalField_completion hK (Place.ofPrime Fq K p)
          let hϖ := exists_isUniformizer (Place.ofPrime Fq K p).Completion
          (localComponent ξ (Place.ofPrime Fq K p) hϖ.choose) ^
            (FractionalIdeal.count K p (A : FractionalIdeal O⁰ K))).Finite := fun A ↦
      (Filter.eventually_cofinite.mp
          (FractionalIdeal.finite_factors (A : FractionalIdeal O⁰ K))).subset
        fun p hp h0 ↦ hp (by dsimp only; rw [h0, zpow_zero])
    rw [← finprod_mul_distrib (hsupp I.val) (hsupp J.val)]
    refine finprod_congr fun p ↦ ?_
    rw [Subgroup.coe_mul, Units.val_mul, FractionalIdeal.count_mul K p I.val.ne_zero J.val.ne_zero,
      zpow_add]

lemma heckeIdealCharOfIdelic_apply (ξ : FunctionFieldIdeleGroup Fq K →* Circle)
    (I : coprimeFracIdeals O K (finiteConductor hK O ξ)) :
    heckeIdealCharOfIdelic hK O ξ I = ∏ᶠ p : HeightOneSpectrum O,
      let _ := isNonarchimedeanLocalField_completion hK (Place.ofPrime Fq K p)
      let hϖ := exists_isUniformizer (Place.ofPrime Fq K p).Completion
      (localComponent ξ (Place.ofPrime Fq K p) hϖ.choose) ^
        (FractionalIdeal.count K p ((I : (FractionalIdeal O⁰ K)ˣ) : FractionalIdeal O⁰ K)) := rfl

/-- Value of `heckeIdealCharOfIdelic` on an unramified prime ideal $\mathfrak{p}$ equals
$\xi_{\mathfrak{p}}(\varpi_{\mathfrak{p}})$ for any uniformizer $\varpi_{\mathfrak{p}}$. -/
theorem heckeIdealCharOfIdelic_prime {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : Continuous ξ) (p : HeightOneSpectrum O) (hp : ¬ (finiteConductor hK O ξ ≤ p.asIdeal))
    {ϖ : (Place.ofPrime Fq K p).Completionˣ}
    (hϖ : (Place.ofPrime Fq K p).completionPlace.ord (ϖ : (Place.ofPrime Fq K p).Completion) = 1) :
    let pI : coprimeFracIdeals O K (finiteConductor hK O ξ) :=
      ⟨Units.mk0 (p.asIdeal : FractionalIdeal O⁰ K) (FractionalIdeal.coeIdeal_ne_zero.mpr p.ne_bot),
        fun q hq ↦ by
          rw [Units.val_mk0, FractionalIdeal.count_maximal_coprime K q
            (by rintro rfl; exact hp hq)]⟩
    heckeIdealCharOfIdelic hK O ξ pI = localComponent ξ (Place.ofPrime Fq K p) ϖ := by
  intro pI
  rw [heckeIdealCharOfIdelic_apply, finprod_eq_single _ p]
  · simp only [pI, Units.val_mk0, FractionalIdeal.count_self, zpow_one]
    have hc0 : localConductorExp hK ξ (Place.ofPrime Fq K p) = 0 :=
      by_contra fun hne ↦ hp ((finiteConductor_le_prime_iff hK O hξ p).mpr hne)
    let _ := isNonarchimedeanLocalField_completion hK (Place.ofPrime Fq K p)
    have hϖ₀ : (Place.ofPrime Fq K p).completionPlace.ord
        ((exists_isUniformizer (Place.ofPrime Fq K p).Completion).choose :
          (Place.ofPrime Fq K p).Completion) = 1 := by
      have hu := (isUniformizer_def _).mp
        (exists_isUniformizer (Place.ofPrime Fq K p).Completion).choose_spec
      rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
    have h := localComponent_eq_uniformizer_zpow_of_unramified hK hξ hc0 hϖ
      (exists_isUniformizer (Place.ofPrime Fq K p).Completion).choose
    rw [hϖ₀, zpow_one] at h; exact h
  · intro q hqp
    simp only [pI, Units.val_mk0, FractionalIdeal.count_maximal_coprime K q hqp.symm, zpow_zero]

/-- Shared finite/infinite splitting formula for evaluating a continuous idele character on an
idele $y$ relative to any modulus $\mathfrak{f} \neq \bot$ divisible by $\mathfrak{f}(\xi)$. -/
lemma idelic_eval_split_finite_infinite [Algebra.FiniteType Fq O]
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ)
    {f : Ideal O} (hf : f ≠ ⊥) (hle : f ≤ finiteConductor hK O ξ)
    (y : FunctionFieldIdeleGroup Fq K) :
    ξ y =
      heckeIdealCharOfIdelic hK O ξ
          ⟨(ideleToCoprimeFracIdeal O f y).val, fun p hp ↦
            (ideleToCoprimeFracIdeal O f y).property p (hle.trans hp)⟩ *
        (∏ p ∈ (finite_primes_ge O hf).toFinset,
          localComponent ξ (Place.ofPrime Fq K p) (ideleCoordUnit (Place.ofPrime Fq K p) y)) *
        (∏ w ∈ infinitePlacesFinset Fq K O hK, localComponent ξ w (ideleCoordUnit w y)) := by
  classical
  obtain ⟨S, hS, hprod⟩ := idelic_eq_prod_localComponent hK hξ y
  let Sdiv := (finite_primes_ge O hf).toFinset
  let hcnt_fin : {p : HeightOneSpectrum O |
      FractionalIdeal.count K p ((ideleToCoprimeFracIdeal O f y : (FractionalIdeal O⁰ K)ˣ) :
        FractionalIdeal O⁰ K) ≠ 0}.Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors _)
  let T := S ∪ (Sdiv ∪ hcnt_fin.toFinset).image (Place.ofPrime Fq K) ∪
    infinitePlacesFinset Fq K O hK
  have hT : ξ y = ∏ P ∈ T, localComponent ξ P (ideleCoordUnit P y) := by
    rw [hprod]
    refine Finset.prod_subset (Finset.subset_union_left.trans Finset.subset_union_left)
      fun P _ hPn ↦ ?_
    obtain ⟨hc0, hzi1, hzi2⟩ := hS P hPn
    let _ := isNonarchimedeanLocalField_completion hK P
    exact (isUnramifiedAt_iff hK hξ P).mp hc0
      ((mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mpr
        (ord_eq_zero_of_idele_mem_integers hzi1 hzi2))
  let Tfin : Finset (HeightOneSpectrum O) :=
    (T \ infinitePlacesFinset Fq K O hK).preimage (Place.ofPrime (R := O) Fq K)
      (fun _ _ _ _ h ↦ Place.ofPrime_injective (R := O) Fq K h)
  have hT_part : T = infinitePlacesFinset Fq K O hK ∪ Tfin.image (Place.ofPrime Fq K) := by
    ext P; simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · intro hP
      by_cases hinf : P ∈ infinitePlacesFinset Fq K O hK
      · exact Or.inl hinf
      · have hnotinf : P ∉ infinitePlaces Fq K O :=
          fun h ↦ hinf ((mem_infinitePlacesFinset_iff Fq K O hK).mpr h)
        rw [infinitePlaces_eq_compl_range_ofPrime Fq K O, Set.mem_compl_iff, not_not] at hnotinf
        obtain ⟨p, hp⟩ := hnotinf
        exact Or.inr ⟨p, Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨hp.symm ▸ hP,
          hp.symm ▸ hinf⟩), hp⟩
    · rintro (hinf | ⟨p, hp, rfl⟩)
      · exact Finset.mem_union_right _ hinf
      · exact (Finset.mem_sdiff.mp (Finset.mem_preimage.mp hp)).1
  have hdisj : Disjoint (infinitePlacesFinset Fq K O hK) (Tfin.image (Place.ofPrime Fq K)) := by
    rw [Finset.disjoint_left]; rintro w hw hfim
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hfim
    exact ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
      (mem_infinitePlacesFinset_iff Fq K O hK).mp hw)) ⟨p, rfl⟩
  have hSdiv_sub : Sdiv ⊆ Tfin := fun p hp ↦
    Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hp))),
      fun hinf ↦ ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
        (mem_infinitePlacesFinset_iff Fq K O hK).mp hinf)) ⟨p, rfl⟩⟩)
  rw [hT, hT_part, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h ↦ Place.ofPrime_injective Fq K h),
    ← Finset.prod_sdiff hSdiv_sub]
  have hrest : (∏ p ∈ Tfin \ Sdiv, localComponent ξ (Place.ofPrime Fq K p)
      (ideleCoordUnit (Place.ofPrime Fq K p) y)) =
      heckeIdealCharOfIdelic hK O ξ ⟨(ideleToCoprimeFracIdeal O f y).val, fun p hp ↦
        (ideleToCoprimeFracIdeal O f y).property p (hle.trans hp)⟩ := by
    rw [heckeIdealCharOfIdelic_apply, finprod_eq_prod_of_mulSupport_subset _ (s := Tfin \ Sdiv)]
    · refine Finset.prod_congr rfl fun p hp ↦ ?_
      have hndiv : ¬ (f ≤ p.asIdeal) := fun hfp ↦
        (Finset.mem_sdiff.mp hp).2 ((Set.Finite.mem_toFinset _).mpr hfp)
      have hc0 : localConductorExp hK ξ (Place.ofPrime Fq K p) = 0 := by_contra fun hne ↦
        hndiv (hle.trans ((finiteConductor_le_prime_iff hK O hξ p).mpr hne))
      let P := Place.ofPrime Fq K p
      let _ := isNonarchimedeanLocalField_completion hK P
      let hϖ := exists_isUniformizer P.Completion
      have hϖ_ord : P.completionPlace.ord (hϖ.choose : P.Completion) = 1 := by
        have hu := (isUniformizer_def hϖ.choose).mp hϖ.choose_spec
        rw [← toAdd_normalizedValuation_completion P hϖ.choose, hu, toAdd_ofAdd]
      dsimp only; rw [count_ideleToCoprimeFracIdeal_of_not_le O f y hndiv]
      exact localComponent_eq_uniformizer_zpow_of_unramified hK hξ hc0 hϖ_ord _
    · intro p hp; rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_preimage.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_right _
            ((Set.Finite.mem_toFinset hcnt_fin).mpr fun h0 ↦
              hp (by dsimp only; rw [h0, zpow_zero]))))),
          fun hinf ↦ ((infinitePlaces_eq_compl_range_ofPrime Fq K O ▸
            (mem_infinitePlacesFinset_iff Fq K O hK).mp hinf)) ⟨p, rfl⟩⟩),
        fun hdiv ↦ hp (by
          dsimp only; rw [count_ideleToCoprimeFracIdeal_of_le O f y
            ((Set.Finite.mem_toFinset _).mp hdiv), zpow_zero])⟩
  rw [hrest]; ac_rfl

/-- Formula for an idelic Hecke character. -/
theorem heckeIdealCharOfIdelic_principal [Algebra.FiniteType Fq O]
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (α : coprimeUnits O K (finiteConductor hK O ξ)) :
    heckeIdealCharOfIdelic hK O ξ
        ⟨toPrincipalIdeal O K α.val,
            (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ =
      (∏ p ∈ (finite_primes_ge O (finiteConductor_ne_bot hK O hξ.continuous)).toFinset,
        (localComponent ξ (Place.ofPrime Fq K p)
          (Units.map (Place.ofPrime Fq K p).completionEmbedding.toMonoidHom α.val))⁻¹) *
      (∏ w ∈ infinitePlacesFinset Fq K O hK,
        (localComponent ξ w (Units.map w.completionEmbedding.toMonoidHom α.val))⁻¹) := by
  have hsplit := idelic_eval_split_finite_infinite hK O hξ.continuous
    (finiteConductor_ne_bot hK O hξ.continuous) le_rfl (functionFieldPrincipalIdeleHom hK α.val)
  rw [hξ.map_principal α.val] at hsplit
  have hprinc : (⟨(ideleToCoprimeFracIdeal O (finiteConductor hK O ξ)
      (functionFieldPrincipalIdeleHom hK α.val)).val,
      fun p hp ↦ (ideleToCoprimeFracIdeal O (finiteConductor hK O ξ)
        (functionFieldPrincipalIdeleHom hK α.val)).property p (le_rfl.trans hp)⟩ :
      coprimeFracIdeals O K (finiteConductor hK O ξ)) =
      ⟨toPrincipalIdeal O K α.val,
          (toPrincipalIdeal_mem_coprimeFracIdeals_iff O K).mpr α.property⟩ := by
    have h := ideleToCoprimeFracIdeal_principal_of_coprime hK O α.property
    exact Subtype.ext (congrArg Subtype.val h)
  rw [hprinc] at hsplit
  simp only [ideleCoordUnit_principal] at hsplit
  rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib, ← mul_inv]
  exact eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hsplit.symm)

/-- The finite ramified factor $\alpha \mapsto \prod_{\mathfrak{p} \mid \mathfrak{f}(\xi)}
\xi_{\mathfrak{p}}(\alpha)^{-1}$ in is a Dirichlet character modulo
$\mathfrak{f}(\xi)$. -/
theorem exists_dirichletChar_of_idelic {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : Continuous ξ) :
    ∃ χ₀ : (O ⧸ finiteConductor hK O ξ)ˣ →* Circle,
      ∀ α : coprimeUnits O K (finiteConductor hK O ξ),
        extendDirichletChar O K (finiteConductor_ne_bot hK O hξ) χ₀ α =
          ∏ p ∈ (finite_primes_ge O (finiteConductor_ne_bot hK O hξ)).toFinset,
            (localComponent ξ (Place.ofPrime Fq K p)
              (Units.map (Place.ofPrime Fq K p).completionEmbedding.toMonoidHom α.val))⁻¹ := by
  classical
  let f := finiteConductor hK O ξ
  have hf := finiteConductor_ne_bot hK O hξ
  let Sdiv := (finite_primes_ge O hf).toFinset
  let φ : coprimeUnits O K f →* Circle :=
    { toFun := fun α ↦ ∏ p ∈ Sdiv,
        (localComponent ξ (Place.ofPrime Fq K p)
          (Units.map (Place.ofPrime Fq K p).completionEmbedding.toMonoidHom α.val))⁻¹
      map_one' := Finset.prod_eq_one fun _ _ ↦ by simp
      map_mul' := fun α β ↦ by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ ↦ by
          change (localComponent ξ _ (Units.map _ (α.val * β.val)))⁻¹ = _
          rw [map_mul, map_mul, mul_inv] }
  let q := coprimeUnitsToQuotUnits O K hf
  have hker : q.ker ≤ φ.ker := fun α hα ↦ by
    rw [MonoidHom.mem_ker] at hα ⊢
    have hu1 : IsUnit (Ideal.Quotient.mk f (1 : O)) := by simp
    have hcongr : mulCongrMod O K f (α.val : K) (algebraMap O K 1) :=
      (coprimeUnitsToQuotUnits_eq_iff_mulCongrMod O K hf α hu1).mp
        (hα.trans (Units.ext (by simp) : (1 : (O ⧸ f)ˣ) = hu1.unit))
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hfp : f ≤ p.asIdeal := (Set.Finite.mem_toFinset _).mp hp
    have hcp_ne : localConductorExp hK ξ (Place.ofPrime Fq K p) ≠ 0 :=
      (finiteConductor_le_prime_iff hK O hξ p).mp hfp
    let P := Place.ofPrime Fq K p
    let _ := isNonarchimedeanLocalField_completion hK P
    have hval := hcongr p hfp
    rw [map_one, count_finiteConductor_eq_localConductorExp hK O hξ p] at hval
    have hmem_filt : ((Units.map P.completionEmbedding.toMonoidHom α.val : P.Completionˣ) :
        P.Completion) - 1 ∈ P.completionPlace.filtration (localConductorExp hK ξ P) := by
      have hsub : ((Units.map P.completionEmbedding.toMonoidHom α.val : P.Completionˣ) :
          P.Completion) - 1 = P.completionEmbedding ((α.val : K) - 1) := by
        rw [map_sub, map_one]; rfl
      rw [hsub, P.completionEmbedding_mem_filtration_iff, P.mem_filtration_iff,
        Place.valuation_ofPrime Fq K p]; exact hval
    have h1 : localComponent ξ P (Units.map P.completionEmbedding.toMonoidHom α.val) = 1 :=
      unitFiltration_localConductorExp_le_ker hK hξ P
        ((mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero P hcp_ne).mpr
          hmem_filt)
    rw [h1, inv_one]
  let e := QuotientGroup.quotientKerEquivOfSurjective q (coprimeUnitsToQuotUnits_surjective O K hf)
  refine ⟨(QuotientGroup.lift q.ker φ hker).comp e.symm.toMonoidHom, fun α ↦ ?_⟩
  rw [extendDirichletChar_apply]
  change QuotientGroup.lift q.ker φ hker (e.symm (q α)) = φ α
  have he : e (QuotientGroup.mk α) = q α := rfl
  rw [← he, e.symm_apply_apply, QuotientGroup.lift_mk]

end AffineIdelic

end TauCeti.FunctionField
