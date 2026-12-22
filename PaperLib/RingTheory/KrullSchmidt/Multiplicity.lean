module

public import Mathlib.RingTheory.Length
public import TauCeti.RingTheory.KrullSchmidt.Multiplicity

import Mathlib.Algebra.Field.ZMod
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Krull–Schmidt Multiplicities, Total Summand Counts, and Isomorphism Completeness

This module completes the Krull–Schmidt multiplicity calculus on top of
`TauCeti.RingTheory.KrullSchmidt.Multiplicity` and `Mathlib.RingTheory.Length`, establishing
occurrence criteria for indecomposable direct summands, finite indexed product and external
direct-sum additivity, the total indecomposable summand count `Module.indecomposableSummandCount`
and its composition-length and semisimplicity characterizations, multiplicity isomorphism
completeness for finite-length modules, and concrete nontrivial witnesses over `ℚ` and `ℤ`.

## Main declarations

- `Module.indecomposableMultiplicity_ne_zero_iff`, `Module.indecomposableMultiplicity_pos_iff`,
  `Module.indecomposableMultiplicity_ne_zero_iff_exists_prod`: occurrence of `N` with positive
  Krull–Schmidt multiplicity iff `N` is an indecomposable direct summand of `M`.
- `Module.indecomposableMultiplicity_pi`, `Module.indecomposableMultiplicity_fin_pi`,
  `Module.indecomposableMultiplicity_directSum`,
  `Module.finite_of_linearEquiv_directSum_isIndecomposableModule`,
  `Module.indecomposableMultiplicity_eq_natCard_of_directSum`: additivity, index finiteness, and
  subtype-cardinality formulas for finite products and external direct sums.
- `Module.indecomposableSummandCount`: total number of indecomposable direct summands of an Artinian
  module, together with invariance, additivity, and length bounds
  (`Module.indecomposableMultiplicity_mul_length_le_length`,
  `Module.isFiniteLength_of_indecomposableMultiplicity_pos`,
  `Module.one_le_length_and_length_le_of_indecomposableMultiplicity_pos`,
  `Module.indecomposableSummandCount_coe_le_length`).
- `Module.indecomposableSummandCount_coe_eq_length_iff_isSemisimpleModule`: an Artinian module is
  semisimple if and only if its indecomposable summand count equals its composition length.
- `Module.nonempty_linearEquiv_iff_forall_isIndecomposableModule_multiplicity_eq`,
  `Module.nonempty_linearEquiv_iff_forall_indecomposableMultiplicity_eq`: multiplicity isomorphism
  completeness for finite-length modules.
- `Module.length_rat_fin_three`, `Module.indecomposableMultiplicity_int_zmod_four_self`,
  `Module.indecomposableMultiplicity_int_zmod_four_zmod_two`, `Module.length_int_zmod_four`,
  `Module.not_isSemisimpleModule_int_zmod_four`: explicit multiplicity, summand-count, and
  composition-length evaluations on `Fin 3 → ℚ` and `ZMod 4`.
-/

public section

namespace Module

open DirectSum

universe u v v' w

/-! ### Finiteness of finite external direct sums -/

section DirectSumFiniteness

variable {A : Type u} [Ring A] {ι : Type*} [Finite ι] {P : ι → Type v}
  [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]

/-- A finite external direct sum of Noetherian modules over a ring is Noetherian. -/
instance instIsNoetherianDirectSum [∀ i, IsNoetherian A (P i)] : IsNoetherian A (⨁ i, P i) :=
  let _ : Fintype ι := Fintype.ofFinite ι
  isNoetherian_of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι P).symm

/-- A finite external direct sum of Artinian modules over a ring is Artinian. -/
instance instIsArtinianDirectSum [∀ i, IsArtinian A (P i)] : IsArtinian A (⨁ i, P i) :=
  let _ : Fintype ι := Fintype.ofFinite ι
  isArtinian_of_linearEquiv (DirectSum.linearEquivFunOnFintype A ι P).symm

end DirectSumFiniteness

section InternalHelpers

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M]

variable (A M) in
private noncomputable def chosenDecomposition [IsArtinian A M] : Finset (Submodule A M) :=
  (TauCeti.exists_isInternal_isIndecomposableModule (A := A) (M := M)).choose

private lemma chosenDecomposition_isIndecomposable [IsArtinian A M] :
    ∀ P ∈ chosenDecomposition A M, TauCeti.IsIndecomposableModule A P :=
  (TauCeti.exists_isInternal_isIndecomposableModule (A := A) (M := M)).choose_spec.1

private lemma chosenDecomposition_isInternal [IsArtinian A M] :
    DirectSum.IsInternal fun P : chosenDecomposition A M ↦ (P : Submodule A M) :=
  (TauCeti.exists_isInternal_isIndecomposableModule (A := A) (M := M)).choose_spec.2

private noncomputable def chosenDirectSumEquiv [IsArtinian A M] :
    M ≃ₗ[A] ⨁ P : chosenDecomposition A M, (P : Submodule A M) :=
  (LinearEquiv.ofBijective
    (DirectSum.coeLinearMap fun P : chosenDecomposition A M ↦ (P : Submodule A M))
    chosenDecomposition_isInternal).symm

private lemma length_eq_sum_of_isInternal {s : Finset (Submodule A M)}
    (hsi : DirectSum.IsInternal fun P : s ↦ (P : Submodule A M)) :
    Module.length A M = ∑ P ∈ s, Module.length A P := by
  let e₁ : M ≃ₗ[A] ⨁ P : s, (P : Submodule A M) :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap fun P : s ↦ (P : Submodule A M)) hsi).symm
  let e₂ : (⨁ P : s, (P : Submodule A M)) ≃ₗ[A] ∀ P : s, (P : Submodule A M) :=
    DirectSum.linearEquivFunOnFintype A s (fun P : s ↦ (P : Submodule A M))
  rw [(e₁.trans e₂).length_eq, Module.length_pi_of_fintype,
    ← Finset.sum_coe_sort s (fun P ↦ Module.length A P)]

private lemma isInternal_of_supIndep {s : Finset (Submodule A M)}
    (hsi : s.SupIndep id) (hsup : s.sup id = ⊤) :
    DirectSum.IsInternal fun P : s ↦ (P : Submodule A M) :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hsi.independent, by simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hsup⟩

private lemma eq_one_of_one_le_of_sum_eq_card {α : Type*} {s : Finset α} {f : α → ℕ∞}
    (hf : ∀ x ∈ s, 1 ≤ f x) (hsum : (s.card : ℕ∞) = ∑ x ∈ s, f x) :
    ∀ x ∈ s, f x = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, 1 ≤ f x := fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)
    have hcard_le : (s.card : ℕ∞) ≤ ∑ x ∈ s, f x := by simpa using Finset.sum_le_sum hfs
    rw [Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one, Finset.sum_insert ha] at hsum
    obtain ⟨hfa_ne, hsum_ne⟩ := WithTop.add_ne_top.mp
      (hsum ▸ WithTop.add_ne_top.mpr ⟨WithTop.coe_ne_top, WithTop.coe_ne_top⟩)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hfa_ne
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hsum_ne
    rw [← hm] at hfa1 hsum
    rw [← hk] at hcard_le hsum
    have hm1 : 1 ≤ m := Nat.one_le_cast.mp hfa1
    have hsk : s.card ≤ k := Nat.cast_le.mp hcard_le
    have hmk : s.card + 1 = m + k := by exact_mod_cast hsum
    have hm_eq : m = 1 := by omega
    have hk_eq : s.card = k := by omega
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · simpa [hm_eq] using hm.symm
    · exact ih hfs (by simpa [hk_eq] using hk) x hxs

end InternalHelpers

/-! ### Occurrence criteria, summand monotonicity, and direct-sum additivity -/

section OccurrenceAndBounds

variable {A : Type u} [Ring A]
variable {M : Type v} [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
variable {N : Type w} [AddCommGroup N] [Module A N]

/-- The Krull–Schmidt multiplicity of `N` in a complemented submodule `P` of a finite-length module
`M` is at most its multiplicity in `M`. -/
theorem indecomposableMultiplicity_le_of_isCompl {P Q : Submodule A M} (h : IsCompl P Q) :
    TauCeti.indecomposableMultiplicity A P N ≤ TauCeti.indecomposableMultiplicity A M N := by
  rw [TauCeti.indecomposableMultiplicity_eq_add_of_isCompl h]
  exact Nat.le_add_right _ _

/-- The Krull–Schmidt multiplicity of `N` in the left factor of a binary product of finite-length
modules is at most its multiplicity in the product. -/
theorem indecomposableMultiplicity_le_prod_left {M' : Type v'} [AddCommGroup M'] [Module A M']
    [IsNoetherian A M'] [IsArtinian A M'] :
    TauCeti.indecomposableMultiplicity A M N ≤
      TauCeti.indecomposableMultiplicity A (M × M') N := by
  rw [TauCeti.indecomposableMultiplicity_prod]
  exact Nat.le_add_right _ _

/-- The Krull–Schmidt multiplicity of `N` in the right factor of a binary product of finite-length
modules is at most its multiplicity in the product. -/
theorem indecomposableMultiplicity_le_prod_right {M' : Type v'} [AddCommGroup M'] [Module A M']
    [IsNoetherian A M'] [IsArtinian A M'] :
    TauCeti.indecomposableMultiplicity A M' N ≤
      TauCeti.indecomposableMultiplicity A (M × M') N := by
  rw [TauCeti.indecomposableMultiplicity_prod]
  exact Nat.le_add_left _ _

/-- A module `N` has nonzero Krull–Schmidt multiplicity in a finite-length module `M` if and only
if `N` is indecomposable and isomorphic to a complemented submodule of `M`. -/
theorem indecomposableMultiplicity_ne_zero_iff :
    TauCeti.indecomposableMultiplicity A M N ≠ 0 ↔
      TauCeti.IsIndecomposableModule A N ∧
        ∃ P Q : Submodule A M, IsCompl P Q ∧ Nonempty (P ≃ₗ[A] N) := by
  constructor
  · intro h
    classical
    have hN : TauCeti.IsIndecomposableModule A N :=
      TauCeti.isIndecomposableModule_of_indecomposableMultiplicity_ne_zero h
    obtain ⟨s, hs, hsi, hsup⟩ :=
      Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := A) (⊤ : Submodule A M)
    have hcard : Nat.card {P : Submodule A M // P ∈ s ∧ Nonempty (↥P ≃ₗ[A] N)} ≠ 0 := by
      rwa [← TauCeti.decompositionMultiplicity_def,
        TauCeti.decompositionMultiplicity_eq_indecomposableMultiplicity_of_supIndep hs hsi hsup]
    have hne : Nonempty {P : Submodule A M // P ∈ s ∧ Nonempty (↥P ≃ₗ[A] N)} := by
      rw [← not_isEmpty_iff]
      exact fun _ ↦ hcard Nat.card_of_isEmpty
    obtain ⟨⟨P, hPs, he⟩⟩ := hne
    exact ⟨hN, P, (s.erase P).sup id, hsi.isCompl_sup_erase hsup hPs, he⟩
  · rintro ⟨hN, P, Q, hPQ, ⟨e⟩⟩
    rw [TauCeti.indecomposableMultiplicity_eq_add_of_isCompl hPQ,
      TauCeti.indecomposableMultiplicity_self (hN.of_linearEquiv e.symm) e]
    omega

/-- A module `N` has positive Krull–Schmidt multiplicity in a finite-length module `M` if and only
if `N` is indecomposable and isomorphic to a complemented submodule of `M`. -/
theorem indecomposableMultiplicity_pos_iff :
    0 < TauCeti.indecomposableMultiplicity A M N ↔
      TauCeti.IsIndecomposableModule A N ∧
        ∃ P Q : Submodule A M, IsCompl P Q ∧ Nonempty (P ≃ₗ[A] N) :=
  Nat.pos_iff_ne_zero.trans indecomposableMultiplicity_ne_zero_iff

/-- A module `N` has nonzero Krull–Schmidt multiplicity in a finite-length module `M` if and only
if `N` is indecomposable and `M` splits externally as `N × K` for some submodule `K` of `M`. -/
theorem indecomposableMultiplicity_ne_zero_iff_exists_prod :
    TauCeti.indecomposableMultiplicity A M N ≠ 0 ↔
      TauCeti.IsIndecomposableModule A N ∧
        ∃ K : Submodule A M, Nonempty (M ≃ₗ[A] (N × K)) := by
  rw [indecomposableMultiplicity_ne_zero_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨P, Q, hPQ, ⟨e⟩⟩
    exact ⟨Q, ⟨(Submodule.prodEquivOfIsCompl P Q hPQ).symm.trans
      (e.prodCongr (LinearEquiv.refl A Q))⟩⟩
  · rintro ⟨K, ⟨e⟩⟩
    let P : Submodule A M := (LinearMap.range (LinearMap.inl A N K)).map (e.symm : (N × K) →ₗ[A] M)
    let Q : Submodule A M := (LinearMap.range (LinearMap.inr A N K)).map (e.symm : (N × K) →ₗ[A] M)
    have hPQ : IsCompl P Q :=
      (Submodule.orderIsoMapComap e.symm).isCompl LinearMap.isCompl_range_inl_inr
    have ePN : P ≃ₗ[A] N :=
      (Submodule.equivMapOfInjective (e.symm : (N × K) →ₗ[A] M) e.symm.injective _).symm.trans
        (LinearEquiv.ofInjective (LinearMap.inl A N K) LinearMap.inl_injective).symm
    exact ⟨P, Q, hPQ, ⟨ePN⟩⟩

/-- A module `N` has positive Krull–Schmidt multiplicity in a finite-length module `M` if and only
if `N` is indecomposable and `M` splits externally as `N × K` for some submodule `K` of `M`. -/
theorem indecomposableMultiplicity_pos_iff_exists_prod :
    0 < TauCeti.indecomposableMultiplicity A M N ↔
      TauCeti.IsIndecomposableModule A N ∧
        ∃ K : Submodule A M, Nonempty (M ≃ₗ[A] (N × K)) :=
  Nat.pos_iff_ne_zero.trans indecomposableMultiplicity_ne_zero_iff_exists_prod

/-- Given an external direct-sum decomposition `M ≃ₗ[A] ⨁ i, P i` of a finite-length module `M`
into indecomposable modules `P i`, the index type `ι` is finite. -/
theorem finite_of_linearEquiv_directSum_isIndecomposableModule {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] (e : M ≃ₗ[A] ⨁ i, P i)
    (hP : ∀ i, TauCeti.IsIndecomposableModule A (P i)) :
    Finite ι := by
  obtain ⟨σ, -⟩ := TauCeti.exists_equiv_linearEquiv_of_directSum
    (chosenDirectSumEquiv (A := A) (M := M)) e
    (fun Q ↦ chosenDecomposition_isIndecomposable (A := A) Q.val Q.property) hP
  exact Finite.of_equiv _ σ

/-- Given an external direct-sum decomposition `M ≃ₗ[A] ⨁ i, P i` of a finite-length module `M`
into indecomposable modules `P i`, the Krull–Schmidt multiplicity of `N` in `M` equals the number
of indices `i` with `P i` linearly equivalent to `N`. -/
theorem indecomposableMultiplicity_eq_natCard_of_directSum {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] (e : M ≃ₗ[A] ⨁ i, P i)
    (hP : ∀ i, TauCeti.IsIndecomposableModule A (P i)) :
    TauCeti.indecomposableMultiplicity A M N = Nat.card {i : ι // Nonempty (P i ≃ₗ[A] N)} := by
  obtain ⟨σ, hσ⟩ := TauCeti.exists_equiv_linearEquiv_of_directSum
    (chosenDirectSumEquiv (A := A) (M := M)) e
    (fun Q ↦ chosenDecomposition_isIndecomposable (A := A) Q.val Q.property) hP
  rw [← TauCeti.decompositionMultiplicity_eq_indecomposableMultiplicity
      chosenDecomposition_isIndecomposable chosenDecomposition_isInternal,
    TauCeti.decompositionMultiplicity_def]
  refine Nat.card_congr <|
    (Equiv.subtypeSubtypeEquivSubtypeInter (· ∈ chosenDecomposition A M) _).symm.trans <|
      Equiv.subtypeEquiv σ fun Q ↦ ?_
  exact ⟨fun h ↦ h.map ((hσ Q).some.symm.trans ·), fun h ↦ h.map ((hσ Q).some.trans ·)⟩

end OccurrenceAndBounds

section IndexedAdditivity

variable {A : Type u} [Ring A] {N : Type w} [AddCommGroup N] [Module A N]

/-- Krull–Schmidt multiplicity is additive across a finite indexed product of finite-length
modules. -/
theorem indecomposableMultiplicity_pi : ∀ {ι : Type*} [Fintype ι] (P : ι → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [∀ i, IsNoetherian A (P i)] [∀ i, IsArtinian A (P i)],
    TauCeti.indecomposableMultiplicity A (∀ i, P i) N =
      ∑ i, TauCeti.indecomposableMultiplicity A (P i) N := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih P _ _ _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (LinearEquiv.piCongrLeft A P e),
      ih, e.sum_comp (fun i ↦ TauCeti.indecomposableMultiplicity A (P i) N)]
  · intro P _ _ _ _
    simp
  · intro α _ ih P _ _ _ _
    rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv (LinearEquiv.piOptionEquivProd A),
      TauCeti.indecomposableMultiplicity_prod, ih, add_comm, Fintype.sum_option, add_comm]

/-- Krull–Schmidt multiplicity in `Fin n → M` scales by `n` for any finite-length module `M`. -/
@[simp]
theorem indecomposableMultiplicity_fin_pi {M : Type v} [AddCommGroup M] [Module A M]
    [IsNoetherian A M] [IsArtinian A M] (n : ℕ) :
    TauCeti.indecomposableMultiplicity A (Fin n → M) N =
      n * TauCeti.indecomposableMultiplicity A M N := by
  simp [indecomposableMultiplicity_pi]

/-- Krull–Schmidt multiplicity is additive across a finite external direct sum of finite-length
modules. -/
theorem indecomposableMultiplicity_directSum {ι : Type*} [Fintype ι] (P : ι → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [∀ i, IsNoetherian A (P i)] [∀ i, IsArtinian A (P i)] :
    TauCeti.indecomposableMultiplicity A (⨁ i, P i) N =
      ∑ i, TauCeti.indecomposableMultiplicity A (P i) N := by
  rw [TauCeti.indecomposableMultiplicity_eq_of_linearEquiv
    (DirectSum.linearEquivFunOnFintype A ι P), indecomposableMultiplicity_pi]

end IndexedAdditivity

/-! ### Total indecomposable summand count and composition length -/

/-- The total number of indecomposable summands in an indecomposable decomposition of an Artinian
`A`-module `M`. When `M` also satisfies the ascending chain condition (hence has finite length),
`Module.card_eq_indecomposableSummandCount` and
`Module.natCard_eq_indecomposableSummandCount_of_directSum` show that every internal or external
indecomposable decomposition of `M` has this exact cardinality. -/
noncomputable def indecomposableSummandCount (A : Type u) [Ring A] (M : Type v)
    [AddCommGroup M] [Module A M] [IsArtinian A M] : ℕ :=
  (TauCeti.exists_isInternal_isIndecomposableModule (A := A) (M := M)).choose.card

section SummandCountArtinian

variable {A : Type u} [Ring A] {M : Type v} [AddCommGroup M] [Module A M] [IsArtinian A M]

/-- Defining equation of `Module.indecomposableSummandCount`. -/
theorem indecomposableSummandCount_def :
    indecomposableSummandCount A M =
      (TauCeti.exists_isInternal_isIndecomposableModule (A := A) (M := M)).choose.card := by
  rfl

/-- A subsingleton module has zero indecomposable summands. -/
@[simp, grind =]
theorem indecomposableSummandCount_of_subsingleton [Subsingleton M] :
    indecomposableSummandCount A M = 0 := by
  rw [indecomposableSummandCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  exact fun P hP ↦ not_nontrivial P (chosenDecomposition_isIndecomposable P hP).nontrivial

/-- An Artinian module has zero indecomposable summands if and only if it is a subsingleton. -/
theorem indecomposableSummandCount_eq_zero_iff :
    indecomposableSummandCount A M = 0 ↔ Subsingleton M := by
  refine ⟨fun h ↦ ?_, fun _ ↦ indecomposableSummandCount_of_subsingleton⟩
  have h0 : chosenDecomposition A M = ∅ :=
    Finset.card_eq_zero.mp (indecomposableSummandCount_def.symm.trans h)
  have hemp : IsEmpty (chosenDecomposition A M) := by
    rw [h0]
    infer_instance
  have htop : ⨆ P : chosenDecomposition A M, (P : Submodule A M) = ⊤ :=
    chosenDecomposition_isInternal.submodule_iSup_eq_top
  rw [iSup_of_empty] at htop
  exact (Submodule.subsingleton_iff A).mp (subsingleton_of_bot_eq_top htop)

/-- An Artinian module has a positive number of indecomposable summands if and only if it is
nontrivial. -/
theorem indecomposableSummandCount_pos_iff :
    0 < indecomposableSummandCount A M ↔ Nontrivial M := by
  rw [Nat.pos_iff_ne_zero, ne_eq, indecomposableSummandCount_eq_zero_iff,
    not_subsingleton_iff_nontrivial]

/-- An Artinian module has indecomposable summand count equal to `1` if and only if it is
indecomposable. -/
theorem indecomposableSummandCount_eq_one_iff :
    indecomposableSummandCount A M = 1 ↔ TauCeti.IsIndecomposableModule A M := by
  classical
  let s := chosenDecomposition A M
  obtain ⟨hind, hsup⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (chosenDecomposition_isInternal (A := A) (M := M))
  have hsup' : s.sup id = (⊤ : Submodule A M) := by
    simpa only [Finset.sup_eq_iSup, iSup_subtype, id_eq] using hsup
  rw [indecomposableSummandCount_def]
  change s.card = 1 ↔ TauCeti.IsIndecomposableModule A M
  constructor
  · intro hcard
    obtain ⟨P, hP⟩ := Finset.card_eq_one.mp hcard
    have hPmem : P ∈ s := hP ▸ Finset.mem_singleton_self P
    have hPtop : P = ⊤ := by simpa [hP] using hsup'
    exact (chosenDecomposition_isIndecomposable P hPmem).of_linearEquiv
      ((LinearEquiv.ofEq P ⊤ hPtop).trans Submodule.topEquiv)
  · intro hM
    have hPtop : ∀ P ∈ s, P = ⊤ := fun P hP ↦ by
      have hcompl : IsCompl P ((s.erase P).sup id) := hind.supIndep.isCompl_sup_erase hsup' hP
      rcases hM.eq_bot_or_eq_bot hcompl with hPbot | hrest
      · exact (Submodule.nontrivial_iff_ne_bot.mp
          (chosenDecomposition_isIndecomposable P hP).nontrivial hPbot).elim
      · exact eq_top_of_isCompl_bot (hrest ▸ hcompl)
    have hne : s.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hs0
      have := hM.nontrivial
      exact top_ne_bot (α := Submodule A M) (by simpa [hs0] using hsup'.symm)
    obtain ⟨P, hP⟩ := hne
    have htop : (⊤ : Submodule A M) ∈ s := hPtop P hP ▸ hP
    rw [Finset.eq_singleton_iff_unique_mem.mpr ⟨htop, hPtop⟩, Finset.card_singleton]

/-- The total number of indecomposable summands of an Artinian module is bounded above by its
composition length. -/
theorem indecomposableSummandCount_coe_le_length :
    (indecomposableSummandCount A M : ℕ∞) ≤ Module.length A M := by
  rw [indecomposableSummandCount_def, length_eq_sum_of_isInternal chosenDecomposition_isInternal]
  change ((chosenDecomposition A M).card : ℕ∞) ≤ ∑ P ∈ chosenDecomposition A M, Module.length A P
  have hone : ∀ P ∈ chosenDecomposition A M, (1 : ℕ∞) ≤ Module.length A P := fun P hP ↦ by
    have := (chosenDecomposition_isIndecomposable P hP).nontrivial
    exact Order.one_le_iff_pos.mpr Module.length_pos
  simpa using Finset.sum_le_sum hone

/-- An Artinian module has indecomposable summand count equal to its composition length if and only
if it is semisimple. -/
theorem indecomposableSummandCount_coe_eq_length_iff_isSemisimpleModule :
    (indecomposableSummandCount A M : ℕ∞) = Module.length A M ↔ IsSemisimpleModule A M := by
  let s := chosenDecomposition A M
  let e : M ≃ₗ[A] ∀ P : s, (P : Submodule A M) :=
    (chosenDirectSumEquiv (A := A) (M := M)).trans
      (DirectSum.linearEquivFunOnFintype A s (fun P : s ↦ (P : Submodule A M)))
  rw [indecomposableSummandCount_def, length_eq_sum_of_isInternal chosenDecomposition_isInternal]
  change (s.card : ℕ∞) = ∑ P ∈ s, Module.length A P ↔ IsSemisimpleModule A M
  constructor
  · intro hsum
    have hone : ∀ P ∈ s, (1 : ℕ∞) ≤ Module.length A P := fun P hP ↦ by
      have := (chosenDecomposition_isIndecomposable P hP).nontrivial
      exact Order.one_le_iff_pos.mpr Module.length_pos
    have hall : ∀ P ∈ s, Module.length A P = 1 := eq_one_of_one_le_of_sum_eq_card hone hsum
    have : ∀ P : s, IsSemisimpleModule A (P : Submodule A M) := fun P ↦ by
      have : IsSimpleModule A (P : Submodule A M) := Module.length_eq_one_iff.mp (hall P P.property)
      infer_instance
    exact e.isSemisimpleModule_iff.mpr inferInstance
  · intro _
    have hall : ∀ P ∈ s, Module.length A P = 1 := fun P hP ↦ by
      have : IsSemisimpleModule A P := IsSemisimpleModule.of_injective P.subtype P.injective_subtype
      have : IsSimpleModule A P := (chosenDecomposition_isIndecomposable P hP).isSimpleModule
      exact Module.length_eq_one A P
    simp [Finset.sum_congr rfl hall]

end SummandCountArtinian

section SummandCountFiniteLength

variable {A : Type u} [Ring A]
variable {M : Type v} [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]

/-- Every internal decomposition of a finite-length module into a `Finset` of indecomposable
submodules has cardinality equal to `Module.indecomposableSummandCount A M`. -/
theorem card_eq_indecomposableSummandCount {s : Finset (Submodule A M)}
    (hs : ∀ P ∈ s, TauCeti.IsIndecomposableModule A P)
    (hsi : DirectSum.IsInternal fun P : s ↦ (P : Submodule A M)) :
    s.card = indecomposableSummandCount A M := by
  rw [indecomposableSummandCount_def]
  exact TauCeti.card_eq_card_of_finset
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩) hs hsi
    chosenDecomposition_isIndecomposable chosenDecomposition_isInternal

/-- Every external direct-sum decomposition `M ≃ₗ[A] ⨁ i, P i` of a finite-length module `M` into
indecomposable modules `P i` has index cardinality `Module.indecomposableSummandCount A M`. -/
theorem natCard_eq_indecomposableSummandCount_of_directSum {ι : Type*} {P : ι → Type*}
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)] (e : M ≃ₗ[A] ⨁ i, P i)
    (hP : ∀ i, TauCeti.IsIndecomposableModule A (P i)) :
    Nat.card ι = indecomposableSummandCount A M := by
  rw [TauCeti.card_eq_card_of_directSum e (chosenDirectSumEquiv (A := A) (M := M)) hP
      (fun Q ↦ chosenDecomposition_isIndecomposable (A := A) Q.val Q.property),
    Nat.card_eq_fintype_card, Fintype.card_coe, indecomposableSummandCount_def]
  rfl

/-- The indecomposable summand count of a finite-length module is invariant under `A`-linear
equivalence. -/
theorem indecomposableSummandCount_congr {M' : Type v'} [AddCommGroup M'] [Module A M']
    [IsArtinian A M'] (e : M ≃ₗ[A] M') :
    indecomposableSummandCount A M = indecomposableSummandCount A M' := by
  have : IsNoetherian A M' := isNoetherian_of_linearEquiv e
  rw [← natCard_eq_indecomposableSummandCount_of_directSum
      (e.symm.trans (chosenDirectSumEquiv (A := A) (M := M)))
      (fun Q ↦ chosenDecomposition_isIndecomposable (A := A) Q.val Q.property),
    Nat.card_eq_fintype_card, Fintype.card_coe, indecomposableSummandCount_def]
  rfl

/-- The indecomposable summand count is additive on binary products of finite-length modules. -/
@[simp, grind =]
theorem indecomposableSummandCount_prod {M' : Type v'} [AddCommGroup M'] [Module A M']
    [IsNoetherian A M'] [IsArtinian A M'] :
    indecomposableSummandCount A (M × M') =
      indecomposableSummandCount A M + indecomposableSummandCount A M' := by
  classical
  obtain ⟨s, hs, hsi, hsup⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := A) (⊤ : Submodule A M)
  obtain ⟨t, ht, hti, htup⟩ :=
    Submodule.exists_finset_isIndecomposableModule_supIndep_sup_eq (A := A) (⊤ : Submodule A M')
  set s' := s.image (Submodule.map (LinearMap.inl A M M')) with hs'
  set t' := t.image (Submodule.map (LinearMap.inr A M M')) with ht'
  have hsup' : s'.sup id = LinearMap.range (LinearMap.inl A M M') :=
    hs' ▸ LinearMap.sup_image_map_eq_range_of_sup_eq_top _ hsup
  have htup' : t'.sup id = LinearMap.range (LinearMap.inr A M M') :=
    ht' ▸ LinearMap.sup_image_map_eq_range_of_sup_eq_top _ htup
  have hind : ∀ Q ∈ s' ∪ t', TauCeti.IsIndecomposableModule A Q := by
    rintro Q hQ
    rcases Finset.mem_union.mp hQ with hQ | hQ
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
      exact (hs P hP).of_linearEquiv (Submodule.equivMapOfInjective _ LinearMap.inl_injective P)
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
      exact (ht P hP).of_linearEquiv (Submodule.equivMapOfInjective _ LinearMap.inr_injective P)
  have hdisj : Disjoint (s'.sup id) (t'.sup id) := by
    rw [hsup', htup']
    exact LinearMap.isCompl_range_inl_inr.disjoint
  have hfdisj : Disjoint s' t' := by
    refine Finset.disjoint_left.mpr fun Q hQs hQt ↦ ?_
    have hQbot : Q = ⊥ :=
      le_bot_iff.mp (disjoint_iff.mp hdisj ▸ le_inf (Finset.le_sup (f := id) hQs)
        (Finset.le_sup (f := id) hQt))
    exact Submodule.nontrivial_iff_ne_bot.mp
      (hind Q (Finset.mem_union_left _ hQs)).nontrivial hQbot
  have hsi_union : DirectSum.IsInternal fun Q : (s' ∪ t' : Finset _) ↦
      (Q : Submodule A (M × M')) :=
    isInternal_of_supIndep
      ((LinearMap.supIndep_image_map (LinearMap.inl A M M') LinearMap.inl_injective hsi).union
        (LinearMap.supIndep_image_map (LinearMap.inr A M M') LinearMap.inr_injective hti) hdisj)
      (by rw [Finset.sup_union, hsup', htup']; exact LinearMap.sup_range_inl_inr)
  rw [← card_eq_indecomposableSummandCount hind hsi_union, Finset.card_union_of_disjoint hfdisj,
    hs', ht', Finset.card_image_of_injective _ (Submodule.map_injective_of_injective
      LinearMap.inl_injective),
    Finset.card_image_of_injective _ (Submodule.map_injective_of_injective
      LinearMap.inr_injective),
    card_eq_indecomposableSummandCount hs (isInternal_of_supIndep hsi hsup),
    card_eq_indecomposableSummandCount ht (isInternal_of_supIndep hti htup)]

/-- The indecomposable summand count is additive across complementary submodules of a finite-length
module. -/
theorem indecomposableSummandCount_eq_add_of_isCompl {P Q : Submodule A M} (h : IsCompl P Q) :
    indecomposableSummandCount A M =
      indecomposableSummandCount A P + indecomposableSummandCount A Q := by
  rw [← indecomposableSummandCount_prod,
    indecomposableSummandCount_congr (Submodule.prodEquivOfIsCompl P Q h)]

/-- The indecomposable summand count of `Fin n → M` scales by `n` for any finite-length module
`M`. -/
@[simp]
theorem indecomposableSummandCount_fin_pi (n : ℕ) :
    indecomposableSummandCount A (Fin n → M) = n * indecomposableSummandCount A M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [indecomposableSummandCount_congr (Fin.consLinearEquiv A (fun _ : Fin (n + 1) ↦ M)).symm,
      indecomposableSummandCount_prod, ih, Nat.succ_mul, add_comm]

/-- For any module `N` and any finite-length module `M`, the product of the Krull–Schmidt
multiplicity of `N` in `M` with `Module.length A N` is bounded above by `Module.length A M`. -/
theorem indecomposableMultiplicity_mul_length_le_length {N : Type w} [AddCommGroup N]
    [Module A N] :
    (TauCeti.indecomposableMultiplicity A M N : ℕ∞) * Module.length A N ≤ Module.length A M := by
  classical
  let s := chosenDecomposition A M
  let sN := s.filter fun P : Submodule A M ↦ Nonempty (↥P ≃ₗ[A] N)
  have hmult : TauCeti.indecomposableMultiplicity A M N = sN.card := by
    rw [← TauCeti.decompositionMultiplicity_eq_indecomposableMultiplicity
        chosenDecomposition_isIndecomposable chosenDecomposition_isInternal,
      TauCeti.decompositionMultiplicity_eq_card_filter]
  calc (TauCeti.indecomposableMultiplicity A M N : ℕ∞) * Module.length A N
      = (sN.card : ℕ∞) * Module.length A N := by rw [hmult]
    _ = ∑ P ∈ sN, Module.length A N := by simp
    _ = ∑ P ∈ sN, Module.length A P :=
        Finset.sum_congr rfl fun P hP ↦ (Finset.mem_filter.mp hP).2.some.length_eq.symm
    _ ≤ ∑ P ∈ s, Module.length A P := Finset.sum_le_sum_of_subset (Finset.filter_subset _ s)
    _ = Module.length A M := (length_eq_sum_of_isInternal chosenDecomposition_isInternal).symm

/-- Any module `N` occurring with positive Krull–Schmidt multiplicity in a finite-length module `M`
has finite length. -/
theorem isFiniteLength_of_indecomposableMultiplicity_pos {N : Type w} [AddCommGroup N]
    [Module A N] (h : 0 < TauCeti.indecomposableMultiplicity A M N) :
    IsFiniteLength A N := by
  obtain ⟨-, P, -, -, ⟨e⟩⟩ := indecomposableMultiplicity_pos_iff.mp h
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_linearEquiv e, isArtinian_of_linearEquiv e⟩

/-- Any module `N` occurring with positive Krull–Schmidt multiplicity in a finite-length module `M`
satisfies `1 ≤ Module.length A N`, `Module.length A N ≤ Module.length A M`, and
`Module.length A M < ⊤`. -/
theorem one_le_length_and_length_le_of_indecomposableMultiplicity_pos {N : Type w} [AddCommGroup N]
    [Module A N] (h : 0 < TauCeti.indecomposableMultiplicity A M N) :
    1 ≤ Module.length A N ∧ Module.length A N ≤ Module.length A M ∧ Module.length A M < ⊤ := by
  obtain ⟨hN, P, -, -, ⟨e⟩⟩ := indecomposableMultiplicity_pos_iff.mp h
  have := hN.nontrivial
  refine ⟨Order.one_le_iff_pos.mpr Module.length_pos, ?_, Module.length_ne_top.lt_top⟩
  rw [← e.length_eq]
  exact Module.length_le_of_injective P.subtype P.injective_subtype

end SummandCountFiniteLength

section SummandCountIndexed

variable {A : Type u} [Ring A]

/-- The indecomposable summand count is additive across a finite indexed product of finite-length
modules. -/
theorem indecomposableSummandCount_pi : ∀ {ι : Type*} [Fintype ι] (P : ι → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [∀ i, IsNoetherian A (P i)] [∀ i, IsArtinian A (P i)],
    indecomposableSummandCount A (∀ i, P i) = ∑ i, indecomposableSummandCount A (P i) := by
  apply Fintype.induction_empty_option
  · intro α β _ e ih P _ _ _ _
    let _ : Fintype α := Fintype.ofEquiv β e.symm
    rw [← indecomposableSummandCount_congr (LinearEquiv.piCongrLeft A P e), ih,
      e.sum_comp (fun i ↦ indecomposableSummandCount A (P i))]
  · intro P _ _ _ _
    simp
  · intro α _ ih P _ _ _ _
    rw [indecomposableSummandCount_congr (LinearEquiv.piOptionEquivProd A),
      indecomposableSummandCount_prod, ih, add_comm, Fintype.sum_option, add_comm]

/-- The indecomposable summand count is additive across a finite external direct sum of
finite-length modules. -/
theorem indecomposableSummandCount_directSum {ι : Type*} [Fintype ι] (P : ι → Type v)
    [∀ i, AddCommGroup (P i)] [∀ i, Module A (P i)]
    [∀ i, IsNoetherian A (P i)] [∀ i, IsArtinian A (P i)] :
    indecomposableSummandCount A (⨁ i, P i) = ∑ i, indecomposableSummandCount A (P i) := by
  rw [indecomposableSummandCount_congr (DirectSum.linearEquivFunOnFintype A ι P),
    indecomposableSummandCount_pi]

end SummandCountIndexed

/-! ### Multiplicity isomorphism completeness -/

section IsomorphismCompleteness

variable {A : Type u} [Ring A]
variable {M : Type v} [AddCommGroup M] [Module A M] [IsNoetherian A M] [IsArtinian A M]
variable {M' : Type v'} [AddCommGroup M'] [Module A M'] [IsNoetherian A M'] [IsArtinian A M']

/-- Two finite-length `A`-modules `M` and `M'` are `A`-linearly equivalent if and only if every
indecomposable submodule `Q` of `M × M'` occurs with the same Krull–Schmidt multiplicity in `M` and
in `M'`. -/
theorem nonempty_linearEquiv_iff_forall_isIndecomposableModule_multiplicity_eq :
    Nonempty (M ≃ₗ[A] M') ↔
      ∀ Q : Submodule A (M × M'), TauCeti.IsIndecomposableModule A Q →
        TauCeti.indecomposableMultiplicity A M Q =
          TauCeti.indecomposableMultiplicity A M' Q := by
  constructor
  · rintro ⟨e⟩ Q -
    exact TauCeti.indecomposableMultiplicity_eq_of_linearEquiv e
  · intro h
    obtain ⟨s, hs, ⟨eM⟩⟩ :=
      TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := A) (M := M)
    obtain ⟨t, ht, ⟨eM'⟩⟩ :=
      TauCeti.exists_linearEquiv_directSum_isIndecomposableModule (A := A) (M := M')
    let c : s ⊕ t → Submodule A (M × M') :=
      Sum.elim (fun P ↦ (P : Submodule A M).map (LinearMap.inl A M M'))
        (fun P' ↦ (P' : Submodule A M').map (LinearMap.inr A M M'))
    let eInl (P : s) : (P : Submodule A M) ≃ₗ[A] c (.inl P) :=
      Submodule.equivMapOfInjective (LinearMap.inl A M M') LinearMap.inl_injective P
    let eInr (P' : t) : (P' : Submodule A M') ≃ₗ[A] c (.inr P') :=
      Submodule.equivMapOfInjective (LinearMap.inr A M M') LinearMap.inr_injective P'
    have hc : ∀ x, TauCeti.IsIndecomposableModule A (c x) := by
      rintro (P | P')
      · exact (hs P P.property).of_linearEquiv (eInl P)
      · exact (ht P' P'.property).of_linearEquiv (eInr P')
    let isoSetoid : Setoid (s ⊕ t) :=
      { r x y := Nonempty (c x ≃ₗ[A] c y)
        iseqv := ⟨fun _ ↦ ⟨LinearEquiv.refl A _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
          fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩⟩ }
    have hcount (x : s ⊕ t) :
        Nat.card {P : s // Quotient.mk isoSetoid (.inl P) = Quotient.mk isoSetoid x} =
          Nat.card {P' : t // Quotient.mk isoSetoid (.inr P') = Quotient.mk isoSetoid x} := by
      simp only [Quotient.eq]
      have hL : Nat.card {P : s // isoSetoid.r (.inl P) x} =
          TauCeti.indecomposableMultiplicity A M (c x) := by
        rw [indecomposableMultiplicity_eq_natCard_of_directSum eM (fun P ↦ hs P P.property)]
        exact Nat.card_congr <| Equiv.subtypeEquivRight fun P ↦
          ⟨fun ⟨e⟩ ↦ ⟨(eInl P).trans e⟩, fun ⟨e⟩ ↦ ⟨(eInl P).symm.trans e⟩⟩
      have hR : Nat.card {P' : t // isoSetoid.r (.inr P') x} =
          TauCeti.indecomposableMultiplicity A M' (c x) := by
        rw [indecomposableMultiplicity_eq_natCard_of_directSum eM' (fun P' ↦ ht P' P'.property)]
        exact Nat.card_congr <| Equiv.subtypeEquivRight fun P' ↦
          ⟨fun ⟨e⟩ ↦ ⟨(eInr P').trans e⟩, fun ⟨e⟩ ↦ ⟨(eInr P').symm.trans e⟩⟩
      exact hL.trans ((h (c x) (hc x)).trans hR.symm)
    let efiber (q : Quotient isoSetoid) :
        {P : s // Quotient.mk isoSetoid (.inl P) = q} ≃
          {P' : t // Quotient.mk isoSetoid (.inr P') = q} :=
      (Finite.card_eq.mp <| by
        obtain ⟨x, rfl⟩ := Quotient.exists_rep q
        exact hcount x).some
    let σ : s ≃ t := Equiv.ofFiberEquiv efiber
    have hσ (P : s) : Nonempty ((P : Submodule A M) ≃ₗ[A] (σ P : Submodule A M')) := by
      obtain ⟨e⟩ := Quotient.exact (Equiv.ofFiberEquiv_map efiber P)
      exact ⟨(eInl P).trans (e.symm.trans (eInr (σ P)).symm)⟩
    exact ⟨eM.trans <|
      (DirectSum.linearEquivFunOnFintype A s (fun P : s ↦ (P : Submodule A M))).trans <|
      (LinearEquiv.piCongrRight fun P ↦ (hσ P).some).trans <|
      (LinearEquiv.piCongrLeft A (fun P' : t ↦ (P' : Submodule A M')) σ).trans <|
      (DirectSum.linearEquivFunOnFintype A t (fun P' : t ↦ (P' : Submodule A M'))).symm.trans
      eM'.symm⟩

/-- Two finite-length `A`-modules `M` and `M'` are `A`-linearly equivalent if and only if every
submodule `Q` of `M × M'` has the same Krull–Schmidt multiplicity in `M` and in `M'`. -/
theorem nonempty_linearEquiv_iff_forall_indecomposableMultiplicity_eq :
    Nonempty (M ≃ₗ[A] M') ↔
      ∀ Q : Submodule A (M × M'),
        TauCeti.indecomposableMultiplicity A M Q =
          TauCeti.indecomposableMultiplicity A M' Q := by
  constructor
  · rintro ⟨e⟩ Q
    exact TauCeti.indecomposableMultiplicity_eq_of_linearEquiv e
  · intro h
    refine nonempty_linearEquiv_iff_forall_isIndecomposableModule_multiplicity_eq.mpr ?_
    rintro Q -
    exact h Q

end IsomorphismCompleteness

/-! ### Concrete nontrivial witnesses -/

section Witnesses

/-- The `3`-dimensional rational vector space `Fin 3 → ℚ` decomposes into `3` indecomposable
`ℚ`-summands. -/
theorem indecomposableSummandCount_rat_fin_three :
    indecomposableSummandCount ℚ (Fin 3 → ℚ) = 3 := by
  rw [indecomposableSummandCount_fin_pi,
    indecomposableSummandCount_eq_one_iff.mpr (TauCeti.isIndecomposableModule_self ℚ)]

/-- The regular `1`-dimensional module `ℚ` occurs with Krull–Schmidt multiplicity `3` in
`Fin 3 → ℚ`. -/
theorem indecomposableMultiplicity_rat_fin_three_self :
    TauCeti.indecomposableMultiplicity ℚ (Fin 3 → ℚ) ℚ = 3 := by
  rw [indecomposableMultiplicity_fin_pi,
    TauCeti.indecomposableMultiplicity_self (TauCeti.isIndecomposableModule_self ℚ)
      (LinearEquiv.refl ℚ ℚ)]

/-- The decomposable `2`-dimensional `ℚ`-module `ℚ × ℚ` has Krull–Schmidt multiplicity `0` in
`Fin 3 → ℚ`. -/
theorem indecomposableMultiplicity_rat_fin_three_prod_eq_zero :
    TauCeti.indecomposableMultiplicity ℚ (Fin 3 → ℚ) (ℚ × ℚ) = 0 := by
  refine TauCeti.indecomposableMultiplicity_eq_zero_of_not_isIndecomposableModule fun h ↦ ?_
  have h1 : indecomposableSummandCount ℚ (ℚ × ℚ) = 1 :=
    indecomposableSummandCount_eq_one_iff.mpr h
  have h2 : indecomposableSummandCount ℚ (ℚ × ℚ) = 2 := by
    rw [indecomposableSummandCount_prod,
      indecomposableSummandCount_eq_one_iff.mpr (TauCeti.isIndecomposableModule_self ℚ)]
  omega

/-- The `3`-dimensional rational vector space `Fin 3 → ℚ` has composition length `3`, witnessing
equality in `Module.indecomposableSummandCount_coe_eq_length_iff_isSemisimpleModule`. -/
theorem length_rat_fin_three : Module.length ℚ (Fin 3 → ℚ) = 3 := by
  rw [← (indecomposableSummandCount_coe_eq_length_iff_isSemisimpleModule
      (A := ℚ) (M := Fin 3 → ℚ)).mpr inferInstance,
    indecomposableSummandCount_rat_fin_three]
  rfl

/-- The cyclic abelian group `ZMod 4` is indecomposable as a `ℤ`-module. -/
theorem isIndecomposableModule_int_zmod_four : TauCeti.IsIndecomposableModule ℤ (ZMod 4) := by
  rw [TauCeti.isIndecomposableModule_iff_isIndecomposableModule_of_algebraMap_surjective
    (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 4))),
    TauCeti.isIndecomposableModule_self_iff]
  refine ⟨⟨⟨0, 1, by decide⟩⟩, ?_⟩
  change ∀ e : ZMod 4, e * e = e → e = 0 ∨ e = 1
  decide

/-- The indecomposable `ℤ`-module `ZMod 4` occurs with Krull–Schmidt multiplicity `1` in itself. -/
theorem indecomposableMultiplicity_int_zmod_four_self :
    TauCeti.indecomposableMultiplicity ℤ (ZMod 4) (ZMod 4) = 1 :=
  TauCeti.indecomposableMultiplicity_self isIndecomposableModule_int_zmod_four
    (LinearEquiv.refl ℤ (ZMod 4))

/-- The simple `ℤ`-module `ZMod 2` has Krull–Schmidt multiplicity `0` in `ZMod 4`. -/
theorem indecomposableMultiplicity_int_zmod_four_zmod_two :
    TauCeti.indecomposableMultiplicity ℤ (ZMod 4) (ZMod 2) = 0 :=
  TauCeti.indecomposableMultiplicity_eq_zero_of_isEmpty_linearEquiv
    isIndecomposableModule_int_zmod_four
    ⟨fun e ↦ absurd (Fintype.card_congr e.toEquiv) (by decide)⟩

/-- As an indecomposable `ℤ`-module, `ZMod 4` has indecomposable summand count equal to `1`. -/
theorem indecomposableSummandCount_int_zmod_four :
    indecomposableSummandCount ℤ (ZMod 4) = 1 :=
  indecomposableSummandCount_eq_one_iff.mpr isIndecomposableModule_int_zmod_four

/-- As a `ℤ`-module, `ZMod 4` has composition length `2` via the non-split extension
`0 → ZMod 2 → ZMod 4 → ZMod 2 → 0`. -/
theorem length_int_zmod_four : Module.length ℤ (ZMod 4) = 2 := by
  let f : ZMod 2 →ₗ[ℤ] ZMod 4 :=
    (AddMonoidHom.mk' (fun x : ZMod 2 ↦ (2 * x.val : ZMod 4)) (by decide)).toIntLinearMap
  let g : ZMod 4 →ₗ[ℤ] ZMod 2 :=
    (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom.toIntLinearMap
  have hf : Function.Injective f := by decide
  have hg : Function.Surjective g := by decide
  have hfg : Function.Exact f g := by
    intro x
    change g x = 0 ↔ ∃ y : ZMod 2, f y = x
    revert x
    decide
  have hlen2 : Module.length ℤ (ZMod 2) = 1 := by
    rw [Module.length_eq_of_surjective (S := ℤ) (R := ZMod 2)
      (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 2)))]
    exact Module.length_eq_one (ZMod 2) (ZMod 2)
  rw [Module.length_eq_add_of_exact f g hf hg hfg, hlen2]
  rfl

/-- The finite-length `ℤ`-module `ZMod 4` is not semisimple, witnessing strict inequality
`1 < 2` between `Module.indecomposableSummandCount` and `Module.length`. -/
theorem not_isSemisimpleModule_int_zmod_four : ¬ IsSemisimpleModule ℤ (ZMod 4) := by
  rw [← indecomposableSummandCount_coe_eq_length_iff_isSemisimpleModule,
    indecomposableSummandCount_int_zmod_four, length_int_zmod_four]
  decide

end Witnesses

end Module
