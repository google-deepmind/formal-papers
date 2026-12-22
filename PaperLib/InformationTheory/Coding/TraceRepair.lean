module

public import PaperLib.FieldTheory.Finite.LinearizedPolynomial
public import PaperLib.InformationTheory.Coding.ArrayCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.FieldTheory.Finite.Trace

/-!
# Trace Repair Schemes for Linear and Reed–Solomon Codes

This module formalizes the Guruswami–Wootters trace repair framework for linear codes over field
extensions $K / F$, its bridge to linear array codes and the cut-set bound, and polynomial repair
constructions for Generalized Reed–Solomon (`grsCode`) and Reed–Solomon (`reedSolomonCode`) codes.

## Main declarations

* `TauCeti.LinearCode.IsTraceRepairScheme`, `InformationTheory.helperTraceRank`,
  `InformationTheory.traceRepairBandwidth`, `TauCeti.LinearCode.IsTraceRepairScheme.basis`,
  `TauCeti.LinearCode.IsTraceRepairScheme.recover`: trace repair schemes via dual codewords whose
  evaluations at `jStar` form an $F$-basis of $K$, helper span ranks, and trace-dual recovery.
* `InformationTheory.scalarToArrayCode`, `InformationTheory.isMDSArrayCode_scalarToArrayCode`,
  `TauCeti.LinearCode.IsTraceRepairScheme.hasLinearRepair`,
  `TauCeti.LinearCode.IsTraceRepairScheme.cutSet_bound`: $F$-basis array-code embedding, MDS
  preservation, induced `HasLinearRepair`, and trace cut-set lower bound.
* `InformationTheory.polyDualWords`, `InformationTheory.IsPolyTraceRepairScheme`,
  `InformationTheory.polyRepairBandwidth`,
  `InformationTheory.IsPolyTraceRepairScheme.isTraceRepairScheme`,
  `InformationTheory.IsPolyTraceRepairScheme.traceRepairBandwidth_eq`,
  `InformationTheory.naivePolyRepair`,
  `InformationTheory.isPolyTraceRepairScheme_naivePolyRepair`,
  `InformationTheory.polyRepairBandwidth_naivePolyRepair`: polynomial repair for GRS/RS codes and
  naive $k\ell$-bandwidth repair.
* `Submodule.subspacePolyRepair`, `Submodule.X_sub_C_mul_subspacePolyRepair`,
  `Submodule.eval_zero_divX_subspacePolynomial_ne_zero`,
  `Submodule.isPolyTraceRepairScheme_subspacePolyRepair`,
  `Submodule.polyRepairBandwidth_subspacePolyRepair`: subspace-polynomial repair for $W \le_F K$
  with $|F|^{\dim_F W} \le n - k$, achieving bandwidth $(n - 1)(\ell - \dim_F W)$.
* `InformationTheory.exists_traceRepair_reedSolomon_four_two`: concrete $[4, 2, 3]$ RS witness over
  $\mathbb{F}_4 / \mathbb{F}_2$ comparing naive repair (bandwidth `4`) against 1D
  subspace-polynomial repair (optimal bandwidth `3`).

## References

* Thi Xinh Dinh, Luu Y Nhi Nguyen, Lakshmi J. Mohan, Serdar Boztas, Tran Thi Luong, et al.,
  *Practical Considerations in Repairing Reed-Solomon Codes*, arXiv:2205.11015 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Polynomial

/-! ### 1. Trace Repair Schemes, Exact Recovery, and the Array-Code Cut-Set Bound -/

namespace TauCeti.LinearCode

open TauCeti

section TraceRepairSchemeDefs

/-- A family `g : Fin ℓ → (ι → K)` of dual codewords in `Submodule.euclideanDual C` forms an
`F`-linear **trace repair scheme** for coordinate `jStar` of `C` if `fun i ↦ g i jStar` is an
`F`-basis of `K`. -/
@[expose]
def IsTraceRepairScheme {K ι : Type*} [Field K] [Fintype ι]
    (C : LinearCode K ι) (F : Type*) [Field F] [Algebra F K] (jStar : ι)
    {ℓ : ℕ} (g : Fin ℓ → (ι → K)) : Prop :=
  (∀ i : Fin ℓ, g i ∈ Submodule.euclideanDual C) ∧
    LinearIndependent F (fun i : Fin ℓ ↦ g i jStar) ∧
    Submodule.span F (Set.range fun i : Fin ℓ ↦ g i jStar) = ⊤

/-- Explicit definitional unfolding of `TauCeti.LinearCode.IsTraceRepairScheme`. -/
theorem isTraceRepairScheme_def {K ι : Type*} [Field K] [Fintype ι]
    (C : LinearCode K ι) (F : Type*) [Field F] [Algebra F K] (jStar : ι)
    {ℓ : ℕ} (g : Fin ℓ → (ι → K)) :
    C.IsTraceRepairScheme F jStar g =
      ((∀ i : Fin ℓ, g i ∈ Submodule.euclideanDual C) ∧
        LinearIndependent F (fun i : Fin ℓ ↦ g i jStar) ∧
        Submodule.span F (Set.range fun i : Fin ℓ ↦ g i jStar) = ⊤) := rfl

/-- Equivalence characterization of `TauCeti.LinearCode.IsTraceRepairScheme`. -/
theorem isTraceRepairScheme_iff {K ι : Type*} [Field K] [Fintype ι]
    (C : LinearCode K ι) (F : Type*) [Field F] [Algebra F K] (jStar : ι)
    {ℓ : ℕ} (g : Fin ℓ → (ι → K)) :
    C.IsTraceRepairScheme F jStar g ↔
      (∀ i : Fin ℓ, g i ∈ Submodule.euclideanDual C) ∧
        LinearIndependent F (fun i : Fin ℓ ↦ g i jStar) ∧
        Submodule.span F (Set.range fun i : Fin ℓ ↦ g i jStar) = ⊤ := Iff.rfl

/-- When `[Module.Finite F K]` and `ℓ = Module.finrank F K`, linear independence at `jStar`
implies the spanning condition in `TauCeti.LinearCode.IsTraceRepairScheme`. -/
theorem isTraceRepairScheme_iff_of_finrank_eq {K ι : Type*} [Field K] [Fintype ι]
    (C : LinearCode K ι) (F : Type*) [Field F] [Algebra F K] [Module.Finite F K]
    (jStar : ι) {ℓ : ℕ} (hℓ : ℓ = Module.finrank F K) (g : Fin ℓ → (ι → K)) :
    C.IsTraceRepairScheme F jStar g ↔
      (∀ i : Fin ℓ, g i ∈ Submodule.euclideanDual C) ∧
        LinearIndependent F (fun i : Fin ℓ ↦ g i jStar) := by
  rw [isTraceRepairScheme_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ h.1, fun hli ↦ ⟨hli, ?_⟩⟩
  exact Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hli, Fintype.card_fin, hℓ])

/-- Dimension characterization of `TauCeti.LinearCode.IsTraceRepairScheme` when
`ℓ = Module.finrank F K`. -/
theorem isTraceRepairScheme_iff_finrank {K ι : Type*} [Field K] [Fintype ι]
    (C : LinearCode K ι) (F : Type*) [Field F] [Algebra F K] [Module.Finite F K]
    (jStar : ι) {ℓ : ℕ} (hℓ : ℓ = Module.finrank F K) (g : Fin ℓ → (ι → K)) :
    C.IsTraceRepairScheme F jStar g ↔
      (∀ i : Fin ℓ, g i ∈ Submodule.euclideanDual C) ∧
        Module.finrank F (Submodule.span F (Set.range fun i : Fin ℓ ↦ g i jStar)) = ℓ := by
  rw [isTraceRepairScheme_iff_of_finrank_eq C F jStar hℓ g]
  refine and_congr_right fun _ ↦ ?_
  rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin, eq_comm]

/-- The `F`-basis of `K` formed by the evaluations `fun i ↦ g i jStar`. -/
@[expose]
noncomputable def IsTraceRepairScheme.basis {K ι : Type*} [Field K] [Fintype ι]
    {C : LinearCode K ι} {F : Type*} [Field F] [Algebra F K] {jStar : ι}
    {ℓ : ℕ} {g : Fin ℓ → (ι → K)} (h : C.IsTraceRepairScheme F jStar g) :
    Module.Basis (Fin ℓ) F K :=
  Module.Basis.mk h.2.1 h.2.2.ge

/-- Evaluating `h.basis` at index `i` returns `g i jStar`. -/
@[simp, grind =]
theorem IsTraceRepairScheme.basis_apply {K ι : Type*} [Field K] [Fintype ι]
    {C : LinearCode K ι} {F : Type*} [Field F] [Algebra F K] {jStar : ι}
    {ℓ : ℕ} {g : Fin ℓ → (ι → K)} (h : C.IsTraceRepairScheme F jStar g) (i : Fin ℓ) :
    h.basis i = g i jStar :=
  Module.Basis.mk_apply h.2.1 h.2.2.ge i

/-- **Trace repair recovery formula**: for `c ∈ C` and `h : C.IsTraceRepairScheme F jStar g`,
`c jStar` is reconstructed from `Algebra.trace F K (c j * g i j)` across `j ≠ jStar`. -/
theorem IsTraceRepairScheme.recover {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {C : LinearCode K ι} {F : Type*} [Field F] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] {jStar : ι} {ℓ : ℕ}
    {g : Fin ℓ → (ι → K)} (h : C.IsTraceRepairScheme F jStar g) {c : ι → K} (hc : c ∈ C) :
    c jStar = ∑ i : Fin ℓ,
      (- ∑ j ∈ Finset.univ.erase jStar, Algebra.trace F K (c j * g i j)) •
        (h.basis.traceDual i) := by
  refine Eq.trans ((h.basis.traceDual).sum_repr (c jStar)).symm (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [Module.Basis.traceDual_repr_apply, Algebra.traceForm_apply, h.basis_apply]
  have hsplit : c jStar * g i jStar + ∑ j ∈ Finset.univ.erase jStar, c j * g i j = 0 := by
    rw [Finset.add_sum_erase Finset.univ (fun j ↦ c j * g i j) (Finset.mem_univ jStar)]
    exact Submodule.mem_euclideanDual.mp (h.1 i) c hc
  rw [eq_neg_of_add_eq_zero_left hsplit, map_neg, map_sum]

end TraceRepairSchemeDefs

end TauCeti.LinearCode

namespace InformationTheory

open TauCeti

section TraceRepairBandwidthDefs

/-- Helper trace rank at coordinate `j`: the `F`-dimension of `span F {g i j : i : Fin ℓ}`. -/
@[expose]
noncomputable def helperTraceRank (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    {ℓ : ℕ} (g : Fin ℓ → (ι → K)) (j : ι) : ℕ :=
  Module.finrank F (Submodule.span F (Set.range fun i : Fin ℓ ↦ g i j))

/-- Explicit definitional unfolding of `helperTraceRank`. -/
theorem helperTraceRank_def (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    {ℓ : ℕ} (g : Fin ℓ → (ι → K)) (j : ι) :
    helperTraceRank F g j =
      Module.finrank F (Submodule.span F (Set.range fun i : Fin ℓ ↦ g i j)) := rfl

/-- When `[Module.Finite F K]`, each helper trace rank is bounded by `[K : F]`. -/
theorem helperTraceRank_le (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Module.Finite F K] {ℓ : ℕ} (g : Fin ℓ → (ι → K)) (j : ι) :
    helperTraceRank F g j ≤ Module.finrank F K :=
  Submodule.finrank_le _

/-- Total `F`-symbol trace repair bandwidth of `g` at coordinate `jStar`. -/
@[expose]
noncomputable def traceRepairBandwidth (F : Type*) [Field F] {K ι : Type*} [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → (ι → K)) : ℕ :=
  ∑ j ∈ Finset.univ.erase jStar, helperTraceRank F g j

/-- Explicit definitional unfolding of `traceRepairBandwidth`. -/
theorem traceRepairBandwidth_def (F : Type*) [Field F] {K ι : Type*} [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → (ι → K)) :
    traceRepairBandwidth F jStar g = ∑ j ∈ Finset.univ.erase jStar, helperTraceRank F g j := rfl

/-- Total trace repair bandwidth is bounded above by `(n - 1) * [K : F]`. -/
theorem traceRepairBandwidth_le (F : Type*) [Field F] {K ι : Type*} [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] [Module.Finite F K] (jStar : ι)
    {ℓ : ℕ} (g : Fin ℓ → (ι → K)) :
    traceRepairBandwidth F jStar g ≤ (Fintype.card ι - 1) * Module.finrank F K := by
  rw [traceRepairBandwidth_def]
  refine (Finset.sum_le_sum fun j _ ↦ helperTraceRank_le F g j).trans ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ,
    smul_eq_mul]

/-- Expanding each `K`-symbol along an `F`-basis `b : Module.Basis α F K` embeds
`C : LinearCode K ι` into a `LinearArrayCode F ι α`. -/
@[expose]
noncomputable def scalarToArrayCode (F : Type*) [Field F] {K ι α : Type*} [Field K]
    [Algebra F K] (C : LinearCode K ι) (b : Module.Basis α F K) : LinearArrayCode F ι α :=
  (C.restrictScalars F).map
    ({ toFun := fun c i a ↦ b.repr (c i) a
       map_add' := fun c₁ c₂ ↦ by ext i a; simp
       map_smul' := fun r c ↦ by ext i a; simp } : (ι → K) →ₗ[F] (ι → α → F))

/-- Explicit definitional unfolding of `scalarToArrayCode`. -/
theorem scalarToArrayCode_def (F : Type*) [Field F] {K ι α : Type*} [Field K]
    [Algebra F K] (C : LinearCode K ι) (b : Module.Basis α F K) :
    scalarToArrayCode F C b =
      (C.restrictScalars F).map
        ({ toFun := fun c i a ↦ b.repr (c i) a
           map_add' := fun c₁ c₂ ↦ by ext i a; simp
           map_smul' := fun r c ↦ by ext i a; simp } : (ι → K) →ₗ[F] (ι → α → F)) := rfl

/-- Membership characterization for `scalarToArrayCode`. -/
theorem mem_scalarToArrayCode {F : Type*} [Field F] {K ι α : Type*} [Field K]
    [Algebra F K] {C : LinearCode K ι} {b : Module.Basis α F K} {y : ι → (α → F)} :
    y ∈ scalarToArrayCode F C b ↔ ∃ c ∈ C, ∀ i a, b.repr (c i) a = y i a := by
  rw [scalarToArrayCode_def, Submodule.mem_map]
  exact ⟨fun ⟨c, hc, hcy⟩ ↦ ⟨c, hc, fun i a ↦ hcy ▸ rfl⟩,
    fun ⟨c, hc, hcy⟩ ↦ ⟨c, hc, funext fun i ↦ funext fun a ↦ hcy i a⟩⟩

private noncomputable def scalarToArrayEquiv (F : Type*) [Field F] {K κ α : Type*} [Field K]
    [Algebra F K] [Finite α] (b : Module.Basis α F K) : (κ → K) ≃ (κ → α → F) where
  toFun c i a := b.repr (c i) a
  invFun y i := b.equivFun.symm (y i)
  left_inv c := by
    ext i; change b.equivFun.symm (b.equivFun (c i)) = c i; rw [b.equivFun.symm_apply_apply]
  right_inv y := by ext i a; exact congrFun (b.equivFun.apply_symm_apply (y i)) a

/-- Expanding an `IsMDS` scalar code over `K` in any `F`-basis `b` produces an MDS array code of
the same node dimension `Module.finrank K C`. -/
theorem isMDSArrayCode_scalarToArrayCode {F K ι α : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [Finite α] [DecidableEq K] {C : LinearCode K ι} (b : Module.Basis α F K)
    (hmds : IsMDS C) :
    IsMDSArrayCode (scalarToArrayCode F C b) (Module.finrank K C) := by
  have hk : Module.finrank K C ≤ Fintype.card ι := by
    simpa only [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  refine ⟨hk, fun s hs ↦ ?_⟩
  have hinfo := (isMDS_iff_forall_isInformationSet hmds.ne_bot).mp hmds s hs
  let e : (ι → K) ≃ (ι → α → F) := scalarToArrayEquiv F b
  let φ : C ≃ scalarToArrayCode F C b :=
    { toFun := fun c ↦ ⟨e c.val, mem_scalarToArrayCode.mpr ⟨c.val, c.property, fun _ _ ↦ rfl⟩⟩
      invFun := fun y ↦ ⟨e.symm y.val, by
        obtain ⟨c, hc, hcy⟩ := mem_scalarToArrayCode.mp y.property
        have hyc : y.val = e c := funext fun i ↦ funext fun a ↦ (hcy i a).symm
        simpa [hyc, e.symm_apply_apply] using hc⟩
      left_inv := fun c ↦ Subtype.ext (e.symm_apply_apply c.val)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.val) }
  let ψ : (s → K) ≃ (s → (α → F)) := scalarToArrayEquiv F b
  have hcomp :
      (fun y : scalarToArrayCode F C b ↦ fun i : s ↦ y.val i) =
        ψ ∘ (fun c : C ↦ fun i : s ↦ c.val i) ∘ φ.symm := by
    ext y i a; exact (congrFun (b.equivFun.apply_symm_apply (y.val i.val)) a).symm
  rw [hcomp]; exact ψ.bijective.comp (hinfo.bijective.comp φ.symm.bijective)

end TraceRepairBandwidthDefs

end InformationTheory

namespace TauCeti.LinearCode

open TauCeti InformationTheory

section TraceRepairArrayBridge

/-- Every trace repair scheme `g` for coordinate `jStar` of `C` induces a `HasLinearRepair` scheme
on `scalarToArrayCode F C b` from all surviving nodes `{j | j ≠ jStar}`. -/
theorem IsTraceRepairScheme.hasLinearRepair {K ι α : Type*} [Field K] [Fintype ι]
    {C : LinearCode K ι} {F : Type*} [Field F] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] (b : Module.Basis α F K)
    {jStar : ι} {ℓ : ℕ} {g : Fin ℓ → (ι → K)} (h : C.IsTraceRepairScheme F jStar g) :
    HasLinearRepair (scalarToArrayCode F C b) jStar {j | j ≠ jStar}
      (fun j ↦ helperTraceRank F g j.val) := by
  classical
  let _ : Finite α := Module.Finite.finite_basis b
  let D : Set ι := {j | j ≠ jStar}
  let V : D → Submodule F K := fun j ↦ Submodule.span F (Set.range fun i : Fin ℓ ↦ g i j.val)
  let u : ∀ j : D, Module.Basis (Fin (helperTraceRank F g j.val)) F (V j) :=
    fun j ↦ Module.finBasis F (V j)
  let helper : ∀ j : D, (α → F) →ₗ[F] (Fin (helperTraceRank F g j.val) → F) := fun j ↦
    { toFun := fun v s ↦ Algebra.trace F K (b.equivFun.symm v * (u j s : K))
      map_add' := fun v₁ v₂ ↦ by ext s; simp [add_mul]
      map_smul' := fun r v ↦ by ext s; simp [Algebra.smul_mul_assoc] }
  let _ : Fintype D := Fintype.ofFinite D
  let coeffFun : Fin ℓ → (∀ j : D, Fin (helperTraceRank F g j.val) → F) →ₗ[F] F := fun i ↦
    { toFun := fun m ↦ - ∑ j : D, ∑ s : Fin (helperTraceRank F g j.val),
        (u j).repr ⟨g i j.val, Submodule.subset_span ⟨i, rfl⟩⟩ s * m j s
      map_add' := fun m₁ m₂ ↦ by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]
      map_smul' := fun r m ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [mul_neg, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ by ring }
  let recover : (∀ j : D, Fin (helperTraceRank F g j.val) → F) →ₗ[F] (α → F) :=
    { toFun := fun m ↦ b.equivFun (∑ i : Fin ℓ, coeffFun i m • h.basis.traceDual i)
      map_add' := fun m₁ m₂ ↦ by simp only [map_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r m ↦ by
        simp only [map_smul, smul_eq_mul, mul_smul]; rw [← Finset.smul_sum, map_smul]; rfl }
  refine ⟨fun hj ↦ hj rfl, helper, recover, fun y hy ↦ ?_⟩
  obtain ⟨c, hc, hcy⟩ := mem_scalarToArrayCode.mp hy
  have hsum_coeff : ∀ i : Fin ℓ, coeffFun i (fun j ↦ helper j (y j.val)) =
      - ∑ j ∈ Finset.univ.erase jStar, Algebra.trace F K (c j * g i j) := by
    intro i; dsimp only [coeffFun, LinearMap.coe_mk, AddHom.coe_mk, helper]; congr 1
    have hinner : ∀ j : D, (∑ s : Fin (helperTraceRank F g j.val),
        (u j).repr ⟨g i j.val, Submodule.subset_span ⟨i, rfl⟩⟩ s *
          Algebra.trace F K (b.equivFun.symm (y j.val) * (u j s : K))) =
        Algebra.trace F K (c j.val * g i j.val) := by
      intro j
      have hyj : b.equivFun.symm (y j.val) = c j.val := by
        have heq : y j.val = b.equivFun (c j.val) := funext fun a ↦ (hcy j.val a).symm
        rw [heq, b.equivFun.symm_apply_apply]
      have hrepr : (∑ s : Fin (helperTraceRank F g j.val),
          (u j).repr ⟨g i j.val, Submodule.subset_span ⟨i, rfl⟩⟩ s • (u j s : K)) = g i j.val := by
        have hs := congrArg Subtype.val ((u j).sum_repr ⟨g i j.val, Submodule.subset_span ⟨i, rfl⟩⟩)
        simpa only [Submodule.coe_sum, SetLike.val_smul] using hs
      rw [hyj]
      calc (∑ s, (u j).repr ⟨g i j.val, Submodule.subset_span ⟨i, rfl⟩⟩ s *
              Algebra.trace F K (c j.val * (u j s : K)))
          = Algebra.trace F K (∑ s, (u j).repr ⟨g i j.val, Submodule.subset_span ⟨i, rfl⟩⟩ s •
              (c j.val * (u j s : K))) := by
            rw [map_sum]; refine Finset.sum_congr rfl fun s _ ↦ by rw [map_smul, smul_eq_mul]
        _ = Algebra.trace F K (c j.val * g i j.val) := by
            congr 1; conv_rhs => rw [← hrepr, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ ↦ (mul_smul_comm _ _ _).symm
    simp_rw [hinner]
    exact Finset.sum_bij (fun j _ ↦ j.val)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  change b.equivFun (∑ i : Fin ℓ, coeffFun i (fun j ↦ helper j (y j.val)) • h.basis.traceDual i) =
    y jStar
  simp_rw [hsum_coeff]; rw [← h.recover hc]; ext a; exact hcy jStar a

/-- **Cut-set bound for trace repair of MDS codes**: for an MDS code `C` with
`1 ≤ Module.finrank K C < Fintype.card ι`,
`(Fintype.card ι - 1) * Module.finrank F K ≤ (Fintype.card ι - Module.finrank K C) * bw`. -/
theorem IsTraceRepairScheme.cutSet_bound {K ι : Type*} [Field K] [Fintype ι]
    [DecidableEq ι] {C : LinearCode K ι} {F : Type*} [Field F] [Algebra F K]
    [FiniteDimensional F K] [Algebra.IsSeparable F K] [DecidableEq K]
    {jStar : ι} {ℓ : ℕ} {g : Fin ℓ → (ι → K)} (h : C.IsTraceRepairScheme F jStar g)
    (hmds : IsMDS C) (hk1 : 1 ≤ Module.finrank K C) (hkn : Module.finrank K C < Fintype.card ι) :
    (Fintype.card ι - 1) * Module.finrank F K ≤
      (Fintype.card ι - Module.finrank K C) * traceRepairBandwidth F jStar g := by
  classical
  let b : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  let D : Set ι := {j | j ≠ jStar}
  let _ : Fintype D := Fintype.ofFinite D
  have hD : D.ncard = Fintype.card ι - 1 := by
    have heq : D = ({jStar}ᶜ : Set ι) := rfl
    rw [heq, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  have hcut := (isMDSArrayCode_scalarToArrayCode b hmds).linear_cutSet_bound
    hk1 hD (by omega) (h.hasLinearRepair b)
  have hsum : ∑ j : D, helperTraceRank F g j.val = traceRepairBandwidth F jStar g := by
    rw [traceRepairBandwidth_def]
    exact Finset.sum_bij (fun j _ ↦ j.val)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩)
      (fun _ _ _ _ heq ↦ Subtype.ext heq)
      (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
  have hm : Fintype.card ι - 1 - Module.finrank K C + 1 = Fintype.card ι - Module.finrank K C := by
    omega
  rw [Fintype.card_fin, hsum, hm] at hcut; exact hcut

end TraceRepairArrayBridge

end TauCeti.LinearCode

/-! ### 2. Polynomial Trace Repair for GRS/RS Codes and Naive Repair -/

namespace InformationTheory

open TauCeti

section PolynomialTraceRepair

/-- Dual codewords induced by repair polynomials `g : Fin ℓ → K[X]` via `grsDualMultiplier`. -/
@[expose]
noncomputable def polyDualWords {K ι : Type*} [Field K] [Fintype ι] {α : ι → K}
    (hα : Function.Injective α) (v : ι → Kˣ) {ℓ : ℕ} (g : Fin ℓ → K[X]) : Fin ℓ → (ι → K) :=
  fun i j ↦ (grsDualMultiplier hα v j : K) * (g i).eval (α j)

/-- Explicit definitional unfolding of `polyDualWords`. -/
theorem polyDualWords_def {K ι : Type*} [Field K] [Fintype ι] {α : ι → K}
    (hα : Function.Injective α) (v : ι → Kˣ) {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    polyDualWords hα v g = fun i j ↦ (grsDualMultiplier hα v j : K) * (g i).eval (α j) := rfl

/-- Pointwise evaluation of `polyDualWords`. -/
@[simp, grind =]
theorem polyDualWords_apply {K ι : Type*} [Field K] [Fintype ι] {α : ι → K}
    (hα : Function.Injective α) (v : ι → Kˣ) {ℓ : ℕ} (g : Fin ℓ → K[X]) (i : Fin ℓ) (j : ι) :
    polyDualWords hα v g i j = (grsDualMultiplier hα v j : K) * (g i).eval (α j) := rfl

/-- An `ℓ`-tuple `g : Fin ℓ → K[X]` is an `F`-linear **polynomial trace repair scheme** for node
`jStar` of an `(n, k)` GRS/RS code on `α` if each `g i` has degree `< Fintype.card ι - k` and
`fun i ↦ (g i).eval (α jStar)` forms an `F`-basis of `K`. -/
@[expose]
def IsPolyTraceRepairScheme (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] (α : ι → K) (k : ℕ) (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) : Prop :=
  (∀ i : Fin ℓ, g i ∈ Polynomial.degreeLT K (Fintype.card ι - k)) ∧
    LinearIndependent F (fun i : Fin ℓ ↦ (g i).eval (α jStar)) ∧
    Submodule.span F (Set.range fun i : Fin ℓ ↦ (g i).eval (α jStar)) = ⊤

/-- Explicit definitional unfolding of `IsPolyTraceRepairScheme`. -/
theorem isPolyTraceRepairScheme_def (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] (α : ι → K) (k : ℕ) (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    IsPolyTraceRepairScheme F α k jStar g =
      ((∀ i : Fin ℓ, g i ∈ Polynomial.degreeLT K (Fintype.card ι - k)) ∧
        LinearIndependent F (fun i : Fin ℓ ↦ (g i).eval (α jStar)) ∧
        Submodule.span F (Set.range fun i : Fin ℓ ↦ (g i).eval (α jStar)) = ⊤) := rfl

/-- Equivalence characterization of `IsPolyTraceRepairScheme`. -/
theorem isPolyTraceRepairScheme_iff (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] (α : ι → K) (k : ℕ) (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    IsPolyTraceRepairScheme F α k jStar g ↔
      (∀ i : Fin ℓ, g i ∈ Polynomial.degreeLT K (Fintype.card ι - k)) ∧
        LinearIndependent F (fun i : Fin ℓ ↦ (g i).eval (α jStar)) ∧
        Submodule.span F (Set.range fun i : Fin ℓ ↦ (g i).eval (α jStar)) = ⊤ := Iff.rfl

/-- Total `F`-symbol repair bandwidth of a polynomial trace repair scheme `g` at node `jStar`. -/
@[expose]
noncomputable def polyRepairBandwidth (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) : ℕ :=
  ∑ j ∈ Finset.univ.erase jStar,
    Module.finrank F (Submodule.span F (Set.range fun i : Fin ℓ ↦ (g i).eval (α j)))

/-- Explicit definitional unfolding of `polyRepairBandwidth`. -/
theorem polyRepairBandwidth_def (F : Type*) [Field F] {K ι : Type*} [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    polyRepairBandwidth F α jStar g =
      ∑ j ∈ Finset.univ.erase jStar,
        Module.finrank F (Submodule.span F (Set.range fun i : Fin ℓ ↦ (g i).eval (α j))) := rfl

private noncomputable def mulLeftLinearEquiv (F : Type*) [Field F] {K : Type*} [Field K]
    [Algebra F K] {u : K} (hu : u ≠ 0) : K ≃ₗ[F] K where
  toFun x := u * x
  invFun x := u⁻¹ * x
  left_inv x := by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hu, one_mul]
  map_add' x y := mul_add u x y
  map_smul' r x := mul_smul_comm r u x

/-- Every polynomial trace repair scheme induces a trace repair scheme on `grsCode α v k` via
`polyDualWords hα v g`. -/
theorem IsPolyTraceRepairScheme.isTraceRepairScheme {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] {α : ι → K} (hα : Function.Injective α) (v : ι → Kˣ)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {jStar : ι} {ℓ : ℕ} {g : Fin ℓ → K[X]}
    (hg : IsPolyTraceRepairScheme F α k jStar g) :
    (grsCode α v k).IsTraceRepairScheme F jStar (polyDualWords hα v g) := by
  let φ : K ≃ₗ[F] K := mulLeftLinearEquiv F (grsDualMultiplier hα v jStar).ne_zero
  have hcomp : (fun i : Fin ℓ ↦ polyDualWords hα v g i jStar) =
      φ.toLinearMap ∘ fun i : Fin ℓ ↦ (g i).eval (α jStar) := rfl
  refine ⟨fun i ↦ ?_, ?_, ?_⟩
  · rw [euclideanDual_grsCode hα v hk, mem_grsCode]; exact ⟨g i, hg.1 i, fun j ↦ rfl⟩
  · rw [hcomp]; exact (φ.toLinearMap.linearIndependent_iff (LinearEquiv.ker φ)).mpr hg.2.1
  · rw [hcomp, Set.range_comp, ← Submodule.map_span, hg.2.2, Submodule.map_top, LinearEquiv.range]

/-- Specialization of `IsPolyTraceRepairScheme.isTraceRepairScheme` to `reedSolomonCode α k`. -/
theorem IsPolyTraceRepairScheme.isTraceRepairScheme_reedSolomonCode {F K ι : Type*} [Field F]
    [Field K] [Algebra F K] [Fintype ι] {α : ι → K} (hα : Function.Injective α)
    {k : ℕ} (hk : k ≤ Fintype.card ι) {jStar : ι} {ℓ : ℕ} {g : Fin ℓ → K[X]}
    (hg : IsPolyTraceRepairScheme F α k jStar g) :
    (reedSolomonCode α k).IsTraceRepairScheme F jStar (polyDualWords hα 1 g) := by
  rw [reedSolomonCode_def]; exact hg.isTraceRepairScheme hα 1 hk

/-- Nonzero dual column multipliers preserve helper trace ranks. -/
theorem traceRepairBandwidth_polyDualWords {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α) (v : ι → Kˣ)
    (jStar : ι) {ℓ : ℕ} (g : Fin ℓ → K[X]) :
    traceRepairBandwidth F jStar (polyDualWords hα v g) = polyRepairBandwidth F α jStar g := by
  rw [traceRepairBandwidth_def, polyRepairBandwidth_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let φ : K ≃ₗ[F] K := mulLeftLinearEquiv F (grsDualMultiplier hα v j).ne_zero
  have hcomp : (fun i : Fin ℓ ↦ polyDualWords hα v g i j) =
      φ.toLinearMap ∘ fun i : Fin ℓ ↦ (g i).eval (α j) := rfl
  rw [helperTraceRank_def, hcomp, Set.range_comp, ← Submodule.map_span]
  exact LinearEquiv.finrank_map_eq φ _

/-- Dot-notation wrapper of `traceRepairBandwidth_polyDualWords` for `IsPolyTraceRepairScheme`. -/
theorem IsPolyTraceRepairScheme.traceRepairBandwidth_eq {F K ι : Type*} [Field F] [Field K]
    [Algebra F K] [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α)
    (v : ι → Kˣ) {k : ℕ} {jStar : ι} {ℓ : ℕ} {g : Fin ℓ → K[X]}
    (_ : IsPolyTraceRepairScheme F α k jStar g) :
    traceRepairBandwidth F jStar (polyDualWords hα v g) = polyRepairBandwidth F α jStar g :=
  traceRepairBandwidth_polyDualWords hα v jStar g

/-- **Naive polynomial trace repair**: given a `k`-subset `S` of surviving helpers (`jStar ∉ S`),
form `pZ = ∏ j ∈ Finset.univ.erase jStar \ S, (X - C (α j))` on the `n - 1 - k` non-helpers and
rescale by `b i * (pZ.eval (α jStar))⁻¹`. -/
@[expose]
noncomputable def naivePolyRepair {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (jStar : ι) (S : Finset ι)
    {ℓ : ℕ} (b : Module.Basis (Fin ℓ) F K) (i : Fin ℓ) : K[X] :=
  let pZ : K[X] := ∏ j ∈ Finset.univ.erase jStar \ S, (X - C (α j))
  C (b i * (pZ.eval (α jStar))⁻¹) * pZ

/-- Explicit definitional unfolding of `naivePolyRepair`. -/
theorem naivePolyRepair_def {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] (α : ι → K) (jStar : ι) (S : Finset ι)
    {ℓ : ℕ} (b : Module.Basis (Fin ℓ) F K) (i : Fin ℓ) :
    naivePolyRepair α jStar S b i =
      let pZ : K[X] := ∏ j ∈ Finset.univ.erase jStar \ S, (X - C (α j))
      C (b i * (pZ.eval (α jStar))⁻¹) * pZ := rfl

private lemma naivePolyRepair_vanishing_ne_zero {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α) {jStar : ι} {S : Finset ι}
    {j : ι} (hj : j ∉ Finset.univ.erase jStar \ S) :
    (∏ t ∈ Finset.univ.erase jStar \ S, (X - C (α t))).eval (α j) ≠ 0 := by
  rw [eval_prod, Finset.prod_ne_zero_iff]
  intro t ht; rw [eval_sub, eval_X, eval_C, sub_ne_zero]
  exact hα.ne fun heq ↦ hj (heq ▸ ht)

/-- `naivePolyRepair` yields a valid `IsPolyTraceRepairScheme` for every `k`-subset `S` avoiding
`jStar`. -/
theorem isPolyTraceRepairScheme_naivePolyRepair {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α) {k : ℕ} {jStar : ι}
    {S : Finset ι} (hjS : jStar ∉ S) (hS : S.card = k) {ℓ : ℕ}
    (b : Module.Basis (Fin ℓ) F K) :
    IsPolyTraceRepairScheme F α k jStar (naivePolyRepair α jStar S b) := by
  let T : Finset ι := Finset.univ.erase jStar \ S
  let pZ : K[X] := ∏ j ∈ T, (X - C (α j))
  have hpZ_monic : pZ.Monic := monic_prod_of_monic T _ fun j _ ↦ monic_X_sub_C _
  have hT_card : T.card = Fintype.card ι - 1 - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_erase.mpr ⟨Finset.subset_univ S, hjS⟩),
      Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ, hS]
  have hkn : k + 1 ≤ Fintype.card ι := by
    have hcard := Finset.card_le_univ (insert jStar S)
    rwa [Finset.card_insert_of_notMem hjS, hS] at hcard
  have hpZ_deg : pZ.degree < ↑(Fintype.card ι - k) := by
    rw [degree_eq_natDegree hpZ_monic.ne_zero,
      natDegree_prod_of_monic T _ fun j _ ↦ monic_X_sub_C _,
      Finset.sum_congr rfl fun _ _ ↦ natDegree_X_sub_C _, Finset.sum_const, smul_eq_mul, mul_one,
      hT_card]
    exact Nat.cast_lt.mpr (by omega)
  have hpZ_jStar : pZ.eval (α jStar) ≠ 0 := naivePolyRepair_vanishing_ne_zero hα
    (fun hmem ↦ Finset.notMem_erase jStar Finset.univ (Finset.sdiff_subset hmem))
  have heval_jStar : ∀ i : Fin ℓ, (naivePolyRepair α jStar S b i).eval (α jStar) = b i := fun i ↦ by
    rw [naivePolyRepair_def, eval_mul, eval_C, mul_assoc, inv_mul_cancel₀ hpZ_jStar, mul_one]
  refine ⟨fun i ↦ mem_degreeLT.mpr ?_, ?_, ?_⟩
  · refine (degree_mul_le _ _).trans_lt ?_
    exact (add_le_add degree_C_le le_rfl).trans_lt (by simpa only [zero_add] using hpZ_deg)
  · simpa only [heval_jStar] using b.linearIndependent
  · simpa only [heval_jStar] using b.span_eq

/-- Naive polynomial trace repair has exact bandwidth `k * ℓ`. -/
theorem polyRepairBandwidth_naivePolyRepair {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [Fintype ι] [DecidableEq ι] {α : ι → K} (hα : Function.Injective α) {k : ℕ} {jStar : ι}
    {S : Finset ι} (hjS : jStar ∉ S) (hS : S.card = k) {ℓ : ℕ}
    (b : Module.Basis (Fin ℓ) F K) :
    polyRepairBandwidth F α jStar (naivePolyRepair α jStar S b) = k * ℓ := by
  rw [polyRepairBandwidth_def]
  let T : Finset ι := Finset.univ.erase jStar \ S
  let pZ : K[X] := ∏ t ∈ T, (X - C (α t))
  have hpZ_jStar : pZ.eval (α jStar) ≠ 0 := naivePolyRepair_vanishing_ne_zero hα
    (fun hmem ↦ Finset.notMem_erase jStar Finset.univ (Finset.sdiff_subset hmem))
  have hterm : ∀ j ∈ Finset.univ.erase jStar,
      Module.finrank F (Submodule.span F (Set.range fun i : Fin ℓ ↦
        (naivePolyRepair α jStar S b i).eval (α j))) = if j ∈ S then ℓ else 0 := by
    intro j hj
    by_cases hjS_mem : j ∈ S
    · rw [ite_eq_left hjS_mem]
      have hpZ_j : pZ.eval (α j) ≠ 0 :=
        naivePolyRepair_vanishing_ne_zero hα fun hm ↦ (Finset.mem_sdiff.mp hm).2 hjS_mem
      let φ : K ≃ₗ[F] K := mulLeftLinearEquiv F (mul_ne_zero (inv_ne_zero hpZ_jStar) hpZ_j)
      have hcomp : (fun i : Fin ℓ ↦ (naivePolyRepair α jStar S b i).eval (α j)) =
          φ.toLinearMap ∘ b := by
        ext i; rw [naivePolyRepair_def, eval_mul, eval_C]
        change (b i * (pZ.eval (α jStar))⁻¹) * pZ.eval (α j) =
          ((pZ.eval (α jStar))⁻¹ * pZ.eval (α j)) * b i
        ring
      have hli : LinearIndependent F (fun i : Fin ℓ ↦
          (naivePolyRepair α jStar S b i).eval (α j)) := by
        rw [hcomp]
        exact (φ.toLinearMap.linearIndependent_iff (LinearEquiv.ker φ)).mpr b.linearIndependent
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    · rw [ite_eq_right hjS_mem]
      have hpZ_j : pZ.eval (α j) = 0 := by
        rw [eval_prod]; exact Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hj, hjS_mem⟩) (by simp)
      have hspan : Submodule.span F (Set.range fun i : Fin ℓ ↦
          (naivePolyRepair α jStar S b i).eval (α j)) = ⊥ := by
        rw [Submodule.span_eq_bot]; rintro _ ⟨i, rfl⟩; dsimp only
        rw [naivePolyRepair_def, eval_mul, eval_C, hpZ_j, mul_zero]
      rw [hspan, finrank_bot]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  have hfilter : (Finset.univ.erase jStar).filter (· ∈ S) = S := by
    ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun heq ↦ hjS (heq ▸ h), h⟩⟩
  rw [hfilter, Finset.sum_const, hS, smul_eq_mul]

end PolynomialTraceRepair

end InformationTheory

/-! ### 3. Guruswami–Wootters Subspace-Polynomial Trace Repair -/

namespace Submodule

section SubspacePolynomialRepair

open TauCeti InformationTheory

/-- **Guruswami–Wootters subspace-polynomial trace repair family**:
`C (b i) * (W.subspacePolynomial.divX).comp (C (b i) * (X - C αjStar))`. -/
@[expose]
noncomputable def subspacePolyRepair {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (W : Submodule F K) [Module.Finite F W] {ℓ : ℕ} (b : Module.Basis (Fin ℓ) F K)
    (αjStar : K) (i : Fin ℓ) : K[X] :=
  C (b i) * (W.subspacePolynomial.divX).comp (C (b i) * (X - C αjStar))

/-- Explicit definitional unfolding of `Submodule.subspacePolyRepair`. -/
theorem subspacePolyRepair_def {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]
    (W : Submodule F K) [Module.Finite F W] {ℓ : ℕ} (b : Module.Basis (Fin ℓ) F K)
    (αjStar : K) (i : Fin ℓ) :
    W.subspacePolyRepair b αjStar i =
      C (b i) * (W.subspacePolynomial.divX).comp (C (b i) * (X - C αjStar)) := rfl

private lemma X_mul_divX_subspacePolynomial {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] (W : Submodule F K) [Module.Finite F W] :
    X * W.subspacePolynomial.divX = W.subspacePolynomial := by
  have h := X_mul_divX_add W.subspacePolynomial
  have h0 : W.subspacePolynomial.coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero, eval_subspacePolynomial_eq_zero_iff]; exact W.zero_mem
  rwa [h0, C_0, add_zero] at h

/-- Fundamental identity: `(X - C αjStar) * W.subspacePolyRepair b αjStar i` equals
`W.subspacePolynomial.comp (C (b i) * (X - C αjStar))`. -/
theorem X_sub_C_mul_subspacePolyRepair {F K : Type*} [Field F] [Finite F] [Field K]
    [Algebra F K] (W : Submodule F K) [Module.Finite F W] {ℓ : ℕ}
    (b : Module.Basis (Fin ℓ) F K) (αjStar : K) (i : Fin ℓ) :
    (X - C αjStar) * W.subspacePolyRepair b αjStar i =
      W.subspacePolynomial.comp (C (b i) * (X - C αjStar)) := by
  rw [subspacePolyRepair_def]
  calc (X - C αjStar) * (C (b i) * (W.subspacePolynomial.divX).comp (C (b i) * (X - C αjStar)))
      = (C (b i) * (X - C αjStar)) *
          (W.subspacePolynomial.divX).comp (C (b i) * (X - C αjStar)) := by ring
    _ = (X * W.subspacePolynomial.divX).comp (C (b i) * (X - C αjStar)) := by rw [mul_comp, X_comp]
    _ = W.subspacePolynomial.comp (C (b i) * (X - C αjStar)) := by
        rw [X_mul_divX_subspacePolynomial]

/-- `(W.subspacePolynomial.divX).eval 0 ≠ 0` by separability of `W.subspacePolynomial`. -/
theorem eval_zero_divX_subspacePolynomial_ne_zero {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] (W : Submodule F K) [Module.Finite F W] :
    (W.subspacePolynomial.divX).eval 0 ≠ 0 := by
  have hderiv : (derivative W.subspacePolynomial).eval 0 = (W.subspacePolynomial.divX).eval 0 := by
    conv_lhs => rw [← X_mul_divX_subspacePolynomial W, derivative_mul, derivative_X, one_mul,
      eval_add, eval_mul, eval_X, zero_mul, add_zero]
  obtain ⟨a, c, hac⟩ := separable_subspacePolynomial W
  have hev := congrArg (eval (0 : K)) hac
  simp only [eval_add, eval_mul, eval_one, (eval_subspacePolynomial_eq_zero_iff W).mpr W.zero_mem,
    mul_zero, zero_add, hderiv] at hev
  intro h0; rw [h0, mul_zero] at hev; exact zero_ne_one hev

/-- When `Nat.card F ^ Module.finrank F W ≤ Fintype.card ι - k`, `W.subspacePolyRepair b (α jStar)`
defines a valid polynomial trace repair scheme for node `jStar`. -/
theorem isPolyTraceRepairScheme_subspacePolyRepair {F K ι : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Fintype ι] (W : Submodule F K) [Module.Finite F W]
    {ℓ : ℕ} (b : Module.Basis (Fin ℓ) F K) {α : ι → K} {k : ℕ} (jStar : ι)
    (hdeg : Nat.card F ^ Module.finrank F W ≤ Fintype.card ι - k) :
    IsPolyTraceRepairScheme F α k jStar (W.subspacePolyRepair b (α jStar)) := by
  have hne0 : (W.subspacePolynomial.divX).eval 0 ≠ 0 :=
    eval_zero_divX_subspacePolynomial_ne_zero W
  let φ : K ≃ₗ[F] K := mulLeftLinearEquiv F hne0
  have heval_jStar : (fun i : Fin ℓ ↦ (W.subspacePolyRepair b (α jStar) i).eval (α jStar)) =
      φ.toLinearMap ∘ b := by
    ext i; simp only [subspacePolyRepair_def, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
      sub_self, mul_zero, Function.comp_apply]; exact mul_comm _ _
  refine ⟨fun i ↦ mem_degreeLT.mpr ?_, ?_, ?_⟩
  · have hlt : (W.subspacePolynomial.divX).natDegree < Fintype.card ι - k := by
      rw [natDegree_divX_eq_natDegree_tsub_one, natDegree_subspacePolynomial]
      have hpow_pos : 1 ≤ Nat.card F ^ Module.finrank F W :=
        pow_pos Finite.card_pos (Module.finrank F W)
      omega
    let L : K[X] := C (b i) * (X - C (α jStar))
    have hL_deg : L.natDegree = 1 := by rw [natDegree_C_mul (b.ne_zero i), natDegree_X_sub_C]
    have hcomp_ne : (W.subspacePolynomial.divX).comp L ≠ 0 := fun h0 ↦ hne0 (by
      have hev := congrArg (eval (α jStar)) h0; simpa [L] using hev)
    refine (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le le_rfl).trans_lt ?_)
    rw [zero_add, degree_eq_natDegree hcomp_ne, natDegree_comp, hL_deg, mul_one]
    exact Nat.cast_lt.mpr hlt
  · rw [heval_jStar]
    exact (φ.toLinearMap.linearIndependent_iff (LinearEquiv.ker φ)).mpr b.linearIndependent
  · rw [heval_jStar, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      LinearEquiv.range]

/-- **Subspace-polynomial repair bandwidth theorem**: when `α` is injective, the repair bandwidth
of `W.subspacePolyRepair b (α jStar)` at `jStar` equals `(Fintype.card ι - 1) * (ℓ - dim W)`. -/
theorem polyRepairBandwidth_subspacePolyRepair {F K ι : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] [Fintype ι] [DecidableEq ι] (W : Submodule F K)
    [Module.Finite F W] {ℓ : ℕ} (b : Module.Basis (Fin ℓ) F K) {α : ι → K}
    (hα : Function.Injective α) (jStar : ι) :
    polyRepairBandwidth F α jStar (W.subspacePolyRepair b (α jStar)) =
      (Fintype.card ι - 1) * (ℓ - Module.finrank F W) := by
  have _ : Module.Finite F K := Module.Finite.of_basis b
  have hℓ : Module.finrank F K = ℓ := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin ℓ)
  rw [polyRepairBandwidth_def]
  have hterm : ∀ j ∈ Finset.univ.erase jStar,
      Module.finrank F (Submodule.span F (Set.range fun i : Fin ℓ ↦
        (W.subspacePolyRepair b (α jStar) i).eval (α j))) = ℓ - Module.finrank F W := by
    intro j hj
    have hz : α j - α jStar ≠ 0 := sub_ne_zero.mpr (hα.ne (Finset.ne_of_mem_erase hj))
    let z : K := α j - α jStar
    let T : K →ₗ[F] K :=
      { toFun := fun x ↦ z⁻¹ * W.subspacePolynomial.eval (z * x)
        map_add' := fun x₁ x₂ ↦ by rw [mul_add, eval_subspacePolynomial_add, mul_add]
        map_smul' := fun r x ↦ by
          rw [mul_smul_comm, eval_subspacePolynomial_smul, mul_smul_comm, RingHom.id_apply] }
    have hcomp : (fun i : Fin ℓ ↦ (W.subspacePolyRepair b (α jStar) i).eval (α j)) = T ∘ b := by
      ext i
      have hid := congrArg (eval (α j)) (W.X_sub_C_mul_subspacePolyRepair b (α jStar) i)
      simp only [eval_mul, eval_sub, eval_X, eval_C, eval_comp] at hid
      change (W.subspacePolyRepair b (α jStar) i).eval (α j) =
        z⁻¹ * W.subspacePolynomial.eval (z * b i)
      rw [← mul_comm (b i) z, ← hid, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    have hrange : Submodule.span F (Set.range fun i : Fin ℓ ↦
        (W.subspacePolyRepair b (α jStar) i).eval (α j)) = LinearMap.range T := by
      rw [hcomp, Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top]
    let φ : K ≃ₗ[F] K := mulLeftLinearEquiv F hz
    have hker : LinearMap.ker T = W.comap φ.toLinearMap := by
      ext x
      rw [LinearMap.mem_ker, Submodule.mem_comap]
      change z⁻¹ * W.subspacePolynomial.eval (z * x) = 0 ↔ z * x ∈ W
      rw [mul_eq_zero, inv_eq_zero, or_iff_right hz, eval_subspacePolynomial_eq_zero_iff]
    have hker_dim : Module.finrank F (LinearMap.ker T) = Module.finrank F W := by
      rw [hker]
      have hmap : W.comap φ.toLinearMap = W.map φ.symm.toLinearMap := by
        ext x; simp [Submodule.mem_comap]
      rw [hmap, LinearEquiv.finrank_map_eq]
    have hrn := LinearMap.finrank_range_add_finrank_ker T
    rw [← hrange, hker_dim, hℓ] at hrn; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ, smul_eq_mul]

end SubspacePolynomialRepair

end Submodule

/-! ### 4. Concrete `[4, 2, 3]` Reed–Solomon Witness over $\mathbb{F}_4 / \mathbb{F}_2$ -/

namespace InformationTheory

open TauCeti

section ConcreteWitness

private local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Explicit non-vacuity witness over $\mathbb{F}_2$ and $\mathbb{F}_4$:
for the $[4, 2, 3]$ Reed–Solomon code (`k = 2`), `naivePolyRepair` has bandwidth `4`, whereas
`Submodule.subspacePolyRepair` on `W = span (ZMod 2) {1}` achieves cut-set optimal bandwidth `3`.
-/
theorem exists_traceRepair_reedSolomon_four_two :
    ∃ (α : Fin 4 ≃ GaloisField 2 2)
      (b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2))
      (W : Submodule (ZMod 2) (GaloisField 2 2)),
      @IsMDS _ _ _ (Classical.decEq _) _ (reedSolomonCode (α : Fin 4 → GaloisField 2 2) 2) ∧
        Module.finrank (ZMod 2) W = 1 ∧
        IsPolyTraceRepairScheme (ZMod 2) α 2 0 (naivePolyRepair α 0 {1, 2} b) ∧
        polyRepairBandwidth (ZMod 2) α 0 (naivePolyRepair α 0 {1, 2} b) = 4 ∧
        IsPolyTraceRepairScheme (ZMod 2) α 2 0 (W.subspacePolyRepair b (α 0)) ∧
        polyRepairBandwidth (ZMod 2) α 0 (W.subspacePolyRepair b (α 0)) = 3 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  let α : Fin 4 ≃ GaloisField 2 2 := (Fintype.equivFinOfCardEq hcard).symm
  let b : Module.Basis (Fin 2) (ZMod 2) (GaloisField 2 2) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 2)
      (GaloisField.finrank 2 (n := 2) (by decide))
  let W : Submodule (ZMod 2) (GaloisField 2 2) := Submodule.span (ZMod 2) {(1 : GaloisField 2 2)}
  have hW_dim : Module.finrank (ZMod 2) W = 1 :=
    finrank_span_singleton (one_ne_zero : (1 : GaloisField 2 2) ≠ 0)
  have hdeg : Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) W ≤ Fintype.card (Fin 4) - 2 := by
    rw [hW_dim, Nat.card_zmod, Fintype.card_fin]; decide
  refine ⟨α, b, W, ?_, hW_dim, ?_, ?_, ?_, ?_⟩
  · exact isMDS_reedSolomonCode α.injective (by decide) (by decide)
  · exact isPolyTraceRepairScheme_naivePolyRepair α.injective (by decide) (by decide) b
  · rw [polyRepairBandwidth_naivePolyRepair α.injective (k := 2) (by decide) (by decide) b]
  · exact W.isPolyTraceRepairScheme_subspacePolyRepair b 0 hdeg
  · rw [W.polyRepairBandwidth_subspacePolyRepair b α.injective 0, hW_dim, Fintype.card_fin]

end ConcreteWitness

end InformationTheory
