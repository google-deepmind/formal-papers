module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Data.Fin.Parity
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Alexander–Spanier Cohomology of Topological Spaces and Closed Pairs

This module develops integral Alexander–Spanier (equivalently Čech on paracompact Hausdorff and
compact metric spaces) cohomology `ASCohomology`, reduced cohomology `ReducedASCohomology`, and
relative cohomology `RelASCohomology` of closed pairs $(Z, A)$ under standard Lean axioms without
universe
bumps.

## Main declarations

- `AlgebraicTopology.IsLocallyZeroASCochain`, `AlgebraicTopology.asLocallyZeroSubgroup`,
  `AlgebraicTopology.ASCochain`, `AlgebraicTopology.asCoboundary`,
  `AlgebraicTopology.ASCohomology`, `AlgebraicTopology.ReducedASCohomology`,
  `AlgebraicTopology.RelASCochain`, `AlgebraicTopology.RelASCohomology`:
  locally zero cochains, quotient cochains, coboundary, absolute/reduced/relative cohomology
  groups, and contravariant functoriality (`asCohomologyMap`, `reducedASCohomologyMap`,
  `relASCohomologyMap`, homeomorphism `AddEquiv`s, and retraction injectivity).
- `AlgebraicTopology.asRestrict_surjective`, `AlgebraicTopology.asConnectingHom`,
  `AlgebraicTopology.asConnectingHom_injective_of_subsingleton`,
  `AlgebraicTopology.subsingleton_reducedASCohomology_of_closed_pair`,
  `AlgebraicTopology.asConnectingHom_naturality`:
  surjectivity of cochain restriction, connecting homomorphism for closed pairs,
  exactness / injectivity criteria, and pair-map naturality.
-/

@[expose] public section

open Set Topology

namespace AlgebraicTopology

universe u v

/-! ### 1. Raw Alexander–Spanier Cochains and Locally Zero Cochains -/

section LocallyZero

variable {Z : Type u} [TopologicalSpace Z]

/-- A raw $k$-cochain $\varphi : Z^{k+1} \to \mathbb{Z}$ is *locally zero* if there exists an open
cover $\mathcal{U}$ of $Z$ such that $\varphi$ vanishes on every $(k+1)$-tuple contained in a
single member $V \in \mathcal{U}$. -/
def IsLocallyZeroASCochain (k : ℕ) (φ : (Fin (k + 1) → Z) → ℤ) : Prop :=
  ∃ U : Set (Set Z), (∀ V ∈ U, IsOpen V) ∧ ⋃₀ U = univ ∧
    ∀ V ∈ U, ∀ x : Fin (k + 1) → Z, range x ⊆ V → φ x = 0

/-- Equational unfolding of `AlgebraicTopology.IsLocallyZeroASCochain`. -/
theorem isLocallyZeroASCochain_def (k : ℕ) (φ : (Fin (k + 1) → Z) → ℤ) :
    IsLocallyZeroASCochain k φ =
      (∃ U : Set (Set Z), (∀ V ∈ U, IsOpen V) ∧ ⋃₀ U = univ ∧
        ∀ V ∈ U, ∀ x : Fin (k + 1) → Z, range x ⊆ V → φ x = 0) := rfl

/-- Logical characterization of `AlgebraicTopology.IsLocallyZeroASCochain`. -/
@[simp, grind =]
theorem isLocallyZeroASCochain_iff {k : ℕ} {φ : (Fin (k + 1) → Z) → ℤ} :
    IsLocallyZeroASCochain k φ ↔
      ∃ U : Set (Set Z), (∀ V ∈ U, IsOpen V) ∧ ⋃₀ U = univ ∧
        ∀ V ∈ U, ∀ x : Fin (k + 1) → Z, range x ⊆ V → φ x = 0 := Iff.rfl

/-- Alternative pointwise open-neighborhood characterization of
`AlgebraicTopology.IsLocallyZeroASCochain`. -/
theorem isLocallyZeroASCochain_iff_forall {k : ℕ} {φ : (Fin (k + 1) → Z) → ℤ} :
    IsLocallyZeroASCochain k φ ↔
      ∀ z : Z, ∃ V : Set Z, IsOpen V ∧ z ∈ V ∧
        ∀ x : Fin (k + 1) → Z, range x ⊆ V → φ x = 0 := by
  constructor
  · rintro ⟨U, hUo, hUcov, hUz⟩ z
    obtain ⟨V, hVU, hzV⟩ := mem_sUnion.mp (hUcov ▸ mem_univ z)
    exact ⟨V, hUo V hVU, hzV, hUz V hVU⟩
  · intro h
    choose V hVo hzV hVz using h
    refine ⟨range V, ?_, eq_univ_of_forall fun z ↦ mem_sUnion.mpr ⟨V z, ⟨z, rfl⟩, hzV z⟩, ?_⟩
    · rintro _ ⟨z, rfl⟩; exact hVo z
    · rintro _ ⟨z, rfl⟩ x hx; exact hVz z x hx

/-- The zero cochain is locally zero. -/
theorem isLocallyZeroASCochain_zero (k : ℕ) : IsLocallyZeroASCochain (Z := Z) k 0 :=
  ⟨{univ}, by simp, sUnion_singleton univ, fun _ _ _ _ ↦ rfl⟩

/-- Negation preserves local vanishing of raw Alexander–Spanier cochains. -/
theorem IsLocallyZeroASCochain.neg {k : ℕ} {φ : (Fin (k + 1) → Z) → ℤ}
    (h : IsLocallyZeroASCochain k φ) : IsLocallyZeroASCochain k (-φ) :=
  let ⟨U, hUo, hUcov, hUz⟩ := h
  ⟨U, hUo, hUcov, fun V hV x hx ↦ by simp [hUz V hV x hx]⟩

/-- Sum of two locally zero raw Alexander–Spanier cochains is locally zero. -/
theorem IsLocallyZeroASCochain.add {k : ℕ} {φ ψ : (Fin (k + 1) → Z) → ℤ}
    (hφ : IsLocallyZeroASCochain k φ) (hψ : IsLocallyZeroASCochain k ψ) :
    IsLocallyZeroASCochain k (φ + ψ) := by
  rw [isLocallyZeroASCochain_iff_forall] at hφ hψ ⊢
  intro z
  obtain ⟨V₁, hV₁o, hzV₁, hV₁z⟩ := hφ z
  obtain ⟨V₂, hV₂o, hzV₂, hV₂z⟩ := hψ z
  refine ⟨V₁ ∩ V₂, hV₁o.inter hV₂o, ⟨hzV₁, hzV₂⟩, fun x hx ↦ ?_⟩
  simp [hV₁z x (hx.trans inter_subset_left), hV₂z x (hx.trans inter_subset_right)]

/-- Pullback along a continuous map preserves locally zero cochains. -/
theorem IsLocallyZeroASCochain.comp {Z' : Type v} [TopologicalSpace Z'] {k : ℕ}
    {f : C(Z', Z)} {φ : (Fin (k + 1) → Z) → ℤ} (h : IsLocallyZeroASCochain k φ) :
    IsLocallyZeroASCochain k (fun x : Fin (k + 1) → Z' ↦ φ (f ∘ x)) := by
  rw [isLocallyZeroASCochain_iff_forall] at h ⊢
  intro w
  obtain ⟨V, hVo, hwV, hVz⟩ := h (f w)
  refine ⟨f ⁻¹' V, hVo.preimage f.continuous, hwV, fun x hx ↦ hVz (f ∘ x) ?_⟩
  rintro _ ⟨i, rfl⟩; exact hx ⟨i, rfl⟩

end LocallyZero

section RawCoboundary

variable {Z : Type u}

/-- Raw Alexander–Spanier coboundary $\delta_{\mathrm{raw}} \varphi$ on functions
$(Z^{k+1}) \to \mathbb{Z}$. -/
def rawASCoboundary (k : ℕ) (φ : (Fin (k + 1) → Z) → ℤ) : (Fin (k + 2) → Z) → ℤ :=
  fun x ↦ ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) * φ (x ∘ i.succAbove)

/-- Equational unfolding of `AlgebraicTopology.rawASCoboundary`. -/
theorem rawASCoboundary_def (k : ℕ) (φ : (Fin (k + 1) → Z) → ℤ) (x : Fin (k + 2) → Z) :
    rawASCoboundary k φ x = ∑ i : Fin (k + 2), (-1 : ℤ) ^ (i : ℕ) * φ (x ∘ i.succAbove) := rfl

/-- Raw coboundary as an additive group homomorphism. -/
def rawASCoboundaryHom (Z : Type u) (k : ℕ) :
    ((Fin (k + 1) → Z) → ℤ) →+ ((Fin (k + 2) → Z) → ℤ) where
  toFun := rawASCoboundary k
  map_zero' := by ext x; simp [rawASCoboundary]
  map_add' φ ψ := by ext x; simp [rawASCoboundary, mul_add, Finset.sum_add_distrib]

@[simp, grind =]
theorem rawASCoboundaryHom_apply (Z : Type u) (k : ℕ) (φ : (Fin (k + 1) → Z) → ℤ) :
    rawASCoboundaryHom Z k φ = rawASCoboundary k φ := rfl

/-- Raw Alexander–Spanier coboundary satisfies $d \circ d = 0$. -/
theorem rawASCoboundary_comp_rawASCoboundary (k : ℕ) (φ : (Fin (k + 1) → Z) → ℤ) :
    rawASCoboundary (k + 1) (rawASCoboundary k φ) = 0 := by
  ext x
  simp only [rawASCoboundary_def, Pi.zero_apply, Finset.mul_sum, ← Finset.sum_product']
  let P := Fin (k + 3) × Fin (k + 2)
  let S : Finset P := Finset.univ.filter (fun ij : P ↦ ij.2.castSucc < ij.1)
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun ij _ ↦ (ij.1.succAbove ij.2, ij.2.predAbove ij.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ hij
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hij ⊢
    rw [Fin.succAbove_of_castSucc_lt i j hij, Fin.predAbove_of_castSucc_lt j i hij]
    simp only [Fin.le_def, Fin.val_castSucc, Fin.val_pred]
    have hlt : (j : ℕ) < (i : ℕ) := by simpa [Fin.lt_def] using hij
    omega
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    have h₁' := congrArg Prod.fst heq
    have h₂' := congrArg Prod.snd heq
    dsimp only at h₁' h₂'
    rw [Fin.succAbove_of_castSucc_lt i₁ j₁ h₁, Fin.succAbove_of_castSucc_lt i₂ j₂ h₂] at h₁'
    rw [Fin.predAbove_of_castSucc_lt j₁ i₁ h₁, Fin.predAbove_of_castSucc_lt j₂ i₂ h₂] at h₂'
    have hj : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val h₁')
    have hi : i₁ = i₂ := Fin.ext (by
      have hv := congrArg Fin.val h₂'
      simp only [Fin.val_pred] at hv
      have h1 : 0 < (i₁ : ℕ) := by
        have := Fin.lt_def.mp h₁; simp only [Fin.val_castSucc] at this; omega
      have h2 : 0 < (i₂ : ℕ) := by
        have := Fin.lt_def.mp h₂; simp only [Fin.val_castSucc] at this; omega
      omega)
    exact Prod.ext hi hj
  · rintro ⟨i', j'⟩ hij'
    simp only [S, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hij'
    have hlt : (i' : ℕ) < k + 2 :=
      lt_of_le_of_lt (by simpa [Fin.le_def] using hij') (Fin.is_lt j')
    have hsuc : (i'.castLT hlt).castSucc < j'.succ := by
      rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castLT, Fin.val_succ]
      have : (i' : ℕ) ≤ (j' : ℕ) := by simpa [Fin.le_def] using hij'
      omega
    refine ⟨(j'.succ, Fin.castLT i' hlt), by simpa [S] using hsuc, ?_⟩
    rw [Fin.succAbove_of_castSucc_lt _ _ hsuc, Fin.predAbove_of_castSucc_lt _ _ hsuc]
    ext <;> simp
  · rintro ⟨i, j⟩ _
    dsimp only
    have hneg : (-1 : ℤ) ^ ((i.succAbove j : ℕ) + (j.predAbove i : ℕ)) =
        -((-1 : ℤ) ^ ((i : ℕ) + (j : ℕ))) := by
      simpa using Fin.neg_one_pow_succAbove_add_predAbove (R := ℤ) i j
    have hcomp : (x ∘ (i.succAbove j).succAbove) ∘ (j.predAbove i).succAbove =
        (x ∘ i.succAbove) ∘ j.succAbove := by
      ext t; exact congrArg x (Fin.succAbove_succAbove_succAbove_predAbove i j t)
    have hpow : (-1 : ℤ) ^ (i : ℕ) * (-1 : ℤ) ^ (j : ℕ) =
        -((-1 : ℤ) ^ (i.succAbove j : ℕ) * (-1 : ℤ) ^ (j.predAbove i : ℕ)) := by
      rw [← pow_add, ← pow_add, hneg, neg_neg]
    rw [← mul_assoc, hpow, hcomp, neg_mul, mul_assoc]

end RawCoboundary

/-! ### 2. Quotient Cochains, Cohomology, Reduced & Relative Cohomology, and Functoriality -/

section CohomologyDefs

variable (Z : Type u) [TopologicalSpace Z]

/-- Additive subgroup of locally zero Alexander–Spanier $k$-cochains on $Z$. -/
def asLocallyZeroSubgroup (k : ℕ) : AddSubgroup ((Fin (k + 1) → Z) → ℤ) where
  carrier := {φ | IsLocallyZeroASCochain k φ}
  zero_mem' := isLocallyZeroASCochain_zero k
  add_mem' hφ hψ := hφ.add hψ
  neg_mem' hφ := hφ.neg

@[simp, grind =]
theorem mem_asLocallyZeroSubgroup_iff {k : ℕ} {φ : (Fin (k + 1) → Z) → ℤ} :
    φ ∈ asLocallyZeroSubgroup Z k ↔ IsLocallyZeroASCochain k φ := Iff.rfl

/-- Quotient Alexander–Spanier $k$-cochain group $C^k_{\mathrm{AS}}(Z; \mathbb{Z})$. -/
abbrev ASCochain (k : ℕ) : Type u :=
  ((Fin (k + 1) → Z) → ℤ) ⧸ asLocallyZeroSubgroup Z k

variable {Z} in
/-- Canonical quotient map from raw $k$-cochains to `AlgebraicTopology.ASCochain Z k`. -/
def asCochainMk {k : ℕ} : ((Fin (k + 1) → Z) → ℤ) →+ ASCochain Z k :=
  QuotientAddGroup.mk' (asLocallyZeroSubgroup Z k)

variable {Z} in
@[simp, grind =]
theorem asCochainMk_eq_zero_iff {k : ℕ}
    {φ : (Fin (k + 1) → Z) → ℤ} :
    asCochainMk (Z := Z) (k := k) φ = 0 ↔ IsLocallyZeroASCochain k φ :=
  QuotientAddGroup.eq_zero_iff φ

variable {Z} in
/-- Raw coboundary preserves locally zero cochains. -/
theorem IsLocallyZeroASCochain.rawASCoboundary {k : ℕ}
    {φ : (Fin (k + 1) → Z) → ℤ} (h : IsLocallyZeroASCochain k φ) :
    IsLocallyZeroASCochain (k + 1) (rawASCoboundary k φ) := by
  obtain ⟨U, hUo, hUcov, hUz⟩ := h
  refine ⟨U, hUo, hUcov, fun V hV x hx ↦ Finset.sum_eq_zero fun i _ ↦ ?_⟩
  rw [hUz V hV (x ∘ i.succAbove) (by rintro _ ⟨t, rfl⟩; exact hx ⟨i.succAbove t, rfl⟩), mul_zero]

/-- Coboundary homomorphism $\delta^k : C^k_{\mathrm{AS}}(Z; \mathbb{Z}) \to+
C^{k+1}_{\mathrm{AS}}(Z; \mathbb{Z})$. -/
def asCoboundary (k : ℕ) : ASCochain Z k →+ ASCochain Z (k + 1) :=
  QuotientAddGroup.lift (asLocallyZeroSubgroup Z k)
    ((asCochainMk (Z := Z) (k := k + 1)).comp (rawASCoboundaryHom Z k))
    fun _ hφ ↦ asCochainMk_eq_zero_iff.mpr hφ.rawASCoboundary

variable {Z} in
@[simp, grind =]
theorem asCoboundary_asCochainMk (k : ℕ)
    (φ : (Fin (k + 1) → Z) → ℤ) :
    asCoboundary Z k (asCochainMk φ) = asCochainMk (rawASCoboundary k φ) := rfl

@[simp]
theorem asCoboundary_comp_asCoboundary (k : ℕ) :
    (asCoboundary Z (k + 1)).comp (asCoboundary Z k) = 0 := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c
  change asCoboundary Z (k + 1) (asCoboundary Z k (asCochainMk φ)) = 0
  simp [rawASCoboundary_comp_rawASCoboundary]

@[simp]
theorem asCoboundary_asCoboundary (k : ℕ) (c : ASCochain Z k) :
    asCoboundary Z (k + 1) (asCoboundary Z k c) = 0 :=
  DFunLike.congr_fun (asCoboundary_comp_asCoboundary Z k) c

/-- Subgroup of Alexander–Spanier $k$-cocycles in `ASCochain Z k`. -/
def asCocycleSubgroup (k : ℕ) : AddSubgroup (ASCochain Z k) := (asCoboundary Z k).ker

variable {Z} in
@[simp, grind =]
theorem mem_asCocycleSubgroup_iff {k : ℕ}
    {c : ASCochain Z k} :
    c ∈ asCocycleSubgroup Z k ↔ asCoboundary Z k c = 0 := Iff.rfl

/-- Subgroup of Alexander–Spanier $k$-coboundaries inside `asCocycleSubgroup Z k`. -/
def asCoboundarySubgroup : (k : ℕ) → AddSubgroup (asCocycleSubgroup Z k)
  | 0 => ⊥
  | k + 1 => ((asCoboundary Z k).codRestrict (asCocycleSubgroup Z (k + 1))
      fun c ↦ asCoboundary_asCoboundary Z k c).range

variable {Z} in
@[simp, grind =]
theorem mem_asCoboundarySubgroup_zero_iff
    {c : asCocycleSubgroup Z 0} :
    c ∈ asCoboundarySubgroup Z 0 ↔ c = 0 := Iff.rfl

variable {Z} in
@[simp, grind =]
theorem mem_asCoboundarySubgroup_succ_iff (k : ℕ)
    {c : asCocycleSubgroup Z (k + 1)} :
    c ∈ asCoboundarySubgroup Z (k + 1) ↔ ∃ b : ASCochain Z k, asCoboundary Z k b = c.val :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩

/-- Integral Alexander–Spanier cohomology group $H^k_{\mathrm{AS}}(Z; \mathbb{Z})$. -/
abbrev ASCohomology (k : ℕ) : Type u :=
  asCocycleSubgroup Z k ⧸ asCoboundarySubgroup Z k

instance instAddCommGroupASCohomology (k : ℕ) : AddCommGroup (ASCohomology Z k) :=
  inferInstanceAs (AddCommGroup (asCocycleSubgroup Z k ⧸ asCoboundarySubgroup Z k))

/-- Constant raw $0$-cochain on $Z$ taking value $n \in \mathbb{Z}$. -/
def constRawASCochain (n : ℤ) : (Fin 1 → Z) → ℤ := fun _ ↦ n

variable {Z} in
omit [TopologicalSpace Z] in
/-- Evaluation of `AlgebraicTopology.constRawASCochain`. -/
@[simp, grind =]
theorem constRawASCochain_apply (n : ℤ) (x : Fin 1 → Z) :
    constRawASCochain Z n x = n := rfl

omit [TopologicalSpace Z] in
/-- Constant raw $0$-cochain is a raw $0$-cocycle. -/
@[simp]
theorem rawASCoboundary_constRawASCochain (n : ℤ) :
    rawASCoboundary 0 (constRawASCochain Z n) = 0 := by
  ext x; simp [rawASCoboundary, Fin.sum_univ_two]

/-- Coaugmentation $\eta_Z : \mathbb{Z} \to+ H^0_{\mathrm{AS}}(Z; \mathbb{Z})$. -/
def asCohomologyZeroAug : ℤ →+ ASCohomology Z 0 where
  toFun n := QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)
    ⟨asCochainMk (constRawASCochain Z n),
      by simp [asCocycleSubgroup, rawASCoboundary_constRawASCochain]⟩
  map_zero' := by
    rw [← map_zero (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0))]
    refine congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)) (Subtype.ext ?_)
    change asCochainMk (constRawASCochain Z 0) = 0
    rw [asCochainMk_eq_zero_iff]
    exact ⟨{univ}, by simp, sUnion_singleton univ, fun _ _ _ _ ↦ rfl⟩
  map_add' m n := by
    rw [← map_add]
    refine congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)) (Subtype.ext ?_)
    change asCochainMk (constRawASCochain Z (m + n)) =
      asCochainMk (constRawASCochain Z m) + asCochainMk (constRawASCochain Z n)
    rw [← map_add]; rfl

variable {Z} in
@[simp, grind =]
theorem asCohomologyZeroAug_apply (n : ℤ) :
    asCohomologyZeroAug Z n = QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)
      ⟨asCochainMk (constRawASCochain Z n),
        by simp [asCocycleSubgroup, rawASCoboundary_constRawASCochain]⟩ := rfl

/-- Reduced integral Alexander–Spanier cohomology $\widetilde{H}^k_{\mathrm{AS}}(Z; \mathbb{Z})$. -/
def ReducedASCohomology : (k : ℕ) → Type u
  | 0 => ASCohomology Z 0 ⧸ (asCohomologyZeroAug Z).range
  | k + 1 => ASCohomology Z (k + 1)

instance instAddCommGroupReducedASCohomology (k : ℕ) : AddCommGroup (ReducedASCohomology Z k) :=
  match k with
  | 0 => inferInstanceAs (AddCommGroup (ASCohomology Z 0 ⧸ (asCohomologyZeroAug Z).range))
  | k + 1 => inferInstanceAs (AddCommGroup (ASCohomology Z (k + 1)))

/-- Canonical quotient map $H^k_{\mathrm{AS}}(Z; \mathbb{Z}) \to+
\widetilde{H}^k_{\mathrm{AS}}(Z; \mathbb{Z})$. -/
def toReducedASCohomology : (k : ℕ) → ASCohomology Z k →+ ReducedASCohomology Z k
  | 0 => QuotientAddGroup.mk' (asCohomologyZeroAug Z).range
  | _ + 1 => AddMonoidHom.id _

theorem toReducedASCohomology_surjective (k : ℕ) :
    Function.Surjective (toReducedASCohomology Z k) :=
  match k with
  | 0 => QuotientAddGroup.mk'_surjective _
  | _ + 1 => Function.surjective_id

variable {Z} in
@[simp, grind =]
theorem toReducedASCohomology_zero_eq_zero_iff
    {x : ASCohomology Z 0} :
    toReducedASCohomology Z 0 x = 0 ↔ ∃ n : ℤ, asCohomologyZeroAug Z n = x :=
  QuotientAddGroup.eq_zero_iff x

variable {Z} in
/-- On a space $Z$, a $0$-cocycle class lies in $\mathrm{im}(\eta_Z)$ iff $\varphi$ is locally
zero modulo some constant $n \in \mathbb{Z}$. -/
theorem asCohomology_zero_eq_aug_iff (φ : (Fin 1 → Z) → ℤ)
    (hφ : IsLocallyZeroASCochain 1 (rawASCoboundary 0 φ)) :
    (toReducedASCohomology Z 0
      (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)
        ⟨asCochainMk φ, by simpa [asCocycleSubgroup] using hφ⟩) = 0) ↔
      ∃ n : ℤ, IsLocallyZeroASCochain 0 (φ - constRawASCochain Z n) := by
  rw [toReducedASCohomology_zero_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [asCohomologyZeroAug_apply] at hn
    have hdiff := QuotientAddGroup.eq_iff_sub_mem.mp hn
    rw [mem_asCoboundarySubgroup_zero_iff, sub_eq_zero] at hdiff
    rw [← asCochainMk_eq_zero_iff, map_sub, sub_eq_zero]
    exact (congrArg Subtype.val hdiff).symm
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [asCohomologyZeroAug_apply]
    refine congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0)) (Subtype.ext ?_)
    change asCochainMk (constRawASCochain Z n) = asCochainMk φ
    rw [← sub_eq_zero, ← map_sub, asCochainMk_eq_zero_iff]
    have hneg := hn.neg
    convert hneg using 1; ext i; simp [constRawASCochain]

end CohomologyDefs

section RelativeAndFunctoriality

/-- Continuous restriction of $F : C(Z', Z)$ to subsets $A' \subseteq Z'$, $A \subseteq Z$ with
$F(A') \subseteq A$. -/
def restrictSubsetMap {Z' : Type v} {Z : Type u} [TopologicalSpace Z'] [TopologicalSpace Z]
    {A' : Set Z'} {A : Set Z} (F : C(Z', Z)) (hF : F '' A' ⊆ A) : C(A', A) :=
  ⟨fun a' ↦ ⟨F a'.val, hF ⟨a'.val, a'.property, rfl⟩⟩,
    (F.continuous.comp continuous_subtypeVal).subtype_mk _⟩

/-- Pullback along a continuous map $f : C(Z', Z)$ on quotient Alexander–Spanier $k$-cochains. -/
def asCochainMap {Z' : Type v} {Z : Type u} [TopologicalSpace Z'] [TopologicalSpace Z]
    (f : C(Z', Z)) (k : ℕ) : ASCochain Z k →+ ASCochain Z' k :=
  QuotientAddGroup.lift (asLocallyZeroSubgroup Z k)
    ((asCochainMk (Z := Z') (k := k)).comp
      { toFun := fun φ x ↦ φ (f ∘ x)
        map_zero' := rfl
        map_add' := fun _ _ ↦ rfl })
    fun _ hφ ↦ asCochainMk_eq_zero_iff.mpr (hφ.comp (f := f))

@[simp, grind =]
theorem asCochainMap_asCochainMk {Z' : Type v} {Z : Type u} [TopologicalSpace Z']
    [TopologicalSpace Z] (f : C(Z', Z)) (k : ℕ) (φ : (Fin (k + 1) → Z) → ℤ) :
    asCochainMap f k (asCochainMk φ) = asCochainMk (fun x ↦ φ (f ∘ x)) := rfl

@[simp]
theorem asCochainMap_id {Z : Type u} [TopologicalSpace Z] (k : ℕ) :
    asCochainMap (ContinuousMap.id Z) k = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c; rfl

theorem asCochainMap_comp {Z'' : Type*} {Z' : Type v} {Z : Type u}
    [TopologicalSpace Z''] [TopologicalSpace Z'] [TopologicalSpace Z]
    (g : C(Z', Z)) (f : C(Z'', Z')) (k : ℕ) :
    asCochainMap (g.comp f) k = (asCochainMap f k).comp (asCochainMap g k) := by
  refine AddMonoidHom.ext fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c; rfl

/-- Naturality of `asCoboundary` with respect to `asCochainMap`. -/
theorem asCoboundary_asCochainMap {Z' : Type v} {Z : Type u} [TopologicalSpace Z']
    [TopologicalSpace Z] (f : C(Z', Z)) (k : ℕ) (c : ASCochain Z k) :
    asCoboundary Z' k (asCochainMap f k c) = asCochainMap f (k + 1) (asCoboundary Z k c) := by
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup Z k) c
  change asCochainMk (rawASCoboundary k fun x ↦ φ (f ∘ x)) =
    asCochainMk fun x ↦ rawASCoboundary k φ (f ∘ x)
  exact congrArg asCochainMk (by ext x; simp [rawASCoboundary, Function.comp_def])

/-- Restriction of Alexander–Spanier $k$-cochains on $Z$ to a subspace $A \subseteq Z$. -/
def asRestrict (Z : Type u) [TopologicalSpace Z] (A : Set Z) (k : ℕ) :
    ASCochain Z k →+ ASCochain A k :=
  asCochainMap (⟨Subtype.val, continuous_subtypeVal⟩ : C(A, Z)) k

@[simp, grind =]
theorem asRestrict_asCochainMk {Z : Type u} [TopologicalSpace Z] (A : Set Z) (k : ℕ)
    (φ : (Fin (k + 1) → Z) → ℤ) :
    asRestrict Z A k (asCochainMk φ) =
      asCochainMk (fun x : Fin (k + 1) → A ↦ φ (Subtype.val ∘ x)) := rfl

/-- Subgroup of Alexander–Spanier $k$-cochains on $Z$ vanishing locally on the subspace $A$. -/
def relASCochainSubgroup (Z : Type u) [TopologicalSpace Z] (A : Set Z) (k : ℕ) :
    AddSubgroup (ASCochain Z k) :=
  (asRestrict Z A k).ker

/-- Relative Alexander–Spanier $k$-cochain group $C^k_{\mathrm{AS}}(Z, A; \mathbb{Z})$. -/
abbrev RelASCochain (Z : Type u) [TopologicalSpace Z] (A : Set Z) (k : ℕ) : Type u :=
  relASCochainSubgroup Z A k

theorem asRestrict_eq_zero_iff_mem {Z : Type u} [TopologicalSpace Z] (A : Set Z) (k : ℕ)
    (c : ASCochain Z k) :
    asRestrict Z A k c = 0 ↔ c ∈ relASCochainSubgroup Z A k := Iff.rfl

@[simp, grind =]
theorem mem_relASCochainSubgroup_iff {Z : Type u} [TopologicalSpace Z] {A : Set Z} {k : ℕ}
    {φ : (Fin (k + 1) → Z) → ℤ} :
    asCochainMk φ ∈ relASCochainSubgroup Z A k ↔
      IsLocallyZeroASCochain k (fun x : Fin (k + 1) → A ↦ φ (Subtype.val ∘ x)) := by
  rw [← asRestrict_eq_zero_iff_mem, asRestrict_asCochainMk, asCochainMk_eq_zero_iff]

/-- Coboundary maps relative cochains into relative cochains. -/
theorem asCoboundary_mem_relASCochainSubgroup {Z : Type u} [TopologicalSpace Z] (A : Set Z)
    (k : ℕ) {c : ASCochain Z k} (hc : c ∈ relASCochainSubgroup Z A k) :
    asCoboundary Z k c ∈ relASCochainSubgroup Z A (k + 1) := by
  rw [← asRestrict_eq_zero_iff_mem] at hc ⊢
  rw [asRestrict, ← asCoboundary_asCochainMap, ← asRestrict, hc, map_zero]

/-- Pullback of relative cochains along continuous $F : C(Z', Z)$ ($F(A') \subseteq A$). -/
theorem asCochainMap_mem_relASCochainSubgroup {Z' : Type v} {Z : Type u} [TopologicalSpace Z']
    [TopologicalSpace Z] {A' : Set Z'} {A : Set Z} (F : C(Z', Z)) (hF : F '' A' ⊆ A) (k : ℕ)
    {c : ASCochain Z k} (hc : c ∈ relASCochainSubgroup Z A k) :
    asCochainMap F k c ∈ relASCochainSubgroup Z' A' k := by
  rw [← asRestrict_eq_zero_iff_mem] at hc ⊢
  have hcomm : F.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(A', Z')) =
      (⟨Subtype.val, continuous_subtypeVal⟩ : C(A, Z)).comp (restrictSubsetMap F hF) := rfl
  change asCochainMap ⟨Subtype.val, continuous_subtypeVal⟩ k (asCochainMap F k c) = 0
  rw [← AddMonoidHom.comp_apply, ← asCochainMap_comp, hcomm, asCochainMap_comp,
    AddMonoidHom.comp_apply]
  change asCochainMap (restrictSubsetMap F hF) k (asRestrict Z A k c) = 0
  rw [hc, map_zero]

/-- Relative Alexander–Spanier coboundary. -/
def relASCoboundary (Z : Type u) [TopologicalSpace Z] (A : Set Z) (k : ℕ) :
    RelASCochain Z A k →+ RelASCochain Z A (k + 1) :=
  ((asCoboundary Z k).comp (relASCochainSubgroup Z A k).subtype).codRestrict
    (relASCochainSubgroup Z A (k + 1)) fun c ↦ asCoboundary_mem_relASCochainSubgroup A k c.property

@[simp, grind =]
theorem val_relASCoboundary {Z : Type u} [TopologicalSpace Z] (A : Set Z) (k : ℕ)
    (c : RelASCochain Z A k) : (relASCoboundary Z A k c).val = asCoboundary Z k c.val := rfl

@[simp]
theorem relASCoboundary_relASCoboundary {Z : Type u} [TopologicalSpace Z] (A : Set Z) (k : ℕ)
    (c : RelASCochain Z A k) : relASCoboundary Z A (k + 1) (relASCoboundary Z A k c) = 0 := by
  ext1; simp

/-- Subgroup of relative Alexander–Spanier $k$-cocycles on $(Z, A)$. -/
def relASCocycleSubgroup (Z : Type u) [TopologicalSpace Z] (A : Set Z) (k : ℕ) :
    AddSubgroup (RelASCochain Z A k) := (relASCoboundary Z A k).ker

@[simp, grind =]
theorem mem_relASCocycleSubgroup_iff {Z : Type u} [TopologicalSpace Z] {A : Set Z} {k : ℕ}
    {c : RelASCochain Z A k} : c ∈ relASCocycleSubgroup Z A k ↔ relASCoboundary Z A k c = 0 :=
  Iff.rfl

/-- Subgroup of relative Alexander–Spanier $k$-coboundaries inside `relASCocycleSubgroup Z A k`. -/
def relASCoboundarySubgroup (Z : Type u) [TopologicalSpace Z] (A : Set Z) :
    (k : ℕ) → AddSubgroup (relASCocycleSubgroup Z A k)
  | 0 => ⊥
  | k + 1 => ((relASCoboundary Z A k).codRestrict (relASCocycleSubgroup Z A (k + 1))
      fun c ↦ relASCoboundary_relASCoboundary A k c).range

@[simp, grind =]
theorem mem_relASCoboundarySubgroup_succ_iff {Z : Type u} [TopologicalSpace Z] {A : Set Z} (k : ℕ)
    {c : relASCocycleSubgroup Z A (k + 1)} :
    c ∈ relASCoboundarySubgroup Z A (k + 1) ↔
      ∃ b : RelASCochain Z A k, relASCoboundary Z A k b = c.val :=
  ⟨fun ⟨b, hb⟩ ↦ ⟨b, congrArg Subtype.val hb⟩, fun ⟨b, hb⟩ ↦ ⟨b, Subtype.ext hb⟩⟩

/-- Relative Alexander–Spanier cohomology group $H^k_{\mathrm{AS}}(Z, A; \mathbb{Z})$. -/
abbrev RelASCohomology (Z : Type u) [TopologicalSpace Z] (A : Set Z) (k : ℕ) : Type u :=
  relASCocycleSubgroup Z A k ⧸ relASCoboundarySubgroup Z A k

/-- Contravariant map $H^k_{\mathrm{AS}}(Z; \mathbb{Z}) \to+ H^k_{\mathrm{AS}}(Z'; \mathbb{Z})$
induced by $f : C(Z', Z)$. -/
def asCohomologyMap {Z' : Type v} {Z : Type u} [TopologicalSpace Z'] [TopologicalSpace Z]
    (f : C(Z', Z)) (k : ℕ) : ASCohomology Z k →+ ASCohomology Z' k :=
  QuotientAddGroup.map (asCoboundarySubgroup Z k) (asCoboundarySubgroup Z' k)
    { toFun := fun c ↦ ⟨asCochainMap f k c.val, by
        simp only [mem_asCocycleSubgroup_iff] at *
        rw [asCoboundary_asCochainMap, c.property, map_zero]⟩
      map_zero' := by ext1; simp
      map_add' := fun a b ↦ by ext1; simp }
    (by
      cases k with
      | zero => simp [asCoboundarySubgroup]
      | succ k =>
        rintro ⟨c, hc⟩ ⟨b, hb⟩
        rw [AddSubgroup.mem_comap, mem_asCoboundarySubgroup_succ_iff]
        refine ⟨asCochainMap f k b, ?_⟩
        rw [asCoboundary_asCochainMap]
        exact congrArg (asCochainMap f (k + 1)) (congrArg Subtype.val hb))

@[grind =]
theorem asCohomologyMap_mk {Z' : Type v} {Z : Type u} [TopologicalSpace Z'] [TopologicalSpace Z]
    (f : C(Z', Z)) (k : ℕ) (c : asCocycleSubgroup Z k) :
    asCohomologyMap f k (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) c) =
      QuotientAddGroup.mk' (asCoboundarySubgroup Z' k)
        ⟨asCochainMap f k c.val, by
          simp only [mem_asCocycleSubgroup_iff]
          rw [asCoboundary_asCochainMap, mem_asCocycleSubgroup_iff.mp c.property, map_zero]⟩ := rfl

@[simp]
theorem asCohomologyMap_id {Z : Type u} [TopologicalSpace Z] (k : ℕ) :
    asCohomologyMap (ContinuousMap.id Z) k = AddMonoidHom.id _ := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z k) x
  exact congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Z k))
    (Subtype.ext (by simp [asCochainMap_id]))

theorem asCohomologyMap_comp {Z'' : Type*} {Z' : Type v} {Z : Type u}
    [TopologicalSpace Z''] [TopologicalSpace Z'] [TopologicalSpace Z]
    (g : C(Z', Z)) (f : C(Z'', Z')) (k : ℕ) :
    asCohomologyMap (g.comp f) k = (asCohomologyMap f k).comp (asCohomologyMap g k) := by
  refine AddMonoidHom.ext fun x ↦ ?_
  obtain ⟨c, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup Z k) x
  exact congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Z'' k))
    (Subtype.ext (by simp [asCochainMap_comp]))

/-- Naturality of `asCohomologyZeroAug` along continuous maps. -/
theorem asCohomologyMap_zero_aug {Z' : Type v} {Z : Type u} [TopologicalSpace Z']
    [TopologicalSpace Z] (f : C(Z', Z)) (n : ℤ) :
    asCohomologyMap f 0 (asCohomologyZeroAug Z n) = asCohomologyZeroAug Z' n := by
  rw [asCohomologyZeroAug_apply, asCohomologyMap_mk, asCohomologyZeroAug_apply]
  exact congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup Z' 0)) (Subtype.ext rfl)

/-- Contravariant map on reduced Alexander–Spanier cohomology. -/
def reducedASCohomologyMap {Z' : Type v} {Z : Type u} [TopologicalSpace Z'] [TopologicalSpace Z]
    (f : C(Z', Z)) : (k : ℕ) → ReducedASCohomology Z k →+ ReducedASCohomology Z' k
  | 0 => QuotientAddGroup.map (asCohomologyZeroAug Z).range (asCohomologyZeroAug Z').range
      (asCohomologyMap f 0) fun _ ⟨n, hn⟩ ↦ ⟨n, hn ▸ asCohomologyMap_zero_aug f n⟩
  | k + 1 => asCohomologyMap f (k + 1)

@[simp, grind =]
theorem reducedASCohomologyMap_toReduced {Z' : Type v} {Z : Type u} [TopologicalSpace Z']
    [TopologicalSpace Z] (f : C(Z', Z)) (k : ℕ) (x : ASCohomology Z k) :
    reducedASCohomologyMap f k (toReducedASCohomology Z k x) =
      toReducedASCohomology Z' k (asCohomologyMap f k x) := by cases k <;> rfl

@[simp]
theorem reducedASCohomologyMap_id {Z : Type u} [TopologicalSpace Z] (k : ℕ) :
    reducedASCohomologyMap (ContinuousMap.id Z) k = AddMonoidHom.id _ := by
  ext x; obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective Z k x; simp [asCohomologyMap_id]

theorem reducedASCohomologyMap_comp {Z'' : Type*} {Z' : Type v} {Z : Type u}
    [TopologicalSpace Z''] [TopologicalSpace Z'] [TopologicalSpace Z]
    (g : C(Z', Z)) (f : C(Z'', Z')) (k : ℕ) :
    reducedASCohomologyMap (g.comp f) k =
      (reducedASCohomologyMap f k).comp (reducedASCohomologyMap g k) := by
  ext x; obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective Z k x; simp [asCohomologyMap_comp]

/-- A homeomorphism induces an additive equivalence on reduced Alexander–Spanier cohomology. -/
def _root_.Homeomorph.reducedASCohomologyEquiv {Z' : Type v} {Z : Type u} [TopologicalSpace Z']
    [TopologicalSpace Z] (e : Z' ≃ₜ Z) (k : ℕ) :
    ReducedASCohomology Z k ≃+ ReducedASCohomology Z' k where
  toFun := reducedASCohomologyMap ⟨e, e.continuous⟩ k
  invFun := reducedASCohomologyMap ⟨e.symm, e.symm.continuous⟩ k
  left_inv x := by
    have hcomp : (⟨e, e.continuous⟩ : C(Z', Z)).comp ⟨e.symm, e.symm.continuous⟩ =
        ContinuousMap.id Z := by ext z; simp
    change ((reducedASCohomologyMap ⟨e.symm, e.symm.continuous⟩ k).comp
      (reducedASCohomologyMap ⟨e, e.continuous⟩ k)) x = x
    rw [← reducedASCohomologyMap_comp, hcomp, reducedASCohomologyMap_id]; rfl
  right_inv x := by
    have hcomp : (⟨e.symm, e.symm.continuous⟩ : C(Z, Z')).comp ⟨e, e.continuous⟩ =
        ContinuousMap.id Z' := by ext z; simp
    change ((reducedASCohomologyMap ⟨e, e.continuous⟩ k).comp
      (reducedASCohomologyMap ⟨e.symm, e.symm.continuous⟩ k)) x = x
    rw [← reducedASCohomologyMap_comp, hcomp, reducedASCohomologyMap_id]; rfl
  map_add' := map_add (reducedASCohomologyMap ⟨e, e.continuous⟩ k)

@[simp, grind =]
theorem _root_.Homeomorph.reducedASCohomologyEquiv_apply {Z' : Type v} {Z : Type u}
    [TopologicalSpace Z'] [TopologicalSpace Z] (e : Z' ≃ₜ Z) (k : ℕ)
    (x : ReducedASCohomology Z k) :
    e.reducedASCohomologyEquiv k x = reducedASCohomologyMap ⟨e, e.continuous⟩ k x := rfl

@[simp, grind =]
theorem _root_.Homeomorph.reducedASCohomologyEquiv_symm_apply {Z' : Type v} {Z : Type u}
    [TopologicalSpace Z'] [TopologicalSpace Z] (e : Z' ≃ₜ Z) (k : ℕ)
    (x : ReducedASCohomology Z' k) :
    (e.reducedASCohomologyEquiv k).symm x =
      reducedASCohomologyMap ⟨e.symm, e.symm.continuous⟩ k x := rfl

/-- Retraction injectivity: if $r \circ \iota = \mathrm{id}_{Z'}$, then
`reducedASCohomologyMap r k` is injective. -/
theorem reducedASCohomologyMap_injective_of_retraction {Z' : Type v} {Z : Type u}
    [TopologicalSpace Z'] [TopologicalSpace Z] {ι : C(Z', Z)} {r : C(Z, Z')}
    (hri : r.comp ι = ContinuousMap.id Z') (k : ℕ) :
    Function.Injective (reducedASCohomologyMap r k) := by
  have hcomp : (reducedASCohomologyMap ι k).comp (reducedASCohomologyMap r k) =
      AddMonoidHom.id _ := by
    rw [← reducedASCohomologyMap_comp, hri, reducedASCohomologyMap_id]
  exact Function.LeftInverse.injective (fun x ↦ DFunLike.congr_fun hcomp x)

/-- Contravariant map $H^k_{\mathrm{AS}}(Z, A; \mathbb{Z}) \to+
H^k_{\mathrm{AS}}(Z', A'; \mathbb{Z})$ induced by a continuous pair map $F : C(Z', Z)$
satisfying $F(A') \subseteq A$. -/
def relASCohomologyMap {Z' : Type v} {Z : Type u} [TopologicalSpace Z'] [TopologicalSpace Z]
    {A' : Set Z'} {A : Set Z} (F : C(Z', Z)) (hF : F '' A' ⊆ A) (k : ℕ) :
    RelASCohomology Z A k →+ RelASCohomology Z' A' k :=
  QuotientAddGroup.map (relASCoboundarySubgroup Z A k) (relASCoboundarySubgroup Z' A' k)
    { toFun := fun c ↦
        ⟨⟨asCochainMap F k c.val.val, asCochainMap_mem_relASCochainSubgroup F hF k c.val.property⟩,
          by
          rw [mem_relASCocycleSubgroup_iff]; ext1
          change asCoboundary Z' k (asCochainMap F k c.val.val) = 0
          rw [asCoboundary_asCochainMap,
            show asCoboundary Z k c.val.val = 0 from congrArg Subtype.val c.property, map_zero]⟩
      map_zero' := by ext1; simp
      map_add' := fun a b ↦ by ext1; simp }
    (by
      cases k with
      | zero => simp [relASCoboundarySubgroup]
      | succ k =>
        rintro ⟨c, hc⟩ ⟨b, hb⟩
        rw [AddSubgroup.mem_comap, mem_relASCoboundarySubgroup_succ_iff]
        refine ⟨⟨asCochainMap F k b.val, asCochainMap_mem_relASCochainSubgroup F hF k b.property⟩,
          ?_⟩
        ext1
        change asCoboundary Z' k (asCochainMap F k b.val) = asCochainMap F (k + 1) c.val
        rw [asCoboundary_asCochainMap]
        exact congrArg (asCochainMap F (k + 1))
          (congrArg (fun u : relASCocycleSubgroup Z A (k + 1) ↦ u.val.val) hb))

@[grind =]
theorem relASCohomologyMap_mk {Z' : Type v} {Z : Type u} [TopologicalSpace Z']
    [TopologicalSpace Z] {A' : Set Z'} {A : Set Z} (F : C(Z', Z)) (hF : F '' A' ⊆ A) (k : ℕ)
    (c : relASCocycleSubgroup Z A k) :
    relASCohomologyMap F hF k (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A k) c) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup Z' A' k)
        ⟨⟨asCochainMap F k c.val.val, asCochainMap_mem_relASCochainSubgroup F hF k c.val.property⟩,
          by
          rw [mem_relASCocycleSubgroup_iff]; ext1
          change asCoboundary Z' k (asCochainMap F k c.val.val) = 0
          rw [asCoboundary_asCochainMap,
            show asCoboundary Z k c.val.val = 0 from congrArg Subtype.val c.property, map_zero]⟩ :=
              rfl

end RelativeAndFunctoriality

/-! ### 3. Closed-Pair Exact Sequence and Naturality -/

section ClosedPairLES

/-- Zero extension of a raw $k$-cochain on a subset $A \subseteq Z$ to all of $Z$. -/
noncomputable def zeroExtendRawCochain {Z : Type u} (A : Set Z) (k : ℕ)
    (ψ : (Fin (k + 1) → A) → ℤ) : (Fin (k + 1) → Z) → ℤ := by
  classical
  exact fun x ↦ if hx : ∀ i, x i ∈ A then ψ (fun i ↦ ⟨x i, hx i⟩) else 0

lemma zeroExtendRawCochain_restrict {Z : Type u} (A : Set Z) (k : ℕ)
    (ψ : (Fin (k + 1) → A) → ℤ) (x : Fin (k + 1) → A) :
    zeroExtendRawCochain A k ψ (Subtype.val ∘ x) = ψ x := by
  classical
  have hx : ∀ i, (Subtype.val ∘ x) i ∈ A := fun i ↦ (x i).property
  rw [zeroExtendRawCochain]; split_ifs; rfl

/-- Cochain restriction `asRestrict Z A k` is surjective for any subset $A \subseteq Z$. -/
theorem asRestrict_surjective {Z : Type u} [TopologicalSpace Z] (A : Set Z) (k : ℕ) :
    Function.Surjective (asRestrict Z A k) := by
  intro c
  obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup A k) c
  refine ⟨asCochainMk (zeroExtendRawCochain A k ψ), ?_⟩
  rw [asRestrict_asCochainMk]
  exact congrArg asCochainMk (by ext x; exact zeroExtendRawCochain_restrict A k ψ x)

lemma zeroExtend_locallyZero_of_isClosed {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) (k : ℕ) {ψ : (Fin (k + 1) → A) → ℤ}
    (hψ : IsLocallyZeroASCochain k ψ) :
    IsLocallyZeroASCochain k (zeroExtendRawCochain A k ψ) := by
  classical
  obtain ⟨UA, hUAo, hUAcov, hUAz⟩ := hψ
  choose W hWo hWpre using fun V (hV : V ∈ UA) ↦ isOpen_induced_iff.mp (hUAo V hV)
  refine ⟨{Aᶜ} ∪ {S | ∃ V : Set A, ∃ hV : V ∈ UA, S = W V hV}, ?_, ?_, ?_⟩
  · rintro S (rfl | ⟨V, hV, rfl⟩); exacts [hA.isOpen_compl, hWo V hV]
  · refine eq_univ_of_forall fun z ↦ ?_
    by_cases hz : z ∈ A
    · obtain ⟨V, hV, hzV⟩ := mem_sUnion.mp (hUAcov ▸ mem_univ (⟨z, hz⟩ : A))
      exact mem_sUnion.mpr ⟨W V hV, Or.inr ⟨V, hV, rfl⟩, by rw [← hWpre V hV] at hzV; exact hzV⟩
    · exact mem_sUnion.mpr ⟨Aᶜ, Or.inl rfl, hz⟩
  · rintro S (rfl | ⟨V, hV, rfl⟩) x hx
    · have hnot : ¬ ∀ i, x i ∈ A := fun hall ↦ hx ⟨0, rfl⟩ (hall 0)
      dsimp only [zeroExtendRawCochain]; split_ifs
      rfl
    · dsimp only [zeroExtendRawCochain]; split_ifs with hxA
      · exact hUAz V hV _ (by rintro _ ⟨i, rfl⟩; rw [← hWpre V hV]; exact hx ⟨i, rfl⟩)
      · rfl

/-- Zero-extension homomorphism on quotient cochains for a closed subspace $A \subseteq Z$. -/
noncomputable def asZeroExtendCochain {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) (k : ℕ) : ASCochain A k →+ ASCochain Z k :=
  QuotientAddGroup.lift (asLocallyZeroSubgroup A k)
    ((asCochainMk (Z := Z) (k := k)).comp
      { toFun := zeroExtendRawCochain A k
        map_zero' := by classical ext x; simp [zeroExtendRawCochain]
        map_add' := fun ψ₁ ψ₂ ↦ by
          classical ext x; simp only [zeroExtendRawCochain, Pi.add_apply]; split_ifs <;> rfl })
    fun _ hψ ↦ asCochainMk_eq_zero_iff.mpr (zeroExtend_locallyZero_of_isClosed hA k hψ)

@[simp]
lemma asRestrict_asZeroExtendCochain {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) (k : ℕ) (b : ASCochain A k) :
    asRestrict Z A k (asZeroExtendCochain hA k b) = b := by
  obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk'_surjective (asLocallyZeroSubgroup A k) b
  change asRestrict Z A k (asCochainMk (zeroExtendRawCochain A k ψ)) = asCochainMk ψ
  rw [asRestrict_asCochainMk]
  exact congrArg asCochainMk (by ext x; exact zeroExtendRawCochain_restrict A k ψ x)

lemma asCoboundary_asZeroExtendCochain_mem_rel {Z : Type u} [TopologicalSpace Z]
    {A : Set Z} (hA : IsClosed A) {k : ℕ} (b : asCocycleSubgroup A k) :
    asCoboundary Z k (asZeroExtendCochain hA k b.val) ∈ relASCochainSubgroup Z A (k + 1) := by
  rw [← asRestrict_eq_zero_iff_mem, asRestrict, ← asCoboundary_asCochainMap, ← asRestrict,
    asRestrict_asZeroExtendCochain]
  exact mem_asCocycleSubgroup_iff.mp b.property

/-- Cocycle-level connecting lift for a closed subspace $A \subseteq Z$. -/
noncomputable def asConnectingCocycle {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) (k : ℕ) : asCocycleSubgroup A k →+ relASCocycleSubgroup Z A (k + 1) where
  toFun b := ⟨⟨asCoboundary Z k (asZeroExtendCochain hA k b.val),
      asCoboundary_asZeroExtendCochain_mem_rel hA b⟩,
    by rw [mem_relASCocycleSubgroup_iff]; ext1; simp⟩
  map_zero' := Subtype.ext (Subtype.ext (by simp))
  map_add' a b := Subtype.ext (Subtype.ext (by simp))

/-- Connecting homomorphism $\delta^k : \widetilde{H}^k_{\mathrm{AS}}(A; \mathbb{Z}) \to+
H^{k+1}_{\mathrm{AS}}(Z, A; \mathbb{Z})$ for a closed subspace $A \subseteq Z$. -/
noncomputable def asConnectingHom {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) :
    (k : ℕ) → ReducedASCohomology A k →+ RelASCohomology Z A (k + 1)
  | 0 =>
    let base0 : asCocycleSubgroup A 0 →+ RelASCohomology Z A 1 :=
      (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A 1)).comp (asConnectingCocycle hA 0)
    let liftH0 := QuotientAddGroup.lift (asCoboundarySubgroup A 0) base0 fun b hb ↦ by
      rw [mem_asCoboundarySubgroup_zero_iff] at hb; subst hb; simp
    QuotientAddGroup.lift (asCohomologyZeroAug A).range liftH0 fun x ⟨n, hn⟩ ↦ by
      rw [AddMonoidHom.mem_ker]; subst hn
      refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_relASCoboundarySubgroup_succ_iff 0).mpr ?_)
      refine ⟨⟨asZeroExtendCochain hA 0 (asCochainMk (constRawASCochain A n)) -
          asCochainMk (constRawASCochain Z n), ?_⟩, Subtype.ext ?_⟩
      · rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain,
          asRestrict_asCochainMk, show (fun x ↦ constRawASCochain Z n (Subtype.val ∘ x)) =
            constRawASCochain (↑A) n from rfl, sub_self]
      · change asCoboundary Z 0 (asZeroExtendCochain hA 0 (asCochainMk (constRawASCochain A n)) -
            asCochainMk (constRawASCochain Z n)) =
          asCoboundary Z 0 (asZeroExtendCochain hA 0 (asCochainMk (constRawASCochain A n)))
        rw [map_sub, asCoboundary_asCochainMk, rawASCoboundary_constRawASCochain, map_zero,
          sub_zero]
  | k + 1 =>
    let baseK : asCocycleSubgroup A (k + 1) →+ RelASCohomology Z A (k + 2) :=
      (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 2))).comp
        (asConnectingCocycle hA (k + 1))
    QuotientAddGroup.lift (asCoboundarySubgroup A (k + 1)) baseK fun c hc ↦ by
      rw [mem_asCoboundarySubgroup_succ_iff] at hc; obtain ⟨d, hd⟩ := hc
      refine (QuotientAddGroup.eq_zero_iff _).mpr
        ((mem_relASCoboundarySubgroup_succ_iff (k + 1)).mpr ?_)
      refine ⟨⟨asZeroExtendCochain hA (k + 1) c.val -
          asCoboundary Z k (asZeroExtendCochain hA k d), ?_⟩, Subtype.ext ?_⟩
      · rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain,
          asRestrict, ← asCoboundary_asCochainMap, ← asRestrict,
          asRestrict_asZeroExtendCochain, hd, sub_self]
      · change asCoboundary Z (k + 1) (asZeroExtendCochain hA (k + 1) c.val -
            asCoboundary Z k (asZeroExtendCochain hA k d)) =
          asCoboundary Z (k + 1) (asZeroExtendCochain hA (k + 1) c.val)
        rw [map_sub, asCoboundary_asCoboundary, sub_zero]

private lemma asConnectingHom_apply_mk {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) (k : ℕ) (b : asCocycleSubgroup A k) :
    asConnectingHom hA k
      (toReducedASCohomology A k (QuotientAddGroup.mk' (asCoboundarySubgroup A k) b)) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 1)) (asConnectingCocycle hA k b) := by
  induction k with
  | zero => rfl
  | succ _ _ => rfl

/-- Explicit cocycle formula for `asConnectingHom` along any lift `c : ASCochain Z k` whose
restriction to `A` equals `b`. -/
theorem asConnectingHom_eq_of_restrict {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) (k : ℕ) (b : asCocycleSubgroup A k)
    (c : ASCochain Z k) (hc : asRestrict Z A k c = b.val) :
    asConnectingHom hA k
        (toReducedASCohomology A k (QuotientAddGroup.mk' (asCoboundarySubgroup A k) b)) =
      QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 1))
        ⟨⟨asCoboundary Z k c, by
          rw [← asRestrict_eq_zero_iff_mem, asRestrict, ← asCoboundary_asCochainMap, ← asRestrict,
            hc]; exact mem_asCocycleSubgroup_iff.mp b.property⟩,
         by rw [mem_relASCocycleSubgroup_iff]; ext1; simp⟩ := by
  rw [asConnectingHom_apply_mk, ← sub_eq_zero,
    ← map_sub (QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 1)))]
  refine (QuotientAddGroup.eq_zero_iff _).mpr ((mem_relASCoboundarySubgroup_succ_iff k).mpr ?_)
  refine ⟨⟨asZeroExtendCochain hA k b.val - c, ?_⟩, Subtype.ext ?_⟩
  · rw [← asRestrict_eq_zero_iff_mem, map_sub, asRestrict_asZeroExtendCochain, hc, sub_self]
  · change asCoboundary Z k (asZeroExtendCochain hA k b.val - c) =
      asCoboundary Z k (asZeroExtendCochain hA k b.val) - asCoboundary Z k c
    exact map_sub _ _ _

/-- Exactness of the closed-pair long exact sequence at $\widetilde{H}^k_{\mathrm{AS}}(A)$:
if $\widetilde{H}^k_{\mathrm{AS}}(Z) = 0$, then `asConnectingHom hA k` is injective. -/
theorem asConnectingHom_injective_of_subsingleton {Z : Type u} [TopologicalSpace Z] {A : Set Z}
    (hA : IsClosed A) (k : ℕ)
    (hZ : Subsingleton (ReducedASCohomology Z k)) :
    Function.Injective (asConnectingHom hA k) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, AddSubgroup.eq_bot_iff_forall]
  intro x hx
  obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective A k x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup A k) y
  have hδ0 : QuotientAddGroup.mk' (relASCoboundarySubgroup Z A (k + 1))
      (asConnectingCocycle hA k b) = 0 := by rwa [← asConnectingHom_apply_mk hA k b]
  obtain ⟨u, hu⟩ := (mem_relASCoboundarySubgroup_succ_iff k).mp
    ((QuotientAddGroup.eq_zero_iff _).mp hδ0)
  let z : ASCochain Z k := asZeroExtendCochain hA k b.val - u.val
  have hz_cocyc : asCoboundary Z k z = 0 := by
    have hu' : asCoboundary Z k u.val = asCoboundary Z k (asZeroExtendCochain hA k b.val) :=
      congrArg Subtype.val hu
    simp [z, hu']
  have hz_red : toReducedASCohomology Z k
      (QuotientAddGroup.mk' (asCoboundarySubgroup Z k) ⟨z, hz_cocyc⟩) = 0 :=
    Subsingleton.elim _ 0
  have hz_res : asRestrict Z A k z = b.val := by
    have hu0 : asRestrict Z A k u.val = 0 := u.property; simp [z, hu0]
  cases k with
  | zero =>
    rw [toReducedASCohomology_zero_eq_zero_iff] at hz_red; obtain ⟨n, hn⟩ := hz_red
    have hres_aug : asCohomologyMap ⟨Subtype.val, continuous_subtypeVal⟩ 0
        (QuotientAddGroup.mk' (asCoboundarySubgroup Z 0) ⟨z, hz_cocyc⟩) =
        QuotientAddGroup.mk' (asCoboundarySubgroup A 0) b := by
      rw [asCohomologyMap_mk]
      exact congrArg (QuotientAddGroup.mk' (asCoboundarySubgroup A 0)) (Subtype.ext hz_res)
    rw [← hn, asCohomologyMap_zero_aug] at hres_aug
    rw [← hres_aug]
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨n, rfl⟩
  | succ k =>
    have hcob : (⟨z, hz_cocyc⟩ : asCocycleSubgroup Z (k + 1)) ∈ asCoboundarySubgroup Z (k + 1) :=
      (QuotientAddGroup.eq_zero_iff _).mp hz_red
    rw [mem_asCoboundarySubgroup_succ_iff] at hcob; obtain ⟨w, hw⟩ := hcob
    have hw' : asCoboundary A k (asRestrict Z A k w) = b.val := by
      rw [asRestrict, asCoboundary_asCochainMap, ← asRestrict, hw, hz_res]
    exact (QuotientAddGroup.eq_zero_iff b).mpr
      ((mem_asCoboundarySubgroup_succ_iff (Z := ↑A) k).mpr ⟨asRestrict Z A k w, hw'⟩)

/-- Closed-pair cohomology vanishing: if $\widetilde{H}^k_{\mathrm{AS}}(Z) = 0$ and
$H^{k+1}_{\mathrm{AS}}(Z, B) = 0$ for a closed subspace $B \subseteq Z$, then
$\widetilde{H}^k_{\mathrm{AS}}(B) = 0$. -/
theorem subsingleton_reducedASCohomology_of_closed_pair {Z : Type u} [TopologicalSpace Z]
    {B : Set Z} (hB : IsClosed B) (k : ℕ)
    (hZ : Subsingleton (ReducedASCohomology Z k))
    (hrel : Subsingleton (RelASCohomology Z B (k + 1))) :
    Subsingleton (ReducedASCohomology B k) :=
  (asConnectingHom_injective_of_subsingleton hB k hZ).subsingleton

/-- Naturality of the connecting homomorphism `asConnectingHom` under continuous pair maps
$F : C(Z_1, Z_2)$ satisfying $F(A_1) \subseteq A_2$. -/
theorem asConnectingHom_naturality {Z₁ : Type v} {Z₂ : Type u}
    [TopologicalSpace Z₁] [TopologicalSpace Z₂] {A₁ : Set Z₁} {A₂ : Set Z₂}
    (hA₁ : IsClosed A₁) (hA₂ : IsClosed A₂)
    (F : C(Z₁, Z₂)) (hF : F '' A₁ ⊆ A₂) (k : ℕ) (x : ReducedASCohomology A₂ k) :
    relASCohomologyMap F hF (k + 1) (asConnectingHom hA₂ k x) =
      asConnectingHom hA₁ k (reducedASCohomologyMap (restrictSubsetMap F hF) k x) := by
  let fA := restrictSubsetMap F hF
  obtain ⟨y, rfl⟩ := toReducedASCohomology_surjective A₂ k x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (asCoboundarySubgroup A₂ k) y
  let c₂ : ASCochain Z₂ k := asZeroExtendCochain hA₂ k b.val
  have hc₂ : asRestrict Z₂ A₂ k c₂ = b.val := asRestrict_asZeroExtendCochain hA₂ k b.val
  rw [asConnectingHom_eq_of_restrict hA₂ k b c₂ hc₂, relASCohomologyMap_mk]
  let b₁ : asCocycleSubgroup A₁ k :=
    ⟨asCochainMap fA k b.val, by
      rw [mem_asCocycleSubgroup_iff, asCoboundary_asCochainMap,
        mem_asCocycleSubgroup_iff.mp b.property, map_zero]⟩
  have hc₁ : asRestrict Z₁ A₁ k (asCochainMap F k c₂) = b₁.val := by
    have hcomm : F.comp (⟨Subtype.val, continuous_subtypeVal⟩ : C(A₁, Z₁)) =
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(A₂, Z₂)).comp fA := rfl
    change asCochainMap ⟨Subtype.val, continuous_subtypeVal⟩ k (asCochainMap F k c₂) =
      asCochainMap fA k b.val
    rw [← AddMonoidHom.comp_apply, ← asCochainMap_comp, hcomm, asCochainMap_comp,
      AddMonoidHom.comp_apply]
    change asCochainMap fA k (asRestrict Z₂ A₂ k c₂) = asCochainMap fA k b.val; rw [hc₂]
  have hred : reducedASCohomologyMap fA k
      (toReducedASCohomology A₂ k (QuotientAddGroup.mk' (asCoboundarySubgroup A₂ k) b)) =
      toReducedASCohomology A₁ k (QuotientAddGroup.mk' (asCoboundarySubgroup A₁ k) b₁) := by
    rw [reducedASCohomologyMap_toReduced, asCohomologyMap_mk]
  rw [hred, asConnectingHom_eq_of_restrict hA₁ k b₁ (asCochainMap F k c₂) hc₁]
  exact congrArg (QuotientAddGroup.mk' (relASCoboundarySubgroup Z₁ A₁ (k + 1)))
    (Subtype.ext (Subtype.ext (asCoboundary_asCochainMap F k c₂).symm))

end ClosedPairLES

end AlgebraicTopology
