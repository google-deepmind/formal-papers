module

public import PaperLib.GroupTheory.ExteriorPower.NonabelianExterior

/-!
# Tensor and Exterior Centralizers of Normal Subgroups

This module develops the elementwise and global tensor and exterior centralizers of two normal
subgroups $H, K \trianglelefteq G$, their normality in $K$, their conjugation-equivariance
isomorphisms along $K$-conjugates in $H$, and their $(H, K)$-swap characterizations:

- **Elementwise and global centralizers** (`Subgroup.tensorCentralizerElem`,
  `Subgroup.tensorCentralizer`, `Subgroup.exteriorCentralizerElem`,
  `Subgroup.exteriorCentralizer`): for $h \in H$, the subgroups
  $C_K^\otimes(h) \le C_K^\wedge(h) \le C_K(h)$, the diagonal-subgroup characterization
  $k \in C_K^\wedge(h) \iff h \otimes k \in \nabla(H \cap K)$, the global intersections
  $C_K^\otimes(H) \le C_K^\wedge(H) \le C_K(H)$, and normality of $C_K^\otimes(H)$ and
  $C_K^\wedge(H)$ in $K$.
- **Conjugation invariance** (`Subgroup.tensorCentralizerElemConjEquiv`,
  `Subgroup.exteriorCentralizerElemConjEquiv`, `Subgroup.centralizerElemConjEquiv`): conjugation by
  $k_0 \in K$ induces group isomorphisms preserving cardinalities across $K$-orbits in $H$.
- **Swap characterizations and trivial-subgroup evaluations**
  (`Subgroup.mem_tensorCentralizer_comm_iff`, `Subgroup.mem_exteriorCentralizer_comm_iff`,
  `Subgroup.mem_centralizer_comm_iff`, `Subgroup.tensorCentralizer_bot_left`,
  `Subgroup.exteriorCentralizer_bot_left`): $h \in C_H^\otimes(K) \iff C_K^\otimes(h) = \top$,
  $h \in C_H^\wedge(K) \iff C_K^\wedge(h) = \top$, and
  $C_K^\otimes(\bot) = C_K^\wedge(\bot) = \top$.

## Main declarations

- `Subgroup.tensorCentralizerElem`, `Subgroup.mem_tensorCentralizerElem_iff`,
  `Subgroup.tensorCentralizerElem_le_centralizer`, `Subgroup.tensorCentralizer`,
  `Subgroup.tensorCentralizer_def`, `Subgroup.mem_tensorCentralizer_iff`,
  `Subgroup.tensorCentralizer_le_centralizer`, `Subgroup.instNormalTensorCentralizer`.
- `Subgroup.exteriorCentralizerElem`, `Subgroup.mem_exteriorCentralizerElem_iff`,
  `Subgroup.mem_exteriorCentralizerElem_iff_tprod_mem_nablaSubgroup`,
  `Subgroup.tensorCentralizerElem_le_exteriorCentralizerElem`,
  `Subgroup.exteriorCentralizerElem_le_centralizer`, `Subgroup.exteriorCentralizer`,
  `Subgroup.exteriorCentralizer_def`, `Subgroup.mem_exteriorCentralizer_iff`,
  `Subgroup.mem_exteriorCentralizer_iff_forall_tprod_mem_nablaSubgroup`,
  `Subgroup.tensorCentralizer_le_exteriorCentralizer`,
  `Subgroup.exteriorCentralizer_le_centralizer`, `Subgroup.instNormalExteriorCentralizer`.
- `Subgroup.tensorCentralizerElemConjEquiv`, `Subgroup.natCard_tensorCentralizerElem_conj`,
  `Subgroup.exteriorCentralizerElemConjEquiv`, `Subgroup.natCard_exteriorCentralizerElem_conj`,
  `Subgroup.centralizerElemConjEquiv`, `Subgroup.natCard_centralizer_conj`.
- `Subgroup.mem_tensorCentralizer_comm_iff`, `Subgroup.mem_exteriorCentralizer_comm_iff`,
  `Subgroup.mem_centralizer_comm_iff`, `Subgroup.tensorCentralizer_bot_left`,
  `Subgroup.exteriorCentralizer_bot_left`.

## References

* Ahmad M. A. Alghamdi, Francesco G. Russo, *Remarks on the tensor degree of finite groups*,
  arXiv:1309.5983 (2013) (source licensed under CC BY 3.0).
-/

public section

open scoped commutatorElement

namespace Subgroup

open Group

/-! ### Tensor and exterior centralizers of normal subgroups -/

section Helpers

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal]

private lemma conjActionOn_right_eq_self_of_commute {h : H} {k : K}
    (hc : Commute (h : G) (k : G)) :
    K.conjActionOn H k h = h := by
  apply Subtype.ext
  rw [coe_conjActionOn_apply, hc.symm.eq, mul_inv_cancel_right]

end Helpers

section CentralizerSubgroups

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]

private lemma commute_of_tprod_eq_one {h : H} {k : K}
    (ht : NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k = 1) :
    Commute (h : G) (k : G) := by
  rw [← mem_tensorKernel_tprod_iff H K, ht]
  exact (H.tensorKernel K).one_mem

private lemma commute_of_wedge_eq_one {h : H} {k : K}
    (hw : NonabelianExterior.wedge h k = 1) :
    Commute (h : G) (k : G) := by
  have hkappa := congrArg (NonabelianExterior.exteriorKappaHom H K) hw
  rw [NonabelianExterior.exteriorKappaHom_wedge, map_one, Subtype.ext_iff,
    OneMemClass.coe_one, commutatorElement_eq_one_iff_commute] at hkappa
  exact hkappa

/-- Elementwise tensor centralizer `C_K^\otimes(h) = {k ∈ K | h ⊗ k = 1}` as a subgroup of `K`. -/
def tensorCentralizerElem (h : H) : Subgroup K where
  carrier := {k : K | NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k = 1}
  one_mem' := NonabelianTensorProduct.tprod_one_right h
  mul_mem' {k₁ k₂} hk₁ hk₂ := by
    have hfix : K.conjActionOn H k₂ h = h :=
      conjActionOn_right_eq_self_of_commute H K (commute_of_tprod_eq_one H K hk₂)
    change NonabelianTensorProduct.tprod _ _ h (k₁ * k₂) = 1
    rw [NonabelianTensorProduct.tprod_mul_right_of_fix k₁ hfix, hk₁, hk₂, mul_one]
  inv_mem' {k} hk := by
    have hfix : K.conjActionOn H k⁻¹ h = h :=
      conjActionOn_right_eq_self_of_commute H K (commute_of_tprod_eq_one H K hk).inv_right
    change NonabelianTensorProduct.tprod _ _ h k⁻¹ = 1
    rw [NonabelianTensorProduct.tprod_inv_right, hfix, hk, inv_one]

@[simp, grind =]
theorem mem_tensorCentralizerElem_iff {h : H} {k : K} :
    k ∈ H.tensorCentralizerElem K h ↔
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k = 1 := by
  rfl

/-- `C_K^\otimes(h) ≤ C_K(h)`. -/
theorem tensorCentralizerElem_le_centralizer (h : H) :
    H.tensorCentralizerElem K h ≤ (Subgroup.centralizer {(h : G)}).subgroupOf K := fun _ hk ↦
  Subgroup.mem_centralizer_singleton_iff.mpr (commute_of_tprod_eq_one H K hk).symm.eq

/-- Tensor centralizer `C_K^\otimes(H) = ⋂ h : H, C_K^\otimes(h)` as a subgroup of `K`. -/
def tensorCentralizer : Subgroup K :=
  ⨅ h : H, H.tensorCentralizerElem K h

/-- Definitional equality for `Subgroup.tensorCentralizer`. -/
lemma tensorCentralizer_def :
    H.tensorCentralizer K = ⨅ h : H, H.tensorCentralizerElem K h := by
  rfl

@[simp, grind =]
theorem mem_tensorCentralizer_iff {k : K} :
    k ∈ H.tensorCentralizer K ↔
      ∀ h : H, NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k = 1 := by
  simp only [tensorCentralizer_def, Subgroup.mem_iInf, mem_tensorCentralizerElem_iff]

/-- `C_K^\otimes(H) ≤ C_K(H)`. -/
theorem tensorCentralizer_le_centralizer :
    H.tensorCentralizer K ≤ (Subgroup.centralizer (H : Set G)).subgroupOf K := by
  intro k hk
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
  intro g hg
  exact (commute_of_tprod_eq_one H K ((mem_tensorCentralizer_iff H K).mp hk ⟨g, hg⟩)).eq

/-- Normality of the global tensor centralizer `C_K^\otimes(H)` in `K`. -/
instance instNormalTensorCentralizer : (H.tensorCentralizer K).Normal :=
  ⟨fun k hk g ↦ (mem_tensorCentralizer_iff H K).mpr fun h ↦ by
    have hprev := (mem_tensorCentralizer_iff H K).mp hk ((K.conjActionOn H g)⁻¹ h)
    have hact := congrArg (NonabelianTensorProduct.actionRight (H.conjActionOn K)
      (K.conjActionOn H) g) hprev
    rw [NonabelianTensorProduct.actionRight_tprod, map_one, MulAut.apply_inv_self] at hact
    exact hact⟩

/-- Elementwise exterior centralizer `C_K^\wedge(h) = {k ∈ K | h ∧ k = 1}` as a subgroup of `K`.
-/
def exteriorCentralizerElem (h : H) : Subgroup K where
  carrier := {k : K | NonabelianExterior.wedge h k = 1}
  one_mem' := NonabelianExterior.wedge_one_right h
  mul_mem' {k₁ k₂} hk₁ hk₂ := by
    have hfix : K.conjActionOn H k₂ h = h :=
      conjActionOn_right_eq_self_of_commute H K (commute_of_wedge_eq_one H K hk₂)
    change NonabelianExterior.wedge h (k₁ * k₂) = 1
    rw [NonabelianExterior.wedge_mul_right_of_fix k₁ hfix, hk₁, hk₂, mul_one]
  inv_mem' {k} hk := by
    have hfix : K.conjActionOn H k⁻¹ h = h :=
      conjActionOn_right_eq_self_of_commute H K (commute_of_wedge_eq_one H K hk).inv_right
    change NonabelianExterior.wedge h k⁻¹ = 1
    rw [NonabelianExterior.wedge_inv_right, hfix, hk, inv_one]

@[simp, grind =]
theorem mem_exteriorCentralizerElem_iff {h : H} {k : K} :
    k ∈ H.exteriorCentralizerElem K h ↔ NonabelianExterior.wedge h k = 1 := by
  rfl

/-- Diagonal-subgroup characterization: `k ∈ C_K^\wedge(h)` iff `h ⊗ k ∈ ∇(H ∩ K)`. -/
theorem mem_exteriorCentralizerElem_iff_tprod_mem_nablaSubgroup {h : H} {k : K} :
    k ∈ H.exteriorCentralizerElem K h ↔
      NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k ∈
        H.nablaSubgroup K := by
  have hker : (NonabelianExterior.mkHom H K).ker = H.nablaSubgroup K :=
    QuotientGroup.ker_mk' (H.nablaSubgroup K)
  rw [mem_exteriorCentralizerElem_iff, ← NonabelianExterior.mkHom_tprod, ← MonoidHom.mem_ker, hker]

/-- `C_K^\otimes(h) ≤ C_K^\wedge(h)`. -/
theorem tensorCentralizerElem_le_exteriorCentralizerElem (h : H) :
    H.tensorCentralizerElem K h ≤ H.exteriorCentralizerElem K h := fun k hk ↦ by
  rw [mem_exteriorCentralizerElem_iff, ← NonabelianExterior.mkHom_tprod,
    (mem_tensorCentralizerElem_iff H K).mp hk, map_one]

/-- `C_K^\wedge(h) ≤ C_K(h)`. -/
theorem exteriorCentralizerElem_le_centralizer (h : H) :
    H.exteriorCentralizerElem K h ≤ (Subgroup.centralizer {(h : G)}).subgroupOf K := fun _ hk ↦
  Subgroup.mem_centralizer_singleton_iff.mpr (commute_of_wedge_eq_one H K hk).symm.eq

/-- Exterior centralizer `C_K^\wedge(H) = ⋂ h : H, C_K^\wedge(h)` as a subgroup of `K`. -/
def exteriorCentralizer : Subgroup K :=
  ⨅ h : H, H.exteriorCentralizerElem K h

/-- Definitional equality for `Subgroup.exteriorCentralizer`. -/
lemma exteriorCentralizer_def :
    H.exteriorCentralizer K = ⨅ h : H, H.exteriorCentralizerElem K h := by
  rfl

@[simp, grind =]
theorem mem_exteriorCentralizer_iff {k : K} :
    k ∈ H.exteriorCentralizer K ↔ ∀ h : H, NonabelianExterior.wedge h k = 1 := by
  simp only [exteriorCentralizer_def, Subgroup.mem_iInf, mem_exteriorCentralizerElem_iff]

/-- Diagonal-subgroup characterization of `C_K^\wedge(H)`: `k ∈ C_K^\wedge(H)` iff
`h ⊗ k ∈ ∇(H ∩ K)` for every `h : H`. -/
theorem mem_exteriorCentralizer_iff_forall_tprod_mem_nablaSubgroup {k : K} :
    k ∈ H.exteriorCentralizer K ↔
      ∀ h : H,
        NonabelianTensorProduct.tprod (H.conjActionOn K) (K.conjActionOn H) h k ∈
          H.nablaSubgroup K := by
  simp only [exteriorCentralizer_def, Subgroup.mem_iInf,
    mem_exteriorCentralizerElem_iff_tprod_mem_nablaSubgroup]

/-- `C_K^\otimes(H) ≤ C_K^\wedge(H)`. -/
theorem tensorCentralizer_le_exteriorCentralizer :
    H.tensorCentralizer K ≤ H.exteriorCentralizer K :=
  iInf_mono fun h ↦ tensorCentralizerElem_le_exteriorCentralizerElem H K h

/-- `C_K^\wedge(H) ≤ C_K(H)`. -/
theorem exteriorCentralizer_le_centralizer :
    H.exteriorCentralizer K ≤ (Subgroup.centralizer (H : Set G)).subgroupOf K := by
  intro k hk
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff]
  intro g hg
  exact (commute_of_wedge_eq_one H K ((mem_exteriorCentralizer_iff H K).mp hk ⟨g, hg⟩)).eq

/-- Normality of the global exterior centralizer `C_K^\wedge(H)` in `K`. -/
instance instNormalExteriorCentralizer : (H.exteriorCentralizer K).Normal :=
  ⟨fun k hk g ↦ (mem_exteriorCentralizer_iff H K).mpr fun h ↦ by
    have hprev := (mem_exteriorCentralizer_iff H K).mp hk ((K.conjActionOn H g)⁻¹ h)
    have hact := congrArg (NonabelianExterior.actionRight H K g) hprev
    rw [NonabelianExterior.actionRight_wedge, map_one, MulAut.apply_inv_self] at hact
    exact hact⟩

/-- Conjugation by `k₀ : K` induces a group isomorphism `C_K^\otimes(h) ≃* C_K^\otimes(k₀ h k₀⁻¹)`.
-/
def tensorCentralizerElemConjEquiv (h : H) (k₀ : K) :
    H.tensorCentralizerElem K h ≃* H.tensorCentralizerElem K (K.conjActionOn H k₀ h) where
  toFun k := ⟨k₀ * k.val * k₀⁻¹, by
    rw [mem_tensorCentralizerElem_iff, ← NonabelianTensorProduct.actionRight_tprod,
      (mem_tensorCentralizerElem_iff H K).mp k.property, map_one]⟩
  invFun k := ⟨k₀⁻¹ * k.val * k₀, by
    rw [mem_tensorCentralizerElem_iff]
    have hk' := (mem_tensorCentralizerElem_iff H K).mp k.property
    have hact := congrArg (NonabelianTensorProduct.actionRight (H.conjActionOn K)
      (K.conjActionOn H) k₀⁻¹) hk'
    rw [NonabelianTensorProduct.actionRight_tprod, map_one, ← MulAut.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, MulAut.one_apply] at hact
    simpa only [inv_inv] using hact⟩
  left_inv k := Subtype.ext (by group)
  right_inv k := Subtype.ext (by group)
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    group

@[simp, grind =]
theorem tensorCentralizerElemConjEquiv_apply (h : H) (k₀ : K) (k : H.tensorCentralizerElem K h) :
    (H.tensorCentralizerElemConjEquiv K h k₀ k : K) = k₀ * (k : K) * k₀⁻¹ := by
  rfl

@[simp, grind =]
theorem tensorCentralizerElemConjEquiv_symm_apply (h : H) (k₀ : K)
    (k : H.tensorCentralizerElem K (K.conjActionOn H k₀ h)) :
    ((H.tensorCentralizerElemConjEquiv K h k₀).symm k : K) = k₀⁻¹ * (k : K) * k₀ := by
  rfl

/-- Conjugation by `k₀ : K` preserves `Nat.card ↥(H.tensorCentralizerElem K h)`. -/
theorem natCard_tensorCentralizerElem_conj (h : H) (k₀ : K) :
    Nat.card ↥(H.tensorCentralizerElem K (K.conjActionOn H k₀ h)) =
      Nat.card ↥(H.tensorCentralizerElem K h) :=
  Nat.card_congr (tensorCentralizerElemConjEquiv H K h k₀).symm.toEquiv

/-- Conjugation by `k₀ : K` induces a group isomorphism `C_K^\wedge(h) ≃* C_K^\wedge(k₀ h k₀⁻¹)`.
-/
def exteriorCentralizerElemConjEquiv (h : H) (k₀ : K) :
    H.exteriorCentralizerElem K h ≃*
      H.exteriorCentralizerElem K (K.conjActionOn H k₀ h) where
  toFun k := ⟨k₀ * k.val * k₀⁻¹, by
    rw [mem_exteriorCentralizerElem_iff, ← NonabelianExterior.actionRight_wedge,
      (mem_exteriorCentralizerElem_iff H K).mp k.property, map_one]⟩
  invFun k := ⟨k₀⁻¹ * k.val * k₀, by
    rw [mem_exteriorCentralizerElem_iff]
    have hk' := (mem_exteriorCentralizerElem_iff H K).mp k.property
    have hact := congrArg (NonabelianExterior.actionRight H K k₀⁻¹) hk'
    rw [NonabelianExterior.actionRight_wedge, map_one, ← MulAut.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, MulAut.one_apply] at hact
    simpa only [inv_inv] using hact⟩
  left_inv k := Subtype.ext (by group)
  right_inv k := Subtype.ext (by group)
  map_mul' a b := by
    apply Subtype.ext
    apply Subtype.ext
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    group

@[simp, grind =]
theorem exteriorCentralizerElemConjEquiv_apply (h : H) (k₀ : K)
    (k : H.exteriorCentralizerElem K h) :
    (H.exteriorCentralizerElemConjEquiv K h k₀ k : K) = k₀ * (k : K) * k₀⁻¹ := by
  rfl

@[simp, grind =]
theorem exteriorCentralizerElemConjEquiv_symm_apply (h : H) (k₀ : K)
    (k : H.exteriorCentralizerElem K (K.conjActionOn H k₀ h)) :
    ((H.exteriorCentralizerElemConjEquiv K h k₀).symm k : K) = k₀⁻¹ * (k : K) * k₀ := by
  rfl

/-- Conjugation by `k₀ : K` preserves `Nat.card ↥(H.exteriorCentralizerElem K h)`. -/
theorem natCard_exteriorCentralizerElem_conj (h : H) (k₀ : K) :
    Nat.card ↥(H.exteriorCentralizerElem K (K.conjActionOn H k₀ h)) =
      Nat.card ↥(H.exteriorCentralizerElem K h) :=
  Nat.card_congr (exteriorCentralizerElemConjEquiv H K h k₀).symm.toEquiv

end CentralizerSubgroups

section AmbientCentralizerConjugation

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal]

/-- Conjugation by `k₀ : K` induces a group isomorphism `C_K(h) ≃* C_K(k₀ h k₀⁻¹)`. -/
def centralizerElemConjEquiv (h : H) (k₀ : K) :
    ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) ≃*
      ↥((Subgroup.centralizer {((K.conjActionOn H k₀ h : H) : G)}).subgroupOf K) where
  toFun k := ⟨k₀ * k.val * k₀⁻¹, by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
      coe_conjActionOn_apply, Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv]
    have hc : (k.val : G) * (h : G) = (h : G) * (k.val : G) :=
      Subgroup.mem_centralizer_singleton_iff.mp k.property
    calc (k₀ : G) * (k.val : G) * (k₀ : G)⁻¹ * ((k₀ : G) * (h : G) * (k₀ : G)⁻¹)
        = (k₀ : G) * ((k.val : G) * (h : G)) * (k₀ : G)⁻¹ := by group
      _ = (k₀ : G) * ((h : G) * (k.val : G)) * (k₀ : G)⁻¹ := by rw [hc]
      _ = (k₀ : G) * (h : G) * (k₀ : G)⁻¹ * ((k₀ : G) * (k.val : G) * (k₀ : G)⁻¹) := by group⟩
  invFun k := ⟨k₀⁻¹ * k.val * k₀, by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]
    have hk2 := k.property
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff,
      coe_conjActionOn_apply] at hk2
    have hc' := congrArg (fun x ↦ (k₀ : G)⁻¹ * x * (k₀ : G)) hk2
    simp only [Subgroup.coe_mul, InvMemClass.coe_inv] at hc' ⊢
    calc ((k₀ : G)⁻¹ * (k.val : G) * (k₀ : G)) * (h : G)
        = (k₀ : G)⁻¹ * ((k.val : G) * ((k₀ : G) * (h : G) * (k₀ : G)⁻¹)) * (k₀ : G) := by group
      _ = (k₀ : G)⁻¹ * (((k₀ : G) * (h : G) * (k₀ : G)⁻¹) * (k.val : G)) * (k₀ : G) := hc'
      _ = (h : G) * ((k₀ : G)⁻¹ * (k.val : G) * (k₀ : G)) := by group⟩
  left_inv k :=
    Subtype.ext (Subtype.ext (by simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group))
  right_inv k :=
    Subtype.ext (Subtype.ext (by simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group))
  map_mul' a b :=
    Subtype.ext (Subtype.ext (by simp only [Subgroup.coe_mul, InvMemClass.coe_inv]; group))

@[simp, grind =]
theorem centralizerElemConjEquiv_apply (h : H) (k₀ : K)
    (k : ↥((Subgroup.centralizer {(h : G)}).subgroupOf K)) :
    (H.centralizerElemConjEquiv K h k₀ k : K) = k₀ * (k : K) * k₀⁻¹ := by
  rfl

@[simp, grind =]
theorem centralizerElemConjEquiv_symm_apply (h : H) (k₀ : K)
    (k : ↥((Subgroup.centralizer {((K.conjActionOn H k₀ h : H) : G)}).subgroupOf K)) :
    ((H.centralizerElemConjEquiv K h k₀).symm k : K) = k₀⁻¹ * (k : K) * k₀ := by
  rfl

/-- Conjugation by `k₀ : K` preserves `Nat.card ↥((Subgroup.centralizer {(h : G)}).subgroupOf K)`.
-/
theorem natCard_centralizer_conj (h : H) (k₀ : K) :
    Nat.card ↥((Subgroup.centralizer {((K.conjActionOn H k₀ h : H) : G)}).subgroupOf K) =
      Nat.card ↥((Subgroup.centralizer {(h : G)}).subgroupOf K) :=
  Nat.card_congr (centralizerElemConjEquiv H K h k₀).symm.toEquiv

end AmbientCentralizerConjugation

section CentralizerSymmetry

variable {G : Type*} [Group G] (H K : Subgroup G) [H.Normal] [K.Normal]

/-- Symmetry characterization `h ∈ C_H^\otimes(K) ↔ C_K^\otimes(h) = ⊤`. -/
theorem mem_tensorCentralizer_comm_iff {h : H} :
    h ∈ K.tensorCentralizer H ↔ H.tensorCentralizerElem K h = ⊤ := by
  rw [mem_tensorCentralizer_iff, Subgroup.eq_top_iff']
  exact ⟨fun hk k ↦ (tprod_eq_one_iff_swap H K).mpr (hk k),
    fun hk k ↦ (tprod_eq_one_iff_swap H K).mp (hk k)⟩

/-- Symmetry characterization `h ∈ C_H^\wedge(K) ↔ C_K^\wedge(h) = ⊤`. -/
theorem mem_exteriorCentralizer_comm_iff {h : H} :
    h ∈ K.exteriorCentralizer H ↔ H.exteriorCentralizerElem K h = ⊤ := by
  rw [mem_exteriorCentralizer_iff, Subgroup.eq_top_iff']
  exact ⟨fun hk k ↦ (wedge_eq_one_iff_swap H K).mpr (hk k),
    fun hk k ↦ (wedge_eq_one_iff_swap H K).mp (hk k)⟩

@[simp]
theorem tensorCentralizer_bot_left (K : Subgroup G) [K.Normal] :
    (⊥ : Subgroup G).tensorCentralizer K = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro k
  rw [mem_tensorCentralizer_iff]
  intro h
  have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.property)
  rw [hh, NonabelianTensorProduct.tprod_one_left]

@[simp]
theorem exteriorCentralizer_bot_left (K : Subgroup G) [K.Normal] :
    (⊥ : Subgroup G).exteriorCentralizer K = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro k
  rw [mem_exteriorCentralizer_iff]
  intro h
  have hh : h = 1 := Subtype.ext (Subgroup.mem_bot.mp h.property)
  rw [hh, NonabelianExterior.wedge_one_left]

end CentralizerSymmetry

section AmbientCentralizerSymmetry

variable {G : Type*} [Group G] (H K : Subgroup G)

/-- Symmetry characterization `h ∈ C_H(K) ↔ C_K(h) = ⊤`. -/
theorem mem_centralizer_comm_iff {h : H} :
    h ∈ (Subgroup.centralizer (K : Set G)).subgroupOf H ↔
      (Subgroup.centralizer {(h : G)}).subgroupOf K = ⊤ := by
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_iff, Subgroup.eq_top_iff']
  refine ⟨fun hk k ↦ ?_, fun hk k hkK ↦ ?_⟩
  · rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff]; exact hk k.val k.property
  · have h' := hk ⟨k, hkK⟩
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_centralizer_singleton_iff] at h'; exact h'

end AmbientCentralizerSymmetry

end Subgroup
