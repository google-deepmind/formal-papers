module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.Convex.Intrinsic

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Fitzpatrick Functions, Rectangularity, Paramonotonicity, Cyclic Monotonicity, and Brezis–Haraux

Fitzpatrick functions, rectangular ($3^*$-monotone), paramonotone, $k$-cyclically monotone, and
cyclically monotone operators `A : H → Set H` on real inner product and Hilbert spaces, together
with nearly equal sets (`IsTopNearlyEqual`, `IsNearlyEqual`) and an unconditional
infinite-dimensional proof of the Pennanen / Brezis–Haraux range theorem.

## Main declarations

- **Fitzpatrick**: `fitzpatrick`, `fitzpatrick_le_iff`, `le_fitzpatrick`, `fitzpatrick_opInv`,
  `fitzpatrick_opSmul_smul`, `IsMaximalMonotone.inner_le_fitzpatrick`,
  `IsMaximalMonotone.fitzpatrick_eq_inner_iff`, `convex_epigraph_fitzpatrick`,
  `lowerSemicontinuous_fitzpatrick`, `fitzpatrick_subdifferential_le`,
  `IsMaximalMonotone.fitzpatrick_opSmul_eq_iSup_resolvent`, `fitzpatrick_pairing_sum_smul_le`.
- **Rectangularity & paramonotonicity**: `IsRectangular`, `isRectangular_iff_fitzpatrick_ne_top`,
  `isRectangular_of_isCocoercive`, `isRectangular_subdifferential`, `IsParamonotone`,
  `isParamonotone_subdifferential`, `HasParamonotoneResolvent`,
  `IsMaximalMonotone.isParamonotone_iff_hasParamonotoneResolvent_resolvent`,
  `hasParamonotoneResolvent_sum_smul`, `hasParamonotoneResolvent_sum_smul_of_injective`.
- **Cyclic monotonicity**: `cyclicNext`, `IsKCyclicallyMonotone`, `isKCyclicallyMonotone_two_iff`,
  `IsKCyclicallyMonotone.anti`, `IsKCyclicallyMonotone.isRectangular`,
  `isKCyclicallyMonotone_iff_setResolvent`, `sum_inner_cyclic_nonneg_of_sum_smul`,
  `IsCyclicallyMonotone`, `isCyclicallyMonotone_subdifferential`.
- **Pennanen / Brezis–Haraux**: `closedRelInterior`, `IsTopNearlyEqual`, `IsNearlyEqual`,
  `IsNearlyEqual.isTopNearlyEqual`, `closure_operatorRange_opSum_eq`,
  `closedRelInterior_sum_subset_operatorRange_opSum`, `isNearlyEqual_operatorRange_opSum`,
  `isTopNearlyEqual_operatorRange_opSum`, `intrinsicInterior_operatorRange_opSum_eq`.
- **Witnesses**: `rot90Fun`, `isMaximalMonotone_ofFun_rot90Fun`,
  `not_isRectangular_ofFun_rot90Fun`, `not_isParamonotone_ofFun_rot90Fun`,
  `fitzpatrick_rot90Fun_eq_top`, `exists_nontrivial_fitzpatrick_witness`,
  `exists_isMaximalMonotone_not_rectangular_paramonotone_cyclic`,
  `isNearlyEqual_ball_closedBall`, `not_isNearlyEqual_singleton_univ`.
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace MonotoneOperator

/-! ### Fitzpatrick Function -/

section Fitzpatrick
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Fitzpatrick function** $F_A(x, u) = \sup_{(y, v) \in \mathrm{gra}(A)}
(\langle x, v \rangle + \langle y, u \rangle - \langle y, v \rangle)$. -/
noncomputable def fitzpatrick (A : H → Set H) (x u : H) : EReal :=
  ⨆ (p : H × H) (_ : p ∈ graph A), ((⟪x, p.2⟫_ℝ + ⟪p.1, u⟫_ℝ - ⟪p.1, p.2⟫_ℝ : ℝ) : EReal)
theorem fitzpatrick_def (A : H → Set H) (x u : H) :
    fitzpatrick A x u = ⨆ (p : H × H) (_ : p ∈ graph A),
      ((⟪x, p.2⟫_ℝ + ⟪p.1, u⟫_ℝ - ⟪p.1, p.2⟫_ℝ : ℝ) : EReal) := rfl
theorem fitzpatrick_apply (A : H → Set H) (x u : H) :
    fitzpatrick A x u = ⨆ (y : H) (v : H) (_ : v ∈ A y),
      ((⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal) := by
  simp only [fitzpatrick_def, mem_graph_iff]; exact iSup_prod
theorem fitzpatrick_le_iff {A : H → Set H} {x u : H} {a : EReal} :
    fitzpatrick A x u ≤ a ↔
      ∀ ⦃y v : H⦄, v ∈ A y → ((⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal) ≤ a := by
  simp only [fitzpatrick_apply, iSup_le_iff]
/-- Every graph pair `(y, v) ∈ gra(A)` gives a lower bound on `fitzpatrick A x u`. -/
theorem le_fitzpatrick {A : H → Set H} {x u y v : H} (hv : v ∈ A y) :
    ((⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal) ≤ fitzpatrick A x u :=
  fitzpatrick_le_iff.mp le_rfl hv

private lemma inner_fitzpatrick_identity (x u y v : H) :
    ⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ = ⟪x, u⟫_ℝ - ⟪x - y, u - v⟫_ℝ := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring

/-- Equivalent form $F_A(x, u) = \sup_{(y, v) \in \mathrm{gra}(A)}
(\langle x, u \rangle - \langle x - y, u - v \rangle)$. -/
theorem fitzpatrick_eq_iSup_sub_inner (A : H → Set H) (x u : H) :
    fitzpatrick A x u = ⨆ (p : H × H) (_ : p ∈ graph A),
      ((⟪x, u⟫_ℝ - ⟪x - p.1, u - p.2⟫_ℝ : ℝ) : EReal) := by
  simp only [fitzpatrick_def, inner_fitzpatrick_identity]
/-- The Fitzpatrick function is monotone with respect to pointwise graph inclusion. -/
theorem fitzpatrick_mono {A B : H → Set H} (hAB : ∀ y, A y ⊆ B y) (x u : H) :
    fitzpatrick A x u ≤ fitzpatrick B x u :=
  fitzpatrick_le_iff.mpr fun y _ hv ↦ le_fitzpatrick (hAB y hv)
theorem fitzpatrick_eq_bot_iff {A : H → Set H} {x u : H} :
    fitzpatrick A x u = ⊥ ↔ graph A = ∅ := by
  rw [← le_bot_iff, fitzpatrick_le_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h p hp ↦ EReal.coe_ne_bot _ (le_bot_iff.mp (h hp)),
    fun h y v hv ↦ absurd hv (h (y, v))⟩
/-- Whenever $\mathrm{gra}(A)$ is nonempty, $F_A(x, u) \neq \bot$. -/
theorem fitzpatrick_ne_bot {A : H → Set H} (hA : (graph A).Nonempty) (x u : H) :
    fitzpatrick A x u ≠ ⊥ := by rw [ne_eq, fitzpatrick_eq_bot_iff]; exact hA.ne_empty
@[simp] theorem fitzpatrick_empty (x u : H) :
    fitzpatrick (fun _ : H ↦ (∅ : Set H)) x u = ⊥ :=
  fitzpatrick_eq_bot_iff.mpr (by ext p; simp)
/-- Inversion symmetry: $F_{A^{-1}}(u, x) = F_A(x, u)$. -/
@[simp, grind =] theorem fitzpatrick_opInv (A : H → Set H) (u x : H) :
    fitzpatrick (opInv A) u x = fitzpatrick A x u :=
  le_antisymm
    (fitzpatrick_le_iff.mpr fun v y hy ↦ by
      simpa only [real_inner_comm x v, real_inner_comm y u, real_inner_comm y v, add_comm] using
        le_fitzpatrick (A := A) (x := x) (u := u) (y := y) (v := v) hy)
    (fitzpatrick_le_iff.mpr fun y v hv ↦ by
      simpa only [real_inner_comm u y, real_inner_comm v x, real_inner_comm v y, add_comm] using
        le_fitzpatrick (A := opInv A) (x := u) (u := x) (y := v) (v := y) hv)

private lemma ereal_coe_mul_le_iff {c : ℝ} (hc : 0 < c) {a b : EReal} :
    (c : EReal) * a ≤ b ↔ a ≤ ((c⁻¹ : ℝ) : EReal) * b := by
  have hci : 0 < c⁻¹ := inv_pos.mpr hc
  cases a using EReal.rec <;> cases b using EReal.rec
  all_goals first
    | (simp only [← EReal.coe_mul, EReal.coe_le_coe_iff]; rw [inv_mul_eq_div, le_div_iff₀' hc])
    | simp [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos hci,
        EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hci, ← EReal.coe_mul]

/-- Positive scaling: for $c > 0$, $F_{c A}(x, c u) = c \cdot F_A(x, u)$. -/
theorem fitzpatrick_opSmul_smul {c : ℝ} (hc : 0 < c) (A : H → Set H) (x u : H) :
    fitzpatrick (opSmul c A) x (c • u) = (c : EReal) * fitzpatrick A x u := by
  have hle (a : EReal) :
      fitzpatrick (opSmul c A) x (c • u) ≤ a ↔ (c : EReal) * fitzpatrick A x u ≤ a := by
    rw [fitzpatrick_le_iff, ereal_coe_mul_le_iff hc, fitzpatrick_le_iff]
    have hrew (y w : H) : ⟪x, c • w⟫_ℝ + ⟪y, c • u⟫_ℝ - ⟪y, c • w⟫_ℝ =
        c * (⟪x, w⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, w⟫_ℝ) := by
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]; ring
    exact ⟨fun h y w hw ↦ (ereal_coe_mul_le_iff hc).mp (by
        have hcw := h (y := y) (v := c • w) ⟨w, hw, rfl⟩; rwa [hrew, EReal.coe_mul] at hcw),
      fun h y v hv ↦ by
        rcases mem_opSmul_iff.mp hv with ⟨w, hw, rfl⟩
        rw [hrew, EReal.coe_mul]; exact (ereal_coe_mul_le_iff hc).mpr (h hw)⟩
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)
/-- Positive scaling: for $c > 0$, $F_{c A}(x, u) = c \cdot F_A(x, c^{-1} u)$. -/
theorem fitzpatrick_opSmul {c : ℝ} (hc : 0 < c) (A : H → Set H) (x u : H) :
    fitzpatrick (opSmul c A) x u = (c : EReal) * fitzpatrick A x (c⁻¹ • u) := by
  simpa [smul_inv_smul₀ hc.ne'] using fitzpatrick_opSmul_smul hc A x (c⁻¹ • u)
/-- $F_A(x, u) \le \langle x, u \rangle$ iff $(x, u)$ is monotonically related to
$\mathrm{gra}(A)$. -/
theorem fitzpatrick_le_inner_iff {A : H → Set H} {x u : H} :
    fitzpatrick A x u ≤ (⟪x, u⟫_ℝ : EReal) ↔ ∀ ⦃y v : H⦄, v ∈ A y → 0 ≤ ⟪x - y, u - v⟫_ℝ := by
  rw [fitzpatrick_le_iff]
  exact ⟨fun h y v hv ↦ by
      have hle := EReal.coe_le_coe_iff.mp (h hv); rw [inner_fitzpatrick_identity] at hle; linarith,
    fun h y v hv ↦ EReal.coe_le_coe_iff.mpr (by rw [inner_fitzpatrick_identity]; linarith [h hv])⟩
/-- For a monotone operator $A$, $F_A(x, u) = \langle x, u \rangle$ whenever $u \in A(x)$. -/
theorem IsSetMonotone.fitzpatrick_eq_inner_of_mem {A : H → Set H} (hA : IsSetMonotone A)
    {x u : H} (hu : u ∈ A x) : fitzpatrick A x u = (⟪x, u⟫_ℝ : EReal) :=
  le_antisymm (fitzpatrick_le_inner_iff.mpr fun _ _ hv ↦ hA hu hv)
    (by simpa only [add_sub_cancel_right] using le_fitzpatrick (A := A) (x := x) (u := u) hu)
/-- **Fitzpatrick inequality**: for maximally monotone $A$,
$\langle x, u \rangle \le F_A(x, u)$. -/
theorem IsMaximalMonotone.inner_le_fitzpatrick {A : H → Set H} (hA : IsMaximalMonotone A)
    (x u : H) : (⟪x, u⟫_ℝ : EReal) ≤ fitzpatrick A x u := by
  by_contra hlt
  exact hlt (le_of_eq (hA.isSetMonotone.fitzpatrick_eq_inner_of_mem
    (hA.mem_of_monotone (MonotoneOperator.fitzpatrick_le_inner_iff.mp (le_of_not_ge hlt)))).symm)
/-- For maximally monotone $A$, $F_A(x, u) \le \langle x, u \rangle$ iff $u \in A(x)$. -/
theorem IsMaximalMonotone.fitzpatrick_le_inner_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {x u : H} : fitzpatrick A x u ≤ (⟪x, u⟫_ℝ : EReal) ↔ u ∈ A x :=
  ⟨fun h ↦ hA.mem_of_monotone (MonotoneOperator.fitzpatrick_le_inner_iff.mp h),
    fun hu ↦ le_of_eq (hA.isSetMonotone.fitzpatrick_eq_inner_of_mem hu)⟩
/-- **Fitzpatrick graph characterization**: for maximally monotone $A$,
$F_A(x, u) = \langle x, u \rangle$ iff $u \in A(x)$. -/
theorem IsMaximalMonotone.fitzpatrick_eq_inner_iff {A : H → Set H} (hA : IsMaximalMonotone A)
    {x u : H} : fitzpatrick A x u = (⟪x, u⟫_ℝ : EReal) ↔ u ∈ A x :=
  ⟨fun h ↦ (IsMaximalMonotone.fitzpatrick_le_inner_iff hA).mp h.le,
    fun hu ↦ hA.isSetMonotone.fitzpatrick_eq_inner_of_mem hu⟩

/-- The real epigraph of $F_A$ is convex in $(H \times H) \times \mathbb{R}$. -/
theorem convex_epigraph_fitzpatrick (A : H → Set H) :
    Convex ℝ {q : (H × H) × ℝ | fitzpatrick A q.1.1 q.1.2 ≤ q.2} := by
  rintro ⟨⟨x₁, u₁⟩, r₁⟩ h₁ ⟨⟨x₂, u₂⟩, r₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
  refine fitzpatrick_le_iff.mpr fun y v hv ↦ EReal.coe_le_coe_iff.mpr ?_
  have hr₁ := mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp ((le_fitzpatrick hv).trans h₁)) ha
  have hr₂ := mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.mp ((le_fitzpatrick hv).trans h₂)) hb
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hyv : (a + b) * ⟪y, v⟫_ℝ = ⟪y, v⟫_ℝ := by rw [hab, one_mul]
  linarith

/-- The Fitzpatrick function $F_A : H \times H \to \overline{\mathbb{R}}$ is lower
semicontinuous. -/
theorem lowerSemicontinuous_fitzpatrick (A : H → Set H) :
    LowerSemicontinuous (fun p : H × H ↦ fitzpatrick A p.1 p.2) := by
  let g : graph A → H × H → EReal := fun q p ↦
    ((⟪p.1, q.val.2⟫_ℝ + ⟪q.val.1, p.2⟫_ℝ - ⟪q.val.1, q.val.2⟫_ℝ : ℝ) : EReal)
  have heq : (fun p : H × H ↦ fitzpatrick A p.1 p.2) = fun p ↦ ⨆ q : graph A, g q p := by
    funext p
    exact le_antisymm
      (fitzpatrick_le_iff.mpr fun y v hv ↦ le_iSup (fun q : graph A ↦ g q p) ⟨(y, v), hv⟩)
      (iSup_le fun q ↦ le_fitzpatrick q.property)
  rw [heq]
  exact lowerSemicontinuous_iSup fun q ↦
    (EReal.continuous_coe_iff.mpr <|
      ((continuous_fst.inner continuous_const).add
        (continuous_const.inner continuous_snd)).sub continuous_const).lowerSemicontinuous

/-- For any extended-real function $f : H \to \overline{\mathbb{R}}$,
$F_{\partial f}(x, u) \le f(x) + f^*(u)$ unconditionally. -/
theorem fitzpatrick_subdifferential_le (f : H → EReal) (x u : H) :
    fitzpatrick (TauCeti.subdifferential (innerₗ H) f) x u ≤
      f x + TauCeti.fenchelConjugate (innerₗ H) f u := by
  refine fitzpatrick_le_iff.mpr fun y v hv ↦ ?_
  set r : ℝ := (f y).toReal
  have hfy : f y = (r : EReal) := (EReal.coe_toReal
    (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv)
    (TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hv)).symm
  have h1 : ((r + ⟪x - y, v⟫_ℝ : ℝ) : EReal) ≤ f x := by
    have h := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hv x
    rw [hfy] at h; simpa [inner_sub_left, real_inner_comm] using h
  have h2 : ((⟪y, u⟫_ℝ - r : ℝ) : EReal) ≤ TauCeti.fenchelConjugate (innerₗ H) f u := by
    have hc := TauCeti.sub_le_fenchelConjugate (innerₗ H) f y u
    rw [hfy] at hc; simpa [← EReal.coe_sub] using hc
  have hsum := add_le_add h1 h2; rw [← EReal.coe_add] at hsum
  have halg : r + ⟪x - y, v⟫_ℝ + (⟪y, u⟫_ℝ - r) = ⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ := by
    rw [inner_sub_left]; ring
  rwa [halg] at hsum

/-- **Minty parametrization of the Fitzpatrick function**: for maximally monotone $A$ on a real
Hilbert space and $\gamma > 0$,
$F_{\gamma A}(x, u) = \sup_{z \in H}
  (\langle x, z - J_{\gamma A} z \rangle + \langle J_{\gamma A} z, u \rangle
   - \langle J_{\gamma A} z, z - J_{\gamma A} z \rangle)$. -/
theorem IsMaximalMonotone.fitzpatrick_opSmul_eq_iSup_resolvent [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) (x u : H) :
    fitzpatrick (MonotoneOperator.opSmul γ A) x u = ⨆ z : H,
      ((⟪x, z - resolvent A γ z⟫_ℝ + ⟪resolvent A γ z, u⟫_ℝ -
        ⟪resolvent A γ z, z - resolvent A γ z⟫_ℝ : ℝ) : EReal) := by
  refine le_antisymm (fitzpatrick_le_iff.mpr fun y v hv ↦ ?_) (iSup_le fun z ↦
    le_fitzpatrick (A := MonotoneOperator.opSmul γ A) (y := resolvent A γ z)
      (v := z - resolvent A γ z) (mem_opSmul_iff.mpr
        ⟨γ⁻¹ • (z - resolvent A γ z), hA.sub_resolvent_mem hγ z, smul_inv_smul₀ hγ.ne' _⟩))
  rcases mem_opSmul_iff.mp hv with ⟨w, hw, rfl⟩
  let z : H := y + γ • w
  have hres : resolvent A γ z = y :=
    ((hA.eq_resolvent_iff_mem hγ).mpr (by simpa [z, inv_smul_smul₀ hγ.ne'] using hw)).symm
  have hsub : z - resolvent A γ z = γ • w := by simp [z, hres]
  refine le_trans ?_ (le_iSup (fun z : H ↦ ((⟪x, z - resolvent A γ z⟫_ℝ +
    ⟪resolvent A γ z, u⟫_ℝ - ⟪resolvent A γ z, z - resolvent A γ z⟫_ℝ : ℝ) : EReal)) z)
  rw [hsub, hres]

/-- Specialization of `fitzpatrick_opSmul_eq_iSup_resolvent` at $\gamma = 1$. -/
theorem IsMaximalMonotone.fitzpatrick_eq_iSup_resolvent_one [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) (x u : H) :
    fitzpatrick A x u = ⨆ z : H,
      ((⟪x, z - resolvent A 1 z⟫_ℝ + ⟪resolvent A 1 z, u⟫_ℝ -
        ⟪resolvent A 1 z, z - resolvent A 1 z⟫_ℝ : ℝ) : EReal) := by
  simpa [opSmul_one] using IsMaximalMonotone.fitzpatrick_opSmul_eq_iSup_resolvent hA one_pos x u

/-- **Fitzpatrick pairing decomposition inequality** for convex weights $w_i \ge 0$ summing to $1$
over $i \in s$:
$$\langle z - Tz, X \rangle + \langle U, Tz \rangle - \langle z - Tz, Tz \rangle
  \le \sum_{i \in s} w_i \bigl(\langle z - T_i z, x_i \rangle + \langle u_i, T_i z \rangle
    - \langle z - T_i z, T_i z \rangle\bigr)
  + \frac{1}{8} \sum_{i, j \in s} w_i w_j \|(u_i - u_j) - (x_i - x_j)\|^2.$$ -/
theorem fitzpatrick_pairing_sum_smul_le {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw_nn : ∀ i ∈ s, 0 ≤ w i) (hw_sum : ∑ i ∈ s, w i = 1)
    (x u : ι → H) (T : ι → H → H) (z : H) :
    ⟪z - ∑ i ∈ s, w i • T i z, ∑ i ∈ s, w i • x i⟫_ℝ +
        ⟪∑ i ∈ s, w i • u i, ∑ i ∈ s, w i • T i z⟫_ℝ -
        ⟪z - ∑ i ∈ s, w i • T i z, ∑ i ∈ s, w i • T i z⟫_ℝ ≤
      (∑ i ∈ s, w i * (⟪z - T i z, x i⟫_ℝ + ⟪u i, T i z⟫_ℝ - ⟪z - T i z, T i z⟫_ℝ)) +
        (1 / 8 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖(u i - u j) - (x i - x j)‖ ^ 2 := by
  have hz_eq : z - ∑ i ∈ s, w i • T i z = ∑ i ∈ s, w i • (z - T i z) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul]
  rw [hz_eq]
  have h1 := inner_sum_smul_add_half_sum_eq hw_sum (fun i ↦ z - T i z) x
  have h2 := inner_sum_smul_add_half_sum_eq hw_sum u (fun i ↦ T i z)
  have h3 := inner_sum_smul_add_half_sum_eq hw_sum (fun i ↦ z - T i z) (fun i ↦ T i z)
  have hterm : ∀ i j : ι,
      -(⟪(z - T i z) - (z - T j z), x i - x j⟫_ℝ + ⟪u i - u j, T i z - T j z⟫_ℝ -
        ⟪(z - T i z) - (z - T j z), T i z - T j z⟫_ℝ) ≤
      (1 / 4 : ℝ) * ‖(u i - u j) - (x i - x j)‖ ^ 2 := fun i j ↦ by
    set d : H := T i z - T j z; set a : H := (u i - u j) - (x i - x j)
    have hsq : 0 ≤ ‖(1 / 2 : ℝ) • a + d‖ ^ 2 := sq_nonneg _
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
      real_inner_smul_left] at hsq
    have hrew : -(⟪-d, x i - x j⟫_ℝ + ⟪u i - u j, d⟫_ℝ - ⟪-d, d⟫_ℝ) = -⟪a, d⟫_ℝ - ‖d‖ ^ 2 := by
      rw [inner_neg_left, inner_neg_left, real_inner_self_eq_norm_sq,
        real_inner_comm (x i - x j) d]
      simp only [a, inner_sub_left]; ring
    rw [show (z - T i z) - (z - T j z) = -d by simp [d], hrew]; linarith
  have hquad : -∑ i ∈ s, ∑ j ∈ s, w i * w j *
      (⟪(z - T i z) - (z - T j z), x i - x j⟫_ℝ + ⟪u i - u j, T i z - T j z⟫_ℝ -
        ⟪(z - T i z) - (z - T j z), T i z - T j z⟫_ℝ) ≤
      (1 / 4 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, w i * w j * ‖(u i - u j) - (x i - x j)‖ ^ 2 := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    linarith [mul_le_mul_of_nonneg_left (hterm i j) (mul_nonneg (hw_nn i hi) (hw_nn j hj))]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hquad ⊢
  linarith
end Fitzpatrick

/-! ### Rectangular ($3^*$-Monotone) Operators -/

section Rectangularity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is **rectangular** (*$3^*$-monotone*) if
$\langle x - y, u - v \rangle$ is bounded below over $(y, v) \in \mathrm{gra}(A)$ for every
$x \in \mathrm{dom}(A)$ and $u \in \mathrm{ran}(A)$. -/
def IsRectangular (A : H → Set H) : Prop :=
  ∀ ⦃x : H⦄, x ∈ effectiveDomain A → ∀ ⦃u : H⦄, u ∈ operatorRange A →
    ∃ M : ℝ, ∀ ⦃y v : H⦄, v ∈ A y → M ≤ ⟪x - y, u - v⟫_ℝ
theorem isRectangular_def (A : H → Set H) :
    IsRectangular A ↔ ∀ ⦃x : H⦄, x ∈ effectiveDomain A → ∀ ⦃u : H⦄, u ∈ operatorRange A →
      ∃ M : ℝ, ∀ ⦃y v : H⦄, v ∈ A y → M ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl
@[grind =] theorem isRectangular_iff {A : H → Set H} :
    IsRectangular A ↔ ∀ ⦃x : H⦄, x ∈ effectiveDomain A → ∀ ⦃u : H⦄, u ∈ operatorRange A →
      ∃ M : ℝ, ∀ ⦃y v : H⦄, v ∈ A y → M ≤ ⟪x - y, u - v⟫_ℝ := Iff.rfl

/-- Equivalent Fitzpatrick characterization: $A$ is rectangular iff $F_A(x, u) \neq \top$ for all
$x \in \mathrm{dom}(A)$ and $u \in \mathrm{ran}(A)$. -/
theorem isRectangular_iff_fitzpatrick_ne_top {A : H → Set H} :
    IsRectangular A ↔ ∀ ⦃x : H⦄, x ∈ effectiveDomain A → ∀ ⦃u : H⦄, u ∈ operatorRange A →
      fitzpatrick A x u ≠ ⊤ := by
  constructor
  · intro hA x hx u hu; obtain ⟨M, hM⟩ := hA hx hu
    exact ne_top_of_le_ne_top (EReal.coe_ne_top (⟪x, u⟫_ℝ - M)) <|
      fitzpatrick_le_iff.mpr fun y v hv ↦ EReal.coe_le_coe_iff.mpr <| by
        rw [inner_fitzpatrick_identity]; linarith [hM hv]
  · intro hA x hx u hu; rcases hx with ⟨v₀, hv₀⟩
    have hbot : fitzpatrick A x u ≠ ⊥ := fitzpatrick_ne_bot ⟨(x, v₀), hv₀⟩ x u
    refine ⟨⟪x, u⟫_ℝ - (fitzpatrick A x u).toReal, fun y v hv ↦ ?_⟩
    have hle : ((⟪x, v⟫_ℝ + ⟪y, u⟫_ℝ - ⟪y, v⟫_ℝ : ℝ) : EReal) ≤
        ((fitzpatrick A x u).toReal : EReal) := by
      rw [EReal.coe_toReal (hA ⟨v₀, hv₀⟩ hu) hbot]; exact le_fitzpatrick hv
    have hr := EReal.coe_le_coe_iff.mp hle
    rw [inner_fitzpatrick_identity] at hr; linarith

/-- Product-domain form: $\mathrm{dom}(A) \times \mathrm{ran}(A) \subseteq \mathrm{dom}(F_A)$. -/
theorem isRectangular_iff_prod_subset {A : H → Set H} :
    IsRectangular A ↔
      effectiveDomain A ×ˢ operatorRange A ⊆ {p : H × H | fitzpatrick A p.1 p.2 ≠ ⊤} := by
  rw [isRectangular_iff_fitzpatrick_ne_top, Set.prod_subset_iff]
  rfl

/-- Relational inversion preserves rectangularity. -/
@[simp, grind =] theorem isRectangular_opInv_iff {A : H → Set H} :
    IsRectangular (opInv A) ↔ IsRectangular A := by
  rw [isRectangular_iff_fitzpatrick_ne_top, isRectangular_iff_fitzpatrick_ne_top]
  exact ⟨fun h x hx u hu ↦ by rw [← fitzpatrick_opInv A u x]; exact h hu hx,
    fun h u hu x hx ↦ by rw [fitzpatrick_opInv]; exact h hx hu⟩

/-- Positive scalar multiplication preserves rectangularity. -/
theorem isRectangular_opSmul_iff {c : ℝ} (hc : 0 < c) {A : H → Set H} :
    IsRectangular (opSmul c A) ↔ IsRectangular A := by
  rw [isRectangular_iff_fitzpatrick_ne_top, isRectangular_iff_fitzpatrick_ne_top]
  constructor
  · intro h x hx u hu
    have hne := h (by rwa [effectiveDomain_opSmul])
      (by rw [operatorRange_opSmul]; exact ⟨u, hu, rfl⟩)
    rw [fitzpatrick_opSmul_smul hc] at hne
    intro htop; rw [htop, EReal.coe_mul_top_of_pos hc] at hne; exact hne rfl
  · intro h x hx v hv
    rw [effectiveDomain_opSmul] at hx; rw [operatorRange_opSmul] at hv
    rcases hv with ⟨u, hu, rfl⟩; rcases hx with ⟨v₀, hv₀⟩
    rw [fitzpatrick_opSmul_smul hc]
    have hbot : fitzpatrick A x u ≠ ⊥ := fitzpatrick_ne_bot ⟨(x, v₀), hv₀⟩ x u
    rw [← EReal.coe_toReal (h ⟨v₀, hv₀⟩ hu) hbot, ← EReal.coe_mul]; exact EReal.coe_ne_top _

/-- Every $\beta$-cocoercive single-valued operator ($\beta > 0$) is rectangular. -/
theorem isRectangular_of_isCocoercive {β : ℝ} (hβ : 0 < β) {T : H → H} (hT : IsCocoercive β T) :
    IsRectangular (ofFun T) := by
  intro x _ u hu; rcases mem_operatorRange_iff.mp hu with ⟨z, hz⟩
  rw [mem_ofFun_iff] at hz; subst hz
  refine ⟨-(‖x - z‖ ^ 2 / (4 * β)), fun y v hv ↦ ?_⟩
  rw [mem_ofFun_iff] at hv; subst hv
  have hco : β * ‖T z - T y‖ ^ 2 ≤ ⟪z - y, T z - T y⟫_ℝ := by
    rw [real_inner_comm]; exact (isCocoercive_iff.mp hT) z y
  have hsq : 0 ≤ ‖(2 * β) • (T z - T y) + (x - z)‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    real_inner_smul_left, real_inner_comm (x - z) (T z - T y)] at hsq
  have hsplit : ⟪x - y, T z - T y⟫_ℝ = ⟪x - z, T z - T y⟫_ℝ + ⟪z - y, T z - T y⟫_ℝ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  have hdiv : -(‖x - z‖ ^ 2 / (4 * β)) ≤ ⟪x - z, T z - T y⟫_ℝ + β * ‖T z - T y‖ ^ 2 := by
    rw [neg_le, le_div_iff₀ (by positivity : (0 : ℝ) < 4 * β)]; nlinarith
  linarith

/-- Every firmly nonexpansive single-valued operator is rectangular. -/
theorem isRectangular_of_isFirmlyNonexpansive {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsRectangular (ofFun T) :=
  isRectangular_of_isCocoercive one_pos (isFirmlyNonexpansive_iff_isCocoercive_one.mp hT)
/-- The resolvent `resolvent A γ` ($\gamma > 0$) of a maximally monotone operator is rectangular. -/
theorem IsMaximalMonotone.isRectangular_resolvent [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) : IsRectangular (ofFun (resolvent A γ)) :=
  isRectangular_of_isFirmlyNonexpansive (hA.isFirmlyNonexpansive_resolvent hγ)
/-- The convex subdifferential $\partial f$ of any $f : H \to \overline{\mathbb{R}}$ is
rectangular. -/
theorem isRectangular_subdifferential (f : H → EReal) :
    IsRectangular (TauCeti.subdifferential (innerₗ H) f) := by
  rw [isRectangular_iff_fitzpatrick_ne_top]
  rintro x ⟨_, hv₁⟩ u ⟨_, hy₂⟩
  exact ne_top_of_le_ne_top (EReal.add_ne_top (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv₁)
    (TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H) hy₂))
    (fitzpatrick_subdifferential_le f x u)
theorem isRectangular_empty : IsRectangular (fun _ : H ↦ (∅ : Set H)) :=
  fun _ ⟨_, hv⟩ ↦ False.elim hv
theorem isRectangular_ofFun_id : IsRectangular (ofFun (id : H → H)) :=
  isRectangular_of_isCocoercive one_pos (isCocoercive_iff.mpr fun _ _ ↦ by simp)
theorem isRectangular_zero : IsRectangular (ofFun (0 : H → H)) := fun _ _ _ hu ↦ by
  rcases mem_operatorRange_iff.mp hu with ⟨_, hz⟩; rw [mem_ofFun_iff] at hz; subst hz
  exact ⟨0, fun _ _ hv ↦ by rw [mem_ofFun_iff] at hv; subst hv; simp⟩
end Rectangularity

/-! ### Paramonotonicity and Resolvent Characterization -/

section Paramonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is **paramonotone** if it is monotone and
whenever $(x, u), (y, v) \in \mathrm{gra}(A)$ satisfy $\langle x - y, u - v \rangle = 0$, both
$(x, v)$ and $(y, u)$ also belong to $\mathrm{gra}(A)$. -/
def IsParamonotone (A : H → Set H) : Prop :=
  IsSetMonotone A ∧
    ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ⟪x - y, u - v⟫_ℝ = 0 → v ∈ A x ∧ u ∈ A y
theorem isParamonotone_def (A : H → Set H) :
    IsParamonotone A ↔ IsSetMonotone A ∧
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ⟪x - y, u - v⟫_ℝ = 0 → v ∈ A x ∧ u ∈ A y := Iff.rfl
@[grind =] theorem isParamonotone_iff {A : H → Set H} :
    IsParamonotone A ↔ IsSetMonotone A ∧
      ∀ ⦃x y u v : H⦄, u ∈ A x → v ∈ A y → ⟪x - y, u - v⟫_ℝ = 0 → v ∈ A x ∧ u ∈ A y := Iff.rfl
theorem IsParamonotone.isSetMonotone {A : H → Set H} (hA : IsParamonotone A) :
    IsSetMonotone A := hA.1
/-- Relational inversion preserves paramonotonicity. -/
@[simp, grind =] theorem isParamonotone_opInv_iff {A : H → Set H} :
    IsParamonotone (opInv A) ↔ IsParamonotone A := by
  simp only [isParamonotone_iff, isSetMonotone_opInv_iff, mem_opInv_iff]
  exact ⟨fun ⟨hm, hp⟩ ↦ ⟨hm, fun _ _ _ _ hu hv h0 ↦
      (hp hu hv (by rw [real_inner_comm]; exact h0)).symm⟩,
    fun ⟨hm, hp⟩ ↦ ⟨hm, fun _ _ _ _ hx hy h0 ↦
      (hp hx hy (by rw [real_inner_comm]; exact h0)).symm⟩⟩
/-- Positive scalar multiplication preserves paramonotonicity. -/
theorem isParamonotone_opSmul_iff {c : ℝ} (hc : 0 < c) {A : H → Set H} :
    IsParamonotone (opSmul c A) ↔ IsParamonotone A := by
  constructor
  · rintro ⟨hm, hp⟩
    refine ⟨fun x y u v hu hv ↦ nonneg_of_mul_nonneg_right (by
        simpa [← smul_sub, real_inner_smul_right] using
          hm (mem_opSmul_iff.mpr ⟨u, hu, rfl⟩) (mem_opSmul_iff.mpr ⟨v, hv, rfl⟩)) hc,
      fun x y u v hu hv h0 ↦ ?_⟩
    obtain ⟨⟨v', hv', hvv'⟩, ⟨u', hu', huu'⟩⟩ := hp ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
      (by rw [← smul_sub, real_inner_smul_right, h0, mul_zero])
    exact ⟨smul_right_injective H hc.ne' hvv' ▸ hv', smul_right_injective H hc.ne' huu' ▸ hu'⟩
  · rintro ⟨hm, hp⟩
    refine ⟨isSetMonotone_opSmul hc.le hm, fun x y u v hu hv h0 ↦ ?_⟩
    rcases mem_opSmul_iff.mp hu with ⟨u', hu', rfl⟩
    rcases mem_opSmul_iff.mp hv with ⟨v', hv', rfl⟩
    rw [← smul_sub, real_inner_smul_right] at h0
    have ⟨h1, h2⟩ := hp hu' hv' ((mul_eq_zero.mp h0).resolve_left hc.ne')
    exact ⟨⟨v', h1, rfl⟩, ⟨u', h2, rfl⟩⟩
/-- Every strictly monotone operator is paramonotone. -/
theorem IsSetStrictlyMonotone.isParamonotone {A : H → Set H} (hA : IsSetStrictlyMonotone A) :
    IsParamonotone A := by
  refine ⟨hA.isSetMonotone, fun x y _ _ hu hv h0 ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact ⟨hv, hu⟩
  · exact absurd h0 (hA hu hv hxy).ne'
/-- Every $\beta$-cocoercive single-valued operator ($\beta > 0$) is paramonotone. -/
theorem isParamonotone_ofFun_of_isCocoercive {β : ℝ} (hβ : 0 < β) {T : H → H}
    (hT : IsCocoercive β T) : IsParamonotone (ofFun T) := by
  refine ⟨isSetMonotone_ofFun_iff.mpr (hT.isMonotoneOperator hβ.le), fun x y u v hu hv h0 ↦ ?_⟩
  rw [mem_ofFun_iff] at hu hv; subst hu hv
  have hco : β * ‖T x - T y‖ ^ 2 ≤ 0 := by
    have := (isCocoercive_iff.mp hT) x y; rw [real_inner_comm] at this; linarith
  have heq : T x = T y := sub_eq_zero.mp <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hco hβ) (sq_nonneg _))
  exact ⟨heq.symm, heq⟩
/-- Every firmly nonexpansive single-valued operator is paramonotone. -/
theorem isParamonotone_ofFun_of_isFirmlyNonexpansive {T : H → H} (hT : IsFirmlyNonexpansive T) :
    IsParamonotone (ofFun T) :=
  isParamonotone_ofFun_of_isCocoercive one_pos (isFirmlyNonexpansive_iff_isCocoercive_one.mp hT)

private lemma mem_subdifferential_swap_of_inner_eq_zero (f : H → EReal) {x y u v : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) f x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) f y) (h0 : ⟪x - y, u - v⟫_ℝ = 0) :
    v ∈ TauCeti.subdifferential (innerₗ H) f x := by
  have hfx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hu
  have hfx_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hu
  have hfy_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hv
  have hfy_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hv
  set rx : ℝ := (f x).toReal; set ry : ℝ := (f y).toReal
  have h1 : rx + ⟪y - x, u⟫_ℝ ≤ ry := by
    simpa [rx, ry, inner_sub_left] using
      TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hu hfy_top
  have h2 : ry + ⟪x - y, v⟫_ℝ ≤ rx := by
    simpa [rx, ry, inner_sub_left] using
      TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hv hfx_top
  rw [inner_sub_right] at h0
  rw [show y - x = -(x - y) by abel, inner_neg_left] at h1
  have hrx_ry : ry = rx - ⟪x - y, v⟫_ℝ := by linarith
  refine (TauCeti.mem_subdifferential_iff (innerₗ H)).mpr ⟨hfx_bot, hfx_top, fun z ↦ ?_⟩
  have hz : f y + (⟪z - y, v⟫_ℝ : EReal) ≤ f z :=
    TauCeti.add_le_of_mem_subdifferential (innerₗ H) hv z
  change f x + (⟪z - x, v⟫_ℝ : EReal) ≤ f z
  rw [← EReal.coe_toReal hfy_top hfy_bot, ← EReal.coe_add] at hz
  rw [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_add]
  have hs : ⟪z - y, v⟫_ℝ = ⟪z - x, v⟫_ℝ + ⟪x - y, v⟫_ℝ := by
    rw [← inner_add_left, sub_add_sub_cancel]
  rwa [show rx + ⟪z - x, v⟫_ℝ = ry + ⟪z - y, v⟫_ℝ by linarith]

/-- The convex subdifferential $\partial f$ of any $f : H \to \overline{\mathbb{R}}$ is
paramonotone. -/
theorem isParamonotone_subdifferential (f : H → EReal) :
    IsParamonotone (TauCeti.subdifferential (innerₗ H) f) :=
  ⟨isSetMonotone_subdifferential f, fun x y u v hu hv h0 ↦
    ⟨mem_subdifferential_swap_of_inner_eq_zero f hu hv h0,
      mem_subdifferential_swap_of_inner_eq_zero f hv hu (by
        rw [show y - x = -(x - y) by abel, show v - u = -(u - v) by abel,
          inner_neg_left, inner_neg_right, neg_neg, h0])⟩⟩
theorem isParamonotone_ofFun_id : IsParamonotone (ofFun (id : H → H)) :=
  isSetStrictlyMonotone_ofFun_id.isParamonotone

/-- Resolvent-characterization property of paramonotonicity:
$\|T x - T y\|^2 = \langle x - y, T x - T y \rangle \implies
T x = T(T x + y - T y) \wedge T y = T(T y + x - T x)$. -/
def HasParamonotoneResolvent (T : H → H) : Prop :=
  ∀ ⦃x y : H⦄, ‖T x - T y‖ ^ 2 = ⟪x - y, T x - T y⟫_ℝ →
    T x = T (T x + y - T y) ∧ T y = T (T y + x - T x)
theorem hasParamonotoneResolvent_def (T : H → H) :
    HasParamonotoneResolvent T ↔
      ∀ ⦃x y : H⦄, ‖T x - T y‖ ^ 2 = ⟪x - y, T x - T y⟫_ℝ →
        T x = T (T x + y - T y) ∧ T y = T (T y + x - T x) := Iff.rfl
@[grind =] theorem hasParamonotoneResolvent_iff {T : H → H} :
    HasParamonotoneResolvent T ↔
      ∀ ⦃x y : H⦄, ‖T x - T y‖ ^ 2 = ⟪x - y, T x - T y⟫_ℝ →
        T x = T (T x + y - T y) ∧ T y = T (T y + x - T x) := Iff.rfl

/-- **Resolvent characterization of paramonotonicity**: for maximally monotone $A$ on a real
Hilbert space and $\gamma > 0$, $A$ is paramonotone iff $J_{\gamma A}$ satisfies
`HasParamonotoneResolvent`. -/
theorem IsMaximalMonotone.isParamonotone_iff_hasParamonotoneResolvent_resolvent
    [CompleteSpace H] {A : H → Set H} (hA : IsMaximalMonotone A) {γ : ℝ} (hγ : 0 < γ) :
    IsParamonotone A ↔ HasParamonotoneResolvent (resolvent A γ) := by
  constructor
  · intro hP x y hnorm
    have hinner0 : ⟪resolvent A γ x - resolvent A γ y,
        γ⁻¹ • (x - resolvent A γ x) - γ⁻¹ • (y - resolvent A γ y)⟫_ℝ = 0 := by
      rw [← smul_sub, real_inner_smul_right,
        show (x - resolvent A γ x) - (y - resolvent A γ y) =
          (x - y) - (resolvent A γ x - resolvent A γ y) by abel,
        inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm (x - y), hnorm,
        sub_self, mul_zero]
    obtain ⟨hv_x, hu_y⟩ := hP.2 (hA.sub_resolvent_mem hγ x) (hA.sub_resolvent_mem hγ y) hinner0
    exact ⟨(hA.eq_resolvent_iff_mem hγ).mpr (by
        simpa [show resolvent A γ x + y - resolvent A γ y - resolvent A γ x =
          y - resolvent A γ y by abel] using hv_x),
      (hA.eq_resolvent_iff_mem hγ).mpr (by
        simpa [show resolvent A γ y + x - resolvent A γ x - resolvent A γ y =
          x - resolvent A γ x by abel] using hu_y)⟩
  · intro hJ
    refine ⟨hA.isSetMonotone, fun p q u v hp hq h0 ↦ ?_⟩
    let x : H := p + γ • u; let y : H := q + γ • v
    have hJx : resolvent A γ x = p :=
      ((hA.eq_resolvent_iff_mem hγ).mpr (by simpa [x, inv_smul_smul₀ hγ.ne'] using hp)).symm
    have hJy : resolvent A γ y = q :=
      ((hA.eq_resolvent_iff_mem hγ).mpr (by simpa [y, inv_smul_smul₀ hγ.ne'] using hq)).symm
    have hnorm : ‖resolvent A γ x - resolvent A γ y‖ ^ 2 =
        ⟪x - y, resolvent A γ x - resolvent A γ y⟫_ℝ := by
      rw [hJx, hJy, show x - y = (p - q) + γ • (u - v) by simp [x, y, smul_sub]; abel,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        real_inner_comm (p - q) (u - v), h0, mul_zero, add_zero]
    obtain ⟨h1, h2⟩ := hJ hnorm
    have hm1 := (hA.eq_resolvent_iff_mem hγ).mp h1
    have hm2 := (hA.eq_resolvent_iff_mem hγ).mp h2
    rw [hJx, hJy, show p + y - q - p = γ • v by simp [y]; abel, inv_smul_smul₀ hγ.ne'] at hm1
    rw [hJx, hJy, show q + x - p - q = γ • u by simp [x]; abel, inv_smul_smul₀ hγ.ne'] at hm2
    exact ⟨hm1, hm2⟩

/-- Strictly positive convex combinations of firmly nonexpansive operators preserve
`HasParamonotoneResolvent`. -/
theorem hasParamonotoneResolvent_sum_smul {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {T : ι → H → H}
    (hT_firm : ∀ i ∈ s, IsFirmlyNonexpansive (T i))
    (hT_para : ∀ i ∈ s, HasParamonotoneResolvent (T i)) :
    HasParamonotoneResolvent (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  intro x y hnorm; dsimp only at hnorm ⊢
  have hdiff := sub_eq_sum_smul_sub_of_norm_sq_eq_inner hw_pos hw_sum hT_firm hnorm
  set Tx : H := ∑ j ∈ s, w j • T j x; set Ty : H := ∑ j ∈ s, w j • T j y
  refine ⟨Finset.sum_congr rfl fun i hi ↦ congrArg (w i • ·) ?_,
    Finset.sum_congr rfl fun i hi ↦ congrArg (w i • ·) ?_⟩
  · have harg : T i x + y - T i y = Tx + y - Ty := by
      rw [show T i x + y - T i y = (T i x - T i y) + y by abel, hdiff i hi]; abel
    rw [← harg]; exact (hT_para i hi (by simpa only [hdiff i hi] using hnorm)).1
  · have harg : T i y + x - T i x = Ty + x - Tx := by
      rw [show T i y + x - T i x = x - (T i x - T i y) by abel, hdiff i hi]; abel
    rw [← harg]; exact (hT_para i hi (by simpa only [hdiff i hi] using hnorm)).2

/-- If one operator $T_{i_0}$ in a strictly positive convex combination of firmly nonexpansive
operators is injective and satisfies `HasParamonotoneResolvent`, then the convex combination is
injective and satisfies `HasParamonotoneResolvent`. -/
theorem hasParamonotoneResolvent_sum_smul_of_injective {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw_pos : ∀ i ∈ s, 0 < w i) (hw_sum : ∑ i ∈ s, w i = 1) {T : ι → H → H}
    (hT_firm : ∀ i ∈ s, IsFirmlyNonexpansive (T i)) {i₀ : ι} (hi₀ : i₀ ∈ s)
    (hinj : Function.Injective (T i₀)) (hpara : HasParamonotoneResolvent (T i₀)) :
    HasParamonotoneResolvent (fun x ↦ ∑ i ∈ s, w i • T i x) ∧
      Function.Injective (fun x ↦ ∑ i ∈ s, w i • T i x) := by
  refine ⟨fun x y hnorm ↦ ?_,
    injective_sum_smul_of_isFirmlyNonexpansive hw_pos hw_sum hT_firm hi₀ hinj⟩
  dsimp only at hnorm ⊢
  have hdiff := sub_eq_sum_smul_sub_of_norm_sq_eq_inner hw_pos hw_sum hT_firm hnorm i₀ hi₀
  have hx : x = T i₀ x + y - T i₀ y := hinj (hpara (by rw [hdiff]; exact hnorm)).1
  set Tx : H := ∑ j ∈ s, w j • T j x; set Ty : H := ∑ j ∈ s, w j • T j y
  have hx' : Tx + y - Ty = x := by
    rw [show Tx + y - Ty = (Tx - Ty) + y by abel, ← hdiff]
    simpa only [sub_add_eq_add_sub] using hx.symm
  have hy' : Ty + x - Tx = y := by
    rw [show Ty + x - Tx = y + (x - (Tx + y - Ty)) by abel, hx', sub_self, add_zero]
  exact ⟨congrArg (fun z ↦ ∑ i ∈ s, w i • T i z) hx'.symm,
    congrArg (fun z ↦ ∑ i ∈ s, w i • T i z) hy'.symm⟩
end Paramonotonicity

/-! ### $k$-Cyclic Monotonicity and Cyclic Monotonicity -/

section CyclicMonotonicity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Cyclic successor on `Fin k`: sends `i` to `(i + 1) mod k`. -/
def cyclicNext {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
theorem cyclicNext_def {k : ℕ} (i : Fin k) :
    cyclicNext i = ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ := rfl
private def cyclicPrev {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + k - 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
private lemma cyclicPrev_cyclicNext {k : ℕ} (i : Fin k) : cyclicPrev (cyclicNext i) = i := by
  apply Fin.ext; have hi := i.isLt; simp only [cyclicPrev, cyclicNext]
  by_cases h : i.val + 1 < k
  · rw [Nat.mod_eq_of_lt h, show i.val + 1 + k - 1 = i.val + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · rw [show i.val + 1 = k by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
private lemma cyclicNext_cyclicPrev {k : ℕ} (i : Fin k) : cyclicNext (cyclicPrev i) = i := by
  apply Fin.ext; have hi := i.isLt; simp only [cyclicPrev, cyclicNext]
  by_cases h : i.val = 0
  · have hlt : k - 1 < k := by omega
    rw [h, zero_add, Nat.mod_eq_of_lt hlt, show k - 1 + 1 = k by omega, Nat.mod_self]
  · have hlt : i.val - 1 < k := by omega
    rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hlt, show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
private def cyclicNextEquiv (k : ℕ) : Equiv.Perm (Fin k) :=
  ⟨cyclicNext, cyclicPrev, cyclicPrev_cyclicNext, cyclicNext_cyclicPrev⟩
/-- `cyclicNext` is bijective on `Fin k`. -/
theorem cyclicNext_bijective (k : ℕ) : Function.Bijective (@cyclicNext k) :=
  (cyclicNextEquiv k).bijective
private lemma rev_cyclicNext {k : ℕ} (i : Fin k) :
    Fin.rev (cyclicNext i) = cyclicPrev (Fin.rev i) := by
  apply Fin.ext; have hi := i.isLt; simp only [Fin.val_rev, cyclicNext, cyclicPrev]
  by_cases h : i.val + 1 < k
  · have hlt : k - (i.val + 2) < k := by omega
    rw [Nat.mod_eq_of_lt h, show k - (i.val + 1) + k - 1 = (k - (i.val + 2)) + k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  · have hlt : k - 1 < k := by omega
    rw [show i.val + 1 = k by omega, Nat.mod_self,
      show k - k + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt hlt]

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is **$k$-cyclically monotone** if every
$k$-tuple $(x_i, u_i) \in \mathrm{gra}(A)$ satisfies
$0 \le \sum_{i=0}^{k-1} \langle x_i - x_{i+1 \bmod k}, u_i \rangle$. -/
def IsKCyclicallyMonotone (k : ℕ) (A : H → Set H) : Prop :=
  ∀ (x u : Fin k → H), (∀ i, u i ∈ A (x i)) → 0 ≤ ∑ i : Fin k, ⟪x i - x (cyclicNext i), u i⟫_ℝ
theorem isKCyclicallyMonotone_def (k : ℕ) (A : H → Set H) :
    IsKCyclicallyMonotone k A ↔ ∀ (x u : Fin k → H), (∀ i, u i ∈ A (x i)) →
      0 ≤ ∑ i : Fin k, ⟪x i - x (cyclicNext i), u i⟫_ℝ := Iff.rfl
@[grind =] theorem isKCyclicallyMonotone_iff {k : ℕ} {A : H → Set H} :
    IsKCyclicallyMonotone k A ↔ ∀ (x u : Fin k → H), (∀ i, u i ∈ A (x i)) →
      0 ≤ ∑ i : Fin k, ⟪x i - x (cyclicNext i), u i⟫_ℝ := Iff.rfl
theorem isKCyclicallyMonotone_zero (A : H → Set H) : IsKCyclicallyMonotone 0 A :=
  fun _ _ _ ↦ by simp
theorem isKCyclicallyMonotone_one (A : H → Set H) : IsKCyclicallyMonotone 1 A :=
  fun _ _ _ ↦ by rw [Fin.sum_univ_one]; simp [show cyclicNext (0 : Fin 1) = 0 from rfl]

/-- $2$-cyclic monotonicity coincides with ordinary monotonicity `IsSetMonotone`. -/
theorem isKCyclicallyMonotone_two_iff {A : H → Set H} :
    IsKCyclicallyMonotone 2 A ↔ IsSetMonotone A := by
  have h0 : cyclicNext (0 : Fin 2) = 1 := rfl
  have h1 : cyclicNext (1 : Fin 2) = 0 := rfl
  have heq (a b c d : H) : ⟪a - b, c⟫_ℝ + ⟪b - a, d⟫_ℝ = ⟪a - b, c - d⟫_ℝ := by
    rw [show b - a = -(a - b) by abel, inner_neg_left, inner_sub_right]; ring
  constructor
  · intro h x y u v hu hv
    have hineq := h ![x, y] ![u, v] fun i ↦ by fin_cases i <;> assumption
    rw [Fin.sum_univ_two, h0, h1] at hineq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, heq] at hineq; exact hineq
  · intro h x u hu; rw [Fin.sum_univ_two, h0, h1, heq]; exact h (hu 0) (hu 1)

private lemma isKCyclicallyMonotone_of_succ {k : ℕ} {A : H → Set H}
    (hA : IsKCyclicallyMonotone (k + 1) A) : IsKCyclicallyMonotone k A := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isKCyclicallyMonotone_zero A
  intro x u hu
  let idx : Fin (k + 1) → Fin k := fun i ↦ ⟨i.val % k, Nat.mod_lt _ hk⟩
  have hineq := hA (fun i ↦ x (idx i)) (fun i ↦ u (idx i)) (fun i ↦ hu (idx i))
  rw [Fin.sum_univ_castSucc] at hineq
  have hcast : ∀ j : Fin k, idx j.castSucc = j := fun j ↦
    Fin.ext (Nat.mod_eq_of_lt j.isLt)
  have hnxt : ∀ j : Fin k, idx (cyclicNext j.castSucc) = cyclicNext j := fun j ↦ by
    apply Fin.ext; simp only [idx, cyclicNext, Fin.val_castSucc]
    rw [Nat.mod_eq_of_lt (show j.val + 1 < k + 1 by omega)]
  have hlast1 : idx (Fin.last k) = ⟨0, hk⟩ := Fin.ext (Nat.mod_self k)
  have hlast2 : idx (cyclicNext (Fin.last k)) = ⟨0, hk⟩ := by
    apply Fin.ext; simp only [idx, cyclicNext, Fin.val_last, Nat.mod_self, Nat.zero_mod]
  rw [hlast1, hlast2, sub_self, inner_zero_left, add_zero] at hineq
  simpa only [hcast, hnxt] using hineq

/-- Monotonicity in the cycle length: if $m \le k$ and $A$ is $k$-cyclically monotone, then $A$ is
$m$-cyclically monotone. -/
theorem IsKCyclicallyMonotone.anti {m k : ℕ} (hmk : m ≤ k) {A : H → Set H}
    (hA : IsKCyclicallyMonotone k A) : IsKCyclicallyMonotone m A := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk; clear hmk
  induction d with
  | zero => simpa using hA
  | succ d ih => exact ih (isKCyclicallyMonotone_of_succ hA)
theorem IsKCyclicallyMonotone.isSetMonotone {k : ℕ} (hk : 2 ≤ k) {A : H → Set H}
    (hA : IsKCyclicallyMonotone k A) : IsSetMonotone A :=
  isKCyclicallyMonotone_two_iff.mp (hA.anti hk)
/-- Every $k$-cyclically monotone operator with $k \ge 3$ is rectangular. -/
theorem IsKCyclicallyMonotone.isRectangular {k : ℕ} (hk : 3 ≤ k) {A : H → Set H}
    (hA : IsKCyclicallyMonotone k A) : IsRectangular A := by
  have h3 := hA.anti hk
  rintro x ⟨u, hu⟩ v ⟨y, hv⟩; refine ⟨-⟪x - y, u - v⟫_ℝ, fun z w hw ↦ ?_⟩
  let xs : Fin 3 → H := fun | 0 => z | 1 => x | 2 => y
  let us : Fin 3 → H := fun | 0 => w | 1 => u | 2 => v
  have hineq := h3 xs us fun i ↦ by fin_cases i <;> assumption
  rw [Fin.sum_univ_three] at hineq
  change 0 ≤ ⟪z - x, w⟫_ℝ + ⟪x - y, u⟫_ℝ + ⟪y - z, v⟫_ℝ at hineq
  have halg : ⟪z - x, w⟫_ℝ + ⟪x - y, u⟫_ℝ + ⟪y - z, v⟫_ℝ =
      ⟪x - z, v - w⟫_ℝ + ⟪x - y, u - v⟫_ℝ := by
    rw [show z - x = -(x - z) by abel, show y - z = (x - z) - (x - y) by abel, inner_neg_left,
      inner_sub_left (x - z) (x - y) v, inner_sub_right (x - z) v w, inner_sub_right (x - y) u v]
    ring
  linarith

/-- Relational inversion preserves $k$-cyclic monotonicity. -/
@[simp, grind =] theorem isKCyclicallyMonotone_opInv_iff {k : ℕ} {A : H → Set H} :
    IsKCyclicallyMonotone k (opInv A) ↔ IsKCyclicallyMonotone k A := by
  have hfwd : ∀ (B : H → Set H), IsKCyclicallyMonotone k B →
      IsKCyclicallyMonotone k (opInv B) := fun B hB u x hx ↦ by
    have hineq := hB (fun i ↦ x (Fin.rev i)) (fun i ↦ u (Fin.rev i)) (fun i ↦ hx (Fin.rev i))
    have hsum_eq : ∑ i : Fin k, ⟪u i - u (cyclicNext i), x i⟫_ℝ =
        ∑ i : Fin k, ⟪x (Fin.rev i) - x (Fin.rev (cyclicNext i)), u (Fin.rev i)⟫_ℝ := by
      simp_rw [inner_sub_left, Finset.sum_sub_distrib]
      have h1 : ∑ i : Fin k, ⟪u i, x i⟫_ℝ = ∑ i : Fin k, ⟪x (Fin.rev i), u (Fin.rev i)⟫_ℝ :=
        Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by simp [real_inner_comm]
      have h2 : ∑ i : Fin k, ⟪u (cyclicNext i), x i⟫_ℝ =
          ∑ i : Fin k, ⟪x (Fin.rev (cyclicNext i)), u (Fin.rev i)⟫_ℝ :=
        (Fintype.sum_equiv (cyclicNextEquiv k) (fun i ↦ ⟪u (cyclicNext i), x i⟫_ℝ)
          (fun j ↦ ⟪u j, x (cyclicPrev j)⟫_ℝ) fun i ↦ by
            change ⟪u (cyclicNext i), x i⟫_ℝ = ⟪u (cyclicNext i), x (cyclicPrev (cyclicNext i))⟫_ℝ
            rw [cyclicPrev_cyclicNext]).trans <|
          (Fintype.sum_equiv Fin.revPerm (fun j ↦ ⟪u j, x (cyclicPrev j)⟫_ℝ)
            (fun i ↦ ⟪u (Fin.rev i), x (cyclicPrev (Fin.rev i))⟫_ℝ) fun i ↦ by simp).trans <|
          Finset.sum_congr rfl fun i _ ↦ by rw [← rev_cyclicNext, real_inner_comm]
      rw [h1, h2]
    linarith
  exact ⟨fun h ↦ by simpa only [opInv_opInv] using hfwd (opInv A) h, hfwd A⟩

/-- Positive scalar multiplication preserves $k$-cyclic monotonicity. -/
theorem isKCyclicallyMonotone_opSmul_iff {c : ℝ} (hc : 0 < c) {k : ℕ} {A : H → Set H} :
    IsKCyclicallyMonotone k (opSmul c A) ↔ IsKCyclicallyMonotone k A := by
  constructor
  · intro h x u hu
    have hineq := h x (fun i ↦ c • u i) fun i ↦ ⟨u i, hu i, rfl⟩
    simp_rw [real_inner_smul_right, ← Finset.mul_sum] at hineq
    exact nonneg_of_mul_nonneg_right hineq hc
  · intro h x v hv
    choose u hu heq using fun i ↦ mem_opSmul_iff.mp (hv i)
    have hsum : ∑ i : Fin k, ⟪x i - x (cyclicNext i), v i⟫_ℝ =
        c * ∑ i : Fin k, ⟪x i - x (cyclicNext i), u i⟫_ℝ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← heq i, real_inner_smul_right]
    rw [hsum]; exact mul_nonneg hc.le (h x u hu)

/-- The convex subdifferential $\partial f$ is $k$-cyclically monotone for every $k$. -/
theorem isKCyclicallyMonotone_subdifferential (k : ℕ) (f : H → EReal) :
    IsKCyclicallyMonotone k (TauCeti.subdifferential (innerₗ H) f) := by
  intro x u hu
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ show
      -⟪x i - x (cyclicNext i), u i⟫_ℝ ≤ (f (x (cyclicNext i))).toReal - (f (x i)).toReal by
    have hle : (f (x i)).toReal + ⟪x (cyclicNext i) - x i, u i⟫_ℝ ≤ (f (x (cyclicNext i))).toReal :=
      TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hu i)
        (TauCeti.ne_top_of_mem_subdifferential (innerₗ H) (hu (cyclicNext i)))
    rw [show x (cyclicNext i) - x i = -(x i - x (cyclicNext i)) by abel, inner_neg_left] at hle
    linarith
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib,
    Fintype.sum_equiv (cyclicNextEquiv k) (fun i ↦ (f (x (cyclicNext i))).toReal)
      (fun j ↦ (f (x j)).toReal) (fun _ ↦ rfl), sub_self] at hsum
  linarith

/-- Cyclic norm-square identity:
$\sum_i \langle p_i - p_{i+1}, z_i - p_i \rangle =
  \sum_i \langle p_i - p_{i+1}, z_i \rangle - \frac{1}{2} \sum_i \|p_i - p_{i+1}\|^2$. -/
theorem sum_inner_cyclic_sub_eq_sub_half_norm_sq {k : ℕ} (z p : Fin k → H) :
    ∑ i : Fin k, ⟪p i - p (cyclicNext i), z i - p i⟫_ℝ =
      (∑ i : Fin k, ⟪p i - p (cyclicNext i), z i⟫_ℝ) -
        (1 / 2 : ℝ) * ∑ i : Fin k, ‖p i - p (cyclicNext i)‖ ^ 2 := by
  have htele : ∑ i : Fin k, (‖p i‖ ^ 2 - ‖p (cyclicNext i)‖ ^ 2) = 0 := by
    rw [Finset.sum_sub_distrib]
    have := Fintype.sum_equiv (cyclicNextEquiv k) (fun i ↦ ‖p (cyclicNext i)‖ ^ 2)
      (fun j ↦ ‖p j‖ ^ 2) fun _ ↦ rfl
    linarith
  have hterm : ∀ i : Fin k, ⟪p i - p (cyclicNext i), p i⟫_ℝ =
      (1 / 2 : ℝ) * (‖p i‖ ^ 2 - ‖p (cyclicNext i)‖ ^ 2 + ‖p i - p (cyclicNext i)‖ ^ 2) :=
    fun i ↦ by
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
        real_inner_comm (p (cyclicNext i)) (p i)]; ring
  simp_rw [inner_sub_right, Finset.sum_sub_distrib, hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
    htele, zero_add]

theorem isKCyclicallyMonotone_ofFun_id (k : ℕ) : IsKCyclicallyMonotone k (ofFun (id : H → H)) := by
  intro x u hu
  have h := sum_inner_cyclic_sub_eq_sub_half_norm_sq (fun _ ↦ (0 : H)) x
  simp only [zero_sub, inner_neg_right, inner_zero_right, Finset.sum_const_zero,
    Finset.sum_neg_distrib] at h
  have hcongr : ∑ i : Fin k, ⟪x i - x (cyclicNext i), u i⟫_ℝ =
      ∑ i : Fin k, ⟪x i - x (cyclicNext i), x i⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [mem_ofFun_iff.mp (hu i)]; rfl
  linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg ‖x i - x (cyclicNext i)‖]

/-- **Set-valued resolvent characterization of $k$-cyclic monotonicity** ($\gamma > 0$). -/
theorem isKCyclicallyMonotone_iff_setResolvent {k : ℕ} {A : H → Set H} {γ : ℝ} (hγ : 0 < γ) :
    IsKCyclicallyMonotone k A ↔
      ∀ (z p : Fin k → H), (∀ i, p i ∈ setResolvent A γ (z i)) →
        0 ≤ ∑ i : Fin k, ⟪p i - p (cyclicNext i), z i - p i⟫_ℝ := by
  constructor
  · intro hA z p hp
    have hineq := hA p (fun i ↦ γ⁻¹ • (z i - p i))
      fun i ↦ (mem_setResolvent_iff_mem hγ.ne').mp (hp i)
    simp_rw [real_inner_smul_right, ← Finset.mul_sum] at hineq
    exact nonneg_of_mul_nonneg_right hineq (inv_pos.mpr hγ)
  · intro hJ x u hu
    let z : Fin k → H := fun i ↦ x i + γ • u i
    have hineq := hJ z x fun i ↦
      (mem_setResolvent_iff_mem hγ.ne').mpr (by simpa [z, inv_smul_smul₀ hγ.ne'] using hu i)
    have heq : ∑ i : Fin k, ⟪x i - x (cyclicNext i), z i - x i⟫_ℝ =
        γ * ∑ i : Fin k, ⟪x i - x (cyclicNext i), u i⟫_ℝ := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [z, real_inner_smul_right]
    rw [heq] at hineq; exact nonneg_of_mul_nonneg_right hineq hγ

/-- **Convex combination inequality for $k$-cyclic monotonicity (BBBRW)**:
for convex weights $w_j \ge 0$ summing to $1$ and $q_i = \sum_{j \in s} w_j p_{j, i}$,
$0 \le \sum_i \langle p_{j, i} - p_{j, i+1}, z_i - p_{j, i} \rangle$ for all $j \in s$ implies
$0 \le \sum_i \langle q_i - q_{i+1}, z_i - q_i \rangle$. -/
theorem sum_inner_cyclic_nonneg_of_sum_smul {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j = 1) {k : ℕ}
    (z q : Fin k → H) (p : ι → Fin k → H) (hq : ∀ i, q i = ∑ j ∈ s, w j • p j i)
    (hp : ∀ j ∈ s, 0 ≤ ∑ i : Fin k, ⟪p j i - p j (cyclicNext i), z i - p j i⟫_ℝ) :
    0 ≤ ∑ i : Fin k, ⟪q i - q (cyclicNext i), z i - q i⟫_ℝ := by
  rw [sum_inner_cyclic_sub_eq_sub_half_norm_sq]
  have hdiff : ∀ i : Fin k, q i - q (cyclicNext i) =
      ∑ j ∈ s, w j • (p j i - p j (cyclicNext i)) := fun i ↦ by
    simp only [hq, smul_sub, Finset.sum_sub_distrib]
  have hlin : ∑ i : Fin k, ⟪q i - q (cyclicNext i), z i⟫_ℝ =
      ∑ j ∈ s, w j * ∑ i : Fin k, ⟪p j i - p j (cyclicNext i), z i⟫_ℝ := by
    simp_rw [hdiff, sum_inner, real_inner_smul_left]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum_norm : ∑ i : Fin k, ‖q i - q (cyclicNext i)‖ ^ 2 ≤
      ∑ j ∈ s, w j * ∑ i : Fin k, ‖p j i - p j (cyclicNext i)‖ ^ 2 := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq <| by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    rw [hdiff i, norm_sum_smul_sq_eq hw_sum]
    linarith [Finset.sum_nonneg fun j₁ hj₁ ↦ Finset.sum_nonneg fun j₂ hj₂ ↦
      mul_nonneg (mul_nonneg (hw_nn j₁ hj₁) (hw_nn j₂ hj₂))
        (sq_nonneg ‖(p j₁ i - p j₁ (cyclicNext i)) - (p j₂ i - p j₂ (cyclicNext i))‖)]
  have hweighted : 0 ≤ ∑ j ∈ s, w j * ((∑ i : Fin k, ⟪p j i - p j (cyclicNext i), z i⟫_ℝ) -
      (1 / 2 : ℝ) * ∑ i : Fin k, ‖p j i - p j (cyclicNext i)‖ ^ 2) :=
    Finset.sum_nonneg fun j hj ↦ mul_nonneg (hw_nn j hj) <| by
      rw [← sum_inner_cyclic_sub_eq_sub_half_norm_sq]; exact hp j hj
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← mul_assoc, mul_comm (w _) (1 / 2 : ℝ), mul_assoc,
    ← Finset.mul_sum] at hweighted
  linarith

/-- A set-valued operator $A : H \to \mathcal{P}(H)$ is **cyclically monotone** if it is
$k$-cyclically monotone for every integer $k \ge 2$. -/
def IsCyclicallyMonotone (A : H → Set H) : Prop :=
  ∀ k : ℕ, 2 ≤ k → IsKCyclicallyMonotone k A
theorem isCyclicallyMonotone_def (A : H → Set H) :
    IsCyclicallyMonotone A ↔ ∀ k : ℕ, 2 ≤ k → IsKCyclicallyMonotone k A := Iff.rfl
@[grind =] theorem isCyclicallyMonotone_iff {A : H → Set H} :
    IsCyclicallyMonotone A ↔ ∀ k : ℕ, 2 ≤ k → IsKCyclicallyMonotone k A := Iff.rfl
theorem isCyclicallyMonotone_iff_forall {A : H → Set H} :
    IsCyclicallyMonotone A ↔ ∀ k : ℕ, IsKCyclicallyMonotone k A :=
  ⟨fun h k ↦ match k with
      | 0 => isKCyclicallyMonotone_zero A
      | 1 => isKCyclicallyMonotone_one A
      | k + 2 => h (k + 2) (by omega),
    fun h k _ ↦ h k⟩
theorem IsCyclicallyMonotone.isKCyclicallyMonotone {A : H → Set H} (hA : IsCyclicallyMonotone A)
    (k : ℕ) : IsKCyclicallyMonotone k A := isCyclicallyMonotone_iff_forall.mp hA k
theorem IsCyclicallyMonotone.isSetMonotone {A : H → Set H} (hA : IsCyclicallyMonotone A) :
    IsSetMonotone A := (hA 2 le_rfl).isSetMonotone le_rfl
theorem IsCyclicallyMonotone.isRectangular {A : H → Set H} (hA : IsCyclicallyMonotone A) :
    IsRectangular A := (hA 3 (by omega)).isRectangular le_rfl
@[simp, grind =] theorem isCyclicallyMonotone_opInv_iff {A : H → Set H} :
    IsCyclicallyMonotone (opInv A) ↔ IsCyclicallyMonotone A := by
  simp only [isCyclicallyMonotone_iff, isKCyclicallyMonotone_opInv_iff]
theorem isCyclicallyMonotone_opSmul_iff {c : ℝ} (hc : 0 < c) {A : H → Set H} :
    IsCyclicallyMonotone (opSmul c A) ↔ IsCyclicallyMonotone A := by
  simp only [isCyclicallyMonotone_iff, isKCyclicallyMonotone_opSmul_iff hc]
/-- The convex subdifferential $\partial f$ of any $f : H \to \overline{\mathbb{R}}$ is cyclically
monotone. -/
theorem isCyclicallyMonotone_subdifferential (f : H → EReal) :
    IsCyclicallyMonotone (TauCeti.subdifferential (innerₗ H) f) :=
  fun k _ ↦ isKCyclicallyMonotone_subdifferential k f
theorem isCyclicallyMonotone_ofFun_id : IsCyclicallyMonotone (ofFun (id : H → H)) :=
  fun k _ ↦ isKCyclicallyMonotone_ofFun_id k
end CyclicMonotonicity

/-! ### Nearly Equal Sets and Unconditional Pennanen / Brezis–Haraux Theorem -/

section NearlyEqual
variable {E : Type*}

/-- Two subsets of a topological space are **topologically nearly equal** if they have the same
closure and the same interior. -/
def IsTopNearlyEqual [TopologicalSpace E] (S T : Set E) : Prop :=
  closure S = closure T ∧ interior S = interior T
theorem isTopNearlyEqual_def [TopologicalSpace E] (S T : Set E) :
    IsTopNearlyEqual S T ↔ closure S = closure T ∧ interior S = interior T := Iff.rfl
@[grind =] theorem isTopNearlyEqual_iff [TopologicalSpace E] {S T : Set E} :
    IsTopNearlyEqual S T ↔ closure S = closure T ∧ interior S = interior T := Iff.rfl
theorem IsTopNearlyEqual.refl [TopologicalSpace E] (S : Set E) : IsTopNearlyEqual S S := ⟨rfl, rfl⟩
theorem IsTopNearlyEqual.symm [TopologicalSpace E] {S T : Set E} (h : IsTopNearlyEqual S T) :
    IsTopNearlyEqual T S := ⟨h.1.symm, h.2.symm⟩
theorem IsTopNearlyEqual.trans [TopologicalSpace E] {S T U : Set E}
    (h1 : IsTopNearlyEqual S T) (h2 : IsTopNearlyEqual T U) : IsTopNearlyEqual S U :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Relative interior of $S \subseteq E$ with respect to its **closed affine hull**
$\overline{\mathrm{aff}}(S)$ (valid in arbitrary real normed spaces; agrees with
`intrinsicInterior ℝ S` whenever `affineSpan ℝ S` is closed). -/
def closedRelInterior (S : Set E) : Set E :=
  ((↑) : closure (affineSpan ℝ S : Set E) → E) ''
    interior (((↑) : closure (affineSpan ℝ S : Set E) → E) ⁻¹' S)
theorem closedRelInterior_def (S : Set E) :
    closedRelInterior S = ((↑) : closure (affineSpan ℝ S : Set E) → E) ''
      interior (((↑) : closure (affineSpan ℝ S : Set E) → E) ⁻¹' S) := rfl
theorem mem_closedRelInterior_iff {S : Set E} {x : E} :
    x ∈ closedRelInterior S ↔
      ∃ y : closure (affineSpan ℝ S : Set E),
        y ∈ interior (((↑) : closure (affineSpan ℝ S : Set E) → E) ⁻¹' S) ∧ (y : E) = x :=
  Iff.rfl
/-- Metric-ball characterization of `closedRelInterior`. -/
theorem mem_closedRelInterior_iff_exists_ball {S : Set E} {x : E} :
    x ∈ closedRelInterior S ↔
      x ∈ closure (affineSpan ℝ S : Set E) ∧
        ∃ r : ℝ, 0 < r ∧ Metric.ball x r ∩ closure (affineSpan ℝ S : Set E) ⊆ S := by
  constructor
  · rintro ⟨⟨y, hyM⟩, hyint, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hyint
    rcases hyint with ⟨r, hr, hball⟩
    exact ⟨hyM, r, hr, fun z ⟨hzb, hzM⟩ ↦
      hball (show (⟨z, hzM⟩ : closure (affineSpan ℝ S : Set E)) ∈ Metric.ball ⟨y, hyM⟩ r from hzb)⟩
  · rintro ⟨hxM, r, hr, hsub⟩
    refine ⟨⟨x, hxM⟩, ?_, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    exact ⟨r, hr, fun z hz ↦ hsub ⟨hz, z.property⟩⟩
theorem closedRelInterior_subset (S : Set E) : closedRelInterior S ⊆ S := by
  rintro x ⟨_, hy, rfl⟩; exact Set.mem_preimage.mp (interior_subset hy)
theorem interior_subset_closedRelInterior (S : Set E) : interior S ⊆ closedRelInterior S := by
  intro x hx
  have hxM : x ∈ closure (affineSpan ℝ S : Set E) :=
    subset_closure (subset_affineSpan ℝ S (interior_subset hx))
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
  rcases hx with ⟨r, hr, hball⟩
  exact mem_closedRelInterior_iff_exists_ball.mpr ⟨hxM, r, hr, fun _ hz ↦ hball hz.1⟩

/-- If `affineSpan ℝ S` is closed, `closedRelInterior S` equals `intrinsicInterior ℝ S`. -/
theorem closedRelInterior_eq_intrinsicInterior_of_isClosed {S : Set E}
    (hclosed : IsClosed (affineSpan ℝ S : Set E)) :
    closedRelInterior S = intrinsicInterior ℝ S := by
  ext x; rw [mem_closedRelInterior_iff_exists_ball, mem_intrinsicInterior]
  constructor
  · rintro ⟨hxM, r, hr, hsub⟩; rw [hclosed.closure_eq] at hxM hsub
    exact ⟨⟨x, hxM⟩, (mem_interior_iff_mem_nhds.mpr <| Metric.mem_nhds_iff.mpr
      ⟨r, hr, fun z hz ↦ hsub ⟨hz, z.property⟩⟩), rfl⟩
  · rintro ⟨⟨y, hy⟩, hyint, rfl⟩
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hyint
    rcases hyint with ⟨r, hr, hball⟩; rw [hclosed.closure_eq]
    exact ⟨hy, r, hr, fun z ⟨hzb, hzM⟩ ↦
      hball (show (⟨z, hzM⟩ : affineSpan ℝ S) ∈ Metric.ball ⟨y, hy⟩ r from hzb)⟩
/-- In finite dimensions, `closedRelInterior S = intrinsicInterior ℝ S`. -/
theorem closedRelInterior_eq_intrinsicInterior [FiniteDimensional ℝ E] (S : Set E) :
    closedRelInterior S = intrinsicInterior ℝ S :=
  closedRelInterior_eq_intrinsicInterior_of_isClosed (affineSpan ℝ S).isClosed_of_finiteDimensional

private lemma mem_closure_affineSpan_iff_sub_mem_topologicalClosure {S : Set E} {y : E}
    (hy : y ∈ S) (z : E) :
    z ∈ closure (affineSpan ℝ S : Set E) ↔
      z - y ∈ (Submodule.span ℝ ((fun w ↦ w - y) '' S)).topologicalClosure := by
  let V₀ : Submodule ℝ E := Submodule.span ℝ ((fun w ↦ w - y) '' S)
  have haff : (affineSpan ℝ S : Set E) = (Homeomorph.subRight y) ⁻¹' (V₀ : Set E) := by
    ext w; change w ∈ affineSpan ℝ S ↔ w - y ∈ V₀
    refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
    · let K : AffineSubspace ℝ E := AffineSubspace.mk' y V₀
      have hSK : S ⊆ (K : Set E) := fun u hu ↦ Submodule.subset_span ⟨u, hu, rfl⟩
      exact (affineSpan_le.mpr hSK) hw
    · have hsub : V₀ ≤ (affineSpan ℝ S).direction := Submodule.span_le.mpr <| by
        rintro _ ⟨u, hu, rfl⟩
        exact AffineSubspace.vsub_mem_direction
          (subset_affineSpan ℝ S hu) (subset_affineSpan ℝ S hy)
      simpa [vadd_eq_add, sub_add_cancel] using
        AffineSubspace.vadd_mem_of_mem_direction (hsub hw) (subset_affineSpan ℝ S hy)
  rw [haff, ← Homeomorph.preimage_closure, Set.mem_preimage]
  exact (Set.ext_iff.mp (Submodule.topologicalClosure_coe V₀) (z - y)).symm

/-- Taking the closure of a set preserves its closed affine hull. -/
theorem closure_affineSpan_closure_eq (S : Set E) :
    closure (affineSpan ℝ (closure S) : Set E) = closure (affineSpan ℝ S : Set E) := by
  refine le_antisymm ?_ (closure_mono (affineSpan_mono ℝ subset_closure))
  rcases S.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
  · simp
  · let K : AffineSubspace ℝ E :=
      AffineSubspace.mk' y (Submodule.span ℝ ((fun w ↦ w - y) '' S)).topologicalClosure
    have hK_eq : (K : Set E) = closure (affineSpan ℝ S : Set E) := by
      ext z; exact (mem_closure_affineSpan_iff_sub_mem_topologicalClosure hy z).symm
    have hK_closed : IsClosed (K : Set E) := by rw [hK_eq]; exact isClosed_closure
    have hcl : closure S ⊆ (K : Set E) := closure_minimal
      (by rw [hK_eq]; exact (subset_affineSpan ℝ S).trans subset_closure) hK_closed
    exact (closure_minimal (affineSpan_le.mpr hcl) hK_closed).trans (by rw [hK_eq])
private lemma closure_affineSpan_eq_of_closure_eq {S T : Set E} (h : closure S = closure T) :
    closure (affineSpan ℝ S : Set E) = closure (affineSpan ℝ T : Set E) := by
  rw [← closure_affineSpan_closure_eq S, h, closure_affineSpan_closure_eq T]

/-- Two subsets of a real normed space are **nearly equal** ($S \simeq T$) if they share the same
closure and the same relative interior `closedRelInterior` in their closed affine hull. -/
def IsNearlyEqual (S T : Set E) : Prop :=
  closure S = closure T ∧ closedRelInterior S = closedRelInterior T
theorem isNearlyEqual_def (S T : Set E) :
    IsNearlyEqual S T ↔ closure S = closure T ∧ closedRelInterior S = closedRelInterior T :=
  Iff.rfl
@[grind =] theorem isNearlyEqual_iff {S T : Set E} :
    IsNearlyEqual S T ↔ closure S = closure T ∧ closedRelInterior S = closedRelInterior T :=
  Iff.rfl
theorem IsNearlyEqual.refl (S : Set E) : IsNearlyEqual S S := ⟨rfl, rfl⟩
theorem IsNearlyEqual.symm {S T : Set E} (h : IsNearlyEqual S T) : IsNearlyEqual T S :=
  ⟨h.1.symm, h.2.symm⟩
theorem IsNearlyEqual.trans {S T U : Set E} (h1 : IsNearlyEqual S T) (h2 : IsNearlyEqual T U) :
    IsNearlyEqual S U := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
/-- In finite dimensions, `IsNearlyEqual S T` means equal closures and equal
`intrinsicInterior ℝ`. -/
theorem isNearlyEqual_iff_intrinsicInterior [FiniteDimensional ℝ E] {S T : Set E} :
    IsNearlyEqual S T ↔
      closure S = closure T ∧ intrinsicInterior ℝ S = intrinsicInterior ℝ T := by
  simp only [isNearlyEqual_iff, closedRelInterior_eq_intrinsicInterior]

private lemma closedRelInterior_eq_interior_of_univ {S : Set E}
    (h : closure (affineSpan ℝ S : Set E) = Set.univ) : closedRelInterior S = interior S := by
  ext x
  rw [mem_closedRelInterior_iff_exists_ball, mem_interior_iff_mem_nhds, Metric.mem_nhds_iff, h]
  simp

/-- In any real normed space, `IsNearlyEqual S T` implies `IsTopNearlyEqual S T`. -/
theorem IsNearlyEqual.isTopNearlyEqual {S T : Set E} (h : IsNearlyEqual S T) :
    IsTopNearlyEqual S T := by
  refine ⟨h.1, ?_⟩
  have hM := closure_affineSpan_eq_of_closure_eq h.1
  have hsub (U V : Set E)
      (hUV : closure (affineSpan ℝ U : Set E) = closure (affineSpan ℝ V : Set E))
      (hri : closedRelInterior U = closedRelInterior V) : interior U ⊆ interior V := fun x hx ↦ by
    have hU : closure (affineSpan ℝ U : Set E) = Set.univ := by
      rw [affineSpan_eq_top_of_nonempty_interior ⟨x, interior_mono (subset_convexHull ℝ U) hx⟩]
      simp
    have hV : closure (affineSpan ℝ V : Set E) = Set.univ := hUV.symm.trans hU
    rw [← closedRelInterior_eq_interior_of_univ hV, ← hri, closedRelInterior_eq_interior_of_univ hU]
    exact hx
  exact subset_antisymm (hsub S T hM h.2) (hsub T S hM.symm h.2.symm)
end NearlyEqual

section PennanenBrezisHaraux

/-- The range of a finite sum of operators is contained in the Minkowski sum of their ranges. -/
theorem operatorRange_opSum_subset_sum {ι α β : Type*} [AddCommMonoid β] (s : Finset ι)
    (A : ι → α → Set β) : operatorRange (opSum s A) ⊆ ∑ i ∈ s, operatorRange (A i) := by
  rintro y ⟨x, u, hu, rfl⟩
  exact (Set.mem_finsetSum s (fun i ↦ operatorRange (A i)) _).mpr ⟨u, fun hi ↦ ⟨x, hu _ hi⟩, rfl⟩

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma exists_lower_bound_opSum {s : Finset ι} {A : ι → H → Set H}
    (hrect : ∀ i ∈ s, IsRectangular (A i)) {x₀ : H} (hx₀ : x₀ ∈ effectiveDomain (opSum s A))
    {y : H} (hy : y ∈ ∑ i ∈ s, operatorRange (A i)) :
    ∃ M : ℝ, ∀ ⦃x u : H⦄, u ∈ opSum s A x → M ≤ ⟪x - x₀, u - y⟫_ℝ := by
  classical
  rcases hx₀ with ⟨_, v₀, hv₀, _⟩
  rcases (Set.mem_finsetSum s (fun i ↦ operatorRange (A i)) y).mp hy with ⟨yi, hyi, rfl⟩
  have hex : ∀ i : ι, ∃ M : ℝ, i ∈ s → ∀ ⦃x v : H⦄, v ∈ A i x → M ≤ ⟪x₀ - x, yi i - v⟫_ℝ :=
    fun i ↦ if hi : i ∈ s then
      let ⟨M, hM⟩ := hrect i hi ⟨v₀ i, hv₀ i hi⟩ (hyi hi); ⟨M, fun _ ↦ hM⟩
    else ⟨0, fun h ↦ absurd h hi⟩
  choose M hM using hex
  refine ⟨∑ i ∈ s, M i, fun x u hu ↦ ?_⟩
  rcases mem_opSum_iff.mp hu with ⟨ui, hui, rfl⟩
  have hsum : ⟪x - x₀, (∑ i ∈ s, ui i) - (∑ i ∈ s, yi i)⟫_ℝ =
      ∑ i ∈ s, ⟪x₀ - x, yi i - ui i⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, inner_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [show x - x₀ = -(x₀ - x) by abel, show ui i - yi i = -(yi i - ui i) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
  rw [hsum]; exact Finset.sum_le_sum fun i hi ↦ hM i hi (hui i hi)

private lemma exists_minty_reg [CompleteSpace H] {B : H → Set H} (hB : IsMaximalMonotone B)
    (y : H) {ε : ℝ} (hε : 0 < ε) : ∃ x u : H, u ∈ B x ∧ u + ε • x = y := by
  obtain ⟨x, hx⟩ := (hB.opSmul (inv_pos.mpr hε)).surjective_id_add (ε⁻¹ • y)
  rcases mem_opSmul_iff.mp hx with ⟨u, hu, heq⟩
  refine ⟨x, u, hu, ?_⟩
  have hsmul := congrArg (ε • ·) heq
  rw [smul_inv_smul₀ hε.ne', smul_sub, smul_inv_smul₀ hε.ne'] at hsmul
  rw [hsmul, sub_add_cancel]

private lemma baire_uniform_bound [CompleteSpace H] {V : Submodule ℝ H}
    (hV_closed : IsClosed (V : Set H)) {B : H → Set H} {x₀ y : H} {r : ℝ} (hr : 0 < r)
    (hcover : ∀ w : V, ‖w‖ < r →
      ∃ n : ℕ, ∀ ⦃x u : H⦄, u ∈ B x → ⟪x - x₀, (w : H) - (u - y)⟫_ℝ ≤ (n : ℝ)) :
    ∃ δ > 0, ∃ K : ℝ, ∀ v : V, ‖v‖ ≤ δ → ∀ ⦃x u : H⦄, u ∈ B x →
      ⟪x - x₀, (v : H) - (u - y)⟫_ℝ ≤ K := by
  have : CompleteSpace V := hV_closed.completeSpace_coe
  let F : ℕ → Set V := fun n ↦
    {w : V | ∀ ⦃x u : H⦄, u ∈ B x → ⟪x - x₀, (w : H) - (u - y)⟫_ℝ ≤ (n : ℝ)}
  have hF_closed : ∀ n : ℕ, IsClosed (F n) := fun n ↦ by
    have heq : F n =
        ⋂ p : graph B, {w : V | ⟪p.val.1 - x₀, (w : H) - (p.val.2 - y)⟫_ℝ ≤ (n : ℝ)} := by
      ext w; simp only [F, mem_iInter, Set.mem_ofPred_eq]
      exact ⟨fun h p ↦ h p.property, fun h x u hu ↦ h ⟨(x, u), hu⟩⟩
    rw [heq]; exact isClosed_iInter fun _ ↦ isClosed_le
      (continuous_const.inner (continuous_subtypeVal.sub continuous_const)) continuous_const
  let C : ℕ → Set V := fun n ↦ F n ∩ Metric.closedBall (0 : V) (r / 2)
  have hC_int : ∃ n₀ : ℕ, (interior (C n₀)).Nonempty := by
    by_contra hnone; push Not at hnone
    have hd_inter := dense_iInter_of_isOpen_nat (f := fun n ↦ (C n)ᶜ)
      (fun n ↦ ((hF_closed n).inter Metric.isClosed_closedBall).isOpen_compl)
      (fun n x ↦ by rw [closure_compl, hnone n]; exact Set.notMem_empty x)
    obtain ⟨w, hw_ball, hw_inter⟩ := hd_inter.inter_open_nonempty
      (Metric.ball (0 : V) (r / 2)) Metric.isOpen_ball ⟨0, Metric.mem_ball_self (by positivity)⟩
    have hw_lt : ‖w‖ < r := by
      have : ‖w‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hw_ball
      linarith
    obtain ⟨n, hn⟩ := hcover w hw_lt
    exact (mem_iInter.mp hw_inter n) ⟨hn, Metric.ball_subset_closedBall hw_ball⟩
  obtain ⟨n₀, w₀, hw₀_int⟩ := hC_int
  have hw₀_norm : ‖w₀‖ ≤ r / 2 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using (interior_subset hw₀_int).2
  obtain ⟨n₁, hn₁⟩ := hcover (-w₀) (by rw [norm_neg]; linarith)
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp <|
    mem_interior_iff_mem_nhds.mp (interior_mono inter_subset_left hw₀_int)
  refine ⟨ρ / 4, by positivity, ((n₀ : ℝ) + (n₁ : ℝ)) / 2, fun v hv x u hu ↦ ?_⟩
  have hv2 : w₀ + (2 : ℝ) • v ∈ Metric.ball w₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by positivity)]; linarith
  have h1 := hρ_ball hv2 hu; have h2 := hn₁ hu
  have halg : (v : H) - (u - y) = (1 / 2 : ℝ) •
      ((((w₀ + (2 : ℝ) • v : V) : H) - (u - y)) + (((-w₀ : V) : H) - (u - y))) := by
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Submodule.coe_neg]; module
  rw [halg, real_inner_smul_right, inner_add_right]; linarith

/-- **Pennanen / Brezis–Haraux closure theorem** (in arbitrary real Hilbert spaces):
$\overline{\mathrm{ran}(\sum_{i \in s} A_i)} = \overline{\sum_{i \in s} \mathrm{ran}(A_i)}$. -/
theorem closure_operatorRange_opSum_eq [CompleteSpace H] {s : Finset ι} {A : ι → H → Set H}
    (hmax : IsMaximalMonotone (opSum s A)) (hrect : ∀ i ∈ s, IsRectangular (A i)) :
    closure (operatorRange (opSum s A)) = closure (∑ i ∈ s, operatorRange (A i)) := by
  refine subset_antisymm (closure_mono (operatorRange_opSum_subset_sum s A))
    (closure_minimal (fun y hy ↦ ?_) isClosed_closure)
  obtain ⟨⟨x₀, u₀⟩, hu₀⟩ := hmax.graph_nonempty
  obtain ⟨M, hM⟩ := exists_lower_bound_opSum hrect ⟨u₀, hu₀⟩ hy
  rw [Metric.mem_closure_iff]; intro δ hδ
  have hseq : Tendsto (fun ε : ℝ ↦ ε ^ 2 * ‖x₀‖ ^ 2 - 2 * ε * M) (𝓝[>] 0) (𝓝 0) :=
    (show Tendsto (fun ε : ℝ ↦ ε ^ 2 * ‖x₀‖ ^ 2 - 2 * ε * M) (𝓝 0) (𝓝 0) by
      simpa using (by fun_prop : Continuous fun ε : ℝ ↦
        ε ^ 2 * ‖x₀‖ ^ 2 - 2 * ε * M).tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε_lt, hε_pos⟩ :=
    ((hseq.eventually (Iio_mem_nhds (sq_pos_of_pos hδ))).and self_mem_nhdsWithin).exists
  obtain ⟨x, u, hu, hux⟩ := exists_minty_reg hmax y hε_pos
  have hdiff : u - y = -(ε • x) := by rw [← hux]; abel
  have hbd := hM hu
  rw [hdiff, inner_neg_right, real_inner_smul_right, inner_sub_left,
    real_inner_self_eq_norm_sq] at hbd
  have hcs : ⟪x₀, x⟫_ℝ ≤ ‖x₀‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm x₀ x)
  have hnorm_sq : (ε * ‖x‖) ^ 2 ≤ ε ^ 2 * ‖x₀‖ ^ 2 - 2 * ε * M := by
    nlinarith [sq_nonneg (‖x₀‖ - ‖x‖)]
  refine ⟨u, ⟨x, hu⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hε_pos.le]
  exact lt_of_pow_lt_pow_left₀ 2 hδ.le (lt_of_le_of_lt hnorm_sq hε_lt)

/-- **Pennanen / Brezis–Haraux relative-interior inclusion** (in arbitrary real Hilbert spaces):
$\mathrm{ri}\bigl(\sum_{i \in s} \mathrm{ran}(A_i)\bigr) \subseteq
  \mathrm{ran}\bigl(\sum_{i \in s} A_i\bigr)$. -/
theorem closedRelInterior_sum_subset_operatorRange_opSum [CompleteSpace H] {s : Finset ι}
    {A : ι → H → Set H} (hmax : IsMaximalMonotone (opSum s A))
    (hrect : ∀ i ∈ s, IsRectangular (A i)) :
    closedRelInterior (∑ i ∈ s, operatorRange (A i)) ⊆ operatorRange (opSum s A) := by
  set S : Set H := ∑ i ∈ s, operatorRange (A i)
  intro y hy
  have hyS : y ∈ S := closedRelInterior_subset S hy
  obtain ⟨_, r, hr, hball⟩ := mem_closedRelInterior_iff_exists_ball.mp hy
  obtain ⟨⟨x₀, u₀⟩, hu₀⟩ := hmax.graph_nonempty
  let V₀ : Submodule ℝ H := Submodule.span ℝ ((fun w ↦ w - y) '' S)
  let V : Submodule ℝ H := V₀.topologicalClosure
  obtain ⟨δ, hδ_pos, K, hbound_ball⟩ :=
    baire_uniform_bound (B := opSum s A) (x₀ := x₀) (y := y)
      (Submodule.isClosed_topologicalClosure V₀) hr fun w hwnorm ↦ by
        have hwy_M : (w : H) + y ∈ closure (affineSpan ℝ S : Set H) := by
          rw [mem_closure_affineSpan_iff_sub_mem_topologicalClosure hyS, add_sub_cancel_right]
          exact w.property
        have hwy_ball : (w : H) + y ∈ Metric.ball y r := by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right]; exact hwnorm
        obtain ⟨M, hM⟩ := exists_lower_bound_opSum hrect ⟨u₀, hu₀⟩ (hball ⟨hwy_ball, hwy_M⟩)
        obtain ⟨n, hn⟩ := exists_nat_ge (-M)
        refine ⟨n, fun x u hu ↦ ?_⟩
        rw [show ⟪x - x₀, (w : H) - (u - y)⟫_ℝ = -⟪x - x₀, u - ((w : H) + y)⟫_ℝ by
          rw [← inner_neg_right, show -(u - ((w : H) + y)) = (w : H) - (u - y) by abel]]
        linarith [hM hu]
  let eps : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have heps_pos : ∀ k : ℕ, 0 < eps k := fun k ↦ by positivity
  have heps_le : ∀ k : ℕ, eps k ≤ 1 := fun k ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  choose xs us hus hux using fun k : ℕ ↦ exists_minty_reg hmax y (heps_pos k)
  let B : ℝ := max 0 ((K + δ * ‖x₀‖ + (1 / 4 : ℝ) * ‖x₀‖ ^ 2) / δ)
  have hxs_bdd : ∀ k : ℕ, ‖xs k‖ ≤ B := fun k ↦ by
    have hux_sub : eps k • xs k = -(us k - y) := by rw [← hux k]; abel
    have hxs_V : xs k ∈ V := by
      have h1 : us k - y ∈ V := V₀.le_topologicalClosure
        (Submodule.subset_span ⟨us k, operatorRange_opSum_subset_sum s A ⟨xs k, hus k⟩, rfl⟩)
      have h3 := V.smul_mem (eps k)⁻¹ (hux_sub ▸ V.neg_mem h1)
      rwa [inv_smul_smul₀ (heps_pos k).ne'] at h3
    by_cases hx0 : xs k = 0
    · rw [hx0, norm_zero]; exact le_max_left _ _
    · have hnorm_pos : 0 < ‖xs k‖ := norm_pos_iff.mpr hx0
      let v : V := ⟨(δ / ‖xs k‖) • xs k, V.smul_mem _ hxs_V⟩
      have hv_norm : ‖v‖ ≤ δ := by
        change ‖(δ / ‖xs k‖) • xs k‖ ≤ δ
        rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hnorm_pos.ne']
      have hmain := hbound_ball v hv_norm (hus k)
      rw [show (v : H) - (us k - y) = (v : H) + eps k • xs k by rw [sub_eq_add_neg, ← hux_sub],
        inner_add_right, inner_sub_left, inner_sub_left] at hmain
      have hxv : ⟪xs k, (v : H)⟫_ℝ = δ * ‖xs k‖ := by
        change ⟪xs k, (δ / ‖xs k‖) • xs k⟫_ℝ = δ * ‖xs k‖
        rw [real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      have hx0v : ⟪x₀, (v : H)⟫_ℝ ≤ δ * ‖x₀‖ := by
        have := (le_abs_self _).trans (abs_real_inner_le_norm x₀ (v : H))
        have hv' : ‖(v : H)‖ ≤ δ := hv_norm; nlinarith [norm_nonneg x₀]
      have hquad : ⟪x₀, xs k⟫_ℝ - ‖xs k‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖x₀‖ ^ 2 := by
        have := (le_abs_self _).trans (abs_real_inner_le_norm x₀ (xs k))
        nlinarith [sq_nonneg (‖xs k‖ - (1 / 2 : ℝ) * ‖x₀‖)]
      have heps_quad : eps k * (⟪x₀, xs k⟫_ℝ - ‖xs k‖ ^ 2) ≤ (1 / 4 : ℝ) * ‖x₀‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left hquad (heps_pos k).le).trans
          (by nlinarith [heps_le k, sq_nonneg ‖x₀‖])
      rw [hxv, show ⟪xs k, eps k • xs k⟫_ℝ = eps k * ‖xs k‖ ^ 2 by
          rw [real_inner_smul_right, real_inner_self_eq_norm_sq],
        real_inner_smul_right x₀ (xs k) (eps k)] at hmain
      exact le_trans ((le_div_iff₀ hδ_pos).mpr (by linarith)) (le_max_right _ _)
  obtain ⟨-, ⟨xbar, -, rfl⟩, φ, hφ, hweak⟩ := TauCeti.isSeqCompact_toWeakSpace_of_isCompact
    (TauCeti.isCompact_toWeakSpace_closedBall
      (TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := ℝ)) (0 : H) B)
    (fun k ↦ mem_image_of_mem _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hxs_bdd k))
  have hus_lim : Tendsto us atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (by
      simpa using ((by simpa [eps, one_div] using
        tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) :
        Tendsto eps atTop (𝓝 0)).mul_const B))
    rw [show us k - y = -(eps k • xs k) by rw [← hux k]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg (heps_pos k).le]
    exact mul_le_mul_of_nonneg_left (hxs_bdd k) (heps_pos k).le
  exact ⟨xbar, hmax.mem_of_tendsto_toWeakSpace_of_tendsto hweak
    (hus_lim.comp hφ.tendsto_atTop) (fun k ↦ hus (φ k))⟩

/-- **Unconditional Pennanen / Brezis–Haraux theorem** (in arbitrary real Hilbert spaces):
$\mathrm{ran}\bigl(\sum_{i \in s} A_i\bigr) \simeq \sum_{i \in s} \mathrm{ran}(A_i)$. -/
theorem isNearlyEqual_operatorRange_opSum [CompleteSpace H] {s : Finset ι} {A : ι → H → Set H}
    (hmax : IsMaximalMonotone (opSum s A)) (hrect : ∀ i ∈ s, IsRectangular (A i)) :
    IsNearlyEqual (operatorRange (opSum s A)) (∑ i ∈ s, operatorRange (A i)) := by
  have hcl := closure_operatorRange_opSum_eq hmax hrect
  have hsub := operatorRange_opSum_subset_sum s A
  have hM := closure_affineSpan_eq_of_closure_eq hcl
  refine ⟨hcl, subset_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)⟩
  · obtain ⟨hxM, r, hr, hball⟩ := mem_closedRelInterior_iff_exists_ball.mp hx
    exact mem_closedRelInterior_iff_exists_ball.mpr
      ⟨hM ▸ hxM, r, hr, fun z ⟨hzb, hzM⟩ ↦ hsub (hball ⟨hzb, hM.symm ▸ hzM⟩)⟩
  · obtain ⟨hxM, r, hr, hball⟩ := mem_closedRelInterior_iff_exists_ball.mp hx
    refine mem_closedRelInterior_iff_exists_ball.mpr ⟨hM.symm ▸ hxM, r, hr, fun z ⟨hzb, hzM⟩ ↦ ?_⟩
    obtain ⟨r', hr', hball'⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hzb)
    exact closedRelInterior_sum_subset_operatorRange_opSum hmax hrect <|
      mem_closedRelInterior_iff_exists_ball.mpr
        ⟨hM ▸ hzM, r', hr', fun w ⟨hwb, hwM⟩ ↦ hball ⟨hball' hwb, hwM⟩⟩

/-- **Topological Pennanen / Brezis–Haraux theorem**: equal closures and equal interiors. -/
theorem isTopNearlyEqual_operatorRange_opSum [CompleteSpace H] {s : Finset ι} {A : ι → H → Set H}
    (hmax : IsMaximalMonotone (opSum s A)) (hrect : ∀ i ∈ s, IsRectangular (A i)) :
    IsTopNearlyEqual (operatorRange (opSum s A)) (∑ i ∈ s, operatorRange (A i)) :=
  (isNearlyEqual_operatorRange_opSum hmax hrect).isTopNearlyEqual

/-- **Finite-dimensional Pennanen / Brezis–Haraux intrinsic interior theorem**. -/
theorem intrinsicInterior_operatorRange_opSum_eq [CompleteSpace H] [FiniteDimensional ℝ H]
    {s : Finset ι} {A : ι → H → Set H} (hmax : IsMaximalMonotone (opSum s A))
    (hrect : ∀ i ∈ s, IsRectangular (A i)) :
    intrinsicInterior ℝ (operatorRange (opSum s A)) =
      intrinsicInterior ℝ (∑ i ∈ s, operatorRange (A i)) :=
  (isNearlyEqual_iff_intrinsicInterior.mp (isNearlyEqual_operatorRange_opSum hmax hrect)).2
end PennanenBrezisHaraux

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

/-- Counterclockwise $\pi/2$ rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90Fun (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
theorem rot90Fun_def (x : EuclideanSpace ℝ (Fin 2)) :
    rot90Fun x = WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0] := rfl
@[simp] theorem rot90Fun_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    (rot90Fun x).ofLp 0 = -(x.ofLp 1) := rfl
@[simp] theorem rot90Fun_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    (rot90Fun x).ofLp 1 = x.ofLp 0 := rfl

private lemma inner_fin2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_rot90Fun (x : EuclideanSpace ℝ (Fin 2)) : ‖rot90Fun x‖ = ‖x‖ := by
  have hsq : ‖rot90Fun x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_fin2, inner_fin2]
    simp; ring
  nlinarith [norm_nonneg (rot90Fun x), norm_nonneg x]

/-- The $\pi/2$ rotation is maximally monotone on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isMaximalMonotone_ofFun_rot90Fun : IsMaximalMonotone (ofFun rot90Fun) := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := rot90Fun
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> [ (simp [rot90Fun]; ring); simp [rot90Fun] ]
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp [rot90Fun] }
  let S := L.mkContinuous 1 fun x ↦ by simp [L, norm_rot90Fun]
  exact isMaximalMonotone_ofFun_continuousLinearMap (S := S) fun x ↦ by
    change 0 ≤ ⟪x, rot90Fun x⟫_ℝ; rw [inner_fin2]; simp; linarith

/-- The $\pi/2$ rotation is NOT rectangular. -/
theorem not_isRectangular_ofFun_rot90Fun : ¬ IsRectangular (ofFun rot90Fun) := by
  intro hrect
  have hu : (0 : EuclideanSpace ℝ (Fin 2)) ∈ operatorRange (ofFun rot90Fun) :=
    ⟨0, by rw [mem_ofFun_iff]; ext i; fin_cases i <;> simp [rot90Fun]⟩
  obtain ⟨M, hM⟩ := hrect ⟨rot90Fun (WithLp.toLp 2 ![1, 0]), rfl⟩ hu
  have hineq := hM (y := WithLp.toLp 2 ![0, M - 1]) rfl
  rw [inner_fin2] at hineq
  change M ≤ (1 - 0) * (0 - -(M - 1)) + (0 - (M - 1)) * (0 - 0) at hineq
  linarith

/-- The Fitzpatrick function of `ofFun rot90Fun` attains `⊤` at `((1, 0), (0, 0))`. -/
theorem fitzpatrick_rot90Fun_eq_top :
    fitzpatrick (ofFun rot90Fun) (WithLp.toLp 2 ![1, 0]) 0 = ⊤ := by
  by_contra hne
  have hbot : fitzpatrick (ofFun rot90Fun) (WithLp.toLp 2 ![1, 0]) 0 ≠ ⊥ :=
    fitzpatrick_ne_bot ⟨(0, rot90Fun 0), mem_graph_iff.mpr rfl⟩ _ _
  set C : ℝ := (fitzpatrick (ofFun rot90Fun) (WithLp.toLp 2 ![1, 0]) 0).toReal
  have hle : ((⟪WithLp.toLp 2 ![1, 0], rot90Fun (WithLp.toLp 2 ![0, -(C + 1)])⟫_ℝ +
      ⟪WithLp.toLp 2 ![0, -(C + 1)], (0 : EuclideanSpace ℝ (Fin 2))⟫_ℝ -
      ⟪WithLp.toLp 2 ![0, -(C + 1)], rot90Fun (WithLp.toLp 2 ![0, -(C + 1)])⟫_ℝ : ℝ) : EReal) ≤
      (C : EReal) := by
    rw [show (C : EReal) = _ from EReal.coe_toReal hne hbot]
    exact le_fitzpatrick (A := ofFun rot90Fun) (y := WithLp.toLp 2 ![0, -(C + 1)]) rfl
  have hr := EReal.coe_le_coe_iff.mp hle
  rw [inner_zero_right, inner_fin2, inner_fin2] at hr
  change 1 * (-(-(C + 1))) + 0 * 0 + 0 - (0 * (-(-(C + 1))) + -(C + 1) * 0) ≤ C at hr
  linarith

/-- The $\pi/2$ rotation is NOT paramonotone. -/
theorem not_isParamonotone_ofFun_rot90Fun : ¬ IsParamonotone (ofFun rot90Fun) := by
  intro hp
  have h0 : rot90Fun 0 = 0 := by ext i; fin_cases i <;> simp [rot90Fun]
  have hinner :
      ⟪WithLp.toLp 2 ![1, 0] - 0, rot90Fun (WithLp.toLp 2 ![1, 0]) - rot90Fun 0⟫_ℝ = 0 := by
    rw [sub_zero, h0, sub_zero, inner_fin2]; change 1 * (-0) + 0 * 1 = 0; ring
  have hmem := (hp.2 (x := WithLp.toLp 2 ![1, 0]) (y := 0) rfl rfl hinner).1
  rw [mem_ofFun_iff, h0] at hmem
  have h1 : (0 : ℝ) = (1 : ℝ) := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z.ofLp 1) hmem
  norm_num at h1

theorem not_isKCyclicallyMonotone_three_ofFun_rot90Fun :
    ¬ IsKCyclicallyMonotone 3 (ofFun rot90Fun) :=
  fun h3 ↦ not_isRectangular_ofFun_rot90Fun (h3.isRectangular le_rfl)
theorem not_isCyclicallyMonotone_ofFun_rot90Fun : ¬ IsCyclicallyMonotone (ofFun rot90Fun) :=
  fun hc ↦ not_isKCyclicallyMonotone_three_ofFun_rot90Fun (hc 3 (by omega))
theorem not_hasParamonotoneResolvent_resolvent_rot90Fun :
    ¬ HasParamonotoneResolvent (resolvent (ofFun rot90Fun) 1) := by
  rw [← isMaximalMonotone_ofFun_rot90Fun.isParamonotone_iff_hasParamonotoneResolvent_resolvent
    one_pos]
  exact not_isParamonotone_ofFun_rot90Fun

/-- Positive non-vacuity witness on any nontrivial real inner product space `H`. -/
theorem exists_nontrivial_fitzpatrick_witness (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] :
    ∃ A : H → Set H, IsMaximalMonotone A ∧ IsRectangular A ∧ IsParamonotone A ∧
      IsCyclicallyMonotone A ∧ ∃ x u : H, x ≠ 0 ∧ fitzpatrick A x u = (⟪x, u⟫_ℝ : EReal) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  exact ⟨ofFun id, isMaximalMonotone_ofFun_id, isRectangular_ofFun_id, isParamonotone_ofFun_id,
    isCyclicallyMonotone_ofFun_id, x, x, hx, isSetMonotone_ofFun_id.fitzpatrick_eq_inner_of_mem rfl⟩

/-- Separation witness on `EuclideanSpace ℝ (Fin 2)`: maximally monotone, yet neither
rectangular, paramonotone, $3$-cyclically monotone, nor cyclically monotone. -/
theorem exists_isMaximalMonotone_not_rectangular_paramonotone_cyclic :
    ∃ A : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)),
      IsMaximalMonotone A ∧ ¬ IsRectangular A ∧ ¬ IsParamonotone A ∧
        ¬ IsKCyclicallyMonotone 3 A ∧ ¬ IsCyclicallyMonotone A :=
  ⟨ofFun rot90Fun, isMaximalMonotone_ofFun_rot90Fun, not_isRectangular_ofFun_rot90Fun,
    not_isParamonotone_ofFun_rot90Fun, not_isKCyclicallyMonotone_three_ofFun_rot90Fun,
    not_isCyclicallyMonotone_ofFun_rot90Fun⟩

/-- Positive and negative witnesses for `HasParamonotoneResolvent`. -/
theorem exists_hasParamonotoneResolvent_and_neg :
    (∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), HasParamonotoneResolvent T) ∧
      (∃ T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ¬ HasParamonotoneResolvent T) :=
  ⟨⟨id, fun _ _ _ ↦ ⟨by simp, by simp⟩⟩,
    ⟨resolvent (ofFun rot90Fun) 1, not_hasParamonotoneResolvent_resolvent_rot90Fun⟩⟩

/-- Positive witness for `IsNearlyEqual` (and `IsTopNearlyEqual`): `Metric.ball 0 1` and
`Metric.closedBall 0 1` are distinct yet nearly equal on any nontrivial real normed space. -/
theorem isNearlyEqual_ball_closedBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    IsNearlyEqual (Metric.ball (0 : E) 1) (Metric.closedBall (0 : E) 1) ∧
      Metric.ball (0 : E) 1 ≠ Metric.closedBall (0 : E) 1 := by
  have hcl : closure (Metric.ball (0 : E) 1) = closure (Metric.closedBall (0 : E) 1) := by
    rw [closure_ball _ one_ne_zero, Metric.isClosed_closedBall.closure_eq]
  have hb_univ : closure (affineSpan ℝ (Metric.ball (0 : E) 1) : Set E) = Set.univ := by
    rw [Metric.isOpen_ball.affineSpan_eq_top ⟨0, Metric.mem_ball_self one_pos⟩]; simp
  have hcb_univ := (closure_affineSpan_eq_of_closure_eq hcl).symm.trans hb_univ
  refine ⟨⟨hcl, by rw [closedRelInterior_eq_interior_of_univ hb_univ,
      closedRelInterior_eq_interior_of_univ hcb_univ, Metric.isOpen_ball.interior_eq,
      interior_closedBall _ one_ne_zero]⟩, fun heq ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hu : ‖‖v‖⁻¹ • v‖ = 1 := by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hmem : ‖v‖⁻¹ • v ∈ Metric.ball (0 : E) 1 :=
    heq ▸ (by simp [Metric.mem_closedBall, dist_zero_right, hu] : ‖v‖⁻¹ • v ∈ Metric.closedBall 0 1)
  rw [Metric.mem_ball, dist_zero_right, hu] at hmem; linarith

/-- Negative witness for `IsNearlyEqual` and `IsTopNearlyEqual` on any nontrivial real normed
space: `{0}` and `Set.univ` are not nearly equal. -/
theorem not_isNearlyEqual_singleton_univ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] :
    ¬ IsNearlyEqual ({0} : Set E) Set.univ ∧ ¬ IsTopNearlyEqual ({0} : Set E) Set.univ := by
  have hne : closure ({0} : Set E) ≠ closure (Set.univ : Set E) := fun h ↦ by
    rw [isClosed_singleton.closure_eq, closure_univ] at h
    obtain ⟨v, hv⟩ := exists_ne (0 : E); exact hv (h ▸ Set.mem_univ v : v ∈ ({0} : Set E))
  exact ⟨fun h ↦ hne h.1, fun h ↦ hne h.1⟩
end Witnesses

end MonotoneOperator
