module

public import PaperLib.Topology.LocallyCompactGroupLie.DirectIntegral
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Quotient Unitary Induction Spaces and Dense Extension

This module defines unitary characters (`ContRepresentation.IsUnitaryChar`), right-coset
translations and right-invariant Borel quotient measures on $R \backslash G$
(`ContRepresentation.HasRightInvariantQuotientMeasure`), the locally constant compactly supported
equivariant function space $C_c^\infty(R \backslash G, \chi)$
(`ContRepresentation.compactEquivSmoothSubmodule`), its Hilbert-space completion
$L^2(R \backslash G, \chi)$ (`ContRepresentation.UnitaryIndSpace`), the right-translation unitary
representation `ContRepresentation.unitaryIndRep`, the dense-subspace unitary extension theorem
(`ContRepresentation.unitaryIndRep_isUnitarilyEquiv_of_dense_isometry`), and measure-scaling
invariance (`ContRepresentation.unitaryIndRep_isUnitarilyEquiv_of_smul`).

## Main declarations

* `ContRepresentation.IsUnitaryChar`, `ContRepresentation.rightCosetMul`,
  `ContRepresentation.rightCosetHomeomorph`, `ContRepresentation.isOpenQuotientMap_rightCosetMk`,
  `ContRepresentation.t2Space_rightCoset_of_isClosed`,
  `ContRepresentation.HasRightInvariantQuotientMeasure`.
* `ContRepresentation.compactEquivSmoothSubmodule`, `ContRepresentation.UnitaryIndSpace`,
  `ContRepresentation.unitaryIndOfSmooth`, `ContRepresentation.unitaryIndRep`,
  `ContRepresentation.isUnitary_unitaryIndRep`.
* `ContRepresentation.unitaryIndRep_isUnitarilyEquiv_of_dense_isometry`,
  `ContRepresentation.unitaryIndRep_isUnitarilyEquiv_of_smul`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ComplexConjugate
open scoped ENNReal NNReal Pointwise InnerProductSpace

namespace ContRepresentation

universe u v
/-! ### Unitary characters, right-coset quotients, and $C_c^\infty(R \backslash G, \chi)$ -/

section Definitions

/-- A group homomorphism $\chi : R \to \mathbb{C}$ is a **unitary character** if it is continuous
and takes values on the unit circle. -/
def IsUnitaryChar {R : Type*} [Group R] [TopologicalSpace R] (χ : R →* ℂ) : Prop :=
  Continuous χ ∧ ∀ r : R, ‖χ r‖ = 1

/-- Definitional characterization of `IsUnitaryChar`. -/
lemma isUnitaryChar_def {R : Type*} [Group R] [TopologicalSpace R] (χ : R →* ℂ) :
    IsUnitaryChar χ = (Continuous χ ∧ ∀ r : R, ‖χ r‖ = 1) := rfl

/-- Equivalence characterization of `IsUnitaryChar`. -/
@[simp, grind =]
theorem isUnitaryChar_iff {R : Type*} [Group R] [TopologicalSpace R] (χ : R →* ℂ) :
    IsUnitaryChar χ ↔ Continuous χ ∧ ∀ r : R, ‖χ r‖ = 1 := Iff.rfl

/-- The trivial character $r \mapsto 1$ is unitary. -/
theorem isUnitaryChar_one (R : Type*) [Group R] [TopologicalSpace R] :
    IsUnitaryChar (1 : R →* ℂ) :=
  ⟨continuous_const, fun _ ↦ by simp⟩

/-- A unitary character satisfies $\overline{\chi(r)} \chi(r) = 1$. -/
theorem IsUnitaryChar.conj_mul_self {R : Type*} [Group R] [TopologicalSpace R] {χ : R →* ℂ}
    (hχ : IsUnitaryChar χ) (r : R) : conj (χ r) * χ r = 1 := by
  have h1 : conj (χ r) * χ r = (‖χ r‖ ^ 2 : ℝ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, hχ.2 r, one_pow, Complex.ofReal_one]

section RightCoset

variable {G : Type u} [Group G]

/-- Right translation on the right-coset quotient $R \backslash G$ sending $R x \mapsto R (x g)$. -/
def rightCosetMul (R : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel R) → Quotient (QuotientGroup.rightRel R) :=
  Quotient.map' (fun x ↦ x * g) fun a b hab ↦ by
    change QuotientGroup.rightRel R a b at hab
    rw [QuotientGroup.rightRel_apply] at hab ⊢
    rwa [show b * g * (a * g)⁻¹ = b * a⁻¹ by group]

/-- Definitional evaluation of `rightCosetMul` on a quotient class. -/
@[simp, grind =]
theorem rightCosetMul_mk (R : Subgroup G) (g x : G) :
    rightCosetMul R g (Quotient.mk'' x) = Quotient.mk'' (x * g) := rfl

/-- Right translation by $1$ on $R \backslash G$ is the identity. -/
@[simp]
theorem rightCosetMul_one (R : Subgroup G) : rightCosetMul R (1 : G) = id := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => simp [rightCosetMul_mk]

/-- Composition of right translations on $R \backslash G$. -/
theorem rightCosetMul_mul (R : Subgroup G) (g₁ g₂ : G)
    (q : Quotient (QuotientGroup.rightRel R)) :
    rightCosetMul R g₂ (rightCosetMul R g₁ q) = rightCosetMul R (g₁ * g₂) q := by
  induction q using Quotient.inductionOn with
  | h x => simp [rightCosetMul_mk, mul_assoc]

end RightCoset

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Right translation `rightCosetMul R g` as a homeomorphism of $R \backslash G$. -/
def rightCosetHomeomorph [IsTopologicalGroup G] (R : Subgroup G) (g : G) :
    Quotient (QuotientGroup.rightRel R) ≃ₜ Quotient (QuotientGroup.rightRel R) where
  toFun := rightCosetMul R g
  invFun := rightCosetMul R g⁻¹
  left_inv q := by rw [rightCosetMul_mul, mul_inv_cancel, rightCosetMul_one]; rfl
  right_inv q := by rw [rightCosetMul_mul, inv_mul_cancel, rightCosetMul_one]; rfl
  continuous_toFun :=
    (continuous_quotient_mk'.comp (continuous_mul_const g)).quotient_lift _
  continuous_invFun :=
    (continuous_quotient_mk'.comp (continuous_mul_const g⁻¹)).quotient_lift _

/-- Evaluation of `rightCosetHomeomorph` agrees with `rightCosetMul`. -/
@[simp, grind =]
theorem rightCosetHomeomorph_apply [IsTopologicalGroup G] (R : Subgroup G) (g : G)
    (q : Quotient (QuotientGroup.rightRel R)) :
    rightCosetHomeomorph R g q = rightCosetMul R g q := rfl

/-- The quotient projection $G \to R \backslash G$ is an open quotient map. -/
theorem isOpenQuotientMap_rightCosetMk [IsTopologicalGroup G] (R : Subgroup G) :
    IsOpenQuotientMap (Quotient.mk'' : G → Quotient (QuotientGroup.rightRel R)) := by
  refine ⟨Quotient.mk''_surjective, continuous_quotient_mk', fun U hU ↦ ?_⟩
  rw [isOpen_coinduced]
  have hpre : (Quotient.mk' (s := QuotientGroup.rightRel R) :
      G → Quotient (QuotientGroup.rightRel R)) ⁻¹'
      (Quotient.mk'' '' U) = ⋃ r : R, (Homeomorph.mulLeft r.val) '' U := by
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Homeomorph.coe_mulLeft]
    refine ⟨fun ⟨u, hu, hgu⟩ ↦ ?_, fun ⟨r, u, hu, hru⟩ ↦ ?_⟩
    · refine ⟨⟨g * u⁻¹, QuotientGroup.rightRel_apply.mp (Quotient.exact' hgu)⟩,
        u, hu, inv_mul_cancel_right g u⟩
    · refine ⟨u, hu, Quotient.sound' (QuotientGroup.rightRel_apply.mpr ?_)⟩
      rw [← hru, mul_inv_cancel_right]
      exact r.property
  rw [hpre]
  exact isOpen_iUnion fun r ↦ (Homeomorph.mulLeft r.val).isOpenMap U hU

/-- A Borel measure $\nu$ on $R \backslash G$ is a **right-invariant quotient measure** if it is
nonzero, finite on compact sets, and invariant under right translation by every $g \in G$. -/
def HasRightInvariantQuotientMeasure (R : Subgroup G)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) : Prop :=
  ν ≠ 0 ∧ IsFiniteMeasureOnCompacts ν ∧
    ∀ g : G, Measure.map (rightCosetMul R g) ν = ν

/-- Definitional characterization of `HasRightInvariantQuotientMeasure`. -/
lemma hasRightInvariantQuotientMeasure_def (R : Subgroup G)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) :
    HasRightInvariantQuotientMeasure R ν =
      (ν ≠ 0 ∧ IsFiniteMeasureOnCompacts ν ∧
        ∀ g : G, Measure.map (rightCosetMul R g) ν = ν) := rfl

/-- Equivalence characterization of `HasRightInvariantQuotientMeasure`. -/
@[simp, grind =]
theorem hasRightInvariantQuotientMeasure_iff (R : Subgroup G)
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) :
    HasRightInvariantQuotientMeasure R ν ↔
      ν ≠ 0 ∧ IsFiniteMeasureOnCompacts ν ∧
        ∀ g : G, Measure.map (rightCosetMul R g) ν = ν := Iff.rfl

/-- The $\mathbb{C}$-vector space $C_c^\infty(R \backslash G, \chi)$ of locally constant functions
$f : G \to \mathbb{C}$ satisfying $f(r g) = \chi(r) f(g)$ for all $r \in R$ with compact
support modulo $R$ ($\mathrm{supp}(f) \subseteq R \cdot C$ for some compact $C \subseteq G$). -/
def compactEquivSmoothSubmodule (R : Subgroup G) (χ : R →* ℂ) :
    Submodule ℂ (G → ℂ) where
  carrier :=
    {f : G → ℂ | IsLocallyConstant f ∧
      (∀ (r : R) (g : G), f ((r : G) * g) = χ r * f g) ∧
      ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (R : Set G) * C}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ ↦ by simp, ∅, isCompact_empty, by simp⟩
  add_mem' := fun ⟨hlc₁, hL₁, C₁, hC₁, hs₁⟩
      ⟨hlc₂, hL₂, C₂, hC₂, hs₂⟩ ↦
    ⟨hlc₁.add hlc₂,
      fun r g ↦ by simp only [Pi.add_apply, hL₁ r g, hL₂ r g, mul_add],
      C₁ ∪ C₂, hC₁.union hC₂,
      (Function.support_add _ _).trans
        (by rw [Set.mul_union]; exact Set.union_subset_union hs₁ hs₂)⟩
  smul_mem' c _ := fun ⟨hlc, hL, C, hC, hs⟩ ↦
    ⟨hlc.comp (c • ·), fun r g ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, hL r g]; ring,
      C, hC, fun _ hg ↦ hs fun hfg ↦ hg (by simp [hfg])⟩

/-- Carrier characterization of `compactEquivSmoothSubmodule`. -/
lemma compactEquivSmoothSubmodule_def (R : Subgroup G) (χ : R →* ℂ) :
    (compactEquivSmoothSubmodule R χ : Set (G → ℂ)) =
      {f : G → ℂ | IsLocallyConstant f ∧
        (∀ (r : R) (g : G), f ((r : G) * g) = χ r * f g) ∧
        ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (R : Set G) * C} := rfl

/-- Membership criterion for `compactEquivSmoothSubmodule R χ`. -/
@[simp, grind =]
theorem mem_compactEquivSmoothSubmodule_iff {R : Subgroup G} {χ : R →* ℂ} {f : G → ℂ} :
    f ∈ compactEquivSmoothSubmodule R χ ↔
      IsLocallyConstant f ∧
      (∀ (r : R) (g : G), f ((r : G) * g) = χ r * f g) ∧
      ∃ C : Set G, IsCompact C ∧ Function.support f ⊆ (R : Set G) * C := Iff.rfl

/-- Right translation preserves `compactEquivSmoothSubmodule R χ`. -/
theorem rightTranslate_mem_compactEquivSmoothSubmodule [IsTopologicalGroup G]
    {R : Subgroup G} {χ : R →* ℂ} {f : G → ℂ}
    (hf : f ∈ compactEquivSmoothSubmodule R χ) (g₀ : G) :
    (fun g ↦ f (g * g₀)) ∈ compactEquivSmoothSubmodule R χ := by
  obtain ⟨hlc, hL, C, hC, hs⟩ := mem_compactEquivSmoothSubmodule_iff.mp hf
  refine ⟨hlc.comp_continuous (continuous_mul_const g₀),
    fun r g ↦ by dsimp only; rw [mul_assoc, hL],
    (· * g₀⁻¹) '' C, hC.image (continuous_mul_const g₀⁻¹), fun g hg ↦ ?_⟩
  obtain ⟨r, hr, c, hc, hrc⟩ := hs hg
  refine ⟨r, hr, c * g₀⁻¹, ⟨c, hc, rfl⟩, ?_⟩
  have hrc' : r * c = g * g₀ := hrc
  calc r * (c * g₀⁻¹) = (r * c) * g₀⁻¹ := (mul_assoc _ _ _).symm
    _ = (g * g₀) * g₀⁻¹ := by rw [hrc']
    _ = g := by group

/-- Right translation as a $\mathbb{C}$-linear equivalence on $C_c^\infty(R \backslash G, \chi)$. -/
def compactEquivSmoothRightLinearEquiv [IsTopologicalGroup G] (R : Subgroup G)
    (χ : R →* ℂ) (g₀ : G) :
    compactEquivSmoothSubmodule R χ ≃ₗ[ℂ] compactEquivSmoothSubmodule R χ where
  toFun f := ⟨fun g ↦ f.val (g * g₀), rightTranslate_mem_compactEquivSmoothSubmodule f.property g₀⟩
  invFun f :=
    ⟨fun g ↦ f.val (g * g₀⁻¹),
      rightTranslate_mem_compactEquivSmoothSubmodule f.property g₀⁻¹⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  left_inv f := Subtype.ext <| funext fun g ↦ by simp [mul_assoc]
  right_inv f := Subtype.ext <| funext fun g ↦ by simp [mul_assoc]

/-- Pointwise evaluation of `compactEquivSmoothRightLinearEquiv` is right multiplication by
$g_0$. -/
@[simp, grind =]
theorem compactEquivSmoothRightLinearEquiv_apply [IsTopologicalGroup G] (R : Subgroup G)
    (χ : R →* ℂ) (g₀ : G) (f : compactEquivSmoothSubmodule R χ) (g : G) :
    (compactEquivSmoothRightLinearEquiv R χ g₀ f : G → ℂ) g =
      (f : G → ℂ) (g * g₀) := rfl

end Definitions

/-! ### Inner product and Hilbert completion $L^2(R \backslash G, \chi)$ -/

section HilbertCompletion

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The well-defined Hermitian product integrand $q \mapsto \overline{f_1(g)} f_2(g)$ on
$R \backslash G$ for $f_1, f_2 \in C_c^\infty(R \backslash G, \chi)$ when $\chi$ is unitary. -/
noncomputable def quotientInnerIntegrand {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    (f₁ f₂ : compactEquivSmoothSubmodule R χ) :
    Quotient (QuotientGroup.rightRel R) → ℂ :=
  Quotient.lift (fun g ↦ conj (f₁.val g) * f₂.val g) fun a b hab ↦ by
    change QuotientGroup.rightRel R a b at hab
    rw [QuotientGroup.rightRel_apply] at hab
    let r : R := ⟨b * a⁻¹, hab⟩
    have hb : b = (r : G) * a := by simp [r]
    rw [hb, f₁.property.2.1 r a, f₂.property.2.1 r a, map_mul]
    calc conj (f₁.val a) * f₂.val a = 1 * (conj (f₁.val a) * f₂.val a) := (one_mul _).symm
      _ = (conj (χ r) * χ r) * (conj (f₁.val a) * f₂.val a) := by rw [hχ.conj_mul_self r]
      _ = conj (χ r) * conj (f₁.val a) * (χ r * f₂.val a) := by ring

/-- Evaluation of `quotientInnerIntegrand` on the coset of $g \in G$ equals
$\overline{f_1(g)} f_2(g)$. -/
@[simp, grind =]
theorem quotientInnerIntegrand_mk {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    (f₁ f₂ : compactEquivSmoothSubmodule R χ) (g : G) :
    quotientInnerIntegrand hχ f₁ f₂ (Quotient.mk'' g) = conj (f₁.val g) * f₂.val g := rfl

/-- For a unitary character $\chi$, `quotientInnerIntegrand` is continuous on $R \backslash G$. -/
theorem continuous_quotientInnerIntegrand {R : Subgroup G} {χ : R →* ℂ}
    (hχ : IsUnitaryChar χ) (f₁ f₂ : compactEquivSmoothSubmodule R χ) :
    Continuous (quotientInnerIntegrand hχ f₁ f₂) :=
  ((continuous_star.comp f₁.property.1.continuous).mul f₂.property.1.continuous).quotient_lift _

/-- When $R \backslash G$ is Hausdorff, `quotientInnerIntegrand` has compact support on
$R \backslash G$. -/
theorem hasCompactSupport_quotientInnerIntegrand {R : Subgroup G} {χ : R →* ℂ}
    (hχ : IsUnitaryChar χ) [T2Space (Quotient (QuotientGroup.rightRel R))]
    (f₁ f₂ : compactEquivSmoothSubmodule R χ) :
    HasCompactSupport (quotientInnerIntegrand hχ f₁ f₂) := by
  obtain ⟨C, hC, hs⟩ := f₁.property.2.2
  have hK : IsCompact (Quotient.mk'' '' C : Set (Quotient (QuotientGroup.rightRel R))) :=
    hC.image continuous_quotient_mk'
  refine HasCompactSupport.of_support_subset_isCompact hK fun q hq ↦ ?_
  induction q using Quotient.inductionOn with
  | h g =>
    have hfg : f₁.val g ≠ 0 := by
      intro h0
      apply hq
      simp [quotientInnerIntegrand_mk, h0]
    obtain ⟨r, hr, c, hc, hrc⟩ := hs hfg
    refine ⟨c, hc, Quotient.sound' ?_⟩
    rw [QuotientGroup.rightRel_apply]
    have hrc' : r * c = g := hrc
    have hcg : g * c⁻¹ = r := by rw [← hrc']; group
    rw [hcg]; exact hr

/-- `quotientInnerIntegrand` is integrable on $R \backslash G$ with respect to any Borel measure
finite on compact sets. -/
theorem integrable_quotientInnerIntegrand
    {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))} [IsFiniteMeasureOnCompacts ν]
    (f₁ f₂ : compactEquivSmoothSubmodule R χ) :
    Integrable (quotientInnerIntegrand hχ f₁ f₂) ν :=
  (continuous_quotientInnerIntegrand hχ f₁ f₂).integrable_of_hasCompactSupport
    (hasCompactSupport_quotientInnerIntegrand hχ f₁ f₂)

/-- The pre-inner-product core on $C_c^\infty(R \backslash G, \chi)$ given by
$\langle f_1, f_2 \rangle = \int_{R \backslash G} \overline{f_1(\dot g)} f_2(\dot g)\,d\nu$. -/
@[instance_reducible]
noncomputable def unitaryIndPreCore {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) [IsFiniteMeasureOnCompacts ν] :
    PreInnerProductSpace.Core ℂ (compactEquivSmoothSubmodule R χ) where
  inner f₁ f₂ := ∫ q, quotientInnerIntegrand hχ f₁ f₂ q ∂ν
  conj_inner_symm f₁ f₂ := by
    rw [← integral_conj]
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h g => simp [quotientInnerIntegrand_mk, mul_comm]
  re_inner_nonneg f := by
    rw [← integral_re (integrable_quotientInnerIntegrand hχ f f)]
    refine integral_nonneg fun q ↦ ?_
    induction q using Quotient.inductionOn with
    | h g =>
      rw [quotientInnerIntegrand_mk, mul_comm, Complex.mul_conj]
      exact Complex.normSq_nonneg _
  add_left f₁ f₂ f₃ := by
    have hfun : ∀ q, quotientInnerIntegrand hχ (f₁ + f₂) f₃ q =
        quotientInnerIntegrand hχ f₁ f₃ q +
          quotientInnerIntegrand hχ f₂ f₃ q := fun q ↦ by
      induction q using Quotient.inductionOn with
      | h g => simp [quotientInnerIntegrand_mk, add_mul]
    simp_rw [hfun]
    exact integral_add (integrable_quotientInnerIntegrand hχ f₁ f₃)
      (integrable_quotientInnerIntegrand hχ f₂ f₃)
  smul_left f₁ f₂ c := by
    have hfun : ∀ q, quotientInnerIntegrand hχ (c • f₁) f₂ q =
        conj c * quotientInnerIntegrand hχ f₁ f₂ q := fun q ↦ by
      induction q using Quotient.inductionOn with
      | h g => simp [quotientInnerIntegrand_mk, mul_assoc]
    simp_rw [hfun]
    exact integral_const_mul _ _

/-- Carrier wrapper for $C_c^\infty(R \backslash G, \chi)$ equipped with the $L^2(\nu)$ pre-inner
product structure so its `UniformSpace.Completion` carries canonical Hilbert-space instances. -/
structure UnitaryIndPre (R : Subgroup G) (χ : R →* ℂ)
    (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) [IsFiniteMeasureOnCompacts ν] where
  /-- Underlying function in $C_c^\infty(R \backslash G, \chi)$. -/
  toFun : compactEquivSmoothSubmodule R χ

namespace UnitaryIndPre

variable {R : Subgroup G} {χ : R →* ℂ} {hχ : IsUnitaryChar χ}
  [T2Space (Quotient (QuotientGroup.rightRel R))]
  [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
  [BorelSpace (Quotient (QuotientGroup.rightRel R))]
  {ν : Measure (Quotient (QuotientGroup.rightRel R))} [IsFiniteMeasureOnCompacts ν]

/-- Two elements of `UnitaryIndPre` coincide when their underlying functions in
`compactEquivSmoothSubmodule` are equal. -/
@[ext]
theorem ext {x y : UnitaryIndPre R χ hχ ν} (h : x.toFun = y.toFun) : x = y := by
  cases x; cases y; congr

/-- Pointwise additive group structure on `UnitaryIndPre` inherited from
`compactEquivSmoothSubmodule`. -/
instance : AddCommGroup (UnitaryIndPre R χ hχ ν) where
  add x y := ⟨x.toFun + y.toFun⟩
  add_assoc _ _ _ := ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add _ := ext (zero_add _)
  add_zero _ := ext (add_zero _)
  nsmul n x := ⟨n • x.toFun⟩
  nsmul_zero _ := ext (zero_nsmul _)
  nsmul_succ _ _ := ext (succ_nsmul _ _)
  neg x := ⟨-x.toFun⟩
  zsmul n x := ⟨n • x.toFun⟩
  zsmul_zero' _ := ext (zero_zsmul _)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toFun)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toFun)
  neg_add_cancel _ := ext (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _)

/-- Complex vector space structure on `UnitaryIndPre` inherited from
`compactEquivSmoothSubmodule`. -/
instance : Module ℂ (UnitaryIndPre R χ hχ ν) where
  smul c x := ⟨c • x.toFun⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

/-- Linear equivalence identifying `UnitaryIndPre` with `compactEquivSmoothSubmodule`. -/
def toSubmoduleEquiv :
    UnitaryIndPre R χ hχ ν ≃ₗ[ℂ] compactEquivSmoothSubmodule R χ where
  toFun := toFun
  invFun := mk
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Addition of wrapped smooth functions in `UnitaryIndPre`. -/
@[simp, grind =] theorem mk_add (x y : compactEquivSmoothSubmodule R χ) :
    (⟨x⟩ : UnitaryIndPre R χ hχ ν) + ⟨y⟩ = ⟨x + y⟩ := rfl

/-- Scalar multiplication of wrapped smooth functions in `UnitaryIndPre`. -/
@[simp, grind =] theorem mk_smul (c : ℂ) (x : compactEquivSmoothSubmodule R χ) :
    c • (⟨x⟩ : UnitaryIndPre R χ hχ ν) = ⟨c • x⟩ := rfl

/-- The wrapped zero smooth function in `UnitaryIndPre` is zero. -/
@[simp, grind =] theorem mk_zero :
    (⟨0⟩ : UnitaryIndPre R χ hχ ν) = 0 := rfl

/-- Pre-inner-product core on `UnitaryIndPre` delegated to `unitaryIndPreCore`. -/
noncomputable instance instPreInnerCore :
    PreInnerProductSpace.Core ℂ (UnitaryIndPre R χ hχ ν) where
  inner x y := (unitaryIndPreCore hχ ν).inner x.toFun y.toFun
  conj_inner_symm x y := (unitaryIndPreCore hχ ν).conj_inner_symm x.toFun y.toFun
  re_inner_nonneg x := (unitaryIndPreCore hχ ν).re_inner_nonneg x.toFun
  add_left x y z := (unitaryIndPreCore hχ ν).add_left x.toFun y.toFun z.toFun
  smul_left x y c := (unitaryIndPreCore hχ ν).smul_left x.toFun y.toFun c

/-- Seminormed additive group structure on `UnitaryIndPre` induced by its $L^2(\nu)$ pre-inner
product. -/
noncomputable instance instSeminormedAddCommGroup :
    SeminormedAddCommGroup (UnitaryIndPre R χ hχ ν) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

/-- Complex pre-inner-product space structure on `UnitaryIndPre`. -/
noncomputable instance instInnerProductSpace :
    InnerProductSpace ℂ (UnitaryIndPre R χ hχ ν) :=
  InnerProductSpace.ofCore (UnitaryIndPre.instPreInnerCore (hχ := hχ) (ν := ν))

/-- Explicit inner-product formula on `UnitaryIndPre`. -/
@[simp, grind =]
theorem inner_mk (f₁ f₂ : compactEquivSmoothSubmodule R χ) :
    ⟪(⟨f₁⟩ : UnitaryIndPre R χ hχ ν), ⟨f₂⟩⟫_ℂ =
      ∫ q, quotientInnerIntegrand hχ f₁ f₂ q ∂ν := rfl

/-- Squared norm formula $\|f\|_2^2 = \int_{R \backslash G} |f(\dot g)|^2\,d\nu(\dot g)$. -/
theorem norm_sq_mk (f : compactEquivSmoothSubmodule R χ) :
    ‖(⟨f⟩ : UnitaryIndPre R χ hχ ν)‖ ^ 2 =
      ∫ q, (quotientInnerIntegrand hχ f f q).re ∂ν := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_mk]
  exact (integral_re (integrable_quotientInnerIntegrand hχ f f)).symm

end UnitaryIndPre

/-- The Hilbert space $L^2(R \backslash G, \chi)$ realized as the uniform completion of
$C_c^\infty(R \backslash G, \chi)$ with respect to the quotient-$L^2$ inner product. -/
abbrev UnitaryIndSpace (R : Subgroup G) (χ : R →* ℂ) (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) [IsFiniteMeasureOnCompacts ν] : Type u :=
  UniformSpace.Completion (UnitaryIndPre R χ hχ ν)

/-- Canonical dense embedding $C_c^\infty(R \backslash G, \chi) \to L^2(R \backslash G, \chi)$. -/
noncomputable def unitaryIndOfSmooth {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) [IsFiniteMeasureOnCompacts ν] :
    compactEquivSmoothSubmodule R χ →ₗ[ℂ] UnitaryIndSpace R χ hχ ν where
  toFun f := ((⟨f⟩ : UnitaryIndPre R χ hχ ν) : UnitaryIndSpace R χ hχ ν)
  map_add' _ _ := UniformSpace.Completion.coe_add _ _
  map_smul' c f := by
    rw [RingHom.id_apply, ← UnitaryIndPre.mk_smul c f, UniformSpace.Completion.coe_smul]

/-- Squared $L^2(\nu)$-norm of `unitaryIndOfSmooth hχ ν f` equals the integral of the real part of
`quotientInnerIntegrand hχ f f` over $R \backslash G$. -/
theorem norm_sq_unitaryIndOfSmooth {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    (ν : Measure (Quotient (QuotientGroup.rightRel R))) [IsFiniteMeasureOnCompacts ν]
    (f : compactEquivSmoothSubmodule R χ) :
    ‖unitaryIndOfSmooth hχ ν f‖ ^ 2 = ∫ q, (quotientInnerIntegrand hχ f f q).re ∂ν := by
  rw [unitaryIndOfSmooth, LinearMap.coe_mk, AddHom.coe_mk,
    UniformSpace.Completion.norm_coe, UnitaryIndPre.norm_sq_mk]

/-- Right translation by $g_0 \in G$ on `UnitaryIndPre` is an isometry when $\nu$ is
right-invariant. -/
noncomputable def unitaryIndPreRightIso [IsTopologicalGroup G]
    {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))} [IsFiniteMeasureOnCompacts ν]
    (hν : HasRightInvariantQuotientMeasure R ν) (g₀ : G) :
    UnitaryIndPre R χ hχ ν →ₗᵢ[ℂ] UnitaryIndPre R χ hχ ν where
  toFun x := ⟨compactEquivSmoothRightLinearEquiv R χ g₀ x.toFun⟩
  map_add' _ _ := UnitaryIndPre.ext (Subtype.ext rfl)
  map_smul' _ _ := UnitaryIndPre.ext (Subtype.ext rfl)
  norm_map' x := by
    change ‖(⟨compactEquivSmoothRightLinearEquiv R χ g₀ x.toFun⟩ :
      UnitaryIndPre R χ hχ ν)‖ = ‖x‖
    have hsq : ‖(⟨compactEquivSmoothRightLinearEquiv R χ g₀ x.toFun⟩ :
          UnitaryIndPre R χ hχ ν)‖ ^ 2 = ‖x‖ ^ 2 := by
      cases x with
      | mk f =>
        rw [UnitaryIndPre.norm_sq_mk, UnitaryIndPre.norm_sq_mk]
        have hcomp : (fun q ↦ (quotientInnerIntegrand hχ
              (compactEquivSmoothRightLinearEquiv R χ g₀ f)
              (compactEquivSmoothRightLinearEquiv R χ g₀ f) q).re) =
            (fun q ↦ (quotientInnerIntegrand hχ f f q).re) ∘ rightCosetMul R g₀ := by
          funext q
          induction q using Quotient.inductionOn with
          | h g => simp [quotientInnerIntegrand_mk, rightCosetMul_mk]
        rw [hcomp]
        have hmeas : MeasurableEmbedding (rightCosetMul R g₀) :=
          (rightCosetHomeomorph R g₀).measurableEmbedding
        have hmap := hmeas.integral_map (μ := ν)
          (g := fun q ↦ (quotientInnerIntegrand hχ f f q).re)
        rw [hν.2.2 g₀] at hmap
        exact hmap.symm
    have h1 : 0 ≤ ‖(⟨compactEquivSmoothRightLinearEquiv R χ g₀ x.toFun⟩ :
        UnitaryIndPre R χ hχ ν)‖ := norm_nonneg _
    have h2 : 0 ≤ ‖x‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖(⟨compactEquivSmoothRightLinearEquiv R χ g₀ x.toFun⟩ :
      UnitaryIndPre R χ hχ ν)‖ - ‖x‖)]

/-- Extension of a linear isometry on a seminormed space to its uniform completion. -/
noncomputable def linearIsometryCompletion {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →ₗᵢ[ℂ] F) :
    UniformSpace.Completion E →ₗᵢ[ℂ] UniformSpace.Completion F where
  toLinearMap :=
    { toFun := UniformSpace.Completion.map T
      map_add' := fun x y ↦ UniformSpace.Completion.induction_on₂ x y
        (isClosed_eq (UniformSpace.Completion.continuous_map.comp continuous_add)
          (Continuous.add (UniformSpace.Completion.continuous_map.comp continuous_fst)
            (UniformSpace.Completion.continuous_map.comp continuous_snd)))
        fun a b ↦ by
          rw [← UniformSpace.Completion.coe_add,
            UniformSpace.Completion.map_coe T.isometry.uniformContinuous,
            UniformSpace.Completion.map_coe T.isometry.uniformContinuous,
            UniformSpace.Completion.map_coe T.isometry.uniformContinuous,
            ← UniformSpace.Completion.coe_add, map_add]
      map_smul' := fun c x ↦ UniformSpace.Completion.induction_on x
        (isClosed_eq (UniformSpace.Completion.continuous_map.comp (continuous_const_smul c))
          ((continuous_const_smul c).comp UniformSpace.Completion.continuous_map))
        fun a ↦ by
          rw [RingHom.id_apply, ← UniformSpace.Completion.coe_smul,
            UniformSpace.Completion.map_coe T.isometry.uniformContinuous,
            UniformSpace.Completion.map_coe T.isometry.uniformContinuous,
            ← UniformSpace.Completion.coe_smul, map_smul] }
  norm_map' x := UniformSpace.Completion.induction_on x
    (isClosed_eq (continuous_norm.comp UniformSpace.Completion.continuous_map) continuous_norm)
    fun a ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [UniformSpace.Completion.map_coe T.isometry.uniformContinuous,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, T.norm_map]

/-- `linearIsometryCompletion T` agrees with `T` on elements coerced from the dense subspace. -/
@[simp, grind =]
theorem linearIsometryCompletion_coe {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    [SeminormedAddCommGroup F] [NormedSpace ℂ F]
    (T : E →ₗᵢ[ℂ] F) (x : E) :
    linearIsometryCompletion T (x : UniformSpace.Completion E) =
      (T x : UniformSpace.Completion F) :=
  UniformSpace.Completion.map_coe T.isometry.uniformContinuous x

/-- The right-translation unitary representation of $G$ on $L^2(R \backslash G, \chi)$. -/
noncomputable def unitaryIndRep [IsTopologicalGroup G]
    {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))} [IsFiniteMeasureOnCompacts ν]
    (hν : HasRightInvariantQuotientMeasure R ν) :
    ContRepresentation ℂ G (UnitaryIndSpace R χ hχ ν) :=
  ContRepresentation.ofMonoidHom
    { toFun := fun g ↦
        (linearIsometryCompletion (unitaryIndPreRightIso hχ hν g)).toContinuousLinearMap
      map_one' := by
        ext x
        refine UniformSpace.Completion.induction_on x
          (isClosed_eq (by fun_prop) continuous_id) fun a ↦ ?_
        change linearIsometryCompletion (unitaryIndPreRightIso hχ hν 1) (a : _) = (a : _)
        rw [linearIsometryCompletion_coe]
        congr 1; apply UnitaryIndPre.ext; apply Subtype.ext; funext y
        simp [unitaryIndPreRightIso]
      map_mul' := fun g₁ g₂ ↦ by
        ext x
        refine UniformSpace.Completion.induction_on x
          (isClosed_eq (by fun_prop) (by fun_prop)) fun a ↦ ?_
        change linearIsometryCompletion (unitaryIndPreRightIso hχ hν (g₁ * g₂)) (a : _) =
          linearIsometryCompletion (unitaryIndPreRightIso hχ hν g₁)
            (linearIsometryCompletion (unitaryIndPreRightIso hχ hν g₂) (a : _))
        rw [linearIsometryCompletion_coe, linearIsometryCompletion_coe,
          linearIsometryCompletion_coe]
        congr 1; apply UnitaryIndPre.ext; apply Subtype.ext; funext y
        simp [unitaryIndPreRightIso, mul_assoc] }

/-- Action of `unitaryIndRep` on smooth compactly supported functions. -/
@[simp, grind =]
theorem unitaryIndRep_apply_smooth [IsTopologicalGroup G]
    {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))} [IsFiniteMeasureOnCompacts ν]
    (hν : HasRightInvariantQuotientMeasure R ν) (g : G) (f : compactEquivSmoothSubmodule R χ) :
    unitaryIndRep hχ hν g (unitaryIndOfSmooth hχ ν f) =
      unitaryIndOfSmooth hχ ν (compactEquivSmoothRightLinearEquiv R χ g f) := by
  exact linearIsometryCompletion_coe (unitaryIndPreRightIso hχ hν g) ⟨f⟩

/-- `unitaryIndRep` is unconditionally unitary for every right-invariant quotient measure $\nu$. -/
theorem isUnitary_unitaryIndRep [IsTopologicalGroup G]
    {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν : Measure (Quotient (QuotientGroup.rightRel R))} [IsFiniteMeasureOnCompacts ν]
    (hν : HasRightInvariantQuotientMeasure R ν) :
    (unitaryIndRep hχ hν).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).mpr fun g v ↦
    (linearIsometryCompletion (unitaryIndPreRightIso hχ hν g)).norm_map v

/-- **Dense-subspace unitary extension theorem (under standard Lean axioms)**: if $D_1 \le
C_c^\infty(R_1\backslash G,
\chi_1)$ and $D_2 \le C_c^\infty(R_2\backslash G, \chi_2)$ have dense images in their respective
$L^2$-spaces, and $U_0 : D_1 \xrightarrow{\sim} D_2$ is a $G$-equivariant linear bijection
preserving the $L^2$-norm, then $L^2(R_1\backslash G, \chi_1)$ and $L^2(R_2\backslash G, \chi_2)$
are unitarily $G$-equivalent. -/
theorem unitaryIndRep_isUnitarilyEquiv_of_dense_isometry [IsTopologicalGroup G]
    {R₁ R₂ : Subgroup G} {χ₁ : R₁ →* ℂ} {χ₂ : R₂ →* ℂ}
    (hχ₁ : IsUnitaryChar χ₁) (hχ₂ : IsUnitaryChar χ₂)
    [T2Space (Quotient (QuotientGroup.rightRel R₁))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R₁))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R₁))]
    [T2Space (Quotient (QuotientGroup.rightRel R₂))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R₂))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R₂))]
    {ν₁ : Measure (Quotient (QuotientGroup.rightRel R₁))} [IsFiniteMeasureOnCompacts ν₁]
    {ν₂ : Measure (Quotient (QuotientGroup.rightRel R₂))} [IsFiniteMeasureOnCompacts ν₂]
    (hν₁ : HasRightInvariantQuotientMeasure R₁ ν₁)
    (hν₂ : HasRightInvariantQuotientMeasure R₂ ν₂)
    (D₁ : Submodule ℂ (compactEquivSmoothSubmodule R₁ χ₁))
    (D₂ : Submodule ℂ (compactEquivSmoothSubmodule R₂ χ₂))
    (hD₁_dense : Dense (unitaryIndOfSmooth hχ₁ ν₁ '' (D₁ : Set _)))
    (hD₂_dense : Dense (unitaryIndOfSmooth hχ₂ ν₂ '' (D₂ : Set _)))
    (hD₁_inv : ∀ (g : G) (f : D₁),
      compactEquivSmoothRightLinearEquiv R₁ χ₁ g f.val ∈ D₁)
    (U₀ : D₁ ≃ₗ[ℂ] D₂)
    (hU₀_norm : ∀ f : D₁,
      ‖unitaryIndOfSmooth hχ₂ ν₂ (U₀ f).val‖ = ‖unitaryIndOfSmooth hχ₁ ν₁ f.val‖)
    (hU₀_equiv : ∀ (g : G) (f : D₁),
      (U₀ ⟨compactEquivSmoothRightLinearEquiv R₁ χ₁ g f.val, hD₁_inv g f⟩).val =
        compactEquivSmoothRightLinearEquiv R₂ χ₂ g (U₀ f).val) :
    (unitaryIndRep hχ₁ hν₁).IsUnitarilyEquiv (unitaryIndRep hχ₂ hν₂) := by
  let V₁ := UnitaryIndSpace R₁ χ₁ hχ₁ ν₁
  let V₂ := UnitaryIndSpace R₂ χ₂ hχ₂ ν₂
  let e₁ : D₁ →ₗ[ℂ] V₁ := (unitaryIndOfSmooth hχ₁ ν₁).comp D₁.subtype
  let e₂ : D₂ →ₗ[ℂ] V₂ := (unitaryIndOfSmooth hχ₂ ν₂).comp D₂.subtype
  have hd₁ : DenseRange e₁ := by
    simpa [DenseRange, e₁, Set.range_comp] using hD₁_dense
  have hd₂ : DenseRange e₂ := by
    simpa [DenseRange, e₂, Set.range_comp] using hD₂_dense
  let U : V₁ ≃ₗᵢ[ℂ] V₂ := U₀.extendOfIsometry e₁ e₂ hd₁ hd₂ hU₀_norm
  have hU_eq (x : D₁) : U (e₁ x) = e₂ (U₀ x) :=
    U₀.extendOfIsometry_eq e₁ e₂ hd₁ hd₂ hU₀_norm x
  refine ⟨U, fun g v ↦ ?_⟩
  refine hd₁.induction ?_ (isClosed_eq
    (U.continuous.comp (unitaryIndRep hχ₁ hν₁ g).continuous)
    ((unitaryIndRep hχ₂ hν₂ g).continuous.comp U.continuous)) v
  rintro _ ⟨f, rfl⟩
  change U (unitaryIndRep hχ₁ hν₁ g (e₁ f)) = unitaryIndRep hχ₂ hν₂ g (U (e₁ f))
  rw [hU_eq,
    show e₁ f = unitaryIndOfSmooth hχ₁ ν₁ f.val from rfl,
    show e₂ (U₀ f) = unitaryIndOfSmooth hχ₂ ν₂ (U₀ f).val from rfl,
    unitaryIndRep_apply_smooth, unitaryIndRep_apply_smooth]
  let fg : D₁ := ⟨compactEquivSmoothRightLinearEquiv R₁ χ₁ g f.val, hD₁_inv g f⟩
  change U (e₁ fg) =
    unitaryIndOfSmooth hχ₂ ν₂ (compactEquivSmoothRightLinearEquiv R₂ χ₂ g (U₀ f).val)
  rw [hU_eq]
  exact congrArg (unitaryIndOfSmooth hχ₂ ν₂) (hU₀_equiv g f)

/-- Scaling a right-invariant quotient measure by a positive finite constant yields a unitarily
equivalent induced representation. -/
theorem unitaryIndRep_isUnitarilyEquiv_of_smul [IsTopologicalGroup G]
    {R : Subgroup G} {χ : R →* ℂ} (hχ : IsUnitaryChar χ)
    [T2Space (Quotient (QuotientGroup.rightRel R))]
    [MeasurableSpace (Quotient (QuotientGroup.rightRel R))]
    [BorelSpace (Quotient (QuotientGroup.rightRel R))]
    {ν₁ ν₂ : Measure (Quotient (QuotientGroup.rightRel R))}
    [IsFiniteMeasureOnCompacts ν₁] [IsFiniteMeasureOnCompacts ν₂]
    (hν₁ : HasRightInvariantQuotientMeasure R ν₁)
    (hν₂ : HasRightInvariantQuotientMeasure R ν₂)
    {c : ℝ≥0} (hc : 0 < c) (hsmul : ν₂ = (c : ℝ≥0∞) • ν₁) :
    (unitaryIndRep hχ hν₁).IsUnitarilyEquiv (unitaryIndRep hχ hν₂) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hsqrt_ne : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
  let α : ℂ := ((Real.sqrt (c : ℝ))⁻¹ : ℝ)
  have hα_ne : α ≠ 0 := by simp [α, hsqrt_ne]
  have hα_norm : ‖α‖ = (Real.sqrt (c : ℝ))⁻¹ := by simp [α]
  let U₀ : (⊤ : Submodule ℂ (compactEquivSmoothSubmodule R χ)) ≃ₗ[ℂ]
      (⊤ : Submodule ℂ (compactEquivSmoothSubmodule R χ)) :=
    { toFun := fun f ↦ ⟨α • f.val, True.intro⟩
      invFun := fun f ↦ ⟨α⁻¹ • f.val, True.intro⟩
      map_add' := fun _ _ ↦ Subtype.ext (smul_add α _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (smul_comm _ _ _)
      left_inv := fun f ↦ Subtype.ext (inv_smul_smul₀ hα_ne f.val)
      right_inv := fun f ↦ Subtype.ext (smul_inv_smul₀ hα_ne f.val) }
  have hd₁ : Dense (unitaryIndOfSmooth hχ ν₁ ''
      ((⊤ : Submodule ℂ (compactEquivSmoothSubmodule R χ)) : Set _)) := by
    have hrange : unitaryIndOfSmooth hχ ν₁ ''
        ((⊤ : Submodule ℂ (compactEquivSmoothSubmodule R χ)) : Set _) =
        Set.range ((↑) : UnitaryIndPre R χ hχ ν₁ → UnitaryIndSpace R χ hχ ν₁) := by
      ext y
      exact ⟨fun ⟨f, _, hf⟩ ↦ ⟨⟨f⟩, hf⟩, fun ⟨⟨f⟩, hf⟩ ↦ ⟨f, True.intro, hf⟩⟩
    rw [hrange]
    exact UniformSpace.Completion.denseRange_coe
  have hd₂ : Dense (unitaryIndOfSmooth hχ ν₂ ''
      ((⊤ : Submodule ℂ (compactEquivSmoothSubmodule R χ)) : Set _)) := by
    have hrange : unitaryIndOfSmooth hχ ν₂ ''
        ((⊤ : Submodule ℂ (compactEquivSmoothSubmodule R χ)) : Set _) =
        Set.range ((↑) : UnitaryIndPre R χ hχ ν₂ → UnitaryIndSpace R χ hχ ν₂) := by
      ext y
      exact ⟨fun ⟨f, _, hf⟩ ↦ ⟨⟨f⟩, hf⟩, fun ⟨⟨f⟩, hf⟩ ↦ ⟨f, True.intro, hf⟩⟩
    rw [hrange]
    exact UniformSpace.Completion.denseRange_coe
  refine unitaryIndRep_isUnitarilyEquiv_of_dense_isometry hχ hχ hν₁ hν₂ ⊤ ⊤ hd₁ hd₂
    (fun _ _ ↦ True.intro) U₀ (fun f ↦ ?_) (fun g f ↦ Subtype.ext <| funext fun x ↦ rfl)
  have hsq : ‖unitaryIndOfSmooth hχ ν₂ (U₀ f).val‖ ^ 2 = ‖unitaryIndOfSmooth hχ ν₁ f.val‖ ^ 2 := by
    change ‖unitaryIndOfSmooth hχ ν₂ (α • f.val)‖ ^ 2 = ‖unitaryIndOfSmooth hχ ν₁ f.val‖ ^ 2
    rw [map_smul, norm_smul, mul_pow, hα_norm, inv_pow, Real.sq_sqrt hc_pos.le,
      norm_sq_unitaryIndOfSmooth, norm_sq_unitaryIndOfSmooth, hsmul,
      integral_smul_measure, ENNReal.coe_toReal, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hc_pos.ne', one_mul]
  nlinarith [norm_nonneg (unitaryIndOfSmooth hχ ν₂ (U₀ f).val),
    norm_nonneg (unitaryIndOfSmooth hχ ν₁ f.val),
    sq_nonneg (‖unitaryIndOfSmooth hχ ν₂ (U₀ f).val‖ - ‖unitaryIndOfSmooth hχ ν₁ f.val‖)]

end HilbertCompletion

/-- The right-coset quotient $R \backslash G$ of a topological group by a closed subgroup $R$ is
Hausdorff. -/
theorem t2Space_rightCoset_of_isClosed {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {R : Subgroup G} (hR_closed : IsClosed (R : Set G)) :
    T2Space (Quotient (QuotientGroup.rightRel R)) :=
  (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_rightCosetMk R)).mpr <| by
    rw [show {q : G × G | (Quotient.mk'' q.1 : Quotient (QuotientGroup.rightRel R)) =
          Quotient.mk'' q.2} = (fun p : G × G ↦ p.2 * p.1⁻¹) ⁻¹' (R : Set G) by
      ext ⟨a, b⟩
      exact ⟨fun h ↦ QuotientGroup.rightRel_apply.mp (Quotient.exact' h),
        fun h ↦ Quotient.sound' (QuotientGroup.rightRel_apply.mpr h)⟩]
    exact hR_closed.preimage (continuous_snd.mul continuous_fst.inv)

end ContRepresentation
