module

public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Averaging
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Instances.ZMod

/-!
# Smooth Contragredient, Admissible Reflexivity, and Non-Vacuity Witnesses

Passing to smooth vectors inside the algebraic dual defines the smooth contragredient
`Representation.smoothDual` together with the canonical `G`-equivariant bidual evaluation
`Representation.smoothEval`. Over a field of characteristic zero, compact-open averaging identifies
the `K`-invariants of `ρ.smoothDual` canonically with `Module.Dual k (V^K)` via
`Representation.smoothDualInvariantsEquiv`, whence `ρ.smoothDual` is admissible if and only if `ρ`
is admissible, and on locally compact nonarchimedean groups `ρ.smoothEval` is an isomorphism
precisely when `ρ` is admissible (`Representation.bijective_smoothEval_iff_isAdmissible`,
`Representation.smoothBidualEquiv`).

We also provide domain-authentic `[Nontrivial]` positive and negative witnesses for `IsSmooth` and
`IsAdmissible`.

## Main declarations

* `Representation.smoothDual`, `Representation.smoothEval`: smooth contragredient representation and
  canonical `G`-equivariant bidual evaluation map.
* `Representation.smoothDualInvariantsEquiv`, `Representation.isAdmissible_smoothDual_iff`:
  canonical identification `(Ṽ)^K ≃ₗ[k] Dual k (V^K)` and contragredient admissibility equivalence.
* `Representation.bijective_smoothEval_iff_isAdmissible`, `Representation.smoothBidualEquiv`:
  reflexivity criterion and canonical bidual isomorphism for admissible representations of locally
  compact nonarchimedean groups.
* `Representation.isAdmissible_of_finite`, `Representation.exists_nontrivial_isSmooth`,
  `Representation.not_isSmooth_cantor_leftRegular`, `Representation.exists_nontrivial_isAdmissible`,
  `Representation.not_isAdmissible_int_finsupp`: finite-dimensional admissibility and
  domain-authentic `[Nontrivial]` positive and negative witnesses.
-/

public section

namespace Representation

/-! ### Smooth contragredient and canonical bidual pairing -/

section SmoothContragredient

variable {k G V : Type*} [CommSemiring k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommMonoid V] [Module k V]

/-- The smooth contragredient representation `(ρ^*, (V^*)^{sm})`, obtained by restricting the
algebraic dual representation `ρ.dual` to its smooth subrepresentation. -/
@[expose] def smoothDual (ρ : Representation k G V) :
    Representation k G ρ.dual.smoothVectors.toSubmodule :=
  ρ.dual.smoothVectors.toRepresentation

/-- Definitional unfolding of `Representation.smoothDual`. -/
theorem smoothDual_def (ρ : Representation k G V) :
    ρ.smoothDual = ρ.dual.smoothVectors.toRepresentation :=
  rfl

/-- Evaluation of the smooth contragredient action `(ρ.smoothDual g φ) v`. -/
@[simp, grind =]
theorem smoothDual_apply_apply (ρ : Representation k G V) (g : G)
    (φ : ρ.dual.smoothVectors.toSubmodule) (v : V) :
    (ρ.smoothDual g φ : Module.Dual k V) v = (φ : Module.Dual k V) (ρ g⁻¹ v) :=
  rfl

/-- The smooth contragredient representation is always smooth. -/
instance isSmooth_smoothDual (ρ : Representation k G V) : ρ.smoothDual.IsSmooth :=
  inferInstanceAs ρ.dual.smoothVectors.toRepresentation.IsSmooth

/-- The canonical `G`-equivariant evaluation map from a smooth representation `ρ` into its double
smooth contragredient `ρ.smoothDual.smoothDual`. -/
@[expose] def smoothEval (ρ : Representation k G V) (hρ : ρ.IsSmooth) :
    IntertwiningMap ρ ρ.smoothDual.smoothDual where
  toLinearMap :=
    { toFun v :=
        ⟨(Module.Dual.eval k V v).comp ρ.dual.smoothVectors.toSubmodule.subtype,
          mem_smoothVectors_iff_exists_openSubgroup.mpr
            ⟨⟨ρ.stabilizer v, hρ.isOpen_stabilizer v⟩, fun g hg ↦
              mem_stabilizer.mpr (LinearMap.ext fun φ ↦ by
                change (φ : Module.Dual k V) (ρ g⁻¹⁻¹ v) = (φ : Module.Dual k V) v
                rw [inv_inv, mem_stabilizer.mp hg])⟩⟩
      map_add' _ _ := by
        apply Subtype.ext
        ext φ
        simp
      map_smul' _ _ := by
        apply Subtype.ext
        ext φ
        simp }
  isIntertwining' g := by
    ext v φ
    change (φ : Module.Dual k V) (ρ g v) = (φ : Module.Dual k V) (ρ g⁻¹⁻¹ v)
    rw [inv_inv]

/-- Definitional unfolding of `Representation.smoothEval`. -/
theorem smoothEval_def (ρ : Representation k G V) (hρ : ρ.IsSmooth) (v : V) :
    (ρ.smoothEval hρ v : Module.Dual k ρ.dual.smoothVectors.toSubmodule) =
      (Module.Dual.eval k V v).comp ρ.dual.smoothVectors.toSubmodule.subtype :=
  rfl

/-- Pointwise pairing of `Representation.smoothEval` against a smooth dual functional `φ`. -/
@[simp, grind =]
theorem smoothEval_apply_apply (ρ : Representation k G V) (hρ : ρ.IsSmooth) (v : V)
    (φ : ρ.dual.smoothVectors.toSubmodule) :
    (ρ.smoothEval hρ v : Module.Dual k ρ.dual.smoothVectors.toSubmodule) φ =
      (φ : Module.Dual k V) v :=
  rfl

end SmoothContragredient

section ContragredientInvariants

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [AddCommGroup V] [Module k V]

/-- For a smooth representation `ρ` over a field of characteristic zero and any compact open
subgroup `K`, restricting smooth functionals to `V^K` gives a `k`-linear isomorphism between
`(Ṽ)^K` and `Dual k (V^K)`, with inverse `ψ ↦ ψ ∘ e_K`. -/
noncomputable def smoothDualInvariantsEquiv {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    invariants (V := ρ.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.comp K.toSubgroup.subtype) ≃ₗ[k]
      Module.Dual k (invariants (ρ.comp K.toSubgroup.subtype)) where
  toFun φ := (φ.val : Module.Dual k V).comp (invariants (ρ.comp K.toSubgroup.subtype)).subtype
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ :=
    ⟨⟨ψ.comp ((smoothAverage ρ hρ K hK).codRestrict _
        (smoothAverage_mem_invariants ρ hρ K hK)),
      mem_smoothVectors_iff_exists_openSubgroup.mpr
        ⟨K, fun x hx ↦ mem_stabilizer.mpr (LinearMap.ext fun v ↦ by
          change ψ ⟨smoothAverage ρ hρ K hK (ρ x⁻¹ v), _⟩ = ψ ⟨smoothAverage ρ hρ K hK v, _⟩
          exact congrArg ψ (Subtype.ext
            (smoothAverage_ρ_apply ρ hρ K hK (K.inv_mem hx) v)))⟩⟩,
      fun x ↦ Subtype.ext (LinearMap.ext fun v ↦ by
        change ψ ⟨smoothAverage ρ hρ K hK (ρ x.val⁻¹ v), _⟩ = ψ ⟨smoothAverage ρ hρ K hK v, _⟩
        exact congrArg ψ (Subtype.ext
          (smoothAverage_ρ_apply ρ hρ K hK (K.inv_mem x.property) v)))⟩
  left_inv φ := by
    apply Subtype.ext
    apply Subtype.ext
    ext v
    have hcomm : ∀ x ∈ K, ∀ w : V,
        (φ.val : Module.Dual k V) (ρ x w) =
          trivial k G k x ((φ.val : Module.Dual k V) w) := by
      intro x hx w
      have hfix := congrArg (fun ξ : ρ.dual.smoothVectors.toSubmodule ↦ (ξ : Module.Dual k V) w)
        (φ.property ⟨x⁻¹, K.inv_mem hx⟩)
      simpa only [MonoidHom.comp_apply, Subgroup.coe_subtype, smoothDual_apply_apply,
        inv_inv, trivial_apply] using hfix
    change (φ.val : Module.Dual k V) (smoothAverage ρ hρ K hK v) = (φ.val : Module.Dual k V) v
    rw [(φ.val : Module.Dual k V).map_smoothAverage_of_comm hρ inferInstance K hK hcomm v]
    exact smoothAverage_eq_self_of_mem (trivial k G k) inferInstance K hK fun _ ↦ rfl
  right_inv ψ := by
    ext v
    exact congrArg ψ (Subtype.ext (smoothAverage_eq_self_of_mem ρ hρ K hK v.property))

/-- Definitional unfolding of `Representation.smoothDualInvariantsEquiv`. -/
theorem smoothDualInvariantsEquiv_def {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (φ : invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp K.toSubgroup.subtype)) :
    smoothDualInvariantsEquiv hρ K hK φ =
      (φ.val : Module.Dual k V).comp (invariants (ρ.comp K.toSubgroup.subtype)).subtype := by
  rfl

/-- Evaluation of `Representation.smoothDualInvariantsEquiv` on a `K`-invariant vector `v`. -/
@[simp, grind =]
theorem smoothDualInvariantsEquiv_apply {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (φ : invariants (V := ρ.dual.smoothVectors.toSubmodule)
      (ρ.smoothDual.comp K.toSubgroup.subtype))
    (v : invariants (ρ.comp K.toSubgroup.subtype)) :
    smoothDualInvariantsEquiv hρ K hK φ v = (φ.val : Module.Dual k V) v := by
  rfl

/-- Inverse evaluation of `Representation.smoothDualInvariantsEquiv` via compact-open
averaging. -/
@[simp, grind =]
theorem smoothDualInvariantsEquiv_symm_apply {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (ψ : Module.Dual k (invariants (ρ.comp K.toSubgroup.subtype))) (v : V) :
    (((smoothDualInvariantsEquiv hρ K hK).symm ψ).val : Module.Dual k V) v =
      ψ ⟨smoothAverage ρ hρ K hK v, smoothAverage_mem_invariants ρ hρ K hK v⟩ := by
  rfl

/-- Over a field of characteristic zero, the smooth contragredient of a smooth representation `ρ`
is admissible if and only if `ρ` is admissible. -/
theorem isAdmissible_smoothDual_iff {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    ρ.smoothDual.IsAdmissible ↔ ρ.IsAdmissible := by
  rw [isAdmissible_iff (ρ := ρ)]
  refine ⟨fun hadm ↦ ⟨hρ, fun K hK ↦ ?_⟩,
    fun ⟨_, hadm⟩ ↦ isAdmissible_iff.mpr ⟨ρ.isSmooth_smoothDual, fun K hK ↦ ?_⟩⟩
  · have hfin : Module.Finite k
        (invariants (V := ρ.dual.smoothVectors.toSubmodule)
          (ρ.smoothDual.comp K.toSubgroup.subtype)) :=
      hadm.finite_invariants K hK
    have : Module.Finite k (Module.Dual k (invariants (ρ.comp K.toSubgroup.subtype))) :=
      Module.Finite.equiv (smoothDualInvariantsEquiv hρ K hK)
    exact (Module.finite_dual_iff k).mp inferInstance
  · have : Module.Finite k (invariants (ρ.comp K.toSubgroup.subtype)) := hadm K hK
    exact Module.Finite.equiv (smoothDualInvariantsEquiv hρ K hK).symm

/-- On each compact open subgroup `K`, `smoothEval` identifies on `K`-invariants with the
canonical double-dual evaluation `Module.Dual.eval k V^K` up to linear equivalence. -/
private noncomputable def bidualInvariantsComparison {ρ : Representation k G V} (hρ : ρ.IsSmooth)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    invariants (V := ρ.smoothDual.dual.smoothVectors.toSubmodule)
        (ρ.smoothDual.smoothDual.comp K.toSubgroup.subtype) ≃ₗ[k]
      Module.Dual k (Module.Dual k (invariants (ρ.comp K.toSubgroup.subtype))) :=
  (smoothDualInvariantsEquiv ρ.isSmooth_smoothDual K hK).trans
    (smoothDualInvariantsEquiv hρ K hK).symm.dualMap

private theorem bidualInvariantsComparison_comp_smoothEval {ρ : Representation k G V}
    (hρ : ρ.IsSmooth) (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    (bidualInvariantsComparison hρ K hK).toLinearMap.comp
        (IntertwiningMap.invariantsMap (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
          ((ρ.smoothEval hρ).res K.toSubgroup.subtype)) =
      Module.Dual.eval k (invariants (ρ.comp K.toSubgroup.subtype)) := by
  ext w ψ
  simp only [LinearMap.comp_apply, bidualInvariantsComparison, LinearEquiv.coe_toLinearMap,
    LinearEquiv.trans_apply, LinearEquiv.dualMap_apply, smoothDualInvariantsEquiv_apply,
    IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res, smoothEval_apply_apply,
    smoothDualInvariantsEquiv_symm_apply, Module.Dual.eval_apply]
  exact congrArg ψ (Subtype.ext (smoothAverage_eq_self_of_mem ρ hρ K hK w.property))

end ContragredientInvariants

section AdmissibleReflexivity

variable {k G V : Type*} [Field k] [CharZero k] [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] [AddCommGroup V] [Module k V]

/-- For a smooth representation `ρ` of a locally compact nonarchimedean group over a field of
characteristic zero, the canonical evaluation `ρ.smoothEval hρ : V → Ṽ̃` is bijective if and only
if `ρ` is admissible. -/
theorem bijective_smoothEval_iff_isAdmissible {ρ : Representation k G V} (hρ : ρ.IsSmooth) :
    Function.Bijective (ρ.smoothEval hρ) ↔ ρ.IsAdmissible := by
  rw [isAdmissible_iff (ρ := ρ)]
  refine ⟨fun hbij ↦ ⟨hρ, fun K hK ↦ ?_⟩, fun ⟨_, hadm⟩ ↦ ?_⟩
  · let evK := IntertwiningMap.invariantsMap (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
      ((ρ.smoothEval hρ).res K.toSubgroup.subtype)
    have hevK : Function.Bijective evK := by
      refine ⟨fun w₁ w₂ hw ↦ ?_, fun Ψ ↦ ?_⟩
      · have hval := congrArg Subtype.val hw
        simp only [evK, IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] at hval
        exact Subtype.ext (hbij.1 hval)
      · obtain ⟨v, hv⟩ := hbij.2 Ψ.val
        have hvK : v ∈ invariants (ρ.comp K.toSubgroup.subtype) := by
          intro x
          apply hbij.1
          rw [MonoidHom.comp_apply, Subgroup.coe_subtype,
            IntertwiningMap.isIntertwining _ _ (ρ.smoothEval hρ), hv]
          exact Ψ.property x
        refine ⟨⟨v, hvK⟩, Subtype.ext ?_⟩
        simpa only [evK, IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] using hv
    have heval : Function.Bijective
        (Module.Dual.eval k (invariants (ρ.comp K.toSubgroup.subtype))) := by
      rw [← bidualInvariantsComparison_comp_smoothEval hρ K hK]
      exact (bidualInvariantsComparison hρ K hK).bijective.comp hevK
    have : Module.IsReflexive k (invariants (ρ.comp K.toSubgroup.subtype)) := ⟨heval⟩
    exact Module.instFiniteDimensionalOfIsReflexive k
      (invariants (ρ.comp K.toSubgroup.subtype))
  · have hevK_bij : ∀ (K : OpenSubgroup G) (hK : IsCompact (K : Set G)),
        Function.Bijective
          (IntertwiningMap.invariantsMap (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
            ((ρ.smoothEval hρ).res K.toSubgroup.subtype)) := by
      intro K hK
      have : Module.Finite k (invariants (ρ.comp K.toSubgroup.subtype)) := hadm K hK
      have : Module.IsReflexive k (invariants (ρ.comp K.toSubgroup.subtype)) :=
        Module.IsReflexive.of_finite_of_free k (invariants (ρ.comp K.toSubgroup.subtype))
      have heval : Function.Bijective
          (Module.Dual.eval k (invariants (ρ.comp K.toSubgroup.subtype))) :=
        Module.bijective_dual_eval k (invariants (ρ.comp K.toSubgroup.subtype))
      rw [← bidualInvariantsComparison_comp_smoothEval hρ K hK] at heval
      exact ((bidualInvariantsComparison hρ K hK).bijective.of_comp_iff' _).mp heval
    refine ⟨?_, fun Ψ ↦ ?_⟩
    · intro v₁ v₂ h
      obtain ⟨K, hK, hvK⟩ :=
        (mem_smoothVectors_iff_exists_isCompact_openSubgroup_mem_invariants (ρ := ρ)).mp
          (mem_smoothVectors_iff.mpr (hρ.isOpen_stabilizer (v₁ - v₂)))
      have hzero :
          IntertwiningMap.invariantsMap (W := ρ.smoothDual.dual.smoothVectors.toSubmodule)
            ((ρ.smoothEval hρ).res K.toSubgroup.subtype) ⟨v₁ - v₂, hvK⟩ = 0 := by
        apply Subtype.ext
        simp only [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res,
          map_sub, h, sub_self, ZeroMemClass.coe_zero]
      exact sub_eq_zero.mp
        (congrArg Subtype.val ((hevK_bij K hK).1 (hzero.trans (map_zero _).symm)))
    · obtain ⟨K, hK, hΨK⟩ :=
        (mem_smoothVectors_iff_exists_isCompact_openSubgroup_mem_invariants
          (V := Module.Dual k ρ.dual.smoothVectors.toSubmodule)
          (ρ := ρ.smoothDual.dual)).mp Ψ.property
      have hΨinv : Ψ ∈ invariants (V := ρ.smoothDual.dual.smoothVectors.toSubmodule)
          (ρ.smoothDual.smoothDual.comp K.toSubgroup.subtype) :=
        fun x ↦ Subtype.ext (hΨK x)
      obtain ⟨w, hw⟩ := (hevK_bij K hK).2 ⟨Ψ, hΨinv⟩
      have hw' := congrArg Subtype.val hw
      simp only [IntertwiningMap.coe_invariantsMap_apply, IntertwiningMap.coe_res] at hw'
      exact ⟨w.val, hw'⟩

/-- The canonical `G`-equivariant linear isomorphism `ρ ≃ ρ.smoothDual.smoothDual` for an
admissible representation `ρ` of a locally compact nonarchimedean group over a field of
characteristic zero. -/
noncomputable def smoothBidualEquiv {ρ : Representation k G V} (hadm : ρ.IsAdmissible) :
    ρ.Equiv ρ.smoothDual.smoothDual :=
  (ρ.smoothEval hadm.isSmooth).ofBijective
    ((bijective_smoothEval_iff_isAdmissible hadm.isSmooth).mpr hadm)

/-- Definitional unfolding of `Representation.smoothBidualEquiv`. -/
theorem smoothBidualEquiv_def {ρ : Representation k G V} (hadm : ρ.IsAdmissible) :
    ρ.smoothBidualEquiv hadm =
      (ρ.smoothEval hadm.isSmooth).ofBijective
        ((bijective_smoothEval_iff_isAdmissible hadm.isSmooth).mpr hadm) := by
  rfl

/-- Evaluation of `Representation.smoothBidualEquiv` agrees with `Representation.smoothEval`. -/
@[simp, grind =]
theorem smoothBidualEquiv_apply {ρ : Representation k G V} (hadm : ρ.IsAdmissible) (v : V) :
    ρ.smoothBidualEquiv hadm v = ρ.smoothEval hadm.isSmooth v := by
  rfl

end AdmissibleReflexivity

/-! ### Domain-authentic non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Every finite-dimensional smooth representation over a field is admissible. -/
theorem isAdmissible_of_finite {k G V : Type*} [Field k] [Group G] [TopologicalSpace G]
    [AddCommGroup V] [Module k V] [Module.Finite k V]
    {ρ : Representation k G V} (hρ : ρ.IsSmooth) : ρ.IsAdmissible :=
  isAdmissible_iff.mpr ⟨hρ, fun K _ ↦ Module.Finite.of_injective
    (invariants (ρ.comp K.toSubgroup.subtype)).subtype Subtype.coe_injective⟩

/-- Non-trivial smooth representation of the compact Cantor group `ℕ → Multiplicative (ZMod 2)`
obtained by inflating the left regular representation along coordinate `0`. -/
private noncomputable def cantorCoordZeroRep :
    Representation ℚ (ℕ → Multiplicative (ZMod 2))
      (MonoidAlgebra ℚ (Multiplicative (ZMod 2))) :=
  (leftRegular ℚ (Multiplicative (ZMod 2))).comp
    (Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative (ZMod 2)) 0)

private theorem cantorCoordZeroRep_def :
    cantorCoordZeroRep =
      (leftRegular ℚ (Multiplicative (ZMod 2))).comp
        (Pi.evalMonoidHom (fun _ : ℕ ↦ Multiplicative (ZMod 2)) 0) := by
  rfl

/-- Positive non-vacuity witness for `IsSmooth`: there exists a `[Nontrivial]` module carrying a
non-trivial smooth representation of the compact Cantor group `ℕ → Multiplicative (ZMod 2)` over
`ℚ`. -/
theorem exists_nontrivial_isSmooth :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (ρ : Representation ℚ (ℕ → Multiplicative (ZMod 2)) V),
      ρ.IsSmooth ∧ ¬ ρ.IsTrivial := by
  refine ⟨MonoidAlgebra ℚ (Multiplicative (ZMod 2)), inferInstance, inferInstance, inferInstance,
    cantorCoordZeroRep,
    IsSmooth.comp (ρ := leftRegular ℚ (Multiplicative (ZMod 2))) (continuous_apply 0),
    fun htriv ↦ ?_⟩
  let g : ℕ → Multiplicative (ZMod 2) := fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hact := cantorCoordZeroRep.isTrivial_apply g (MonoidAlgebra.single 1 1)
  have hcoeff := congrArg (fun x ↦ x.coeff (Multiplicative.ofAdd (1 : ZMod 2))) hact
  simp only [cantorCoordZeroRep_def, MonoidHom.comp_apply, Pi.evalMonoidHom_apply, g,
    ofMulAction_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hcoeff
  have h10 : (1 : Multiplicative (ZMod 2)) ≠ Multiplicative.ofAdd (1 : ZMod 2) := by decide
  rw [Finsupp.single_eq_of_ne h10.symm] at hcoeff
  exact one_ne_zero hcoeff

/-- Negative non-vacuity witness for `IsSmooth` on a `[Nontrivial]` module: the `ℚ`-valued
finitely supported permutation module (`leftRegular`) of the compact Cantor group
`ℕ → Multiplicative (ZMod 2)` is not smooth because the point mass at `1` has singleton
stabilizer. -/
theorem not_isSmooth_cantor_leftRegular :
    ¬ (leftRegular ℚ (ℕ → Multiplicative (ZMod 2))).IsSmooth := by
  intro hsm
  obtain ⟨U, hU⟩ := isSmooth_iff_exists_openSubgroup.mp hsm (MonoidAlgebra.single 1 1)
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.mp U.isOpen 1 U.one_mem
  classical
  let n : ℕ := I.sup id + 1
  have hn : n ∉ I := by
    intro hm
    have hle : n ≤ I.sup id := Finset.le_sup (f := id) hm
    omega
  let g : ℕ → Multiplicative (ZMod 2) :=
    Function.update 1 n (Multiplicative.ofAdd (1 : ZMod 2))
  have hgU : g ∈ U := by
    refine hIu fun i hi ↦ ?_
    have hine : i ≠ n := fun h ↦ hn (h ▸ hi)
    simpa only [g, Function.update_of_ne hine] using (hu i hi).2
  have hfix := mem_stabilizer.mp (hU hgU)
  have hcoeff := congrArg (fun x ↦ x.coeff g) hfix
  simp only [ofMulAction_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] at hcoeff
  have hgne : (1 : ℕ → Multiplicative (ZMod 2)) ≠ g := by
    intro heq
    have hgn : (1 : Multiplicative (ZMod 2)) = g n := congrFun heq n
    simp only [g, Function.update_self] at hgn
    exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hgn.symm
  rw [Finsupp.single_eq_of_ne hgne.symm] at hcoeff
  exact one_ne_zero hcoeff

/-- Unipotent shear representation of discrete `Multiplicative ℤ` on `ℚ × ℚ` given by
`n ↦ ((x, y) ↦ (x + n * y, y))`. -/
private def intShearRep : Representation ℚ (Multiplicative ℤ) (ℚ × ℚ) where
  toFun g :=
    { toFun p := (p.1 + ((Multiplicative.toAdd g : ℤ) : ℚ) * p.2, p.2)
      map_add' p q := Prod.ext (by simp; ring) rfl
      map_smul' c p := Prod.ext (by simp; ring) rfl }
  map_one' := LinearMap.ext fun p ↦ Prod.ext (by simp) rfl
  map_mul' g₁ g₂ := LinearMap.ext fun p ↦ Prod.ext (by simp; ring) rfl

@[simp, grind =]
private theorem intShearRep_apply (g : Multiplicative ℤ) (p : ℚ × ℚ) :
    intShearRep g p = (p.1 + ((Multiplicative.toAdd g : ℤ) : ℚ) * p.2, p.2) :=
  rfl

/-- Positive non-vacuity witness for `IsAdmissible`: there exists a `[Nontrivial]` module carrying
a non-trivial admissible representation of discrete `Multiplicative ℤ` over `ℚ`. -/
theorem exists_nontrivial_isAdmissible :
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V) (_ : Nontrivial V)
      (ρ : Representation ℚ (Multiplicative ℤ) V),
      ρ.IsAdmissible ∧ ¬ ρ.IsTrivial := by
  refine ⟨ℚ × ℚ, inferInstance, inferInstance, inferInstance, intShearRep,
    isAdmissible_of_finite inferInstance, fun htriv ↦ ?_⟩
  have h := intShearRep.isTrivial_apply (Multiplicative.ofAdd (1 : ℤ)) (0, 1)
  have hfst := congrArg Prod.fst h
  norm_num [intShearRep_apply] at hfst

/-- Negative non-vacuity witness for `IsAdmissible` among smooth representations: on discrete
`Multiplicative ℤ`, the representation on `ℕ →₀ ℚ` is smooth but not admissible. -/
theorem not_isAdmissible_int_finsupp :
    (trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).IsSmooth ∧
      ¬ (trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).IsAdmissible := by
  refine ⟨inferInstance, fun hadm ↦ ?_⟩
  let K : OpenSubgroup (Multiplicative ℤ) := ⟨⊥, isOpen_discrete _⟩
  have hK : IsCompact (K : Set (Multiplicative ℤ)) := by
    change IsCompact ((⊥ : Subgroup (Multiplicative ℤ)) : Set (Multiplicative ℤ))
    rw [Subgroup.coe_bot]
    exact isCompact_singleton
  have hfin : Module.Finite ℚ
      (invariants ((trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).comp K.toSubgroup.subtype)) :=
    hadm.finite_invariants K hK
  have htop :
      invariants ((trivial ℚ (Multiplicative ℤ) (ℕ →₀ ℚ)).comp K.toSubgroup.subtype) = ⊤ :=
    eq_top_iff.mpr fun _ _ _ ↦ rfl
  have : Module.Finite ℚ (⊤ : Submodule ℚ (ℕ →₀ ℚ)) := htop ▸ hfin
  have : Module.Finite ℚ (ℕ →₀ ℚ) := Module.Finite.equiv Submodule.topEquiv
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℚ))
  exact not_finite ℕ

end NonVacuityWitnesses

end Representation
