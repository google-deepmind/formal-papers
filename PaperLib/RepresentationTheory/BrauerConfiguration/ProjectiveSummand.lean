module

public import PaperLib.RepresentationTheory.BrauerConfiguration.Symmetric

import TauCeti.RingTheory.Idempotents.Projective

/-!
# Projective Left Summands, Orbit-Step Elements, Orbit Branches, and Explicit Bases

Structure of the principal projective left summands $P(U) = \Lambda_\Gamma(K)\overline{e}_U$ of a
pruned Brauer configuration algebra $\Lambda_\Gamma(K) = K Q_\Gamma / I_\Gamma$ over a field $K$
for a nondegenerate Brauer configuration $\Gamma$ on a finite angle type $H$:

1. **Projective summands, radicals, socles, orbit steps, and branches**: $P(U)$, $\overline{e}_U$,
   $\overline{C}_U$, radical $R(U) = \{x \in P(U) \mid \varepsilon_U(x) = 0\}$, socle
   $S(U) = \Lambda_\Gamma(K)\overline{C}_U = K\overline{C}_U$, $m$-step orbit elements $u_{h, m}$
   with left basis-action laws, orbit chains $M_{h, j}$, and orbit branches $M_h = M_{h, \ell(h)}$.
2. **Projectivity, indecomposability, locality, radical, and simple head**: $P(U)$ is projective,
   indecomposable, has local endomorphism ring, and has unique maximal proper submodule
   $\mathrm{rad}(P(U)) = R(U)$ with simple $1$-dimensional head $P(U) / \mathrm{rad}(P(U))$.
3. **Explicit $K$-bases and exact dimension formulas**: canonical `Module.Basis` families over $K$
   and exact `Module.finrank` formulas for $P(U)$, $R(U)$, $\mathrm{rad}(P(U))$, $M_{h, j}$, $M_h$,
   and $S(U)$, with witnesses on `loopBrauerGraph` and `intervalBrauerGraph`.

## Main declarations

- Summands, radicals, socles, orbit steps, and branches: `BrauerConfiguration.projSummand`,
  `projIdem`, `projSpecialCycle`, `projRadical`, `projSocle`, `orbitStepElem`,
  `toAlgebra_smul_orbitStepElem`, `properOrbit_smul_orbitStepElem`, `orbitChainSubmodule`,
  `orbitBranchSubmodule`.
- Projectivity, locality, radical, and head: `BrauerConfiguration.instProjectiveProjSummand`,
  `isIndecomposableModule_projSummand`, `isLocalRing_end_projSummand`, `le_projRadical_of_ne_top`,
  `isCoatom_projRadical`, `jacobson_projSummand`, `isSimpleModule_quotient_jacobson_projSummand`,
  `finrank_quotient_jacobson_projSummand`.
- Explicit $K$-bases and dimensions: `BrauerConfiguration.projSummandBasis`, `projRadicalBasis`,
  `jacobsonProjSummandBasis`, `orbitChainBasis`, `orbitBranchBasis`, `projSocleBasis`,
  `finrank_projSummand`, `finrank_projRadical`, `finrank_jacobson_projSummand`, `finrank_projSocle`,
  `finrank_orbitChainSubmodule`, `finrank_orbitBranchSubmodule`.
-/

@[expose] public section

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

/-! ### 1. Projective Left Summands, Radicals, Socles, Orbit Steps, and Orbit Branches -/

section UnconditionalSummandAndRadical
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H) (U : Γ.Polygon)

/-- The **projective left summand** $P(U) := \Lambda_\Gamma(K)\overline{e}_U$ at $U$. -/
noncomputable def projSummand : Ideal (Γ.BrauerAlgebra K) := Ideal.span {Γ.vertexIdem K U}

/-- Definitional unfolding of `BrauerConfiguration.projSummand`. -/
lemma projSummand_def : Γ.projSummand K U = Ideal.span {Γ.vertexIdem K U} := rfl

/-- Membership in $P(U)$: $x \in P(U) \iff x \overline{e}_U = x$. -/
@[simp, grind =] theorem mem_projSummand_iff {x : Γ.BrauerAlgebra K} :
    x ∈ Γ.projSummand K U ↔ x * Γ.vertexIdem K U = x :=
  mem_span_singleton_iff_mul_eq_self (Γ.vertexIdem_mul_self K U)

/-- Finite-dimensionality of $P(U)$ over $K$. -/
instance instFiniteDimensionalProjSummand : FiniteDimensional K (Γ.projSummand K U) :=
  Module.Finite.of_injective ((Γ.projSummand K U).subtype.restrictScalars K) Subtype.val_injective

/-- Finite-dimensionality over $K$ of every $\Lambda_\Gamma(K)$-submodule of $P(U)$. -/
instance instFiniteDimensionalSubmoduleProjSummand
    (N : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U)) : FiniteDimensional K ↥N :=
  Module.Finite.of_injective (N.subtype.restrictScalars K) Subtype.val_injective

/-- Distinguished idempotent generator $\overline{e}_U \in P(U)$. -/
noncomputable def projIdem : Γ.projSummand K U :=
  ⟨Γ.vertexIdem K U, (Γ.mem_projSummand_iff K U).mpr (Γ.vertexIdem_mul_self K U)⟩

/-- Coercion of `BrauerConfiguration.projIdem` into `BrauerConfiguration.BrauerAlgebra` is
`BrauerConfiguration.vertexIdem`. -/
@[simp, grind =] theorem coe_projIdem :
    (Γ.projIdem K U : Γ.BrauerAlgebra K) = Γ.vertexIdem K U := rfl

/-- The idempotent generator $\overline{e}_U \in P(U)$ is nonzero. -/
theorem projIdem_ne_zero : Γ.projIdem K U ≠ 0 :=
  fun h ↦ Γ.vertexIdem_ne_zero K U (congrArg Subtype.val h)

/-- Every projective left summand $P(U)$ is nontrivial. -/
instance instNontrivialProjSummand : Nontrivial (Γ.projSummand K U) :=
  ⟨⟨Γ.projIdem K U, 0, Γ.projIdem_ne_zero K U⟩⟩

/-- **Projectivity of $P(U)$**: $P(U) = \Lambda_\Gamma(K)\overline{e}_U$ is projective. -/
instance instProjectiveProjSummand : Module.Projective (Γ.BrauerAlgebra K) (Γ.projSummand K U) :=
  IsIdempotentElem.projective_span_singleton (Γ.vertexIdem_mul_self K U)

/-- The **radical submodule** $R(U) := \{x \in P(U) \mid \varepsilon_U(x) = 0\} \le P(U)$. -/
noncomputable def projRadical : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U) where
  carrier := {x | Γ.augAlgHom K U x.val = 0}
  add_mem' {x y} hx hy := by
    change Γ.augAlgHom K U (x.val + y.val) = 0; rw [map_add, hx, hy, add_zero]
  zero_mem' := map_zero (Γ.augAlgHom K U)
  smul_mem' a {x} hx := by
    change Γ.augAlgHom K U (a * x.val) = 0; rw [map_mul, hx, mul_zero]

/-- Carrier characterization of `BrauerConfiguration.projRadical`. -/
lemma projRadical_def : (Γ.projRadical K U : Set (Γ.projSummand K U)) =
    {x | Γ.augAlgHom K U x.val = 0} := rfl

/-- Membership in $R(U)$: $x \in R(U) \iff \varepsilon_U(x) = 0$. -/
@[simp, grind =] theorem mem_projRadical_iff {x : Γ.projSummand K U} :
    x ∈ Γ.projRadical K U ↔ Γ.augAlgHom K U x.val = 0 := Iff.rfl

/-- Coordinate characterization: $x \in R(U) \iff \varphi_{\iota_{\mathrm{id}}(U)}(x) = 0$. -/
theorem mem_projRadical_iff_coordLinear {x : Γ.projSummand K U} :
    x ∈ Γ.projRadical K U ↔ Γ.coordLinear K (.idem U) x.val = 0 := Iff.rfl

/-- Canonical $K$-linear isomorphism $P(U) / R(U) \simeq_K K$ induced by $\varepsilon_U$. -/
noncomputable def quotientProjRadicalLinearEquiv :
    (Γ.projSummand K U ⧸ Γ.projRadical K U) ≃ₗ[K] K where
  toLinearMap := Submodule.liftQ ((Γ.projRadical K U).restrictScalars K)
    ((Γ.augAlgHom K U).toLinearMap.comp ((Γ.projSummand K U).subtype.restrictScalars K))
    (fun _ hx ↦ (Γ.mem_projRadical_iff K U).mp hx)
  invFun c := Submodule.Quotient.mk (c • Γ.projIdem K U)
  left_inv q := by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (p := Γ.projRadical K U)
        (Γ.augAlgHom K U x.val • Γ.projIdem K U) = Submodule.Quotient.mk (p := Γ.projRadical K U) x
    rw [Submodule.Quotient.eq, Γ.mem_projRadical_iff K U]
    change Γ.augAlgHom K U (Γ.augAlgHom K U x.val • Γ.vertexIdem K U - x.val) = 0
    rw [map_sub, map_smul, Γ.augAlgHom_vertexIdem_self K U, smul_eq_mul, mul_one, sub_self]
  right_inv c := by
    change Γ.augAlgHom K U (c • Γ.vertexIdem K U) = c
    rw [map_smul, Γ.augAlgHom_vertexIdem_self K U, smul_eq_mul, mul_one]

/-- Evaluating `BrauerConfiguration.quotientProjRadicalLinearEquiv` on a coset applies
$\varepsilon_U$. -/
@[simp, grind =] lemma quotientProjRadicalLinearEquiv_mk (x : Γ.projSummand K U) :
    Γ.quotientProjRadicalLinearEquiv K U (Submodule.Quotient.mk x) = Γ.augAlgHom K U x.val := rfl

/-- The inverse of `BrauerConfiguration.quotientProjRadicalLinearEquiv` scales `projIdem`. -/
@[simp, grind =] lemma quotientProjRadicalLinearEquiv_symm_apply (c : K) :
    (Γ.quotientProjRadicalLinearEquiv K U).symm c =
      Submodule.Quotient.mk (c • Γ.projIdem K U) := rfl

/-- The quotient $P(U) / R(U)$ has $K$-dimension $1$. -/
theorem finrank_quotient_projRadical :
    Module.finrank K (Γ.projSummand K U ⧸ Γ.projRadical K U) = 1 := by
  rw [(Γ.quotientProjRadicalLinearEquiv K U).finrank_eq, Module.finrank_self]
end UnconditionalSummandAndRadical

section NondegenerateSummandStructure
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

/-- Coordinate characterization of $P(U)$: $x \in P(U) \iff \forall \beta \in \mathcal{B}_\Gamma$,
$s(p(\beta)) \neq U \implies \varphi_\beta(x) = 0$. -/
theorem mem_projSummand_iff_coordLinear {x : Γ.BrauerAlgebra K} :
    x ∈ Γ.projSummand K U ↔ ∀ b : Γ.BasisIndex, b.sourcePolygon ≠ U → Γ.coordLinear K b x = 0 := by
  classical
  cases nonempty_fintype H
  rw [Γ.mem_projSummand_iff K U]
  refine ⟨fun hx b hb ↦ ?_, fun hcoord ↦ ?_⟩
  · conv_lhs => rw [← hx, ← Γ.sum_coordLinear_smul_toAlgebra K x]
    rw [Finset.sum_mul, map_sum]; refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [smul_mul_assoc, map_smul, Γ.toAlgebra_mul_vertexIdem K b' U]
    by_cases hU : U = b'.sourcePolygon
    · have hne : b ≠ b' := fun he ↦ hb (he ▸ hU.symm)
      rw [ite_eq_left hU, Γ.coordLinear_toAlgebra_of_ne K hne, smul_zero]
    · rw [ite_eq_right hU, map_zero, smul_zero]
  · conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K x]
    conv_rhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K x]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, Γ.toAlgebra_mul_vertexIdem K b U]
    by_cases hU : U = b.sourcePolygon
    · rw [ite_eq_left hU]
    · rw [ite_eq_right hU, smul_zero, hcoord b (Ne.symm hU), zero_smul]

/-- Distinguished polygon special-cycle element $\overline{C}_U \in P(U)$. -/
noncomputable def projSpecialCycle : Γ.projSummand K U :=
  ⟨Γ.polygonSpecialCycle K U, (Γ.mem_projSummand_iff K U).mpr <| by
    classical
    rw [← BasisIndex.toAlgebra_specialCycle, Γ.toAlgebra_mul_vertexIdem K,
      BasisIndex.sourcePolygon_specialCycle, ite_eq_left rfl, BasisIndex.toAlgebra_specialCycle]⟩

/-- Coercion of `BrauerConfiguration.projSpecialCycle` into `BrauerConfiguration.BrauerAlgebra` is
`BrauerConfiguration.polygonSpecialCycle`. -/
@[simp, grind =] theorem coe_projSpecialCycle :
    (Γ.projSpecialCycle K U : Γ.BrauerAlgebra K) = Γ.polygonSpecialCycle K U := rfl

/-- The special-cycle element $\overline{C}_U \in P(U)$ is nonzero. -/
theorem projSpecialCycle_ne_zero : Γ.projSpecialCycle K U ≠ 0 := fun h ↦ by
  have h1 := congrArg (Γ.frobeniusForm K ∘ Subtype.val) h
  simp only [Function.comp_apply, coe_projSpecialCycle, frobeniusForm_polygonSpecialCycle,
    ZeroMemClass.coe_zero, map_zero] at h1; exact one_ne_zero h1

/-- The special-cycle element $\overline{C}_U$ belongs to $R(U)$. -/
theorem projSpecialCycle_mem_projRadical : Γ.projSpecialCycle K U ∈ Γ.projRadical K U := by
  rw [Γ.mem_projRadical_iff K U, coe_projSpecialCycle, Γ.augAlgHom_polygonSpecialCycle K U U]

/-- The **socle submodule** $S(U) := \Lambda_\Gamma(K)\overline{C}_U \le P(U)$. -/
noncomputable def projSocle : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U) :=
  Submodule.span (Γ.BrauerAlgebra K) {Γ.projSpecialCycle K U}

/-- Definitional unfolding of `BrauerConfiguration.projSocle`. -/
lemma projSocle_def :
    Γ.projSocle K U = Submodule.span (Γ.BrauerAlgebra K) {Γ.projSpecialCycle K U} := rfl

/-- Left action on $\overline{C}_U$: $a \cdot \overline{C}_U = \varepsilon_U(a)\overline{C}_U$. -/
theorem smul_projSpecialCycle (a : Γ.BrauerAlgebra K) :
    a • Γ.projSpecialCycle K U = Γ.augAlgHom K U a • Γ.projSpecialCycle K U := by
  classical
  cases nonempty_fintype H
  apply Subtype.ext
  change a * Γ.polygonSpecialCycle K U = Γ.augAlgHom K U a • Γ.polygonSpecialCycle K U
  conv_lhs => rw [← Γ.sum_coordLinear_smul_toAlgebra K a]
  rw [Finset.sum_mul, Finset.sum_eq_single (BasisIndex.idem U)]
  · rw [smul_mul_assoc, BasisIndex.toAlgebra_idem, ← BasisIndex.toAlgebra_specialCycle,
      Γ.vertexIdem_mul_toAlgebra K U (.specialCycle U), BasisIndex.targetPolygon_specialCycle,
      ite_eq_left rfl, BasisIndex.toAlgebra_specialCycle, augAlgHom_apply]
  · intro b _ hb; rw [smul_mul_assoc]
    cases b with
    | idem V =>
      rw [BasisIndex.toAlgebra_idem, ← BasisIndex.toAlgebra_specialCycle,
        Γ.vertexIdem_mul_toAlgebra K V (.specialCycle U), BasisIndex.targetPolygon_specialCycle,
        ite_eq_right (fun h ↦ hb (congrArg BasisIndex.idem h)), smul_zero]
    | properOrbit _ _ _ _ | specialCycle _ =>
      rw [Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem K (fun _ he ↦ by cases he) U, smul_zero]
  · intro hnot; exact absurd (Finset.mem_univ _) hnot

/-- As $K$-subspaces of $P(U)$, $\Lambda_\Gamma(K)\overline{C}_U = K\overline{C}_U$. -/
theorem projSocle_restrictScalars_eq_span :
    (Γ.projSocle K U).restrictScalars K = Submodule.span K {Γ.projSpecialCycle K U} := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [Submodule.restrictScalars_mem, projSocle, Submodule.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx; rw [Γ.smul_projSpecialCycle K U a]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, Submodule.restrictScalars_mem]
    exact Submodule.mem_span_singleton_self _

/-- Membership in $S(U)$: $x \in S(U) \iff \exists c \in K,\; x = c \cdot \overline{C}_U$. -/
@[simp, grind =] theorem mem_projSocle_iff {x : Γ.projSummand K U} :
    x ∈ Γ.projSocle K U ↔ ∃ c : K, x = c • Γ.projSpecialCycle K U := by
  change x ∈ (Γ.projSocle K U).restrictScalars K ↔ _
  rw [Γ.projSocle_restrictScalars_eq_span K U, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- The socle submodule $S(U)$ is contained in $R(U)$. -/
theorem projSocle_le_projRadical : Γ.projSocle K U ≤ Γ.projRadical K U :=
  Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Γ.projSpecialCycle_mem_projRadical K U))

/-- The **$m$-step orbit element** $u_{h, m} \in P(U)$: $\overline{C(h, m)}$ for
$1 \le m < \ell(h)$, $\overline{C}_U$ for $m = \ell(h)$, and $0$ otherwise. -/
noncomputable def orbitStepElem (h : H) (hp : Γ.polygonOf h = U) (m : ℕ) : Γ.projSummand K U :=
  if hm : 0 < m ∧ m < Γ.specialCycleLength h then
    ⟨(BasisIndex.properOrbit h m hm.1 hm.2).toAlgebra K,
      (Γ.mem_projSummand_iff K U).mpr <| by
        classical
        rw [Γ.toAlgebra_mul_vertexIdem K, BasisIndex.sourcePolygon_properOrbit,
          ite_eq_left hp.symm]⟩
  else if m = Γ.specialCycleLength h then Γ.projSpecialCycle K U else 0

/-- Definitional unfolding of `BrauerConfiguration.orbitStepElem` in $\Lambda_\Gamma(K)$. -/
lemma orbitStepElem_def (h : H) (hp : Γ.polygonOf h = U) (m : ℕ) :
    (Γ.orbitStepElem K U h hp m : Γ.BrauerAlgebra K) =
      if hm : 0 < m ∧ m < Γ.specialCycleLength h then
        (BasisIndex.properOrbit h m hm.1 hm.2).toAlgebra K
      else if m = Γ.specialCycleLength h then Γ.polygonSpecialCycle K U else 0 := by
  rw [orbitStepElem]; split_ifs <;> rfl

/-- The $0$-step orbit element $u_{h, 0}$ vanishes. -/
@[simp, grind =] theorem orbitStepElem_zero (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitStepElem K U h hp 0 = 0 := by
  have hpos := Γ.specialCycleLength_pos h
  rw [orbitStepElem, dite_eq_right (fun hm ↦ Nat.lt_irrefl 0 hm.1), ite_eq_right hpos.ne]

/-- For $1 \le m < \ell(h)$, the algebra element underlying $u_{h, m}$ is $\overline{C(h, m)}$. -/
theorem orbitStepElem_of_lt (h : H) (hp : Γ.polygonOf h = U) {m : ℕ}
    (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
    (Γ.orbitStepElem K U h hp m : Γ.BrauerAlgebra K) =
      (BasisIndex.properOrbit h m hm_pos hm_lt).toAlgebra K := by
  rw [orbitStepElem, dite_eq_left ⟨hm_pos, hm_lt⟩]

/-- At step $m = \ell(h)$, $u_{h, \ell(h)} = \overline{C}_U$. -/
@[grind =] theorem orbitStepElem_specialCycleLength (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitStepElem K U h hp (Γ.specialCycleLength h) = Γ.projSpecialCycle K U := by
  rw [orbitStepElem, dite_eq_right (fun hm ↦ Nat.lt_irrefl _ hm.2), ite_eq_left rfl]

/-- For $m > \ell(h)$, the $m$-step orbit element $u_{h, m}$ vanishes. -/
theorem orbitStepElem_of_gt (h : H) (hp : Γ.polygonOf h = U) {m : ℕ}
    (hm_gt : Γ.specialCycleLength h < m) : Γ.orbitStepElem K U h hp m = 0 := by
  rw [orbitStepElem, dite_eq_right (fun hm ↦ by omega), ite_eq_right (by omega)]

/-- Every orbit-step element $u_{h, m}$ lies in $R(U)$. -/
theorem orbitStepElem_mem_projRadical (h : H) (hp : Γ.polygonOf h = U) (m : ℕ) :
    Γ.orbitStepElem K U h hp m ∈ Γ.projRadical K U := by
  by_cases hm : 0 < m ∧ m < Γ.specialCycleLength h
  · rw [Γ.mem_projRadical_iff K U, Γ.orbitStepElem_of_lt K U h hp hm.1 hm.2, augAlgHom_apply]
    exact Γ.coordLinear_toAlgebra_of_ne K fun he ↦ by cases he
  · by_cases heq : m = Γ.specialCycleLength h
    · rw [heq, Γ.orbitStepElem_specialCycleLength K U h hp]
      exact Γ.projSpecialCycle_mem_projRadical K U
    · rw [orbitStepElem, dite_eq_right hm, ite_eq_right heq]; exact Submodule.zero_mem _

/-- Complete normal-form basis left-action table on $u_{h, m}$ ($1 \le m \le \ell(h)$). -/
theorem toAlgebra_smul_orbitStepElem [DecidableEq H] [DecidableRel Γ.ψ.r]
    (h : H) (hp : Γ.polygonOf h = U) {m : ℕ}
    (hm_pos : 0 < m) (hm_le : m ≤ Γ.specialCycleLength h) (b : Γ.BasisIndex) :
    b.toAlgebra K • Γ.orbitStepElem K U h hp m =
      match b with
      | .idem V => if V = Γ.polygonOf ((Γ.σ ^ m) h) then Γ.orbitStepElem K U h hp m else 0
      | .properOrbit h' m' _ _ =>
        if h' = (Γ.σ ^ m) h ∧ m < Γ.specialCycleLength h then Γ.orbitStepElem K U h hp (m + m')
        else 0
      | .specialCycle _ => 0 := by
  cases b with
  | idem V =>
    apply Subtype.ext; dsimp only; rcases lt_or_eq_of_le hm_le with hm_lt | rfl
    · change (BasisIndex.idem V).toAlgebra K * (Γ.orbitStepElem K U h hp m : _) = _
      rw [Γ.orbitStepElem_of_lt K U h hp hm_pos hm_lt, BasisIndex.toAlgebra_idem,
        Γ.vertexIdem_mul_toAlgebra K, BasisIndex.targetPolygon_properOrbit]
      by_cases hV : V = Γ.polygonOf ((Γ.σ ^ m) h)
      · rw [ite_eq_left hV, ite_eq_left hV, Γ.orbitStepElem_of_lt K U h hp hm_pos hm_lt]
      · rw [ite_eq_right hV, ite_eq_right hV, Submodule.coe_zero]
    · have hpol : Γ.polygonOf ((Γ.σ ^ Γ.specialCycleLength h) h) = U := by
        rw [Γ.σ_pow_specialCycleLength_apply, hp]
      change (BasisIndex.idem V).toAlgebra K * (Γ.orbitStepElem K U h hp _ : _) = _
      rw [Γ.orbitStepElem_specialCycleLength K U h hp, coe_projSpecialCycle,
        BasisIndex.toAlgebra_idem, ← BasisIndex.toAlgebra_specialCycle,
        Γ.vertexIdem_mul_toAlgebra K V (.specialCycle U),
        BasisIndex.targetPolygon_specialCycle, BasisIndex.toAlgebra_specialCycle, hpol]
      by_cases hV : V = U
      · rw [ite_eq_left hV, ite_eq_left hV, coe_projSpecialCycle]
      · rw [ite_eq_right hV, ite_eq_right hV, Submodule.coe_zero]
  | properOrbit h' m' hm'_pos hm'_lt =>
    apply Subtype.ext; dsimp only; rcases lt_or_eq_of_le hm_le with hm_lt | rfl
    · change (BasisIndex.properOrbit h' m' hm'_pos hm'_lt).toAlgebra K *
          (Γ.orbitStepElem K U h hp m : _) = _
      rw [Γ.orbitStepElem_of_lt K U h hp hm_pos hm_lt,
        Γ.properOrbit_mul_properOrbit K h m hm_pos hm_lt h' m' hm'_pos hm'_lt]
      by_cases hh : h' = (Γ.σ ^ m) h
      · have hcond : h' = (Γ.σ ^ m) h ∧ m < Γ.specialCycleLength h := ⟨hh, hm_lt⟩
        rw [ite_eq_left hh, ite_eq_left hcond]
        by_cases hsum : m + m' < Γ.specialCycleLength h
        · rw [dite_eq_left hsum, Γ.orbitStepElem_of_lt K U h hp (by omega) hsum]
        · rw [dite_eq_right hsum]; by_cases heq : m + m' = Γ.specialCycleLength h
          · rw [ite_eq_left heq, heq, hp, Γ.orbitStepElem_specialCycleLength K U h hp]; rfl
          · rw [ite_eq_right heq, Γ.orbitStepElem_of_gt K U h hp (by omega), Submodule.coe_zero]
      · rw [ite_eq_right hh, ite_eq_right (fun hc ↦ hh hc.1), Submodule.coe_zero]
    · change (BasisIndex.properOrbit h' m' hm'_pos hm'_lt).toAlgebra K *
          (Γ.orbitStepElem K U h hp _ : _) = _
      rw [Γ.orbitStepElem_specialCycleLength K U h hp, coe_projSpecialCycle,
        Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem K (fun _ he ↦ by cases he) U,
        ite_eq_right (fun hc ↦ Nat.lt_irrefl _ hc.2), Submodule.coe_zero]
  | specialCycle V =>
    apply Subtype.ext; dsimp only; rcases lt_or_eq_of_le hm_le with hm_lt | rfl
    · change (BasisIndex.specialCycle V).toAlgebra K * (Γ.orbitStepElem K U h hp m : _) = 0
      rw [Γ.orbitStepElem_of_lt K U h hp hm_pos hm_lt, BasisIndex.toAlgebra_specialCycle,
        Γ.polygonSpecialCycle_mul_toAlgebra_of_ne_idem K V (fun _ he ↦ by cases he)]
    · change (BasisIndex.specialCycle V).toAlgebra K * (Γ.orbitStepElem K U h hp _ : _) = 0
      rw [Γ.orbitStepElem_specialCycleLength K U h hp, coe_projSpecialCycle,
        Γ.toAlgebra_mul_polygonSpecialCycle_of_ne_idem K (fun _ he ↦ by cases he) U]

/-- Exact orbit-step transition: for $1 \le m < r \le \ell(h)$,
$b_{\iota_{\mathrm{orb}}(\sigma^m(h), r - m)} \cdot u_{h, m} = u_{h, r}$. -/
theorem properOrbit_smul_orbitStepElem (h : H) (hp : Γ.polygonOf h = U) {m r : ℕ}
    (hm_pos : 0 < m) (hmr : m < r) (hr_le : r ≤ Γ.specialCycleLength h) :
    (BasisIndex.properOrbit (Γ := Γ) ((Γ.σ ^ m) h) (r - m) (by omega)
        (by rw [Γ.specialCycleLength_σ_pow]; omega)).toAlgebra K •
      Γ.orbitStepElem K U h hp m = Γ.orbitStepElem K U h hp r := by
  classical
  rw [Γ.toAlgebra_smul_orbitStepElem K U h hp hm_pos (hmr.le.trans hr_le)]
  have hcond : (Γ.σ ^ m) h = (Γ.σ ^ m) h ∧ m < Γ.specialCycleLength h :=
    ⟨rfl, lt_of_lt_of_le hmr hr_le⟩
  dsimp only; rw [ite_eq_left hcond, Nat.add_sub_of_le hmr.le]

/-- The **orbit-chain submodule** $M_{h, j} \le P(U)$: $M_{h, 0} = \bot$ and
$M_{h, j} = \Lambda_\Gamma(K) u_{h, \ell(h) + 1 - \min(j, \ell(h))}$ for $j \ge 1$. -/
noncomputable def orbitChainSubmodule (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U) :=
  if j = 0 then ⊥
  else Submodule.span (Γ.BrauerAlgebra K)
    {Γ.orbitStepElem K U h hp (Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h))}

/-- Definitional unfolding of `BrauerConfiguration.orbitChainSubmodule`. -/
lemma orbitChainSubmodule_def (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    Γ.orbitChainSubmodule K U h hp j = if j = 0 then ⊥ else Submodule.span (Γ.BrauerAlgebra K)
      {Γ.orbitStepElem K U h hp (Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h))} :=
  rfl

/-- The $0$-th orbit-chain submodule $M_{h, 0}$ is $\bot$. -/
@[simp, grind =] theorem orbitChainSubmodule_zero (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitChainSubmodule K U h hp 0 = ⊥ := rfl

/-- For $1 \le j \le \ell(h)$, $M_{h, j} = \Lambda_\Gamma(K)\, u_{h, \ell(h) + 1 - j}$. -/
theorem orbitChainSubmodule_of_le (h : H) (hp : Γ.polygonOf h = U) {j : ℕ}
    (hj_pos : 1 ≤ j) (hj_le : j ≤ Γ.specialCycleLength h) :
    Γ.orbitChainSubmodule K U h hp j =
      Submodule.span (Γ.BrauerAlgebra K)
        {Γ.orbitStepElem K U h hp (Γ.specialCycleLength h + 1 - j)} := by
  rw [orbitChainSubmodule, ite_eq_right (by omega), Nat.min_eq_left hj_le]

/-- Clamping identity $M_{h, j} = M_{h, \min(j, \ell(h))}$ for all $j \in \mathbb{N}$. -/
theorem orbitChainSubmodule_eq_min (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    Γ.orbitChainSubmodule K U h hp j =
      Γ.orbitChainSubmodule K U h hp (min j (Γ.specialCycleLength h)) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  · have hpos := Γ.specialCycleLength_pos h
    rw [orbitChainSubmodule, orbitChainSubmodule, ite_eq_right hj_pos.ne',
      ite_eq_right (by omega), Nat.min_assoc, Nat.min_self]

/-- For every angle $h \in U$, $M_{h, 1} = S(U)$ since $\ell(h) \ge 1$. -/
@[simp, grind =] theorem orbitChainSubmodule_one (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitChainSubmodule K U h hp 1 = Γ.projSocle K U := by
  rw [Γ.orbitChainSubmodule_of_le K U h hp le_rfl (Γ.specialCycleLength_pos h),
    Nat.add_sub_cancel, Γ.orbitStepElem_specialCycleLength K U h hp, projSocle]

/-- Every orbit-chain submodule $M_{h, j}$ is contained in $R(U)$. -/
theorem orbitChainSubmodule_le_projRadical (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    Γ.orbitChainSubmodule K U h hp j ≤ Γ.projRadical K U := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  · rw [orbitChainSubmodule, ite_eq_right hj_pos.ne', Submodule.span_le, Set.singleton_subset_iff]
    exact Γ.orbitStepElem_mem_projRadical K U h hp _

/-- Monotonicity of the orbit chain: $j_1 \le j_2 \implies M_{h, j_1} \le M_{h, j_2}$. -/
theorem orbitChainSubmodule_mono (h : H) (hp : Γ.polygonOf h = U) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    Γ.orbitChainSubmodule K U h hp j₁ ≤ Γ.orbitChainSubmodule K U h hp j₂ := by
  rcases Nat.eq_zero_or_pos j₁ with rfl | hj₁_pos
  · simp
  · have hpos := Γ.specialCycleLength_pos h
    rw [orbitChainSubmodule, orbitChainSubmodule, ite_eq_right hj₁_pos.ne',
      ite_eq_right (by omega), Submodule.span_le, Set.singleton_subset_iff]
    set m₁ := Γ.specialCycleLength h + 1 - min j₁ (Γ.specialCycleLength h)
    set m₂ := Γ.specialCycleLength h + 1 - min j₂ (Γ.specialCycleLength h)
    rcases eq_or_lt_of_le (show m₂ ≤ m₁ by omega) with heq | hlt
    · rw [← heq]; exact Submodule.mem_span_singleton_self _
    · rw [← Γ.properOrbit_smul_orbitStepElem K U h hp (by omega) hlt (by omega)]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- The **orbit-branch submodule** $M_h := M_{h, \ell(h)} \le P(U)$ attached to $h \in U$. -/
noncomputable def orbitBranchSubmodule (h : H) (hp : Γ.polygonOf h = U) :
    Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U) :=
  Γ.orbitChainSubmodule K U h hp (Γ.specialCycleLength h)

/-- Definitional unfolding of `BrauerConfiguration.orbitBranchSubmodule`. -/
lemma orbitBranchSubmodule_def (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitBranchSubmodule K U h hp = Γ.orbitChainSubmodule K U h hp (Γ.specialCycleLength h) := rfl

/-- Cyclic generator characterization $M_h = \Lambda_\Gamma(K)\, u_{h, 1}$ for every $h \in U$. -/
theorem orbitBranchSubmodule_eq_span_one (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitBranchSubmodule K U h hp =
      Submodule.span (Γ.BrauerAlgebra K) {Γ.orbitStepElem K U h hp 1} := by
  rw [orbitBranchSubmodule,
    Γ.orbitChainSubmodule_of_le K U h hp (Γ.specialCycleLength_pos h) le_rfl,
    Nat.add_comm _ 1, Nat.add_sub_cancel]

/-- When $s(h)$ is truncated ($\ell(h) = 1$), $M_h = M_{h, 1} = S(U)$. -/
theorem orbitBranchSubmodule_of_isTruncated {h : H} (hp : Γ.polygonOf h = U)
    (ht : Γ.IsTruncated (Γ.s h)) : Γ.orbitBranchSubmodule K U h hp = Γ.projSocle K U := by
  have hlen : Γ.specialCycleLength h = 1 := (Γ.isTruncated_iff _).mp ht
  rw [orbitBranchSubmodule, hlen, Γ.orbitChainSubmodule_one K U h hp]

/-- Every orbit branch $M_h$ contains the socle $S(U)$. -/
theorem projSocle_le_orbitBranchSubmodule (h : H) (hp : Γ.polygonOf h = U) :
    Γ.projSocle K U ≤ Γ.orbitBranchSubmodule K U h hp := by
  rw [← Γ.orbitChainSubmodule_one K U h hp, orbitBranchSubmodule]
  exact Γ.orbitChainSubmodule_mono K U h hp (Γ.specialCycleLength_pos h)

/-- Every orbit branch $M_h$ is contained in the radical $R(U)$. -/
theorem orbitBranchSubmodule_le_projRadical (h : H) (hp : Γ.polygonOf h = U) :
    Γ.orbitBranchSubmodule K U h hp ≤ Γ.projRadical K U :=
  Γ.orbitChainSubmodule_le_projRadical K U h hp (Γ.specialCycleLength h)
end NondegenerateSummandStructure

/-! ### 2. Indecomposability, Locality, Jacobson Radical, and Simple 1D Head -/

section LocalityAndHead
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

/-- **Indecomposability of $P(U)$**: $\overline{e}_U$ is primitive, so $P(U)$ is indecomposable. -/
theorem isIndecomposableModule_projSummand :
    IsIndecomposableModule (Γ.BrauerAlgebra K) (Γ.projSummand K U) :=
  (Γ.isPrimitiveIdempotent_vertexIdem K U).isIndecomposableModule

/-- **Local endomorphism ring of $P(U)$**: $\mathrm{End}_{\Lambda_\Gamma(K)}(P(U))$ is local. -/
theorem isLocalRing_end_projSummand :
    IsLocalRing (Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) :=
  isLocalRing_end_of_isIndecomposable
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩)
    (Γ.isIndecomposableModule_projSummand K U)

/-- **Locality of $P(U)$**: every proper submodule $N \neq \top$ satisfies $N \le R(U)$. -/
theorem le_projRadical_of_ne_top {N : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U)}
    (hN : N ≠ ⊤) : N ≤ Γ.projRadical K U := by
  intro x hx; rw [Γ.mem_projRadical_iff K U]; by_contra hc
  apply hN; rw [eq_top_iff]; intro y _
  cases nonempty_fintype H
  classical
  set c := Γ.augAlgHom K U x.val; let z : Γ.BrauerAlgebra K := c⁻¹ • x.val
  let r : Γ.BrauerAlgebra K := z - Γ.vertexIdem K U
  let rPath : pathAlgebra K Γ.QuiverVertex :=
    ∑ b : Γ.BasisIndex, Γ.coordLinear K b r • ofPath b.toTotalPath
  have hr_mk : Ideal.Quotient.mk (Γ.brauerIdeal K) rPath = r := by
    rw [← Γ.mkQBrauerAlgebra_eq_mk K, map_sum]
    simp_rw [map_smul, ← BasisIndex.toAlgebra_def]; exact Γ.sum_coordLinear_smul_toAlgebra K r
  have hr_mem : rPath ∈ arrowIdeal K Γ.QuiverVertex := by
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    cases b with
    | idem V =>
      have h0 : Γ.coordLinear K (.idem V) r = 0 := by
        rw [← augAlgHom_apply, map_sub, map_smul, smul_eq_mul]
        by_cases hUV : V = U
        · subst hUV; rw [Γ.augAlgHom_vertexIdem_self K V, inv_mul_cancel₀ hc, sub_self]
        · rw [← (Γ.mem_projSummand_iff K U).mp x.property, map_mul,
            Γ.augAlgHom_vertexIdem_of_ne K hUV, mul_zero, mul_zero, sub_self]
      rw [h0, zero_smul]; exact Submodule.zero_mem _
    | properOrbit _ _ hm₁ _ =>
      rw [Algebra.smul_def]; refine Ideal.mul_mem_left _ _ (ofPath_mem_arrowIdeal ?_)
      rw [BasisIndex.toTotalPath_properOrbit, length_orbitTotalPath]; exact hm₁
    | specialCycle V =>
      have hl := (Γ.two_le_specialCycleLength_iff_not_isTruncated _).mpr
        (Γ.not_isTruncated_repAngle V)
      rw [Algebra.smul_def]; refine Ideal.mul_mem_left _ _ (ofPath_mem_arrowIdeal ?_)
      rw [BasisIndex.toTotalPath_specialCycle, length_specialCycleTotalPath]; omega
  obtain ⟨u, hu⟩ := (hr_mk ▸ (Γ.isAdmissibleIdeal_brauerIdeal K).isNilpotent_mk_of_mem_arrowIdeal
    hr_mem : IsNilpotent r).neg.isUnit_one_sub
  have hidem_eq : (c⁻¹ • (↑u⁻¹ : Γ.BrauerAlgebra K)) • x = Γ.projIdem K U := by
    apply Subtype.ext; change (c⁻¹ • (↑u⁻¹ : Γ.BrauerAlgebra K)) * x.val = Γ.vertexIdem K U
    have hz_eq : (1 + r) * Γ.vertexIdem K U = z := by
      dsimp only [r, z]
      rw [add_mul, one_mul, sub_mul, smul_mul_assoc, (Γ.mem_projSummand_iff K U).mp x.property,
        Γ.vertexIdem_mul_self K U, add_sub_cancel]
    calc (c⁻¹ • (↑u⁻¹ : Γ.BrauerAlgebra K)) * x.val
        = (↑u⁻¹ : Γ.BrauerAlgebra K) * z := by rw [smul_mul_assoc, mul_smul_comm]
      _ = ((↑u⁻¹ : Γ.BrauerAlgebra K) * ↑u) * Γ.vertexIdem K U := by
            rw [← hz_eq, hu, sub_neg_eq_add, mul_assoc]
      _ = Γ.vertexIdem K U := by rw [Units.inv_mul, one_mul]
  exact (Subtype.ext ((Γ.mem_projSummand_iff K U).mp y.property) : y.val • Γ.projIdem K U = y) ▸
    N.smul_mem y.val (hidem_eq ▸ N.smul_mem _ hx)

/-- $R(U)$ is a maximal proper submodule (`IsCoatom`) of $P(U)$. -/
theorem isCoatom_projRadical : IsCoatom (Γ.projRadical K U) := by
  refine ⟨fun htop ↦ ?_, fun M hM ↦ ?_⟩
  · have hmem : Γ.projIdem K U ∈ Γ.projRadical K U := htop ▸ Submodule.mem_top
    rw [Γ.mem_projRadical_iff K U, coe_projIdem, Γ.augAlgHom_vertexIdem_self K U] at hmem
    exact one_ne_zero hmem
  · by_contra hMtop; exact hM.not_ge (Γ.le_projRadical_of_ne_top K U hMtop)

/-- **Unique maximal submodule of $P(U)$**: $M \le P(U)$ is maximal proper iff $M = R(U)$. -/
theorem isCoatom_iff_eq_projRadical {M : Submodule (Γ.BrauerAlgebra K) (Γ.projSummand K U)} :
    IsCoatom M ↔ M = Γ.projRadical K U := by
  refine ⟨fun hM ↦ ?_, fun h ↦ h ▸ Γ.isCoatom_projRadical K U⟩
  rcases eq_or_lt_of_le (Γ.le_projRadical_of_ne_top K U hM.1) with h | hlt
  · exact h
  · exact absurd (hM.2 _ hlt) (Γ.isCoatom_projRadical K U).1

/-- **Jacobson radical of $P(U)$**: $\mathrm{rad}(P(U)) = R(U)$. -/
@[simp, grind =_] theorem jacobson_projSummand :
    Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U) = Γ.projRadical K U := by
  change sInf {M | IsCoatom M} = Γ.projRadical K U
  refine le_antisymm (sInf_le (Γ.isCoatom_projRadical K U)) (le_sInf fun M hM ↦ ?_)
  rw [(Γ.isCoatom_iff_eq_projRadical K U).mp hM]

/-- The quotient $P(U) / R(U)$ is a simple left $\Lambda_\Gamma(K)$-module. -/
theorem isSimpleModule_quotient_projRadical :
    IsSimpleModule (Γ.BrauerAlgebra K) (Γ.projSummand K U ⧸ Γ.projRadical K U) :=
  isSimpleModule_iff_isCoatom.mpr (Γ.isCoatom_projRadical K U)

/-- **Simplicity of the head $P(U) / \mathrm{rad}(P(U))$**. -/
theorem isSimpleModule_quotient_jacobson_projSummand :
    IsSimpleModule (Γ.BrauerAlgebra K)
      (Γ.projSummand K U ⧸ Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)) := by
  rw [Γ.jacobson_projSummand K U]; exact Γ.isSimpleModule_quotient_projRadical K U

/-- **One-dimensionality of the head $P(U) / \mathrm{rad}(P(U))$** over $K$. -/
theorem finrank_quotient_jacobson_projSummand :
    Module.finrank K
      (Γ.projSummand K U ⧸ Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)) = 1 := by
  rw [Γ.jacobson_projSummand K U]; exact Γ.finrank_quotient_projRadical K U
end LocalityAndHead

/-! ### 3. Explicit $K$-Bases of Projectives, Radicals, Orbit Chains, Orbit Branches, and Socles -/

section ExplicitBases
/-- Index subtype $\{r \in \mathbb{N} \mid \ell(h) + 1 - \min(j, \ell(h)) \le r \le \ell(h)\}$
parametrizing the $K$-basis $\{u_{h, r}\}$ of $M_{h, j}$. -/
abbrev OrbitChainIndex {H : Type*} (Γ : BrauerConfiguration H) (h : H) (j : ℕ) : Type :=
  {r : ℕ // Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h) ≤ r ∧
    r ≤ Γ.specialCycleLength h}

/-- Explicit equivalence `OrbitChainIndex h j ≃ Fin (min j (ℓ h))`. -/
noncomputable def orbitChainIndexEquiv {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
    (h : H) (j : ℕ) : Γ.OrbitChainIndex h j ≃ Fin (min j (Γ.specialCycleLength h)) where
  toFun r := ⟨r.val - (Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h)), by
    have := Γ.specialCycleLength_pos h; have := r.property.1; have := r.property.2; omega⟩
  invFun i := ⟨(Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h)) + (i : ℕ),
    by have := Γ.specialCycleLength_pos h; have := i.isLt; omega,
    by have := Γ.specialCycleLength_pos h; have := i.isLt; omega⟩
  left_inv r := Subtype.ext (by dsimp only; have := r.property.1; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

/-- Underlying integer value of `BrauerConfiguration.orbitChainIndexEquiv`. -/
@[grind =] lemma orbitChainIndexEquiv_apply_val {H : Type*} [Finite H]
    (Γ : BrauerConfiguration H) (h : H) (j : ℕ) (r : Γ.OrbitChainIndex h j) :
    (Γ.orbitChainIndexEquiv h j r : ℕ) =
      r.val - (Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h)) := rfl

/-- Underlying integer value of `(BrauerConfiguration.orbitChainIndexEquiv _ _ _).symm`. -/
@[grind =] lemma orbitChainIndexEquiv_symm_apply_val {H : Type*} [Finite H]
    (Γ : BrauerConfiguration H) (h : H) (j : ℕ) (i : Fin (min j (Γ.specialCycleLength h))) :
    ((Γ.orbitChainIndexEquiv h j).symm i : ℕ) =
      (Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h)) + (i : ℕ) := rfl

/-- `Fintype` instance on `BrauerConfiguration.OrbitChainIndex`. -/
noncomputable instance instFintypeOrbitChainIndex {H : Type*} [Finite H]
    (Γ : BrauerConfiguration H) (h : H) (j : ℕ) : Fintype (Γ.OrbitChainIndex h j) :=
  Fintype.ofEquiv _ (Γ.orbitChainIndexEquiv h j).symm

/-- Index subtype $\{r \in \mathbb{N} \mid 1 \le r \le \ell(h)\}$ of $M_h$. -/
abbrev OrbitBranchIndex {H : Type*} (Γ : BrauerConfiguration H) (h : H) : Type :=
  {r : ℕ // 1 ≤ r ∧ r ≤ Γ.specialCycleLength h}

/-- Explicit equivalence `OrbitBranchIndex h ≃ Fin (ℓ h)`. -/
noncomputable def orbitBranchIndexEquiv {H : Type*} (Γ : BrauerConfiguration H) (h : H) :
    Γ.OrbitBranchIndex h ≃ Fin (Γ.specialCycleLength h) where
  toFun r := ⟨r.val - 1, by have := r.property.1; have := r.property.2; omega⟩
  invFun i := ⟨(i : ℕ) + 1, by omega, by have := i.isLt; omega⟩
  left_inv r := Subtype.ext (by dsimp only; have := r.property.1; omega)
  right_inv i := Fin.ext (by dsimp only; omega)

/-- Underlying integer value of `BrauerConfiguration.orbitBranchIndexEquiv`. -/
@[grind =] lemma orbitBranchIndexEquiv_apply_val {H : Type*} (Γ : BrauerConfiguration H)
    (h : H) (r : Γ.OrbitBranchIndex h) : (Γ.orbitBranchIndexEquiv h r : ℕ) = r.val - 1 := rfl

/-- Underlying integer value of `(BrauerConfiguration.orbitBranchIndexEquiv _ _).symm`. -/
@[grind =] lemma orbitBranchIndexEquiv_symm_apply_val {H : Type*} (Γ : BrauerConfiguration H)
    (h : H) (i : Fin (Γ.specialCycleLength h)) :
    ((Γ.orbitBranchIndexEquiv h).symm i : ℕ) = (i : ℕ) + 1 := rfl

/-- `Fintype` instance on `BrauerConfiguration.OrbitBranchIndex`. -/
noncomputable instance instFintypeOrbitBranchIndex {H : Type*} (Γ : BrauerConfiguration H) (h : H) :
    Fintype (Γ.OrbitBranchIndex h) := Fintype.ofEquiv _ (Γ.orbitBranchIndexEquiv h).symm

section Bases
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

private lemma projSummand_restrictScalars_eq_span :
    (Γ.projSummand K U).restrictScalars K =
      Submodule.span K (Set.range fun b : {b : Γ.BasisIndex // b.sourcePolygon = U} ↦
        b.val.toAlgebra K) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · classical
    cases nonempty_fintype H
    rw [← (Γ.mem_projSummand_iff K U).mp hx, ← Γ.sum_coordLinear_smul_toAlgebra K x, Finset.sum_mul]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    rw [smul_mul_assoc, Γ.toAlgebra_mul_vertexIdem K]
    by_cases hU : U = b.sourcePolygon
    · rw [ite_eq_left hU]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b, hU.symm⟩, rfl⟩)
    · rw [ite_eq_right hU, smul_zero]; exact Submodule.zero_mem _
  · rintro _ ⟨b, rfl⟩
    exact (Γ.mem_projSummand_iff K U).mpr <| by
      classical rw [Γ.toAlgebra_mul_vertexIdem K, ite_eq_left b.property.symm]

/-- **Explicit $K$-basis $\mathcal{B}_{P(U)}$ of $P(U)$** indexed by source-$U$ basis indices. -/
noncomputable def projSummandBasis :
    Module.Basis {b : Γ.BasisIndex // b.sourcePolygon = U} K (Γ.projSummand K U) :=
  (Module.Basis.span ((Γ.linearIndependent_toAlgebra K).comp
      (Subtype.val : {b : Γ.BasisIndex // b.sourcePolygon = U} → Γ.BasisIndex)
      Subtype.val_injective)).map
    { toFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp
            (Γ.projSummand_restrictScalars_eq_span K U) x.val).mpr x.property⟩,
      invFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp (Γ.projSummand_restrictScalars_eq_span K U) x.val).mp x.property⟩,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

/-- The $b$-th basis vector of `BrauerConfiguration.projSummandBasis` is `b.1.toAlgebra K`. -/
@[simp, grind =] theorem coe_projSummandBasis_apply
    (b : {b : Γ.BasisIndex // b.sourcePolygon = U}) :
    (Γ.projSummandBasis K U b : Γ.BrauerAlgebra K) = b.val.toAlgebra K := by
  rw [projSummandBasis, Module.Basis.map_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply _ b)

/-- Coordinates of $x \in P(U)$ in $\mathcal{B}_{P(U)}$ agree with $\varphi_\beta(x)$. -/
@[simp, grind =] theorem projSummandBasis_repr_apply (x : Γ.projSummand K U)
    (b : {b : Γ.BasisIndex // b.sourcePolygon = U}) :
    (Γ.projSummandBasis K U).repr x b = Γ.coordLinear K b.val x.val := by
  have hx : x.val = ((Γ.projSummandBasis K U).repr x).sum (fun b' c ↦ c • b'.val.toAlgebra K) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum,
      coe_projSummandBasis_apply] using
      congrArg Subtype.val ((Γ.projSummandBasis K U).linearCombination_repr x).symm
  conv_rhs => rw [hx, Finsupp.sum, map_sum]
  rw [Finset.sum_eq_single b]
  · rw [map_smul, Γ.coordLinear_toAlgebra_self K, smul_eq_mul, mul_one]
  · intro b' _ hne
    rw [map_smul, Γ.coordLinear_toAlgebra_of_ne K (fun h ↦ hne (Subtype.ext h.symm)), smul_zero]
  · intro hnot; rw [Finsupp.notMem_support_iff.mp hnot, zero_smul, map_zero]

private lemma projRadical_restrictScalars_eq_span :
    (Γ.projRadical K U).restrictScalars K =
      Submodule.span K (Set.range fun b :
        {b : Γ.BasisIndex // b.sourcePolygon = U ∧ b ≠ .idem U} ↦
          Γ.projSummandBasis K U ⟨b.val, b.property.1⟩) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← (Γ.projSummandBasis K U).linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum]
    refine Submodule.sum_mem _ fun b _ ↦ ?_
    by_cases hbid : b.val = .idem U
    · rw [projSummandBasis_repr_apply, hbid, ← augAlgHom_apply, (Γ.mem_projRadical_iff K U).mp hx,
        zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨b.val, b.property, hbid⟩, rfl⟩)
  · rintro _ ⟨b, rfl⟩
    exact (Γ.mem_projRadical_iff K U).mpr <| by
      rw [coe_projSummandBasis_apply, augAlgHom_apply]
      exact Γ.coordLinear_toAlgebra_of_ne K b.property.2.symm

/-- **Explicit $K$-basis $\mathcal{B}_{P(U)} \setminus \{\overline{e}_U\}$ of $R(U)$**. -/
noncomputable def projRadicalBasis :
    Module.Basis {b : Γ.BasisIndex // b.sourcePolygon = U ∧ b ≠ .idem U} K
      (Γ.projRadical K U) :=
  (Module.Basis.span ((Γ.projSummandBasis K U).linearIndependent.comp
      (fun b : {b : Γ.BasisIndex // b.sourcePolygon = U ∧ b ≠ .idem U} ↦
        (⟨b.val, b.property.1⟩ : {b : Γ.BasisIndex // b.sourcePolygon = U}))
      (fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val :
        {b : Γ.BasisIndex // b.sourcePolygon = U} → Γ.BasisIndex) h)))).map
    { toFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp
            (Γ.projRadical_restrictScalars_eq_span K U) x.val).mpr x.property⟩,
      invFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp (Γ.projRadical_restrictScalars_eq_span K U) x.val).mp x.property⟩,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

/-- The $b$-th basis vector of `BrauerConfiguration.projRadicalBasis` is `b.1.toAlgebra K`. -/
@[simp, grind =] theorem coe_projRadicalBasis_apply
    (b : {b : Γ.BasisIndex // b.sourcePolygon = U ∧ b ≠ .idem U}) :
    ((Γ.projRadicalBasis K U b : Γ.projSummand K U) : Γ.BrauerAlgebra K) = b.val.toAlgebra K := by
  rw [projRadicalBasis, Module.Basis.map_apply]
  exact (congrArg (fun z : Γ.projSummand K U ↦ z.val)
    (congrArg Subtype.val (Module.Basis.span_apply _ b))).trans
    (Γ.coe_projSummandBasis_apply K U _)

/-- **Explicit $K$-basis $\mathcal{B}_{P(U)} \setminus \{\overline{e}_U\}$ of
$\mathrm{rad}(P(U))$**. -/
noncomputable def jacobsonProjSummandBasis :
    Module.Basis {b : Γ.BasisIndex // b.sourcePolygon = U ∧ b ≠ .idem U} K
      (Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)) :=
  (Γ.projRadicalBasis K U).map
    { toFun := fun x ↦ ⟨x.val, (Γ.jacobson_projSummand K U).symm ▸ x.property⟩,
      invFun := fun y ↦ ⟨y.val, Γ.jacobson_projSummand K U ▸ y.property⟩,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

/-- The $b$-th basis vector of `BrauerConfiguration.jacobsonProjSummandBasis` is `b.1.toAlgebra K`.
-/
@[simp, grind =] theorem coe_jacobsonProjSummandBasis_apply
    (b : {b : Γ.BasisIndex // b.sourcePolygon = U ∧ b ≠ .idem U}) :
    ((Γ.jacobsonProjSummandBasis K U b : Γ.projSummand K U) : Γ.BrauerAlgebra K) =
      b.val.toAlgebra K := by
  rw [jacobsonProjSummandBasis, Module.Basis.map_apply]
  exact Γ.coe_projRadicalBasis_apply K U b

/-- Every orbit-chain basis element $u_{h, r}$ lies in $M_{h, j}$. -/
theorem orbitStepElem_mem_orbitChainSubmodule (h : H) (hp : Γ.polygonOf h = U) (j : ℕ)
    (r : Γ.OrbitChainIndex h j) :
    Γ.orbitStepElem K U h hp r.val ∈ Γ.orbitChainSubmodule K U h hp j := by
  have hpos := Γ.specialCycleLength_pos h
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · exfalso; have := r.property.1; have := r.property.2; omega
  · rw [orbitChainSubmodule, ite_eq_right hj_pos.ne']
    set m₀ := Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h)
    rcases eq_or_lt_of_le r.property.1 with heq | hlt
    · rw [← heq]; exact Submodule.mem_span_singleton_self _
    · rw [← Γ.properOrbit_smul_orbitStepElem K U h hp (by omega) hlt r.property.2]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

private lemma linearIndependent_orbitStepElem (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    LinearIndependent K (fun r : Γ.OrbitChainIndex h j ↦ Γ.orbitStepElem K U h hp r.val) := by
  let emb : Γ.OrbitChainIndex h j → {b : Γ.BasisIndex // b.sourcePolygon = U} := fun r ↦
    if hr : r.val < Γ.specialCycleLength h then
      ⟨.properOrbit h r.val (by have := r.property.1; omega) hr, hp⟩
    else ⟨.specialCycle U, BasisIndex.sourcePolygon_specialCycle U⟩
  have hemb_inj : Function.Injective emb := by
    intro r₁ r₂ he
    have he' := congrArg (Subtype.val :
      {b : Γ.BasisIndex // b.sourcePolygon = U} → Γ.BasisIndex) he
    dsimp only [emb] at he'; apply Subtype.ext
    by_cases hr₁ : r₁.val < Γ.specialCycleLength h <;> by_cases hr₂ : r₂.val <
        Γ.specialCycleLength h
    · rw [dite_eq_left hr₁, dite_eq_left hr₂] at he'; injection he'
    · rw [dite_eq_left hr₁, dite_eq_right hr₂] at he'; cases he'
    · rw [dite_eq_right hr₁, dite_eq_left hr₂] at he'; cases he'
    · have := r₁.property.2; have := r₂.property.2; omega
  have hfun : (fun r : Γ.OrbitChainIndex h j ↦ Γ.orbitStepElem K U h hp r.val) =
      (Γ.projSummandBasis K U) ∘ emb := funext fun r ↦ Subtype.ext <| by
    simp only [Function.comp_apply, coe_projSummandBasis_apply, emb]
    by_cases hr : r.val < Γ.specialCycleLength h
    · rw [dite_eq_left hr, Γ.orbitStepElem_of_lt K U h hp (by have := r.property.1; omega) hr]
    · have heq : r.val = Γ.specialCycleLength h := by have := r.property.2; omega
      rw [dite_eq_right hr, heq, Γ.orbitStepElem_specialCycleLength K U h hp,
        coe_projSpecialCycle, BasisIndex.toAlgebra_specialCycle]
  rw [hfun]; exact (Γ.projSummandBasis K U).linearIndependent.comp emb hemb_inj

private lemma orbitChainSubmodule_restrictScalars_eq_span (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    (Γ.orbitChainSubmodule K U h hp j).restrictScalars K =
      Submodule.span K (Set.range fun r : Γ.OrbitChainIndex h j ↦
        Γ.orbitStepElem K U h hp r.val) := by
  refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr ?_)
  · rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · rw [Submodule.restrictScalars_mem, orbitChainSubmodule_zero, Submodule.mem_bot] at hx
      rw [hx]; exact Submodule.zero_mem _
    · rw [Submodule.restrictScalars_mem, orbitChainSubmodule, ite_eq_right hj_pos.ne',
        Submodule.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      classical
      cases nonempty_fintype H
      have hpos := Γ.specialCycleLength_pos h
      set m₀ := Γ.specialCycleLength h + 1 - min j (Γ.specialCycleLength h)
      rw [← Γ.sum_coordLinear_smul_toAlgebra K a, Finset.sum_smul]
      refine Submodule.sum_mem _ fun b' _ ↦ ?_
      rw [smul_assoc]; refine Submodule.smul_mem _ _ ?_
      rw [Γ.toAlgebra_smul_orbitStepElem K U h hp (by omega) (by omega) b']
      cases b' with
      | idem _ =>
        dsimp only; split_ifs
        · exact Submodule.subset_span ⟨⟨m₀, le_rfl, by omega⟩, rfl⟩
        · exact Submodule.zero_mem _
      | properOrbit _ m' _ _ =>
        dsimp only; split_ifs
        · by_cases hle : m₀ + m' ≤ Γ.specialCycleLength h
          · exact Submodule.subset_span ⟨⟨m₀ + m', by omega, hle⟩, rfl⟩
          · rw [Γ.orbitStepElem_of_gt K U h hp (by omega)]; exact Submodule.zero_mem _
        · exact Submodule.zero_mem _
      | specialCycle _ => exact Submodule.zero_mem _
  · rintro _ ⟨r, rfl⟩; exact Γ.orbitStepElem_mem_orbitChainSubmodule K U h hp j r

/-- **Explicit $K$-basis $\{u_{h, r}\}$ of $M_{h, j}$** for all $h \in U$ and $j \in \mathbb{N}$. -/
noncomputable def orbitChainBasis (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    Module.Basis (Γ.OrbitChainIndex h j) K (Γ.orbitChainSubmodule K U h hp j) :=
  (Module.Basis.span (v := fun r : Γ.OrbitChainIndex h j ↦ Γ.orbitStepElem K U h hp r.val)
      (by exact Γ.linearIndependent_orbitStepElem K U h hp j)).map
    { toFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp (Γ.orbitChainSubmodule_restrictScalars_eq_span K U h hp j)
          x.val).mpr x.property⟩,
      invFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp (Γ.orbitChainSubmodule_restrictScalars_eq_span K U h hp j)
          x.val).mp x.property⟩,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

/-- The $r$-th basis vector of `BrauerConfiguration.orbitChainBasis` is
`orbitStepElem K U h hp r.1`. -/
@[simp, grind =] theorem coe_orbitChainBasis_apply (h : H) (hp : Γ.polygonOf h = U) (j : ℕ)
    (r : Γ.OrbitChainIndex h j) :
    (Γ.orbitChainBasis K U h hp j r : Γ.projSummand K U) = Γ.orbitStepElem K U h hp r.val := by
  rw [orbitChainBasis, Module.Basis.map_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply _ r)

/-- **Explicit $K$-basis $\{u_{h, r} \mid 1 \le r \le \ell(h)\}$ of $M_h$** for every $h \in U$. -/
noncomputable def orbitBranchBasis (h : H) (hp : Γ.polygonOf h = U) :
    Module.Basis (Γ.OrbitBranchIndex h) K (Γ.orbitBranchSubmodule K U h hp) :=
  ((Γ.orbitChainBasis K U h hp (Γ.specialCycleLength h)).reindex
    ⟨fun r ↦ ⟨r.val, by have := r.property.1; omega, r.property.2⟩,
      fun r ↦ ⟨r.val, by have := r.property.1; omega, r.property.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩).map
    { toFun := fun x ↦ ⟨x.val, x.property⟩, invFun := fun x ↦ ⟨x.val, x.property⟩,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

/-- The $r$-th basis vector of `BrauerConfiguration.orbitBranchBasis` is
`orbitStepElem K U h hp r.1`. -/
@[simp, grind =] theorem coe_orbitBranchBasis_apply (h : H) (hp : Γ.polygonOf h = U)
    (r : Γ.OrbitBranchIndex h) :
    (Γ.orbitBranchBasis K U h hp r : Γ.projSummand K U) = Γ.orbitStepElem K U h hp r.val := by
  rw [orbitBranchBasis, Module.Basis.map_apply, Module.Basis.reindex_apply]
  exact Γ.coe_orbitChainBasis_apply K U h hp (Γ.specialCycleLength h) _

private lemma projSocle_restrictScalars_eq_span_unit :
    (Γ.projSocle K U).restrictScalars K =
      Submodule.span K (Set.range fun _ : Unit ↦ Γ.projSpecialCycle K U) := by
  rw [Set.range_const]; exact Γ.projSocle_restrictScalars_eq_span K U

/-- **Explicit $K$-basis $\{\overline{C}_U\}$ of $S(U)$** indexed by `Unit`. -/
noncomputable def projSocleBasis : Module.Basis Unit K (Γ.projSocle K U) :=
  (Module.Basis.span (v := fun _ : Unit ↦ Γ.projSpecialCycle K U)
    (LinearIndependent.of_subsingleton () (Γ.projSpecialCycle_ne_zero K U))).map
    { toFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp
            (Γ.projSocle_restrictScalars_eq_span_unit K U) x.val).mpr x.property⟩,
      invFun := fun x ↦ ⟨x.val, by
        exact (SetLike.ext_iff.mp
            (Γ.projSocle_restrictScalars_eq_span_unit K U) x.val).mp x.property⟩,
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }

/-- The unique basis vector of `BrauerConfiguration.projSocleBasis` is `projSpecialCycle K U`. -/
@[simp, grind =] theorem coe_projSocleBasis_apply (u : Unit) :
    (Γ.projSocleBasis K U u : Γ.projSummand K U) = Γ.projSpecialCycle K U := by
  rw [projSocleBasis, Module.Basis.map_apply]
  exact congrArg Subtype.val (Module.Basis.span_apply _ u)
end Bases
end ExplicitBases

/-! ### 4. Exact $K$-Dimension Formulas -/

section DimensionFormulas
private lemma sum_card_properOrbitStep_polygonFinset {H : Type*} [Fintype H]
    (Γ : BrauerConfiguration H) (U : Γ.Polygon) [Fintype {h : H // Γ.polygonOf h = U}] :
    ∑ h : {h : H // Γ.polygonOf h = U},
        Fintype.card {m : Fin (Γ.specialCycleLength h.val) // 0 < (m : ℕ)} =
      ∑ h ∈ Γ.polygonFinset U, (Γ.specialCycleLength h - 1) := by
  rw [Finset.sum_congr rfl fun h _ ↦ Γ.card_properOrbitStep h.val]
  exact (Finset.sum_subtype (Γ.polygonFinset U) (fun _ ↦ Γ.mem_polygonFinset_iff)
    (fun h ↦ Γ.specialCycleLength h - 1)).symm

section PolygonFinsetDimensions
variable (K : Type*) [Field K] {H : Type*} [Fintype H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

private def projRadicalIndexEquiv :
    {b : Γ.BasisIndex // b.sourcePolygon = U ∧ b ≠ .idem U} ≃
      (Σ h : {h : H // Γ.polygonOf h = U},
        {m : Fin (Γ.specialCycleLength h.val) // 0 < (m : ℕ)}) ⊕ Unit where
  toFun
    | ⟨.idem _, ⟨hs, hne⟩⟩ => False.elim (hne (congrArg BasisIndex.idem hs))
    | ⟨.properOrbit h m hp hl, ⟨hs, _⟩⟩ => .inl ⟨⟨h, hs⟩, ⟨⟨m, hl⟩, hp⟩⟩
    | ⟨.specialCycle _, _⟩ => .inr ()
  invFun
    | .inl x => ⟨.properOrbit x.1.val x.2.val.val x.2.property x.2.val.isLt, ⟨x.1.property, fun h
        ↦ by cases h⟩⟩
    | .inr () => ⟨.specialCycle U, ⟨rfl, fun h ↦ by cases h⟩⟩
  left_inv := by
    rintro ⟨b, hs, hne⟩; cases b with
    | idem _ => exact False.elim (hne (congrArg BasisIndex.idem hs))
    | properOrbit _ _ _ _ => rfl
    | specialCycle _ => cases hs; rfl
  right_inv := by rintro (⟨⟨_, _⟩, ⟨⟨_, _⟩, _⟩⟩ | _) <;> rfl

/-- **Exact $K$-dimension of $R(U)$**: $\dim_K R(U) = 1 + \sum_{h \in U} (\ell(h) - 1)$. -/
theorem finrank_projRadical :
    Module.finrank K (Γ.projRadical K U) =
      1 + ∑ h ∈ Γ.polygonFinset U, (Γ.specialCycleLength h - 1) := by
  classical
  rw [Module.finrank_eq_card_basis (Γ.projRadicalBasis K U),
    Fintype.card_congr (projRadicalIndexEquiv Γ U), Fintype.card_sum, Fintype.card_unit,
    Fintype.card_sigma, sum_card_properOrbitStep_polygonFinset Γ U]; omega

/-- **Exact $K$-dimension of $\mathrm{rad}(P(U))$**: $1 + \sum_{h \in U} (\ell(h) - 1)$. -/
theorem finrank_jacobson_projSummand :
    Module.finrank K (Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K U)) =
      1 + ∑ h ∈ Γ.polygonFinset U, (Γ.specialCycleLength h - 1) := by
  rw [Γ.jacobson_projSummand K U, Γ.finrank_projRadical K U]

/-- **Exact $K$-dimension of $P(U)$**: $\dim_K P(U) = 2 + \sum_{h \in U} (\ell(h) - 1)$. -/
theorem finrank_projSummand :
    Module.finrank K (Γ.projSummand K U) =
      2 + ∑ h ∈ Γ.polygonFinset U, (Γ.specialCycleLength h - 1) := by
  have hadd := Submodule.finrank_quotient_add_finrank ((Γ.projRadical K U).restrictScalars K)
  change Module.finrank K (Γ.projSummand K U ⧸ Γ.projRadical K U) +
    Module.finrank K (Γ.projRadical K U) = _ at hadd
  rw [Γ.finrank_quotient_projRadical K U, Γ.finrank_projRadical K U] at hadd; omega
end PolygonFinsetDimensions

section SocleAndBranchDimensions
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate] (U : Γ.Polygon)

/-- **Exact $K$-dimension of the socle $S(U)$**: $\dim_K S(U) = 1$. -/
@[simp] theorem finrank_projSocle : Module.finrank K (Γ.projSocle K U) = 1 := by
  rw [Module.finrank_eq_card_basis (Γ.projSocleBasis K U), Fintype.card_unit]

/-- **Exact $K$-dimension of $M_{h, j}$**: $\dim_K M_{h, j} = \min(j, \ell(h))$ for all $h, j$. -/
@[simp] theorem finrank_orbitChainSubmodule (h : H) (hp : Γ.polygonOf h = U) (j : ℕ) :
    Module.finrank K (Γ.orbitChainSubmodule K U h hp j) = min j (Γ.specialCycleLength h) := by
  rw [Module.finrank_eq_card_basis (Γ.orbitChainBasis K U h hp j),
    Fintype.card_congr (Γ.orbitChainIndexEquiv h j), Fintype.card_fin]

/-- **Exact $K$-dimension of $M_h$**: $\dim_K M_h = \ell(h)$ for every angle $h \in U$. -/
@[simp] theorem finrank_orbitBranchSubmodule (h : H) (hp : Γ.polygonOf h = U) :
    Module.finrank K (Γ.orbitBranchSubmodule K U h hp) = Γ.specialCycleLength h := by
  rw [Module.finrank_eq_card_basis (Γ.orbitBranchBasis K U h hp),
    Fintype.card_congr (Γ.orbitBranchIndexEquiv h), Fintype.card_fin]
end SocleAndBranchDimensions
end DimensionFormulas

/-! ### 5. Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses
/-- Concrete witness on `loopBrauerGraph`: over any field $K$, $\dim_K P(U) = 4$. -/
theorem finrank_projSummand_loopBrauerGraph (K : Type*) [Field K] :
    Module.finrank K (loopBrauerGraph.projSummand K (loopBrauerGraph.polygonOf 0)) = 4 := by
  rw [loopBrauerGraph.finrank_projSummand K]
  have hpol : loopBrauerGraph.polygonFinset (loopBrauerGraph.polygonOf 0) = Finset.univ := by
    ext x; simp [loopBrauerGraph_polygonOf_eq]
  have hlen : ∀ h : Fin 2, loopBrauerGraph.specialCycleLength h = 2 := fun h ↦ by
    rw [specialCycleLength_apply, loopBrauerGraph_s_eq h, loopBrauerGraph_m,
      loopBrauerGraph_valency]
  rw [hpol, Fin.sum_univ_two, hlen 0, hlen 1]; decide

/-- Concrete non-truncated branch witness on `intervalBrauerGraph`: $\dim_K M_0 = 2$. -/
theorem finrank_orbitBranchSubmodule_intervalBrauerGraph_zero (K : Type*) [Field K] :
    Module.finrank K
      (intervalBrauerGraph.orbitBranchSubmodule K (intervalBrauerGraph.polygonOf 0) 0 rfl) = 2 := by
  rw [intervalBrauerGraph.finrank_orbitBranchSubmodule K, specialCycleLength_apply,
    intervalBrauerGraph_m_s]
  have hv : intervalBrauerGraph.valency (intervalBrauerGraph.s 0) = 1 := by
    rw [intervalBrauerGraph.valency_eq_card_vertexFinset]
    have hset : intervalBrauerGraph.vertexFinset (intervalBrauerGraph.s 0) = {0} := by
      ext x; simp only [mem_vertexFinset_iff, Finset.mem_singleton, s_eq_iff, intervalBrauerGraph_σ]
      exact ⟨fun ⟨k, hk⟩ ↦ by simpa using hk, fun hx ↦ hx ▸ Equiv.Perm.SameCycle.rfl⟩
    rw [hset, Finset.card_singleton]
  simp [hv]

/-- Concrete truncated branch witness on `intervalBrauerGraph`: $\dim_K M_1 = 1$. -/
theorem finrank_orbitBranchSubmodule_intervalBrauerGraph_one (K : Type*) [Field K] :
    Module.finrank K
      (intervalBrauerGraph.orbitBranchSubmodule K (intervalBrauerGraph.polygonOf 0) 1
        ((intervalBrauerGraph.polygonOf_eq_iff).mpr trivial)) = 1 := by
  rw [intervalBrauerGraph.finrank_orbitBranchSubmodule K]
  exact (intervalBrauerGraph.isTruncated_iff _).mp isTruncated_intervalBrauerGraph_one
end ConcreteWitnesses

end BrauerConfiguration
