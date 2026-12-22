module

public import PaperLib.RepresentationTheory.BrauerConfiguration.Basic
public import PaperLib.RepresentationTheory.BrauerConfiguration.QuiverRelation

/-!
# Normal-Form Basis, Explicit Multiplication Table, and Dimension Formula

This module constructs the canonical normal-form free $k$-basis of the pruned Brauer configuration
algebra $\Lambda_\Gamma(k) = k Q_\Gamma / I_\Gamma$ for any nondegenerate Brauer configuration
$\Gamma$ on a finite angle type $H$ over any commutative ring $k$, proves the explicit
operator-order multiplication table of the basis elements, defines the canonical Frobenius linear
functional $\phi_\Gamma$ and polygon augmentations $\varepsilon_U$, and establishes the rank and
dimension formulas for general nondegenerate Brauer configurations and Brauer graphs.

## Main declarations

- `BrauerConfiguration.repAngle`, `BrauerConfiguration.polygonSpecialCycle`,
  `BrauerConfiguration.BasisIndex`, `BrauerConfiguration.BasisIndex.toTotalPath`,
  `BrauerConfiguration.BasisIndex.toAlgebra`: representative angles $h_U$, polygon special cycles
  $\overline{C}_U$, and normal-form basis index $\mathcal{B}_\Gamma$ with path/algebra realizations.
- `BrauerConfiguration.coordOnPath`, `BrauerConfiguration.coordPathLinear`,
  `BrauerConfiguration.coordLinear`, `BrauerConfiguration.augLinear`,
  `BrauerConfiguration.frobeniusForm`, `BrauerConfiguration.brauerBasis`: coordinate functionals,
  polygon augmentations, Frobenius form $\phi_\Gamma$, and free $k$-basis of $\Lambda_\Gamma(k)$.
- `BrauerConfiguration.vertexIdem_mul_toAlgebra`, `BrauerConfiguration.toAlgebra_mul_vertexIdem`,
  `BrauerConfiguration.polygonSpecialCycle_mul_toAlgebra_of_ne_idem`,
  `BrauerConfiguration.toAlgebra_mul_polygonSpecialCycle_of_ne_idem`,
  `BrauerConfiguration.properOrbit_mul_properOrbit`: operator-order multiplication table.
- `BrauerConfiguration.card_basisIndex`, `BrauerConfiguration.natCard_basisIndex`,
  `BrauerConfiguration.finrank_brauerAlgebra`,
  `BrauerConfiguration.card_basisIndex_of_isBrauerGraph`,
  `BrauerConfiguration.finrank_brauerAlgebra_of_isBrauerGraph`: cardinality and rank formulas.
-/

@[expose] public section

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver
section RepresentativeAnglesAndSpecialCycles
variable {H : Type*}

/-- Chosen representative angle $h_U \in U$ with non-truncated incident vertex $s(h_U)$ for each
polygon $U \in \Gamma_1$ of a nondegenerate Brauer configuration $\Gamma$. -/
noncomputable def repAngle (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (U : Γ.Polygon) : H :=
  (Γ.exists_not_isTruncated_of_isNondegenerate U).choose

/-- Definitional unfolding of `BrauerConfiguration.repAngle`. -/
lemma repAngle_def (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (U : Γ.Polygon) :
    Γ.repAngle U = (Γ.exists_not_isTruncated_of_isNondegenerate U).choose := rfl

/-- `BrauerConfiguration.repAngle` $U$ belongs to the polygon $U$. -/
@[simp, grind =] theorem repAngle_polygonOf (Γ : BrauerConfiguration H) [Γ.IsNondegenerate]
    (U : Γ.Polygon) : Γ.polygonOf (Γ.repAngle U) = U :=
  (Γ.exists_not_isTruncated_of_isNondegenerate U).choose_spec.1

/-- The quiver vertex of `BrauerConfiguration.repAngle` $U$ is `⟨U⟩`. -/
@[simp, grind =] lemma qVertex_repAngle (Γ : BrauerConfiguration H) [Γ.IsNondegenerate]
    (U : Γ.Polygon) : Γ.qVertex (Γ.repAngle U) = ⟨U⟩ := QuiverVertex.ext (Γ.repAngle_polygonOf U)

/-- The incident vertex of `BrauerConfiguration.repAngle` $U$ is non-truncated. -/
theorem not_isTruncated_repAngle (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (U : Γ.Polygon) :
    ¬ Γ.IsTruncated (Γ.s (Γ.repAngle U)) :=
  (Γ.exists_not_isTruncated_of_isNondegenerate U).choose_spec.2

/-- Canonical special-cycle coset $\overline{C}_U = \overline{C}_{h_U} \in \overline{e}_U
\Lambda_\Gamma(k) \overline{e}_U$ attached to a polygon $U \in \Gamma_1$. -/
noncomputable def polygonSpecialCycle (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (U : Γ.Polygon) : Γ.BrauerAlgebra k :=
  Γ.specialCycleClass k (Γ.repAngle U) (Γ.not_isTruncated_repAngle U)

/-- Definitional unfolding of `BrauerConfiguration.polygonSpecialCycle`. -/
lemma polygonSpecialCycle_def (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsNondegenerate] (U : Γ.Polygon) :
    Γ.polygonSpecialCycle k U =
      Γ.specialCycleClass k (Γ.repAngle U) (Γ.not_isTruncated_repAngle U) := rfl

/-- `BrauerConfiguration.polygonSpecialCycle` $k$ $U$ coincides with
`BrauerConfiguration.specialCycleClass` $k$ $h$ $ht$ for every non-truncated angle $h \in U$. -/
theorem polygonSpecialCycle_eq_specialCycleClass (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] {U : Γ.Polygon} {h : H}
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (hp : Γ.polygonOf h = U) :
    Γ.polygonSpecialCycle k U = Γ.specialCycleClass k h ht :=
  Γ.specialCycleClass_eq_of_polygonOf_eq k (Γ.not_isTruncated_repAngle U) ht
    ((Γ.repAngle_polygonOf U).trans hp.symm)

/-- Normal form rewriting `BrauerConfiguration.specialCycleClass` to
`BrauerConfiguration.polygonSpecialCycle` of the polygon containing $h$. -/
@[simp, grind =] lemma specialCycleClass_eq_polygonSpecialCycle (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.specialCycleClass k h ht = Γ.polygonSpecialCycle k (Γ.polygonOf h) :=
  (Γ.polygonSpecialCycle_eq_specialCycleClass k ht rfl).symm
end RepresentativeAnglesAndSpecialCycles
section BasisIndexAndPaths
variable {H : Type*}

/-- If $0 < m < \ell(h)$ for $h \in H$, then $s(h)$ is non-truncated. -/
theorem not_isTruncated_of_lt_specialCycleLength {Γ : BrauerConfiguration H} {h : H} {m : ℕ}
    (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) : ¬ Γ.IsTruncated (Γ.s h) := by
  rw [Γ.isTruncated_iff, ← Γ.specialCycleLength_apply]; omega

/-- Normal-form basis index type $\mathcal{B}_\Gamma$ for $\Lambda_\Gamma(k)$, comprising stationary
polygon idempotents `idem U`, proper positive orbit steps `properOrbit h m hm_pos hm_lt`
($1 \le m < \ell(h)$), and polygon special cycles `specialCycle U`. -/
inductive BasisIndex (Γ : BrauerConfiguration H) : Type _
  | idem (U : Γ.Polygon) : BasisIndex Γ
  | properOrbit (h : H) (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
      BasisIndex Γ
  | specialCycle (U : Γ.Polygon) : BasisIndex Γ

/-- Explicit equivalence decomposing `BrauerConfiguration.BasisIndex` into idempotent indices,
proper positive orbit steps, and special-cycle indices. -/
noncomputable def basisIndexEquiv (Γ : BrauerConfiguration H) :
    Γ.BasisIndex ≃
      Γ.Polygon ⊕ (Σ h : H, {m : Fin (Γ.specialCycleLength h) // 0 < (m : ℕ)}) ⊕ Γ.Polygon where
  toFun
    | .idem U => .inl U
    | .properOrbit h m hp hl => .inr (.inl ⟨h, ⟨⟨m, hl⟩, hp⟩⟩)
    | .specialCycle U => .inr (.inr U)
  invFun
    | .inl U => .idem U
    | .inr (.inl x) => .properOrbit x.1 x.2.val.val x.2.property x.2.val.isLt
    | .inr (.inr U) => .specialCycle U
  left_inv b := by cases b <;> rfl
  right_inv x := by rcases x with U | ⟨h, ⟨⟨m, hl⟩, hp⟩⟩ | U <;> rfl

/-- Evaluation of `BrauerConfiguration.basisIndexEquiv` on an idempotent basis index. -/
lemma basisIndexEquiv_idem (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.basisIndexEquiv (.idem U) = Sum.inl U := rfl

/-- Evaluation of `BrauerConfiguration.basisIndexEquiv` on a proper orbit basis index. -/
lemma basisIndexEquiv_properOrbit (Γ : BrauerConfiguration H) (h : H) (m : ℕ)
    (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
    Γ.basisIndexEquiv (.properOrbit h m hm_pos hm_lt) =
      Sum.inr (Sum.inl ⟨h, ⟨⟨m, hm_lt⟩, hm_pos⟩⟩) := rfl

/-- Evaluation of `BrauerConfiguration.basisIndexEquiv` on a special-cycle basis index. -/
lemma basisIndexEquiv_specialCycle (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.basisIndexEquiv (.specialCycle U) = Sum.inr (Sum.inr U) := rfl

/-- Finite index instance on `BrauerConfiguration.BasisIndex` when $H$ is finite. -/
instance instFiniteBasisIndex [Finite H] (Γ : BrauerConfiguration H) : Finite Γ.BasisIndex :=
  Finite.of_equiv _ Γ.basisIndexEquiv.symm

/-- `Fintype` instance on `BrauerConfiguration.BasisIndex` when $H$ is finite and $\psi$ is
decidable. -/
noncomputable instance instFintypeBasisIndex [Fintype H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] : Fintype Γ.BasisIndex := Fintype.ofEquiv _ Γ.basisIndexEquiv.symm

/-- Decidable equality on `BrauerConfiguration.BasisIndex` when $H$ and $\psi$ are decidable. -/
instance instDecidableEqBasisIndex [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] : DecidableEq Γ.BasisIndex :=
  fun a b ↦ match a, b with
  | .idem U, .idem V => decidable_of_iff (U = V) ⟨congrArg BasisIndex.idem, BasisIndex.idem.inj⟩
  | .properOrbit h₁ m₁ _ _, .properOrbit h₂ m₂ _ _ =>
    if hh : h₁ = h₂ then
      if hm : m₁ = m₂ then isTrue (by subst hh; subst hm; rfl)
      else isFalse (by rintro ⟨⟩; exact hm rfl)
    else isFalse (by rintro ⟨⟩; exact hh rfl)
  | .specialCycle U, .specialCycle V =>
    decidable_of_iff (U = V) ⟨congrArg BasisIndex.specialCycle, BasisIndex.specialCycle.inj⟩
  | .idem _, .properOrbit _ _ _ _ | .idem _, .specialCycle _ | .properOrbit _ _ _ _, .idem _
  | .properOrbit _ _ _ _, .specialCycle _ | .specialCycle _, .idem _
  | .specialCycle _, .properOrbit _ _ _ _ => isFalse fun h ↦ by cases h
namespace BasisIndex
/-- Source polygon in $\Gamma_1$ of the path attached to a normal-form basis index. -/
def sourcePolygon {Γ : BrauerConfiguration H} : Γ.BasisIndex → Γ.Polygon
  | idem U => U | properOrbit h _ _ _ => Γ.polygonOf h | specialCycle U => U

/-- Definitional unfolding of `BrauerConfiguration.BasisIndex.sourcePolygon`. -/
lemma sourcePolygon_def {Γ : BrauerConfiguration H} (b : Γ.BasisIndex) :
    b.sourcePolygon = match b with
      | idem U => U | properOrbit h _ _ _ => Γ.polygonOf h | specialCycle U => U := by
  cases b <;> rfl

/-- The source polygon of an idempotent basis index `idem U` is $U$. -/
@[simp, grind =] lemma sourcePolygon_idem {Γ : BrauerConfiguration H} (U : Γ.Polygon) :
    (idem U : Γ.BasisIndex).sourcePolygon = U := rfl

/-- The source polygon of `properOrbit h m` is the polygon of $h$. -/
@[simp, grind =] lemma sourcePolygon_properOrbit {Γ : BrauerConfiguration H} (h : H) (m : ℕ)
    (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
    (properOrbit h m hm_pos hm_lt : Γ.BasisIndex).sourcePolygon = Γ.polygonOf h := rfl

/-- The source polygon of a special-cycle basis index `specialCycle U` is $U$. -/
@[simp, grind =] lemma sourcePolygon_specialCycle {Γ : BrauerConfiguration H} (U : Γ.Polygon) :
    (specialCycle U : Γ.BasisIndex).sourcePolygon = U := rfl

/-- Target polygon in $\Gamma_1$ of the path attached to a normal-form basis index. -/
def targetPolygon {Γ : BrauerConfiguration H} : Γ.BasisIndex → Γ.Polygon
  | idem U => U | properOrbit h m _ _ => Γ.polygonOf ((Γ.σ ^ m) h) | specialCycle U => U

/-- Definitional unfolding of `BrauerConfiguration.BasisIndex.targetPolygon`. -/
lemma targetPolygon_def {Γ : BrauerConfiguration H} (b : Γ.BasisIndex) :
    b.targetPolygon = match b with
      | idem U => U | properOrbit h m _ _ => Γ.polygonOf ((Γ.σ ^ m) h) | specialCycle U => U := by
  cases b <;> rfl

/-- The target polygon of an idempotent basis index `idem U` is $U$. -/
@[simp, grind =] lemma targetPolygon_idem {Γ : BrauerConfiguration H} (U : Γ.Polygon) :
    (idem U : Γ.BasisIndex).targetPolygon = U := rfl

/-- The target polygon of `properOrbit h m` is the polygon of $\sigma^m(h)$. -/
@[simp, grind =] lemma targetPolygon_properOrbit {Γ : BrauerConfiguration H} (h : H) (m : ℕ)
    (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
    (properOrbit h m hm_pos hm_lt : Γ.BasisIndex).targetPolygon = Γ.polygonOf ((Γ.σ ^ m) h) := rfl

/-- The target polygon of a special-cycle basis index `specialCycle U` is $U$. -/
@[simp, grind =] lemma targetPolygon_specialCycle {Γ : BrauerConfiguration H} (U : Γ.Polygon) :
    (specialCycle U : Γ.BasisIndex).targetPolygon = U := rfl

/-- Representative directed path $p(\beta) \in \mathcal{P}(Q_\Gamma)$ of $\beta \in
\mathcal{B}_\Gamma$. -/
noncomputable def toTotalPath {Γ : BrauerConfiguration H} [Γ.IsNondegenerate] :
    Γ.BasisIndex → TotalPath Γ.QuiverVertex
  | idem U => TotalPath.nil ⟨U⟩
  | properOrbit h m hp hl => Γ.orbitTotalPath h (not_isTruncated_of_lt_specialCycleLength hp hl) m
  | specialCycle U => Γ.specialCycleTotalPath (Γ.repAngle U) (Γ.not_isTruncated_repAngle U)

/-- Definitional unfolding of `BrauerConfiguration.BasisIndex.toTotalPath`. -/
lemma toTotalPath_def {Γ : BrauerConfiguration H} [Γ.IsNondegenerate]
    (b : Γ.BasisIndex) :
    b.toTotalPath = match b with
      | idem U => TotalPath.nil ⟨U⟩
      | properOrbit h m hp hl =>
        Γ.orbitTotalPath h (not_isTruncated_of_lt_specialCycleLength hp hl) m
      | specialCycle U =>
        Γ.specialCycleTotalPath (Γ.repAngle U) (Γ.not_isTruncated_repAngle U) := by
  cases b <;> rfl

/-- The representative path of `idem U` is the stationary path at `⟨U⟩`. -/
@[simp, grind =] lemma toTotalPath_idem {Γ : BrauerConfiguration H} [Γ.IsNondegenerate]
    (U : Γ.Polygon) : (idem U : Γ.BasisIndex).toTotalPath = TotalPath.nil ⟨U⟩ := rfl

/-- The representative path of `properOrbit h m` is the $m$-step orbit path starting at $h$. -/
@[simp, grind =] lemma toTotalPath_properOrbit {Γ : BrauerConfiguration H} [Γ.IsNondegenerate]
    (h : H) (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
    (properOrbit h m hm_pos hm_lt : Γ.BasisIndex).toTotalPath =
      Γ.orbitTotalPath h (not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt) m := rfl

/-- The representative path of `specialCycle U` is the special cycle at `Γ.repAngle U`. -/
@[simp, grind =] lemma toTotalPath_specialCycle {Γ : BrauerConfiguration H} [Γ.IsNondegenerate]
    (U : Γ.Polygon) :
    (specialCycle U : Γ.BasisIndex).toTotalPath =
      Γ.specialCycleTotalPath (Γ.repAngle U) (Γ.not_isTruncated_repAngle U) := rfl

/-- The source quiver vertex of `b.toTotalPath` corresponds to `b.sourcePolygon`. -/
@[simp, grind =] lemma toTotalPath_fst {Γ : BrauerConfiguration H} [Γ.IsNondegenerate]
    (b : Γ.BasisIndex) : b.toTotalPath.1 = ⟨b.sourcePolygon⟩ := by
  cases b with
  | idem U => rw [toTotalPath_idem, sourcePolygon_idem, TotalPath.nil_fst]
  | properOrbit _ _ _ _ => rfl
  | specialCycle U => exact Γ.qVertex_repAngle U

/-- The target quiver vertex of `b.toTotalPath` corresponds to `b.targetPolygon`. -/
@[simp, grind =] lemma toTotalPath_snd_fst {Γ : BrauerConfiguration H} [Γ.IsNondegenerate]
    (b : Γ.BasisIndex) : b.toTotalPath.2.1 = ⟨b.targetPolygon⟩ := by
  cases b with
  | idem U => rw [toTotalPath_idem, targetPolygon_idem, TotalPath.nil_snd_fst]
  | properOrbit _ _ _ _ => rfl
  | specialCycle U => exact (Γ.specialCycleTotalPath_snd_fst _ _).trans (Γ.qVertex_repAngle U)

/-- Normal-form coset $b_\beta = \pi_\Gamma(p(\beta)) \in \Lambda_\Gamma(k)$ associated to
$\beta \in \mathcal{B}_\Gamma$. -/
noncomputable def toAlgebra (k : Type*) [CommRing k] [Finite H] {Γ : BrauerConfiguration H}
    [Γ.IsNondegenerate] (b : Γ.BasisIndex) : Γ.BrauerAlgebra k :=
  Γ.mkQBrauerAlgebra k (ofPath b.toTotalPath)

/-- Definitional unfolding of `BrauerConfiguration.BasisIndex.toAlgebra`. -/
lemma toAlgebra_def (k : Type*) [CommRing k] [Finite H] {Γ : BrauerConfiguration H}
    [Γ.IsNondegenerate] (b : Γ.BasisIndex) :
    b.toAlgebra k = Γ.mkQBrauerAlgebra k (ofPath b.toTotalPath) := rfl

/-- The algebra coset of `idem U` is the polygon idempotent `Γ.vertexIdem k U`. -/
@[simp, grind =] lemma toAlgebra_idem (k : Type*) [CommRing k] [Finite H]
    {Γ : BrauerConfiguration H} [Γ.IsNondegenerate] (U : Γ.Polygon) :
    (idem U : Γ.BasisIndex).toAlgebra k = Γ.vertexIdem k U := by
  rw [toAlgebra_def, toTotalPath_idem, TotalPath.nil_def, vertexIdem_def,
    vertexIdempotent_eq_ofPath]

/-- The algebra coset of `properOrbit h m` is `Γ.orbitElem k h ht m`. -/
@[grind =] lemma toAlgebra_properOrbit (k : Type*) [CommRing k] [Finite H]
    {Γ : BrauerConfiguration H} [Γ.IsNondegenerate] (h : H) (m : ℕ) (hm_pos : 0 < m)
    (hm_lt : m < Γ.specialCycleLength h) {ht : ¬ Γ.IsTruncated (Γ.s h)} :
    (properOrbit h m hm_pos hm_lt : Γ.BasisIndex).toAlgebra k = Γ.orbitElem k h ht m := rfl

/-- The algebra coset of `specialCycle U` is `Γ.polygonSpecialCycle k U`. -/
@[simp, grind =] lemma toAlgebra_specialCycle (k : Type*) [CommRing k] [Finite H]
    {Γ : BrauerConfiguration H} [Γ.IsNondegenerate] (U : Γ.Polygon) :
    (specialCycle U : Γ.BasisIndex).toAlgebra k = Γ.polygonSpecialCycle k U := rfl
end BasisIndex
end BasisIndexAndPaths
section CoordinateFunctionalsAndBasis
variable {H : Type*}

/-- Indicator value of the path-level coordinate functional $\widetilde{\varphi}_\beta$ on a basis
path $w \in \mathcal{P}(Q_\Gamma)$. -/
noncomputable def coordOnPath (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    (b : Γ.BasisIndex) (w : TotalPath Γ.QuiverVertex) : k := by
  classical exact match b with
  | .idem U => if w = TotalPath.nil ⟨U⟩ then 1 else 0
  | .properOrbit h m _ _ =>
    if ∃ ht : ¬ Γ.IsTruncated (Γ.s h), w = Γ.orbitTotalPath h ht m then 1 else 0
  | .specialCycle U =>
    if ∃ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)),
        Γ.polygonOf h = U ∧ w = Γ.specialCycleTotalPath h ht then 1 else 0

/-- Definitional unfolding of `BrauerConfiguration.coordOnPath`. -/
lemma coordOnPath_def (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    (b : Γ.BasisIndex) (w : TotalPath Γ.QuiverVertex) :
    Γ.coordOnPath k b w = by
      classical exact match b with
      | .idem U => if w = TotalPath.nil ⟨U⟩ then 1 else 0
      | .properOrbit h m _ _ =>
        if ∃ ht : ¬ Γ.IsTruncated (Γ.s h), w = Γ.orbitTotalPath h ht m then 1 else 0
      | .specialCycle U =>
        if ∃ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)),
            Γ.polygonOf h = U ∧ w = Γ.specialCycleTotalPath h ht then 1 else 0 := rfl

/-- On `TotalPath.nil ⟨U⟩`, the coordinate indicator for `idem U` evaluates to $1$. -/
@[simp] lemma coordOnPath_idem_self (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    (U : Γ.Polygon) : Γ.coordOnPath k (.idem U) (TotalPath.nil ⟨U⟩) = 1 := by
  classical simp [coordOnPath]

/-- On any path distinct from `TotalPath.nil ⟨U⟩`, the `idem U` coordinate indicator vanishes. -/
lemma coordOnPath_idem_of_ne (k : Type*) [CommRing k] (Γ : BrauerConfiguration H) {U : Γ.Polygon}
    {w : TotalPath Γ.QuiverVertex} (hw : w ≠ TotalPath.nil ⟨U⟩) :
    Γ.coordOnPath k (.idem U) w = 0 := by classical simp [coordOnPath, hw]

/-- On `Γ.orbitTotalPath h ht m`, the coordinate indicator for `properOrbit h m` evaluates to $1$.
-/
@[simp] lemma coordOnPath_properOrbit_self (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    (h : H) (m : ℕ) (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.coordOnPath k (.properOrbit h m hm_pos hm_lt) (Γ.orbitTotalPath h ht m) = 1 := by
  classical dsimp only [coordOnPath]; exact ite_eq_left ⟨ht, rfl⟩

/-- On any path distinct from the matching orbit path, the `properOrbit` indicator vanishes. -/
lemma coordOnPath_properOrbit_of_ne (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    {h : H} {m : ℕ} {hm_pos : 0 < m} {hm_lt : m < Γ.specialCycleLength h}
    {w : TotalPath Γ.QuiverVertex}
    (hw : w ≠ Γ.orbitTotalPath h (not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt) m) :
    Γ.coordOnPath k (.properOrbit h m hm_pos hm_lt) w = 0 := by
  classical dsimp only [coordOnPath]; exact ite_eq_right fun ⟨_, heq⟩ ↦ hw heq

/-- On any special cycle of a non-truncated angle in $U$, the `specialCycle U` indicator is $1$. -/
lemma coordOnPath_specialCycle_eq_one (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    {U : Γ.Polygon} {h : H} (ht : ¬ Γ.IsTruncated (Γ.s h)) (hp : Γ.polygonOf h = U) :
    Γ.coordOnPath k (.specialCycle U) (Γ.specialCycleTotalPath h ht) = 1 := by
  classical dsimp only [coordOnPath]; exact ite_eq_left ⟨h, ht, hp, rfl⟩

/-- On any path not equal to a special cycle of a non-truncated angle in $U$, the `specialCycle U`
coordinate indicator vanishes. -/
lemma coordOnPath_specialCycle_eq_zero (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    {U : Γ.Polygon} {w : TotalPath Γ.QuiverVertex}
    (hw : ∀ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)),
      Γ.polygonOf h = U → w ≠ Γ.specialCycleTotalPath h ht) :
    Γ.coordOnPath k (.specialCycle U) w = 0 := by
  classical dsimp only [coordOnPath]; exact ite_eq_right fun ⟨h, ht, hp, heq⟩ ↦ hw h ht hp heq

private lemma coordOnPath_eq_zero_of_pos_of_forall_ne (k : Type*) [CommRing k]
    (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) {w : TotalPath Γ.QuiverVertex}
    (hw_pos : 0 < w.2.2.length) (hnot_orb : ∀ (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) {L : ℕ},
      L ≤ Γ.specialCycleLength h → w ≠ Γ.orbitTotalPath h ht L) :
    Γ.coordOnPath k b w = 0 := by
  cases b with
  | idem U =>
    refine Γ.coordOnPath_idem_of_ne k fun heq ↦ ?_
    rw [heq, TotalPath.length_nil] at hw_pos; exact Nat.lt_irrefl 0 hw_pos
  | properOrbit h m hm_pos hm_lt =>
    exact Γ.coordOnPath_properOrbit_of_ne k
      (hnot_orb h (not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt) hm_lt.le)
  | specialCycle U => exact Γ.coordOnPath_specialCycle_eq_zero k fun h ht _ ↦ hnot_orb h ht le_rfl

/-- Path-level $k$-linear coordinate functional $\widetilde{\varphi}_\beta : k Q_\Gamma \to_k k$
extending `BrauerConfiguration.coordOnPath`. -/
noncomputable def coordPathLinear (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    (b : Γ.BasisIndex) : pathAlgebra k Γ.QuiverVertex →ₗ[k] k :=
  liftLinear k (Γ.coordOnPath k b)

/-- Definitional unfolding of `BrauerConfiguration.coordPathLinear`. -/
lemma coordPathLinear_def (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    (b : Γ.BasisIndex) : Γ.coordPathLinear k b = liftLinear k (Γ.coordOnPath k b) := rfl

/-- Evaluating `BrauerConfiguration.coordPathLinear` on a basis path `ofPath w` recovers
`BrauerConfiguration.coordOnPath`. -/
@[simp, grind =] lemma coordPathLinear_ofPath (k : Type*) [CommRing k]
    (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) (w : TotalPath Γ.QuiverVertex) :
    Γ.coordPathLinear k b (ofPath w) = Γ.coordOnPath k b w :=
  liftLinear_ofPath k (Γ.coordOnPath k b) w

private lemma ofPath_sandwich_eq (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) (pu r pv : TotalPath Γ.QuiverVertex) :
    (ofPath pu * ofPath r * ofPath pv : pathAlgebra k Γ.QuiverVertex) =
      match (pu.mul? r).bind (·.mul? pv) with | some w => ofPath w | none => 0 := by
  cases h1 : pu.mul? r with
  | none => rw [ofPath_mul_ofPath, h1, Option.elim_none, zero_mul, Option.bind_none]
  | some z =>
    rw [ofPath_mul_ofPath, h1, Option.elim_some, Option.bind_some, ofPath_mul_ofPath]
    cases z.mul? pv <;> rfl

private lemma length_of_sandwich_bind {V : Type*} [Quiver V]
    {pu r pv w : TotalPath V} (hbind : (pu.mul? r).bind (·.mul? pv) = some w) :
    w.2.2.length = pu.2.2.length + r.2.2.length + pv.2.2.length := by
  obtain ⟨z, hur, hzv⟩ := Option.bind_eq_some_iff.mp hbind
  rw [TotalPath.length_eq_add_of_mul?_eq_some hzv, TotalPath.length_eq_add_of_mul?_eq_some hur]

private lemma sandwich_bind_eq_of_length_zero {V : Type*} [Quiver V]
    {pu r pv w : TotalPath V} (hbind : (pu.mul? r).bind (·.mul? pv) = some w)
    (hu0 : pu.2.2.length = 0) (hv0 : pv.2.2.length = 0) : w = r :=
  (TotalPath.eq_of_isSubpath_of_length_eq (TotalPath.isSubpath_iff.mpr ⟨pu, pv, hbind⟩)
    (by rw [length_of_sandwich_bind hbind, hu0, hv0]; omega)).symm

private lemma bind_mul?_isSome_iff {V : Type*} [Quiver V] (pu r pv : TotalPath V) :
    ((pu.mul? r).bind (·.mul? pv)).isSome ↔ r.2.1 = pu.1 ∧ pv.2.1 = r.1 := by
  refine ⟨fun hs ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · obtain ⟨w, hbind⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨z, hur, hzv⟩ := Option.bind_eq_some_iff.mp hbind
    obtain ⟨h1, rfl⟩ := TotalPath.mul?_eq_some_iff.mp hur
    exact ⟨h1, (TotalPath.mul?_eq_some_iff.mp hzv).1⟩
  · rcases pu, r, pv with ⟨⟨au, bu, ppu⟩, ⟨ar, br, pr⟩, ⟨av, bv, ppv⟩⟩
    dsimp only at h1 h2; subst h1; subst h2
    rw [TotalPath.mul?_mk, Option.bind_some, TotalPath.mul?_mk]; rfl

private lemma coordPathLinear_sandwich_orbit_gt (k : Type*) [CommRing k]
    (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) (pu pv : TotalPath Γ.QuiverVertex)
    (h₀ : H) (ht₀ : ¬ Γ.IsTruncated (Γ.s h₀)) {M : ℕ} (hM_pos : 0 < M)
    {w : TotalPath Γ.QuiverVertex}
    (hbind : (pu.mul? (Γ.orbitTotalPath h₀ ht₀ M)).bind (·.mul? pv) = some w)
    (hgt : Γ.specialCycleLength h₀ < pu.2.2.length + M + pv.2.2.length) :
    Γ.coordPathLinear k b (ofPath w) = 0 := by
  have hw_len := length_of_sandwich_bind hbind
  rw [Γ.length_orbitTotalPath] at hw_len; rw [coordPathLinear_ofPath]
  refine Γ.coordOnPath_eq_zero_of_pos_of_forall_ne k b (by omega) fun h₁ ht₁ L hL hweq ↦ ?_
  have harr₀ : TotalPath.ContainsArrow
      ⟨Γ.qVertex h₀, Γ.qVertex (Γ.σ h₀), Γ.arrowOfAngle h₀ ht₀⟩ (Γ.orbitTotalPath h₀ ht₀ M) :=
    (Γ.containsArrow_orbitTotalPath_iff h₀ ht₀ M _).mpr ⟨0, hM_pos, by simp⟩
  have harr : TotalPath.ContainsArrow
      ⟨Γ.qVertex h₀, Γ.qVertex (Γ.σ h₀), Γ.arrowOfAngle h₀ ht₀⟩ w :=
    TotalPath.containsArrow_iff.mpr <| (TotalPath.containsArrow_iff.mp harr₀).trans
      (TotalPath.isSubpath_iff.mpr ⟨pu, pv, hbind⟩)
  rw [hweq] at harr
  have hsc := (Γ.s_eq_and_specialCycleLength_eq_of_containsArrow_orbitTotalPath harr).2
  rw [Γ.arrowOfAngle_angle] at hsc
  have hL_eq : w.2.2.length = L := by rw [hweq, Γ.length_orbitTotalPath]
  omega

private lemma coordOnPath_specialCycle_sub_eq_zero (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) {h₁ h₂ : H}
    (ht₁ : ¬ Γ.IsTruncated (Γ.s h₁)) (ht₂ : ¬ Γ.IsTruncated (Γ.s h₂))
    (hp : Γ.polygonOf h₁ = Γ.polygonOf h₂) (hl₁ : 2 ≤ Γ.specialCycleLength h₁)
    (hl₂ : 2 ≤ Γ.specialCycleLength h₂) :
    Γ.coordOnPath k b (Γ.specialCycleTotalPath h₁ ht₁) =
      Γ.coordOnPath k b (Γ.specialCycleTotalPath h₂ ht₂) := by
  have hsingle : ∀ (hi : H) (hti : ¬ Γ.IsTruncated (Γ.s hi)), 2 ≤ Γ.specialCycleLength hi →
      (∀ U, Γ.coordOnPath k (.idem U) (Γ.specialCycleTotalPath hi hti) = 0) ∧
      (∀ h m hp' hl',
        Γ.coordOnPath k (.properOrbit h m hp' hl') (Γ.specialCycleTotalPath hi hti) = 0) :=
    fun hi hti hli ↦ ⟨fun U ↦ Γ.coordOnPath_idem_of_ne k fun he ↦ by
        have := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) he
        simp only [length_specialCycleTotalPath, TotalPath.length_nil] at this; omega,
      fun h m hp' hl' ↦ Γ.coordOnPath_properOrbit_of_ne k fun he ↦ by
        obtain ⟨hh, hlen⟩ := Γ.orbitTotalPath_inj_of_pos hp' he.symm; subst hh; omega⟩
  cases b with
  | idem U => rw [(hsingle h₁ ht₁ hl₁).1 U, (hsingle h₂ ht₂ hl₂).1 U]
  | properOrbit h m hp' hl' =>
    rw [(hsingle h₁ ht₁ hl₁).2 h m hp' hl', (hsingle h₂ ht₂ hl₂).2 h m hp' hl']
  | specialCycle U =>
    by_cases hpU : Γ.polygonOf h₁ = U
    · rw [Γ.coordOnPath_specialCycle_eq_one k ht₁ hpU,
        Γ.coordOnPath_specialCycle_eq_one k ht₂ (hp.symm.trans hpU)]
    · have hpU₂ : Γ.polygonOf h₂ ≠ U := fun he ↦ hpU (hp.trans he)
      rw [Γ.coordOnPath_specialCycle_eq_zero k fun h ht hp' he ↦ by
          obtain ⟨rfl, -⟩ := Γ.orbitTotalPath_inj_of_pos (Γ.specialCycleLength_pos h₁) he
          exact hpU hp',
        Γ.coordOnPath_specialCycle_eq_zero k fun h ht hp' he ↦ by
          obtain ⟨rfl, -⟩ := Γ.orbitTotalPath_inj_of_pos (Γ.specialCycleLength_pos h₂) he
          exact hpU₂ hp']

private lemma coordPathLinear_ofPath_mul_relator_mul_ofPath (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) (pu pv : TotalPath Γ.QuiverVertex)
    {r : pathAlgebra k Γ.QuiverVertex} (hr : r ∈ Γ.brauerRelationSet k) :
    Γ.coordPathLinear k b (ofPath pu * r * ofPath pv) = 0 := by
  rcases hr with (⟨h₁, h₂, ht₁, ht₂, hp, rfl⟩ | ⟨h₀, ht₀, rfl⟩) | ⟨u₀, m₀, v₀, α, β, hne, rfl⟩
  · rw [type1RelElem_def, mul_sub, sub_mul, map_sub, sub_eq_zero, specialCycleElem_def,
      specialCycleElem_def, Γ.ofPath_sandwich_eq k, Γ.ofPath_sandwich_eq k]
    have hq : Γ.qVertex h₁ = Γ.qVertex h₂ := (Γ.qVertex_eq_iff_polygonOf_eq).mpr hp
    have heq_some : ((pu.mul? (Γ.specialCycleTotalPath h₁ ht₁)).bind (·.mul? pv)).isSome ↔
        ((pu.mul? (Γ.specialCycleTotalPath h₂ ht₂)).bind (·.mul? pv)).isSome := by
      simp only [bind_mul?_isSome_iff, specialCycleTotalPath_fst, specialCycleTotalPath_snd_fst, hq]
    have hl₁ := (Γ.two_le_specialCycleLength_iff_not_isTruncated h₁).mpr ht₁
    have hl₂ := (Γ.two_le_specialCycleLength_iff_not_isTruncated h₂).mpr ht₂
    cases hb₁ : (pu.mul? (Γ.specialCycleTotalPath h₁ ht₁)).bind (·.mul? pv) with
    | none =>
      cases hb₂ : (pu.mul? (Γ.specialCycleTotalPath h₂ ht₂)).bind (·.mul? pv) with
      | none => rfl
      | some _ => rw [hb₁, hb₂] at heq_some; exact Bool.noConfusion (heq_some.mpr rfl)
    | some w₁ =>
      cases hb₂ : (pu.mul? (Γ.specialCycleTotalPath h₂ ht₂)).bind (·.mul? pv) with
      | none => rw [hb₁, hb₂] at heq_some; exact Bool.noConfusion (heq_some.mp rfl)
      | some w₂ =>
        rcases Nat.eq_zero_or_pos (pu.2.2.length + pv.2.2.length) with h0 | hpos
        · rw [sandwich_bind_eq_of_length_zero hb₁ (by omega) (by omega),
            sandwich_bind_eq_of_length_zero hb₂ (by omega) (by omega),
            coordPathLinear_ofPath, coordPathLinear_ofPath]
          exact Γ.coordOnPath_specialCycle_sub_eq_zero k b ht₁ ht₂ hp hl₁ hl₂
        · rw [Γ.coordPathLinear_sandwich_orbit_gt k b pu pv h₁ ht₁ (by omega) hb₁ (by omega),
            Γ.coordPathLinear_sandwich_orbit_gt k b pu pv h₂ ht₂ (by omega) hb₂ (by omega)]
  · rw [type2RelElem_def, Γ.ofPath_sandwich_eq k]
    cases hb : (pu.mul? (Γ.specialCycleArrowTotalPath h₀ ht₀)).bind (·.mul? pv) with
    | none => exact map_zero _
    | some w =>
      have hl₀ := (Γ.two_le_specialCycleLength_iff_not_isTruncated h₀).mpr ht₀
      exact Γ.coordPathLinear_sandwich_orbit_gt k b pu pv h₀ ht₀ (by omega) hb (by omega)
  · rw [type3RelElem_def, Γ.ofPath_sandwich_eq k]
    cases hb : (pu.mul? ⟨u₀, v₀, α.toPath.comp β.toPath⟩).bind (·.mul? pv) with
    | none => exact map_zero _
    | some w =>
      have hw_len := length_of_sandwich_bind hb
      simp only [Quiver.Path.length_comp, Quiver.Path.length_toPath] at hw_len
      rw [coordPathLinear_ofPath]
      refine Γ.coordOnPath_eq_zero_of_pos_of_forall_ne k b (by omega) fun h₁ ht₁ L _ hweq ↦ ?_
      have htype3 : Γ.HasType3Factor w :=
        ⟨u₀, m₀, v₀, α, β, hne, TotalPath.isSubpath_iff.mpr ⟨pu, pv, hb⟩⟩
      rw [hweq] at htype3; exact Γ.not_hasType3Factor_orbitTotalPath h₁ ht₁ L htype3

/-- Every path-level coordinate functional $\widetilde{\varphi}_\beta$ vanishes on the Brauer
relation ideal $I_\Gamma$. -/
theorem brauerIdeal_le_ker_coordPathLinear (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) :
    (Γ.brauerIdeal k).restrictScalars k ≤ LinearMap.ker (Γ.coordPathLinear k b) :=
  fun _ hx ↦ (Γ.brauerIdeal_le_ker_iff k (Γ.coordPathLinear k b)).mpr
    (fun pu pv _ hr ↦ Γ.coordPathLinear_ofPath_mul_relator_mul_ofPath k b pu pv hr) _ hx

/-- Quotient-lifted $k$-linear coordinate functional $\varphi_\beta : \Lambda_\Gamma(k) \to_k k$
associated to $\beta \in \mathcal{B}_\Gamma$. -/
noncomputable def coordLinear (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    (b : Γ.BasisIndex) : Γ.BrauerAlgebra k →ₗ[k] k :=
  Submodule.liftQ ((Γ.brauerIdeal k).restrictScalars k) (Γ.coordPathLinear k b)
    (Γ.brauerIdeal_le_ker_coordPathLinear k b)

/-- Definitional unfolding of `BrauerConfiguration.coordLinear`. -/
lemma coordLinear_def (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    (b : Γ.BasisIndex) :
    Γ.coordLinear k b = Submodule.liftQ ((Γ.brauerIdeal k).restrictScalars k)
      (Γ.coordPathLinear k b) (Γ.brauerIdeal_le_ker_coordPathLinear k b) := rfl

/-- Evaluating `BrauerConfiguration.coordLinear` on $\pi_\Gamma(x)$ recovers
`BrauerConfiguration.coordPathLinear`. -/
@[simp, grind =] theorem coordLinear_mkQBrauerAlgebra (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) (b : Γ.BasisIndex) (x : pathAlgebra k Γ.QuiverVertex) :
    Γ.coordLinear k b (Γ.mkQBrauerAlgebra k x) = Γ.coordPathLinear k b x := rfl

/-- Evaluating $\varphi_\beta$ on the matching basis element $b_\beta$ yields $1$. -/
@[simp] lemma coordLinear_toAlgebra_self (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (b : Γ.BasisIndex) :
    Γ.coordLinear k b (b.toAlgebra k) = 1 := by
  rw [BasisIndex.toAlgebra_def, coordLinear_mkQBrauerAlgebra, coordPathLinear_ofPath]
  cases b with
  | idem U => exact Γ.coordOnPath_idem_self k U
  | properOrbit h m hm_pos hm_lt => exact Γ.coordOnPath_properOrbit_self k h m hm_pos hm_lt _
  | specialCycle U =>
    exact Γ.coordOnPath_specialCycle_eq_one k (Γ.not_isTruncated_repAngle U)
      (Γ.repAngle_polygonOf U)

/-- Evaluating $\varphi_\beta$ on a distinct basis element $b_{\beta'}$ ($\beta \neq \beta'$)
yields $0$. -/
lemma coordLinear_toAlgebra_of_ne (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsNondegenerate] {b b' : Γ.BasisIndex} (hne : b ≠ b') :
    Γ.coordLinear k b (b'.toAlgebra k) = 0 := by
  rw [BasisIndex.toAlgebra_def, coordLinear_mkQBrauerAlgebra, coordPathLinear_ofPath]
  cases b with
  | idem U =>
    refine Γ.coordOnPath_idem_of_ne k fun he ↦ ?_
    cases b' with
    | idem V =>
      have h1 := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.1.polygon) he
      simp only [BasisIndex.toTotalPath_idem, TotalPath.nil_fst] at h1
      exact hne (congrArg BasisIndex.idem h1.symm)
    | properOrbit h₂ m₂ hm₂_pos _ =>
      have := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) he
      simp only [BasisIndex.toTotalPath_properOrbit, length_orbitTotalPath,
        TotalPath.length_nil] at this; omega
    | specialCycle V =>
      have hl := (Γ.two_le_specialCycleLength_iff_not_isTruncated _).mpr
        (Γ.not_isTruncated_repAngle V)
      have := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) he
      simp only [BasisIndex.toTotalPath_specialCycle, length_specialCycleTotalPath,
        TotalPath.length_nil] at this; omega
  | properOrbit h₁ m₁ hm₁_pos hm₁_lt =>
    refine Γ.coordOnPath_properOrbit_of_ne k fun he ↦ ?_
    cases b' with
    | idem V =>
      have := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) he
      simp only [BasisIndex.toTotalPath_idem, TotalPath.length_nil, length_orbitTotalPath] at this
      omega
    | properOrbit h₂ m₂ hm₂_pos hm₂_lt =>
      obtain ⟨rfl, rfl⟩ := Γ.orbitTotalPath_inj_of_pos hm₁_pos he.symm; exact hne rfl
    | specialCycle V =>
      obtain ⟨hh, hlen⟩ := Γ.orbitTotalPath_inj_of_pos hm₁_pos he.symm; rw [hh] at hm₁_lt; omega
  | specialCycle U =>
    refine Γ.coordOnPath_specialCycle_eq_zero k fun h ht hp he ↦ ?_
    have hl := (Γ.two_le_specialCycleLength_iff_not_isTruncated h).mpr ht
    cases b' with
    | idem V =>
      have := congrArg (fun x : TotalPath Γ.QuiverVertex ↦ x.2.2.length) he
      simp only [BasisIndex.toTotalPath_idem, TotalPath.length_nil,
        length_specialCycleTotalPath] at this; omega
    | properOrbit h₂ m₂ hm₂_pos hm₂_lt =>
      obtain ⟨hh, hlen⟩ := Γ.orbitTotalPath_inj_of_pos hm₂_pos he; rw [← hh] at hlen; omega
    | specialCycle V =>
      obtain ⟨hh, -⟩ := Γ.orbitTotalPath_inj_of_pos (by omega) he.symm
      exact hne (congrArg BasisIndex.specialCycle (hp.symm.trans (hh ▸ Γ.repAngle_polygonOf V)))

/-- Kronecker-delta biorthogonality $\varphi_\beta(b_{\beta'}) = \delta_{\beta, \beta'}$ on a
nondegenerate Brauer configuration. -/
theorem coordLinear_toAlgebra (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsNondegenerate] (b b' : Γ.BasisIndex) [Decidable (b = b')] :
    Γ.coordLinear k b (b'.toAlgebra k) = if b = b' then 1 else 0 := by
  by_cases h : b = b'
  · subst h; rw [ite_eq_left rfl, Γ.coordLinear_toAlgebra_self k b]
  · rw [ite_eq_right h, Γ.coordLinear_toAlgebra_of_ne k h]

/-- Polygon augmentation functional $\varepsilon_U := \varphi_{\iota_{\mathrm{id}}(U)} :
\Lambda_\Gamma(k) \to_k k$. -/
noncomputable def augLinear (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    (U : Γ.Polygon) : Γ.BrauerAlgebra k →ₗ[k] k := Γ.coordLinear k (.idem U)

/-- Definitional unfolding of `BrauerConfiguration.augLinear`. -/
lemma augLinear_def (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    (U : Γ.Polygon) : Γ.augLinear k U = Γ.coordLinear k (.idem U) := rfl

/-- Evaluating `BrauerConfiguration.augLinear` at $x$ returns the `idem U` coordinate of $x$. -/
@[simp, grind =] lemma augLinear_apply (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) (U : Γ.Polygon) (x : Γ.BrauerAlgebra k) :
    Γ.augLinear k U x = Γ.coordLinear k (.idem U) x := rfl

/-- Canonical Frobenius linear functional $\phi_\Gamma := \sum_{U \in \Gamma_1}
\varphi_{\iota_{\mathrm{cyc}}(U)} : \Lambda_\Gamma(k) \to_k k$. -/
noncomputable def frobeniusForm (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) : Γ.BrauerAlgebra k →ₗ[k] k :=
  let _ := Fintype.ofFinite Γ.Polygon; ∑ U : Γ.Polygon, Γ.coordLinear k (.specialCycle U)

/-- Explicit sum formula for `BrauerConfiguration.frobeniusForm` over all polygons $U$. -/
lemma frobeniusForm_def [Fintype H] (k : Type*) [CommRing k] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] :
    Γ.frobeniusForm k = ∑ U : Γ.Polygon, Γ.coordLinear k (.specialCycle U) :=
  Finset.sum_congr (congrArg (@Finset.univ Γ.Polygon) (Subsingleton.elim _ _)) fun _ _ ↦ rfl

private lemma frobeniusForm_apply_eq_sum (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) (x : Γ.BrauerAlgebra k) :
    Γ.frobeniusForm k x =
      let _ := Fintype.ofFinite Γ.Polygon; ∑ U : Γ.Polygon, Γ.coordLinear k (.specialCycle U) x :=
  let _ := Fintype.ofFinite Γ.Polygon
  LinearMap.sum_apply Finset.univ (fun U ↦ Γ.coordLinear k (.specialCycle U)) x

/-- The Frobenius form $\phi_\Gamma$ vanishes on every idempotent basis element. -/
lemma frobeniusForm_toAlgebra_idem (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (V : Γ.Polygon) :
    Γ.frobeniusForm k ((BasisIndex.idem V).toAlgebra k) = 0 := by
  rw [Γ.frobeniusForm_apply_eq_sum k]; let _ := Fintype.ofFinite Γ.Polygon
  exact Finset.sum_eq_zero fun U _ ↦ Γ.coordLinear_toAlgebra_of_ne k fun h ↦ by cases h

/-- The Frobenius form $\phi_\Gamma$ vanishes on every polygon idempotent $\overline{e}_V$. -/
@[simp, grind =] lemma frobeniusForm_vertexIdem (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (V : Γ.Polygon) :
    Γ.frobeniusForm k (Γ.vertexIdem k V) = 0 := by
  rw [← BasisIndex.toAlgebra_idem, Γ.frobeniusForm_toAlgebra_idem k V]

/-- The Frobenius form $\phi_\Gamma$ vanishes on every proper orbit basis element. -/
lemma frobeniusForm_toAlgebra_properOrbit (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (h : H) (m : ℕ)
    (hm_pos : 0 < m) (hm_lt : m < Γ.specialCycleLength h) :
    Γ.frobeniusForm k ((BasisIndex.properOrbit h m hm_pos hm_lt).toAlgebra k) = 0 := by
  rw [Γ.frobeniusForm_apply_eq_sum k]; let _ := Fintype.ofFinite Γ.Polygon
  exact Finset.sum_eq_zero fun U _ ↦ Γ.coordLinear_toAlgebra_of_ne k fun h' ↦ by cases h'

/-- The Frobenius form $\phi_\Gamma$ evaluates to $1$ on every special-cycle basis element. -/
lemma frobeniusForm_toAlgebra_specialCycle (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (V : Γ.Polygon) :
    Γ.frobeniusForm k ((BasisIndex.specialCycle V).toAlgebra k) = 1 := by
  rw [Γ.frobeniusForm_apply_eq_sum k]; let _ := Fintype.ofFinite Γ.Polygon
  rw [Finset.sum_eq_single V]
  · exact Γ.coordLinear_toAlgebra_self k (.specialCycle V)
  · intro U _ hUV
    exact Γ.coordLinear_toAlgebra_of_ne k fun he ↦ hUV (BasisIndex.specialCycle.inj he)
  · intro hnot; exact absurd (Finset.mem_univ V) hnot

/-- The Frobenius form $\phi_\Gamma$ evaluates to $1$ on every polygon special cycle
$\overline{C}_V$. -/
@[simp, grind =] lemma frobeniusForm_polygonSpecialCycle (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (V : Γ.Polygon) :
    Γ.frobeniusForm k (Γ.polygonSpecialCycle k V) = 1 :=
  Γ.frobeniusForm_toAlgebra_specialCycle k V

/-- Over any commutative ring $k$, $\{b_\beta\}_{\beta \in \mathcal{B}_\Gamma}$ is $k$-linearly
independent in $\Lambda_\Gamma(k)$. -/
theorem linearIndependent_toAlgebra (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] :
    LinearIndependent k (fun b : Γ.BasisIndex ↦ b.toAlgebra k) := by
  rw [linearIndependent_iff']; intro s c hc b hb
  have hval := congrArg (Γ.coordLinear k b) hc
  simp only [map_sum, map_smul, smul_eq_mul, map_zero] at hval
  classical rw [Finset.sum_eq_single b] at hval
  · simpa only [Γ.coordLinear_toAlgebra_self k b, mul_one] using hval
  · intro b' _ hb'; rw [Γ.coordLinear_toAlgebra_of_ne k (Ne.symm hb'), mul_zero]
  · intro hnot; exact absurd hb hnot

/-- Over any commutative ring $k$, $\{b_\beta\}_{\beta \in \mathcal{B}_\Gamma}$ spans
$\Lambda_\Gamma(k)$ as a $k$-module. -/
theorem span_range_toAlgebra_eq_top (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] :
    Submodule.span k (Set.range fun b : Γ.BasisIndex ↦ b.toAlgebra k) = ⊤ := by
  have hkey : ∀ w : TotalPath Γ.QuiverVertex, Γ.mkQBrauerAlgebra k (ofPath w) ∈
      Submodule.span k (Set.range fun b : Γ.BasisIndex ↦ b.toAlgebra k) := fun w ↦ by
    rcases Γ.orbitTotalPath_or_hasType3Factor w with hnil | ⟨h, ht, hpos, horb⟩ | htype3
    · rw [hnil, show w.1 = ⟨w.1.polygon⟩ by cases w.1; rfl]
      exact Submodule.subset_span ⟨.idem w.1.polygon, rfl⟩
    · rcases lt_trichotomy w.2.2.length (Γ.specialCycleLength h) with hlt | heq | hgt
      · rw [horb]; exact Submodule.subset_span ⟨.properOrbit h w.2.2.length hpos hlt, rfl⟩
      · rw [horb, heq]; change Γ.specialCycleClass k h ht ∈ _
        rw [Γ.specialCycleClass_eq_polygonSpecialCycle k h ht]
        exact Submodule.subset_span ⟨.specialCycle (Γ.polygonOf h), rfl⟩
      · rw [horb, (Γ.mkQBrauerAlgebra_eq_zero_iff k).mpr
            (Γ.ofPath_orbitTotalPath_mem_brauerIdeal_of_gt k ht hgt)]
        exact Submodule.zero_mem _
    · rw [(Γ.mkQBrauerAlgebra_eq_zero_iff k).mpr
          (Γ.ofPath_mem_brauerIdeal_of_hasType3Factor k htype3)]
      exact Submodule.zero_mem _
  have htop : Submodule.span k (Set.range fun w : TotalPath Γ.QuiverVertex ↦
      (Γ.mkQBrauerAlgebra k).toLinearMap (ofPath w)) = ⊤ := by
    have hmap : Submodule.map (Γ.mkQBrauerAlgebra k).toLinearMap ⊤ = ⊤ := by
      rw [Submodule.map_top, LinearMap.range_eq_top.mpr fun y ↦ by
        obtain ⟨f, rfl⟩ := Γ.mkQBrauerAlgebra_surjective k y; exact ⟨f, rfl⟩]
    rw [← hmap, ← (pathAlgebraBasis k Γ.QuiverVertex).span_eq, Submodule.map_span,
      coe_pathAlgebraBasis, ← Set.range_comp]; rfl
  rw [eq_top_iff, ← htop]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun w ↦ SetLike.mem_coe.mpr (hkey w))

/-- **Canonical normal-form free $k$-basis of $\Lambda_\Gamma(k)$**: for any nondegenerate Brauer
configuration $\Gamma$ on a finite angle type $H$ and any commutative ring $k$, the family
`BrauerConfiguration.BasisIndex.toAlgebra` forms a `Module.Basis` of $\Lambda_\Gamma(k)$. -/
noncomputable def brauerBasis (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsNondegenerate] : Module.Basis Γ.BasisIndex k (Γ.BrauerAlgebra k) :=
  Module.Basis.mk (Γ.linearIndependent_toAlgebra k) (Γ.span_range_toAlgebra_eq_top k).ge

/-- Definitional unfolding of `BrauerConfiguration.brauerBasis`. -/
lemma brauerBasis_def (k : Type*) [CommRing k] [Finite H] (Γ : BrauerConfiguration H)
    [Γ.IsNondegenerate] :
    Γ.brauerBasis k =
      Module.Basis.mk (Γ.linearIndependent_toAlgebra k) (Γ.span_range_toAlgebra_eq_top k).ge := rfl

/-- Coercion of `BrauerConfiguration.brauerBasis` to `BrauerConfiguration.BasisIndex.toAlgebra`. -/
@[simp, grind =] theorem coe_brauerBasis (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] :
    ⇑(Γ.brauerBasis k) = fun b : Γ.BasisIndex ↦ b.toAlgebra k := Module.Basis.coe_mk _ _

/-- The $\beta$-th coordinate of $x \in \Lambda_\Gamma(k)$ with respect to
`BrauerConfiguration.brauerBasis` equals `BrauerConfiguration.coordLinear` $k$ $\beta$ $x$. -/
@[simp, grind =] theorem brauerBasis_repr_apply (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] (x : Γ.BrauerAlgebra k) (b : Γ.BasisIndex) :
    (Γ.brauerBasis k).repr x b = Γ.coordLinear k b x := by
  classical
  conv_rhs => rw [← (Γ.brauerBasis k).linearCombination_repr x]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  by_cases hb : b ∈ ((Γ.brauerBasis k).repr x).support
  · rw [Finset.sum_eq_single b]
    · simp only [map_smul, coe_brauerBasis, Γ.coordLinear_toAlgebra_self k b, smul_eq_mul, mul_one]
    · intro b' _ hb'
      simp only [map_smul, coe_brauerBasis, Γ.coordLinear_toAlgebra_of_ne k (Ne.symm hb'),
        smul_eq_mul, mul_zero]
    · intro hnot; exact absurd hb hnot
  · rw [Finsupp.notMem_support_iff.mp hb]
    exact (Finset.sum_eq_zero fun b' hb' ↦ by
      simp only [map_smul, coe_brauerBasis,
        Γ.coordLinear_toAlgebra_of_ne k (fun he : b = b' ↦ hb (he ▸ hb')), smul_eq_mul,
        mul_zero]).symm

/-- Coordinate expansion $x = \sum_{\beta \in \mathcal{B}_\Gamma} \varphi_\beta(x)\, b_\beta$ for
every $x \in \Lambda_\Gamma(k)$. -/
theorem sum_coordLinear_smul_toAlgebra [Fintype H] (k : Type*) [CommRing k]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] [DecidableRel Γ.ψ.r]
    (x : Γ.BrauerAlgebra k) :
    ∑ b : Γ.BasisIndex, Γ.coordLinear k b x • b.toAlgebra k = x := by
  simpa only [brauerBasis_repr_apply, coe_brauerBasis] using (Γ.brauerBasis k).sum_repr x

/-- Over any commutative ring $k$, $\Lambda_\Gamma(k)$ is a free $k$-module when $\Gamma$ is
nondegenerate on a finite angle type $H$. -/
instance instModuleFreeBrauerAlgebra (k : Type*) [CommRing k] [Finite H]
    (Γ : BrauerConfiguration H) [Γ.IsNondegenerate] : Module.Free k (Γ.BrauerAlgebra k) :=
  Module.Free.of_basis (Γ.brauerBasis k)
end CoordinateFunctionalsAndBasis
section MultiplicationTable
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]
/-- Left vertex-idempotent law $\overline{e}_U b_\beta = \delta_{U, U_2} b_\beta$ in operator
multiplication order, where $U_2$ is `b.targetPolygon`. -/
theorem vertexIdem_mul_toAlgebra (U : Γ.Polygon) (b : Γ.BasisIndex)
    [Decidable (U = b.targetPolygon)] :
    Γ.vertexIdem k U * b.toAlgebra k = if U = b.targetPolygon then b.toAlgebra k else 0 := by
  rw [vertexIdem_def, BasisIndex.toAlgebra_def, ← map_mul]
  rcases hpath : b.toTotalPath with ⟨u, v, p⟩
  have hv : v = ⟨b.targetPolygon⟩ := by have := b.toTotalPath_snd_fst; rwa [hpath] at this
  subst hv
  by_cases hU : U = b.targetPolygon
  · subst hU; rw [ite_eq_left rfl, vertexIdempotent_mul_ofPath]
  · rw [ite_eq_right hU,
      vertexIdempotent_mul_ofPath_of_ne _ (fun he ↦ hU (congrArg QuiverVertex.polygon he)),
      map_zero]

/-- Right vertex-idempotent law $b_\beta \overline{e}_U = \delta_{U, U_1} b_\beta$ in operator
multiplication order, where $U_1$ is `b.sourcePolygon`. -/
theorem toAlgebra_mul_vertexIdem (b : Γ.BasisIndex) (U : Γ.Polygon)
    [Decidable (U = b.sourcePolygon)] :
    b.toAlgebra k * Γ.vertexIdem k U = if U = b.sourcePolygon then b.toAlgebra k else 0 := by
  rw [vertexIdem_def, BasisIndex.toAlgebra_def, ← map_mul]
  rcases hpath : b.toTotalPath with ⟨u, v, p⟩
  have hu : u = ⟨b.sourcePolygon⟩ := by have := b.toTotalPath_fst; rwa [hpath] at this
  subst hu
  by_cases hU : U = b.sourcePolygon
  · subst hU; rw [ite_eq_left rfl, ofPath_mul_vertexIdempotent]
  · rw [ite_eq_right hU,
      ofPath_mul_vertexIdempotent_of_ne _ (fun he ↦ hU (congrArg QuiverVertex.polygon he)),
      map_zero]

/-- Left annihilation of `BrauerConfiguration.polygonSpecialCycle` by any arrow coset:
$\overline{\alpha}_h \overline{C}_U = 0$. -/
@[simp, grind =] theorem arrowElem_mul_polygonSpecialCycle (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h))
    (U : Γ.Polygon) : Γ.arrowElem k h ht * Γ.polygonSpecialCycle k U = 0 :=
  Γ.arrowElem_mul_specialCycleClass_eq_zero k (Γ.repAngle U) h (Γ.not_isTruncated_repAngle U) ht

/-- Right annihilation of `BrauerConfiguration.polygonSpecialCycle` by any arrow coset:
$\overline{C}_U \overline{\alpha}_h = 0$. -/
@[simp, grind =] theorem polygonSpecialCycle_mul_arrowElem (U : Γ.Polygon) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) : Γ.polygonSpecialCycle k U * Γ.arrowElem k h ht = 0 :=
  Γ.specialCycleClass_mul_arrowElem_eq_zero k (Γ.repAngle U) h (Γ.not_isTruncated_repAngle U) ht

/-- Multiplying any positive-length orbit coset on the right by $\overline{C}_U$ yields $0$. -/
theorem orbitElem_mul_polygonSpecialCycle_of_pos (h : H) (ht : ¬ Γ.IsTruncated (Γ.s h)) {m : ℕ}
    (hm : 0 < m) (U : Γ.Polygon) : Γ.orbitElem k h ht m * Γ.polygonSpecialCycle k U = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Nat.succ_eq_add_one, Nat.add_comm r 1, Γ.orbitElem_add k h ht 1 r, Γ.orbitElem_one k,
    mul_assoc, Γ.arrowElem_mul_polygonSpecialCycle k h ht U, mul_zero]

/-- Multiplying $\overline{C}_U$ on the right by any positive-length orbit coset yields $0$. -/
theorem polygonSpecialCycle_mul_orbitElem_of_pos (U : Γ.Polygon) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) {m : ℕ} (hm : 0 < m) :
    Γ.polygonSpecialCycle k U * Γ.orbitElem k h ht m = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Γ.orbitElem_succ k h ht r, ← mul_assoc,
    Γ.polygonSpecialCycle_mul_arrowElem k U ((Γ.σ ^ r) h) (Γ.not_isTruncated_σ_pow ht r), zero_mul]

/-- The product of any two polygon special cycles $\overline{C}_U \overline{C}_V$ vanishes. -/
@[simp, grind =] theorem polygonSpecialCycle_mul_polygonSpecialCycle (U V : Γ.Polygon) :
    Γ.polygonSpecialCycle k U * Γ.polygonSpecialCycle k V = 0 := by
  rw [polygonSpecialCycle_def k Γ V, ← Γ.orbitElem_specialCycleLength k]
  exact Γ.polygonSpecialCycle_mul_orbitElem_of_pos k U (Γ.repAngle V)
    (Γ.not_isTruncated_repAngle V) (Γ.specialCycleLength_pos (Γ.repAngle V))

/-- Left annihilation of positive-length basis elements by $\overline{C}_U$: for every
$\beta \in \mathcal{B}_\Gamma$ with $\beta \neq \iota_{\mathrm{id}}(V)$ for all $V$,
$\overline{C}_U b_\beta = 0$. -/
theorem polygonSpecialCycle_mul_toAlgebra_of_ne_idem (U : Γ.Polygon) {b : Γ.BasisIndex}
    (hb : ∀ V : Γ.Polygon, b ≠ .idem V) : Γ.polygonSpecialCycle k U * b.toAlgebra k = 0 := by
  cases b with
  | idem V => exact absurd rfl (hb V)
  | properOrbit h m hm_pos hm_lt =>
    rw [BasisIndex.toAlgebra_properOrbit k h m hm_pos hm_lt
      (ht := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt)]
    exact Γ.polygonSpecialCycle_mul_orbitElem_of_pos k U h _ hm_pos
  | specialCycle V =>
    rw [BasisIndex.toAlgebra_specialCycle]
    exact Γ.polygonSpecialCycle_mul_polygonSpecialCycle k U V

/-- Right annihilation of positive-length basis elements by $\overline{C}_U$: for every
$\beta \in \mathcal{B}_\Gamma$ with $\beta \neq \iota_{\mathrm{id}}(V)$ for all $V$,
$b_\beta \overline{C}_U = 0$. -/
theorem toAlgebra_mul_polygonSpecialCycle_of_ne_idem {b : Γ.BasisIndex}
    (hb : ∀ V : Γ.Polygon, b ≠ .idem V) (U : Γ.Polygon) :
    b.toAlgebra k * Γ.polygonSpecialCycle k U = 0 := by
  cases b with
  | idem V => exact absurd rfl (hb V)
  | properOrbit h m hm_pos hm_lt =>
    rw [BasisIndex.toAlgebra_properOrbit k h m hm_pos hm_lt
      (ht := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt)]
    exact Γ.orbitElem_mul_polygonSpecialCycle_of_pos k h _ hm_pos U
  | specialCycle V =>
    rw [BasisIndex.toAlgebra_specialCycle]
    exact Γ.polygonSpecialCycle_mul_polygonSpecialCycle k V U

/-- **Operator-order multiplication law for proper orbit basis elements**: for
$\beta = \iota_{\mathrm{orb}}(h, m)$ and $\beta' = \iota_{\mathrm{orb}}(h', m')$, the product
$b_{\beta'} b_\beta$ equals $b_{\iota_{\mathrm{orb}}(h, m + m')}$ if $h' = \sigma^m(h)$ and
$m + m' < \ell(h)$, equals $\overline{C}_{[h]}$ if $h' = \sigma^m(h)$ and $m + m' = \ell(h)$, and
equals $0$ otherwise. -/
theorem properOrbit_mul_properOrbit (h : H) (m : ℕ) (hm_pos : 0 < m)
    (hm_lt : m < Γ.specialCycleLength h) (h' : H) (m' : ℕ) (hm'_pos : 0 < m')
    (hm'_lt : m' < Γ.specialCycleLength h') [Decidable (h' = (Γ.σ ^ m) h)] :
    (BasisIndex.properOrbit h' m' hm'_pos hm'_lt).toAlgebra k *
        (BasisIndex.properOrbit h m hm_pos hm_lt).toAlgebra k =
      if h' = (Γ.σ ^ m) h then
        if hsum : m + m' < Γ.specialCycleLength h then
          (BasisIndex.properOrbit h (m + m') (by omega) hsum).toAlgebra k
        else if m + m' = Γ.specialCycleLength h then Γ.polygonSpecialCycle k (Γ.polygonOf h)
        else 0
      else 0 := by
  let ht := not_isTruncated_of_lt_specialCycleLength hm_pos hm_lt
  let ht' := not_isTruncated_of_lt_specialCycleLength hm'_pos hm'_lt
  rw [BasisIndex.toAlgebra_properOrbit k h' m' hm'_pos hm'_lt (ht := ht'),
    BasisIndex.toAlgebra_properOrbit k h m hm_pos hm_lt (ht := ht)]
  by_cases hh : h' = (Γ.σ ^ m) h
  · subst hh; rw [ite_eq_left rfl, ← Γ.orbitElem_add k h ht m m']
    by_cases hsum : m + m' < Γ.specialCycleLength h
    · rw [dite_eq_left hsum, BasisIndex.toAlgebra_properOrbit k h (m + m') _ hsum (ht := ht)]
    · rw [dite_eq_right hsum]
      by_cases heq : m + m' = Γ.specialCycleLength h
      · rw [ite_eq_left heq, heq, Γ.orbitElem_specialCycleLength k,
          Γ.specialCycleClass_eq_polygonSpecialCycle k]
      · rw [ite_eq_right heq]; exact Γ.orbitElem_eq_zero_of_gt k ht (by omega)
  · rw [ite_eq_right hh]
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm'_pos.ne'
    have hne_arr : h' ≠ Γ.σ ((Γ.σ ^ r) h) := by
      rwa [Nat.succ_eq_add_one, pow_succ' Γ.σ r, Equiv.Perm.mul_apply] at hh
    rw [Γ.orbitElem_succ k h ht r, Nat.succ_eq_add_one, Nat.add_comm r' 1,
      Γ.orbitElem_add k h' ht' 1 r', Γ.orbitElem_one k]
    calc (Γ.orbitElem k ((Γ.σ ^ 1) h') (Γ.not_isTruncated_σ_pow ht' 1) r' *
            Γ.arrowElem k h' ht') *
          (Γ.arrowElem k ((Γ.σ ^ r) h) (Γ.not_isTruncated_σ_pow ht r) * Γ.orbitElem k h ht r)
        = Γ.orbitElem k ((Γ.σ ^ 1) h') (Γ.not_isTruncated_σ_pow ht' 1) r' *
            (Γ.arrowElem k h' ht' *
              Γ.arrowElem k ((Γ.σ ^ r) h) (Γ.not_isTruncated_σ_pow ht r)) *
            Γ.orbitElem k h ht r := by simp only [mul_assoc]
      _ = 0 := by
          rw [Γ.arrowElem_mul_arrowElem_eq_zero_of_ne k (Γ.not_isTruncated_σ_pow ht r) ht' hne_arr,
            mul_zero, zero_mul]
end MultiplicationTable
section DimensionFormulas
variable {H : Type*}

private lemma sum_angle_specialCycleLength_sub_one [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) :
    ∑ h : H, (Γ.specialCycleLength h - 1) =
      ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1) := by
  have hpart : (Finset.univ : Finset H) =
      Finset.univ.biUnion fun w : Γ.Vertex ↦ Γ.vertexFinset w := by ext h; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hconst : ∀ h ∈ Γ.vertexFinset w,
        Γ.specialCycleLength h - 1 = Γ.m w * Γ.valency w - 1 := fun h hh ↦ by
      obtain rfl : Γ.s h = w := Γ.mem_vertexFinset_iff.mp hh; rfl
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
      ← Γ.valency_eq_card_vertexFinset w]
  · intro w₁ _ w₂ _ hne
    exact Finset.disjoint_left.mpr fun h hh₁ hh₂ ↦
      hne ((Γ.mem_vertexFinset_iff.mp hh₁).symm.trans (Γ.mem_vertexFinset_iff.mp hh₂))

/-- **Index cardinality formula**: for any Brauer configuration $\Gamma$ on a finite angle type $H$,
$|\mathcal{B}_\Gamma| = 2 |\Gamma_1| + \sum_{w \in \Gamma_0}
\mathrm{val}(w)\bigl(\mathfrak{m}(w)\,\mathrm{val}(w) - 1\bigr)$. -/
theorem card_basisIndex [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] :
    Fintype.card Γ.BasisIndex =
      2 * Fintype.card Γ.Polygon + ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1) := by
  rw [Fintype.card_congr Γ.basisIndexEquiv, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_sigma, ← sum_angle_specialCycleLength_sub_one Γ]
  have hstep : ∑ h : H, Fintype.card {m : Fin (Γ.specialCycleLength h) // 0 < (m : ℕ)} =
      ∑ h : H, (Γ.specialCycleLength h - 1) :=
    Finset.sum_congr rfl fun h _ ↦ Γ.card_properOrbitStep h
  rw [hstep]; ring

/-- `Nat.card` form of the normal-form basis index cardinality formula under `[Finite H]`. -/
theorem natCard_basisIndex [Finite H] (Γ : BrauerConfiguration H) :
    Nat.card Γ.BasisIndex = 2 * Nat.card Γ.Polygon +
      (let _ := Fintype.ofFinite Γ.Vertex
      ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1)) := by
  classical
  cases nonempty_fintype H
  have hsum : (let _ := Fintype.ofFinite Γ.Vertex
      ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1)) =
      ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1) :=
    Finset.sum_congr (congrArg (@Finset.univ Γ.Vertex) (Subsingleton.elim _ _)) fun _ _ ↦ rfl
  rw [hsum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Γ.card_basisIndex]

/-- **Rank and dimension formula for Brauer configuration algebras**: over any nontrivial
commutative ring $k$ (in particular, any field $K$), the free $k$-rank `Module.finrank` of
$\Lambda_\Gamma(k)$ equals
$2 |\Gamma_1| + \sum_{w \in \Gamma_0} \mathrm{val}(w)\bigl(\mathfrak{m}(w)\,\mathrm{val}(w) -
1\bigr)$. -/
theorem finrank_brauerAlgebra (k : Type*) [CommRing k] [Nontrivial k] [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] [Γ.IsNondegenerate] :
    Module.finrank k (Γ.BrauerAlgebra k) =
      2 * Fintype.card Γ.Polygon + ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1) := by
  rw [Module.finrank_eq_card_basis (Γ.brauerBasis k), Γ.card_basisIndex]

private lemma brauerGraph_sum_simplification [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] [Γ.IsBrauerGraph] :
    2 * Fintype.card Γ.Polygon + ∑ w : Γ.Vertex, Γ.valency w * (Γ.m w * Γ.valency w - 1) =
      ∑ w : Γ.Vertex, Γ.m w * Γ.valency w ^ 2 := by
  have hsplit : ∀ w : Γ.Vertex,
      Γ.valency w + Γ.valency w * (Γ.m w * Γ.valency w - 1) = Γ.m w * Γ.valency w ^ 2 := fun w ↦ by
    obtain ⟨h, rfl⟩ := Γ.s_surjective w
    have hpos : 1 ≤ Γ.m (Γ.s h) * Γ.valency (Γ.s h) :=
      Nat.mul_pos (Γ.m_pos (Γ.s h)) (Γ.valency_pos (Γ.s h))
    calc Γ.valency (Γ.s h) + Γ.valency (Γ.s h) * (Γ.m (Γ.s h) * Γ.valency (Γ.s h) - 1)
        = Γ.valency (Γ.s h) * (1 + (Γ.m (Γ.s h) * Γ.valency (Γ.s h) - 1)) := by
            rw [mul_add, mul_one]
      _ = Γ.valency (Γ.s h) * (Γ.m (Γ.s h) * Γ.valency (Γ.s h)) := by rw [Nat.add_sub_of_le hpos]
      _ = Γ.m (Γ.s h) * Γ.valency (Γ.s h) ^ 2 := by ring
  rw [← Γ.card_eq_two_mul_card_polygon, ← Γ.sum_valency_eq_card, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun w _ ↦ hsplit w

/-- **Brauer graph index cardinality formula**: when $\Gamma$ is a Brauer graph on a finite angle
type $H$, $|\mathcal{B}_\Gamma| = \sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{val}(w)^2$. -/
theorem card_basisIndex_of_isBrauerGraph [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] [Γ.IsBrauerGraph] :
    Fintype.card Γ.BasisIndex = ∑ w : Γ.Vertex, Γ.m w * Γ.valency w ^ 2 := by
  rw [Γ.card_basisIndex, brauerGraph_sum_simplification Γ]

/-- **Brauer graph algebra rank and dimension formula**: when $\Gamma$ is a Brauer graph on a finite
angle type $H$ and $k$ is any nontrivial commutative ring,
$\mathrm{finrank}_k\,\Lambda_\Gamma(k) = \sum_{w \in \Gamma_0}
\mathfrak{m}(w)\,\mathrm{val}(w)^2$. -/
theorem finrank_brauerAlgebra_of_isBrauerGraph (k : Type*) [CommRing k] [Nontrivial k] [Fintype H]
    [DecidableEq H] (Γ : BrauerConfiguration H) [Γ.IsBrauerGraph] :
    Module.finrank k (Γ.BrauerAlgebra k) = ∑ w : Γ.Vertex, Γ.m w * Γ.valency w ^ 2 := by
  classical rw [Γ.finrank_brauerAlgebra k, brauerGraph_sum_simplification Γ]
end DimensionFormulas
section ConcreteDimensionWitness
/-- Concrete non-vacuity evaluation on `loopBrauerGraph`: over any nontrivial commutative ring $k$,
the single-loop Brauer graph algebra $\Lambda_\Gamma(k)$ has free $k$-rank $4$. -/
theorem finrank_brauerAlgebra_loopBrauerGraph (k : Type*) [CommRing k] [Nontrivial k] :
    Module.finrank k (loopBrauerGraph.BrauerAlgebra k) = 4 := by
  rw [loopBrauerGraph.finrank_brauerAlgebra_of_isBrauerGraph k]
  have huniv : (Finset.univ : Finset loopBrauerGraph.Vertex) = {loopBrauerGraph.s 0} := by
    ext w; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    obtain ⟨h, rfl⟩ := loopBrauerGraph.s_surjective w; exact loopBrauerGraph_s_eq h
  rw [huniv, Finset.sum_singleton, loopBrauerGraph_m, loopBrauerGraph_valency]; norm_num
end ConcreteDimensionWitness
end BrauerConfiguration
