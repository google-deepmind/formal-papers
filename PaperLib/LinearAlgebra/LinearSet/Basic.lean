module

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Linear Sets, Point Weights, Subgeometries, and Maximum Field of Linearity

This module develops the foundational theory of $F$-linear sets in a projective space
$\mathbb{P}_E(V)$ for a field extension $E / F$ and an $E$-vector space $V$ with
`[IsScalarTower F E V]`:

1. **Linear sets (`Projectivization.linearSet`)**: monotonicity, `⊥`/`⊤`, emptiness, `mapEquiv`
   equivariance, subspace intersection
   `(S : Set (ℙ E V)) ∩ linearSet E U = linearSet E ((S.submodule.restrictScalars F) ⊓ U)`, and
   projective span
   `Subspace.span (linearSet E U) = (Submodule.span E (U : Set V)).projectivization`.
2. **Point weights & subfield linearity (`Projectivization.linearSetWeight`,
   `Projectivization.IsLinearOver`, `Projectivization.spanIntermediateField`)**:
   $w_U(P) = \dim_F((P.\mathrm{submodule}|_F) \cap U)$, positivity/vanishing, bounds by $[E : F]$
   and $\dim_F U$, monotonicity, `mapEquiv` and subspace invariance, $K$-linearity over
   $K \in \mathrm{IntermediateField}\;F\;E$, promotion `toSubmoduleOfIsLinearOver`, divisibility of
   $\dim_F U$ and point weights by $[K : F]$, and $K$-span `spanIntermediateField K U`.
3. **Subgeometries & maximum field of linearity (`Projectivization.IsSubgeometry`,
   `Projectivization.IsIntermediateFieldLinearSet`, `Projectivization.IsMaxFieldOfLinearity`)**:
   $F$-subgeometries, intermediate-field linearity, and maximum field of linearity with `mapEquiv`
   invariance and characterization at $K = \bot$.
4. **Finite-field counting, properness, and non-tangent line bounds**: fiber partition
   $\sum_{P \in L_U} (|F|^{w_U(P)} - 1) = |F|^{\dim_F U} - 1$, cardinality upper bounds,
   properness $L_U \ne \mathbb{P}_E(V) \iff \dim_F U \le (\dim_E V - 1)[E : F]$, and the lower
   bound $|(L \cap L_U) \setminus \{P\}| \ge |F|$ when a subspace $L$ meets $L_U$ in $\ge 2$ points.
5. **Affine direction sets (`Projectivization.affineDirectionSet`)**: Fancsali–Sziklai–Takáts
   identification `affineDirectionSet E (U : Set V) = linearSet E U` and origin-line intersection
   cardinalities $|P.\mathrm{submodule} \cap U| = |F|^{w_U(P)}$.
6. **Directional affine lines & multiplicity (`Projectivization.affineLine`,
   `Projectivization.HasAffineLineMultiplicityDvd`,
   `Projectivization.ncard_inter_affineLine_eq_one_of_notMem`)**: cosets
   `{w : V | w - v ∈ P.submodule}`, non-determined direction characterization and singleton
   intersections, and secant-direction multiplicity divisibility.
7. **Nontrivial witnesses**: positive and negative witnesses on `GaloisField 2 2` over `ZMod 2`.

## Main declarations

* `Projectivization.linearSet`, `Projectivization.linearSet_inter_subspace`,
  `Projectivization.span_linearSet`, `Projectivization.linearSet_map_linearEquiv`
* `Projectivization.linearSetWeight`, `Projectivization.linearSetWeight_pos_iff_mem_linearSet`,
  `Projectivization.linearSetWeight_le_finrank_field`,
  `Projectivization.linearSetWeight_le_finrank_submodule`
* `Projectivization.IsLinearOver`, `Projectivization.toSubmoduleOfIsLinearOver`,
  `Projectivization.finrank_dvd_finrank_of_isLinearOver`,
  `Projectivization.finrank_dvd_linearSetWeight_of_isLinearOver`,
  `Projectivization.spanIntermediateField`
* `Projectivization.IsSubgeometry`, `Projectivization.IsIntermediateFieldLinearSet`,
  `Projectivization.IsMaxFieldOfLinearity`
* `Projectivization.sum_pow_linearSetWeight_sub_one`,
  `Projectivization.ncard_linearSet_le_sum_pow`,
  `Projectivization.linearSet_ne_univ_iff_finrank_le`,
  `Projectivization.natCard_le_ncard_sdiff_singleton_of_two_mem_linearSet`
* `Projectivization.affineDirectionSet`, `Projectivization.affineDirectionSet_eq_linearSet`,
  `Projectivization.ncard_submodule_inter_eq_pow_linearSetWeight`
* `Projectivization.affineLine`, `Projectivization.ncard_inter_affineLine_le_one_iff_notMem`,
  `Projectivization.ncard_inter_affineLine_eq_one_of_notMem`,
  `Projectivization.HasAffineLineMultiplicityDvd`

## References

* Vito Napolitano, Olga Polverino, Paolo Santonastaso, Ferdinando Zullo, *Classifications and
  constructions of minimum size linear sets*, arXiv:2201.02003 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-- Scalar tower `F → K → V` induced by an intermediate field `K` of `E / F` acting on an
`E`-vector space `V` in a tower `[IsScalarTower F E V]`. -/
instance instIsScalarTowerIntermediateField {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (K : IntermediateField F E) : IsScalarTower F K V where
  smul_assoc a c v := by
    change ((a • c : K) : E) • v = a • ((c : E) • v)
    rw [IntermediateField.coe_smul, smul_assoc]

/-! ### 1. Linear Sets -/

/-- The $F$-linear set in $\mathbb{P}_E(V)$ defined by an $F$-submodule $U \le V$: the set of
projective points $[u]$ generated by nonzero vectors $u \in U$. -/
@[expose]
def linearSet (E : Type*) [Field E] {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module E V]
    (U : Submodule F V) : Set (ℙ E V) :=
  {P | ∃ u ∈ U, ∃ hu : u ≠ 0, mk E u hu = P}

section LinearSetNoTower

variable {F E V : Type*} [Field F] [Field E]
  [AddCommGroup V] [Module F V] [Module E V]

/-- Definitional unfolding of `Projectivization.linearSet`. -/
theorem linearSet_def (U : Submodule F V) :
    linearSet E U = {P | ∃ u ∈ U, ∃ hu : u ≠ 0, mk E u hu = P} := rfl

/-- Membership criterion for `Projectivization.linearSet`. -/
@[simp, grind =]
theorem mem_linearSet_iff {U : Submodule F V} {P : ℙ E V} :
    P ∈ linearSet E U ↔ ∃ u ∈ U, ∃ hu : u ≠ 0, mk E u hu = P := Iff.rfl

/-- A point `mk E v hv` belongs to `linearSet E U` iff some nonzero $E$-multiple of `v` lies in
`U`. -/
@[grind =]
theorem mk_mem_linearSet_iff {U : Submodule F V} {v : V} (hv : v ≠ 0) :
    mk E v hv ∈ linearSet E U ↔ ∃ c : E, c ≠ 0 ∧ c • v ∈ U := by
  refine ⟨fun ⟨u, huU, hu0, hmk⟩ ↦ ?_, fun ⟨c, hc0, hcv⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := (mk_eq_mk_iff E u v hu0 hv).mp hmk
    exact ⟨(c : E), c.ne_zero, by rwa [← Units.smul_def, hc]⟩
  · exact ⟨c • v, hcv, smul_ne_zero hc0 hv,
      (mk_eq_mk_iff E (c • v) v (smul_ne_zero hc0 hv) hv).mpr ⟨Units.mk0 c hc0, rfl⟩⟩

/-- `Projectivization.linearSet` is monotone in the defining $F$-submodule. -/
@[gcongr, mono]
theorem linearSet_mono {U₁ U₂ : Submodule F V} (h : U₁ ≤ U₂) :
    linearSet E U₁ ⊆ linearSet E U₂ :=
  fun _ ⟨u, hu, hu0, hP⟩ ↦ ⟨u, h hu, hu0, hP⟩

/-- The linear set of the zero $F$-submodule is empty. -/
@[simp, grind =]
theorem linearSet_bot : linearSet E (⊥ : Submodule F V) = ∅ := by
  ext P; simp only [mem_linearSet_iff, Submodule.mem_bot, Set.mem_empty_iff_false, iff_false]
  rintro ⟨u, rfl, hu0, _⟩; exact hu0 rfl

/-- The linear set of the full $F$-submodule `⊤` is `Set.univ`. -/
@[simp, grind =]
theorem linearSet_top : linearSet E (⊤ : Submodule F V) = Set.univ := by
  ext P; simp only [mem_linearSet_iff, Submodule.mem_top, true_and, Set.mem_univ, iff_true]
  exact ⟨P.rep, P.rep_ne_zero, P.mk_rep⟩

/-- The linear set `linearSet E U` is empty iff `U = ⊥`. -/
@[simp, grind =]
theorem linearSet_eq_empty_iff {U : Submodule F V} : linearSet E U = ∅ ↔ U = ⊥ := by
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun u hu ↦ by_contra fun hu0 ↦ ?_,
    fun h ↦ h ▸ linearSet_bot⟩
  have hmem : mk E u hu0 ∈ linearSet E U := ⟨u, hu, hu0, rfl⟩
  rw [h] at hmem; exact hmem

/-- The projective span of `linearSet E U` is the projectivization of the $E$-span of `U`. -/
@[simp, grind =]
theorem span_linearSet (U : Submodule F V) :
    Subspace.span (linearSet E U) = (Submodule.span E (U : Set V)).projectivization := by
  apply Subspace.submodule.injective
  rw [Subspace.submodule_span, Subspace.submodule.apply_symm_apply]
  refine le_antisymm (iSup₂_le fun P ⟨u, huU, hu0, hP⟩ ↦ ?_) (Submodule.span_le.mpr fun u huU ↦ ?_)
  · rw [← hP, submodule_mk, Submodule.span_singleton_le_iff_mem]; exact Submodule.subset_span huU
  · by_cases hu0 : u = 0
    · subst hu0; exact zero_mem _
    · exact le_iSup₂ (f := fun P (_ : P ∈ linearSet E U) ↦ P.submodule) (mk E u hu0)
        ⟨u, huU, hu0, rfl⟩ (by rw [submodule_mk]; exact Submodule.mem_span_singleton_self u)

end LinearSetNoTower

section LinearSet

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- A point `P` belongs to `linearSet E U` iff `(P.submodule.restrictScalars F) ⊓ U ≠ ⊥`. -/
theorem mem_linearSet_iff_inf_ne_bot {U : Submodule F V} {P : ℙ E V} :
    P ∈ linearSet E U ↔ (P.submodule.restrictScalars F) ⊓ U ≠ ⊥ := by
  induction P using ind with | h v hv =>
  rw [mk_mem_linearSet_iff hv, ne_eq, Submodule.eq_bot_iff]; push Not
  refine ⟨fun ⟨c, hc0, hcv⟩ ↦ ⟨c • v, ⟨?_, hcv⟩, smul_ne_zero hc0 hv⟩,
    fun ⟨u, ⟨huP, huU⟩, hu0⟩ ↦ ?_⟩
  · rw [SetLike.mem_coe, Submodule.restrictScalars_mem, submodule_mk]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v)
  · rw [SetLike.mem_coe, Submodule.restrictScalars_mem, submodule_mk,
      Submodule.mem_span_singleton] at huP
    obtain ⟨c, rfl⟩ := huP
    exact ⟨c, fun hc ↦ hu0 (hc ▸ zero_smul E v), huU⟩

/-- Equivariance of `linearSet` under projective equivalences induced by $E$-linear isomorphisms. -/
theorem linearSet_map_linearEquiv (e : V ≃ₗ[E] W) (U : Submodule F V) :
    mapEquiv e '' linearSet E U = linearSet E (U.map (e.restrictScalars F).toLinearMap) := by
  ext Q; constructor
  · rintro ⟨P, ⟨u, huU, hu0, rfl⟩, rfl⟩
    exact ⟨e u, Submodule.mem_map_of_mem huU, map_zero e ▸ e.injective.ne hu0,
      (mapEquiv_mk e u hu0).symm⟩
  · rintro ⟨w, hw, hw0, rfl⟩
    obtain ⟨u, huU, rfl⟩ := Submodule.mem_map.mp hw
    have hu0 : u ≠ 0 := fun h ↦ hw0 (h ▸ map_zero (e.restrictScalars F).toLinearMap)
    exact ⟨mk E u hu0, ⟨u, huU, hu0, rfl⟩, mapEquiv_mk e u hu0⟩

/-- Intersecting a linear set `linearSet E U` with a projective subspace `S` yields the linear set
of `(S.submodule.restrictScalars F) ⊓ U`. -/
theorem linearSet_inter_subspace (S : Subspace E V) (U : Submodule F V) :
    (S : Set (ℙ E V)) ∩ linearSet E U = linearSet E ((S.submodule.restrictScalars F) ⊓ U) := by
  ext P
  refine ⟨fun ⟨hPS, u, huU, hu0, hP⟩ ↦
      ⟨u, ⟨(Subspace.mem_submodule_iff S hu0).mpr (hP ▸ hPS), huU⟩, hu0, hP⟩,
    fun ⟨u, ⟨huS, huU⟩, hu0, hP⟩ ↦
      ⟨hP ▸ (Subspace.mem_submodule_iff S hu0).mp huS, u, huU, hu0, hP⟩⟩

end LinearSet

/-! ### 2. Point Weight and Subfield Linearity -/

/-- The weight $w_{L_U}(P) = \dim_F((P.\mathrm{submodule}|_F) \cap U)$ of a projective point
$P \in \mathbb{P}_E(V)$ with respect to an $F$-submodule $U \le V$. -/
@[expose]
noncomputable def linearSetWeight (E : Type*) [Field E] {F V : Type*} [Field F] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (U : Submodule F V) (P : ℙ E V) : ℕ :=
  Module.finrank F ↥((P.submodule.restrictScalars F) ⊓ U)

section Weight

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- Definitional unfolding of `Projectivization.linearSetWeight`. -/
theorem linearSetWeight_def (U : Submodule F V) (P : ℙ E V) :
    linearSetWeight E U P = Module.finrank F ↥((P.submodule.restrictScalars F) ⊓ U) := rfl

/-- Evaluation of `linearSetWeight` at `mk E v hv`. -/
theorem linearSetWeight_mk (U : Submodule F V) {v : V} (hv : v ≠ 0) :
    linearSetWeight E U (mk E v hv) =
      Module.finrank F ↥(((E ∙ v).restrictScalars F) ⊓ U) := by
  rw [linearSetWeight_def, submodule_mk]

private noncomputable def fieldEquivSpanSingleton {v : V} (hv : v ≠ 0) :
    E ≃ₗ[E] (E ∙ v) :=
  LinearEquiv.ofBijective
    ((LinearMap.toSpanSingleton E V v).codRestrict (E ∙ v) fun c ↦
      Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
    ⟨fun x y hxy ↦ by
        have hval : x • v = y • v := congrArg Subtype.val hxy
        have h0 : (x - y) • v = 0 := by rw [sub_smul, hval, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv),
      fun ⟨w, hw⟩ ↦ by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
        exact ⟨c, rfl⟩⟩

private lemma finrank_restrictScalars_submodule (P : ℙ E V) :
    Module.finrank F ↥(P.submodule.restrictScalars F) = Module.finrank F E := by
  induction P using ind with | h v hv =>
  rw [submodule_mk]
  exact ((fieldEquivSpanSingleton (E := E) hv).restrictScalars F).finrank_eq.symm

/-- When $[E : F]$ is finite, the weight of every point is bounded above by $[E : F]$. -/
theorem linearSetWeight_le_finrank_field [FiniteDimensional F E]
    (U : Submodule F V) (P : ℙ E V) :
    linearSetWeight E U P ≤ Module.finrank F E := by
  rw [linearSetWeight_def, ← finrank_restrictScalars_submodule (F := F) P]
  have _ : Module.Finite F ↥(P.submodule.restrictScalars F) := by
    induction P using ind with | h v hv =>
    rw [submodule_mk]
    exact Module.Finite.equiv ((fieldEquivSpanSingleton (E := E) hv).restrictScalars F)
  exact Submodule.finrank_mono (inf_le_left : (P.submodule.restrictScalars F) ⊓ U ≤ _)

/-- When `U` is finite-dimensional over `F`, the weight of every point is bounded above by
`Module.finrank F U`. -/
theorem linearSetWeight_le_finrank_submodule (U : Submodule F V) [Module.Finite F U] (P : ℙ E V) :
    linearSetWeight E U P ≤ Module.finrank F U := by
  rw [linearSetWeight_def]
  exact Submodule.finrank_mono (inf_le_right : (P.submodule.restrictScalars F) ⊓ U ≤ U)

private lemma moduleFinite_inf_submodule (U : Submodule F V) [Module.Finite F U] (P : ℙ E V) :
    Module.Finite F ↥((P.submodule.restrictScalars F) ⊓ U) :=
  Module.Finite.of_injective (Submodule.inclusion inf_le_right)
    (Submodule.inclusion_injective inf_le_right)

/-- When `U` is finite-dimensional over `F`, a point has positive weight iff it lies in
`linearSet E U`. -/
theorem linearSetWeight_pos_iff_mem_linearSet (U : Submodule F V) [Module.Finite F U] (P : ℙ E V) :
    0 < linearSetWeight E U P ↔ P ∈ linearSet E U := by
  have _ := moduleFinite_inf_submodule U P
  rw [linearSetWeight_def, mem_linearSet_iff_inf_ne_bot, Module.finrank_pos_iff,
    Submodule.nontrivial_iff_ne_bot]

/-- When `U` is finite-dimensional over `F`, a point has weight `0` iff it does not lie in
`linearSet E U`. -/
theorem linearSetWeight_eq_zero_iff_notMem (U : Submodule F V) [Module.Finite F U] (P : ℙ E V) :
    linearSetWeight E U P = 0 ↔ P ∉ linearSet E U := by
  rw [← linearSetWeight_pos_iff_mem_linearSet U P]; omega

/-- Monotonicity of `linearSetWeight` in the $F$-submodule `U` (assuming finite-dimensionality of
the larger submodule). -/
theorem linearSetWeight_mono {U₁ U₂ : Submodule F V} [Module.Finite F U₂]
    (h : U₁ ≤ U₂) (P : ℙ E V) :
    linearSetWeight E U₁ P ≤ linearSetWeight E U₂ P := by
  have _ := moduleFinite_inf_submodule U₂ P
  exact Submodule.finrank_mono (inf_le_inf_left _ h)

/-- Invariance of `linearSetWeight` under an $E$-linear isomorphism `e : V ≃ₗ[E] W`. -/
theorem linearSetWeight_map_linearEquiv (e : V ≃ₗ[E] W) (U : Submodule F V) (P : ℙ E V) :
    linearSetWeight E (U.map (e.restrictScalars F).toLinearMap) (mapEquiv e P) =
      linearSetWeight E U P := by
  rw [linearSetWeight_def, linearSetWeight_def]
  have hsub : ((mapEquiv e P).submodule.restrictScalars F) ⊓
      U.map (e.restrictScalars F).toLinearMap =
      ((P.submodule.restrictScalars F) ⊓ U).map (e.restrictScalars F).toLinearMap := by
    rw [mapEquiv_apply, Projectivization.submodule_map]; ext w
    simp only [Submodule.mem_inf, Submodule.restrictScalars_mem, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap, LinearEquiv.restrictScalars_apply]
    exact ⟨fun ⟨⟨v₁, hv₁, hfv₁⟩, ⟨v₂, hv₂, hfv₂⟩⟩ ↦
        ⟨v₁, ⟨hv₁, e.injective (hfv₁.trans hfv₂.symm) ▸ hv₂⟩, hfv₁⟩,
      fun ⟨v, ⟨hv₁, hv₂⟩, hfv⟩ ↦ ⟨⟨v, hv₁, hfv⟩, ⟨v, hv₂, hfv⟩⟩⟩
  rw [hsub]
  exact LinearEquiv.finrank_map_eq (e.restrictScalars F) ((P.submodule.restrictScalars F) ⊓ U)

/-- For a point `P` in a projective subspace `S`, its weight with respect to `U` agrees with its
weight with respect to `(S.submodule.restrictScalars F) ⊓ U`. -/
theorem linearSetWeight_inter_subspace (S : Subspace E V) (U : Submodule F V)
    {P : ℙ E V} (hPS : P ∈ S) :
    linearSetWeight E ((S.submodule.restrictScalars F) ⊓ U) P = linearSetWeight E U P := by
  rw [linearSetWeight_def, linearSetWeight_def]
  have hle : P.submodule.restrictScalars F ≤ S.submodule.restrictScalars F := fun _ hv ↦
    ((Submodule.mem_projectivization_iff_submodule_le S.submodule P).mp
      (by rwa [Subspace.submodule.symm_apply_apply])) hv
  rw [← inf_assoc, inf_eq_left.mpr hle]

end Weight

section SubfieldLinearityBasic

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V]

/-- An $F$-submodule $U \le V$ is $K$-linear for an intermediate field $K$ of $E / F$ if it is
closed under scalar multiplication by elements of $K$. -/
@[expose]
def IsLinearOver (K : IntermediateField F E) (U : Submodule F V) : Prop :=
  ∀ c ∈ K, ∀ u ∈ U, c • u ∈ U

/-- Definitional unfolding of `Projectivization.IsLinearOver`. -/
theorem isLinearOver_def (K : IntermediateField F E) (U : Submodule F V) :
    IsLinearOver K U = (∀ c ∈ K, ∀ u ∈ U, c • u ∈ U) := rfl

/-- Characterization of `Projectivization.IsLinearOver`. -/
@[simp, grind =]
theorem isLinearOver_iff {K : IntermediateField F E} {U : Submodule F V} :
    IsLinearOver K U ↔ ∀ c ∈ K, ∀ u ∈ U, c • u ∈ U := Iff.rfl

/-- Promotion of an $F$-submodule $U \le V$ satisfying `IsLinearOver K U` to a $K$-submodule of
$V$. -/
@[expose]
def toSubmoduleOfIsLinearOver {K : IntermediateField F E} {U : Submodule F V}
    (hU : IsLinearOver K U) : Submodule K V where
  carrier := U
  add_mem' := U.add_mem'
  zero_mem' := U.zero_mem'
  smul_mem' c u hu := hU c.val c.property u hu

/-- Membership in `toSubmoduleOfIsLinearOver hU` coincides with membership in `U`. -/
@[simp, grind =]
theorem mem_toSubmoduleOfIsLinearOver {K : IntermediateField F E} {U : Submodule F V}
    (hU : IsLinearOver K U) {v : V} :
    v ∈ toSubmoduleOfIsLinearOver hU ↔ v ∈ U := Iff.rfl

end SubfieldLinearityBasic

section SubfieldLinearityTower

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- Every $F$-submodule is linear over the base field `⊥ : IntermediateField F E`. -/
theorem isLinearOver_bot (U : Submodule F V) :
    IsLinearOver (⊥ : IntermediateField F E) U := fun c hc u hu ↦ by
  obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hc; rw [algebraMap_smul]; exact U.smul_mem a hu

/-- Restricting scalars of `toSubmoduleOfIsLinearOver hU` back to $F$ recovers `U`. -/
@[simp, grind =]
theorem restrictScalars_toSubmoduleOfIsLinearOver {K : IntermediateField F E} {U : Submodule F V}
    (hU : IsLinearOver K U) :
    (toSubmoduleOfIsLinearOver hU).restrictScalars F = U := rfl

/-- If $U$ is $K$-linear and finite-dimensional over $F$, then $[K : F] \mid \dim_F U$. -/
theorem finrank_dvd_finrank_of_isLinearOver {K : IntermediateField F E} {U : Submodule F V}
    (hU : IsLinearOver K U) [Module.Finite F U] :
    Module.finrank F K ∣ Module.finrank F U := by
  let W : Submodule K V := toSubmoduleOfIsLinearOver hU
  let _ : Module F W := inferInstanceAs (Module F ↥(W.restrictScalars F))
  have _ : IsScalarTower F K W := ⟨fun a c w ↦ Subtype.ext (smul_assoc a c (w : V))⟩
  have _ : Module.Finite F W := inferInstanceAs (Module.Finite F U)
  have _ : Module.Finite K W := Module.Finite.of_restrictScalars_finite F K W
  exact ⟨Module.finrank K W, (Module.finrank_mul_finrank F K W).symm⟩

/-- If $U$ is $K$-linear, then for every projective point $P \in \mathbb{P}_E(V)$, the intersection
`(P.submodule.restrictScalars F) ⊓ U` is also $K$-linear. -/
theorem isLinearOver_inf_submodule {K : IntermediateField F E} {U : Submodule F V}
    (hU : IsLinearOver K U) (P : ℙ E V) :
    IsLinearOver K ((P.submodule.restrictScalars F) ⊓ U) :=
  fun c hc u hu ↦ ⟨P.submodule.smul_mem c hu.1, hU c hc u hu.2⟩

/-- If $U$ is $K$-linear and finite-dimensional over $F$, then $[K : F]$ divides the weight
`linearSetWeight E U P` of every point $P \in \mathbb{P}_E(V)$. -/
theorem finrank_dvd_linearSetWeight_of_isLinearOver {K : IntermediateField F E} {U : Submodule F V}
    (hU : IsLinearOver K U) [Module.Finite F U] (P : ℙ E V) :
    Module.finrank F K ∣ linearSetWeight E U P := by
  have _ := moduleFinite_inf_submodule U P
  exact finrank_dvd_finrank_of_isLinearOver (isLinearOver_inf_submodule hU P)

/-- The $K$-span of an $F$-submodule $U \le V$, viewed back as an $F$-submodule of $V$. -/
@[expose]
def spanIntermediateField (K : IntermediateField F E) (U : Submodule F V) : Submodule F V :=
  (Submodule.span K (U : Set V)).restrictScalars F

/-- Definitional unfolding of `Projectivization.spanIntermediateField`. -/
theorem spanIntermediateField_def (K : IntermediateField F E) (U : Submodule F V) :
    spanIntermediateField K U = (Submodule.span K (U : Set V)).restrictScalars F := rfl

/-- Every $F$-submodule is contained in its $K$-span `spanIntermediateField K U`. -/
theorem le_spanIntermediateField (K : IntermediateField F E) (U : Submodule F V) :
    U ≤ spanIntermediateField K U :=
  fun _ hu ↦ Submodule.subset_span hu

/-- `spanIntermediateField K U` is always $K$-linear. -/
theorem isLinearOver_spanIntermediateField (K : IntermediateField F E) (U : Submodule F V) :
    IsLinearOver K (spanIntermediateField K U) := by
  intro c hc u hu
  exact (Submodule.span K (U : Set V)).smul_mem ⟨c, hc⟩ hu

/-- `spanIntermediateField K U = U` if and only if `U` is already $K$-linear. -/
@[simp]
theorem spanIntermediateField_eq_self_iff {K : IntermediateField F E} {U : Submodule F V} :
    spanIntermediateField K U = U ↔ IsLinearOver K U := by
  refine ⟨fun h ↦ h ▸ isLinearOver_spanIntermediateField K U, fun h ↦ ?_⟩
  refine le_antisymm ?_ (le_spanIntermediateField K U)
  intro v hv
  have hle : Submodule.span K (U : Set V) ≤ toSubmoduleOfIsLinearOver h :=
    Submodule.span_le.mpr (fun _ hu ↦ hu)
  exact hle hv

end SubfieldLinearityTower

/-! ### 3. Subgeometries and Maximum Field of Linearity -/

/-- An $F$-submodule $U \le V$ defines an $F$-order subgeometry of $\mathbb{P}_E(V)$ if
$\dim_F U = \dim_E V$ and $\langle L_U \rangle = \mathbb{P}_E(V)$. -/
@[expose]
def IsSubgeometry (E : Type*) [Field E] {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module E V]
    (U : Submodule F V) : Prop :=
  Module.finrank F U = Module.finrank E V ∧ Subspace.span (linearSet E U) = ⊤

section SubgeometryBasic

variable {F E V : Type*} [Field F] [Field E]
  [AddCommGroup V] [Module F V] [Module E V]

/-- Definitional unfolding of `Projectivization.IsSubgeometry`. -/
theorem isSubgeometry_def (U : Submodule F V) :
    IsSubgeometry E U =
      (Module.finrank F U = Module.finrank E V ∧ Subspace.span (linearSet E U) = ⊤) := rfl

/-- Characterization of `Projectivization.IsSubgeometry`. -/
@[simp, grind =]
theorem isSubgeometry_iff {U : Submodule F V} :
    IsSubgeometry E U ↔
      Module.finrank F U = Module.finrank E V ∧ Subspace.span (linearSet E U) = ⊤ := Iff.rfl

end SubgeometryBasic

/-- A subset $L \subseteq \mathbb{P}_E(V)$ is a $K$-linear set (for
$K \in \mathrm{IntermediateField}\;F\;E$) if $L = L_{W|_F}$ for some $K$-submodule $W \le V$. -/
@[expose]
def IsIntermediateFieldLinearSet {F E V : Type*} [Field F] [Field E] [Algebra F E]
    [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (K : IntermediateField F E) (L : Set (ℙ E V)) : Prop :=
  ∃ W : Submodule K V, linearSet E (W.restrictScalars F) = L

/-- An intermediate field $K$ of $E / F$ is the maximum field of linearity of
$L \subseteq \mathbb{P}_E(V)$ if $L$ is $K$-linear and every intermediate field $K'$ over which
$L$ is linear satisfies $[K' : F] \le [K : F]$. -/
@[expose]
def IsMaxFieldOfLinearity (F E : Type*) [Field F] [Field E] [Algebra F E]
    {V : Type*} [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
    (L : Set (ℙ E V)) (K : IntermediateField F E) : Prop :=
  IsIntermediateFieldLinearSet K L ∧
    ∀ K' : IntermediateField F E, IsIntermediateFieldLinearSet K' L →
      Module.finrank F K' ≤ Module.finrank F K

section SubgeometryAndMaxField

variable {F E V W : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]
  [AddCommGroup W] [Module F W] [Module E W] [IsScalarTower F E W]

/-- Definitional unfolding of `Projectivization.IsIntermediateFieldLinearSet`. -/
theorem isIntermediateFieldLinearSet_def (K : IntermediateField F E) (L : Set (ℙ E V)) :
    IsIntermediateFieldLinearSet K L =
      ∃ W : Submodule K V, linearSet E (W.restrictScalars F) = L := rfl

/-- Characterization of `Projectivization.IsIntermediateFieldLinearSet`. -/
@[grind =]
theorem isIntermediateFieldLinearSet_iff {K : IntermediateField F E} {L : Set (ℙ E V)} :
    IsIntermediateFieldLinearSet K L ↔
      ∃ W : Submodule K V, linearSet E (W.restrictScalars F) = L := Iff.rfl

/-- Equivalence between `IsIntermediateFieldLinearSet K L` and admitting a $K$-linear $F$-submodule
$U \le V$ with `linearSet E U = L`. -/
theorem isIntermediateFieldLinearSet_iff_exists_isLinearOver
    {K : IntermediateField F E} {L : Set (ℙ E V)} :
    IsIntermediateFieldLinearSet K L ↔
      ∃ U : Submodule F V, IsLinearOver K U ∧ linearSet E U = L := by
  refine ⟨?_, ?_⟩
  · rintro ⟨W, rfl⟩
    refine ⟨W.restrictScalars F, ?_, rfl⟩
    intro c hc u hu
    exact W.smul_mem ⟨c, hc⟩ hu
  · rintro ⟨U, hU, rfl⟩
    exact ⟨toSubmoduleOfIsLinearOver hU, rfl⟩

/-- Equivariance of `IsIntermediateFieldLinearSet` under `Projectivization.mapEquiv e`. -/
theorem isIntermediateFieldLinearSet_mapEquiv_iff (e : V ≃ₗ[E] W)
    {K : IntermediateField F E} {L : Set (ℙ E V)} :
    IsIntermediateFieldLinearSet K (mapEquiv e '' L) ↔ IsIntermediateFieldLinearSet K L := by
  refine ⟨?_, ?_⟩
  · rintro ⟨M, hM⟩
    refine ⟨M.map (e.symm.restrictScalars K).toLinearMap, ?_⟩
    have hmap : (M.map (e.symm.restrictScalars K).toLinearMap).restrictScalars F =
        (M.restrictScalars F).map (e.symm.restrictScalars F).toLinearMap := by
      ext v; simp
    rw [hmap, ← linearSet_map_linearEquiv e.symm, hM, ← mapEquiv_symm, Set.image_image]
    simp only [Equiv.symm_apply_apply, Set.image_id']
  · rintro ⟨M, rfl⟩
    refine ⟨M.map (e.restrictScalars K).toLinearMap, ?_⟩
    have hmap : (M.map (e.restrictScalars K).toLinearMap).restrictScalars F =
        (M.restrictScalars F).map (e.restrictScalars F).toLinearMap := by
      ext v; simp
    rw [hmap, linearSet_map_linearEquiv]

/-- Definitional unfolding of `Projectivization.IsMaxFieldOfLinearity`. -/
theorem isMaxFieldOfLinearity_def (L : Set (ℙ E V)) (K : IntermediateField F E) :
    IsMaxFieldOfLinearity F E L K =
      (IsIntermediateFieldLinearSet K L ∧
        ∀ K' : IntermediateField F E, IsIntermediateFieldLinearSet K' L →
          Module.finrank F K' ≤ Module.finrank F K) := rfl

/-- Characterization of `Projectivization.IsMaxFieldOfLinearity`. -/
@[grind =]
theorem isMaxFieldOfLinearity_iff {L : Set (ℙ E V)} {K : IntermediateField F E} :
    IsMaxFieldOfLinearity F E L K ↔
      IsIntermediateFieldLinearSet K L ∧
        ∀ K' : IntermediateField F E, IsIntermediateFieldLinearSet K' L →
          Module.finrank F K' ≤ Module.finrank F K := Iff.rfl

/-- Invariance of `IsMaxFieldOfLinearity` under `Projectivization.mapEquiv e`. -/
theorem isMaxFieldOfLinearity_mapEquiv_iff (e : V ≃ₗ[E] W)
    {L : Set (ℙ E V)} {K : IntermediateField F E} :
    IsMaxFieldOfLinearity F E (mapEquiv e '' L) K ↔ IsMaxFieldOfLinearity F E L K := by
  simp only [isMaxFieldOfLinearity_iff, isIntermediateFieldLinearSet_mapEquiv_iff]

/-- Over a finite field $E / F$, the maximum field of linearity of $L$ is the base field `⊥` iff
$L$ is $F$-linear and no intermediate field strictly larger than `⊥` makes $L$ linear. -/
theorem isMaxFieldOfLinearity_bot_iff [Finite E] {L : Set (ℙ E V)} :
    IsMaxFieldOfLinearity F E L ⊥ ↔
      IsIntermediateFieldLinearSet (⊥ : IntermediateField F E) L ∧
        ∀ K' : IntermediateField F E, K' ≠ ⊥ → ¬ IsIntermediateFieldLinearSet K' L := by
  rw [isMaxFieldOfLinearity_iff]
  refine ⟨fun ⟨hbot, hmax⟩ ↦ ⟨hbot, fun K' hne hK' ↦ ?_⟩,
    fun ⟨hbot, hno⟩ ↦ ⟨hbot, fun K' hK' ↦ ?_⟩⟩
  · have hle : Module.finrank F K' ≤ 1 := by
      simpa only [IntermediateField.finrank_bot] using hmax K' hK'
    have hpos : 0 < Module.finrank F K' := Module.finrank_pos
    have heq : Module.finrank F K' = Module.finrank F (⊥ : IntermediateField F E) := by
      rw [IntermediateField.finrank_bot]; omega
    exact hne ((IntermediateField.eq_iff_finrank_eq K' ⊥).mpr heq)
  · by_cases hK'bot : K' = ⊥
    · subst hK'bot; exact le_rfl
    · exact (hno K' hK'bot hK').elim

end SubgeometryAndMaxField

/-! ### 4. Finite-Field Counting, Properness, and Non-Tangent Line Bounds -/

section FiniteCounting

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

private lemma geom_sum_mul_sub_one_eq {q : ℕ} (hq : 1 < q) (n : ℕ) :
    (q - 1) * ∑ i ∈ Finset.range n, q ^ i = q ^ n - 1 := by
  zify [hq.le, Nat.one_le_pow n q (by omega)]
  rw [mul_comm, geom_sum_mul]

/-- Finite-field partition of $U \setminus \{0\}$ by fibers over `linearSet E U`:
$\sum_{P \in L_U} (|F|^{w_U(P)} - 1) = |F|^{\dim_F U} - 1$. -/
theorem sum_pow_linearSetWeight_sub_one [Finite V]
    (U : Submodule F V) [Fintype (linearSet E U)] :
    ∑ P ∈ (linearSet E U).toFinset, (Nat.card F ^ linearSetWeight E U P - 1) =
      Nat.card F ^ Module.finrank F U - 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype U := Fintype.ofFinite U
  have hUcard : Fintype.card {u : U // u ≠ 0} = Nat.card F ^ Module.finrank F U - 1 := by
    rw [Fintype.card_subtype_compl, show Fintype.card {u : U // u = 0} = 1 from Fintype.card_unique,
      ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := U)]
  let f : {u : U // u ≠ 0} → ℙ E V := fun u ↦ mk E u.val.val (fun h ↦ u.property (Subtype.ext h))
  have hf_mem : ∀ u : {u : U // u ≠ 0}, f u ∈ (linearSet E U).toFinset := fun u ↦
    Set.mem_toFinset.mpr ⟨u.val.val, u.val.property, fun h ↦ u.property (Subtype.ext h), rfl⟩
  rw [← hUcard, ← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f)
    (t := (linearSet E U).toFinset) (fun u _ ↦ hf_mem u)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  let W : Submodule F V := (P.submodule.restrictScalars F) ⊓ U
  let _ : Fintype W := Fintype.ofFinite W
  have heq : {u : {u : U // u ≠ 0} // f u = P} ≃ {w : W // w ≠ 0} :=
    { toFun := fun ⟨⟨⟨v, hvU⟩, hv0⟩, hfv⟩ ↦
        have hv0' : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
        ⟨⟨v, ⟨by rw [SetLike.mem_coe, Submodule.restrictScalars_mem, ← hfv, submodule_mk]
                 exact Submodule.mem_span_singleton_self v, hvU⟩⟩,
          fun h ↦ hv0' (congrArg Subtype.val h)⟩
      invFun := fun ⟨⟨v, hvP, hvU⟩, hv0⟩ ↦
        have hv0' : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
        ⟨⟨⟨v, hvU⟩, fun h ↦ hv0' (congrArg Subtype.val h)⟩, by
          change mk E v hv0' = P
          induction P using ind with | h p hp =>
          rw [SetLike.mem_coe, Submodule.restrictScalars_mem, submodule_mk] at hvP
          exact (mk_eq_mk_iff_mem_span hv0' hp).mpr hvP⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ rfl }
  have hfib : (Finset.filter (fun x : {u : U // u ≠ 0} ↦ f x = P) Finset.univ).card =
      Fintype.card {w : W // w ≠ 0} :=
    (Fintype.card_coe _).symm.trans (Fintype.card_congr
      ((Equiv.subtypeEquivRight fun _ ↦ by simp).trans heq))
  rw [hfib, Fintype.card_subtype_compl,
    show Fintype.card {w : W // w = 0} = 1 from Fintype.card_unique,
    ← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F) (V := W),
    linearSetWeight_def]

/-- Fraction-free cardinality upper bound for a finite linear set:
`(Nat.card F - 1) * (linearSet E U).ncard ≤ Nat.card F ^ Module.finrank F U - 1`. -/
theorem mul_ncard_linearSet_le [Finite F] [Finite V] (U : Submodule F V) :
    (Nat.card F - 1) * (linearSet E U).ncard ≤ Nat.card F ^ Module.finrank F U - 1 := by
  classical
  let _ : Fintype (linearSet E U) := Fintype.ofFinite (linearSet E U)
  rw [← sum_pow_linearSetWeight_sub_one (E := E) U, Set.ncard_eq_toFinset_card' (linearSet E U),
    mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun P hP ↦ Nat.sub_le_sub_right ?_ 1
  have hpos : 1 ≤ linearSetWeight E U P :=
    (linearSetWeight_pos_iff_mem_linearSet U P).mpr (Set.mem_toFinset.mp hP)
  simpa only [pow_one] using Nat.pow_le_pow_right (Nat.one_le_of_lt Finite.one_lt_card) hpos

/-- Standard geometric-sum upper bound on the size of a finite linear set:
`(linearSet E U).ncard ≤ ∑ i ∈ Finset.range (Module.finrank F U), Nat.card F ^ i`. -/
theorem ncard_linearSet_le_sum_pow [Finite F] [Finite V] (U : Submodule F V) :
    (linearSet E U).ncard ≤ ∑ i ∈ Finset.range (Module.finrank F U), Nat.card F ^ i := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  exact Nat.le_of_mul_le_mul_left
    ((mul_ncard_linearSet_le U).trans_eq (geom_sum_mul_sub_one_eq hq _).symm)
    (Nat.sub_pos_of_lt hq)

/-- **Properness characterization of linear sets** (Grassmann's identity): over finite fields
`E / F` with `1 ≤ Module.finrank E V`, a linear set `linearSet E U` is a proper subset of `ℙ E V`
if and only if `Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E`. -/
theorem linearSet_ne_univ_iff_finrank_le [Finite E] [FiniteDimensional E V]
    (hV : 1 ≤ Module.finrank E V) (U : Submodule F V) :
    linearSet E U ≠ Set.univ ↔
      Module.finrank F U ≤ (Module.finrank E V - 1) * Module.finrank F E := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  have _ : FiniteDimensional F E := Module.Finite.of_finite
  have _ : FiniteDimensional F V := Module.Finite.trans E V
  have hdimV : Module.finrank F V = Module.finrank E V * Module.finrank F E := by
    rw [mul_comm, Module.finrank_mul_finrank F E V]
  refine ⟨fun hne ↦ ?_, fun hle huniv ↦ ?_⟩
  · obtain ⟨P, hP⟩ : ∃ P : ℙ E V, P ∉ linearSet E U := by
      by_contra hall; push Not at hall; exact hne (Set.eq_univ_iff_forall.mpr hall)
    have hinf : (P.submodule.restrictScalars F) ⊓ U = ⊥ :=
      not_ne_iff.mp ((mem_linearSet_iff_inf_ne_bot).not.mp hP)
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq (P.submodule.restrictScalars F) U
    rw [hinf, finrank_bot, add_zero, finrank_restrictScalars_submodule (F := F) P] at hgrass
    have hsup : Module.finrank F ↥((P.submodule.restrictScalars F) ⊔ U) ≤
        Module.finrank E V * Module.finrank F E := hdimV ▸ Submodule.finrank_le _
    have hmul : (Module.finrank E V - 1) * Module.finrank F E + Module.finrank F E =
        Module.finrank E V * Module.finrank F E := by rw [← Nat.add_one_mul, Nat.sub_add_cancel hV]
    omega
  · have _ : Finite V := Module.finite_of_finite E
    have hcard_L : ∑ i ∈ Finset.range (Module.finrank E V), Nat.card E ^ i ≤
        ∑ i ∈ Finset.range (Module.finrank F U), Nat.card F ^ i := by
      simpa [huniv, Set.ncard_univ, Projectivization.card_of_finrank E V rfl] using
        ncard_linearSet_le_sum_pow (E := E) U
    have hq : 1 < Nat.card F := Finite.one_lt_card
    have hLHS_mul := geom_sum_mul_sub_one_eq hq (Module.finrank F U)
    have hLHS_lt : ∑ i ∈ Finset.range (Module.finrank F U), Nat.card F ^ i <
        Nat.card F ^ Module.finrank F U := by
      have h1 : 1 * ∑ i ∈ Finset.range (Module.finrank F U), Nat.card F ^ i ≤
          (Nat.card F - 1) * ∑ i ∈ Finset.range (Module.finrank F U), Nat.card F ^ i :=
        Nat.mul_le_mul_right _ (by omega)
      have hpos : 0 < Nat.card F ^ Module.finrank F U := pow_pos (by omega) _
      omega
    have hpow_le : Nat.card F ^ Module.finrank F U ≤ Nat.card E ^ (Module.finrank E V - 1) := by
      rw [Module.natCard_eq_pow_finrank (K := F) (V := E), ← pow_mul, mul_comm]
      exact Nat.pow_le_pow_right (by omega) hle
    have hterm_le : Nat.card E ^ (Module.finrank E V - 1) ≤
        ∑ i ∈ Finset.range (Module.finrank E V), Nat.card E ^ i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.sub_lt hV zero_lt_one))
    exact not_lt_of_ge hcard_L (lt_of_lt_of_le (lt_of_lt_of_le hLHS_lt hpow_le) hterm_le)

/-- **Non-tangent line bound**: if a projective subspace `L` contains two distinct points `p ≠ q`
both lying in `linearSet E U`, then `((L : Set (ℙ E V)) ∩ linearSet E U \ {p})` contains at least
`Nat.card F` points (corresponding to the $F$-subline spanned by representatives of `p` and `q`). -/
theorem natCard_le_ncard_sdiff_singleton_of_two_mem_linearSet [Finite V]
    {U : Submodule F V} {L : Subspace E V} {p q : ℙ E V}
    (hpL : p ∈ L) (hqL : q ∈ L) (hpU : p ∈ linearSet E U) (hqU : q ∈ linearSet E U)
    (hpq : p ≠ q) :
    Nat.card F ≤ (((L : Set (ℙ E V)) ∩ linearSet E U) \ {p}).ncard := by
  obtain ⟨u, huU, hu0, rfl⟩ := hpU
  obtain ⟨v, hvU, hv0, rfl⟩ := hqU
  let φ : F → ℙ E V := fun a ↦
    mk E (v + a • u) fun h0 ↦ hpq ((mk_eq_mk_iff_mem_span hv0 hu0).mpr <| by
      rw [show v = algebraMap F E (-a) • u by rw [algebraMap_smul, neg_smul]
                                              exact eq_neg_of_add_eq_zero_left h0]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)).symm
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ _).mp hab
    have hE_ind : LinearIndependent E ![u, v] := by
      have h1 : LinearIndependent E ![(mk E u hu0).rep, (mk E v hv0).rep] :=
        linearIndependent_pair_iff_ne.mpr hpq
      obtain ⟨cu, hcu⟩ := exists_smul_eq_mk_rep E u hu0
      obtain ⟨cv, hcv⟩ := exists_smul_eq_mk_rep E v hv0
      rw [Fintype.linearIndependent_iff] at h1 ⊢
      intro g hg i
      have hsum : g 0 • u + g 1 • v = 0 := by simpa [Fin.sum_univ_two] using hg
      have hsum' : (g 0 * (cu : E)⁻¹) • (mk E u hu0).rep +
          (g 1 * (cv : E)⁻¹) • (mk E v hv0).rep = 0 := by
        rw [← hcu, ← hcv, Units.smul_def, Units.smul_def, smul_smul, smul_smul, mul_assoc,
          inv_mul_cancel₀ cu.ne_zero, mul_one, mul_assoc, inv_mul_cancel₀ cv.ne_zero, mul_one, hsum]
      have hcoeff := h1 ![g 0 * (cu : E)⁻¹, g 1 * (cv : E)⁻¹]
        (by simpa [Fin.sum_univ_two] using hsum')
      fin_cases i
      · simpa [cu.ne_zero] using hcoeff 0
      · simpa [cv.ne_zero] using hcoeff 1
    have hrel : (algebraMap F E a - c * algebraMap F E b) • u + (1 - c) • v = 0 := by
      have hc' : c • v + (c * algebraMap F E b) • u = v + algebraMap F E a • u := by
        simpa only [smul_add, algebraMap_smul, mul_smul] using hc
      calc (algebraMap F E a - c * algebraMap F E b) • u + (1 - c) • v
          = (v + algebraMap F E a • u) - (c • v + (c * algebraMap F E b) • u) := by
            simp only [sub_smul, one_smul]; abel
        _ = 0 := by rw [hc', sub_self]
    have hcoeff := Fintype.linearIndependent_iff.mp hE_ind
      ![algebraMap F E a - c * algebraMap F E b, 1 - c] (by simpa [Fin.sum_univ_two] using hrel)
    have hc1 : c = 1 := (sub_eq_zero.mp (by simpa using hcoeff 1)).symm
    exact (algebraMap F E).injective (sub_eq_zero.mp (by simpa [hc1] using hcoeff 0))
  have hφ_sub : Set.range φ ⊆ ((L : Set (ℙ E V)) ∩ linearSet E U) \ {mk E u hu0} := by
    rintro _ ⟨a, rfl⟩
    refine ⟨⟨?_, ⟨v + a • u, U.add_mem hvU (U.smul_mem a huU), _, rfl⟩⟩, fun heq ↦ ?_⟩
    · rw [SetLike.mem_coe, ← Subspace.mem_submodule_iff L]
      refine L.submodule.add_mem ((Subspace.mem_submodule_iff L hv0).mpr hqL) ?_
      rw [← algebraMap_smul E a u]
      exact L.submodule.smul_mem _ ((Subspace.mem_submodule_iff L hu0).mpr hpL)
    · obtain ⟨c, hc⟩ := (mk_eq_mk_iff' E _ _ _ hu0).mp (Set.mem_singleton_iff.mp heq)
      have hv_eq : v = (c - algebraMap F E a) • u := by
        rw [sub_smul, algebraMap_smul]; exact eq_sub_of_add_eq hc.symm
      exact hpq ((mk_eq_mk_iff_mem_span hv0 hu0).mpr
        (hv_eq ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u))).symm
  calc Nat.card F
      = (Set.range φ).ncard := by
        rw [← Set.image_univ, Set.ncard_image_of_injective _ hφ_inj, Set.ncard_univ]
    _ ≤ (((L : Set (ℙ E V)) ∩ linearSet E U) \ {mk E u hu0}).ncard :=
        Set.ncard_le_ncard hφ_sub (Set.toFinite _)

end FiniteCounting

/-! ### 5. Affine Direction Sets and Origin-Line Intersections -/

/-- The set of affine directions in $\mathbb{P}_E(V)$ determined by a subset $S \subseteq V$:
the projective points $[u - v]$ for distinct $u, v \in S$. -/
@[expose]
def affineDirectionSet (E : Type*) [Field E] {V : Type*} [AddCommGroup V] [Module E V]
    (S : Set V) : Set (ℙ E V) :=
  {P | ∃ u ∈ S, ∃ v ∈ S, ∃ h : u - v ≠ 0, mk E (u - v) h = P}

section AffineDirectionSetNoTower

variable {F E V : Type*} [Field F] [Field E]
  [AddCommGroup V] [Module F V] [Module E V]

/-- Definitional unfolding of `Projectivization.affineDirectionSet`. -/
theorem affineDirectionSet_def (S : Set V) :
    affineDirectionSet E S =
      {P | ∃ u ∈ S, ∃ v ∈ S, ∃ h : u - v ≠ 0, mk E (u - v) h = P} := rfl

/-- Membership criterion for `Projectivization.affineDirectionSet`. -/
@[simp, grind =]
theorem mem_affineDirectionSet_iff {S : Set V} {P : ℙ E V} :
    P ∈ affineDirectionSet E S ↔
      ∃ u ∈ S, ∃ v ∈ S, ∃ h : u - v ≠ 0, mk E (u - v) h = P := Iff.rfl

/-- **Fancsali–Sziklai–Takáts correspondence**: for any $F$-submodule $U \le V$, the set of
affine directions determined by $U$ coincides with the linear set `linearSet E U`. -/
@[simp, grind =]
theorem affineDirectionSet_eq_linearSet (U : Submodule F V) :
    affineDirectionSet E (U : Set V) = linearSet E U := by
  ext P
  refine ⟨fun ⟨u, hu, v, hv, hne, hP⟩ ↦ ⟨u - v, U.sub_mem hu hv, hne, hP⟩,
    fun ⟨u, hu, hu0, hP⟩ ↦ ⟨u, hu, 0, U.zero_mem, by simpa using hu0, by simpa using hP⟩⟩

end AffineDirectionSetNoTower

section AffineDirectionSet

variable {F E V : Type*} [Field F] [Field E] [Algebra F E]
  [AddCommGroup V] [Module F V] [Module E V] [IsScalarTower F E V]

/-- For any point $P \in \mathbb{P}_E(V)$ and finite $F$-submodule $U \le V$, the affine line
through the origin in direction $P$ meets $U$ in `Nat.card F ^ linearSetWeight E U P` points. -/
theorem ncard_submodule_inter_eq_pow_linearSetWeight [Finite F]
    (U : Submodule F V) [Module.Finite F U] (P : ℙ E V) :
    ((P.submodule : Set V) ∩ (U : Set V)).ncard = Nat.card F ^ linearSetWeight E U P := by
  have _ : Module.Finite F ↥((P.submodule.restrictScalars F) ⊓ U) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_right)
      (Submodule.inclusion_injective inf_le_right)
  have _ : Finite ↥((P.submodule.restrictScalars F) ⊓ U) := Module.finite_of_finite F
  have hset : (P.submodule : Set V) ∩ (U : Set V) =
      (((P.submodule.restrictScalars F) ⊓ U : Submodule F V) : Set V) := rfl
  rw [hset, ← Nat.card_coe_set_eq]
  exact Module.natCard_eq_pow_finrank (K := F) (V := ↥((P.submodule.restrictScalars F) ⊓ U))

/-- For any point $P \notin \mathrm{linearSet}\;E\;U$, the origin line `P.submodule` meets $U$
only at `0`. -/
theorem submodule_inter_eq_singleton_zero_of_notMem {U : Submodule F V} {P : ℙ E V}
    (hP : P ∉ linearSet E U) :
    (P.submodule : Set V) ∩ (U : Set V) = {0} := by
  have hinf : (P.submodule.restrictScalars F) ⊓ U = ⊥ :=
    not_ne_iff.mp ((mem_linearSet_iff_inf_ne_bot).not.mp hP)
  ext v
  change v ∈ (P.submodule.restrictScalars F) ⊓ U ↔ v = 0
  rw [hinf, Submodule.mem_bot]

end AffineDirectionSet

/-! ### 6. Directional Affine Lines and Multiplicity Predicates -/

section AffineLineDefs

variable (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- The affine line in `V` passing through `v : V` in the projective direction `P : ℙ F V`,
defined canonically as the coset `{w : V | w - v ∈ P.submodule}`. -/
@[expose]
def affineLine (v : V) (P : ℙ F V) : Set V :=
  {w : V | w - v ∈ P.submodule}

/-- Definitional unfolding of `Projectivization.affineLine`. -/
theorem affineLine_def (v : V) (P : ℙ F V) :
    affineLine F v P = {w : V | w - v ∈ P.submodule} := rfl

/-- Membership characterization for `Projectivization.affineLine`. -/
@[scoped simp]
theorem mem_affineLine_iff {v w : V} {P : ℙ F V} :
    w ∈ affineLine F v P ↔ w - v ∈ P.submodule := Iff.rfl

/-- Parameterization of `affineLine F v (mk F u hu)` as `{v + c • u | c : F}`. -/
theorem mem_affineLine_mk_iff {v w u : V} (hu : u ≠ 0) :
    w ∈ affineLine F v (mk F u hu) ↔ ∃ c : F, v + c • u = w := by
  rw [mem_affineLine_iff, submodule_mk, Submodule.mem_span_singleton]
  refine exists_congr fun c ↦ ?_
  constructor
  · intro hc
    rw [hc, add_sub_cancel]
  · intro hc
    rw [← hc, add_sub_cancel_left]

/-- Every affine line contains its basepoint `v`. -/
theorem self_mem_affineLine (v : V) (P : ℙ F V) : v ∈ affineLine F v P := by
  rw [mem_affineLine_iff, sub_self]
  exact P.submodule.zero_mem

/-- Moving the basepoint along `affineLine F v P` leaves the affine line unchanged. -/
theorem affineLine_eq_of_mem {v v' : V} {P : ℙ F V} (hv' : v' ∈ affineLine F v P) :
    affineLine F v' P = affineLine F v P := by
  ext w
  simp only [mem_affineLine_iff]
  rw [mem_affineLine_iff] at hv'
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hadd := P.submodule.add_mem h hv'
    rwa [sub_add_sub_cancel] at hadd
  · have hsub := P.submodule.sub_mem h hv'
    rwa [sub_sub_sub_cancel_right] at hsub

/-- Distinct parallel affine lines in direction `P` are disjoint. -/
theorem disjoint_affineLine_of_ne {v₁ v₂ : V} {P : ℙ F V}
    (hne : affineLine F v₁ P ≠ affineLine F v₂ P) :
    Disjoint (affineLine F v₁ P) (affineLine F v₂ P) := by
  rw [Set.disjoint_left]
  intro w hw₁ hw₂
  exact hne ((affineLine_eq_of_mem F hw₁).symm.trans (affineLine_eq_of_mem F hw₂))

/-- A direction `P : ℙ F V` is not in `affineDirectionSet F S` iff every affine line in
direction `P` meets `S` in at most one point. -/
theorem ncard_inter_affineLine_le_one_iff_notMem [Finite V] {S : Set V} {P : ℙ F V} :
    (∀ v : V, (S ∩ affineLine F v P).ncard ≤ 1) ↔ P ∉ affineDirectionSet F S := by
  induction P using Projectivization.ind with | h d hd =>
  constructor
  · intro hall hmem
    rcases hmem with ⟨u₁, hu₁, u₂, hu₂, hne, hmk⟩
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff F (u₁ - u₂) d hne hd).mp hmk
    have hcd : (c : F) • d = u₁ - u₂ := by simpa [Units.smul_def] using hc
    have hu₁_mem : u₁ ∈ S ∩ affineLine F u₂ (mk F d hd) := by
      refine ⟨hu₁, ?_⟩
      rw [mem_affineLine_iff, submodule_mk, Submodule.mem_span_singleton]
      exact ⟨(c : F), hcd⟩
    have hu₂_mem : u₂ ∈ S ∩ affineLine F u₂ (mk F d hd) :=
      ⟨hu₂, self_mem_affineLine F u₂ (mk F d hd)⟩
    have hpair : ({u₁, u₂} : Set V) ⊆ S ∩ affineLine F u₂ (mk F d hd) := by
      intro x hx
      rcases hx with rfl | rfl
      · exact hu₁_mem
      · exact hu₂_mem
    have hcard2 : ({u₁, u₂} : Set V).ncard = 2 := Set.ncard_pair (sub_ne_zero.mp hne)
    have hle := (Set.ncard_le_ncard hpair (Set.toFinite _)).trans (hall u₂)
    omega
  · intro hnot v
    rw [Set.ncard_le_one_iff_eq]
    rcases Set.eq_empty_or_nonempty (S ∩ affineLine F v (mk F d hd)) with hemp | ⟨x₀, hx₀⟩
    · exact Or.inl hemp
    · refine Or.inr ⟨x₀, Set.eq_singleton_iff_unique_mem.mpr ⟨hx₀, fun x hx ↦ ?_⟩⟩
      by_contra hne
      apply hnot
      rw [mem_affineDirectionSet_iff]
      have hsub : x - x₀ ∈ (mk F d hd).submodule := by
        have hdiff := (mk F d hd).submodule.sub_mem hx.2 hx₀.2
        rwa [sub_sub_sub_cancel_right] at hdiff
      rw [submodule_mk, Submodule.mem_span_singleton] at hsub
      obtain ⟨c, hc⟩ := hsub
      have hc0 : c ≠ 0 := by
        intro h0
        apply sub_ne_zero.mpr hne
        rw [← hc, h0, zero_smul]
      exact ⟨x, hx.1, x₀, hx₀.1, sub_ne_zero.mpr hne,
        (mk_eq_mk_iff F (x - x₀) d (sub_ne_zero.mpr hne) hd).mpr
          ⟨Units.mk0 c hc0, by simpa [Units.smul_def] using hc⟩⟩

/-- `HasAffineLineMultiplicityDvd F s S` holds when every affine line in a direction
`P ∈ affineDirectionSet F S` intersects `S` in a number of points divisible by `s`. -/
@[expose]
def HasAffineLineMultiplicityDvd (s : ℕ) (S : Set V) : Prop :=
  ∀ P ∈ affineDirectionSet F S, ∀ v : V, s ∣ (S ∩ affineLine F v P).ncard

/-- Definitional unfolding of `Projectivization.HasAffineLineMultiplicityDvd`. -/
theorem hasAffineLineMultiplicityDvd_def (s : ℕ) (S : Set V) :
    HasAffineLineMultiplicityDvd F s S =
      ∀ P ∈ affineDirectionSet F S, ∀ v : V, s ∣ (S ∩ affineLine F v P).ncard := rfl

/-- Membership/quantifier equivalence for `Projectivization.HasAffineLineMultiplicityDvd`. -/
theorem hasAffineLineMultiplicityDvd_iff {s : ℕ} {S : Set V} :
    HasAffineLineMultiplicityDvd F s S ↔
      ∀ P ∈ affineDirectionSet F S, ∀ v : V, s ∣ (S ∩ affineLine F v P).ncard := Iff.rfl

end AffineLineDefs

section AffineLineCount

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Over a finite field `F`, if `S ⊆ V` has cardinality `Nat.card F ^ (Module.finrank F V - 1)`
and `P ∉ affineDirectionSet F S`, then every affine line `affineLine F v P` meets `S` in `1`
point. -/
theorem ncard_inter_affineLine_eq_one_of_notMem {S : Set V}
    (hS : S.ncard = Nat.card F ^ (Module.finrank F V - 1))
    {P : ℙ F V} (hP : P ∉ affineDirectionSet F S) (v : V) :
    (S ∩ affineLine F v P).ncard = 1 := by
  classical
  have hfinV : Finite V := Module.finite_of_finite F
  let instFV : Fintype V := Fintype.ofFinite V
  let π : V →ₗ[F] V ⧸ P.submodule := P.submodule.mkQ
  have hfinQ : Finite (V ⧸ P.submodule) := Module.finite_of_finite F
  let instFQ : Fintype (V ⧸ P.submodule) := Fintype.ofFinite (V ⧸ P.submodule)
  have hdimQ : Module.finrank F (V ⧸ P.submodule) = Module.finrank F V - 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank P.submodule
    rw [P.finrank_submodule] at hadd
    omega
  have hcardQ : Fintype.card (V ⧸ P.submodule) = Nat.card F ^ (Module.finrank F V - 1) := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F), hdimQ]
  let Sfin : Finset V := S.toFinset
  let fib : V ⧸ P.submodule → Finset V := fun q ↦ Sfin.filter (fun w ↦ π w = q)
  have hcoset_eq : ∀ u : V, (fib (π u) : Set V) = S ∩ affineLine F u P := by
    intro u
    ext w
    simp only [fib, Sfin, Finset.mem_coe, Finset.mem_filter, Set.mem_toFinset,
      Set.mem_inter_iff, mem_affineLine_iff]
    refine and_congr_right fun _ ↦ ?_
    rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hfib_le : ∀ q : V ⧸ P.submodule, (fib q).card ≤ 1 := by
    intro q
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective P.submodule q
    change (fib (π u)).card ≤ 1
    rw [← Set.ncard_coe_finset, hcoset_eq u]
    exact ((ncard_inter_affineLine_le_one_iff_notMem F).mpr hP) u
  have hsum_eq : ∑ q : V ⧸ P.submodule, (fib q).card = ∑ _q : V ⧸ P.submodule, 1 := by
    have hpart : Sfin.card = ∑ q ∈ Finset.univ, (fib q).card :=
      Finset.card_eq_sum_card_fiberwise (f := π) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    have hScard : Sfin.card = Nat.card F ^ (Module.finrank F V - 1) := by
      rw [← Set.ncard_coe_finset, Set.coe_toFinset]
      exact hS
    rw [← hpart, hScard, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcardQ]
  have hall_eq : ∀ q ∈ (Finset.univ : Finset (V ⧸ P.submodule)), (fib q).card = 1 :=
    (Finset.sum_eq_sum_iff_of_le (fun q _ ↦ hfib_le q)).mp hsum_eq
  have hv1 : (fib (π v)).card = 1 := hall_eq (π v) (Finset.mem_univ _)
  rw [← hcoset_eq v, Set.ncard_coe_finset]
  exact hv1

end AffineLineCount

/-! ### 7. Concrete Nontrivial Witnesses on `GaloisField 2 2` over `ZMod 2` -/

section Witnesses

private abbrev GF4 := GaloisField 2 2

private abbrev V2 := Fin 2 → GF4

private noncomputable def stdEmbed : (Fin 2 → ZMod 2) →ₗ[ZMod 2] V2 where
  toFun x i := algebraMap (ZMod 2) GF4 (x i)
  map_add' x y := funext fun i ↦ map_add _ _ _
  map_smul' c x := funext fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_mul, Algebra.smul_def]

private noncomputable def stdSubgeometrySubmodule : Submodule (ZMod 2) V2 :=
  LinearMap.range stdEmbed

private lemma mem_stdSubgeometrySubmodule_iff {v : V2} :
    v ∈ stdSubgeometrySubmodule ↔ ∃ x : Fin 2 → ZMod 2, stdEmbed x = v := Iff.rfl

private lemma single_mem_stdSubgeometrySubmodule (j : Fin 2) :
    Pi.single j (1 : GF4) ∈ stdSubgeometrySubmodule :=
  mem_stdSubgeometrySubmodule_iff.mpr
    ⟨Pi.single j 1, funext fun i ↦ by fin_cases j <;> fin_cases i <;> simp [stdEmbed]⟩

private lemma finrank_stdSubgeometrySubmodule :
    Module.finrank (ZMod 2) stdSubgeometrySubmodule = 2 := by
  have hinj : Function.Injective stdEmbed := fun x y hxy ↦
    funext fun i ↦ (algebraMap (ZMod 2) GF4).injective (congrFun hxy i)
  rw [stdSubgeometrySubmodule, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]

/-- Positive witness for `IsSubgeometry`: over `ZMod 2` inside
`ℙ (GaloisField 2 2) (Fin 2 → GaloisField 2 2)`, there exists a `ZMod 2`-order subgeometry. -/
theorem exists_isSubgeometry_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2),
      IsSubgeometry (GaloisField 2 2) U := by
  refine ⟨stdSubgeometrySubmodule, by rw [finrank_stdSubgeometrySubmodule, Module.finrank_fin_fun],
    ?_⟩
  rw [span_linearSet]
  have htop : Submodule.span (GaloisField 2 2) (stdSubgeometrySubmodule : Set V2) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • Pi.single (0 : Fin 2) (1 : GF4) +
        v 1 • Pi.single (1 : Fin 2) (1 : GF4) := by ext i; fin_cases i <;> simp
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ (v 0) (Submodule.subset_span (single_mem_stdSubgeometrySubmodule 0)))
      (Submodule.smul_mem _ (v 1) (Submodule.subset_span (single_mem_stdSubgeometrySubmodule 1)))
  rw [htop, Submodule.projectivization.map_top]

/-- Negative witness for `IsSubgeometry`: `⊥ : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2)` is not
a subgeometry. -/
theorem exists_not_isSubgeometry_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2),
      ¬ IsSubgeometry (GaloisField 2 2) U := by
  refine ⟨⊥, fun h ↦ ?_⟩
  have h0 := h.1
  rw [finrank_bot, Module.finrank_fin_fun] at h0
  omega

/-- Positive witness for `IsLinearOver`: `⊤` is linear over
`⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)`. -/
theorem exists_isLinearOver_top_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2),
      IsLinearOver (⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)) U :=
  ⟨⊤, fun _ _ _ _ ↦ trivial⟩

/-- Negative witness for `IsLinearOver`: `stdSubgeometrySubmodule` is not linear over
`⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)`. -/
theorem exists_not_isLinearOver_top_galoisField_two_two :
    ∃ U : Submodule (ZMod 2) (Fin 2 → GaloisField 2 2),
      ¬ IsLinearOver (⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)) U := by
  refine ⟨stdSubgeometrySubmodule, fun h ↦ ?_⟩
  obtain ⟨α, hα⟩ : ∃ α : GF4, α ∉ (⊥ : IntermediateField (ZMod 2) GF4) := by
    by_contra hall; push Not at hall
    have hdeg := congrArg (fun K : IntermediateField (ZMod 2) GF4 ↦ Module.finrank (ZMod 2) K)
      (eq_top_iff.mpr fun x _ ↦ hall x)
    rw [IntermediateField.finrank_bot, IntermediateField.finrank_top',
      GaloisField.finrank 2 two_ne_zero] at hdeg
    omega
  obtain ⟨x, hx⟩ := mem_stdSubgeometrySubmodule_iff.mp
    (h α trivial _ (single_mem_stdSubgeometrySubmodule 0))
  exact hα (IntermediateField.mem_bot.mpr ⟨x 0, by simpa [stdEmbed] using congrFun hx 0⟩)

/-- Positive witness for `IsMaxFieldOfLinearity`: the `ZMod 2`-subgeometry
`linearSet (GaloisField 2 2) stdSubgeometrySubmodule` has maximum field of linearity `⊥`. -/
theorem exists_isMaxFieldOfLinearity_bot_galoisField_two_two :
    ∃ L : Set (ℙ (GaloisField 2 2) (Fin 2 → GaloisField 2 2)),
      IsMaxFieldOfLinearity (ZMod 2) (GaloisField 2 2) L ⊥ := by
  refine ⟨linearSet GF4 stdSubgeometrySubmodule, ?_⟩
  rw [isMaxFieldOfLinearity_bot_iff]
  refine ⟨⟨toSubmoduleOfIsLinearOver (isLinearOver_bot stdSubgeometrySubmodule), rfl⟩,
    fun K' hK'ne hK' ↦ ?_⟩
  have hK'top : K' = ⊤ := by
    have hdvd : Module.finrank (ZMod 2) K' ∣ 2 := by
      simpa [GaloisField.finrank 2 two_ne_zero] using
        Module.finrank_dvd_finrank_right (ZMod 2) K' GF4
    have h2 : Module.finrank (ZMod 2) K' = 2 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
      · exact (hK'ne ((IntermediateField.eq_iff_finrank_eq K' ⊥).mpr
          (by rw [IntermediateField.finrank_bot, h1]))).elim
      · exact h2
    exact (IntermediateField.eq_iff_finrank_eq K' ⊤).mpr
      (by rw [IntermediateField.finrank_top', GaloisField.finrank 2 two_ne_zero, h2])
  subst hK'top
  obtain ⟨U', hU'lin, hU'eq⟩ := isIntermediateFieldLinearSet_iff_exists_isLinearOver.mp hK'
  have _ : Finite V2 := Module.finite_of_finite GF4
  have hdimV2 : Module.finrank (ZMod 2) V2 = 4 := by
    rw [← Module.finrank_mul_finrank (ZMod 2) GF4 V2, GaloisField.finrank 2 two_ne_zero,
      Module.finrank_fin_fun]
  have hU'le4 : Module.finrank (ZMod 2) U' ≤ 4 := hdimV2 ▸ Submodule.finrank_le U'
  have hdvdU' : 2 ∣ Module.finrank (ZMod 2) U' := by
    simpa [IntermediateField.finrank_top', GaloisField.finrank 2 two_ne_zero] using
      finrank_dvd_finrank_of_isLinearOver hU'lin
  rcases hdvdU' with ⟨k, hk⟩
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · have hbot : U' = ⊥ := Submodule.finrank_eq_zero.mp hk
    have h2 := finrank_stdSubgeometrySubmodule
    rw [linearSet_eq_empty_iff.mp (hU'eq.symm.trans (hbot ▸ linearSet_bot)), finrank_bot] at h2
    omega
  · have he0_ne : (Pi.single (0 : Fin 2) (1 : GF4) : V2) ≠ 0 := by simp
    have he1_ne : (Pi.single (1 : Fin 2) (1 : GF4) : V2) ≠ 0 := by simp
    have hpt_ne : mk GF4 (Pi.single 0 1) he0_ne ≠ mk GF4 (Pi.single 1 1) he1_ne := fun heq ↦ by
      obtain ⟨c, hc⟩ := (mk_eq_mk_iff' GF4 _ _ he0_ne he1_ne).mp heq
      simpa using congrFun hc 0
    obtain ⟨u0, hu0, hu0ne, hmk0⟩ : mk GF4 (Pi.single 0 1) he0_ne ∈ linearSet GF4 U' :=
      hU'eq.symm ▸ ⟨_, single_mem_stdSubgeometrySubmodule 0, he0_ne, rfl⟩
    obtain ⟨u1, hu1, hu1ne, hmk1⟩ : mk GF4 (Pi.single 1 1) he1_ne ∈ linearSet GF4 U' :=
      hU'eq.symm ▸ ⟨_, single_mem_stdSubgeometrySubmodule 1, he1_ne, rfl⟩
    have hsub0 : (mk GF4 u0 hu0ne).submodule.restrictScalars (ZMod 2) ≤ U' := by
      intro x hx
      rw [Submodule.restrictScalars_mem, submodule_mk, Submodule.mem_span_singleton] at hx
      obtain ⟨c, rfl⟩ := hx; exact hU'lin c trivial u0 hu0
    have heqU' : (mk GF4 u0 hu0ne).submodule.restrictScalars (ZMod 2) = U' :=
      Submodule.eq_of_le_of_finrank_eq hsub0 (by
        rw [finrank_restrictScalars_submodule (F := ZMod 2), GaloisField.finrank 2 two_ne_zero, hk])
    have hu1_in : u1 ∈ (mk GF4 u0 hu0ne).submodule := by
      change u1 ∈ (mk GF4 u0 hu0ne).submodule.restrictScalars (ZMod 2); rw [heqU']; exact hu1
    rw [submodule_mk] at hu1_in
    exact hpt_ne
      ((hmk0.symm.trans ((mk_eq_mk_iff_mem_span hu1ne hu0ne).mpr hu1_in).symm).trans hmk1)
  · have htop : U' = ⊤ := Submodule.eq_top_of_finrank_eq (hk.trans hdimV2.symm)
    have hne_univ : linearSet GF4 stdSubgeometrySubmodule ≠ Set.univ := by
      rw [linearSet_ne_univ_iff_finrank_le (by rw [Module.finrank_fin_fun]; omega),
        finrank_stdSubgeometrySubmodule, Module.finrank_fin_fun, GaloisField.finrank 2 two_ne_zero]
    exact hne_univ (hU'eq.symm.trans (htop ▸ linearSet_top))

/-- Negative witness for `IsMaxFieldOfLinearity` at `⊥`: `Set.univ` is linear over
`⊤ : IntermediateField (ZMod 2) (GaloisField 2 2)`, so its maximum field of linearity is not `⊥`. -/
theorem exists_not_isMaxFieldOfLinearity_bot_galoisField_two_two :
    ∃ L : Set (ℙ (GaloisField 2 2) (Fin 2 → GaloisField 2 2)),
      ¬ IsMaxFieldOfLinearity (ZMod 2) (GaloisField 2 2) L ⊥ := by
  refine ⟨Set.univ, fun h ↦ ?_⟩
  have hle := h.2 ⊤ ⟨⊤, linearSet_top⟩
  rw [IntermediateField.finrank_top', IntermediateField.finrank_bot,
    GaloisField.finrank 2 two_ne_zero] at hle
  omega

end Witnesses

end Projectivization
