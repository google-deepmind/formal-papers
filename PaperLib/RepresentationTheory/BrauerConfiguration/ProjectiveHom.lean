module

public import PaperLib.RepresentationTheory.BrauerConfiguration.GabrielIso
public import PaperLib.RepresentationTheory.BrauerConfiguration.ProjectiveSummand

/-!
# Projective Homomorphism Spaces, Radical Homomorphisms, and Cartan Invariants

Structure of $\mathrm{Hom}_{\Lambda_\Gamma(K)}(P(U), P(W))$ for a nondegenerate Brauer
configuration $\Gamma$: (1) corner isomorphism $\mathrm{ev}_{U, W} : \mathrm{Hom}(P(U), P(W))
\simeq_K \overline{e}_U \Lambda_\Gamma(K) \overline{e}_W$ with inverse $a \mapsto \rho_a$;
(2) radical subspace $\mathrm{rad}(P(U), P(W))$ and its three-way characterization; (3) unpruned
orbit-subpath family $\mathcal{P}(W, U)$, coset set $\mathcal{C}(W, U)$, and explicit $K$-bases;
(4) uniform Cartan dimension formulas and concrete witnesses.

## Main declarations

- Corner identification: `projCorner`, `mem_projCorner_iff`, `mem_projCorner_iff_coordLinear`,
  `projRightMulHom`, `projHomEquivCorner`, `projRightMulHom_comp`, `projRightMulHom_vertexIdem`.
- Radical homomorphisms: `radProjHom`, `mem_radProjHom_iff_not_surjective`,
  `mem_radProjHom_iff_augAlgHom_eq_zero`, `mem_radProjHom_tfae`, `radProjHom_eq_top_of_ne`.
- Subpaths, cosets, and bases: `fullOrbitSubpathSet`, `ofPath_fullOrbitTotalPath_mul_valency_add`,
  `fullOrbitCosetSet`, `RadBasisIndex`, `bijOn_fullBrauerAlgEquiv_fullOrbitCosetSet`,
  `inducedProjHom`, `radProjHomBasis`, `projHomBasisOfNe`, `projEndBasis`.
- Cartan dimensions and witnesses: `finrank_projHom_of_ne`, `finrank_projEnd_add_polygonSize`,
  `finrank_projEnd`, `finrank_projEnd_int`, `finrank_projEnd_of_isEdge`,
  `finrank_projEnd_of_isBrauerGraph`, `finrank_projHom_doubleEdgeBrauerGraph`,
  `finrank_projEnd_doubleEdgeBrauerGraph`, `finrank_projEnd_loopBrauerGraph`,
  `finrank_projEnd_triangleBrauerConfig`.

## References

* Alex Sierra Cárdenas, *On Brauer configuration algebras induced by finite groups*,
  arXiv:2207.14739 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BrauerConfiguration

open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

/-! ### 1. Corner Identification and Right-Multiplication Homomorphisms -/

section CornerSubmodule
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- The **idempotent corner** $\overline{e}_U \Lambda_\Gamma(k) \overline{e}_W$ via
`TauCeti.cornerSubmodule`. -/
noncomputable def projCorner (U W : Γ.Polygon) : Submodule k (Γ.BrauerAlgebra k) :=
  TauCeti.cornerSubmodule k (Γ.vertexIdem k U) (Γ.vertexIdem k W)

/-- Definitional unfolding of `projCorner` as `TauCeti.cornerSubmodule` for the vertex
idempotents $\overline{e}_U$ and $\overline{e}_W$. -/
lemma projCorner_def (U W : Γ.Polygon) :
    Γ.projCorner k U W = TauCeti.cornerSubmodule k (Γ.vertexIdem k U) (Γ.vertexIdem k W) := rfl

/-- Membership in $\overline{e}_U \Lambda_\Gamma(k) \overline{e}_W$:
$a \in \overline{e}_U \Lambda_\Gamma(k) \overline{e}_W \iff \overline{e}_U a = a \wedge
a \overline{e}_W = a$. -/
@[simp, grind =] theorem mem_projCorner_iff (U W : Γ.Polygon) {a : Γ.BrauerAlgebra k} :
    a ∈ Γ.projCorner k U W ↔ Γ.vertexIdem k U * a = a ∧ a * Γ.vertexIdem k W = a := by
  rw [projCorner_def]
  refine ⟨fun ha ↦ ⟨TauCeti.mul_eq_self_of_mem_cornerSubmodule (Γ.vertexIdem_mul_self k U) ha,
    TauCeti.mul_eq_self_of_mem_cornerSubmodule_right (Γ.vertexIdem_mul_self k W) ha⟩,
    fun ⟨hl, hr⟩ ↦ (TauCeti.mem_cornerSubmodule_iff k (Γ.vertexIdem_mul_self k U)
      (Γ.vertexIdem_mul_self k W)).mpr (by rw [hl, hr])⟩

/-- The stationary idempotent $\overline{e}_U$ lies in $\overline{e}_U \Lambda_\Gamma(k)
\overline{e}_U$. -/
theorem vertexIdem_mem_projCorner (U : Γ.Polygon) : Γ.vertexIdem k U ∈ Γ.projCorner k U U :=
  (Γ.mem_projCorner_iff k U U).mpr ⟨Γ.vertexIdem_mul_self k U, Γ.vertexIdem_mul_self k U⟩

/-- Multiplication carries $(\overline{e}_U \Lambda_\Gamma(k) \overline{e}_W) \times
(\overline{e}_W \Lambda_\Gamma(k) \overline{e}_X)$ into $\overline{e}_U \Lambda_\Gamma(k)
\overline{e}_X$. -/
theorem mul_mem_projCorner {U W X : Γ.Polygon} {a b : Γ.BrauerAlgebra k}
    (ha : a ∈ Γ.projCorner k U W) (hb : b ∈ Γ.projCorner k W X) :
    a * b ∈ Γ.projCorner k U X := by
  rw [Γ.mem_projCorner_iff k U W] at ha; rw [Γ.mem_projCorner_iff k W X] at hb
  exact (Γ.mem_projCorner_iff k U X).mpr ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩

/-- Coordinate characterization of $\overline{e}_U \Lambda_\Gamma(k) \overline{e}_W$ for
nondegenerate $\Gamma$: $a$ lies in the corner iff $\varphi_\beta(a) = 0$ whenever
$s(p(\beta)) \neq W$ or $t(p(\beta)) \neq U$. -/
theorem mem_projCorner_iff_coordLinear [Γ.IsNondegenerate] (U W : Γ.Polygon)
    {a : Γ.BrauerAlgebra k} :
    a ∈ Γ.projCorner k U W ↔
      ∀ b : Γ.BasisIndex, (b.sourcePolygon ≠ W ∨ b.targetPolygon ≠ U) →
        Γ.coordLinear k b a = 0 := by
  classical
  cases nonempty_fintype H
  rw [Γ.mem_projCorner_iff k U W]; refine ⟨fun ⟨hl, hr⟩ b hb ↦ ?_, fun hcoord ↦ ⟨?_, ?_⟩⟩
  · rcases hb with hsrc | htgt
    · conv_lhs => rw [← hr, ← Γ.sum_coordLinear_smul_toAlgebra k a]
      rw [Finset.sum_mul, map_sum]; refine Finset.sum_eq_zero fun b' _ ↦ ?_
      rw [smul_mul_assoc, map_smul, Γ.toAlgebra_mul_vertexIdem k b' W]; split_ifs with hW
      · rw [Γ.coordLinear_toAlgebra_of_ne k fun he : b = b' ↦ hsrc (he ▸ hW.symm), smul_zero]
      · rw [map_zero, smul_zero]
    · conv_lhs => rw [← hl, ← Γ.sum_coordLinear_smul_toAlgebra k a]
      rw [Finset.mul_sum, map_sum]; refine Finset.sum_eq_zero fun b' _ ↦ ?_
      rw [mul_smul_comm, map_smul, Γ.vertexIdem_mul_toAlgebra k U b']; split_ifs with hU
      · rw [Γ.coordLinear_toAlgebra_of_ne k fun he : b = b' ↦ htgt (he ▸ hU.symm), smul_zero]
      · rw [map_zero, smul_zero]
  · nth_rw 1 [← Γ.sum_coordLinear_smul_toAlgebra k a]
    nth_rw 2 [← Γ.sum_coordLinear_smul_toAlgebra k a]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mul_smul_comm, Γ.vertexIdem_mul_toAlgebra k U b]; split_ifs with hU
    · rfl
    · rw [smul_zero, hcoord b (Or.inr (Ne.symm hU)), zero_smul]
  · nth_rw 1 [← Γ.sum_coordLinear_smul_toAlgebra k a]
    nth_rw 2 [← Γ.sum_coordLinear_smul_toAlgebra k a]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [smul_mul_assoc, Γ.toAlgebra_mul_vertexIdem k b W]; split_ifs with hW
    · rfl
    · rw [smul_zero, hcoord b (Or.inl (Ne.symm hW)), zero_smul]
end CornerSubmodule

section CornerHomEquiv
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- Right multiplication $\rho_a : P(U) \to P(W)$, $y \mapsto y a$, induced by
$a \in \overline{e}_U \Lambda_\Gamma(K) \overline{e}_W$. -/
noncomputable def projRightMulHom (U W : Γ.Polygon) (a : Γ.projCorner K U W) :
    Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W where
  toFun y := ⟨(y : Γ.BrauerAlgebra K) * (a : Γ.BrauerAlgebra K),
    (Γ.mem_projSummand_iff K W).mpr (by rw [mul_assoc,
        ((Γ.mem_projCorner_iff K U W).mp a.property).2])⟩
  map_add' y z := Subtype.ext (add_mul (y : Γ.BrauerAlgebra K) (z : Γ.BrauerAlgebra K) _)
  map_smul' r y := Subtype.ext (mul_assoc r (y : Γ.BrauerAlgebra K) _)

/-- Definitional unfolding of `projRightMulHom` applied to $y \in P(U)$. -/
lemma projRightMulHom_def (U W : Γ.Polygon) (a : Γ.projCorner K U W) (y : Γ.projSummand K U) :
    Γ.projRightMulHom K U W a y =
      ⟨(y : Γ.BrauerAlgebra K) * (a : Γ.BrauerAlgebra K),
        (Γ.mem_projSummand_iff K W).mpr (by
          rw [mul_assoc, ((Γ.mem_projCorner_iff K U W).mp a.property).2])⟩ := rfl

/-- Underlying algebra element of $\rho_a(y)$ is $y a$. -/
@[simp, grind =] theorem coe_projRightMulHom_apply (U W : Γ.Polygon) (a : Γ.projCorner K U W)
    (y : Γ.projSummand K U) :
    (Γ.projRightMulHom K U W a y : Γ.BrauerAlgebra K) =
      (y : Γ.BrauerAlgebra K) * (a : Γ.BrauerAlgebra K) := rfl

/-- Composition of right-multiplication homomorphisms: $\rho_b \circ \rho_a = \rho_{a b}$. -/
theorem projRightMulHom_comp (U W X : Γ.Polygon) (a : Γ.projCorner K U W)
    (b : Γ.projCorner K W X) :
    (Γ.projRightMulHom K W X b).comp (Γ.projRightMulHom K U W a) =
      Γ.projRightMulHom K U X
        ⟨(a : Γ.BrauerAlgebra K) *
            (b : Γ.BrauerAlgebra K), Γ.mul_mem_projCorner K a.property b.property⟩ :=
  LinearMap.ext fun y ↦ Subtype.ext (mul_assoc (y : Γ.BrauerAlgebra K) a.val b.val)

/-- Right multiplication by $\overline{e}_U$ is $\mathrm{id}_{P(U)}$. -/
theorem projRightMulHom_vertexIdem (U : Γ.Polygon) :
    Γ.projRightMulHom K U U ⟨Γ.vertexIdem K U, Γ.vertexIdem_mem_projCorner K U⟩ = LinearMap.id :=
  LinearMap.ext fun y ↦ Subtype.ext ((Γ.mem_projSummand_iff K U).mp y.property)

/-- For any $\Lambda_\Gamma(K)$-linear map $\varphi : P(U) \to P(W)$,
$\varphi(\overline{e}_U) \in \overline{e}_U \Lambda_\Gamma(K) \overline{e}_W$. -/
theorem apply_projIdem_mem_projCorner (U W : Γ.Polygon)
    (φ : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) :
    (φ (Γ.projIdem K U) : Γ.BrauerAlgebra K) ∈ Γ.projCorner K U W := by
  rw [Γ.mem_projCorner_iff K U W]
  refine ⟨?_, (Γ.mem_projSummand_iff K W).mp (φ (Γ.projIdem K U)).property⟩
  have hid : Γ.vertexIdem K U • Γ.projIdem K U = Γ.projIdem K U :=
    Subtype.ext (Γ.vertexIdem_mul_self K U)
  exact congrArg Subtype.val
    ((map_smul φ (Γ.vertexIdem K U) (Γ.projIdem K U)).symm.trans (congrArg φ hid))

/-- **Corner identification**: $\mathrm{ev}_{U, W}(\varphi) = \varphi(\overline{e}_U)$ gives
$\mathrm{Hom}_{\Lambda_\Gamma(K)}(P(U), P(W)) \simeq_K \overline{e}_U \Lambda_\Gamma(K)
\overline{e}_W$ with inverse $a \mapsto \rho_a$. -/
noncomputable def projHomEquivCorner (U W : Γ.Polygon) :
    (Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) ≃ₗ[K] Γ.projCorner K U W where
  toFun φ := ⟨(φ (Γ.projIdem K U) : Γ.BrauerAlgebra K), Γ.apply_projIdem_mem_projCorner K U W φ⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl
  invFun := Γ.projRightMulHom K U W
  left_inv φ := LinearMap.ext fun y ↦ Subtype.ext <| by
    have hy : (y : Γ.BrauerAlgebra K) • Γ.projIdem K U = y :=
      Subtype.ext ((Γ.mem_projSummand_iff K U).mp y.property)
    exact congrArg Subtype.val
      ((map_smul φ (y : Γ.BrauerAlgebra K) (Γ.projIdem K U)).symm.trans (congrArg φ hy))
  right_inv a := Subtype.ext <|
    (Γ.coe_projRightMulHom_apply K U W a (Γ.projIdem K U)).trans
      ((Γ.mem_projCorner_iff K U W).mp a.property).1

/-- Definitional unfolding of `projHomEquivCorner` applied to a projective homomorphism
$\varphi$. -/
lemma projHomEquivCorner_def (U W : Γ.Polygon)
    (φ : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) :
    Γ.projHomEquivCorner K U W φ =
      ⟨(φ (Γ.projIdem K U) : Γ.BrauerAlgebra K), Γ.apply_projIdem_mem_projCorner K U W φ⟩ := rfl

/-- Evaluation $\mathrm{ev}_{U, W}(\varphi)$ equals $\varphi(\overline{e}_U)$ in
$\Lambda_\Gamma(K)$. -/
@[simp, grind =] theorem coe_projHomEquivCorner_apply (U W : Γ.Polygon)
    (φ : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) :
    (Γ.projHomEquivCorner K U W φ : Γ.BrauerAlgebra K) =
      (φ (Γ.projIdem K U) : Γ.BrauerAlgebra K) := rfl

/-- The inverse of $\mathrm{ev}_{U, W}$ is right multiplication $a \mapsto \rho_a$. -/
@[simp, grind =] theorem projHomEquivCorner_symm_apply (U W : Γ.Polygon)
    (a : Γ.projCorner K U W) :
    (Γ.projHomEquivCorner K U W).symm a = Γ.projRightMulHom K U W a := rfl
end CornerHomEquiv

/-! ### 2. Radical Projective Homomorphisms -/

section RadicalProjHomDefs
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- The $K$-subspace $\mathrm{rad}_{\Lambda_\Gamma(K)}(P(U), P(W))$ of **radical projective
homomorphisms** $\varphi : P(U) \to P(W)$ satisfying $\mathrm{im}(\varphi) \le \mathrm{rad}(P(W))$.
-/
noncomputable def radProjHom (U W : Γ.Polygon) :
    Submodule K (Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) where
  carrier := {φ | LinearMap.range φ ≤ Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K W)}
  add_mem' hφ hψ := by rintro _ ⟨x, rfl⟩; exact Submodule.add_mem _ (hφ ⟨x, rfl⟩) (hψ ⟨x, rfl⟩)
  zero_mem' := by rintro _ ⟨_, rfl⟩; exact Submodule.zero_mem _
  smul_mem' c {φ} hφ := by
    rintro _ ⟨x, rfl⟩; change c • φ x ∈ Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K W)
    rw [← algebraMap_smul (Γ.BrauerAlgebra K) c (φ x)]; exact Submodule.smul_mem _ _ (hφ ⟨x, rfl⟩)

/-- Definitional unfolding of the carrier of `radProjHom`. -/
lemma radProjHom_def (U W : Γ.Polygon) :
    (Γ.radProjHom K U W : Set (Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W)) =
      {φ | LinearMap.range φ ≤ Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K W)} := rfl

/-- Membership in $\mathrm{rad}_{\Lambda_\Gamma(K)}(P(U), P(W))$. -/
@[simp, grind =] theorem mem_radProjHom_iff (U W : Γ.Polygon)
    {φ : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W} :
    φ ∈ Γ.radProjHom K U W ↔
      LinearMap.range φ ≤ Module.jacobson (Γ.BrauerAlgebra K) (Γ.projSummand K W) := Iff.rfl
end RadicalProjHomDefs

section RadicalProjHomChar
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- A homomorphism $\varphi : P(U) \to P(W)$ is radical iff $\varphi$ is not surjective. -/
theorem mem_radProjHom_iff_not_surjective (U W : Γ.Polygon)
    {φ : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W} :
    φ ∈ Γ.radProjHom K U W ↔ ¬ Function.Surjective φ := by
  rw [Γ.mem_radProjHom_iff K U W, Γ.jacobson_projSummand K W, ← LinearMap.range_eq_top]
  exact ⟨fun hle htop ↦ (Γ.isCoatom_projRadical K W).1 (top_le_iff.mp (htop ▸ hle)),
    Γ.le_projRadical_of_ne_top K W⟩

/-- A homomorphism $\varphi : P(U) \to P(W)$ is radical iff
$\varepsilon_W(\varphi(\overline{e}_U)) = 0$. -/
theorem mem_radProjHom_iff_augAlgHom_eq_zero (U W : Γ.Polygon)
    {φ : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W} :
    φ ∈ Γ.radProjHom K U W ↔ Γ.augAlgHom K W (φ (Γ.projIdem K U) : Γ.BrauerAlgebra K) = 0 := by
  rw [Γ.mem_radProjHom_iff K U W, Γ.jacobson_projSummand K W]
  refine ⟨fun hle ↦ (Γ.mem_projRadical_iff K W).mp (hle ⟨Γ.projIdem K U, rfl⟩), fun h0 ↦ ?_⟩
  rintro _ ⟨y, rfl⟩; rw [Γ.mem_projRadical_iff K W]
  have hφ := (Γ.projHomEquivCorner K U W).symm_apply_apply φ
  rw [projHomEquivCorner_symm_apply] at hφ
  have hmul : (φ y : Γ.BrauerAlgebra K) =
      (y : Γ.BrauerAlgebra K) * (φ (Γ.projIdem K U) : Γ.BrauerAlgebra K) :=
    congrArg (fun f : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W ↦
      (f y : Γ.BrauerAlgebra K)) hφ.symm
  rw [hmul, map_mul, h0, mul_zero]

/-- **Three-way characterization of radical projective homomorphisms**. -/
theorem mem_radProjHom_tfae (U W : Γ.Polygon)
    (φ : Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) :
    List.TFAE [φ ∈ Γ.radProjHom K U W, ¬ Function.Surjective φ,
      Γ.augAlgHom K W (φ (Γ.projIdem K U) : Γ.BrauerAlgebra K) = 0] := by
  tfae_have 1 ↔ 2 := Γ.mem_radProjHom_iff_not_surjective K U W
  tfae_have 1 ↔ 3 := Γ.mem_radProjHom_iff_augAlgHom_eq_zero K U W
  tfae_finish

/-- Whenever $U \neq W$, every $\Lambda_\Gamma(K)$-linear map $P(U) \to P(W)$ is radical. -/
theorem radProjHom_eq_top_of_ne {U W : Γ.Polygon} (hUW : U ≠ W) :
    Γ.radProjHom K U W = ⊤ := by
  rw [eq_top_iff]; intro φ _; rw [Γ.mem_radProjHom_iff_augAlgHom_eq_zero K U W]
  have hl := ((Γ.mem_projCorner_iff K U W).mp (Γ.apply_projIdem_mem_projCorner K U W φ)).1
  rw [← hl, map_mul, Γ.augAlgHom_vertexIdem_of_ne K hUW.symm, zero_mul]

/-- The identity $\mathrm{id}_{P(U)}$ is never radical (non-tautology witness). -/
theorem id_notMem_radProjHom (U : Γ.Polygon) :
    (LinearMap.id : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) ∉ Γ.radProjHom K U U := by
  rw [Γ.mem_radProjHom_iff_not_surjective K U U, not_not]; exact Function.surjective_id

/-- Every diagonal projective endomorphism space contains a nonzero radical endomorphism (positive
non-vacuity witness for `BrauerConfiguration.radProjHom`). -/
theorem exists_ne_zero_mem_radProjHom (U : Γ.Polygon) :
    ∃ φ : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U),
      φ ≠ 0 ∧ φ ∈ Γ.radProjHom K U U := by
  have hc_mem : Γ.polygonSpecialCycle K U ∈ Γ.projCorner K U U := by
    classical
    rw [Γ.mem_projCorner_iff K U U, ← BasisIndex.toAlgebra_specialCycle]
    exact ⟨by rw [Γ.vertexIdem_mul_toAlgebra K, BasisIndex.targetPolygon_specialCycle,
      ite_eq_left rfl], by rw [Γ.toAlgebra_mul_vertexIdem K, BasisIndex.sourcePolygon_specialCycle,
      ite_eq_left rfl]⟩
  refine ⟨Γ.projRightMulHom K U U ⟨Γ.polygonSpecialCycle K U, hc_mem⟩, fun h0 ↦ ?_, ?_⟩
  · have hval := congrArg (fun f : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U) ↦
      (f (Γ.projIdem K U) : Γ.BrauerAlgebra K)) h0
    rw [coe_projRightMulHom_apply, coe_projIdem, ((Γ.mem_projCorner_iff K U U).mp hc_mem).1,
      LinearMap.zero_apply, Submodule.coe_zero] at hval
    exact Γ.projSpecialCycle_ne_zero K U (Subtype.ext hval)
  · rw [Γ.mem_radProjHom_iff_augAlgHom_eq_zero K U U, coe_projRightMulHom_apply, coe_projIdem,
      ((Γ.mem_projCorner_iff K U U).mp hc_mem).1, Γ.augAlgHom_polygonSpecialCycle K U U]
end RadicalProjHomChar

/-! ### 3. Unpruned Orbit-Subpath Family, Coset Set, and Explicit $K$-Bases -/

section UnprunedSubpathFamily
variable {H : Type*} (Γ : BrauerConfiguration H)

/-- The **positive-length orbit-subpath set** $\mathcal{P}(W, U)$ in $\widetilde{Q}_\Gamma$. -/
def fullOrbitSubpathSet (W U : Γ.Polygon) : Set (TotalPath Γ.FullQuiverVertex) :=
  {p | ∃ (h : H) (r t : ℕ), Γ.polygonOf h = W ∧ r < Γ.m (Γ.s h) ∧
    1 ≤ t ∧ t ≤ Γ.valency (Γ.s h) ∧ Γ.polygonOf ((Γ.σ ^ t) h) = U ∧
    p = Γ.fullOrbitTotalPath h (r * Γ.valency (Γ.s h) + t)}

/-- Definitional unfolding of `fullOrbitSubpathSet`. -/
lemma fullOrbitSubpathSet_def (W U : Γ.Polygon) :
    Γ.fullOrbitSubpathSet W U =
      {p | ∃ (h : H) (r t : ℕ), Γ.polygonOf h = W ∧ r < Γ.m (Γ.s h) ∧
        1 ≤ t ∧ t ≤ Γ.valency (Γ.s h) ∧ Γ.polygonOf ((Γ.σ ^ t) h) = U ∧
        p = Γ.fullOrbitTotalPath h (r * Γ.valency (Γ.s h) + t)} := rfl

/-- Membership in $\mathcal{P}(W, U)$. -/
@[simp, grind =] theorem mem_fullOrbitSubpathSet_iff (W U : Γ.Polygon)
    {p : TotalPath Γ.FullQuiverVertex} :
    p ∈ Γ.fullOrbitSubpathSet W U ↔
      ∃ (h : H) (r t : ℕ), Γ.polygonOf h = W ∧ r < Γ.m (Γ.s h) ∧
        1 ≤ t ∧ t ≤ Γ.valency (Γ.s h) ∧ Γ.polygonOf ((Γ.σ ^ t) h) = U ∧
        p = Γ.fullOrbitTotalPath h (r * Γ.valency (Γ.s h) + t) := Iff.rfl

/-- Positive-length normal-form basis index subtype $\mathcal{B}_{\mathrm{rad}}(W, U)$. -/
abbrev RadBasisIndex (W U : Γ.Polygon) : Type _ :=
  {b : Γ.BasisIndex // (∀ V : Γ.Polygon, b ≠ .idem V) ∧
    b.sourcePolygon = W ∧ b.targetPolygon = U}

private lemma σ_pow_mul_valency_add (h : H) (r t : ℕ) :
    (Γ.σ ^ (r * Γ.valency (Γ.s h) + t)) h = (Γ.σ ^ t) h := by
  rw [add_comm, pow_add, Equiv.Perm.mul_apply,
    (Γ.σ_pow_apply_eq_self_iff h (r * Γ.valency (Γ.s h))).mpr (dvd_mul_left _ _)]

private lemma mul_valency_add_le_specialCycleLength (h : H) {r t : ℕ}
    (hr : r < Γ.m (Γ.s h)) (ht : t ≤ Γ.valency (Γ.s h)) :
    r * Γ.valency (Γ.s h) + t ≤ Γ.specialCycleLength h := by
  rw [specialCycleLength_apply]
  calc r * Γ.valency (Γ.s h) + t
      ≤ (r + 1) * Γ.valency (Γ.s h) := by have := ht; nlinarith
    _ ≤ Γ.m (Γ.s h) * Γ.valency (Γ.s h) := Nat.mul_le_mul_right _ hr

private lemma div_valency_lt_m (h : H) {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ Γ.specialCycleLength h) :
    (m - 1) / Γ.valency (Γ.s h) < Γ.m (Γ.s h) := by
  rw [specialCycleLength_apply] at hm₂; set v := Γ.valency (Γ.s h)
  have hdiv := Nat.div_add_mod (m - 1) v; rw [mul_comm] at hdiv
  exact Nat.lt_of_mul_lt_mul_right (show (m - 1) / v * v < Γ.m (Γ.s h) * v by omega)
end UnprunedSubpathFamily

section OperatorFactorization
variable (k : Type*) [Semiring k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- Operator factorization of an unpruned orbit path in $k \widetilde{Q}_\Gamma$:
for $1 \le t \le \mathrm{val}(s(h))$, $\widetilde{C}(h, r\,\mathrm{val}(s(h)) + t) =
\widetilde{C}_{h, \sigma^t(h)}\,(\widetilde{C}_{h, h})^r$. -/
theorem ofPath_fullOrbitTotalPath_mul_valency_add (h : H) (r : ℕ) {t : ℕ}
    (ht₁ : 1 ≤ t) (ht₂ : t ≤ Γ.valency (Γ.s h)) :
    (ofPath (Γ.fullOrbitTotalPath h (r * Γ.valency (Γ.s h) + t)) :
        pathAlgebra k Γ.FullQuiverVertex) =
      ofPath (Γ.fullSpecialPath h ((Γ.σ ^ t) h)) * (ofPath (Γ.fullSpecialPath h h)) ^ r := by
  rw [Γ.fullSpecialPath_eq_of_step ht₁ ht₂ rfl]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [zero_mul, zero_add, pow_zero, mul_one]
  · rw [Γ.ofPath_fullSpecialPath_self_pow k h hr,
      Γ.ofPath_fullOrbitTotalPath_add k h (r * Γ.valency (Γ.s h)) t,
      (Γ.σ_pow_apply_eq_self_iff h (r * Γ.valency (Γ.s h))).mpr (dvd_mul_left _ _)]
end OperatorFactorization

section UnprunedCosetSet
variable (k : Type*) [CommRing k] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)

/-- The **coset set** $\mathcal{C}(W, U) \subseteq \widetilde{\Lambda}_\Gamma(k)$ of classes modulo
$\widetilde{I}_\Gamma$ of all paths in $\mathcal{P}(W, U)$. -/
noncomputable def fullOrbitCosetSet (W U : Γ.Polygon) : Set (Γ.FullBrauerAlgebra k) :=
  (fun p ↦ Γ.mkQFullBrauerAlgebra k (ofPath p)) '' Γ.fullOrbitSubpathSet W U

/-- Definitional unfolding of `fullOrbitCosetSet`. -/
lemma fullOrbitCosetSet_def (W U : Γ.Polygon) :
    Γ.fullOrbitCosetSet k W U =
      (fun p ↦ Γ.mkQFullBrauerAlgebra k (ofPath p)) '' Γ.fullOrbitSubpathSet W U := rfl

/-- Membership in $\mathcal{C}(W, U)$. -/
@[simp, grind =] theorem mem_fullOrbitCosetSet_iff (W U : Γ.Polygon)
    {c : Γ.FullBrauerAlgebra k} :
    c ∈ Γ.fullOrbitCosetSet k W U ↔
      ∃ p ∈ Γ.fullOrbitSubpathSet W U, Γ.mkQFullBrauerAlgebra k (ofPath p) = c := Iff.rfl

private lemma exists_mul_valency_add_of_le_specialCycleLength (h : H) {m : ℕ}
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ Γ.specialCycleLength h) :
    ∃ r t : ℕ, r < Γ.m (Γ.s h) ∧ 1 ≤ t ∧ t ≤ Γ.valency (Γ.s h) ∧
      r * Γ.valency (Γ.s h) + t = m := by
  set v := Γ.valency (Γ.s h); have hv : 0 < v := Γ.valency_pos (Γ.s h)
  refine ⟨(m - 1) / v, (m - 1) % v + 1, div_valency_lt_m Γ h hm₁ hm₂, Nat.succ_pos _,
    Nat.succ_le_of_lt (Nat.mod_lt (m - 1) hv), ?_⟩
  have hdiv := Nat.div_add_mod (m - 1) v; rw [mul_comm] at hdiv; omega

section NondegenerateCosets
variable [Γ.IsNondegenerate]

/-- **Bijection of cosets onto positive-length normal-form basis elements**: $\Psi_\Gamma$ bijects
$\mathcal{C}(W, U)$ onto $\{b_\beta \mid \beta \in \mathcal{B}_{\mathrm{rad}}(W, U)\}$. -/
theorem bijOn_fullBrauerAlgEquiv_fullOrbitCosetSet (W U : Γ.Polygon) :
    Set.BijOn (Γ.fullBrauerAlgEquiv k) (Γ.fullOrbitCosetSet k W U)
      (Set.range fun b : Γ.RadBasisIndex W U ↦ b.val.toAlgebra k) := by
  refine ⟨fun c hc ↦ ?_, (Γ.fullBrauerAlgEquiv k).injective.injOn, fun x hx ↦ ?_⟩
  · obtain ⟨p, hp, rfl⟩ := (Γ.mem_fullOrbitCosetSet_iff k W U).mp hc
    obtain ⟨h, r, t, hW, hr, ht₁, ht₂, hU, rfl⟩ := (Γ.mem_fullOrbitSubpathSet_iff W U).mp hp
    set m := r * Γ.valency (Γ.s h) + t; have hm_pos : 0 < m := by omega
    have hm_le : m ≤ Γ.specialCycleLength h := mul_valency_add_le_specialCycleLength Γ h hr ht₂
    have hσm : (Γ.σ ^ m) h = (Γ.σ ^ t) h := σ_pow_mul_valency_add Γ h r t
    rcases lt_or_eq_of_le hm_le with hm_lt | hmeq
    · refine ⟨⟨.properOrbit h m hm_pos hm_lt, ⟨(fun _ h' ↦ by cases h'), hW, ?_⟩⟩, ?_⟩
      · rw [BasisIndex.targetPolygon_properOrbit, hσm, hU]
      · dsimp only
        rw [fullBrauerAlgEquiv_apply, Γ.fromFullBrauerAlgHom_fullOrbit_of_lt k h hm_pos hm_lt]
    · have hWU : W = U := by rw [← hW, ← Γ.σ_pow_specialCycleLength_apply h, ← hmeq, hσm, hU]
      refine ⟨⟨.specialCycle W, ⟨(fun _ h' ↦ by cases h'), rfl, hWU⟩⟩, ?_⟩
      dsimp only
      rw [fullBrauerAlgEquiv_apply, hmeq, Γ.fromFullBrauerAlgHom_fullOrbit_specialCycleLength k h,
        hW, BasisIndex.toAlgebra_specialCycle]
  · obtain ⟨⟨b, hni, hsrc, htgt⟩, rfl⟩ := hx
    cases b with
    | idem V => exact False.elim (hni V rfl)
    | properOrbit h m hm_pos hm_lt =>
      obtain ⟨r, t, hr, ht₁, ht₂, hrt⟩ :=
        exists_mul_valency_add_of_le_specialCycleLength Γ h hm_pos hm_lt.le
      have hσt : (Γ.σ ^ t) h = (Γ.σ ^ m) h := by rw [← hrt, σ_pow_mul_valency_add]
      refine ⟨Γ.mkQFullBrauerAlgebra k (ofPath (Γ.fullOrbitTotalPath h m)),
        ⟨Γ.fullOrbitTotalPath h m, ⟨h, r, t, hsrc, hr, ht₁, ht₂,
          by rw [hσt]; exact htgt, by rw [hrt]⟩, rfl⟩, ?_⟩
      dsimp only
      rw [fullBrauerAlgEquiv_apply, Γ.fromFullBrauerAlgHom_fullOrbit_of_lt k h hm_pos hm_lt]
    | specialCycle V =>
      dsimp only [BasisIndex.sourcePolygon_specialCycle,
        BasisIndex.targetPolygon_specialCycle] at hsrc htgt
      subst hsrc; subst htgt; obtain ⟨h, hh⟩ := Γ.exists_polygonOf_eq V
      obtain ⟨r, t, hr, ht₁, ht₂, hrt⟩ :=
        exists_mul_valency_add_of_le_specialCycleLength Γ h (Γ.specialCycleLength_pos h) le_rfl
      have hσt : (Γ.σ ^ t) h = h := by
        rw [← σ_pow_mul_valency_add Γ h r t, hrt, Γ.σ_pow_specialCycleLength_apply]
      refine ⟨Γ.mkQFullBrauerAlgebra k (ofPath (Γ.fullOrbitTotalPath h (Γ.specialCycleLength h))),
        ⟨Γ.fullOrbitTotalPath h (Γ.specialCycleLength h),
          ⟨h, r, t, hh, hr, ht₁, ht₂, by rw [hσt, hh], by rw [hrt]⟩, rfl⟩, ?_⟩
      dsimp only
      rw [fullBrauerAlgEquiv_apply, Γ.fromFullBrauerAlgHom_fullOrbit_specialCycleLength k h,
        hh, BasisIndex.toAlgebra_specialCycle]

/-- For $c \in \mathcal{C}(W, U)$, $\Psi_\Gamma(c) \in \overline{e}_U \Lambda_\Gamma(k)
\overline{e}_W$. -/
theorem fullBrauerAlgEquiv_mem_projCorner_of_mem_fullOrbitCosetSet {W U : Γ.Polygon}
    {c : Γ.FullBrauerAlgebra k} (hc : c ∈ Γ.fullOrbitCosetSet k W U) :
    Γ.fullBrauerAlgEquiv k c ∈ Γ.projCorner k U W := by
  obtain ⟨⟨b, _, hsrc, htgt⟩, hb⟩ :=
    (Γ.bijOn_fullBrauerAlgEquiv_fullOrbitCosetSet k W U).mapsTo hc
  dsimp only at hb; rw [← hb, Γ.mem_projCorner_iff k U W]; classical
  exact ⟨by rw [Γ.vertexIdem_mul_toAlgebra k, htgt, ite_eq_left rfl],
    by rw [Γ.toAlgebra_mul_vertexIdem k, hsrc, ite_eq_left rfl]⟩

/-- For $c \in \mathcal{C}(W, U)$, $\varepsilon_W(\Psi_\Gamma(c)) = 0$. -/
theorem augAlgHom_fullBrauerAlgEquiv_of_mem_fullOrbitCosetSet {W U : Γ.Polygon}
    {c : Γ.FullBrauerAlgebra k} (hc : c ∈ Γ.fullOrbitCosetSet k W U) :
    Γ.augAlgHom k W (Γ.fullBrauerAlgEquiv k c) = 0 := by
  obtain ⟨⟨b, hni, _, _⟩, hb⟩ :=
    (Γ.bijOn_fullBrauerAlgEquiv_fullOrbitCosetSet k W U).mapsTo hc
  dsimp only at hb; rw [← hb, augAlgHom_apply]
  exact Γ.coordLinear_toAlgebra_of_ne k (Ne.symm (hni W))
end NondegenerateCosets
end UnprunedCosetSet

section ExplicitHomBases
variable (K : Type*) [Field K] {H : Type*} [Finite H] (Γ : BrauerConfiguration H)
  [Γ.IsNondegenerate]

/-- The left $\Lambda_\Gamma(K)$-module homomorphism $\widetilde{\rho}_c := \rho_{\Psi_\Gamma(c)} :
P(U) \to P(W)$ induced by $c \in \mathcal{C}(W, U)$. -/
noncomputable def inducedProjHom (U W : Γ.Polygon) (c : Γ.fullOrbitCosetSet K W U) :
    Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W :=
  Γ.projRightMulHom K U W
    ⟨Γ.fullBrauerAlgEquiv K c.val,
      Γ.fullBrauerAlgEquiv_mem_projCorner_of_mem_fullOrbitCosetSet K c.property⟩

/-- Definitional unfolding of `inducedProjHom` in terms of `projRightMulHom` and
`fullBrauerAlgEquiv`. -/
lemma inducedProjHom_def (U W : Γ.Polygon) (c : Γ.fullOrbitCosetSet K W U) :
    Γ.inducedProjHom K U W c =
      Γ.projRightMulHom K U W
        ⟨Γ.fullBrauerAlgEquiv K c.val,
          Γ.fullBrauerAlgEquiv_mem_projCorner_of_mem_fullOrbitCosetSet K c.property⟩ := rfl

/-- Underlying algebra element of $\widetilde{\rho}_c(y)$ is $y\,\Psi_\Gamma(c)$. -/
@[simp, grind =] theorem coe_inducedProjHom_apply (U W : Γ.Polygon)
    (c : Γ.fullOrbitCosetSet K W U) (y : Γ.projSummand K U) :
    (Γ.inducedProjHom K U W c y : Γ.BrauerAlgebra K) =
      (y : Γ.BrauerAlgebra K) * Γ.fullBrauerAlgEquiv K c.val := rfl

private lemma coe_inducedProjHom_projIdem (U W : Γ.Polygon) (c : Γ.fullOrbitCosetSet K W U) :
    (Γ.inducedProjHom K U W c (Γ.projIdem K U) : Γ.BrauerAlgebra K) =
      Γ.fullBrauerAlgEquiv K c.val :=
  (Γ.coe_inducedProjHom_apply K U W c (Γ.projIdem K U)).trans
    ((Γ.mem_projCorner_iff K U W).mp
      (Γ.fullBrauerAlgEquiv_mem_projCorner_of_mem_fullOrbitCosetSet K c.property)).1

/-- Every coset-induced homomorphism $\widetilde{\rho}_c$ is radical. -/
theorem inducedProjHom_mem_radProjHom (U W : Γ.Polygon) (c : Γ.fullOrbitCosetSet K W U) :
    Γ.inducedProjHom K U W c ∈ Γ.radProjHom K U W := by
  rw [Γ.mem_radProjHom_iff_augAlgHom_eq_zero K U W, coe_inducedProjHom_projIdem]
  exact Γ.augAlgHom_fullBrauerAlgEquiv_of_mem_fullOrbitCosetSet K c.property

private lemma injective_radBasisIndex_toAlgebra (W U : Γ.Polygon) :
    Function.Injective (fun b : Γ.RadBasisIndex W U ↦ b.val.toAlgebra K) :=
  ((Γ.linearIndependent_toAlgebra K).comp
    (Subtype.val : Γ.RadBasisIndex W U → Γ.BasisIndex) Subtype.val_injective).injective

/-- Canonical bijection $\mathcal{C}(W, U) \simeq \mathcal{B}_{\mathrm{rad}}(W, U)$ induced by
$\Psi_\Gamma$ over $K$. -/
noncomputable def fullOrbitCosetSetEquivRadBasisIndex (W U : Γ.Polygon) :
    Γ.fullOrbitCosetSet K W U ≃ Γ.RadBasisIndex W U :=
  ((Γ.bijOn_fullBrauerAlgEquiv_fullOrbitCosetSet K W U).equiv _).trans
    (Equiv.ofInjective _ (by exact injective_radBasisIndex_toAlgebra K Γ W U)).symm

/-- Basis element associated to `fullOrbitCosetSetEquivRadBasisIndex c` equals $\Psi_\Gamma(c)$. -/
@[simp, grind =] theorem toAlgebra_fullOrbitCosetSetEquivRadBasisIndex (W U : Γ.Polygon)
    (c : Γ.fullOrbitCosetSet K W U) :
    (Γ.fullOrbitCosetSetEquivRadBasisIndex K W U c).val.toAlgebra K =
      Γ.fullBrauerAlgEquiv K c.val :=
  congrArg Subtype.val
    ((Equiv.ofInjective (fun b : Γ.RadBasisIndex W U ↦ b.val.toAlgebra K)
      (injective_radBasisIndex_toAlgebra K Γ W U)).apply_symm_apply
      ((Γ.bijOn_fullBrauerAlgEquiv_fullOrbitCosetSet K W U).equiv _ c))

private lemma linearIndependent_radProjHom (U W : Γ.Polygon) :
    LinearIndependent K (fun c : Γ.fullOrbitCosetSet K W U ↦
      (⟨Γ.inducedProjHom K U W c, Γ.inducedProjHom_mem_radProjHom K U W c⟩ :
        Γ.radProjHom K U W)) := by
  let f : Γ.radProjHom K U W →ₗ[K] Γ.BrauerAlgebra K :=
    (Γ.projCorner K U W).subtype.comp
      ((Γ.projHomEquivCorner K U W).toLinearMap.comp (Γ.radProjHom K U W).subtype)
  refine LinearIndependent.of_comp f ?_
  have hcomp : f ∘ (fun c : Γ.fullOrbitCosetSet K W U ↦
        (⟨Γ.inducedProjHom K U W c, Γ.inducedProjHom_mem_radProjHom K U W c⟩ :
          Γ.radProjHom K U W)) =
      (fun b : Γ.BasisIndex ↦ b.toAlgebra K) ∘
        (fun c : Γ.fullOrbitCosetSet K W U ↦ (Γ.fullOrbitCosetSetEquivRadBasisIndex K W U c).val) :=
    funext fun c ↦ (coe_inducedProjHom_projIdem K Γ U W c).trans
      (Γ.toAlgebra_fullOrbitCosetSetEquivRadBasisIndex K W U c).symm
  rw [hcomp]
  exact (Γ.linearIndependent_toAlgebra K).comp _
    (Subtype.val_injective.comp (Γ.fullOrbitCosetSetEquivRadBasisIndex K W U).injective)

private lemma span_radProjHom_eq_top (U W : Γ.Polygon) :
    Submodule.span K (Set.range fun c : Γ.fullOrbitCosetSet K W U ↦
      (⟨Γ.inducedProjHom K U W c, Γ.inducedProjHom_mem_radProjHom K U W c⟩ :
        Γ.radProjHom K U W)) = ⊤ := by
  classical
  cases nonempty_fintype H
  rw [eq_top_iff]; rintro ⟨φ, hφ⟩ _
  let a := Γ.projHomEquivCorner K U W φ
  have ha_coord := (Γ.mem_projCorner_iff_coordLinear K U W).mp a.property
  have ha_aug : Γ.augAlgHom K W a.val = 0 := (Γ.mem_radProjHom_iff_augAlgHom_eq_zero K U W).mp hφ
  let v : Γ.fullOrbitCosetSet K W U → Γ.radProjHom K U W :=
    fun c ↦ ⟨Γ.inducedProjHom K U W c, Γ.inducedProjHom_mem_radProjHom K U W c⟩
  let e := Γ.fullOrbitCosetSetEquivRadBasisIndex K W U
  have hval : ∀ b : Γ.RadBasisIndex W U,
      ((v (e.symm b)).val (Γ.projIdem K U) : Γ.BrauerAlgebra K) = b.val.toAlgebra K := fun b ↦
    (coe_inducedProjHom_projIdem K Γ U W (e.symm b)).trans
      ((Γ.toAlgebra_fullOrbitCosetSetEquivRadBasisIndex K W U (e.symm b)).symm.trans
        (by rw [e.apply_symm_apply]))
  have hsum_eq : ∑ b : Γ.RadBasisIndex W U, Γ.coordLinear K b.val a.val • v (e.symm b) =
      ⟨φ, hφ⟩ := by
    apply Subtype.ext; apply (Γ.projHomEquivCorner K U W).injective; apply Subtype.ext
    rw [coe_projHomEquivCorner_apply, Submodule.coe_sum, LinearMap.sum_apply, Submodule.coe_sum]
    simp_rw [Submodule.coe_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower, hval]
    rw [coe_projHomEquivCorner_apply]; change _ = a.val
    rw [← Γ.sum_coordLinear_smul_toAlgebra K a.val]; symm
    refine Finset.sum_bij_ne_zero (fun b _ hb0 ↦ ⟨b, ?_, ?_, ?_⟩) (fun _ _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun b _ hb0 ↦ ⟨b.val, Finset.mem_univ _, hb0, rfl⟩) (fun _ _ _ ↦ rfl)
    · intro V hV; apply hb0; by_cases hVW : V = W
      · subst hVW; rw [hV, ← augAlgHom_apply, ha_aug, zero_smul]
      · rw [ha_coord b (Or.inl (by rw [hV, BasisIndex.sourcePolygon_idem]; exact hVW)), zero_smul]
    · by_contra hne; exact hb0 (by rw [ha_coord b (Or.inl hne), zero_smul])
    · by_contra hne; exact hb0 (by rw [ha_coord b (Or.inr hne), zero_smul])
  rw [← hsum_eq]
  exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.symm b, rfl⟩)

/-- **Explicit $K$-basis $\{\widetilde{\rho}_c\}_{c \in \mathcal{C}(W, U)}$ of
$\mathrm{rad}_{\Lambda_\Gamma(K)}(P(U), P(W))$**. -/
noncomputable def radProjHomBasis (U W : Γ.Polygon) :
    Module.Basis (Γ.fullOrbitCosetSet K W U) K (Γ.radProjHom K U W) :=
  Module.Basis.mk (v := fun c ↦ ⟨Γ.inducedProjHom K U W c, Γ.inducedProjHom_mem_radProjHom K U W c⟩)
    (by exact linearIndependent_radProjHom K Γ U W) (by exact (span_radProjHom_eq_top K Γ U W).ge)

/-- Underlying homomorphism of `radProjHomBasis K U W c` is $\widetilde{\rho}_c$. -/
@[simp, grind =] theorem coe_radProjHomBasis_apply (U W : Γ.Polygon)
    (c : Γ.fullOrbitCosetSet K W U) : (Γ.radProjHomBasis K U W c :
      Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) = Γ.inducedProjHom K U W c := by
  rw [radProjHomBasis, Module.Basis.mk_apply]

/-- **Explicit $K$-basis $\{\widetilde{\rho}_c\}_{c \in \mathcal{C}(W, U)}$ of
$\mathrm{Hom}_{\Lambda_\Gamma(K)}(P(U), P(W))$ for distinct polygons $U \neq W$**. -/
noncomputable def projHomBasisOfNe {U W : Γ.Polygon} (hUW : U ≠ W) :
    Module.Basis (Γ.fullOrbitCosetSet K W U) K
      (Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) :=
  (Γ.radProjHomBasis K U W).map
    (LinearEquiv.ofTop (Γ.radProjHom K U W) (Γ.radProjHom_eq_top_of_ne K hUW))

/-- Evaluation of `projHomBasisOfNe` at $c$ equals $\widetilde{\rho}_c$. -/
@[simp, grind =] theorem coe_projHomBasisOfNe_apply {U W : Γ.Polygon} (hUW : U ≠ W)
    (c : Γ.fullOrbitCosetSet K W U) :
    Γ.projHomBasisOfNe K hUW c = Γ.inducedProjHom K U W c := by
  rw [projHomBasisOfNe, Module.Basis.map_apply, LinearEquiv.ofTop_apply, coe_radProjHomBasis_apply]

private lemma linearIndependent_projEndBasis (U : Γ.Polygon) :
    LinearIndependent K (fun x : Option (Γ.fullOrbitCosetSet K U U) ↦ x.elim
      (LinearMap.id : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U))
      (Γ.inducedProjHom K U U)) := by
  let f : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U) →ₗ[K] Γ.BrauerAlgebra K :=
    (Γ.projCorner K U U).subtype.comp (Γ.projHomEquivCorner K U U).toLinearMap
  let emb : Option (Γ.fullOrbitCosetSet K U U) → Γ.BasisIndex :=
    fun x ↦ x.elim (.idem U) fun c ↦ (Γ.fullOrbitCosetSetEquivRadBasisIndex K U U c).val
  have hemb_inj : Function.Injective emb := by
    rintro (_ | c₁) (_ | c₂) h
    · rfl
    · exact False.elim ((Γ.fullOrbitCosetSetEquivRadBasisIndex K U U c₂).property.1 U h.symm)
    · exact False.elim ((Γ.fullOrbitCosetSetEquivRadBasisIndex K U U c₁).property.1 U h)
    · exact congrArg some ((Γ.fullOrbitCosetSetEquivRadBasisIndex K U U).injective (Subtype.ext h))
  refine LinearIndependent.of_comp f ?_
  have hcomp : f ∘ (fun x : Option (Γ.fullOrbitCosetSet K U U) ↦ x.elim
        (LinearMap.id : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U))
        (Γ.inducedProjHom K U U)) = (fun b : Γ.BasisIndex ↦ b.toAlgebra K) ∘ emb := by
    funext x; cases x with
    | none => exact (BasisIndex.toAlgebra_idem K U).symm
    | some c =>
      exact (coe_inducedProjHom_projIdem K Γ U U c).trans
        (Γ.toAlgebra_fullOrbitCosetSetEquivRadBasisIndex K U U c).symm
  rw [hcomp]; exact (Γ.linearIndependent_toAlgebra K).comp emb hemb_inj

private lemma span_projEndBasis_eq_top (U : Γ.Polygon) :
    Submodule.span K (Set.range fun x : Option (Γ.fullOrbitCosetSet K U U) ↦ x.elim
      (LinearMap.id : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U))
      (Γ.inducedProjHom K U U)) = ⊤ := by
  rw [eq_top_iff]; intro φ _
  set μ : K := Γ.augAlgHom K U (φ (Γ.projIdem K U) : Γ.BrauerAlgebra K)
  set ψ : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U) := φ - μ • LinearMap.id
  have hψ_rad : ψ ∈ Γ.radProjHom K U U := by
    rw [Γ.mem_radProjHom_iff_augAlgHom_eq_zero K U U]
    change Γ.augAlgHom K U ((φ (Γ.projIdem K U) : Γ.BrauerAlgebra K) -
      μ • (Γ.projIdem K U : Γ.BrauerAlgebra K)) = 0
    rw [map_sub, map_smul, coe_projIdem, Γ.augAlgHom_vertexIdem_self K U, smul_eq_mul, mul_one,
      sub_self]
  have hψ_span : ψ ∈ Submodule.span K (Set.range fun x : Option (Γ.fullOrbitCosetSet K U U) ↦
      x.elim (LinearMap.id : Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U))
        (Γ.inducedProjHom K U U)) := by
    have hmem : (⟨ψ, hψ_rad⟩ : Γ.radProjHom K U U) ∈
        Submodule.span K (Set.range (Γ.radProjHomBasis K U U)) := by
      rw [(Γ.radProjHomBasis K U U).span_eq]; exact Submodule.mem_top
    refine Submodule.span_mono ?_
      (Submodule.apply_mem_span_image_of_mem_span (Γ.radProjHom K U U).subtype hmem)
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact ⟨some c, (Γ.coe_radProjHomBasis_apply K U U c).symm⟩
  rw [← sub_add_cancel φ (μ • LinearMap.id)]
  exact Submodule.add_mem _ hψ_span (Submodule.smul_mem _ μ (Submodule.subset_span ⟨none, rfl⟩))

/-- **Explicit $K$-basis $\{\mathrm{id}_{P(U)}\} \sqcup \{\widetilde{\rho}_c\}_{c \in
\mathcal{C}(U, U)}$ of $\mathrm{End}_{\Lambda_\Gamma(K)}(P(U))$**. -/
noncomputable def projEndBasis (U : Γ.Polygon) :
    Module.Basis (Option (Γ.fullOrbitCosetSet K U U)) K
      (Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) :=
  Module.Basis.mk (v := fun x ↦ x.elim LinearMap.id (Γ.inducedProjHom K U U))
    (by exact linearIndependent_projEndBasis K Γ U) (by exact (span_projEndBasis_eq_top K Γ U).ge)

/-- Evaluation of `projEndBasis K U` at `none` is $\mathrm{id}_{P(U)}$. -/
@[simp, grind =] theorem projEndBasis_none (U : Γ.Polygon) :
    Γ.projEndBasis K U none = LinearMap.id := by rw [projEndBasis, Module.Basis.mk_apply]; rfl

/-- Evaluation of `projEndBasis K U` at `some c` is $\widetilde{\rho}_c$. -/
@[simp, grind =] theorem projEndBasis_some (U : Γ.Polygon) (c : Γ.fullOrbitCosetSet K U U) :
    Γ.projEndBasis K U (some c) = Γ.inducedProjHom K U U c := by
  rw [projEndBasis, Module.Basis.mk_apply]; rfl
end ExplicitHomBases

/-! ### 4. Uniform Cartan Dimension Formulas -/

section CartanCombinatorics
variable {H : Type*} [Fintype H] [DecidableEq H] (Γ : BrauerConfiguration H)

private def OrbitStepFiber (h : H) (U : Γ.Polygon) : Type _ :=
  {m : ℕ // 1 ≤ m ∧ m ≤ Γ.specialCycleLength h ∧ Γ.polygonOf ((Γ.σ ^ m) h) = U}

private def OrbitPairIndex (W U : Γ.Polygon) : Type _ :=
  Σ h : {h : H // Γ.polygonOf h = W}, OrbitStepFiber Γ h.val U

private noncomputable def orbitStepFiberEquiv (h : H) (U : Γ.Polygon) :
    OrbitStepFiber Γ h U ≃ Fin (Γ.m (Γ.s h)) × {f : H // Γ.s f = Γ.s h ∧ Γ.polygonOf f = U} where
  toFun x :=
    ⟨⟨(x.val - 1) / Γ.valency (Γ.s h), div_valency_lt_m Γ h x.property.1 x.property.2.1⟩,
      ⟨(Γ.σ ^ x.val) h, Γ.s_σ_pow x.val h, x.property.2.2⟩⟩
  invFun rf :=
    let t := Γ.stepExponent h rf.2.val rf.2.property.1.symm
    ⟨rf.1.val * Γ.valency (Γ.s h) + t,
      by have := Γ.one_le_stepExponent h rf.2.val rf.2.property.1.symm; omega,
      mul_valency_add_le_specialCycleLength Γ h rf.1.isLt
        (Γ.stepExponent_le_valency h rf.2.val rf.2.property.1.symm),
      by rw [σ_pow_mul_valency_add, Γ.σ_pow_stepExponent_apply, rf.2.property.2]⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨m, hm₁, _, _⟩ := x; dsimp only
    set v := Γ.valency (Γ.s h); have hv : 0 < v := Γ.valency_pos (Γ.s h)
    have hrt : (m - 1) / v * v + ((m - 1) % v + 1) = m := by
      have hdiv := Nat.div_add_mod (m - 1) v; rw [mul_comm] at hdiv; omega
    have hstep : Γ.stepExponent h ((Γ.σ ^ m) h) (Γ.s_σ_pow m h).symm = (m - 1) % v + 1 :=
      (Γ.stepExponent_eq_iff _).mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (Nat.mod_lt (m - 1) hv),
        by rw [← σ_pow_mul_valency_add Γ h ((m - 1) / v) ((m - 1) % v + 1), hrt]⟩
    rw [hstep, hrt]
  right_inv rf := by
    obtain ⟨⟨r, _⟩, ⟨f, hsf, _⟩⟩ := rf; apply Prod.ext
    · apply Fin.ext; dsimp only; set v := Γ.valency (Γ.s h); set t := Γ.stepExponent h f hsf.symm
      have hv := Γ.valency_pos (Γ.s h); have ht₁ := Γ.one_le_stepExponent h f hsf.symm
      have ht₂ := Γ.stepExponent_le_valency h f hsf.symm
      rw [show r * v + t - 1 = (t - 1) + r * v by omega, Nat.add_mul_div_right _ _ hv,
        Nat.div_eq_of_lt (by omega), zero_add]
    · apply Subtype.ext; dsimp only; rw [σ_pow_mul_valency_add, Γ.σ_pow_stepExponent_apply]

private noncomputable def orbitPairIndexEquivSigma (W U : Γ.Polygon) :
    OrbitPairIndex Γ W U ≃ Σ h : {h : H // Γ.polygonOf h = W},
      Fin (Γ.m (Γ.s h.val)) × {f : H // Γ.s f = Γ.s h.val ∧ Γ.polygonOf f = U} :=
  Equiv.sigmaCongrRight fun h ↦ orbitStepFiberEquiv Γ h.val U

private lemma card_orbitPairIndex (W U : Γ.Polygon) [Fintype (OrbitPairIndex Γ W U)] :
    Fintype.card (OrbitPairIndex Γ W U) = ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U * Γ.occ w W := by
  classical
  have hsum1 : Fintype.card (OrbitPairIndex Γ W U) =
      ∑ h ∈ Γ.polygonFinset W, Γ.m (Γ.s h) * Γ.occ (Γ.s h) U := by
    rw [Fintype.card_congr (orbitPairIndexEquivSigma Γ W U), Fintype.card_sigma]
    have hfib : ∀ h : {h : H // Γ.polygonOf h = W},
        Fintype.card (Fin (Γ.m (Γ.s h.val)) × {f : H // Γ.s f = Γ.s h.val ∧ Γ.polygonOf f = U}) =
          Γ.m (Γ.s h.val) * Γ.occ (Γ.s h.val) U := fun h ↦ by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype,
        Γ.occ_eq_card_filter (Γ.s h.val) U]
    simp_rw [hfib]
    exact (Finset.sum_subtype (Γ.polygonFinset W) (fun _ ↦ Γ.mem_polygonFinset_iff)
      (fun h ↦ Γ.m (Γ.s h) * Γ.occ (Γ.s h) U)).symm
  rw [hsum1, ← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset Γ.Vertex))
    (g := Γ.s) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hconst : ∑ h ∈ (Γ.polygonFinset W).filter (fun h ↦ Γ.s h = w),
      Γ.m (Γ.s h) * Γ.occ (Γ.s h) U =
      ((Γ.polygonFinset W).filter (fun h ↦ Γ.s h = w)).card * (Γ.m w * Γ.occ w U) := by
    rw [Finset.sum_congr rfl fun h hh ↦ by rw [(Finset.mem_filter.mp hh).2], Finset.sum_const,
      smul_eq_mul]
  rw [hconst, show ((Γ.polygonFinset W).filter (fun h ↦ Γ.s h = w)).card = Γ.occ w W from by
    rw [Γ.occ_eq_card_filter w W]; congr 1; ext h
    simp [Finset.mem_filter, Γ.mem_polygonFinset_iff, and_comm]]; ring

private noncomputable def orbitPairIndexEquivRadBasisIndexOfNe {U W : Γ.Polygon} (hUW : U ≠ W) :
    OrbitPairIndex Γ W U ≃ Γ.RadBasisIndex W U where
  toFun x :=
    have hlt : x.2.val < Γ.specialCycleLength x.1.val :=
      lt_of_le_of_ne x.2.property.2.1 fun heq ↦ hUW <| by
        rw [← x.2.property.2.2, heq, Γ.σ_pow_specialCycleLength_apply, x.1.property]
    ⟨.properOrbit x.1.val x.2.val x.2.property.1 hlt, ⟨(fun _ hc ↦ by cases hc), x.1.property,
        x.2.property.2.2⟩⟩
  invFun
    | ⟨.idem V, hni, _, _⟩ => False.elim (hni V rfl)
    | ⟨.properOrbit h m hp hl, _, hsrc, htgt⟩ => ⟨⟨h, hsrc⟩, ⟨m, hp, hl.le, htgt⟩⟩
    | ⟨.specialCycle _, _, hsrc, htgt⟩ => False.elim (hUW (htgt.symm.trans hsrc))
  left_inv := by rintro ⟨⟨_, _⟩, ⟨_, _, _, _⟩⟩; rfl
  right_inv := by
    rintro ⟨b, hni, hsrc, htgt⟩; cases b with
    | idem V => exact False.elim (hni V rfl)
    | properOrbit _ _ _ _ => rfl
    | specialCycle _ => exact False.elim (hUW (htgt.symm.trans hsrc))

private noncomputable def radBasisIndexSelfSumEquiv (U : Γ.Polygon) :
    Γ.RadBasisIndex U U ⊕ {h : H // Γ.polygonOf h = U} ≃ OrbitPairIndex Γ U U ⊕ Unit where
  toFun
    | .inl ⟨.idem V, hni, _, _⟩ => False.elim (hni V rfl)
    | .inl ⟨.properOrbit h m hp hl, _, hsrc, htgt⟩ => .inl ⟨⟨h, hsrc⟩, ⟨m, hp, hl.le, htgt⟩⟩
    | .inl ⟨.specialCycle _, _, _, _⟩ => .inr ()
    | .inr h => .inl ⟨h, ⟨Γ.specialCycleLength h.val, Γ.specialCycleLength_pos h.val, le_rfl,
        by rw [Γ.σ_pow_specialCycleLength_apply, h.property]⟩⟩
  invFun
    | .inl ⟨h, ⟨m, hm₁, _, hmt⟩⟩ =>
      if hlt : m < Γ.specialCycleLength h.val then
        .inl ⟨.properOrbit h.val m hm₁ hlt, ⟨(fun _ hc ↦ by cases hc), h.property, hmt⟩⟩
      else .inr h
    | .inr () => .inl ⟨.specialCycle U, ⟨(fun _ hc ↦ by cases hc), rfl, rfl⟩⟩
  left_inv := by
    rintro (⟨b, hni, hsrc, _⟩ | _)
    · cases b with
      | idem V => exact False.elim (hni V rfl)
      | properOrbit _ _ _ hl => dsimp only; rw [dite_eq_left hl]
      | specialCycle _ => cases hsrc; rfl
    · dsimp only; rw [dite_eq_right (Nat.lt_irrefl _)]
  right_inv := by
    rintro (⟨h, ⟨m, _, hm₂, _⟩⟩ | ⟨⟩)
    · dsimp only; split_ifs with hlt
      · rfl
      · have heq : m = Γ.specialCycleLength h.val := by omega
        subst heq; rfl
    · rfl
end CartanCombinatorics

section CartanDimensions
variable (K : Type*) [Field K] {H : Type*} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H) [Γ.IsNondegenerate]

/-- **Off-diagonal Cartan dimension formula**: for distinct polygons $U \neq W$ in $\Gamma_1$,
$\dim_K \mathrm{Hom}_{\Lambda_\Gamma(K)}(P(U), P(W)) =
\sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{occ}(w, U)\,\mathrm{occ}(w, W)$. -/
theorem finrank_projHom_of_ne {U W : Γ.Polygon} (hUW : U ≠ W) :
    Module.finrank K (Γ.projSummand K U →ₗ[Γ.BrauerAlgebra K] Γ.projSummand K W) =
      ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U * Γ.occ w W := by
  classical
  let _ : Fintype (Γ.fullOrbitCosetSet K W U) :=
    Fintype.ofEquiv _ (Γ.fullOrbitCosetSetEquivRadBasisIndex K W U).symm
  let _ : Fintype (OrbitPairIndex Γ W U) :=
    Fintype.ofEquiv _ (orbitPairIndexEquivRadBasisIndexOfNe Γ hUW).symm
  rw [Module.finrank_eq_card_basis (Γ.projHomBasisOfNe K hUW),
    Fintype.card_congr (Γ.fullOrbitCosetSetEquivRadBasisIndex K W U),
    ← Fintype.card_congr (orbitPairIndexEquivRadBasisIndexOfNe Γ hUW), card_orbitPairIndex Γ W U]

/-- **Diagonal Cartan dimension identity (additive, subtraction-free form)**:
$\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) + \# U =
2 + \sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{occ}(w, U)^2$. -/
theorem finrank_projEnd_add_polygonSize (U : Γ.Polygon) :
    Module.finrank K (Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) + Γ.polygonSize U =
      2 + ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U ^ 2 := by
  classical
  let _ : Fintype (Γ.fullOrbitCosetSet K U U) :=
    .ofEquiv _ (Γ.fullOrbitCosetSetEquivRadBasisIndex K U U).symm
  let _ : Fintype (OrbitPairIndex Γ U U) := .ofEquiv _ (orbitPairIndexEquivSigma Γ U U).symm
  have hcard_sum := Fintype.card_congr (radBasisIndexSelfSumEquiv Γ U)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, card_orbitPairIndex Γ U U] at hcard_sum
  have hpol : Fintype.card {h : H // Γ.polygonOf h = U} = Γ.polygonSize U := by
    rw [Γ.polygonSize_def U, Γ.polygonFinset_def U, Fintype.card_subtype]
  have hsq : ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U * Γ.occ w U =
      ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [Module.finrank_eq_card_basis (Γ.projEndBasis K U), Fintype.card_option,
    Fintype.card_congr (Γ.fullOrbitCosetSetEquivRadBasisIndex K U U)]
  rw [hpol, hsq] at hcard_sum; omega

/-- **Diagonal Cartan dimension formula (guarded natural-number form)**:
$\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) =
2 + \sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{occ}(w, U)^2 - \# U$
(truncation-free by `BrauerConfiguration.polygonSize_le_sum_m_mul_occ_sq`). -/
theorem finrank_projEnd (U : Γ.Polygon) :
    Module.finrank K (Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) =
      2 + ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U ^ 2 - Γ.polygonSize U := by
  have h := Γ.finrank_projEnd_add_polygonSize K U; omega

/-- **Diagonal Cartan dimension formula in $\mathbb{Z}$**:
$\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) =
2 - \# U + \sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{occ}(w, U)^2$. -/
theorem finrank_projEnd_int (U : Γ.Polygon) :
    (Module.finrank K (Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) : ℤ) =
      2 - (Γ.polygonSize U : ℤ) + ∑ w : Γ.Vertex, (Γ.m w : ℤ) * (Γ.occ w U : ℤ) ^ 2 := by
  have h := congrArg (Nat.cast (R := ℤ)) (Γ.finrank_projEnd_add_polygonSize K U)
  push_cast at h; omega

/-- **Edge Cartan dimension formula**: whenever $U \in \Gamma_1$ is an edge ($\# U = 2$),
$\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) =
\sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{occ}(w, U)^2$. -/
theorem finrank_projEnd_of_isEdge (U : Γ.Polygon) (hU : Γ.IsEdge U) :
    Module.finrank K (Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) =
      ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U ^ 2 := by
  have h := Γ.finrank_projEnd_add_polygonSize K U; rw [(Γ.isEdge_iff U).mp hU] at h; omega
end CartanDimensions

section BrauerGraphCartanDimension
variable (K : Type*) [Field K] {H : Type*} [Fintype H] [DecidableEq H]
  (Γ : BrauerConfiguration H) [Γ.IsBrauerGraph]

/-- **Brauer graph Cartan dimension formula**: for every edge $U \in \Gamma_1$ of a Brauer graph
$\Gamma$, $\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) =
\sum_{w \in \Gamma_0} \mathfrak{m}(w)\,\mathrm{occ}(w, U)^2$. -/
theorem finrank_projEnd_of_isBrauerGraph (U : Γ.Polygon) :
    Module.finrank K (Module.End (Γ.BrauerAlgebra K) (Γ.projSummand K U)) =
      ∑ w : Γ.Vertex, Γ.m w * Γ.occ w U ^ 2 :=
  Γ.finrank_projEnd_of_isEdge K U (Γ.isEdge_of_isBrauerGraph U)
end BrauerGraphCartanDimension

/-! ### 5. Concrete Cartan Dimension Witnesses -/

section ConcreteWitnesses

private lemma doubleEdge_vertex_univ : (Finset.univ : Finset doubleEdgeBrauerGraph.Vertex) =
    {doubleEdgeBrauerGraph.s 0, doubleEdgeBrauerGraph.s 1} := by
  ext w; obtain ⟨h, rfl⟩ := doubleEdgeBrauerGraph.s_surjective w
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff,
    doubleEdgeBrauerGraph_s_eq_iff]; fin_cases h <;> decide

private lemma doubleEdge_occ_eq (a b c : Fin 4) (hc : ∀ h : Fin 4,
    (a = h ∨ a = (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) h) ∧
    (b = h ∨ b = (Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) h) ↔ h = c) :
    doubleEdgeBrauerGraph.occ (doubleEdgeBrauerGraph.s a) (doubleEdgeBrauerGraph.polygonOf b) =
      1 := by
  classical
  rw [doubleEdgeBrauerGraph.occ_eq_card_filter, show Finset.univ.filter _ = {c} from by
    ext h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      doubleEdgeBrauerGraph_s_eq_iff, doubleEdgeBrauerGraph_polygonOf_eq_iff]
    exact hc h, Finset.card_singleton]

private lemma singleVertex_sum_m_occ_sq {H : Type*} [Fintype H] [DecidableEq H]
    (Γ : BrauerConfiguration H) (h₀ : H) (hs : ∀ h : H, Γ.s h = Γ.s h₀)
    (hp : ∀ h : H, Γ.polygonOf h = Γ.polygonOf h₀) :
    ∑ w : Γ.Vertex, Γ.m w * Γ.occ w (Γ.polygonOf h₀) ^ 2 =
      Γ.m (Γ.s h₀) * (Fintype.card H) ^ 2 := by
  classical
  have huniv : (Finset.univ : Finset Γ.Vertex) = {Γ.s h₀} := by
    ext w; obtain ⟨h, rfl⟩ := Γ.s_surjective w; simp [hs h]
  rw [huniv, Finset.sum_singleton, Γ.occ_eq_card_filter,
    show Finset.univ.filter _ = Finset.univ from
      Finset.filter_true_of_mem fun h _ ↦ ⟨hs h, hp h⟩, Finset.card_univ]

/-- Concrete off-diagonal Cartan witness on `doubleEdgeBrauerGraph`: for $U = [0] \neq [2] = W$,
$\dim_K \mathrm{Hom}_{\Lambda_\Gamma(K)}(P(U), P(W)) = 2$ over any field $K$. -/
theorem finrank_projHom_doubleEdgeBrauerGraph (K : Type*) [Field K] :
    Module.finrank K
      (doubleEdgeBrauerGraph.projSummand K (doubleEdgeBrauerGraph.polygonOf 0) →ₗ[
        doubleEdgeBrauerGraph.BrauerAlgebra K]
      doubleEdgeBrauerGraph.projSummand K (doubleEdgeBrauerGraph.polygonOf 2)) = 2 := by
  have hpne : doubleEdgeBrauerGraph.polygonOf 0 ≠ doubleEdgeBrauerGraph.polygonOf 2 := by
    rw [ne_eq, doubleEdgeBrauerGraph_polygonOf_eq_iff]; decide
  have hsne : doubleEdgeBrauerGraph.s 0 ≠ doubleEdgeBrauerGraph.s 1 :=
    by rw [ne_eq, doubleEdgeBrauerGraph_s_eq_iff]; decide
  rw [doubleEdgeBrauerGraph.finrank_projHom_of_ne K hpne, doubleEdge_vertex_univ,
    Finset.sum_pair hsne, doubleEdgeBrauerGraph.m_eq_one_of_isMultiplicityFree,
    doubleEdgeBrauerGraph.m_eq_one_of_isMultiplicityFree,
    doubleEdge_occ_eq 0 0 0 (by decide), doubleEdge_occ_eq 0 2 2 (by decide),
    doubleEdge_occ_eq 1 0 1 (by decide), doubleEdge_occ_eq 1 2 3 (by decide)]

/-- Concrete diagonal Cartan witness on `doubleEdgeBrauerGraph`: for $U = [0]$,
$\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) = 2$ over any field $K$. -/
theorem finrank_projEnd_doubleEdgeBrauerGraph (K : Type*) [Field K] :
    Module.finrank K
      (Module.End (doubleEdgeBrauerGraph.BrauerAlgebra K)
        (doubleEdgeBrauerGraph.projSummand K (doubleEdgeBrauerGraph.polygonOf 0))) = 2 := by
  have hsne : doubleEdgeBrauerGraph.s 0 ≠ doubleEdgeBrauerGraph.s 1 := by
    rw [ne_eq, doubleEdgeBrauerGraph_s_eq_iff]; decide
  rw [doubleEdgeBrauerGraph.finrank_projEnd_of_isBrauerGraph K, doubleEdge_vertex_univ,
    Finset.sum_pair hsne, doubleEdgeBrauerGraph.m_eq_one_of_isMultiplicityFree,
    doubleEdgeBrauerGraph.m_eq_one_of_isMultiplicityFree,
    doubleEdge_occ_eq 0 0 0 (by decide),
    doubleEdge_occ_eq 1 0 1 (by decide)]; norm_num

/-- Concrete self-folded edge Cartan witness on `loopBrauerGraph`: over any field $K$,
$\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) = 4$. -/
theorem finrank_projEnd_loopBrauerGraph (K : Type*) [Field K] :
    Module.finrank K
      (Module.End (loopBrauerGraph.BrauerAlgebra K)
        (loopBrauerGraph.projSummand K (loopBrauerGraph.polygonOf 0))) = 4 := by
  rw [loopBrauerGraph.finrank_projEnd_of_isBrauerGraph K,
    singleVertex_sum_m_occ_sq loopBrauerGraph 0 loopBrauerGraph_s_eq loopBrauerGraph_polygonOf_eq,
    loopBrauerGraph_m, Fintype.card_fin]; norm_num

/-- Concrete non-edge ($3$-gon) Cartan witness on `triangleBrauerConfig`: over any field $K$,
$\dim_K \mathrm{End}_{\Lambda_\Gamma(K)}(P(U)) = 2 - 3 + 1 \cdot 3^2 = 8$. -/
theorem finrank_projEnd_triangleBrauerConfig (K : Type*) [Field K] :
    Module.finrank K
      (Module.End (triangleBrauerConfig.BrauerAlgebra K)
        (triangleBrauerConfig.projSummand K (triangleBrauerConfig.polygonOf 0))) = 8 := by
  have hsz : triangleBrauerConfig.polygonSize (triangleBrauerConfig.polygonOf 0) = 3 :=
    isNGon_three_triangleBrauerConfig
  rw [triangleBrauerConfig.finrank_projEnd K,
    singleVertex_sum_m_occ_sq triangleBrauerConfig 0 triangleBrauerConfig_s_eq
      (fun _ ↦ (triangleBrauerConfig.polygonOf_eq_iff).mpr trivial),
    triangleBrauerConfig_m, Fintype.card_fin, hsz]; norm_num
end ConcreteWitnesses

end BrauerConfiguration
