module

public import PaperLib.Analysis.OperatorSpace.KadisonSchwarz
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Topology.Algebra.Star.Unitary
public import TauCeti.Analysis.CStarAlgebra.Quotient

import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Connected Unitary Subgroup $\mathcal{U}_0(A)$, Quotient Lifting, and Whitehead's Lemma

This module develops the topological and algebraic group theory of the identity path component
$\mathcal{U}_0(A) \subseteq \mathcal{U}(A)$ (via Mathlib's `Subgroup.pathComponentOne (unitary A)`)
and component group $\pi_0(\mathcal{U}(A)) = \mathcal{U}(A) / \mathcal{U}_0(A)$ of a unital complex
$C^*$-algebra $A$: functoriality and homotopy invariance under unital $*$-homomorphisms, surjective
unitary lifting $\varphi(\mathcal{U}_0(A)) = \mathcal{U}_0(B)$ (with specialization to Calkin/ideal
quotients $A / I$), $2 \times 2$ diagonal stabilization, and Whitehead's unitary rotation and
commutator homotopies in $M_2(A)$.

## Main declarations

- `Unitary.ComponentGroup`: quotient group $\pi_0(\mathcal{U}(A)) = \mathcal{U}(A) /
  \mathcal{U}_0(A)$ modulo Mathlib's `Subgroup.pathComponentOne (unitary A)`.
- `Unitary.mapStarAlgHom`, `Unitary.componentGroupMap`,
  `Unitary.componentGroupMap_eq_of_homotopy`, `Unitary.map_pathComponentOne_of_surjective`,
  `Unitary.exists_mem_pathComponentOne_map_eq_of_surjective`,
  `TwoSidedIdeal.Quotient.exists_mem_pathComponentOne_mk_eq`: functoriality (via `Unitary.map` and
  `StarMonoidHom.ofClass`), homotopy invariance, and surjective unitary lifting.
- `Unitary.diagTwo`, `Unitary.coe_diagTwo`, `Unitary.diagTwoHom`, `Unitary.whiteheadRotation`,
  `Unitary.whiteheadRotationPath`, `Unitary.diagTwoStarPath`,
  `Unitary.diagTwo_star_mem_pathComponentOne`, `Unitary.mk_diagTwo_eq_mk_diagTwo_mul_one`,
  `Unitary.mk_diagTwo_eq_mk_diagTwo_mul_comm_one`, `Unitary.stabilizeComponentGroup`,
  `Unitary.stabilizeComponentGroup_mul_comm`: $2 \times 2$ diagonal unitaries and Whitehead's
  lemma.
-/

@[expose] public section

open scoped CStarAlgebra

/-! ### Connected Unitary Subgroup $\mathcal{U}_0(A)$, Quotient Lifting, and Whitehead's Lemma -/

namespace Unitary

section ComponentGroupDef
variable (A : Type*) [CStarAlgebra A]

/-- Unitary component group $\pi_0(\mathcal{U}(A)) = \mathcal{U}(A) / \mathcal{U}_0(A)$ of a unital
$C^*$-algebra $A$. -/
abbrev ComponentGroup : Type _ := unitary A ⧸ Subgroup.pathComponentOne (unitary A)

/-- Definitional unfolding of `Unitary.ComponentGroup`. -/
lemma componentGroup_def :
    ComponentGroup A = (unitary A ⧸ Subgroup.pathComponentOne (unitary A)) := rfl

end ComponentGroupDef

section PathComponentOne
variable {A B C : Type*} [CStarAlgebra A] [CStarAlgebra B] [CStarAlgebra C]

/-- Group homomorphism $\mathcal{U}(A) \to \mathcal{U}(B)$ induced by a unital $*$-algebra
homomorphism $\varphi \colon A \to B$, defined via `Unitary.map` and `StarMonoidHom.ofClass`. -/
def mapStarAlgHom (φ : A →⋆ₐ[ℂ] B) : unitary A →* unitary B :=
  (Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom

/-- Definitional unfolding of `Unitary.mapStarAlgHom`. -/
lemma mapStarAlgHom_def (φ : A →⋆ₐ[ℂ] B) :
    mapStarAlgHom φ = (Unitary.map (StarMonoidHom.ofClass φ)).toMonoidHom := rfl

/-- Coercion of `Unitary.mapStarAlgHom φ u` to $B$ equals `φ (u : A)`. -/
@[simp, grind =]
lemma coe_mapStarAlgHom (φ : A →⋆ₐ[ℂ] B) (u : unitary A) :
    (mapStarAlgHom φ u : B) = φ (u : A) := rfl

/-- `Unitary.mapStarAlgHom φ` preserves the unitary adjoint. -/
@[simp, grind =]
lemma mapStarAlgHom_star (φ : A →⋆ₐ[ℂ] B) (u : unitary A) :
    mapStarAlgHom φ (star u) = star (mapStarAlgHom φ u) :=
  Subtype.ext (map_star φ (u : A))

/-- `Unitary.mapStarAlgHom` sends the identity $*$-homomorphism to the identity on `unitary A`. -/
@[simp, grind =]
lemma mapStarAlgHom_id : mapStarAlgHom (StarAlgHom.id ℂ A) = MonoidHom.id (unitary A) := by ext; rfl

/-- `Unitary.mapStarAlgHom` is functorial with respect to composition of unital $*$-homomorphisms.
-/
@[simp, grind =]
lemma mapStarAlgHom_comp (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) :
    mapStarAlgHom (ψ.comp φ) = (mapStarAlgHom ψ).comp (mapStarAlgHom φ) := by ext; rfl

/-- Every unital $*$-homomorphism between $C^*$-algebras induces a norm-continuous group
homomorphism on unitary groups. -/
theorem continuous_mapStarAlgHom (φ : A →⋆ₐ[ℂ] B) : Continuous (mapStarAlgHom φ) :=
  continuous_induced_rng.mpr ((map_continuous φ).comp continuous_subtypeVal)

/-- Every unital $*$-homomorphism $\varphi \colon A \to B$ maps $\mathcal{U}_0(A)$ into
$\mathcal{U}_0(B)$. -/
theorem mapStarAlgHom_mem_pathComponentOne (φ : A →⋆ₐ[ℂ] B) {u : unitary A}
    (hu : u ∈ Subgroup.pathComponentOne (unitary A)) :
    mapStarAlgHom φ u ∈ Subgroup.pathComponentOne (unitary B) := by
  change Joined (1 : unitary B) (mapStarAlgHom φ u)
  rw [← map_one (mapStarAlgHom φ)]
  exact Joined.map hu (continuous_mapStarAlgHom φ)

/-- Induced group homomorphism $\varphi_* \colon \mathcal{U}(A) / \mathcal{U}_0(A) \to
\mathcal{U}(B) / \mathcal{U}_0(B)$ on unitary component groups. -/
def componentGroupMap (φ : A →⋆ₐ[ℂ] B) :
    ComponentGroup A →* ComponentGroup B :=
  QuotientGroup.map (Subgroup.pathComponentOne (unitary A)) (Subgroup.pathComponentOne (unitary B))
    (mapStarAlgHom φ) (fun _ hu ↦ mapStarAlgHom_mem_pathComponentOne φ hu)

/-- Definitional unfolding of `Unitary.componentGroupMap`. -/
lemma componentGroupMap_def (φ : A →⋆ₐ[ℂ] B) :
    componentGroupMap φ =
      QuotientGroup.map (Subgroup.pathComponentOne (unitary A))
        (Subgroup.pathComponentOne (unitary B)) (mapStarAlgHom φ)
        (fun _ hu ↦ mapStarAlgHom_mem_pathComponentOne φ hu) := rfl

/-- Action of `Unitary.componentGroupMap φ` on a coset `QuotientGroup.mk u`. -/
@[simp, grind =]
lemma componentGroupMap_mk (φ : A →⋆ₐ[ℂ] B) (u : unitary A) :
    componentGroupMap φ (QuotientGroup.mk u) = QuotientGroup.mk (mapStarAlgHom φ u) := rfl

/-- Functoriality of `Unitary.componentGroupMap` on the identity $*$-homomorphism. -/
@[simp, grind =]
theorem componentGroupMap_id :
    componentGroupMap (StarAlgHom.id ℂ A) = MonoidHom.id (ComponentGroup A) := by
  apply MonoidHom.ext; intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Functoriality of `Unitary.componentGroupMap` under composition of unital $*$-homomorphisms. -/
@[simp, grind =]
theorem componentGroupMap_comp (ψ : B →⋆ₐ[ℂ] C) (φ : A →⋆ₐ[ℂ] B) :
    componentGroupMap (ψ.comp φ) = (componentGroupMap ψ).comp (componentGroupMap φ) := by
  apply MonoidHom.ext; intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

/-- Homotopy invariance of the induced map on $\mathcal{U}(-) / \mathcal{U}_0(-)$: if
$t \mapsto \varphi_t$ ($t \in [0, 1]$) is a pointwise norm-continuous path of unital
$*$-homomorphisms $A \to B$, then $(\varphi_0)_* = (\varphi_1)_*$. -/
theorem componentGroupMap_eq_of_homotopy {φ : unitInterval → (A →⋆ₐ[ℂ] B)}
    (hcont : ∀ a : A, Continuous fun t ↦ φ t a) :
    componentGroupMap (φ 0) = componentGroupMap (φ 1) := by
  apply MonoidHom.ext; intro x
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  rw [componentGroupMap_mk, componentGroupMap_mk, QuotientGroup.eq]
  have hpath : Joined (mapStarAlgHom (φ 0) u) (mapStarAlgHom (φ 1) u) :=
    ⟨{ toFun := fun t ↦ mapStarAlgHom (φ t) u
       continuous_toFun := continuous_induced_rng.mpr (hcont (u : A))
       source' := rfl
       target' := rfl }⟩
  have hmul : Joined ((mapStarAlgHom (φ 0) u)⁻¹ * mapStarAlgHom (φ 0) u)
      ((mapStarAlgHom (φ 0) u)⁻¹ * mapStarAlgHom (φ 1) u) :=
    (Joined.refl _).mul hpath
  rwa [inv_mul_cancel] at hmul

/-- Unital $*$-homomorphisms commute with `selfAdjoint.expUnitary`. -/
@[simp, grind =]
theorem mapStarAlgHom_expUnitary (φ : A →⋆ₐ[ℂ] B) (x : selfAdjoint A) :
    mapStarAlgHom φ (selfAdjoint.expUnitary x) =
      selfAdjoint.expUnitary ⟨φ x, x.property.map φ⟩ := by
  ext
  change φ (NormedSpace.exp (Complex.I • (x : A))) = NormedSpace.exp (Complex.I • φ (x : A))
  rw [← map_smul φ Complex.I (x : A)]
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  let +nondep : NormedAlgebra ℚ B := .restrictScalars ℚ ℂ B
  exact NormedSpace.map_exp φ.toRingHom (map_continuous φ) (Complex.I • (x : A))

/-- **Unitary lifting from quotients**: if $\varphi \colon A \to B$ is a surjective unital
$*$-homomorphism between unital $C^*$-algebras, then $\varphi(\mathcal{U}_0(A)) = \mathcal{U}_0(B)$.
-/
theorem map_pathComponentOne_of_surjective {φ : A →⋆ₐ[ℂ] B} (hφ : Function.Surjective φ) :
    (Subgroup.pathComponentOne (unitary A)).map (mapStarAlgHom φ) =
      Subgroup.pathComponentOne (unitary B) := by
  ext v
  simp only [Subgroup.mem_map]
  refine ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ mapStarAlgHom_mem_pathComponentOne φ hu, fun hv ↦ ?_⟩
  obtain ⟨l, rfl⟩ := mem_pathComponentOne_iff.mp hv
  have hlift_sa : ∀ y : selfAdjoint B, ∃ x : selfAdjoint A, φ x = y := fun y ↦ by
    obtain ⟨z, hz⟩ := hφ (y : B)
    refine ⟨selfAdjointPart ℝ z, ?_⟩
    rw [selfAdjointPart_apply_coe, LinearMapClass.map_smul_of_tower φ, map_add, map_star,
      hz, ← selfAdjointPart_apply_coe ℝ, y.property.coe_selfAdjointPart_apply ℝ]
  choose f hf using hlift_sa
  refine ⟨(l.map fun y ↦ selfAdjoint.expUnitary (f y)).prod, ?_, ?_⟩
  · exact mem_pathComponentOne_iff.mpr ⟨l.map f, by rw [List.map_map]; rfl⟩
  · rw [map_list_prod, List.map_map]
    congr 1
    refine List.map_congr_left fun y _ ↦ ?_
    simp only [Function.comp_apply, mapStarAlgHom_expUnitary]
    congr 1; ext; exact hf y

/-- Elementwise form of unitary lifting: if $\varphi \colon A \to B$ is surjective, every
$v \in \mathcal{U}_0(B)$ lifts to $u \in \mathcal{U}_0(A)$ with $\varphi(u) = v$. -/
theorem exists_mem_pathComponentOne_map_eq_of_surjective {φ : A →⋆ₐ[ℂ] B}
    (hφ : Function.Surjective φ) {v : unitary B} (hv : v ∈ Subgroup.pathComponentOne (unitary B)) :
    ∃ u ∈ Subgroup.pathComponentOne (unitary A), mapStarAlgHom φ u = v := by
  rw [← map_pathComponentOne_of_surjective hφ] at hv
  exact Subgroup.mem_map.mp hv

end PathComponentOne
end Unitary

namespace TwoSidedIdeal.Quotient
variable {A : Type*} [CStarAlgebra A] (I : TwoSidedIdeal A) [IsClosed (I : Set A)]

/-- Every unitary in $\mathcal{U}_0(A / I)$ for a closed two-sided ideal $I \triangleleft A$ lifts
to a unitary in $\mathcal{U}_0(A)$. -/
theorem exists_mem_pathComponentOne_mk_eq {v : unitary (A ⧸ I)}
    (hv : v ∈ Subgroup.pathComponentOne (unitary (A ⧸ I))) :
    ∃ u ∈ Subgroup.pathComponentOne (unitary A),
      Unitary.mapStarAlgHom (mkUnitalStarAlgHom I) u = v :=
  Unitary.exists_mem_pathComponentOne_map_eq_of_surjective (mkUnitalStarAlgHom_surjective I) hv

end TwoSidedIdeal.Quotient

/-! ### Diagonal $2 \times 2$ Unitaries and Whitehead's Lemma -/

namespace Unitary

section DiagTwo
variable {A : Type*}

/-- The $2 \times 2$ diagonal unitary $\mathrm{diag}_2(u, v) \in \mathcal{U}(M_2(A))$ with diagonal
entries $u, v \in \mathcal{U}(A)$. -/
def diagTwo [Ring A] [StarRing A] (u v : unitary A) : unitary (CStarMatrix (Fin 2) (Fin 2) A) :=
  ⟨CStarMatrix.twoByTwo (u : A) 0 0 (v : A), by
    rw [mem_iff, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul, CStarMatrix.twoByTwo_mul,
      ← CStarMatrix.twoByTwo_one]
    simp⟩

/-- Coercion of `Unitary.diagTwo u v` to `CStarMatrix (Fin 2) (Fin 2) A`. -/
@[simp, grind =]
theorem coe_diagTwo [Ring A] [StarRing A] (u v : unitary A) :
    (diagTwo u v : CStarMatrix (Fin 2) (Fin 2) A) = CStarMatrix.twoByTwo (u : A) 0 0 (v : A) := rfl

/-- Upper-left $(0, 0)$ entry of `Unitary.diagTwo u v`. -/
lemma diagTwo_apply_zero_zero [Ring A] [StarRing A] (u v : unitary A) :
    (diagTwo u v : CStarMatrix (Fin 2) (Fin 2) A) 0 0 = (u : A) := rfl

/-- Upper-right $(0, 1)$ entry of `Unitary.diagTwo u v`. -/
lemma diagTwo_apply_zero_one [Ring A] [StarRing A] (u v : unitary A) :
    (diagTwo u v : CStarMatrix (Fin 2) (Fin 2) A) 0 1 = 0 := rfl

/-- Lower-left $(1, 0)$ entry of `Unitary.diagTwo u v`. -/
lemma diagTwo_apply_one_zero [Ring A] [StarRing A] (u v : unitary A) :
    (diagTwo u v : CStarMatrix (Fin 2) (Fin 2) A) 1 0 = 0 := rfl

/-- Lower-right $(1, 1)$ entry of `Unitary.diagTwo u v`. -/
lemma diagTwo_apply_one_one [Ring A] [StarRing A] (u v : unitary A) :
    (diagTwo u v : CStarMatrix (Fin 2) (Fin 2) A) 1 1 = (v : A) := rfl

/-- `Unitary.diagTwo 1 1` is the identity unitary in $M_2(A)$. -/
@[simp, grind =]
lemma diagTwo_one_one [Ring A] [StarRing A] :
    diagTwo (1 : unitary A) (1 : unitary A) = 1 :=
  Subtype.ext (by simp)

/-- `Unitary.diagTwo` multiplies entrywise along the diagonal. -/
@[simp, grind =]
lemma diagTwo_mul [Ring A] [StarRing A] (u₁ v₁ u₂ v₂ : unitary A) :
    diagTwo (u₁ * u₂) (v₁ * v₂) = diagTwo u₁ v₁ * diagTwo u₂ v₂ :=
  Subtype.ext (by simp)

/-- `Unitary.diagTwo` commutes with the unitary adjoint. -/
@[simp, grind =]
lemma diagTwo_star [Ring A] [StarRing A] (u v : unitary A) :
    diagTwo (star u) (star v) = star (diagTwo u v) :=
  Subtype.ext (by simp)

/-- Upper-left stabilization homomorphism $u \mapsto \mathrm{diag}_2(u, 1)$ from $\mathcal{U}(A)$
to $\mathcal{U}(M_2(A))$. -/
def diagTwoHom (A : Type*) [Ring A] [StarRing A] :
    unitary A →* unitary (CStarMatrix (Fin 2) (Fin 2) A) where
  toFun u := diagTwo u 1
  map_one' := diagTwo_one_one
  map_mul' u v := by rw [← diagTwo_mul, mul_one]

/-- Definitional unfolding of `Unitary.diagTwoHom`. -/
lemma diagTwoHom_def (A : Type*) [Ring A] [StarRing A] :
    diagTwoHom A =
      { toFun := fun u ↦ diagTwo u 1
        map_one' := diagTwo_one_one
        map_mul' := fun u v ↦ by rw [← diagTwo_mul, mul_one] } := rfl

/-- Evaluation formula for `Unitary.diagTwoHom`: `diagTwoHom A u = diagTwo u 1`. -/
@[simp, grind =]
lemma diagTwoHom_apply [Ring A] [StarRing A] (u : unitary A) : diagTwoHom A u = diagTwo u 1 := rfl

end DiagTwo

section WhiteheadAlgebraic
variable (A : Type*) [CStarAlgebra A]

/-- Underlying $2 \times 2$ rotation matrix in $M_2(A)$ with diagonal entries $\cos(\pi t / 2) 1$
and off-diagonal entries $\mp \sin(\pi t / 2) 1$. -/
noncomputable def whiteheadRotationMatrix (t : ℝ) : CStarMatrix (Fin 2) (Fin 2) A :=
  CStarMatrix.twoByTwo
    (Real.cos (Real.pi * t / 2) • (1 : A)) (-(Real.sin (Real.pi * t / 2) • (1 : A)))
    (Real.sin (Real.pi * t / 2) • (1 : A)) (Real.cos (Real.pi * t / 2) • (1 : A))

/-- Definitional unfolding of `Unitary.whiteheadRotationMatrix`. -/
lemma whiteheadRotationMatrix_def (t : ℝ) :
    whiteheadRotationMatrix A t =
      CStarMatrix.twoByTwo
        (Real.cos (Real.pi * t / 2) • (1 : A)) (-(Real.sin (Real.pi * t / 2) • (1 : A)))
        (Real.sin (Real.pi * t / 2) • (1 : A)) (Real.cos (Real.pi * t / 2) • (1 : A)) := rfl

/-- Whitehead's $2 \times 2$ rotation matrix is unitary for every $t \in \mathbb{R}$. -/
theorem whiteheadRotationMatrix_mem_unitary (t : ℝ) :
    whiteheadRotationMatrix A t ∈ unitary (CStarMatrix (Fin 2) (Fin 2) A) := by
  rw [whiteheadRotationMatrix_def, mem_iff, CStarMatrix.star_twoByTwo, CStarMatrix.twoByTwo_mul,
    CStarMatrix.twoByTwo_mul, ← CStarMatrix.twoByTwo_one]
  set c : ℝ := Real.cos (Real.pi * t / 2)
  set s : ℝ := Real.sin (Real.pi * t / 2)
  have htrig : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have hc : star (c • (1 : A)) = c • 1 := by rw [star_smul, star_trivial, star_one]
  have hs : star (s • (1 : A)) = s • 1 := by rw [star_smul, star_trivial, star_one]
  have hns : star (-(s • (1 : A))) = -(s • 1) := by rw [star_neg, hs]
  rw [hc, hs, hns]
  have hcc_ss : (c • (1 : A)) * (c • 1) + (s • 1) * (s • 1) = 1 := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_one, ← add_smul, ← sq, ← sq, htrig, one_smul]
  have hss_cc : (s • (1 : A)) * (s • 1) + (c • 1) * (c • 1) = 1 := by rw [add_comm, hcc_ss]
  have hcs : (c • (1 : A)) * (s • 1) = (s • 1) * (c • 1) := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm c s]
  refine ⟨?_, ?_⟩ <;> simp only [mul_neg, neg_mul, neg_neg, hcc_ss, hss_cc, hcs,
    add_neg_cancel, neg_add_cancel]

/-- Whitehead's $2 \times 2$ unitary rotation family $R(t) \in \mathcal{U}(M_2(A))$ with diagonal
entries $\cos(\pi t / 2) 1$ and off-diagonal entries $\mp \sin(\pi t / 2) 1$. -/
noncomputable def whiteheadRotation (t : ℝ) : unitary (CStarMatrix (Fin 2) (Fin 2) A) :=
  ⟨whiteheadRotationMatrix A t, whiteheadRotationMatrix_mem_unitary A t⟩

/-- Definitional unfolding of `Unitary.whiteheadRotation`. -/
lemma whiteheadRotation_def (t : ℝ) :
    whiteheadRotation A t =
      ⟨whiteheadRotationMatrix A t, whiteheadRotationMatrix_mem_unitary A t⟩ := rfl

/-- Upper-left $(0, 0)$ entry of `Unitary.whiteheadRotation A t`. -/
@[simp, grind =]
lemma whiteheadRotation_apply_zero_zero (t : ℝ) :
    (whiteheadRotation A t : CStarMatrix (Fin 2) (Fin 2) A) 0 0 =
      Real.cos (Real.pi * t / 2) • (1 : A) := rfl

/-- Upper-right $(0, 1)$ entry of `Unitary.whiteheadRotation A t`. -/
@[simp, grind =]
lemma whiteheadRotation_apply_zero_one (t : ℝ) :
    (whiteheadRotation A t : CStarMatrix (Fin 2) (Fin 2) A) 0 1 =
      -(Real.sin (Real.pi * t / 2) • (1 : A)) := rfl

/-- Lower-left $(1, 0)$ entry of `Unitary.whiteheadRotation A t`. -/
@[simp, grind =]
lemma whiteheadRotation_apply_one_zero (t : ℝ) :
    (whiteheadRotation A t : CStarMatrix (Fin 2) (Fin 2) A) 1 0 =
      Real.sin (Real.pi * t / 2) • (1 : A) := rfl

/-- Lower-right $(1, 1)$ entry of `Unitary.whiteheadRotation A t`. -/
@[simp, grind =]
lemma whiteheadRotation_apply_one_one (t : ℝ) :
    (whiteheadRotation A t : CStarMatrix (Fin 2) (Fin 2) A) 1 1 =
      Real.cos (Real.pi * t / 2) • (1 : A) := rfl

/-- At $t = 0$, Whitehead's rotation matrix equals $1 \in \mathcal{U}(M_2(A))$. -/
@[simp, grind =]
theorem whiteheadRotation_zero : whiteheadRotation A 0 = 1 := by
  apply Subtype.ext
  change whiteheadRotationMatrix A 0 = 1
  rw [whiteheadRotationMatrix_def, mul_zero, zero_div, Real.cos_zero, Real.sin_zero,
    one_smul, zero_smul, neg_zero, CStarMatrix.twoByTwo_one]

private lemma coe_whiteheadRotation_one :
    (whiteheadRotation A 1 : CStarMatrix (Fin 2) (Fin 2) A) =
      CStarMatrix.twoByTwo 0 (-1) 1 0 := by
  change whiteheadRotationMatrix A 1 = CStarMatrix.twoByTwo 0 (-1) 1 0
  rw [whiteheadRotationMatrix_def, mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two,
    zero_smul, one_smul]

/-- Whitehead's rotation family $t \mapsto R(t) \in \mathcal{U}(M_2(A))$ is continuous. -/
@[fun_prop]
theorem continuous_whiteheadRotation : Continuous (whiteheadRotation A) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (whiteheadRotationMatrix A)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).smul
      continuous_const
  · exact ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).smul
      continuous_const).neg
  · exact (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).smul
      continuous_const
  · exact (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).smul
      continuous_const

/-- Upper-left stabilization $u \mapsto \mathrm{diag}_2(u, 1)$ is continuous. -/
theorem continuous_diagTwoHom : Continuous (diagTwoHom A) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun u : unitary A ↦ (diagTwo u 1 : CStarMatrix (Fin 2) (Fin 2) A)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact continuous_subtypeVal
  all_goals exact continuous_const

/-- Continuous path $t \mapsto R(t)$ ($t \in [0, 1]$) in $\mathcal{U}(M_2(A))$ from $1$ to $R(1)$.
-/
noncomputable def whiteheadRotationPath :
    Path (1 : unitary (CStarMatrix (Fin 2) (Fin 2) A)) (whiteheadRotation A 1) where
  toFun t := whiteheadRotation A (t : ℝ)
  continuous_toFun := (continuous_whiteheadRotation A).comp continuous_subtypeVal
  source' := by simp
  target' := by simp

/-- Evaluation formula for `Unitary.whiteheadRotationPath` at $t \in [0, 1]$. -/
@[simp, grind =]
lemma whiteheadRotationPath_apply (t : unitInterval) :
    whiteheadRotationPath A t = whiteheadRotation A (t : ℝ) := rfl

end WhiteheadAlgebraic

section WhiteheadTopology
variable (A : Type*) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The $90^\circ$ rotation matrix $R(1)$ belongs to $\mathcal{U}_0(M_2(A))$. -/
theorem whiteheadRotation_one_mem_pathComponentOne :
    whiteheadRotation A 1 ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 2) (Fin 2) A)) :=
  ⟨whiteheadRotationPath A⟩

variable {A}

/-- Explicit commutator path $\gamma_u(t) = \mathrm{diag}_2(u, 1)\,R(t)\,\mathrm{diag}_2(u^*, 1)\,
R(t)^*$ in $\mathcal{U}(M_2(A))$ from $1$ to $\mathrm{diag}_2(u, u^*)$. -/
noncomputable def diagTwoStarPath (u : unitary A) :
    Path (1 : unitary (CStarMatrix (Fin 2) (Fin 2) A)) (diagTwo u (star u)) where
  toFun t := diagTwo u 1 * whiteheadRotation A (t : ℝ) *
    diagTwo (star u) 1 * star (whiteheadRotation A (t : ℝ))
  continuous_toFun := by
    have hc : Continuous fun t : unitInterval ↦ whiteheadRotation A (t : ℝ) :=
      (continuous_whiteheadRotation A).comp continuous_subtypeVal
    exact ((continuous_const.mul hc).mul continuous_const).mul hc.star
  source' := by
    simp only [Set.Icc.coe_zero, whiteheadRotation_zero, mul_one, star_one,
      ← diagTwo_mul, mul_star_self, diagTwo_one_one]
  target' := by
    apply Subtype.ext
    simp [coe_whiteheadRotation_one]

/-- Evaluation formula for `Unitary.diagTwoStarPath` at $t \in [0, 1]$. -/
@[simp, grind =]
lemma diagTwoStarPath_apply (u : unitary A) (t : unitInterval) :
    diagTwoStarPath u t = diagTwo u 1 * whiteheadRotation A (t : ℝ) *
      diagTwo (star u) 1 * star (whiteheadRotation A (t : ℝ)) := rfl

/-- **Whitehead's lemma (a)**: for every $u \in \mathcal{U}(A)$, $\mathrm{diag}_2(u, u^*)$ lies in
$\mathcal{U}_0(M_2(A))$. -/
theorem diagTwo_star_mem_pathComponentOne (u : unitary A) :
    diagTwo u (star u) ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 2) (Fin 2) A)) :=
  ⟨diagTwoStarPath u⟩

/-- **Whitehead's lemma (b, first congruence)**: $\mathrm{diag}_2(u, v) \equiv
\mathrm{diag}_2(u v, 1) \pmod{\mathcal{U}_0(M_2(A))}$. -/
theorem mk_diagTwo_eq_mk_diagTwo_mul_one (u v : unitary A) :
    (QuotientGroup.mk (diagTwo u v) : ComponentGroup (CStarMatrix (Fin 2) (Fin 2) A)) =
      QuotientGroup.mk (diagTwo (u * v) 1) := by
  symm; rw [QuotientGroup.eq]
  have heq : (diagTwo (u * v) 1)⁻¹ * diagTwo u v = diagTwo (star v) (star (star v)) := by
    rw [← star_eq_inv, ← diagTwo_star, ← diagTwo_mul]; simp [mul_assoc]
  exact heq ▸ diagTwo_star_mem_pathComponentOne (star v)

/-- Conjugation by $R(1) \in \mathcal{U}_0(M_2(A))$ swaps diagonal entries modulo
$\mathcal{U}_0(M_2(A))$. -/
theorem mk_diagTwo_swap (u v : unitary A) :
    (QuotientGroup.mk (diagTwo u v) : ComponentGroup (CStarMatrix (Fin 2) (Fin 2) A)) =
      QuotientGroup.mk (diagTwo v u) := by
  have hconj : whiteheadRotation A 1 * diagTwo v u * star (whiteheadRotation A 1) =
      diagTwo u v := by
    apply Subtype.ext
    simp [coe_whiteheadRotation_one]
  have hmkR : (QuotientGroup.mk (whiteheadRotation A 1) :
      ComponentGroup (CStarMatrix (Fin 2) (Fin 2) A)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (whiteheadRotation_one_mem_pathComponentOne A)
  calc (QuotientGroup.mk (diagTwo u v) : ComponentGroup (CStarMatrix (Fin 2) (Fin 2) A))
      = QuotientGroup.mk (whiteheadRotation A 1 * diagTwo v u * (whiteheadRotation A 1)⁻¹) := by
          rw [← hconj, star_eq_inv]
    _ = QuotientGroup.mk (whiteheadRotation A 1) * QuotientGroup.mk (diagTwo v u) *
          (QuotientGroup.mk (whiteheadRotation A 1))⁻¹ := by
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    _ = QuotientGroup.mk (diagTwo v u) := by rw [hmkR, one_mul, inv_one, mul_one]

/-- **Whitehead's lemma (b, second congruence)**: $\mathrm{diag}_2(u, v) \equiv
\mathrm{diag}_2(v u, 1) \pmod{\mathcal{U}_0(M_2(A))}$. -/
theorem mk_diagTwo_eq_mk_diagTwo_mul_comm_one (u v : unitary A) :
    (QuotientGroup.mk (diagTwo u v) : ComponentGroup (CStarMatrix (Fin 2) (Fin 2) A)) =
      QuotientGroup.mk (diagTwo (v * u) 1) :=
  (mk_diagTwo_swap u v).trans (mk_diagTwo_eq_mk_diagTwo_mul_one v u)

/-- **Whitehead's lemma (c, commutator congruence)**: $\mathrm{diag}_2(u v, 1) \equiv
\mathrm{diag}_2(v u, 1) \pmod{\mathcal{U}_0(M_2(A))}$. -/
theorem mk_diagTwo_mul_one_comm (u v : unitary A) :
    (QuotientGroup.mk (diagTwo (u * v) 1) : ComponentGroup (CStarMatrix (Fin 2) (Fin 2) A)) =
      QuotientGroup.mk (diagTwo (v * u) 1) :=
  (mk_diagTwo_eq_mk_diagTwo_mul_one u v).symm.trans (mk_diagTwo_eq_mk_diagTwo_mul_comm_one u v)

variable (A)

/-- Upper-left stabilization maps $\mathcal{U}_0(A)$ into $\mathcal{U}_0(M_2(A))$. -/
theorem diagTwoHom_mem_pathComponentOne {u : unitary A}
    (hu : u ∈ Subgroup.pathComponentOne (unitary A)) :
    diagTwoHom A u ∈ Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 2) (Fin 2) A)) := by
  change Joined (1 : unitary (CStarMatrix (Fin 2) (Fin 2) A)) (diagTwoHom A u)
  rw [← map_one (diagTwoHom A)]
  exact Joined.map hu (continuous_diagTwoHom A)

/-- Stabilization homomorphism $\mathcal{U}(A) / \mathcal{U}_0(A) \to
\mathcal{U}(M_2(A)) / \mathcal{U}_0(M_2(A))$ induced by $u \mapsto \mathrm{diag}_2(u, 1)$. -/
noncomputable def stabilizeComponentGroup :
    ComponentGroup A →* ComponentGroup (CStarMatrix (Fin 2) (Fin 2) A) :=
  QuotientGroup.map (Subgroup.pathComponentOne (unitary A))
    (Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 2) (Fin 2) A)))
    (diagTwoHom A) (fun _ hu ↦ diagTwoHom_mem_pathComponentOne A hu)

/-- Definitional unfolding of `Unitary.stabilizeComponentGroup`. -/
lemma stabilizeComponentGroup_def :
    stabilizeComponentGroup A =
      QuotientGroup.map (Subgroup.pathComponentOne (unitary A))
        (Subgroup.pathComponentOne (unitary (CStarMatrix (Fin 2) (Fin 2) A)))
        (diagTwoHom A) (fun _ hu ↦ diagTwoHom_mem_pathComponentOne A hu) := rfl

/-- Action of `Unitary.stabilizeComponentGroup A` on a coset `QuotientGroup.mk u`. -/
@[simp, grind =]
lemma stabilizeComponentGroup_mk (u : unitary A) :
    stabilizeComponentGroup A (QuotientGroup.mk u) = QuotientGroup.mk (diagTwo u 1) := rfl

/-- **Whitehead's lemma (c)**: the stabilization homomorphism
$\mathcal{U}(A) / \mathcal{U}_0(A) \to \mathcal{U}(M_2(A)) / \mathcal{U}_0(M_2(A))$ has abelian
range. -/
theorem stabilizeComponentGroup_mul_comm (x y : ComponentGroup A) :
    stabilizeComponentGroup A x * stabilizeComponentGroup A y =
      stabilizeComponentGroup A y * stabilizeComponentGroup A x := by
  obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective y
  rw [← map_mul, ← map_mul, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    stabilizeComponentGroup_mk, stabilizeComponentGroup_mk]
  exact mk_diagTwo_mul_one_comm u v

end WhiteheadTopology
end Unitary
