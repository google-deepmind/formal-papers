module

public import PaperLib.Geometry.Manifold.Kirillov.PrincipalLine
public import PaperLib.Geometry.Manifold.PoissonManifold.Symplectic

/-!
# Scaling Reduction of Poisson Manifolds and Equivariant Reduction of Kirillov Structures

This module develops two foundational reduction processes for Kirillov structures on smooth real
line bundles:

1. **Scaling reduction of homogeneous Poisson manifolds**: Let `q : P → K` be a smooth principal
   quotient of a Lie group `S_grp` (such as `ℝ⁺` or `ℝ \ {0}`) equipped with a smooth real character
   `χ : S_grp →* ℝˣ`, and let `B_P` be a Poisson bracket on `C^∞(P, ℝ)` that is `χ`-homogeneous of
   degree `1`:
   `B_P (F ∘ φ_s) (G ∘ φ_s) = χ(s) • ((B_P F G) ∘ φ_s)` for all `s ∈ S_grp` and `F, G ∈ C^∞(P, ℝ)`.
   Then:
   - `B_P` is closed on `χ`-homogeneous functions `H₁, H₂ ∈ homogeneousFunctions χ`.
   - Under `q.homogeneousFunctionsEquivSections χ`, the bracket `h₁, h₂ ↦ -h_{B_P H_{h₁} H_{h₂}}`
     is a Kirillov bracket `scalingKirillovBracket` on smooth sections of `L* → K`.
   - For every `χ`-homogeneous Hamiltonian `H`, the Poisson Hamiltonian vector field
     `hBP.isPoissonBracket.hamiltonianVectorField H` (matching `X_H(f) = B_P H f = -B_P f H`) is
     `q.proj`-projectable to the Kirillov symbol vector field `X_{h_H}` on `K`.
   - The symbol vector fields satisfy `[X_{h₁}, X_{h₂}] = -X_{[h₁, h₂]_{L*}}`.

2. **Standard Lie-symmetry reduction of Kirillov structures**: Let `V → K` be a smooth real line
   bundle carrying a Kirillov bracket `B_K` on `Γ(V)`, let `q_K : K → Q` be a smooth principal
   quotient of a Lie group `G`, and let `V_Q → Q` be a smooth real line bundle equipped with a
   `G`-equivariant line-bundle quotient structure identifying `G`-equivariant sections of `V → K`
   with all smooth sections of `V_Q → Q` compatibly with basic functions `f ∘ q_K`. When `B_K` is
   closed on `G`-equivariant sections:
   - `B_K` descends to a unique Kirillov bracket `B_Q` on `Γ(V_Q)` satisfying
     `(B_Q s₁ s₂)^↑ = B_K s₁^↑ s₂^↑`.
   - For every `G`-equivariant section `h`, its symbol vector field `X_h ∈ 𝔛(K)` is
     `q_K`-projectable and projects onto the symbol vector field `X_{h_Q} ∈ 𝔛(Q)` of the
     reduced section.

3. **Isomorphism of Kirillov structures**: Transport and equivalence of Kirillov brackets and symbol
   vector fields along smooth line-bundle equivalences covering diffeomorphisms.

## Main declarations

- `Kirillov.IsHomogeneousPoissonBracket`: degree-`1` `χ`-homogeneity of a Poisson bracket `B_P`
  under a smooth `S_grp`-action on `P`.
- `Kirillov.SmoothPrincipalQuotient.scalingKirillovBracket`,
  `Kirillov.SmoothPrincipalQuotient.isKirillovBracket_scalingKirillovBracket`,
  `Kirillov.SmoothPrincipalQuotient.mfderiv_proj_poissonHamiltonian_eq_symbol`: scaling reduction of
  homogeneous Poisson manifolds to Kirillov structures.
- `Kirillov.EquivariantLineBundleQuotient`: smooth `G`-equivariant line-bundle quotient over a
  smooth principal quotient `q_K : K → Q`.
- `Kirillov.EquivariantLineBundleQuotient.reducedKirillovBracket`,
  `Kirillov.EquivariantLineBundleQuotient.isKirillovBracket_reducedKirillovBracket`,
  `Kirillov.EquivariantLineBundleQuotient.mfderiv_proj_symbolVectorField`: reduction of Kirillov
  structures by standard Lie symmetries.
- `Kirillov.SmoothLineBundleEquiv`, `Kirillov.SmoothLineBundleEquiv.IsKirillovEquiv`,
  `Kirillov.SmoothLineBundleEquiv.mfderiv_symbolVectorField`: isomorphism of Kirillov structures
  and relatedness of symbol vector fields.

## References

* A. Bravetti, S. Grillo, J. C. Marrero, E. Padrón, *Kirillov structures and reduction of
  Hamiltonian systems by scaling and standard symmetries*, arXiv:2307.04177 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Manifold Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Kirillov

/-! ### 1. Scaling reduction of homogeneous Poisson manifolds -/

section HomogeneousPoissonReduction

section SmulMap

variable {S_grp : Type*} [Monoid S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]

/-- The bundled smooth action map `x ↦ s • x` as a `ContMDiffMap`. -/
def smulMap (s : S_grp) : C^∞⟮IP, P; IP, P⟯ :=
  ⟨fun x ↦ s • x, contMDiff_const_smul s⟩

@[simp] theorem smulMap_apply (s : S_grp) (x : P) : smulMap (IP := IP) s x = s • x := by rfl

end SmulMap

section HomogeneousBracketDef

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]

/-- A Poisson bracket `B_P` on `C^∞(P, ℝ)` is **`χ`-homogeneous** (of degree `1`) with respect to
a smooth action of `S_grp` on `P` if for all `s ∈ S_grp` and `F, G ∈ C^∞(P, ℝ)`,
`B_P (F ∘ φ_s) (G ∘ φ_s) = χ(s) • ((B_P F G) ∘ φ_s)`. -/
def IsHomogeneousPoissonBracket
    (χ : SmoothRealCharacter IS S_grp)
    (B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯) : Prop :=
  B_P.IsPoissonBracket ∧
  ∀ (s : S_grp) (F G : C^∞⟮IP, P; ℝ⟯),
    B_P (F.comp (smulMap s)) (G.comp (smulMap s)) =
      χ.eval s • (B_P F G).comp (smulMap s)

@[simp, grind =] theorem isHomogeneousPoissonBracket_iff
    (χ : SmoothRealCharacter IS S_grp)
    (B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯) :
    IsHomogeneousPoissonBracket χ B_P ↔
      B_P.IsPoissonBracket ∧
      ∀ (s : S_grp) (F G : C^∞⟮IP, P; ℝ⟯),
        B_P (F.comp (smulMap s)) (G.comp (smulMap s)) =
          χ.eval s • (B_P F G).comp (smulMap s) := by rfl

namespace IsHomogeneousPoissonBracket

variable {χ : SmoothRealCharacter IS S_grp}
  {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
  (hBP : IsHomogeneousPoissonBracket χ B_P)

include hBP

/-- Underlying `IsPoissonBracket` of a homogeneous Poisson bracket. -/
theorem isPoissonBracket : B_P.IsPoissonBracket := hBP.1

/-- Pullback scaling law `B_P (F ∘ φ_s) (G ∘ φ_s) = χ(s) • ((B_P F G) ∘ φ_s)`. -/
theorem bracket_comp_smulMap (s : S_grp) (F G : C^∞⟮IP, P; ℝ⟯) :
    B_P (F.comp (smulMap s)) (G.comp (smulMap s)) =
      χ.eval s • (B_P F G).comp (smulMap s) :=
  hBP.2 s F G

/-- **Closure on homogeneous functions**: the Poisson bracket of two `χ`-homogeneous smooth
functions is again `χ`-homogeneous. -/
theorem bracket_mem_homogeneousFunctions
    {H₁ H₂ : C^∞⟮IP, P; ℝ⟯}
    (h₁ : H₁ ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ)
    (h₂ : H₂ ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ) :
    B_P H₁ H₂ ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ := by
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at h₁ h₂ ⊢
  intro s x
  have hcomp₁ : H₁.comp (smulMap s) = χ.eval s • H₁ := ContMDiffMap.ext fun y ↦ h₁ s y
  have hcomp₂ : H₂.comp (smulMap s) = χ.eval s • H₂ := ContMDiffMap.ext fun y ↦ h₂ s y
  have hscale := hBP.bracket_comp_smulMap s H₁ H₂
  rw [hcomp₁, hcomp₂, map_smul, map_smul, LinearMap.smul_apply] at hscale
  have hx := congrArg (fun f : C^∞⟮IP, P; ℝ⟯ ↦ f x) hscale
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
    smulMap_apply] at hx
  have hne : χ.eval s ≠ 0 := χ.eval_ne_zero s
  apply mul_left_cancel₀ hne
  linear_combination -hx

/-- If `F` is `S_grp`-invariant and `H` is `χ`-homogeneous, then `B_P F H` is `S_grp`-invariant. -/
theorem bracket_invariant_of_invariant_left
    {F H : C^∞⟮IP, P; ℝ⟯}
    (hF : ∀ (s : S_grp) (x : P), F (s • x) = F x)
    (hH : H ∈ SmoothPrincipalQuotient.homogeneousFunctions (IP := IP) (P := P) χ)
    (s : S_grp) (x : P) :
    B_P F H (s • x) = B_P F H x := by
  rw [SmoothPrincipalQuotient.mem_homogeneousFunctions] at hH
  have hcompF : F.comp (smulMap s) = F := ContMDiffMap.ext fun y ↦ hF s y
  have hcompH : H.comp (smulMap s) = χ.eval s • H := ContMDiffMap.ext fun y ↦ hH s y
  have hscale := hBP.bracket_comp_smulMap s F H
  rw [hcompF, hcompH, map_smul] at hscale
  have hx := congrArg (fun f : C^∞⟮IP, P; ℝ⟯ ↦ f x) hscale
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, ContMDiffMap.comp_apply,
    smulMap_apply] at hx
  exact mul_left_cancel₀ (χ.eval_ne_zero s) hx.symm

end IsHomogeneousPoissonBracket

end HomogeneousBracketDef

namespace SmoothPrincipalQuotient

section ScalingBracketDefs

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp] [LieGroup IS ∞ S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]

variable (q : SmoothPrincipalQuotient IS S_grp IP P IK K)
  (χ : SmoothRealCharacter IS S_grp)
  {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
  (hBP : IsHomogeneousPoissonBracket χ B_P)

/-- The **scaling-reduced Kirillov bracket** `[·, ·]_{L*}` on smooth sections of the dual
associated line bundle `L* → K`, characterized by `H_{[h₁, h₂]_{L*}} = -B_P H_{h₁} H_{h₂}`. -/
def scalingKirillovBracket :
    Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ →ₗ[ℝ]
      Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ →ₗ[ℝ]
        Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ where
  toFun h₁ :=
    { toFun := fun h₂ ↦
        q.homogeneousFunctionsEquivSections χ
          ⟨-B_P (q.sectionToHomogeneousFun χ h₁).val (q.sectionToHomogeneousFun χ h₂).val,
            Submodule.neg_mem _ (hBP.bracket_mem_homogeneousFunctions
              (q.sectionToHomogeneousFun χ h₁).property (q.sectionToHomogeneousFun χ h₂).property)⟩
      map_add' := fun h₂ h₃ ↦ by
        apply (q.homogeneousFunctionsEquivSections χ).symm.injective
        ext x
        simp only [map_add, LinearEquiv.symm_apply_apply, Submodule.coe_add,
          q.sectionToHomogeneousFun_add χ, ContMDiffMap.coe_neg, ContMDiffMap.coe_add,
          Pi.neg_apply, Pi.add_apply]
        ring
      map_smul' := fun c h₂ ↦ by
        apply (q.homogeneousFunctionsEquivSections χ).symm.injective
        ext x
        simp only [map_smul, LinearEquiv.symm_apply_apply, RingHom.id_apply,
          Submodule.coe_smul_of_tower, q.sectionToHomogeneousFun_smul_real χ,
          ContMDiffMap.coe_neg, ContMDiffMap.coe_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' h₁ h₂ := LinearMap.ext fun h₃ ↦ by
    apply (q.homogeneousFunctionsEquivSections χ).symm.injective
    ext x
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
      LinearEquiv.symm_apply_apply, Submodule.coe_add, q.sectionToHomogeneousFun_add χ,
      ContMDiffMap.coe_neg, ContMDiffMap.coe_add, Pi.neg_apply, Pi.add_apply]
    ring
  map_smul' c h₁ := LinearMap.ext fun h₂ ↦ by
    apply (q.homogeneousFunctionsEquivSections χ).symm.injective
    ext x
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      LinearEquiv.symm_apply_apply, RingHom.id_apply, Submodule.coe_smul_of_tower,
      q.sectionToHomogeneousFun_smul_real χ, ContMDiffMap.coe_neg, ContMDiffMap.coe_smul,
      Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Characteristic identity of `scalingKirillovBracket`:
`H_{[h₁, h₂]_{L*}} = -B_P H_{h₁} H_{h₂}`. -/
@[simp] theorem sectionToHomogeneousFun_scalingKirillovBracket
    (h₁ h₂ : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    (q.sectionToHomogeneousFun χ (q.scalingKirillovBracket χ hBP h₁ h₂)).val =
      -B_P (q.sectionToHomogeneousFun χ h₁).val (q.sectionToHomogeneousFun χ h₂).val := by
  rw [← q.homogeneousFunctionsEquivSections_symm_apply χ]
  dsimp only [scalingKirillovBracket, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.symm_apply_apply]

/-- Dual form of the characteristic identity for `χ`-homogeneous functions `H₁, H₂`:
`[h_{H₁}, h_{H₂}]_{L*} = -h_{B_P H₁ H₂}`. -/
theorem scalingKirillovBracket_homogeneousToSectionFun
    (H₁ H₂ : homogeneousFunctions (IP := IP) (P := P) χ) :
    q.scalingKirillovBracket χ hBP
        (q.homogeneousToSectionFun χ H₁) (q.homogeneousToSectionFun χ H₂) =
      -q.homogeneousToSectionFun χ
        ⟨B_P H₁.val H₂.val, hBP.bracket_mem_homogeneousFunctions H₁.property H₂.property⟩ := by
  apply (q.homogeneousFunctionsEquivSections χ).symm.injective
  apply Subtype.ext
  rw [map_neg, homogeneousFunctionsEquivSections_symm_apply,
    homogeneousFunctionsEquivSections_symm_apply,
    sectionToHomogeneousFun_scalingKirillovBracket,
    sectionToHomogeneousFun_homogeneousToSectionFun,
    sectionToHomogeneousFun_homogeneousToSectionFun,
    sectionToHomogeneousFun_homogeneousToSectionFun]
  rfl

end ScalingBracketDefs

section ScalingBracketTheorems

variable {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  {IS : ModelWithCorners ℝ ES HS} {S_grp : Type*} [TopologicalSpace S_grp] [ChartedSpace HS S_grp]
  [Group S_grp]
  {EP HP P : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP ∞ P] [T2Space P] [BoundarylessManifold IP P]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  [IsManifold IK ∞ K] [T2Space K] [BoundarylessManifold IK K]
  [MulAction S_grp P] [ContMDiffConstSMul IP ∞ S_grp P]

variable (q : SmoothPrincipalQuotient IS S_grp IP P IK K)
  (χ : SmoothRealCharacter IS S_grp)
  {B_P : C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯ →ₗ[ℝ] C^∞⟮IP, P; ℝ⟯}
  (hBP : IsHomogeneousPoissonBracket χ B_P)

/-- Projectability of the Poisson Hamiltonian vector field `X_H^{\{·,·\}_P}`
(`hBP.isPoissonBracket.hamiltonianVectorField H`, satisfying `X_H(f) = B_P H f = -B_P f H`)
for any `χ`-homogeneous function `H`. -/
theorem existsUnique_projectedPoissonHamiltonian
    (H : homogeneousFunctions (IP := IP) (P := P) χ) :
    ∃! Y : Cₛ^∞⟮IK; EK, (TangentSpace IK : K → Type _)⟯,
      ∀ x : P, mfderiv IP IK q.proj x (hBP.isPoissonBracket.hamiltonianVectorField H.val x) =
        Y (q.proj x) := by
  apply q.existsUnique_projectable_vectorField (hBP.isPoissonBracket.hamiltonianVectorField H.val)
  intro f s x
  have h1 : ∀ y : P,
      vectorFieldDerivation (hBP.isPoissonBracket.hamiltonianVectorField H.val)
        (f.comp q.projMap) y = -B_P (f.comp q.projMap) H.val y := fun y ↦ by
    rw [ContMDiffSection.vectorFieldDerivation_apply_apply,
      hBP.isPoissonBracket.mvfderiv_hamiltonianVectorField,
      hBP.isPoissonBracket.skew H.val (f.comp q.projMap), ContMDiffMap.coe_neg, Pi.neg_apply]
  rw [h1, h1, hBP.bracket_invariant_of_invariant_left
    (fun g y ↦ by simp [q.proj_smul]) H.property s x]

omit [FiniteDimensional ℝ EK] [T2Space K] [BoundarylessManifold IK K] in
private theorem scalingKirillovBracket_smul_left_spec [LieGroup IS ∞ S_grp]
    (h₂ : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯)
    {Y : Cₛ^∞⟮IK; EK, (TangentSpace IK : K → Type _)⟯}
    (hY : ∀ x : P, mfderiv IP IK q.proj x
      (hBP.isPoissonBracket.hamiltonianVectorField (q.sectionToHomogeneousFun χ h₂).val x) =
        Y (q.proj x))
    (f : C^∞⟮IK, K; ℝ⟯) (h₁ : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    q.scalingKirillovBracket χ hBP (f • h₁) h₂ =
      f • q.scalingKirillovBracket χ hBP h₁ h₂ + (vectorFieldDerivation Y f) • h₁ := by
  let H₂ := q.sectionToHomogeneousFun χ h₂
  apply (q.homogeneousFunctionsEquivSections χ).symm.injective
  apply Subtype.ext
  rw [homogeneousFunctionsEquivSections_symm_apply,
    homogeneousFunctionsEquivSections_symm_apply,
    sectionToHomogeneousFun_scalingKirillovBracket,
    q.sectionToHomogeneousFun_add χ,
    q.sectionToHomogeneousFun_smul χ, q.sectionToHomogeneousFun_smul χ,
    q.sectionToHomogeneousFun_smul χ, sectionToHomogeneousFun_scalingKirillovBracket,
    hBP.isPoissonBracket.leibniz_left]
  ext x
  have hYX : (vectorFieldDerivation Y f).comp q.projMap x = -B_P (f.comp q.projMap) H₂.val x := by
    simp only [ContMDiffMap.comp_apply, projMap_apply,
      ContMDiffSection.vectorFieldDerivation_apply_apply, ← hY x]
    have hchain := mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
      (q.contMDiff_proj.mdifferentiableAt (by simp))
    have hcomp_eq : ⇑f ∘ q.proj = ⇑(f.comp q.projMap) := by
      funext y; simp [q.projMap_apply]
    rw [← ContinuousLinearMap.comp_apply, ← hchain, hcomp_eq,
      hBP.isPoissonBracket.mvfderiv_hamiltonianVectorField,
      hBP.isPoissonBracket.skew H₂.val (f.comp q.projMap), ContMDiffMap.coe_neg, Pi.neg_apply]
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_add, ContMDiffMap.coe_mul,
    Pi.neg_apply, Pi.add_apply, Pi.mul_apply, hYX]
  ring

/-- **Scaling reduction of a homogeneous Poisson manifold**: `scalingKirillovBracket` is a Kirillov
bracket on smooth sections of `L* → K`. -/
theorem isKirillovBracket_scalingKirillovBracket [LieGroup IS ∞ S_grp] :
    IsKirillovBracket (q.scalingKirillovBracket χ hBP) := by
  rw [isKirillovBracket_iff]
  refine ⟨fun h ↦ ?_, fun h₁ h₂ h₃ ↦ ?_, fun h₂ ↦ ?_⟩
  · apply (q.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext
    rw [map_zero, homogeneousFunctionsEquivSections_symm_apply,
      sectionToHomogeneousFun_scalingKirillovBracket,
      hBP.isPoissonBracket.apply_self, neg_zero]
    rfl
  · apply (q.homogeneousFunctionsEquivSections χ).symm.injective
    apply Subtype.ext
    rw [homogeneousFunctionsEquivSections_symm_apply, map_zero,
      q.sectionToHomogeneousFun_add χ, q.sectionToHomogeneousFun_add χ]
    simp only [sectionToHomogeneousFun_scalingKirillovBracket, map_neg, neg_neg]
    exact hBP.isPoissonBracket.jacobi _ _ _
  · obtain ⟨Y, hY, -⟩ :=
      q.existsUnique_projectedPoissonHamiltonian χ hBP (q.sectionToHomogeneousFun χ h₂)
    exact ⟨Y, q.scalingKirillovBracket_smul_left_spec χ hBP h₂ hY⟩

/-- For any `χ`-homogeneous function `H` on `P`, the Poisson Hamiltonian vector field
`hBP.isPoissonBracket.hamiltonianVectorField H` (matching `X_H^{\{·,·\}_P}(f) = B_P H f`) projects
along `q.proj` onto the Kirillov symbol vector field of `h_H`. -/
theorem mfderiv_proj_poissonHamiltonian_eq_symbol [LieGroup IS ∞ S_grp]
    (H : homogeneousFunctions (IP := IP) (P := P) χ) (x : P) :
    mfderiv IP IK q.proj x (hBP.isPoissonBracket.hamiltonianVectorField H.val x) =
      (q.isKirillovBracket_scalingKirillovBracket χ hBP).symbolVectorField
        (q.homogeneousToSectionFun χ H) (q.proj x) := by
  let h₂ := q.homogeneousToSectionFun χ H
  have hH₂ : q.sectionToHomogeneousFun χ h₂ = H :=
    q.sectionToHomogeneousFun_homogeneousToSectionFun χ H
  obtain ⟨Y, hY, -⟩ :=
    q.existsUnique_projectedPoissonHamiltonian χ hBP (q.sectionToHomogeneousFun χ h₂)
  have hsym : (q.isKirillovBracket_scalingKirillovBracket χ hBP).symbolVectorField h₂ = Y :=
    (q.isKirillovBracket_scalingKirillovBracket χ hBP).symbolVectorField_eq
      (q.scalingKirillovBracket_smul_left_spec χ hBP h₂ hY)
  rw [hsym, ← hY x, hH₂]

end ScalingBracketTheorems

end SmoothPrincipalQuotient

end HomogeneousPoissonReduction

/-! ### 2. Standard Lie-symmetry reduction of Kirillov structures -/

section KirillovSymmetryReduction

/-- The `ℝ`-submodule of smooth sections of `V → K` fixed by a linear `G`-action on `Γ(V)`. -/
def fixedSectionSubmodule
    {G : Type*} [Group G]
    {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
    (sectionAction : G →* (Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯)ˣ) :
    Submodule ℝ Cₛ^∞⟮IK; ℝ, V⟯ where
  carrier := {h : Cₛ^∞⟮IK; ℝ, V⟯ |
    ∀ g : G, (sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h = h}
  add_mem' {h₁ h₂} hh₁ hh₂ g := by
    rw [map_add, hh₁ g, hh₂ g]
  zero_mem' g := map_zero _
  smul_mem' c {h} hh g := by
    rw [map_smul, hh g]

@[simp] theorem mem_fixedSectionSubmodule
    {G : Type*} [Group G]
    {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle ℝ V] [VectorBundle ℝ ℝ V]
    (sectionAction : G →* (Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯)ˣ)
    (h : Cₛ^∞⟮IK; ℝ, V⟯) :
    h ∈ fixedSectionSubmodule sectionAction ↔
      ∀ g : G, (sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h = h := by
  rfl

/-- A **`G`-equivariant line bundle quotient** over a smooth principal quotient `q_K : K → Q`
consists of:
- a smooth real line bundle `V → K` (representing `L* → K`) equipped with a linear `G`-action on
  smooth sections `Γ(V)` induced by a `G`-representation `(Φ^{L*}, Φ^K)` on the line bundle, so
  `sectionAction g (F • h) = (F ∘ Φ^K_{g⁻¹}) • (sectionAction g h)` and evaluation at `x` vanishes
  iff the descended section vanishes at `q_K x`,
- a quotient smooth real line bundle `V_Q → Q` (representing `L* / G → K / G`), and
- an `ℝ`-linear equivalence `equivariantSectionsEquiv` between `G`-equivariant sections of `V → K`
  and all smooth sections `Γ(V_Q)`, intertwining multiplication by `f ∘ q_K` with multiplication by
  `f`. -/
structure EquivariantLineBundleQuotient
    {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
    {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
    {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
    [MulAction G K]
    (q_K : SmoothPrincipalQuotient IG G IK K IQ Q)
    (V : K → Type*) [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
    [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V IK]
    (V_Q : Q → Type*) [TopologicalSpace (TotalSpace ℝ V_Q)] [∀ y, TopologicalSpace (V_Q y)]
    [∀ y, AddCommGroup (V_Q y)] [∀ y, Module ℝ (V_Q y)]
    [FiberBundle ℝ V_Q] [VectorBundle ℝ ℝ V_Q] [ContMDiffVectorBundle ∞ ℝ V_Q IQ] where
  /-- Representation of `G` on smooth sections `Γ(V)`: `(g • h)(x) = Φ^{L*}_g (h (g⁻¹ • x))`. -/
  sectionAction : G →* (Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯)ˣ
  /-- Semilinearity of `sectionAction` with respect to pullback of smooth functions along `g⁻¹ • ·`:
  for any `g ∈ G`, `F ∈ C^∞(K, ℝ)`, `F_g ∈ C^∞(K, ℝ)` with `∀ x, F_g (g • x) = F x`, and `h ∈ Γ(V)`,
  `sectionAction g (F • h) = F_g • (sectionAction g h)`. -/
  sectionAction_smul_function : ∀ (g : G) (F F_g : C^∞⟮IK, K; ℝ⟯) (h : Cₛ^∞⟮IK; ℝ, V⟯),
    (∀ x : K, F_g (g • x) = F x) →
    (sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) (F • h) =
      F_g • (sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h
  /-- One-to-one `ℝ`-linear correspondence between `G`-equivariant sections of `V → K` and smooth
  sections of `V_Q → Q`. -/
  equivariantSectionsEquiv : fixedSectionSubmodule sectionAction ≃ₗ[ℝ] Cₛ^∞⟮IQ; ℝ, V_Q⟯
  /-- Compatibility of `equivariantSectionsEquiv.symm` with module multiplication by
  `f ∈ C^∞(Q, ℝ)`: `(f • s)^↑ = (f ∘ q_K) • s^↑`. -/
  symm_smul_basic : ∀ (f : C^∞⟮IQ, Q; ℝ⟯) (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯),
    (equivariantSectionsEquiv.symm (f • s)).val =
      f.comp q_K.projMap • (equivariantSectionsEquiv.symm s).val
  /-- Fiberwise injectivity of the quotient map `V_x → (V_Q)_{q_K x}`: an equivariant lift `s^↑`
  vanishes at `x ∈ K` iff `s` vanishes at `q_K x ∈ Q`. -/
  symm_apply_eq_zero_iff : ∀ (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯) (x : K),
    (equivariantSectionsEquiv.symm s).val x = 0 ↔ s (q_K.proj x) = 0

namespace EquivariantLineBundleQuotient

section BasicAPI

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [TopologicalSpace HQ]
  {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [MulAction G K]
  {q_K : SmoothPrincipalQuotient IG G IK K IQ Q}
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V IK]
  {V_Q : Q → Type*} [TopologicalSpace (TotalSpace ℝ V_Q)] [∀ y, TopologicalSpace (V_Q y)]
  [∀ y, AddCommGroup (V_Q y)] [∀ y, Module ℝ (V_Q y)]
  [FiberBundle ℝ V_Q] [VectorBundle ℝ ℝ V_Q] [ContMDiffVectorBundle ∞ ℝ V_Q IQ]

variable (eqv : EquivariantLineBundleQuotient q_K V V_Q)

/-- Predicate stating that a section `h ∈ Γ(V)` is `G`-equivariant. -/
def IsEquivariantSection (h : Cₛ^∞⟮IK; ℝ, V⟯) : Prop :=
  ∀ g : G, (eqv.sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h = h

@[simp] theorem isEquivariantSection_iff (h : Cₛ^∞⟮IK; ℝ, V⟯) :
    eqv.IsEquivariantSection h ↔
      ∀ g : G, (eqv.sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h = h := by
  rfl

/-- For a `q_K`-basic function `f ∘ q_K`, `sectionAction g` commutes with `(f ∘ q_K) • ·`. -/
theorem sectionAction_basic_smul (g : G) (f : C^∞⟮IQ, Q; ℝ⟯) (h : Cₛ^∞⟮IK; ℝ, V⟯) :
    (eqv.sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) (f.comp q_K.projMap • h) =
      f.comp q_K.projMap • (eqv.sectionAction g : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) h :=
  eqv.sectionAction_smul_function g (f.comp q_K.projMap) (f.comp q_K.projMap) h
    fun x ↦ by simp [q_K.proj_smul]

/-- Multiplying a `G`-equivariant section by `f ∘ q_K` yields a `G`-equivariant section. -/
theorem isEquivariantSection_basic_smul (f : C^∞⟮IQ, Q; ℝ⟯) {h : Cₛ^∞⟮IK; ℝ, V⟯}
    (hh : eqv.IsEquivariantSection h) :
    eqv.IsEquivariantSection (f.comp q_K.projMap • h) := fun g ↦ by
  rw [eqv.sectionAction_basic_smul, hh g]

/-- Lift a section `s ∈ Γ(V_Q)` to its corresponding `G`-equivariant section `s^↑ ∈ Γ(V)`. -/
def liftSection (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯) : Cₛ^∞⟮IK; ℝ, V⟯ :=
  (eqv.equivariantSectionsEquiv.symm s).val

theorem liftSection_def (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.liftSection s = (eqv.equivariantSectionsEquiv.symm s).val := by rfl

theorem isEquivariantSection_liftSection (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.IsEquivariantSection (eqv.liftSection s) :=
  (eqv.equivariantSectionsEquiv.symm s).property

@[simp] theorem liftSection_smul_basic (f : C^∞⟮IQ, Q; ℝ⟯) (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.liftSection (f • s) = f.comp q_K.projMap • eqv.liftSection s :=
  eqv.symm_smul_basic f s

@[simp] theorem liftSection_add (s₁ s₂ : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.liftSection (s₁ + s₂) = eqv.liftSection s₁ + eqv.liftSection s₂ := by
  unfold liftSection
  rw [map_add, Submodule.coe_add]

@[simp] theorem liftSection_smul_real (c : ℝ) (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.liftSection (c • s) = c • eqv.liftSection s := by
  unfold liftSection
  rw [map_smul, Submodule.coe_smul_of_tower]

@[simp] theorem liftSection_zero : eqv.liftSection 0 = 0 := by
  unfold liftSection
  rw [map_zero, ZeroMemClass.coe_zero]

theorem liftSection_injective : Function.Injective eqv.liftSection := fun _ _ h ↦
  eqv.equivariantSectionsEquiv.symm.injective (Subtype.ext h)

/-- Descend a `G`-equivariant section `h ∈ Γ(V)` to `h^G ∈ Γ(V_Q)`. -/
def descendSection (h : Cₛ^∞⟮IK; ℝ, V⟯) (hh : eqv.IsEquivariantSection h) : Cₛ^∞⟮IQ; ℝ, V_Q⟯ :=
  eqv.equivariantSectionsEquiv ⟨h, hh⟩

@[simp] theorem liftSection_descendSection (h : Cₛ^∞⟮IK; ℝ, V⟯) (hh : eqv.IsEquivariantSection h) :
    eqv.liftSection (eqv.descendSection h hh) = h := by
  unfold liftSection descendSection
  rw [LinearEquiv.symm_apply_apply]

@[simp] theorem descendSection_liftSection (s : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.descendSection (eqv.liftSection s) (eqv.isEquivariantSection_liftSection s) = s := by
  unfold liftSection descendSection
  exact eqv.equivariantSectionsEquiv.apply_symm_apply s

/-- At every point `x ∈ K`, there exists a smooth section `s ∈ Γ(V_Q)` whose lift `s^↑` is nonzero
at `x`. -/
theorem exists_liftSection_apply_ne_zero [FiniteDimensional ℝ EQ] [IsManifold IQ ∞ Q] [T2Space Q]
    (x : K) :
    ∃ s : Cₛ^∞⟮IQ; ℝ, V_Q⟯, eqv.liftSection s x ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_section_apply_ne_zero (I := IQ) (V := V_Q) (q_K.proj x)
  exact ⟨s, fun h0 ↦ hs ((eqv.symm_apply_eq_zero_iff s x).mp h0)⟩

/-- A Kirillov bracket `B_K` on `Γ(V)` is **compatible** with the `G`-representation if `B_K` is
closed on `G`-equivariant sections. -/
def IsCompatibleKirillov [IsManifold IK ∞ K]
    (B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) : Prop :=
  IsKirillovBracket B_K ∧
  ∀ {h₁ h₂ : Cₛ^∞⟮IK; ℝ, V⟯},
    eqv.IsEquivariantSection h₁ → eqv.IsEquivariantSection h₂ →
      eqv.IsEquivariantSection (B_K h₁ h₂)

@[simp] theorem isCompatibleKirillov_iff [IsManifold IK ∞ K]
    (B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) :
    eqv.IsCompatibleKirillov B_K ↔
      IsKirillovBracket B_K ∧
      ∀ {h₁ h₂ : Cₛ^∞⟮IK; ℝ, V⟯},
        eqv.IsEquivariantSection h₁ → eqv.IsEquivariantSection h₂ →
          eqv.IsEquivariantSection (B_K h₁ h₂) := by rfl

/-- Underlying `IsKirillovBracket` of a compatible Kirillov structure. -/
theorem IsCompatibleKirillov.isKirillovBracket [IsManifold IK ∞ K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K) : IsKirillovBracket B_K :=
  hBK.1

/-- Closure of a compatible Kirillov bracket on `G`-equivariant sections. -/
theorem IsCompatibleKirillov.isEquivariantSection_bracket [IsManifold IK ∞ K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K)
    {h₁ h₂ : Cₛ^∞⟮IK; ℝ, V⟯}
    (hh₁ : eqv.IsEquivariantSection h₁) (hh₂ : eqv.IsEquivariantSection h₂) :
    eqv.IsEquivariantSection (B_K h₁ h₂) :=
  hBK.2 hh₁ hh₂

/-- **Reduced Kirillov bracket** `[·, ·]_{L* / G}` on `Γ(V_Q)`, characterized by
`[h₁^G, h₂^G]_{L* / G} = ([h₁, h₂]_{L*})^G`. -/
def reducedKirillovBracket [IsManifold IK ∞ K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K) :
    Cₛ^∞⟮IQ; ℝ, V_Q⟯ →ₗ[ℝ] Cₛ^∞⟮IQ; ℝ, V_Q⟯ →ₗ[ℝ] Cₛ^∞⟮IQ; ℝ, V_Q⟯ where
  toFun s₁ :=
    { toFun := fun s₂ ↦
        eqv.descendSection (B_K (eqv.liftSection s₁) (eqv.liftSection s₂))
          (hBK.isEquivariantSection_bracket eqv (eqv.isEquivariantSection_liftSection s₁)
            (eqv.isEquivariantSection_liftSection s₂))
      map_add' := fun s₂ s₃ ↦ by
        apply eqv.liftSection_injective
        rw [liftSection_descendSection, liftSection_add, liftSection_add,
          liftSection_descendSection, liftSection_descendSection, map_add]
      map_smul' := fun c s₂ ↦ by
        apply eqv.liftSection_injective
        rw [RingHom.id_apply, liftSection_descendSection, liftSection_smul_real,
          liftSection_smul_real, liftSection_descendSection, map_smul] }
  map_add' s₁ s₂ := LinearMap.ext fun s₃ ↦ by
    apply eqv.liftSection_injective
    simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      liftSection_descendSection, liftSection_add, map_add]
  map_smul' c s₁ := LinearMap.ext fun s₂ ↦ by
    apply eqv.liftSection_injective
    simp only [LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      liftSection_descendSection, liftSection_smul_real, map_smul]

@[simp] theorem liftSection_reducedKirillovBracket [IsManifold IK ∞ K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K) (s₁ s₂ : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.liftSection (eqv.reducedKirillovBracket hBK s₁ s₂) =
      B_K (eqv.liftSection s₁) (eqv.liftSection s₂) :=
  eqv.liftSection_descendSection _ _

/-- Characteristic equation of `reducedKirillovBracket` on `G`-equivariant sections:
`[h₁^G, h₂^G]_{L* / G} = ([h₁, h₂]_{L*})^G`. -/
theorem reducedKirillovBracket_descendSection [IsManifold IK ∞ K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K)
    {h₁ h₂ : Cₛ^∞⟮IK; ℝ, V⟯}
    (hh₁ : eqv.IsEquivariantSection h₁) (hh₂ : eqv.IsEquivariantSection h₂) :
    eqv.reducedKirillovBracket hBK (eqv.descendSection h₁ hh₁) (eqv.descendSection h₂ hh₂) =
      eqv.descendSection (B_K h₁ h₂) (hBK.isEquivariantSection_bracket eqv hh₁ hh₂) := by
  apply eqv.liftSection_injective
  rw [liftSection_reducedKirillovBracket, liftSection_descendSection, liftSection_descendSection,
    liftSection_descendSection]

end BasicAPI

section ReductionTheorems

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [TopologicalSpace G] [ChartedSpace HG G] [Group G]
  {EK HK K : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [TopologicalSpace K] [ChartedSpace HK K]
  [IsManifold IK ∞ K]
  {EQ HQ Q : Type*} [NormedAddCommGroup EQ] [NormedSpace ℝ EQ] [FiniteDimensional ℝ EQ]
  [TopologicalSpace HQ] {IQ : ModelWithCorners ℝ EQ HQ} [TopologicalSpace Q] [ChartedSpace HQ Q]
  [IsManifold IQ ∞ Q] [T2Space Q] [BoundarylessManifold IQ Q]
  [MulAction G K]
  {q_K : SmoothPrincipalQuotient IG G IK K IQ Q}
  {V : K → Type*} [TopologicalSpace (TotalSpace ℝ V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle ℝ V] [VectorBundle ℝ ℝ V] [ContMDiffVectorBundle ∞ ℝ V IK]
  {V_Q : Q → Type*} [TopologicalSpace (TotalSpace ℝ V_Q)] [∀ y, TopologicalSpace (V_Q y)]
  [∀ y, AddCommGroup (V_Q y)] [∀ y, Module ℝ (V_Q y)]
  [FiberBundle ℝ V_Q] [VectorBundle ℝ ℝ V_Q] [ContMDiffVectorBundle ∞ ℝ V_Q IQ]

variable (eqv : EquivariantLineBundleQuotient q_K V V_Q)

/-- **Projectability of the Kirillov symbol of a `G`-equivariant section**: if `h ∈ Γ(V)` is
`G`-equivariant, its symbol `X_h ∈ 𝔛(K)` sends `q_K`-basic functions to `G`-invariant functions,
and therefore projects uniquely to a smooth vector field on `Q`. -/
theorem existsUnique_projectedSymbol [ContMDiffConstSMul IK ∞ G K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K)
    {h : Cₛ^∞⟮IK; ℝ, V⟯} (hh : eqv.IsEquivariantSection h) :
    ∃! Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯,
      ∀ x : K, mfderiv IK IQ q_K.proj x
        ((hBK.isKirillovBracket eqv).symbolVectorField h x) = Y (q_K.proj x) := by
  apply q_K.existsUnique_projectable_vectorField ((hBK.isKirillovBracket eqv).symbolVectorField h)
  intro f g x
  suffices hinv : ∀ (g' : G) (y : K),
      vectorFieldDerivation ((hBK.isKirillovBracket eqv).symbolVectorField h)
        (f.comp q_K.projMap) (g'⁻¹ • y) =
      vectorFieldDerivation ((hBK.isKirillovBracket eqv).symbolVectorField h)
        (f.comp q_K.projMap) y by
    simpa only [inv_inv] using hinv g⁻¹ x
  intro g' y
  let F : C^∞⟮IK, K; ℝ⟯ :=
    vectorFieldDerivation ((hBK.isKirillovBracket eqv).symbolVectorField h) (f.comp q_K.projMap)
  let F_g : C^∞⟮IK, K; ℝ⟯ := F.comp (smulMap g'⁻¹)
  have hFg_spec : ∀ z : K, F_g (g' • z) = F z := fun z ↦ by
    simp only [F_g, ContMDiffMap.comp_apply, smulMap_apply, inv_smul_smul]
  obtain ⟨s, hs⟩ := eqv.exists_liftSection_apply_ne_zero y
  let h₁ := eqv.liftSection s
  have hh₁ : eqv.IsEquivariantSection h₁ := eqv.isEquivariantSection_liftSection s
  have hder : B_K (f.comp q_K.projMap • h₁) h = f.comp q_K.projMap • B_K h₁ h + F • h₁ :=
    (hBK.isKirillovBracket eqv).bracket_smul_left (f.comp q_K.projMap) h₁ h
  have heqv_lhs : eqv.IsEquivariantSection (B_K (f.comp q_K.projMap • h₁) h) :=
    hBK.isEquivariantSection_bracket eqv (eqv.isEquivariantSection_basic_smul f hh₁) hh
  have heqv_rhs1 : eqv.IsEquivariantSection (f.comp q_K.projMap • B_K h₁ h) :=
    eqv.isEquivariantSection_basic_smul f (hBK.isEquivariantSection_bracket eqv hh₁ hh)
  have heqv_F :
      (eqv.sectionAction g' : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) (F • h₁) = F • h₁ := by
    have hsub : F • h₁ = B_K (f.comp q_K.projMap • h₁) h - f.comp q_K.projMap • B_K h₁ h := by
      rw [hder]; abel
    rw [hsub, map_sub, heqv_lhs g', heqv_rhs1 g']
  have hact_F :
      (eqv.sectionAction g' : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯) (F • h₁) = F_g • h₁ := by
    rw [eqv.sectionAction_smul_function g' F F_g h₁ hFg_spec, hh₁ g']
  have heq_sec : F_g • h₁ = F • h₁ := hact_F.symm.trans heqv_F
  have hy := congrArg (fun t : Cₛ^∞⟮IK; ℝ, V⟯ ↦ t y) (sub_eq_zero.mpr heq_sec)
  rw [← sub_smul, ContMDiffSection.smul_apply, ContMDiffSection.coe_zero, Pi.zero_apply] at hy
  have hFy : (F_g - F) y = 0 := (smul_eq_zero.mp hy).resolve_right hs
  exact sub_eq_zero.mp hFy

omit [FiniteDimensional ℝ EQ] [T2Space Q] [BoundarylessManifold IQ Q] in
private theorem reducedKirillovBracket_smul_left_spec
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K)
    (s₂ : Cₛ^∞⟮IQ; ℝ, V_Q⟯)
    {Y : Cₛ^∞⟮IQ; EQ, (TangentSpace IQ : Q → Type _)⟯}
    (hY : ∀ x : K, mfderiv IK IQ q_K.proj x
      ((hBK.isKirillovBracket eqv).symbolVectorField (eqv.liftSection s₂) x) = Y (q_K.proj x))
    (f : C^∞⟮IQ, Q; ℝ⟯) (s₁ : Cₛ^∞⟮IQ; ℝ, V_Q⟯) :
    eqv.reducedKirillovBracket hBK (f • s₁) s₂ =
      f • eqv.reducedKirillovBracket hBK s₁ s₂ + (vectorFieldDerivation Y f) • s₁ := by
  apply eqv.liftSection_injective
  rw [liftSection_add, liftSection_reducedKirillovBracket, liftSection_smul_basic,
    liftSection_smul_basic, liftSection_smul_basic, liftSection_reducedKirillovBracket,
    (hBK.isKirillovBracket eqv).bracket_smul_left]
  congr 2
  ext x
  simp only [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffMap.comp_apply,
    q_K.projMap_apply, ← hY x]
  have hchain := mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
    (q_K.contMDiff_proj.mdifferentiableAt (by simp))
  have hcomp_eq : ⇑f ∘ q_K.proj = ⇑(f.comp q_K.projMap) := by
    funext y; simp [q_K.projMap_apply]
  rw [← ContinuousLinearMap.comp_apply, ← hchain, hcomp_eq]

/-- **Standard Lie-symmetry reduction of a Kirillov structure**: `reducedKirillovBracket` is a
Kirillov bracket on smooth sections of `V_Q → Q`. -/
theorem isKirillovBracket_reducedKirillovBracket [ContMDiffConstSMul IK ∞ G K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K) :
    IsKirillovBracket (eqv.reducedKirillovBracket hBK) := by
  rw [isKirillovBracket_iff]
  refine ⟨fun s ↦ ?_, fun s₁ s₂ s₃ ↦ ?_, fun s₂ ↦ ?_⟩
  · apply eqv.liftSection_injective
    rw [liftSection_reducedKirillovBracket, liftSection_zero,
      (hBK.isKirillovBracket eqv).apply_self]
  · apply eqv.liftSection_injective
    rw [liftSection_add, liftSection_add, liftSection_zero]
    simp only [liftSection_reducedKirillovBracket]
    exact (hBK.isKirillovBracket eqv).jacobi _ _ _
  · obtain ⟨Y, hY, -⟩ :=
      eqv.existsUnique_projectedSymbol hBK (eqv.isEquivariantSection_liftSection s₂)
    exact ⟨Y, eqv.reducedKirillovBracket_smul_left_spec hBK s₂ hY⟩

/-- For any `G`-equivariant section `h ∈ Γ(V)`, its Kirillov symbol `X_h ∈ 𝔛(K)` projects along
`q_K.proj` onto the Kirillov symbol `X_{h^G} ∈ 𝔛(Q)` of the reduced section `h^G`. -/
theorem mfderiv_proj_symbolVectorField [ContMDiffConstSMul IK ∞ G K]
    {B_K : Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯ →ₗ[ℝ] Cₛ^∞⟮IK; ℝ, V⟯}
    (hBK : eqv.IsCompatibleKirillov B_K)
    {h : Cₛ^∞⟮IK; ℝ, V⟯} (hh : eqv.IsEquivariantSection h) (x : K) :
    mfderiv IK IQ q_K.proj x ((hBK.isKirillovBracket eqv).symbolVectorField h x) =
      (eqv.isKirillovBracket_reducedKirillovBracket hBK).symbolVectorField
        (eqv.descendSection h hh) (q_K.proj x) := by
  let s₂ := eqv.descendSection h hh
  have hs₂ : eqv.liftSection s₂ = h := eqv.liftSection_descendSection h hh
  obtain ⟨Y, hY, -⟩ :=
    eqv.existsUnique_projectedSymbol hBK (eqv.isEquivariantSection_liftSection s₂)
  have hsym : (eqv.isKirillovBracket_reducedKirillovBracket hBK).symbolVectorField s₂ = Y :=
    (eqv.isKirillovBracket_reducedKirillovBracket hBK).symbolVectorField_eq
      (eqv.reducedKirillovBracket_smul_left_spec hBK s₂ hY)
  rw [hsym, ← hY x, hs₂]

end ReductionTheorems

end EquivariantLineBundleQuotient

end KirillovSymmetryReduction

/-! ### 3. Smooth line bundle equivalences and Kirillov isomorphisms -/

section KirillovEquivalence

/-- A **smooth real line bundle equivalence** between `V₁ → K₁` and `V₂ → K₂` covering a smooth
diffeomorphism `ψ : K₁ ≃ₘ⟮I₁, I₂⟯ K₂`, given by its fiberwise linear equivalences
`fiberEquiv x : V₁ x ≃ₗ[ℝ] V₂ (ψ x)` inducing a pullback equivalence on smooth sections. -/
structure SmoothLineBundleEquiv
    {E₁ H₁ K₁ E₂ H₂ K₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
    [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
    (V₁ : K₁ → Type*)
    [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
    [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
    [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)
    [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
    (V₂ : K₂ → Type*)
    [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
    [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)]
    [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂] where
  /-- Base diffeomorphism `ψ : K₁ ≃ₘ K₂`. -/
  baseDiffeomorph : K₁ ≃ₘ⟮I₁, I₂⟯ K₂
  /-- Fiberwise linear equivalence `Ψ_x : V₁ x ≃ₗ[ℝ] V₂ (ψ x)`. -/
  fiberEquiv : ∀ x : K₁, V₁ x ≃ₗ[ℝ] V₂ (baseDiffeomorph x)
  /-- Pullback `ℝ`-linear equivalence `Ψ* : Γ(V₂) ≃ₗ[ℝ] Γ(V₁)` sending
  `s ↦ (x ↦ (Ψ_x)⁻¹ (s (ψ x)))`. -/
  pullbackSectionEquiv : Cₛ^∞⟮I₂; ℝ, V₂⟯ ≃ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯
  /-- Pointwise formula for `pullbackSectionEquiv`: `(Ψ* s)(x) = (Ψ_x)⁻¹ (s (ψ x))`. -/
  pullbackSectionEquiv_apply : ∀ (s : Cₛ^∞⟮I₂; ℝ, V₂⟯) (x : K₁),
    pullbackSectionEquiv s x = (fiberEquiv x).symm (s (baseDiffeomorph x))

namespace SmoothLineBundleEquiv

variable {E₁ H₁ K₁ E₂ H₂ K₂ : Type*}
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace K₁] [ChartedSpace H₁ K₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [TopologicalSpace K₂] [ChartedSpace H₂ K₂]
  {V₁ : K₁ → Type*} [TopologicalSpace (TotalSpace ℝ V₁)] [∀ x, TopologicalSpace (V₁ x)]
  [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [FiberBundle ℝ V₁] [VectorBundle ℝ ℝ V₁]
  {V₂ : K₂ → Type*} [TopologicalSpace (TotalSpace ℝ V₂)] [∀ y, TopologicalSpace (V₂ y)]
  [∀ y, AddCommGroup (V₂ y)] [∀ y, Module ℝ (V₂ y)]
  [FiberBundle ℝ V₂] [VectorBundle ℝ ℝ V₂]

variable (Φ : SmoothLineBundleEquiv I₁ V₁ I₂ V₂)

/-- Bundled smooth map underlying `Φ.baseDiffeomorph`. -/
def baseMap : C^∞⟮I₁, K₁; I₂, K₂⟯ :=
  ⟨Φ.baseDiffeomorph, Φ.baseDiffeomorph.contMDiff⟩

@[simp] theorem baseMap_apply (x : K₁) : Φ.baseMap x = Φ.baseDiffeomorph x := by rfl

/-- `Φ.pullbackSectionEquiv` intertwines multiplication by `f ∈ C^∞(K₂, ℝ)` with multiplication
by `f ∘ ψ ∈ C^∞(K₁, ℝ)`. -/
@[simp] theorem pullbackSectionEquiv_smul (f : C^∞⟮I₂, K₂; ℝ⟯) (s : Cₛ^∞⟮I₂; ℝ, V₂⟯) :
    Φ.pullbackSectionEquiv (f • s) = f.comp Φ.baseMap • Φ.pullbackSectionEquiv s := by
  ext x
  rw [Φ.pullbackSectionEquiv_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    map_smul, Φ.pullbackSectionEquiv_apply, ContMDiffMap.comp_apply, baseMap_apply]

/-- Two Kirillov brackets `B₁` on `Γ(V₁)` and `B₂` on `Γ(V₂)` are **isomorphic** along `Φ` if
`B₁ (Ψ* s₁) (Ψ* s₂) = Ψ* (B₂ s₁ s₂)` for all `s₁, s₂ ∈ Γ(V₂)`. -/
def IsKirillovEquiv
    (B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯)
    (B₂ : Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯) : Prop :=
  ∀ s₁ s₂ : Cₛ^∞⟮I₂; ℝ, V₂⟯,
    B₁ (Φ.pullbackSectionEquiv s₁) (Φ.pullbackSectionEquiv s₂) =
      Φ.pullbackSectionEquiv (B₂ s₁ s₂)

theorem isKirillovEquiv_iff
    (B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯)
    (B₂ : Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯) :
    Φ.IsKirillovEquiv B₁ B₂ ↔
      ∀ s₁ s₂ : Cₛ^∞⟮I₂; ℝ, V₂⟯,
        B₁ (Φ.pullbackSectionEquiv s₁) (Φ.pullbackSectionEquiv s₂) =
          Φ.pullbackSectionEquiv (B₂ s₁ s₂) := by
  rfl

/-- **Relatedness of Kirillov symbol vector fields under a Kirillov isomorphism**:
if `B₁` and `B₂` are Kirillov brackets related by `Φ.IsKirillovEquiv B₁ B₂`, then for every
section `s ∈ Γ(V₂)`, the symbol vector field of `Ψ* s` on `K₁` and the symbol vector field of `s`
on `K₂` are `Φ.baseDiffeomorph`-related:
`mfderiv I₁ I₂ Φ.baseDiffeomorph x (X_{Ψ* s}(x)) = X_s(Φ.baseDiffeomorph x)`. -/
theorem mfderiv_symbolVectorField
    [FiniteDimensional ℝ E₁] [IsManifold I₁ ∞ K₁] [T2Space K₁]
    [FiniteDimensional ℝ E₂] [IsManifold I₂ ∞ K₂] [T2Space K₂]
    [ContMDiffVectorBundle ∞ ℝ V₁ I₁]
    {B₁ : Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I₁; ℝ, V₁⟯}
    {B₂ : Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯ →ₗ[ℝ] Cₛ^∞⟮I₂; ℝ, V₂⟯}
    (hB₁ : IsKirillovBracket B₁) (hB₂ : IsKirillovBracket B₂)
    (hEqv : Φ.IsKirillovEquiv B₁ B₂)
    (s : Cₛ^∞⟮I₂; ℝ, V₂⟯) (x : K₁) :
    mfderiv I₁ I₂ Φ.baseDiffeomorph x
        (hB₁.symbolVectorField (Φ.pullbackSectionEquiv s) x) =
      hB₂.symbolVectorField s (Φ.baseDiffeomorph x) := by
  apply tangentToPointDerivation_injective (Φ.baseDiffeomorph x)
  ext (f : C^∞⟮I₂, K₂; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
  have hchain := mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
    (Φ.baseDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  rw [← ContinuousLinearMap.comp_apply, ← hchain,
    show ⇑f ∘ ⇑Φ.baseDiffeomorph = ⇑(f.comp Φ.baseMap) from rfl]
  -- Compare `vectorFieldDerivation (X_{Ψ* s}) (f ∘ ψ)` and `(vectorFieldDerivation (X_s) f) ∘ ψ`
  -- by testing against smooth sections of `V₁`.
  have hderiv_eq :
      vectorFieldDerivation (hB₁.symbolVectorField (Φ.pullbackSectionEquiv s)) (f.comp Φ.baseMap) =
        (vectorFieldDerivation (hB₂.symbolVectorField s) f).comp Φ.baseMap := by
    apply sub_eq_zero.mp
    apply eq_zero_of_forall_smul_section_eq_zero (I := I₁) (V := V₁)
    intro h₁
    let s₁ := Φ.pullbackSectionEquiv.symm h₁
    have hs₁ : Φ.pullbackSectionEquiv s₁ = h₁ := Φ.pullbackSectionEquiv.apply_symm_apply h₁
    have eq1 : B₁ (f.comp Φ.baseMap • h₁) (Φ.pullbackSectionEquiv s) =
        f.comp Φ.baseMap • B₁ h₁ (Φ.pullbackSectionEquiv s) +
          vectorFieldDerivation (hB₁.symbolVectorField (Φ.pullbackSectionEquiv s))
            (f.comp Φ.baseMap) • h₁ :=
      hB₁.bracket_smul_left (f.comp Φ.baseMap) h₁ (Φ.pullbackSectionEquiv s)
    have eq2 : B₁ (f.comp Φ.baseMap • h₁) (Φ.pullbackSectionEquiv s) =
        f.comp Φ.baseMap • B₁ h₁ (Φ.pullbackSectionEquiv s) +
          ((vectorFieldDerivation (hB₂.symbolVectorField s) f).comp Φ.baseMap) • h₁ := by
      rw [← hs₁, ← Φ.pullbackSectionEquiv_smul f s₁, hEqv (f • s₁) s,
        hB₂.bracket_smul_left f s₁ s, map_add, Φ.pullbackSectionEquiv_smul,
        Φ.pullbackSectionEquiv_smul, ← hEqv s₁ s]
    have hcancel := add_left_cancel (eq1.symm.trans eq2)
    rw [sub_smul, hcancel, sub_self]
  have hx := congrArg (fun g : C^∞⟮I₁, K₁; ℝ⟯ ↦ g x) hderiv_eq
  simpa only [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffMap.comp_apply,
    baseMap_apply] using hx

end SmoothLineBundleEquiv

end KirillovEquivalence

end Kirillov
