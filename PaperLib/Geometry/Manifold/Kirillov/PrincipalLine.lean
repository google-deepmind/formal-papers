module

public import PaperLib.Geometry.Manifold.Kirillov.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Associated Line Bundles of Principal Scaling Bundles and Homogeneous Functions

This module constructs the smooth real line bundle `L → K` and its dual line bundle `L* → K`
associated with a smooth principal quotient `q : P → K` of a Lie group `G` and a smooth real
character `χ : G →* ℝˣ` (covering both `ℝ⁺` and `ℝ \ {0}` with the standard identity character).

It establishes the canonical one-to-one correspondence between smooth `χ`-homogeneous functions
`H : P → ℝ` satisfying `H (g • x) = (χ g : ℝ) * H x` and smooth sections `h : Γ(L*)` of the dual
associated line bundle `L* → K`, together with the explicit pairing formula
`⟨h_H (q x), [x, t]⟩ = t * H x` and the pullback compatibility
`H_{f • h} = (f ∘ q) * H_h`.

It also proves smooth descent along a principal quotient, surjectivity of the differential of the
quotient projection, projectability of invariant vector fields, and Lie-bracket relatedness of
projected vector fields.

## Main declarations

- `Kirillov.SmoothPrincipalQuotient`: a smooth surjective projection `proj : P → K` with a smooth
  free left Lie group action transitive on fibers and admitting smooth local trivializations
  `(U, σ, τ)`.
- `Kirillov.SmoothRealCharacter`: a smooth group homomorphism `χ : G →* ℝˣ`.
- `Kirillov.SmoothPrincipalQuotient.associatedLineCore`,
  `Kirillov.SmoothPrincipalQuotient.AssociatedLine`,
  `Kirillov.SmoothPrincipalQuotient.associatedDualLineCore`,
  `Kirillov.SmoothPrincipalQuotient.AssociatedDualLine`: native `ContMDiffVectorBundle` line bundles
  `L = (P × ℝ) / G` and `L* → K`.
- `Kirillov.SmoothPrincipalQuotient.associatedLineMk`: the canonical quotient map
  `(x, t) ↦ [x, t] ∈ L_{q x}` satisfying `[g • x, (χ g)⁻¹ * t] = [x, t]`.
- `Kirillov.SmoothPrincipalQuotient.associatedDualPairing`: the canonical fiberwise bilinear
  pairing `L*_k × L_k → ℝ`.
- `Kirillov.SmoothPrincipalQuotient.homogeneousFunctionsEquivSections`: the `ℝ`-linear equivalence
  identifying smooth `χ`-homogeneous functions `H : P → ℝ` with smooth sections
  `Cₛ^∞⟮IK; ℝ, AssociatedDualLine⟯`, respecting multiplication by basic functions `f ∘ q` and
  satisfying `⟨h_H (q x), [x, t]⟩ = t * H x`.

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

/-! ### Smooth principal quotients and smooth real characters -/

/-- A **smooth principal quotient** consists of a smooth surjective projection `proj : P → K`
together with a smooth left action of a Lie group `G` on `P` that is free and transitive on each
fiber of `proj` and admits smooth local sections with smooth group coordinates around every point
of `K`. -/
structure SmoothPrincipalQuotient
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*) [TopologicalSpace G] [ChartedSpace HG G] [Group G]
    {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
    (IP : ModelWithCorners ℝ EP HP) (P : Type*) [TopologicalSpace P] [ChartedSpace HP P]
    {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK) (K : Type*) [TopologicalSpace K] [ChartedSpace HK K]
    [MulAction G P] where
  /-- The quotient projection `p : P → K`. -/
  proj : P → K
  /-- The projection `p` is smooth. -/
  contMDiff_proj : ContMDiff IP IK ∞ proj
  /-- The projection `p` is surjective. -/
  surjective_proj : Function.Surjective proj
  /-- The projection `p` is `G`-invariant. -/
  proj_smul : ∀ (g : G) (x : P), proj (g • x) = proj x
  /-- `G` acts transitively on each fiber of `p`. -/
  exists_smul_eq : ∀ {x y : P}, proj x = proj y → ∃ g : G, g • x = y
  /-- `G` acts freely on `P`. -/
  smul_injective : ∀ {g₁ g₂ : G} {x : P}, g₁ • x = g₂ • x → g₁ = g₂
  /-- Local trivializability: around every `k₀ ∈ K` there is an open set `U`, a smooth local
  section `σ : U → P`, and a smooth local group coordinate `τ : proj⁻¹(U) → G` such that
  `τ(x) • σ(proj x) = x`. -/
  exists_local_section : ∀ k₀ : K, ∃ (U : Set K) (σ : K → P),
    IsOpen U ∧ k₀ ∈ U ∧ ContMDiffOn IK IP ∞ σ U ∧ (∀ k ∈ U, proj (σ k) = k) ∧
    ∃ (τ : P → G), ContMDiffOn IP IG ∞ τ (proj ⁻¹' U) ∧
      ∀ x, proj x ∈ U → τ x • σ (proj x) = x

/-- Smooth real character `χ : G →* ℝˣ` (smooth as a map `G → ℝ`). -/
structure SmoothRealCharacter
    {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG) (G : Type*)
    [TopologicalSpace G] [ChartedSpace HG G] [Group G] where
  /-- Underlying multiplicative homomorphism `G →* ℝˣ`. -/
  toMonoidHom : G →* ℝˣ
  /-- Smoothness of the real-valued map `g ↦ (χ g : ℝ)`. -/
  contMDiff_val : ContMDiff IG 𝓘(ℝ, ℝ) ∞ (fun g : G ↦ (toMonoidHom g : ℝ))

namespace SmoothRealCharacter

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G] [Group G]

/-- Pointwise evaluation of a smooth real character in `ℝ`. -/
def eval (χ : SmoothRealCharacter IG G) (g : G) : ℝ :=
  (χ.toMonoidHom g : ℝ)

/-- Unfolding equation for `SmoothRealCharacter.eval`. -/
theorem eval_def (χ : SmoothRealCharacter IG G) (g : G) :
    χ.eval g = (χ.toMonoidHom g : ℝ) := by rfl

@[simp] theorem eval_one (χ : SmoothRealCharacter IG G) : χ.eval 1 = 1 := by
  simp [eval]

@[simp] theorem eval_mul (χ : SmoothRealCharacter IG G) (g₁ g₂ : G) :
    χ.eval (g₁ * g₂) = χ.eval g₁ * χ.eval g₂ := by
  simp [eval]

@[simp] theorem eval_inv (χ : SmoothRealCharacter IG G) (g : G) :
    χ.eval g⁻¹ = (χ.eval g)⁻¹ := by
  simp [eval]

theorem eval_ne_zero (χ : SmoothRealCharacter IG G) (g : G) : χ.eval g ≠ 0 :=
  Units.ne_zero (χ.toMonoidHom g)

/-- The inverse smooth real character `g ↦ (χ g)⁻¹`. -/
def inv [LieGroup IG ∞ G] (χ : SmoothRealCharacter IG G) : SmoothRealCharacter IG G where
  toMonoidHom :=
    { toFun := fun g ↦ (χ.toMonoidHom g)⁻¹
      map_one' := by simp
      map_mul' := fun g₁ g₂ ↦ by
        apply Units.ext
        simp only [map_mul, Units.val_mul, Units.val_inv_eq_inv_val]
        ring }
  contMDiff_val :=
    (χ.contMDiff_val.comp (contMDiff_inv (I := IG) (n := ∞))).congr fun g ↦ by
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply, map_inv]

@[simp] theorem eval_inv_char [LieGroup IG ∞ G] (χ : SmoothRealCharacter IG G) (g : G) :
    χ.inv.eval g = (χ.eval g)⁻¹ := by
  simp [inv, eval]

end SmoothRealCharacter

namespace SmoothPrincipalQuotient

section Basic

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction G P]

variable (q : SmoothPrincipalQuotient IG G IP P IK K)

/-- The projection as a bundled smooth map `C^∞⟮IP, P; IK, K⟯`. -/
def projMap : C^∞⟮IP, P; IK, K⟯ :=
  ⟨q.proj, q.contMDiff_proj⟩

@[simp] theorem projMap_apply (x : P) : q.projMap x = q.proj x := by rfl

/-- The unique group element `g ∈ G` with `g • x = y` when `q.proj x = q.proj y`. -/
def div {x y : P} (h : q.proj x = q.proj y) : G :=
  (q.exists_smul_eq h).choose

/-- Characterization of `SmoothPrincipalQuotient.div`: `q.div h • x = y`. -/
@[simp] theorem div_smul {x y : P} (h : q.proj x = q.proj y) : q.div h • x = y :=
  (q.exists_smul_eq h).choose_spec

/-- Uniqueness of `SmoothPrincipalQuotient.div`: if `g • x = y`, then `q.div h = g`. -/
theorem div_eq_of_smul_eq {x y : P} (h : q.proj x = q.proj y) {g : G} (hg : g • x = y) :
    q.div h = g :=
  q.smul_injective ((q.div_smul h).trans hg.symm)

/-- `q.div rfl = 1`. -/
@[simp] theorem div_self (x : P) : q.div (rfl : q.proj x = q.proj x) = 1 :=
  q.div_eq_of_smul_eq rfl (one_smul G x)

/-- Cocycle identity for `q.div`: `q.div h₂ * q.div h₁ = q.div (h₁.trans h₂)`. -/
theorem div_mul_div {x y z : P} (h₁ : q.proj x = q.proj y) (h₂ : q.proj y = q.proj z) :
    q.div h₂ * q.div h₁ = q.div (h₁.trans h₂) := by
  symm
  apply q.div_eq_of_smul_eq
  rw [mul_smul, q.div_smul h₁, q.div_smul h₂]

/-- Left action in the second argument multiplies `q.div` on the left. -/
theorem div_smul_right {x y : P} (h : q.proj x = q.proj y) (g : G) :
    q.div (h.trans (q.proj_smul g y).symm) = g * q.div h := by
  apply q.div_eq_of_smul_eq
  rw [mul_smul, q.div_smul h]

/-- Left action in the first argument multiplies `q.div` on the right by `g⁻¹`. -/
theorem div_smul_left {x y : P} (h : q.proj x = q.proj y) (g : G) :
    q.div ((q.proj_smul g x).trans h) = q.div h * g⁻¹ := by
  apply q.div_eq_of_smul_eq
  rw [mul_smul, inv_smul_smul, q.div_smul h]

/-- Chosen open trivializing neighborhood around `k₀ ∈ K`. -/
def trivOpen (k₀ : K) : Set K :=
  (q.exists_local_section k₀).choose

/-- Chosen local smooth section over `q.trivOpen k₀`. -/
def localSection (k₀ : K) : K → P :=
  (q.exists_local_section k₀).choose_spec.choose

/-- Chosen local smooth group coordinate on `q.proj ⁻¹' q.trivOpen k₀`. -/
def localCoord (k₀ : K) : P → G :=
  (q.exists_local_section k₀).choose_spec.choose_spec.2.2.2.2.choose

theorem isOpen_trivOpen (k₀ : K) : IsOpen (q.trivOpen k₀) :=
  (q.exists_local_section k₀).choose_spec.choose_spec.1

theorem mem_trivOpen_self (k₀ : K) : k₀ ∈ q.trivOpen k₀ :=
  (q.exists_local_section k₀).choose_spec.choose_spec.2.1

theorem contMDiffOn_localSection (k₀ : K) :
    ContMDiffOn IK IP ∞ (q.localSection k₀) (q.trivOpen k₀) :=
  (q.exists_local_section k₀).choose_spec.choose_spec.2.2.1

theorem proj_localSection {k₀ k : K} (hk : k ∈ q.trivOpen k₀) :
    q.proj (q.localSection k₀ k) = k :=
  (q.exists_local_section k₀).choose_spec.choose_spec.2.2.2.1 k hk

theorem contMDiffOn_localCoord (k₀ : K) :
    ContMDiffOn IP IG ∞ (q.localCoord k₀) (q.proj ⁻¹' q.trivOpen k₀) :=
  (q.exists_local_section k₀).choose_spec.choose_spec.2.2.2.2.choose_spec.1

theorem localCoord_smul_localSection (k₀ : K) {x : P} (hx : q.proj x ∈ q.trivOpen k₀) :
    q.localCoord k₀ x • q.localSection k₀ (q.proj x) = x :=
  (q.exists_local_section k₀).choose_spec.choose_spec.2.2.2.2.choose_spec.2 x hx

/-- `q.localCoord k₀` agrees with `q.div` from the local section. -/
theorem localCoord_eq_div (k₀ : K) {x : P} (hx : q.proj x ∈ q.trivOpen k₀) :
    q.localCoord k₀ x = q.div (q.proj_localSection hx) := by
  symm
  exact q.div_eq_of_smul_eq (q.proj_localSection hx) (q.localCoord_smul_localSection k₀ hx)

/-- Equivariance of `q.localCoord k₀`: `localCoord k₀ (g • x) = g * localCoord k₀ x`. -/
theorem localCoord_smul (k₀ : K) (g : G) {x : P} (hx : q.proj x ∈ q.trivOpen k₀) :
    q.localCoord k₀ (g • x) = g * q.localCoord k₀ x := by
  have hgx : q.proj (g • x) ∈ q.trivOpen k₀ := by rwa [q.proj_smul]
  apply q.smul_injective (x := q.localSection k₀ (q.proj x))
  have h1 := q.localCoord_smul_localSection k₀ hgx
  rw [q.proj_smul] at h1
  rw [h1, mul_smul, q.localCoord_smul_localSection k₀ hx]

/-- At a point of the local section, `localCoord k₀ (localSection k₀ k) = 1`. -/
@[simp] theorem localCoord_localSection (k₀ : K) {k : K} (hk : k ∈ q.trivOpen k₀) :
    q.localCoord k₀ (q.localSection k₀ k) = 1 := by
  have hx : q.proj (q.localSection k₀ k) ∈ q.trivOpen k₀ := by rwa [q.proj_localSection hk]
  apply q.smul_injective (x := q.localSection k₀ k)
  have h1 := q.localCoord_smul_localSection k₀ hx
  rw [q.proj_localSection hk] at h1
  rw [h1, one_smul]

/-- Transition function `g_{i, j}(k) ∈ G` satisfying
`localSection j k = transition i j k • localSection i k` for `k ∈ trivOpen i ∩ trivOpen j`. -/
def transition (i j : K) (k : K) : G :=
  q.localCoord i (q.localSection j k)

/-- On overlaps `trivOpen i ∩ trivOpen j`,
`transition i j k • localSection i k = localSection j k`. -/
theorem transition_smul_localSection {i j k : K} (hi : k ∈ q.trivOpen i) (hj : k ∈ q.trivOpen j) :
    q.transition i j k • q.localSection i k = q.localSection j k := by
  have hmem : q.proj (q.localSection j k) ∈ q.trivOpen i := by rwa [q.proj_localSection hj]
  have h := q.localCoord_smul_localSection i hmem
  rwa [q.proj_localSection hj] at h

/-- Smoothness of the transition function `transition i j` on `trivOpen i ∩ trivOpen j`. -/
theorem contMDiffOn_transition (i j : K) :
    ContMDiffOn IK IG ∞ (q.transition i j) (q.trivOpen i ∩ q.trivOpen j) := by
  refine (q.contMDiffOn_localCoord i).comp
    ((q.contMDiffOn_localSection j).mono inter_subset_right) ?_
  intro k hk
  change q.proj (q.localSection j k) ∈ q.trivOpen i
  rw [q.proj_localSection hk.2]
  exact hk.1

/-- Change of local coordinate: `localCoord i x = localCoord j x * transition i j (proj x)`. -/
theorem localCoord_eq_mul_transition {i j : K} {x : P}
    (hi : q.proj x ∈ q.trivOpen i) (hj : q.proj x ∈ q.trivOpen j) :
    q.localCoord i x = q.localCoord j x * q.transition i j (q.proj x) := by
  apply q.smul_injective (x := q.localSection i (q.proj x))
  rw [mul_smul, q.transition_smul_localSection hi hj,
    q.localCoord_smul_localSection j hj, q.localCoord_smul_localSection i hi]

/-- Cocycle identity for transition functions:
`transition j l k * transition i j k = transition i l k`. -/
theorem transition_mul_transition {i j l k : K}
    (hi : k ∈ q.trivOpen i) (hj : k ∈ q.trivOpen j) (hl : k ∈ q.trivOpen l) :
    q.transition j l k * q.transition i j k = q.transition i l k := by
  apply q.smul_injective (x := q.localSection i k)
  rw [mul_smul, q.transition_smul_localSection hi hj, q.transition_smul_localSection hj hl,
    q.transition_smul_localSection hi hl]

/-- Self-transition is `1` on `trivOpen i`. -/
@[simp] theorem transition_self {i k : K} (hi : k ∈ q.trivOpen i) :
    q.transition i i k = 1 :=
  q.localCoord_localSection i hi

/-- Inverse transition identity: `transition j i k = (transition i j k)⁻¹`. -/
theorem transition_symm {i j k : K} (hi : k ∈ q.trivOpen i) (hj : k ∈ q.trivOpen j) :
    q.transition j i k = (q.transition i j k)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [q.transition_mul_transition hi hj hi, q.transition_self hi]

/-- **Smooth descent along a principal quotient**: a function `f : K → N` is smooth iff `f ∘ q.proj`
is smooth. -/
theorem contMDiff_comp_proj_iff {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
    {f : K → N} :
    ContMDiff IP IN ∞ (f ∘ q.proj) ↔ ContMDiff IK IN ∞ f := by
  constructor
  · intro hf k₀
    have hcomp : ContMDiffOn IK IN ∞ ((f ∘ q.proj) ∘ q.localSection k₀) (q.trivOpen k₀) :=
      hf.comp_contMDiffOn (q.contMDiffOn_localSection k₀)
    have heq : EqOn ((f ∘ q.proj) ∘ q.localSection k₀) f (q.trivOpen k₀) := fun k hk ↦ by
      simp only [Function.comp_apply, q.proj_localSection hk]
    exact (hcomp.congr heq.symm).contMDiffAt
      ((q.isOpen_trivOpen k₀).mem_nhds (q.mem_trivOpen_self k₀))
  · intro hf
    exact hf.comp q.contMDiff_proj

/-- **Smooth descent of a `G`-invariant function**: any smooth `G`-invariant function `F : P → N`
descends uniquely to a smooth function `f : K → N` with `f ∘ q.proj = F`. -/
theorem existsUnique_contMDiff_comp_proj_eq {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
    [TopologicalSpace N] [ChartedSpace HN N]
    {F : P → N} (hF : ContMDiff IP IN ∞ F) (hinv : ∀ (g : G) (x : P), F (g • x) = F x) :
    ∃! f : C^∞⟮IK, K; IN, N⟯, ∀ x : P, f (q.proj x) = F x := by
  let fFun : K → N := fun k ↦ F (q.localSection k k)
  have hcomp : ∀ x : P, fFun (q.proj x) = F x := fun x ↦ by
    dsimp only [fFun]
    have hx : q.proj x ∈ q.trivOpen (q.proj x) := q.mem_trivOpen_self (q.proj x)
    calc F (q.localSection (q.proj x) (q.proj x))
        = F (q.localCoord (q.proj x) x • q.localSection (q.proj x) (q.proj x)) := (hinv _ _).symm
      _ = F x := by rw [q.localCoord_smul_localSection (q.proj x) hx]
  have hfSmooth : ContMDiff IK IN ∞ fFun := by
    rw [← q.contMDiff_comp_proj_iff]
    exact hF.congr hcomp
  refine ⟨⟨fFun, hfSmooth⟩, hcomp, fun g hg ↦ ?_⟩
  ext k
  obtain ⟨x, rfl⟩ := q.surjective_proj k
  exact (hg x).trans (hcomp x).symm

end Basic

section DifferentialAndProjection

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction G P]

variable (q : SmoothPrincipalQuotient IG G IP P IK K)

/-- **Differential surjectivity**: `mfderiv IP IK q.proj x` is surjective at every `x ∈ P`
(since `k ↦ localCoord (proj x) x • localSection (proj x) k` is a smooth local right inverse
passing through `x`). -/
theorem mfderiv_proj_surjective [ContMDiffConstSMul IP ∞ G P] (x : P) :
    Function.Surjective (mfderiv IP IK q.proj x) := by
  let k₀ := q.proj x
  have hk₀ : k₀ ∈ q.trivOpen k₀ := q.mem_trivOpen_self k₀
  let σ₀ : K → P := fun k ↦ q.localCoord k₀ x • q.localSection k₀ k
  have hσ₀_smooth : ContMDiffAt IK IP ∞ σ₀ k₀ :=
    (contMDiff_const_smul (I := IP) (q.localCoord k₀ x)).contMDiffAt.comp k₀
      ((q.contMDiffOn_localSection k₀).contMDiffAt ((q.isOpen_trivOpen k₀).mem_nhds hk₀))
  have hσ₀_x : σ₀ k₀ = x := q.localCoord_smul_localSection k₀ hk₀
  have hright : q.proj ∘ σ₀ =ᶠ[𝓝 k₀] id := by
    filter_upwards [(q.isOpen_trivOpen k₀).mem_nhds hk₀] with k hk
    simp only [Function.comp_apply, σ₀, q.proj_smul, q.proj_localSection hk, id_eq]
  intro v
  refine ⟨mfderiv IK IP σ₀ k₀ v, ?_⟩
  have h1 : HasMFDerivAt IK IK (q.proj ∘ σ₀) k₀ (ContinuousLinearMap.id ℝ (TangentSpace IK k₀)) :=
    (hasMFDerivAt_id k₀).congr_of_eventuallyEq hright
  have h2 : HasMFDerivAt IK IK (q.proj ∘ σ₀) k₀
      ((mfderiv IP IK q.proj x).comp (mfderiv IK IP σ₀ k₀)) := by
    have hp : HasMFDerivAt IP IK q.proj (σ₀ k₀) (mfderiv IP IK q.proj (σ₀ k₀)) :=
      (hσ₀_x.symm ▸ (q.contMDiff_proj x).mdifferentiableAt (by simp)).hasMFDerivAt
    have hs : HasMFDerivAt IK IP σ₀ k₀ (mfderiv IK IP σ₀ k₀) :=
      (hσ₀_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
    have hcomp := hp.comp k₀ hs
    exact Eq.ndrec (motive := fun z ↦
        HasMFDerivAt IK IK (q.proj ∘ σ₀) k₀
          ((mfderiv IP IK q.proj z).comp (mfderiv IK IP σ₀ k₀)))
      hcomp hσ₀_x
  have heq : (mfderiv IP IK q.proj x).comp (mfderiv IK IP σ₀ k₀) =
      ContinuousLinearMap.id ℝ (TangentSpace IK k₀) :=
    h2.mfderiv.symm.trans h1.mfderiv
  exact DFunLike.congr_fun heq v

/-- **Projectability of `G`-invariant vector fields**: if a smooth vector field `X` on `P`
sends `q.proj`-basic smooth functions to `G`-invariant smooth functions, then `X` is
`q.proj`-projectable to a unique smooth vector field `Y` on `K`. -/
theorem existsUnique_projectable_vectorField [IsManifold IP ∞ P] [IsManifold IK ∞ K]
    [FiniteDimensional ℝ EK] [T2Space K] [BoundarylessManifold IK K]
    (X : Cₛ^∞⟮IP; EP, (TangentSpace IP : P → Type _)⟯)
    (hX : ∀ (f : C^∞⟮IK, K; ℝ⟯) (g : G) (x : P),
      vectorFieldDerivation X (f.comp q.projMap) (g • x) =
        vectorFieldDerivation X (f.comp q.projMap) x) :
    ∃! Y : Cₛ^∞⟮IK; EK, (TangentSpace IK : K → Type _)⟯,
      ∀ x : P, mfderiv IP IK q.proj x (X x) = Y (q.proj x) := by
  have hdesc : ∀ f : C^∞⟮IK, K; ℝ⟯,
      ∃! d : C^∞⟮IK, K; ℝ⟯, ∀ x : P, d (q.proj x) =
        vectorFieldDerivation X (f.comp q.projMap) x := fun f ↦
    q.existsUnique_contMDiff_comp_proj_eq (vectorFieldDerivation X (f.comp q.projMap)).contMDiff
      (hX f)
  let Dfun : C^∞⟮IK, K; ℝ⟯ → C^∞⟮IK, K; ℝ⟯ := fun f ↦ (hdesc f).choose
  have hDfun : ∀ (f : C^∞⟮IK, K; ℝ⟯) (x : P),
      Dfun f (q.proj x) = vectorFieldDerivation X (f.comp q.projMap) x :=
    fun f ↦ (hdesc f).choose_spec.1
  let D : Derivation ℝ C^∞⟮IK, K; ℝ⟯ C^∞⟮IK, K; ℝ⟯ :=
    Derivation.mk'
      { toFun := Dfun
        map_add' := fun f₁ f₂ ↦ by
          ext k; obtain ⟨x, rfl⟩ := q.surjective_proj k
          have hcomp : (f₁ + f₂).comp q.projMap = f₁.comp q.projMap + f₂.comp q.projMap := rfl
          rw [ContMDiffMap.coe_add, Pi.add_apply, hDfun, hDfun, hDfun, hcomp, map_add,
            ContMDiffMap.coe_add, Pi.add_apply]
        map_smul' := fun c f ↦ by
          ext k; obtain ⟨x, rfl⟩ := q.surjective_proj k
          have hcomp : (c • f).comp q.projMap = c • (f.comp q.projMap) := rfl
          rw [RingHom.id_apply, ContMDiffMap.coe_smul, Pi.smul_apply, hDfun, hDfun, hcomp,
            Derivation.map_smul, ContMDiffMap.coe_smul, Pi.smul_apply] }
      fun f₁ f₂ ↦ by
        ext k; obtain ⟨x, rfl⟩ := q.surjective_proj k
        have hcomp : (f₁ * f₂).comp q.projMap = f₁.comp q.projMap * f₂.comp q.projMap := rfl
        change Dfun (f₁ * f₂) (q.proj x) = (f₁ * Dfun f₂ + f₂ * Dfun f₁) (q.proj x)
        rw [hDfun, hcomp, Derivation.leibniz, ContMDiffMap.coe_add, Pi.add_apply,
          ContMDiffMap.coe_add, Pi.add_apply]
        change f₁ (q.proj x) * vectorFieldDerivation X (f₂.comp q.projMap) x +
            f₂ (q.proj x) * vectorFieldDerivation X (f₁.comp q.projMap) x =
          f₁ (q.proj x) * Dfun f₂ (q.proj x) + f₂ (q.proj x) * Dfun f₁ (q.proj x)
        rw [hDfun, hDfun]
  let Y : Cₛ^∞⟮IK; EK, (TangentSpace IK : K → Type _)⟯ := derivationEquivSmoothVectorField D
  have hY : ∀ x : P, mfderiv IP IK q.proj x (X x) = Y (q.proj x) := fun x ↦ by
    apply tangentToPointDerivation_injective (q.proj x)
    ext (f : C^∞⟮IK, K; ℝ⟯)
    rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
    have h1 : mvfderiv IK f (q.proj x) (Y (q.proj x)) = D f (q.proj x) := by
      have hy : Y (q.proj x) = D.vectorField (q.proj x) :=
        Derivation.derivationEquivSmoothVectorField_apply_apply D (q.proj x)
      rw [hy, D.mvfderiv_vectorField]
    have h2 : D f (q.proj x) = vectorFieldDerivation X (f.comp q.projMap) x := hDfun f x
    have h3 : vectorFieldDerivation X (f.comp q.projMap) x =
        mvfderiv IP (f.comp q.projMap) x (X x) :=
      ContMDiffSection.vectorFieldDerivation_apply_apply X (f.comp q.projMap) x
    have hchain := mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
      (q.contMDiff_proj.mdifferentiableAt (by simp))
    rw [h1, h2, h3, show ⇑(f.comp q.projMap) = ⇑f ∘ q.proj from rfl, hchain,
      ContinuousLinearMap.comp_apply]
  refine ⟨Y, hY, fun Y' hY' ↦ ?_⟩
  ext k
  obtain ⟨x, rfl⟩ := q.surjective_proj k
  exact (hY' x).symm.trans (hY x)

/-- If two smooth vector fields `X₁, X₂` on `P` project along `q.proj` to `Y₁, Y₂` on `K`, then
their Lie bracket `[X₁, X₂]` projects to `[Y₁, Y₂]`. -/
theorem mfderiv_proj_mlieBracket [IsManifold IP ∞ P] [IsManifold IK ∞ K]
    [CompleteSpace EP] [FiniteDimensional ℝ EK] [T2Space K]
    {X₁ X₂ : Cₛ^∞⟮IP; EP, (TangentSpace IP : P → Type _)⟯}
    {Y₁ Y₂ : Cₛ^∞⟮IK; EK, (TangentSpace IK : K → Type _)⟯}
    (h₁ : ∀ x : P, mfderiv IP IK q.proj x (X₁ x) = Y₁ (q.proj x))
    (h₂ : ∀ x : P, mfderiv IP IK q.proj x (X₂ x) = Y₂ (q.proj x))
    (x : P) :
    mfderiv IP IK q.proj x (mlieBracket IP X₁ X₂ x) = mlieBracket IK Y₁ Y₂ (q.proj x) := by
  have h2P : minSmoothness ℝ 2 ≤ ∞ := by
    rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out
  have : IsManifold IP (minSmoothness ℝ 2) P := .of_le h2P
  have : IsManifold IK (minSmoothness ℝ 2) K := .of_le h2P
  apply tangentToPointDerivation_injective (q.proj x)
  ext (f : C^∞⟮IK, K; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
  have hrel (X : Cₛ^∞⟮IP; EP, (TangentSpace IP : P → Type _)⟯)
      (Y : Cₛ^∞⟮IK; EK, (TangentSpace IK : K → Type _)⟯)
      (hXY : ∀ y : P, mfderiv IP IK q.proj y (X y) = Y (q.proj y))
      (g : C^∞⟮IK, K; ℝ⟯) (y : P) :
      mvfderiv IP (g.comp q.projMap) y (X y) = mvfderiv IK g (q.proj y) (Y (q.proj y)) := by
    have hchain := mvfderiv_comp y (g.contMDiff.mdifferentiableAt (by simp))
      (q.contMDiff_proj.mdifferentiableAt (by simp))
    rw [show ⇑(g.comp q.projMap) = ⇑g ∘ q.proj from rfl, hchain,
      ContinuousLinearMap.comp_apply, hXY y]
  have hchain := mvfderiv_comp x (f.contMDiff.mdifferentiableAt (by simp))
    (q.contMDiff_proj.mdifferentiableAt (by simp))
  rw [← ContinuousLinearMap.comp_apply, ← hchain, show ⇑f ∘ q.proj = ⇑(f.comp q.projMap) from rfl]
  rw [mvfderiv_mlieBracket (f.comp q.projMap).contMDiff.contMDiffAt h2P
      (X₁.contMDiff.mdifferentiableAt (by simp)) (X₂.contMDiff.mdifferentiableAt (by simp)),
    mvfderiv_mlieBracket f.contMDiff.contMDiffAt h2P
      (Y₁.contMDiff.mdifferentiableAt (by simp)) (Y₂.contMDiff.mdifferentiableAt (by simp))]
  have eq1 : (fun y ↦ mvfderiv IP (f.comp q.projMap) y (X₂ y)) =
      ⇑((vectorFieldDerivation Y₂ f).comp q.projMap) := by
    funext y
    exact (hrel X₂ Y₂ h₂ f y).trans (ContMDiffSection.vectorFieldDerivation_apply_apply Y₂ f _).symm
  have eq2 : (fun y ↦ mvfderiv IP (f.comp q.projMap) y (X₁ y)) =
      ⇑((vectorFieldDerivation Y₁ f).comp q.projMap) := by
    funext y
    exact (hrel X₁ Y₁ h₁ f y).trans (ContMDiffSection.vectorFieldDerivation_apply_apply Y₁ f _).symm
  have eq3 : (fun k ↦ mvfderiv IK f k (Y₂ k)) = ⇑(vectorFieldDerivation Y₂ f) := by
    funext k; exact (ContMDiffSection.vectorFieldDerivation_apply_apply Y₂ f k).symm
  have eq4 : (fun k ↦ mvfderiv IK f k (Y₁ k)) = ⇑(vectorFieldDerivation Y₁ f) := by
    funext k; exact (ContMDiffSection.vectorFieldDerivation_apply_apply Y₁ f k).symm
  rw [eq1, eq2, eq3, eq4, hrel X₁ Y₁ h₁, hrel X₂ Y₂ h₂]

end DifferentialAndProjection

/-! ### Homogeneous functions on a principal space -/

section HomogeneousFunctionsSpace

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction G P]

/-- The `ℝ`-vector space of smooth `χ`-homogeneous functions `H : P → ℝ`, i.e., smooth functions
satisfying `H (g • x) = χ.eval g * H x` for all `g ∈ G` and `x ∈ P`. -/
def homogeneousFunctions (χ : SmoothRealCharacter IG G) : Submodule ℝ C^∞⟮IP, P; ℝ⟯ where
  carrier := {H : C^∞⟮IP, P; ℝ⟯ | ∀ (g : G) (x : P), H (g • x) = χ.eval g * H x}
  add_mem' {H₁ H₂} h₁ h₂ g x := by
    have eq1 : H₁ (g • x) = χ.eval g * H₁ x := h₁ g x
    have eq2 : H₂ (g • x) = χ.eval g * H₂ x := h₂ g x
    simp only [ContMDiffMap.coe_add, Pi.add_apply, eq1, eq2, mul_add]
  zero_mem' g x := by
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply, mul_zero]
  smul_mem' c {H} hH g x := by
    have eq1 : H (g • x) = χ.eval g * H x := hH g x
    simp only [ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul, eq1]
    ring

@[simp] theorem mem_homogeneousFunctions (χ : SmoothRealCharacter IG G) (H : C^∞⟮IP, P; ℝ⟯) :
    H ∈ homogeneousFunctions (IP := IP) (P := P) χ ↔
      ∀ (g : G) (x : P), H (g • x) = χ.eval g * H x :=
  Iff.rfl

/-- Multiplying a `χ`-homogeneous function by a `q.proj`-basic function `(f ∘ q)` yields a
`χ`-homogeneous function. -/
theorem basic_mul_mem_homogeneousFunctions (q : SmoothPrincipalQuotient IG G IP P IK K)
    (χ : SmoothRealCharacter IG G) (f : C^∞⟮IK, K; ℝ⟯)
    {H : C^∞⟮IP, P; ℝ⟯} (hH : H ∈ homogeneousFunctions (IP := IP) (P := P) χ) :
    f.comp q.projMap * H ∈ homogeneousFunctions (IP := IP) (P := P) χ := fun g x ↦ by
  have h : H (g • x) = χ.eval g * H x := hH g x
  simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.comp_apply, projMap_apply,
    q.proj_smul, h]
  ring

end HomogeneousFunctionsSpace

/-! ### Associated line bundle `L`, dual line bundle `L*`, and section correspondence -/

section AssociatedLineBundles

variable {EG HG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} {G : Type*} [TopologicalSpace G] [ChartedSpace HG G]
  [Group G] [LieGroup IG ∞ G]
  {EP HP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} {K : Type*} [TopologicalSpace K] [ChartedSpace HK K]
  [MulAction G P]

variable (q : SmoothPrincipalQuotient IG G IP P IK K) (χ : SmoothRealCharacter IG G)

/-- The `VectorBundleCore` for the associated real line bundle `L = (P × ℝ) / G → K` of `(q, χ)`,
where `G` acts on `P × ℝ` by `g • (x, t) = (g • x, (χ g)⁻¹ * t)`. -/
def associatedLineCore : VectorBundleCore ℝ K ℝ K where
  baseSet := q.trivOpen
  isOpen_baseSet := q.isOpen_trivOpen
  indexAt := id
  mem_baseSet_at := q.mem_trivOpen_self
  coordChange i j k := (χ.eval (q.transition i j k))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i k hk v := by
    simp only [ContinuousLinearMap.id_apply, q.transition_self hk,
      SmoothRealCharacter.eval_one, inv_one, one_smul]
  continuousOn_coordChange i j := by
    have h1 : ContinuousOn (fun k ↦ χ.inv.eval (q.transition i j k))
        (q.trivOpen i ∩ q.trivOpen j) :=
      χ.inv.contMDiff_val.continuous.comp_continuousOn (q.contMDiffOn_transition i j).continuousOn
    have h2 : ContinuousOn (fun k ↦ (χ.eval (q.transition i j k))⁻¹)
        (q.trivOpen i ∩ q.trivOpen j) :=
      h1.congr fun k _ ↦ by simp
    exact h2.smul continuousOn_const
  coordChange_comp i j l k hk v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, ← SmoothRealCharacter.eval_mul,
      q.transition_mul_transition hk.1.1 hk.1.2 hk.2]

/-- The associated real line bundle `L → K` is a smooth (`C^∞`) vector bundle. -/
instance isContMDiff_associatedLineCore :
    (q.associatedLineCore χ).IsContMDiff IK ∞ where
  contMDiffOn_coordChange i j := by
    have h1 : ContMDiffOn IK 𝓘(ℝ, ℝ) ∞ (fun k ↦ χ.inv.eval (q.transition i j k))
        (q.trivOpen i ∩ q.trivOpen j) :=
      χ.inv.contMDiff_val.comp_contMDiffOn (q.contMDiffOn_transition i j)
    have h2 : ContMDiffOn IK 𝓘(ℝ, ℝ) ∞ (fun k ↦ (χ.eval (q.transition i j k))⁻¹)
        (q.trivOpen i ∩ q.trivOpen j) :=
      h1.congr fun k _ ↦ by simp
    exact h2.smul contMDiffOn_const

/-- The fibers of the associated real line bundle `L → K` of `(q, χ)`. -/
abbrev AssociatedLine (k : K) : Type _ :=
  (q.associatedLineCore χ).Fiber k

@[simp] theorem baseSet_localTriv_associatedLineCore (i : K) :
    ((q.associatedLineCore χ).localTriv i).baseSet = q.trivOpen i := by rfl

@[simp] theorem trivializationAt_associatedLine (k : K) :
    trivializationAt ℝ (q.AssociatedLine χ) k = (q.associatedLineCore χ).localTriv k := by rfl

/-- Local chart transition for `associatedLineCore`: in chart `i`, the fiber coordinate of `v` at
`k` equals `(χ(transition k i k))⁻¹` times its coordinate in the canonical chart at `k`. -/
theorem localTriv_associatedLineCore_eq_mul (i k : K) (v : q.AssociatedLine χ k) :
    (((q.associatedLineCore χ).localTriv i) ⟨k, v⟩).2 =
      (χ.eval (q.transition k i k))⁻¹ * (((q.associatedLineCore χ).localTriv k) ⟨k, v⟩).2 := by
  have hk : k ∈ q.trivOpen k := q.mem_trivOpen_self k
  rw [VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
  let a : ℝ := v
  change ((χ.eval (q.transition k i k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) a =
    (χ.eval (q.transition k i k))⁻¹ *
      ((χ.eval (q.transition k k k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) a
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    q.transition_self hk, SmoothRealCharacter.eval_one, inv_one, one_mul]

/-- Evaluating `localTriv i` on `(localTriv k).symmₗ ℝ k a` multiplies `a` by
`(χ(transition k i k))⁻¹`. -/
theorem localTriv_associatedLineCore_symmₗ (i k : K) (a : ℝ) :
    (((q.associatedLineCore χ).localTriv i)
        ⟨k, ((q.associatedLineCore χ).localTriv k).symmₗ ℝ k a⟩).2 =
      (χ.eval (q.transition k i k))⁻¹ * a := by
  have hk : k ∈ ((q.associatedLineCore χ).localTriv k).baseSet := q.mem_trivOpen_self k
  rw [q.localTriv_associatedLineCore_eq_mul χ i k]
  have hlin := congrFun
    (Trivialization.coe_linearMapAt_of_mem (R := ℝ) ((q.associatedLineCore χ).localTriv k) hk)
    (((q.associatedLineCore χ).localTriv k).symmₗ ℝ k a)
  rw [← hlin, Trivialization.linearMapAt_symmₗ _ hk]

/-- The `VectorBundleCore` for the dual associated real line bundle `L* → K` of `(q, χ)`.
Over `trivOpen i`, a section `h` of `L*` corresponding to a `χ`-homogeneous function `H : P → ℝ`
has coordinate `H(localSection i k)`, which transforms from chart `i` to chart `j` by
multiplication by `χ(transition i j k)`. -/
def associatedDualLineCore : VectorBundleCore ℝ K ℝ K where
  baseSet := q.trivOpen
  isOpen_baseSet := q.isOpen_trivOpen
  indexAt := id
  mem_baseSet_at := q.mem_trivOpen_self
  coordChange i j k := χ.eval (q.transition i j k) • ContinuousLinearMap.id ℝ ℝ
  coordChange_self i k hk v := by
    simp only [ContinuousLinearMap.id_apply, q.transition_self hk,
      SmoothRealCharacter.eval_one, one_smul]
  continuousOn_coordChange i j := by
    have h1 : ContinuousOn (fun k ↦ χ.eval (q.transition i j k))
        (q.trivOpen i ∩ q.trivOpen j) :=
      χ.contMDiff_val.continuous.comp_continuousOn (q.contMDiffOn_transition i j).continuousOn
    exact h1.smul continuousOn_const
  coordChange_comp i j l k hk v := by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, ← SmoothRealCharacter.eval_mul,
      q.transition_mul_transition hk.1.1 hk.1.2 hk.2]

/-- The dual associated real line bundle `L* → K` is a smooth (`C^∞`) vector bundle. -/
instance isContMDiff_associatedDualLineCore :
    (q.associatedDualLineCore χ).IsContMDiff IK ∞ where
  contMDiffOn_coordChange i j := by
    have h1 : ContMDiffOn IK 𝓘(ℝ, ℝ) ∞ (fun k ↦ χ.eval (q.transition i j k))
        (q.trivOpen i ∩ q.trivOpen j) :=
      χ.contMDiff_val.comp_contMDiffOn (q.contMDiffOn_transition i j)
    exact h1.smul contMDiffOn_const

/-- The fibers of the dual associated real line bundle `L* → K` of `(q, χ)`. -/
abbrev AssociatedDualLine (k : K) : Type _ :=
  (q.associatedDualLineCore χ).Fiber k

omit [LieGroup IG ∞ G] in
@[simp] theorem baseSet_localTriv_associatedDualLineCore (i : K) :
    ((q.associatedDualLineCore χ).localTriv i).baseSet = q.trivOpen i := by rfl

/-- Canonical quotient map `(x, t) ↦ [x, t] ∈ L_{q x}` into the associated line bundle `L → K`,
constructed via the fiberwise linear inverse `symmₗ ℝ`. -/
def associatedLineMk (x : P) (t : ℝ) : q.AssociatedLine χ (q.proj x) :=
  ((q.associatedLineCore χ).localTriv (q.proj x)).symmₗ ℝ (q.proj x)
    (χ.eval (q.localCoord (q.proj x) x) * t)

/-- Quotient invariance of `associatedLineMk`: `[g • x, (χ g)⁻¹ * t] = [x, t]`. -/
theorem associatedLineMk_smul (g : G) (x : P) (t : ℝ) :
    q.associatedLineMk χ (g • x) ((χ.eval g)⁻¹ * t) =
      q.proj_smul g x ▸ q.associatedLineMk χ x t := by
  have hproj := q.proj_smul g x
  have hcoord : q.localCoord (q.proj x) (g • x) = g * q.localCoord (q.proj x) x :=
    q.localCoord_smul (q.proj x) g (q.mem_trivOpen_self (q.proj x))
  have hval : χ.eval (q.localCoord (q.proj x) (g • x)) * ((χ.eval g)⁻¹ * t) =
      χ.eval (q.localCoord (q.proj x) x) * t := by
    rw [hcoord, SmoothRealCharacter.eval_mul]
    have hg : χ.eval g ≠ 0 := χ.eval_ne_zero g
    field_simp [hg]
  let f : (k : K) → ℝ → q.AssociatedLine χ k := fun k s ↦
    ((q.associatedLineCore χ).localTriv k).symmₗ ℝ k s
  exact Eq.ndrec (motive := fun k ↦ (h : k = q.proj x) →
      f k (χ.eval (q.localCoord k (g • x)) * ((χ.eval g)⁻¹ * t)) =
        h ▸ f (q.proj x) (χ.eval (q.localCoord (q.proj x) x) * t))
    (fun h ↦ by
      have hh : h = rfl := Subsingleton.elim _ _
      subst hh
      exact congrArg (f (q.proj x)) hval)
    hproj.symm hproj

/-- Scaling in the second argument of `associatedLineMk`: `[x, c * t] = c • [x, t]`. -/
theorem associatedLineMk_mul (x : P) (c t : ℝ) :
    q.associatedLineMk χ x (c * t) = c • q.associatedLineMk χ x t := by
  unfold associatedLineMk
  have hmul : χ.eval (q.localCoord (q.proj x) x) * (c * t) =
      c • (χ.eval (q.localCoord (q.proj x) x) * t) := by
    simp only [smul_eq_mul]; ring
  rw [hmul, map_smul]

/-- Coordinate of `associatedLineMk x t` in any chart `i` with `q.proj x ∈ trivOpen i`. -/
theorem associatedLineCore_localTriv_mk {i : K} {x : P} (hi : q.proj x ∈ q.trivOpen i) (t : ℝ) :
    (((q.associatedLineCore χ).localTriv i) ⟨q.proj x, q.associatedLineMk χ x t⟩).2 =
      χ.eval (q.localCoord i x) * t := by
  unfold associatedLineMk
  have hself : q.proj x ∈ q.trivOpen (q.proj x) := q.mem_trivOpen_self (q.proj x)
  have hself_base : q.proj x ∈ ((q.associatedLineCore χ).localTriv (q.proj x)).baseSet := hself
  rw [Trivialization.symmₗ_apply _ hself_base,
    VectorBundleCore.localTriv_symm_apply (q.associatedLineCore χ) (q.proj x) hself_base,
    VectorBundleCore.localTriv_apply]
  dsimp only [associatedLineCore, id_eq]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    q.transition_self hself, SmoothRealCharacter.eval_one, inv_one, one_mul]
  have htrans : q.localCoord (q.proj x) x =
      q.localCoord i x * q.transition (q.proj x) i (q.proj x) :=
    q.localCoord_eq_mul_transition hself hi
  rw [htrans, SmoothRealCharacter.eval_mul]
  have hne : χ.eval (q.transition (q.proj x) i (q.proj x)) ≠ 0 := χ.eval_ne_zero _
  field_simp [hne]

/-- Canonical fiberwise bilinear pairing `L*_k →ₗ[ℝ] L_k →ₗ[ℝ] ℝ`, independent of trivialization
because the transition factors `χ(g_{ij})` and `(χ(g_{ij}))⁻¹` cancel. -/
def associatedDualPairing (k : K) :
    q.AssociatedDualLine χ k →ₗ[ℝ] q.AssociatedLine χ k →ₗ[ℝ] ℝ :=
  let eD : q.AssociatedDualLine χ k →ₗ[ℝ] ℝ :=
    ((q.associatedDualLineCore χ).localTriv k).linearMapAt ℝ k
  let eL : q.AssociatedLine χ k →ₗ[ℝ] ℝ :=
    ((q.associatedLineCore χ).localTriv k).linearMapAt ℝ k
  (LinearMap.mul ℝ ℝ).compl₁₂ eD eL

/-- Chart-independence of `associatedDualPairing`: in any chart `i`, the pairing
is the product of the dual coordinate and the line coordinate. -/
theorem associatedDualPairing_eq_localTriv (i : K) {k : K}
    (α : q.AssociatedDualLine χ k) (v : q.AssociatedLine χ k) :
    q.associatedDualPairing χ k α v =
      (((q.associatedDualLineCore χ).localTriv i) ⟨k, α⟩).2 *
        (((q.associatedLineCore χ).localTriv i) ⟨k, v⟩).2 := by
  have hk : k ∈ q.trivOpen k := q.mem_trivOpen_self k
  have hkD : k ∈ ((q.associatedDualLineCore χ).localTriv k).baseSet := hk
  have hkL : k ∈ ((q.associatedLineCore χ).localTriv k).baseSet := hk
  have hlhs : q.associatedDualPairing χ k α v =
      (((q.associatedDualLineCore χ).localTriv k) ⟨k, α⟩).2 *
        (((q.associatedLineCore χ).localTriv k) ⟨k, v⟩).2 := by
    dsimp only [associatedDualPairing]
    rw [LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      Trivialization.coe_linearMapAt_of_mem _ hkD,
      Trivialization.coe_linearMapAt_of_mem _ hkL]
  rw [hlhs, VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply,
    VectorBundleCore.localTriv_apply, VectorBundleCore.localTriv_apply]
  let a : ℝ := α
  let b : ℝ := v
  change (χ.eval (q.transition k k k) • ContinuousLinearMap.id ℝ ℝ) a *
      ((χ.eval (q.transition k k k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) b =
    (χ.eval (q.transition k i k) • ContinuousLinearMap.id ℝ ℝ) a *
      ((χ.eval (q.transition k i k))⁻¹ • ContinuousLinearMap.id ℝ ℝ) b
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    q.transition_self hk, SmoothRealCharacter.eval_one, inv_one, one_mul]
  have hne : χ.eval (q.transition k i k) ≠ 0 := χ.eval_ne_zero _
  field_simp [hne]

/-- Given a smooth section `h` of `L* → K`, the associated smooth `χ`-homogeneous function
`H_h(x) = ⟨h(q x), [x, 1]⟩`. -/
def sectionToHomogeneousFun (h : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    homogeneousFunctions (IP := IP) (P := P) χ :=
  ⟨⟨fun x ↦ q.associatedDualPairing χ (q.proj x) (h (q.proj x)) (q.associatedLineMk χ x 1), by
    intro x₀
    let i := q.proj x₀
    have hi : i ∈ q.trivOpen i := q.mem_trivOpen_self i
    have hU : q.proj ⁻¹' q.trivOpen i ∈ 𝓝 x₀ :=
      (q.isOpen_trivOpen i).preimage q.contMDiff_proj.continuous |>.mem_nhds hi
    have hh_triv : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
        (fun k ↦ (((q.associatedDualLineCore χ).localTriv i) ⟨k, h k⟩).2) i := by
      have hsec := (h.contMDiff i)
      rw [Bundle.contMDiffAt_section_iff] at hsec
      exact hsec
    have h1 : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞
        (fun x ↦ (((q.associatedDualLineCore χ).localTriv i) ⟨q.proj x, h (q.proj x)⟩).2) x₀ :=
      hh_triv.comp x₀ (q.contMDiff_proj x₀)
    have h2 : ContMDiffAt IP 𝓘(ℝ, ℝ) ∞
        (fun x ↦ χ.eval (q.localCoord i x)) x₀ :=
      (χ.contMDiff_val (q.localCoord i x₀)).comp x₀
        ((q.contMDiffOn_localCoord i).contMDiffAt hU)
    refine (h1.mul h2).congr_of_eventuallyEq ?_
    filter_upwards [hU] with x hx
    change q.associatedDualPairing χ (q.proj x) (h (q.proj x)) (q.associatedLineMk χ x 1) =
      (((q.associatedDualLineCore χ).localTriv i) ⟨q.proj x, h (q.proj x)⟩).2 *
        χ.eval (q.localCoord i x)
    rw [q.associatedDualPairing_eq_localTriv χ i, q.associatedLineCore_localTriv_mk χ hx 1,
      mul_one]⟩,
    fun g x ↦ by
      change q.associatedDualPairing χ (q.proj (g • x)) (h (q.proj (g • x)))
          (q.associatedLineMk χ (g • x) 1) =
        χ.eval g * q.associatedDualPairing χ (q.proj x) (h (q.proj x))
          (q.associatedLineMk χ x 1)
      have hx : q.proj x ∈ q.trivOpen (q.proj x) := q.mem_trivOpen_self (q.proj x)
      have hgx : q.proj (g • x) ∈ q.trivOpen (q.proj x) := by rwa [q.proj_smul]
      rw [q.associatedDualPairing_eq_localTriv χ (q.proj x),
        q.associatedDualPairing_eq_localTriv χ (q.proj x),
        q.associatedLineCore_localTriv_mk χ hgx 1,
        q.associatedLineCore_localTriv_mk χ hx 1,
        q.localCoord_smul (q.proj x) g hx,
        SmoothRealCharacter.eval_mul, q.proj_smul]
      ring⟩

/-- Given a smooth `χ`-homogeneous function `H : P → ℝ`, the associated smooth section
`h_H : K → L*` characterized by `⟨h_H(q x), [x, t]⟩ = t * H(x)`. -/
def homogeneousToSectionFun (H : homogeneousFunctions (IP := IP) (P := P) χ) :
    Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ where
  toFun k :=
    ((q.associatedDualLineCore χ).localTriv k).symmₗ ℝ k (H.val (q.localSection k k))
  contMDiff_toFun k₀ := by
    rw [Bundle.contMDiffAt_section_iff]
    have hk₀ : k₀ ∈ q.trivOpen k₀ := q.mem_trivOpen_self k₀
    have hU : q.trivOpen k₀ ∈ 𝓝 k₀ := (q.isOpen_trivOpen k₀).mem_nhds hk₀
    have hsmooth : ContMDiffAt IK 𝓘(ℝ, ℝ) ∞
        (fun k ↦ H.val (q.localSection k₀ k)) k₀ :=
      (H.val.contMDiff _).comp k₀ ((q.contMDiffOn_localSection k₀).contMDiffAt hU)
    refine hsmooth.congr_of_eventuallyEq ?_
    filter_upwards [hU] with k hk
    change (((q.associatedDualLineCore χ).localTriv k₀)
        ⟨k, ((q.associatedDualLineCore χ).localTriv k).symmₗ ℝ k
          (H.val (q.localSection k k))⟩).2 = H.val (q.localSection k₀ k)
    have hk_self : k ∈ ((q.associatedDualLineCore χ).localTriv k).baseSet := q.mem_trivOpen_self k
    rw [Trivialization.symmₗ_apply _ hk_self,
      VectorBundleCore.localTriv_symm_apply (q.associatedDualLineCore χ) k hk_self,
      VectorBundleCore.localTriv_apply]
    dsimp only [associatedDualLineCore, id_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      q.transition_self (q.mem_trivOpen_self k), SmoothRealCharacter.eval_one, one_mul]
    have hsec : q.localSection k₀ k = q.transition k k₀ k • q.localSection k k :=
      (q.transition_smul_localSection (q.mem_trivOpen_self k) hk).symm
    rw [hsec, H.property]

/-- Pointwise evaluation formula for `sectionToHomogeneousFun`:
`H_h(x) = ⟨h(q x), [x, 1]⟩`. -/
@[simp] theorem sectionToHomogeneousFun_apply (h : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) (x : P) :
    (q.sectionToHomogeneousFun χ h).val x =
      q.associatedDualPairing χ (q.proj x) (h (q.proj x)) (q.associatedLineMk χ x 1) := by
  rfl

/-- Explicit pairing formula for `homogeneousToSectionFun`:
`⟨h_H(q x), [x, t]⟩ = t * H(x)`. -/
@[simp] theorem associatedDualPairing_homogeneousToSectionFun
    (H : homogeneousFunctions (IP := IP) (P := P) χ) (x : P) (t : ℝ) :
    q.associatedDualPairing χ (q.proj x) (q.homogeneousToSectionFun χ H (q.proj x))
        (q.associatedLineMk χ x t) = t * H.val x := by
  have hx : q.proj x ∈ q.trivOpen (q.proj x) := q.mem_trivOpen_self (q.proj x)
  have hx_base : q.proj x ∈ ((q.associatedDualLineCore χ).localTriv (q.proj x)).baseSet := hx
  rw [q.associatedDualPairing_eq_localTriv χ (q.proj x), q.associatedLineCore_localTriv_mk χ hx t]
  have hval : (((q.associatedDualLineCore χ).localTriv (q.proj x))
      ⟨q.proj x, q.homogeneousToSectionFun χ H (q.proj x)⟩).2 =
      H.val (q.localSection (q.proj x) (q.proj x)) := by
    change (((q.associatedDualLineCore χ).localTriv (q.proj x))
        ⟨q.proj x, ((q.associatedDualLineCore χ).localTriv (q.proj x)).symmₗ ℝ (q.proj x)
          (H.val (q.localSection (q.proj x) (q.proj x)))⟩).2 = _
    rw [Trivialization.symmₗ_apply _ hx_base,
      VectorBundleCore.localTriv_symm_apply (q.associatedDualLineCore χ) (q.proj x) hx_base,
      VectorBundleCore.localTriv_apply]
    dsimp only [associatedDualLineCore, id_eq]
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      q.transition_self hx, SmoothRealCharacter.eval_one, one_mul]
  rw [hval]
  have hback := q.localCoord_smul_localSection (q.proj x) hx
  calc H.val (q.localSection (q.proj x) (q.proj x)) * (χ.eval (q.localCoord (q.proj x) x) * t)
      = t * (χ.eval (q.localCoord (q.proj x) x) * H.val (q.localSection (q.proj x)
          (q.proj x))) := by
        ring
    _ = t * H.val (q.localCoord (q.proj x) x • q.localSection (q.proj x) (q.proj x)) := by
        rw [H.property]
    _ = t * H.val x := by rw [hback]

/-- **One-to-one correspondence between homogeneous functions and dual line bundle sections**:
`ℝ`-linear equivalence between smooth `χ`-homogeneous functions on `P` and smooth sections of the
dual associated line bundle `L* → K`. -/
def homogeneousFunctionsEquivSections :
    homogeneousFunctions (IP := IP) (P := P) χ ≃ₗ[ℝ] Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯ where
  toFun := q.homogeneousToSectionFun χ
  invFun := q.sectionToHomogeneousFun χ
  left_inv H := Subtype.ext <| ContMDiffMap.ext fun x ↦ by
    have := q.associatedDualPairing_homogeneousToSectionFun χ H x 1
    rw [one_mul] at this
    exact (q.sectionToHomogeneousFun_apply χ _ x).trans this
  right_inv h := ContMDiffSection.ext fun k ↦ by
    have hk : k ∈ q.trivOpen k := q.mem_trivOpen_self k
    have hk_base : k ∈ ((q.associatedDualLineCore χ).localTriv k).baseSet := hk
    have hval : (q.sectionToHomogeneousFun χ h).val (q.localSection k k) =
        (((q.associatedDualLineCore χ).localTriv k) ⟨k, h k⟩).2 := by
      rw [sectionToHomogeneousFun_apply]
      have hp : q.proj (q.localSection k k) = k := q.proj_localSection hk
      have hmem : q.proj (q.localSection k k) ∈ q.trivOpen k := by rwa [hp]
      rw [q.associatedDualPairing_eq_localTriv χ k,
        q.associatedLineCore_localTriv_mk χ hmem 1,
        q.localCoord_localSection k hk, SmoothRealCharacter.eval_one, mul_one, mul_one]
      have hpair : (⟨q.proj (q.localSection k k), h (q.proj (q.localSection k k))⟩ :
          TotalSpace ℝ (q.AssociatedDualLine χ)) = ⟨k, h k⟩ :=
        congrArg (fun y ↦ (⟨y, h y⟩ : TotalSpace ℝ (q.AssociatedDualLine χ))) hp
      rw [hpair]
    change ((q.associatedDualLineCore χ).localTriv k).symmₗ ℝ k
      ((q.sectionToHomogeneousFun χ h).val (q.localSection k k)) = h k
    rw [hval, Trivialization.symmₗ_apply _ hk_base]
    exact ((q.associatedDualLineCore χ).localTriv k).symm_apply_apply_mk hk_base (h k)
  map_add' H₁ H₂ := ContMDiffSection.ext fun k ↦ by
    change ((q.associatedDualLineCore χ).localTriv k).symmₗ ℝ k
        (H₁.val (q.localSection k k) + H₂.val (q.localSection k k)) = _
    rw [map_add]
    rfl
  map_smul' c H := ContMDiffSection.ext fun k ↦ by
    change ((q.associatedDualLineCore χ).localTriv k).symmₗ ℝ k
        (c • H.val (q.localSection k k)) = _
    rw [map_smul]
    rfl

@[simp] theorem homogeneousFunctionsEquivSections_apply
    (H : homogeneousFunctions (IP := IP) (P := P) χ) :
    q.homogeneousFunctionsEquivSections χ H = q.homogeneousToSectionFun χ H := by rfl

@[simp] theorem homogeneousFunctionsEquivSections_symm_apply
    (h : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    (q.homogeneousFunctionsEquivSections χ).symm h = q.sectionToHomogeneousFun χ h := by rfl

@[simp] theorem sectionToHomogeneousFun_homogeneousToSectionFun
    (H : homogeneousFunctions (IP := IP) (P := P) χ) :
    q.sectionToHomogeneousFun χ (q.homogeneousToSectionFun χ H) = H :=
  (q.homogeneousFunctionsEquivSections χ).symm_apply_apply H

@[simp] theorem homogeneousToSectionFun_sectionToHomogeneousFun
    (h : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    q.homogeneousToSectionFun χ (q.sectionToHomogeneousFun χ h) = h :=
  (q.homogeneousFunctionsEquivSections χ).apply_symm_apply h

@[simp] theorem sectionToHomogeneousFun_add
    (h₁ h₂ : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    (q.sectionToHomogeneousFun χ (h₁ + h₂)).val =
      (q.sectionToHomogeneousFun χ h₁).val + (q.sectionToHomogeneousFun χ h₂).val := by
  have h := map_add (q.homogeneousFunctionsEquivSections χ).symm h₁ h₂
  simpa only [homogeneousFunctionsEquivSections_symm_apply, Submodule.coe_add] using
    congrArg Subtype.val h

@[simp] theorem sectionToHomogeneousFun_smul_real
    (c : ℝ) (h : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    (q.sectionToHomogeneousFun χ (c • h)).val =
      c • (q.sectionToHomogeneousFun χ h).val := by
  have h' := map_smul (q.homogeneousFunctionsEquivSections χ).symm c h
  simpa only [homogeneousFunctionsEquivSections_symm_apply, Submodule.coe_smul_of_tower] using
    congrArg Subtype.val h'

@[simp] theorem sectionToHomogeneousFun_zero :
    (q.sectionToHomogeneousFun χ 0).val = 0 := by
  have h' := map_zero (q.homogeneousFunctionsEquivSections χ).symm
  simpa only [homogeneousFunctionsEquivSections_symm_apply, ZeroMemClass.coe_zero] using
    congrArg Subtype.val h'

/-- Compatibility with multiplication by smooth base functions:
`H_{f • h} = (f ∘ q) * H_h`. -/
@[simp] theorem sectionToHomogeneousFun_smul (f : C^∞⟮IK, K; ℝ⟯)
    (h : Cₛ^∞⟮IK; ℝ, q.AssociatedDualLine χ⟯) :
    (q.sectionToHomogeneousFun χ (f • h)).val =
      f.comp q.projMap * (q.sectionToHomogeneousFun χ h).val := by
  ext x
  simp only [sectionToHomogeneousFun_apply, ContMDiffSection.smul_apply, map_smul,
    LinearMap.smul_apply, smul_eq_mul, ContMDiffMap.coe_mul, Pi.mul_apply,
    ContMDiffMap.comp_apply, projMap_apply]

/-- Inverse compatibility with multiplication by smooth base functions:
`h_{(f ∘ q) * H} = f • h_H`. -/
theorem homogeneousToSectionFun_basic_mul (f : C^∞⟮IK, K; ℝ⟯)
    (H : homogeneousFunctions (IP := IP) (P := P) χ) :
    q.homogeneousToSectionFun χ
        ⟨f.comp q.projMap * H.val, q.basic_mul_mem_homogeneousFunctions χ f H.property⟩ =
      f • q.homogeneousToSectionFun χ H := by
  apply (q.homogeneousFunctionsEquivSections χ).symm.injective
  apply Subtype.ext
  rw [homogeneousFunctionsEquivSections_symm_apply, homogeneousFunctionsEquivSections_symm_apply,
    sectionToHomogeneousFun_smul]
  have h1 : (q.homogeneousFunctionsEquivSections χ).symm
      (q.homogeneousFunctionsEquivSections χ
        ⟨f.comp q.projMap * H.val, q.basic_mul_mem_homogeneousFunctions χ f H.property⟩) =
      ⟨f.comp q.projMap * H.val, q.basic_mul_mem_homogeneousFunctions χ f H.property⟩ :=
    (q.homogeneousFunctionsEquivSections χ).symm_apply_apply _
  have h2 : (q.homogeneousFunctionsEquivSections χ).symm
      (q.homogeneousFunctionsEquivSections χ H) = H :=
    (q.homogeneousFunctionsEquivSections χ).symm_apply_apply H
  rw [show q.sectionToHomogeneousFun χ
      (q.homogeneousToSectionFun χ
        ⟨f.comp q.projMap * H.val, q.basic_mul_mem_homogeneousFunctions χ f H.property⟩) =
      ⟨f.comp q.projMap * H.val, q.basic_mul_mem_homogeneousFunctions χ f H.property⟩ from h1,
    show q.sectionToHomogeneousFun χ (q.homogeneousToSectionFun χ H) = H from h2]

end AssociatedLineBundles

end SmoothPrincipalQuotient

end Kirillov
