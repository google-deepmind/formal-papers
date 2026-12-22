module

public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Curvature
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Module
public import PaperLib.Algebra.LieRinehartAlgebra.Connection.Tensor
public import PaperLib.Geometry.Manifold.LieAlgebroid.Morphism
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Geometry.Manifold.Algebra.SmoothFunctions
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Lie Algebroid Connections, Curvature Tensoriality, and Plane Witnesses

This module develops connections on vector bundles over a Lie algebroid `A → M`, their curvature
operator, covariant exterior derivatives `d_∇^0` and `d_∇^1`, the canonical equivalence with
Lie–Rinehart connections over `A.Sections`, connection twists, the flat anchor connection on the
trivial line bundle `M × ℝ`, and flat-versus-curved separation witnesses on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `TauCeti.LieAlgebroid.Connection`, `Connection.curvature`, `Connection.IsFlat`,
  `Connection.d0`, `Connection.d1`, `Connection.d1_d0_apply`, and `Connection.twist`:
  Lie algebroid connections, curvature tensoriality, and twists.
* `Connection.toLieRinehartConnection`, `Connection.ofLieRinehartConnection`,
  `Connection.equivLieRinehartConnection`, `Connection.toLieRinehartConnection_curvatureEnd_apply`,
  `Connection.isFlat_iff_isFlat_toLieRinehartConnection`, and `Connection.curvature_smul_section`:
  equivalence with Lie–Rinehart connections and section-slot tensoriality.
* `TauCeti.LieAlgebroid.trivialLineEquiv`, `TauCeti.LieAlgebroid.trivialConnection`, and
  `TauCeti.LieAlgebroid.isFlat_trivialConnection`: the flat anchor connection on `M × ℝ`.
* `TauCeti.LieAlgebroid.tangent_anchor_ne_zero_plane`, `TauCeti.LieAlgebroid.planeCoordField`,
  `TauCeti.LieAlgebroid.twistedPlaneConnection`,
  `TauCeti.LieAlgebroid.twistedPlaneConnection_curvature_basis`, and
  `TauCeti.LieAlgebroid.not_isFlat_twistedPlaneConnection`: geometric separation witnesses on `ℝ²`.
-/

public section

noncomputable section

open Bundle Manifold VectorField
open scoped ContDiff LieRinehartAlgebra

namespace TauCeti

private theorem contMDiff_trivialSection_iff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {s : N → F} :
    ContMDiff I (I.prod 𝓘(ℝ, F)) ∞ (fun x ↦ TotalSpace.mk' F (E := Bundle.Trivial N F) x (s x)) ↔
      ContMDiff I 𝓘(ℝ, F) ∞ s :=
  forall_congr' fun _ ↦ by
    simp only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply]

namespace LieAlgebroid

/-! ### Lie algebroid connections and curvature tensoriality -/

section Connections

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] {V₁ : M → Type*}
  [TopologicalSpace (TotalSpace F₁ V₁)] [∀ x, AddCommGroup (V₁ x)] [∀ x, Module ℝ (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [FiberBundle F₁ V₁] [VectorBundle ℝ F₁ V₁]

section BundleConnection

variable {F_W : Type*} [NormedAddCommGroup F_W] [NormedSpace ℝ F_W] {W : M → Type*}
  [TopologicalSpace (TotalSpace F_W W)] [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [FiberBundle F_W W] [VectorBundle ℝ F_W W]

variable (F_W W) in
/-- An `A`-connection on a real vector bundle `W → M` over a Lie algebroid `A`: a
`C^∞(M, ℝ)`-linear map `∇ : Γ(V₁) → End_ℝ(Γ(W))` satisfying the Leibniz rule
`∇_a(f • s) = f • ∇_a s + (ρ_A(a) f) • s`. -/
@[ext]
structure Connection (A : LieAlgebroid I F₁ V₁) where
  /-- The covariant differentiation operator `a ↦ ∇_a`. -/
  nabla : Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F_W, W⟯
  /-- The Leibniz rule along the anchor derivation of `A`. -/
  nabla_smul (a : Cₛ^∞⟮I; F₁, V₁⟯) (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F_W, W⟯) :
    nabla a (f • s) = f • nabla a s + A.anchorDeriv a f • s

/-- Two `A`-connections on `W` are equal when their covariant differentiation operators agree. -/
add_decl_doc Connection.ext

/-- Equality of `A`-connections on `W` is equivalent to equality of their covariant differentiation
operators. -/
add_decl_doc Connection.ext_iff

namespace Connection

variable {A : LieAlgebroid I F₁ V₁}

/-- The curvature operator `R_∇(a, b) = [∇_a, ∇_b] - ∇_{[a, b]}` of an `A`-connection. -/
def curvature (conn : A.Connection F_W W) :
    Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[ℝ] Cₛ^∞⟮I; F_W, W⟯ →ₗ[ℝ] Cₛ^∞⟮I; F_W, W⟯ :=
  have hsm (c : ℝ) (u : Cₛ^∞⟮I; F₁, V₁⟯) : conn.nabla (c • u) = c • conn.nabla u :=
    LinearMapClass.map_smul_of_tower conn.nabla c u
  LinearMap.mk₂ ℝ
    (fun a b ↦ (conn.nabla a).comp (conn.nabla b) - (conn.nabla b).comp (conn.nabla a) -
      conn.nabla (A.bracket a b))
    (fun _ _ _ ↦ by ext s x; simp [map_add]; abel_nf)
    (fun c _ _ ↦ by ext s x; simp [hsm, smul_sub])
    (fun _ _ _ ↦ by ext s x; simp [map_add]; abel_nf)
    (fun c _ _ ↦ by ext s x; simp [hsm, smul_sub])

/-- Evaluation formula `R_∇(a, b) s = ∇_a (∇_b s) - ∇_b (∇_a s) - ∇_{[a, b]} s` for curvature. -/
@[simp] theorem curvature_apply (conn : A.Connection F_W W) (a b : Cₛ^∞⟮I; F₁, V₁⟯)
    (s : Cₛ^∞⟮I; F_W, W⟯) :
    conn.curvature a b s =
      conn.nabla a (conn.nabla b s) - conn.nabla b (conn.nabla a s) -
        conn.nabla (A.bracket a b) s := (rfl)

/-- An `A`-connection is flat if its curvature vanishes identically. -/
def IsFlat (conn : A.Connection F_W W) : Prop := conn.curvature = 0

/-- Sectionwise characterization of flatness `conn.IsFlat`. -/
@[simp] theorem isFlat_iff (conn : A.Connection F_W W) :
    conn.IsFlat ↔ ∀ (a b : Cₛ^∞⟮I; F₁, V₁⟯) (s : Cₛ^∞⟮I; F_W, W⟯), conn.curvature a b s = 0 :=
  ⟨fun h a b s ↦ by rw [h]; rfl, fun h ↦ by ext a b s x; exact congr($(h a b s) x)⟩

/-- Alternation of the curvature operator: `R_∇(a, a) = 0`. -/
@[simp] theorem curvature_self (conn : A.Connection F_W W) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    conn.curvature a a = 0 := by ext s x; simp [A.bracket_self]

/-- Skew-symmetry of the curvature operator: `R_∇(a, b) = -R_∇(b, a)`. -/
theorem curvature_swap (conn : A.Connection F_W W) (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    conn.curvature a b = -conn.curvature b a := by
  ext s x
  simp only [curvature_apply, LinearMap.neg_apply, A.bracket_swap a b, map_neg,
    ContMDiffSection.coe_sub, ContMDiffSection.coe_neg, Pi.sub_apply, Pi.neg_apply]
  abel_nf

/-- Right `C^∞(M, ℝ)`-linearity of curvature in the algebroid section slot. -/
@[simp] theorem curvature_smul_right (conn : A.Connection F_W W) (a b : Cₛ^∞⟮I; F₁, V₁⟯)
    (f : C^∞⟮I, M; ℝ⟯) :
    conn.curvature a (f • b) = f • conn.curvature a b := by
  refine LinearMap.ext fun s ↦ ?_
  simp only [curvature_apply, map_smul, LinearMap.smul_apply, A.bracket_smul_right, map_add,
    LinearMap.add_apply, conn.nabla_smul, smul_sub]; abel_nf

/-- Left `C^∞(M, ℝ)`-linearity of curvature in the algebroid section slot. -/
@[simp] theorem curvature_smul_left (conn : A.Connection F_W W) (f : C^∞⟮I, M; ℝ⟯)
    (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    conn.curvature (f • a) b = f • conn.curvature a b := by
  rw [conn.curvature_swap (f • a) b, conn.curvature_smul_right, ← smul_neg,
    ← conn.curvature_swap a b]

/-- Degree-zero covariant exterior derivative `d_∇^0 : Γ(W) →ₗ[ℝ] Hom_{C^∞(M, ℝ)}(Γ(V₁), Γ(W))`. -/
def d0 (conn : A.Connection F_W W) :
    Cₛ^∞⟮I; F_W, W⟯ →ₗ[ℝ] (Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯) where
  toFun s := { toFun a := conn.nabla a s, map_add' _ _ := by simp, map_smul' _ _ := by simp }
  map_add' _ _ := by ext a x; simp
  map_smul' _ _ := by ext a x; simp

/-- Evaluation formula `(d_∇^0 s) a = ∇_a s` for the degree-zero covariant exterior derivative. -/
@[simp] theorem d0_apply (conn : A.Connection F_W W) (s : Cₛ^∞⟮I; F_W, W⟯) (a : Cₛ^∞⟮I; F₁, V₁⟯) :
    conn.d0 s a = conn.nabla a s := (rfl)

/-- Degree-one covariant exterior operator `d_∇^1` sending a `W`-valued one-cochain `η` to the
`C^∞(M, ℝ)`-bilinear operator `(a, b) ↦ ∇_a(η b) - ∇_b(η a) - η([a, b])`. -/
def d1 (conn : A.Connection F_W W) :
    (Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯) →ₗ[ℝ]
      (Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯) where
  toFun η := LinearMap.mk₂ C^∞⟮I, M; ℝ⟯
    (fun a b ↦ conn.nabla a (η b) - conn.nabla b (η a) - η (A.bracket a b))
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel_nf)
    (fun f a b ↦ by
      simp only [map_smul, LinearMap.smul_apply, A.bracket_smul_left, map_sub, conn.nabla_smul,
        smul_sub]; abel_nf)
    (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel_nf)
    (fun f a b ↦ by
      simp only [map_smul, LinearMap.smul_apply, A.bracket_smul_right, map_add, conn.nabla_smul,
        smul_sub]; abel_nf)
  map_add' _ _ := by ext a b x; simp; abel_nf
  map_smul' c η := LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ by
    have hc (u : Cₛ^∞⟮I; F₁, V₁⟯) : (c • η) u = c • η u := rfl
    simp only [LinearMap.mk₂_apply, hc, map_smul, RingHom.id_apply, LinearMap.smul_apply, smul_sub]

/-- Evaluation formula for the degree-one covariant exterior operator `conn.d1`. -/
@[simp] theorem d1_apply (conn : A.Connection F_W W)
    (η : Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] Cₛ^∞⟮I; F_W, W⟯) (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    conn.d1 η a b = conn.nabla a (η b) - conn.nabla b (η a) - η (A.bracket a b) := (rfl)

/-- The square `d_∇^1 ∘ d_∇^0` of the covariant exterior derivative equals the curvature `R_∇`. -/
theorem d1_d0_apply (conn : A.Connection F_W W) (s : Cₛ^∞⟮I; F_W, W⟯) (a b : Cₛ^∞⟮I; F₁, V₁⟯) :
    conn.d1 (conn.d0 s) a b = conn.curvature a b s := (rfl)

section LieRinehartBridge

variable [FiniteDimensional ℝ E] [T2Space M] [ContMDiffVectorBundle ∞ F₁ V₁ I]

/-- View an `A`-connection on `W` as a Lie–Rinehart connection on `Γ(W)` over `A.Sections`. -/
def toLieRinehartConnection (conn : A.Connection F_W W) :
    LieRinehartAlgebra.Connection ℝ C^∞⟮I, M; ℝ⟯ A.Sections Cₛ^∞⟮I; F_W, W⟯ where
  toFun a := conn.nabla (A.sectionsEquiv a)
  map_add' _ _ := by simp
  map_smul' c a := by
    rw [LinearMapClass.map_smul_of_tower A.sectionsEquiv c,
      LinearMapClass.map_smul_of_tower conn.nabla c, RingHom.id_apply]
  map_smul_left' _ _ _ := by simp
  leibniz' a f s := by
    change conn.nabla (A.sectionsEquiv a) (f • s) = _; rw [conn.nabla_smul, add_comm]; rfl

/-- Evaluation formula for `conn.toLieRinehartConnection`. -/
@[simp] theorem toLieRinehartConnection_apply (conn : A.Connection F_W W) (a : A.Sections)
    (s : Cₛ^∞⟮I; F_W, W⟯) :
    conn.toLieRinehartConnection a s = conn.nabla (A.sectionsEquiv a) s := (rfl)

/-- Recover an `A`-connection on `W` from a Lie–Rinehart connection on `Γ(W)` over `A.Sections`. -/
def ofLieRinehartConnection
    (conn : LieRinehartAlgebra.Connection ℝ C^∞⟮I, M; ℝ⟯ A.Sections Cₛ^∞⟮I; F_W, W⟯) :
    A.Connection F_W W where
  nabla := conn.toALinearMap.comp A.sectionsEquiv.symm.toLinearMap
  nabla_smul a f s := by
    change conn (A.sectionsEquiv.symm a) (f • s) = _
    rw [conn.leibniz, add_comm, Sections.lie_def, A.sectionsEquiv.apply_symm_apply]; rfl

/-- Evaluation formula for `(ofLieRinehartConnection conn).nabla`. -/
@[simp] theorem ofLieRinehartConnection_nabla_apply
    (conn : LieRinehartAlgebra.Connection ℝ C^∞⟮I, M; ℝ⟯ A.Sections Cₛ^∞⟮I; F_W, W⟯)
    (a : Cₛ^∞⟮I; F₁, V₁⟯) (s : Cₛ^∞⟮I; F_W, W⟯) :
    (ofLieRinehartConnection conn).nabla a s = conn (A.sectionsEquiv.symm a) s := (rfl)

/-- Canonical equivalence between `A`-connections on `W` and Lie–Rinehart connections on `Γ(W)`. -/
def equivLieRinehartConnection :
    A.Connection F_W W ≃
      LieRinehartAlgebra.Connection ℝ C^∞⟮I, M; ℝ⟯ A.Sections Cₛ^∞⟮I; F_W, W⟯ where
  toFun := toLieRinehartConnection
  invFun := ofLieRinehartConnection
  left_inv conn := by ext a s x; simp
  right_inv conn := by ext a s; simp

/-- Forward evaluation of `equivLieRinehartConnection`. -/
@[simp] theorem equivLieRinehartConnection_apply (conn : A.Connection F_W W) :
    equivLieRinehartConnection conn = conn.toLieRinehartConnection := (rfl)

/-- Inverse evaluation of `equivLieRinehartConnection`. -/
@[simp] theorem equivLieRinehartConnection_symm_apply
    (conn : LieRinehartAlgebra.Connection ℝ C^∞⟮I, M; ℝ⟯ A.Sections Cₛ^∞⟮I; F_W, W⟯) :
    equivLieRinehartConnection.symm conn = ofLieRinehartConnection conn := (rfl)

/-- `toLieRinehartConnection` intertwines the Lie–Rinehart and smooth curvature operators. -/
theorem toLieRinehartConnection_curvatureEnd_apply (conn : A.Connection F_W W)
    (a b : A.Sections) (s : Cₛ^∞⟮I; F_W, W⟯) :
    conn.toLieRinehartConnection.curvatureEnd a b s =
      conn.curvature (A.sectionsEquiv a) (A.sectionsEquiv b) s := by
  simp only [LieRinehartAlgebra.Connection.curvatureEnd_apply, toLieRinehartConnection_apply,
    curvature_apply, A.sectionsEquiv_lie]

/-- Flatness of a smooth `A`-connection agrees with flatness of its Lie–Rinehart connection. -/
theorem isFlat_iff_isFlat_toLieRinehartConnection (conn : A.Connection F_W W) :
    conn.IsFlat ↔ conn.toLieRinehartConnection.IsFlat := by
  rw [isFlat_iff, LieRinehartAlgebra.Connection.isFlat_iff]
  exact ⟨fun h a b ↦ LinearMap.ext fun s ↦ by
    rw [toLieRinehartConnection_curvatureEnd_apply, h, LinearMap.zero_apply],
    fun h a b s ↦ by simpa [toLieRinehartConnection_curvatureEnd_apply] using
      LinearMap.congr_fun (h (A.sectionsEquiv.symm a) (A.sectionsEquiv.symm b)) s⟩

/-- On a smooth vector bundle over a finite-dimensional Hausdorff manifold, curvature is
`C^∞(M, ℝ)`-linear in the differentiated section `s ∈ Γ(W)`. -/
theorem curvature_smul_section (conn : A.Connection F_W W) (a b : Cₛ^∞⟮I; F₁, V₁⟯)
    (f : C^∞⟮I, M; ℝ⟯) (s : Cₛ^∞⟮I; F_W, W⟯) :
    conn.curvature a b (f • s) = f • conn.curvature a b s := by
  simpa only [toLieRinehartConnection_curvatureEnd_apply, A.sectionsEquiv.apply_symm_apply] using
    (conn.toLieRinehartConnection.curvatureEnd
      (A.sectionsEquiv.symm a) (A.sectionsEquiv.symm b)).map_smul f s

end LieRinehartBridge

/-- Twisting an `A`-connection `conn` on `W` by `θ : Γ(V₁) →ₗ[C^∞(M, ℝ)] C^∞(M, ℝ)`:
`∇^θ_a s = ∇_a s + θ(a) • s`. -/
def twist (conn : A.Connection F_W W) (θ : Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) :
    A.Connection F_W W where
  nabla :=
    { toFun a :=
        { toFun s := conn.nabla a s + θ a • s
          map_add' _ _ := by rw [map_add, smul_add]; abel_nf
          map_smul' c _ := by rw [map_smul, smul_comm (θ a) c, RingHom.id_apply, smul_add] }
      map_add' _ _ := LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_add, LinearMap.add_apply, add_smul]; abel_nf
      map_smul' _ _ := LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_smul, LinearMap.smul_apply,
          RingHom.id_apply, smul_smul, smul_eq_mul, smul_add] }
  nabla_smul a f _ := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, conn.nabla_smul, smul_comm (θ a) f, smul_add]
    abel_nf

/-- Evaluation formula `(conn.twist θ).nabla a s = conn.nabla a s + θ a • s` for a twisted
connection. -/
@[simp] theorem twist_nabla_apply (conn : A.Connection F_W W)
    (θ : Cₛ^∞⟮I; F₁, V₁⟯ →ₗ[C^∞⟮I, M; ℝ⟯] C^∞⟮I, M; ℝ⟯) (a : Cₛ^∞⟮I; F₁, V₁⟯)
    (s : Cₛ^∞⟮I; F_W, W⟯) :
    (conn.twist θ).nabla a s = conn.nabla a s + θ a • s := (rfl)

end Connection

end BundleConnection

section TrivialLineConnection

/-- Smooth scalar functions identified with smooth sections of the trivial line bundle `M × ℝ`. -/
def trivialLineEquiv {N : Type*} [TopologicalSpace N] [ChartedSpace H N] :
    C^∞⟮I, N; ℝ⟯ ≃ₗ[C^∞⟮I, N; ℝ⟯] Cₛ^∞⟮I; ℝ, Bundle.Trivial N ℝ⟯ where
  toFun f := ⟨f, contMDiff_trivialSection_iff.2 f.contMDiff⟩
  invFun s := ⟨s, contMDiff_trivialSection_iff.1 s.contMDiff⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' f g := ContMDiffSection.ext fun x ↦ by
    rw [RingHom.id_apply, ContMDiffSection.smul_apply]; rfl

/-- Pointwise evaluation of `trivialLineEquiv f` at `x : N` returns `f x`. -/
@[simp] theorem trivialLineEquiv_apply {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (f : C^∞⟮I, N; ℝ⟯) (x : N) : trivialLineEquiv (I := I) (N := N) f x = f x := (rfl)

/-- Pointwise evaluation of `trivialLineEquiv.symm s` at `x : N` returns `s x`. -/
@[simp] theorem trivialLineEquiv_symm_apply {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    (s : Cₛ^∞⟮I; ℝ, Bundle.Trivial N ℝ⟯) (x : N) :
    (trivialLineEquiv (I := I) (N := N)).symm s x = s x := (rfl)

/-- The canonical anchor connection `∇^0_a s = ρ_A(a)(s)` on the trivial line bundle `M × ℝ`. -/
def trivialConnection (A : LieAlgebroid I F₁ V₁) : A.Connection ℝ (Bundle.Trivial M ℝ) where
  nabla :=
    { toFun a :=
        { toFun s := trivialLineEquiv (A.anchorDeriv a (trivialLineEquiv.symm s))
          map_add' _ _ := by simp only [map_add, A.anchorDeriv_add_right]
          map_smul' c _ := by
            rw [LinearMapClass.map_smul_of_tower trivialLineEquiv.symm c,
              A.anchorDeriv_const_smul_right,
              LinearMapClass.map_smul_of_tower trivialLineEquiv c, RingHom.id_apply] }
      map_add' _ _ := by ext s x; simp [A.anchorDeriv_add_left]
      map_smul' _ _ := by ext s x; simp [A.anchorDeriv_smul_left] }
  nabla_smul a f s := ContMDiffSection.ext fun x ↦ by
    have hmul : trivialLineEquiv.symm (f • s) = f * trivialLineEquiv.symm s := by ext y; simp
    simp [hmul, A.anchorDeriv_mul_right]

/-- Pointwise evaluation formula for `A.trivialConnection.nabla`. -/
@[simp] theorem trivialConnection_nabla_apply (A : LieAlgebroid I F₁ V₁) (a : Cₛ^∞⟮I; F₁, V₁⟯)
    (s : Cₛ^∞⟮I; ℝ, Bundle.Trivial M ℝ⟯) (x : M) :
    A.trivialConnection.nabla a s x = A.anchorDeriv a (trivialLineEquiv.symm s) x := (rfl)

/-- On a smooth vector bundle over a finite-dimensional Hausdorff manifold, the anchor connection
`A.trivialConnection` on `M × ℝ` is flat. -/
theorem isFlat_trivialConnection [FiniteDimensional ℝ E] [T2Space M]
    [ContMDiffVectorBundle ∞ F₁ V₁ I] (A : LieAlgebroid I F₁ V₁) :
    A.trivialConnection.IsFlat :=
  (Connection.isFlat_iff _).2 fun a b s ↦ by
    have h := congr(trivialLineEquiv (I := I) (N := M)
      ($(LieRinehartAlgebra.Connection.isFlat_self (R := ℝ) (A := C^∞⟮I, M; ℝ⟯) (L := A.Sections)
        (A.sectionsEquiv.symm a) (A.sectionsEquiv.symm b)) (trivialLineEquiv.symm s)))
    simp only [LieRinehartAlgebra.Connection.curvatureEnd_apply,
      LieRinehartAlgebra.Connection.self_apply, map_sub, map_zero, LinearMap.zero_apply,
      Sections.lie_def, A.sectionsEquiv_lie, A.sectionsEquiv.apply_symm_apply] at h
    exact h

end TrivialLineConnection

end Connections

/-! ### Geometric separation witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section PlaneWitnesses

local notation "Plane2" => EuclideanSpace ℝ (Fin 2)
local notation "IPlane2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))

/-- On the Euclidean plane `ℝ²`, the anchor of the tangent Lie algebroid `Tℝ²` is nonzero,
separating `Tℝ²` from the zero-anchor abelian Lie algebroid on `Tℝ²`. -/
theorem tangent_anchor_ne_zero_plane :
    (LieAlgebroid.tangent IPlane2 Plane2).anchor ≠ 0 ∧
      (LieAlgebroid.abelian IPlane2 Plane2
        (TangentSpace IPlane2 : Plane2 → Type _)).anchor = 0 := by
  refine ⟨fun h ↦ ?_, by ext x v; simp⟩
  let e₀ : TangentSpace IPlane2 (0 : Plane2) := EuclideanSpace.single 0 (1 : ℝ)
  have heval : (EuclideanSpace.single 0 (1 : ℝ) : Plane2) = 0 := by
    have h0 : (LieAlgebroid.tangent IPlane2 Plane2).anchor 0 e₀ = 0 := by rw [h]; rfl
    rwa [tangent_anchor_apply] at h0
  simpa using congrArg (EuclideanSpace.proj (𝕜 := ℝ) 0) heval

/-- Constant coordinate vector field `∂_{x_i}` on `EuclideanSpace ℝ (Fin 2)`. -/
def planeCoordField (i : Fin 2) : Cₛ^∞⟮IPlane2; Plane2, (TangentSpace IPlane2 : Plane2 → Type _)⟯ :=
  ⟨fun _ ↦ EuclideanSpace.single i (1 : ℝ), contMDiff_vectorSpace_iff_contDiff.2 contDiff_const⟩

/-- Evaluating `planeCoordField i` at any point `x` returns the `i`-th standard basis vector. -/
@[simp] theorem planeCoordField_apply (i : Fin 2) (x : Plane2) :
    planeCoordField i x = (EuclideanSpace.single i (1 : ℝ) : Plane2) := (rfl)

private def planeTwistFactor :
    Cₛ^∞⟮IPlane2; Plane2, (TangentSpace IPlane2 : Plane2 → Type _)⟯ →ₗ[C^∞⟮IPlane2, Plane2; ℝ⟯]
      C^∞⟮IPlane2, Plane2; ℝ⟯ where
  toFun X := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.smoothCoord 0 *
    ⟨fun x ↦ EuclideanSpace.proj (𝕜 := ℝ) 1 (X x),
      ((EuclideanSpace.proj (𝕜 := ℝ) 1).contDiff.comp
        (contMDiff_vectorSpace_iff_contDiff.1 X.contMDiff)).contMDiff⟩
  map_add' X Y := ContMDiffMap.ext fun x ↦ by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) 1).map_add (X x : Plane2) (Y x : Plane2)
    exact (congrArg ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.smoothCoord 0 x * ·) h).trans
      (mul_add _ _ _)
  map_smul' f X := ContMDiffMap.ext fun x ↦ by
    have h : EuclideanSpace.proj (𝕜 := ℝ) 1 ((f • X) x) =
        f x * EuclideanSpace.proj (𝕜 := ℝ) 1 (X x) := by
      rw [ContMDiffSection.smul_apply]
      exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).map_smul (f x) (X x : Plane2)).trans
        (smul_eq_mul _ _)
    change (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.smoothCoord 0 x *
        EuclideanSpace.proj (𝕜 := ℝ) 1 ((f • X) x) =
      f x * ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.smoothCoord 0 x *
        EuclideanSpace.proj (𝕜 := ℝ) 1 (X x))
    rw [h]; ring

/-- Twisting the flat anchor connection on the trivial line bundle `ℝ² × ℝ` by the smooth one-form
`θ = x₀ dx₁`, so `∇^θ_X s = X(s) + x₀ X₁ s`. -/
def twistedPlaneConnection :
    (LieAlgebroid.tangent IPlane2 Plane2).Connection ℝ (Bundle.Trivial Plane2 ℝ) :=
  (LieAlgebroid.tangent IPlane2 Plane2).trivialConnection.twist planeTwistFactor

/-- Pointwise evaluation formula for `twistedPlaneConnection.nabla`. -/
@[simp] theorem twistedPlaneConnection_nabla_apply
    (X : Cₛ^∞⟮IPlane2; Plane2, (TangentSpace IPlane2 : Plane2 → Type _)⟯)
    (s : Cₛ^∞⟮IPlane2; ℝ, Bundle.Trivial Plane2 ℝ⟯) (x : Plane2) :
    twistedPlaneConnection.nabla X s x =
      mvfderiv IPlane2 (fun y ↦ (s y : ℝ)) x (X x) +
        EuclideanSpace.proj (𝕜 := ℝ) 0 x * EuclideanSpace.proj (𝕜 := ℝ) 1 (X x) * s x := by
  rw [twistedPlaneConnection, Connection.twist_nabla_apply, ContMDiffSection.coe_add, Pi.add_apply,
    trivialConnection_nabla_apply, anchorDeriv_apply, tangent_anchor_apply,
    ContMDiffSection.smul_apply, smul_eq_mul]
  change mvfderiv IPlane2 (fun y ↦ (s y : ℝ)) x (X x) +
      ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.smoothCoord 0 x *
        EuclideanSpace.proj (𝕜 := ℝ) 1 (X x)) * s x = _
  simp

/-- Evaluating the curvature of `twistedPlaneConnection` on `(∂_{x_0}, ∂_{x_1})` and the unit
section `s = 1` yields the constant unit section `1`. -/
theorem twistedPlaneConnection_curvature_basis :
    twistedPlaneConnection.curvature (planeCoordField 0) (planeCoordField 1)
      (trivialLineEquiv (I := IPlane2) (N := Plane2) 1) =
      trivialLineEquiv (I := IPlane2) (N := Plane2) 1 := by
  let unitSec := trivialLineEquiv (I := IPlane2) (N := Plane2) 1
  let coord0 := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.smoothCoord 0
  have hbr : (LieAlgebroid.tangent IPlane2 Plane2).bracket
      (planeCoordField 0) (planeCoordField 1) = 0 := by
    ext x; rw [tangent_bracket_apply]
    exact VectorField.mlieBracket_const_model_space
      (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) x
  have hn0 : twistedPlaneConnection.nabla (planeCoordField 0) unitSec = 0 :=
    ContMDiffSection.ext fun x ↦ by
      rw [twistedPlaneConnection_nabla_apply]
      change mvfderiv IPlane2 (fun _ : Plane2 ↦ (1 : ℝ)) x _ + _ * _ * 1 = 0
      rw [mvfderiv_const, _root_.zero_apply, planeCoordField_apply]; simp
  have hn1 : twistedPlaneConnection.nabla (planeCoordField 1) unitSec =
      trivialLineEquiv (I := IPlane2) (N := Plane2) coord0 :=
    ContMDiffSection.ext fun x ↦ by
      rw [twistedPlaneConnection_nabla_apply]
      change mvfderiv IPlane2 (fun _ : Plane2 ↦ (1 : ℝ)) x _ + _ * _ * 1 = coord0 x
      rw [mvfderiv_const, _root_.zero_apply, planeCoordField_apply]; simp [coord0]
  change twistedPlaneConnection.curvature (planeCoordField 0) (planeCoordField 1) unitSec = unitSec
  rw [Connection.curvature_apply, hbr, map_zero, LinearMap.zero_apply, hn0, map_zero, sub_zero,
    sub_zero, hn1]
  refine ContMDiffSection.ext fun x ↦ ?_
  rw [twistedPlaneConnection_nabla_apply]
  have hd0 : mvfderiv IPlane2 (fun y : Plane2 ↦ EuclideanSpace.proj (𝕜 := ℝ) 0 y) x
      (planeCoordField 0 x) = 1 := by
    rw [mvfderiv, mfderiv_eq_fderiv, (EuclideanSpace.proj (𝕜 := ℝ) 0).fderiv]
    change EuclideanSpace.proj (𝕜 := ℝ) 0 (EuclideanSpace.single 0 (1 : ℝ)) = 1; simp
  have hcoord : (fun y : Plane2 ↦
      ((trivialLineEquiv (I := IPlane2) (N := Plane2) coord0 y) : ℝ)) =
      fun y : Plane2 ↦ EuclideanSpace.proj (𝕜 := ℝ) 0 y := funext fun _ ↦ by simp [coord0]
  rw [hcoord, hd0, planeCoordField_apply]; simp [unitSec]

/-- The twisted line-bundle connection `∇^θ = d + x₀ dx₁` on `ℝ²` is not flat, contrasting with
the flat anchor connection `trivialConnection`. -/
theorem not_isFlat_twistedPlaneConnection : ¬ twistedPlaneConnection.IsFlat := fun hflat ↦ by
  have h0 := (Connection.isFlat_iff _).1 hflat (planeCoordField 0) (planeCoordField 1)
    (trivialLineEquiv (I := IPlane2) (N := Plane2) 1)
  rw [twistedPlaneConnection_curvature_basis] at h0
  exact one_ne_zero (congr($h0 0) : (1 : ℝ) = 0)

end PlaneWitnesses

end LieAlgebroid

end TauCeti

end
