module
public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Symmetric Cones, Irreducible Decomposition, and Classical Real Families
Following Faraut & Korányi (1994), *Analysis on Symmetric Cones*, Oxford University Press, Ch. III
and V, Koecher (1957), and Vinberg (1963), we formalize cone automorphisms, homogeneity, symmetric
cones, isometric cone equivalences, $L^2$ products, Krein–Milman extreme-ray generation,
self-adjointness of cone-summand idempotents, unique orthogonal decomposition into irreducible
symmetric cones, and the classical real families (`nonnegOrthant`, `secondOrderCone`, `psdCone`).
## References
* Ayoub Ghriss, Sourav Chakraborty, *Kernelized Linear Attention: Breaking the Capacity Wall
  with Symmetric Cones*, arXiv:2607.17419 (2026) (CC BY 4.0). -/
@[expose] public section
namespace ProperCone
universe u v
private lemma map_hull_singleton {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) (x : E) :
    (PointedCone.hull ℝ ({x} : Set E)).map f = PointedCone.hull ℝ ({f x} : Set F) := by
  ext y; refine ⟨fun ⟨z, hz, hzy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨r, hr, hrz⟩ := PointedCone.mem_hull_singleton.mp hz; change f z = y at hzy
    exact PointedCone.mem_hull_singleton.mpr ⟨r, hr, by rw [← hzy, ← hrz, f.map_smul]⟩
  · obtain ⟨r, hr, hry⟩ := PointedCone.mem_hull_singleton.mp hy
    exact ⟨r • x, PointedCone.mem_hull_singleton.mpr ⟨r, hr, rfl⟩,
      by change f (r • x) = y; rw [← hry, f.map_smul]⟩
section ConeAut
variable {E : Type*} [AddCommGroup E] [TopologicalSpace E] [Module ℝ E]
/-- Continuous `ℝ`-linear automorphisms of `E` preserving `K` setwise (`g x ∈ K ↔ x ∈ K`). -/
structure ConeAut (K : ProperCone ℝ E) where
  /-- Underlying continuous `ℝ`-linear equivalence of `E`. -/
  toContinuousLinearEquiv : E ≃L[ℝ] E
  /-- Setwise cone invariance under `toContinuousLinearEquiv`. -/
  map_mem_iff' : ∀ x : E, toContinuousLinearEquiv x ∈ K ↔ x ∈ K
namespace ConeAut
variable {K : ProperCone ℝ E}
/-- Coercion of cone automorphisms to maps `E → E`. -/
instance instFunLike : FunLike (ConeAut K) E E where
  coe g := g.toContinuousLinearEquiv
  coe_injective g₁ g₂ h := by cases g₁; cases g₂; congr; exact DFunLike.coe_injective h
@[simp, grind =] lemma coe_toContinuousLinearEquiv (g : ConeAut K) (x : E) :
    g.toContinuousLinearEquiv x = g x := rfl
@[ext] theorem ext {g₁ g₂ : ConeAut K} (h : ∀ x, g₁ x = g₂ x) : g₁ = g₂ := DFunLike.ext g₁ g₂ h
@[simp, grind =] theorem map_mem_iff (g : ConeAut K) {x : E} : g x ∈ K ↔ x ∈ K := g.map_mem_iff' x
@[simp] lemma map_zero (g : ConeAut K) : g 0 = 0 := g.toContinuousLinearEquiv.map_zero
@[simp] lemma map_add (g : ConeAut K) (x y : E) : g (x + y) = g x + g y :=
  g.toContinuousLinearEquiv.map_add x y
@[simp] lemma map_sub (g : ConeAut K) (x y : E) : g (x - y) = g x - g y :=
  g.toContinuousLinearEquiv.map_sub x y
@[simp] lemma map_neg (g : ConeAut K) (x : E) : g (-x) = -g x := g.toContinuousLinearEquiv.map_neg x
@[simp] lemma map_smul (g : ConeAut K) (c : ℝ) (x : E) : g (c • x) = c • g x :=
  g.toContinuousLinearEquiv.map_smul c x
/-- Identity automorphism of `K`. -/
def refl (K : ProperCone ℝ E) : ConeAut K := ⟨ContinuousLinearEquiv.refl ℝ E, fun _ ↦ .rfl⟩
/-- Inverse automorphism of `g : ConeAut K`. -/
def symm (g : ConeAut K) : ConeAut K := ⟨g.toContinuousLinearEquiv.symm, fun x ↦ by
    have h := (g.map_mem_iff' (g.toContinuousLinearEquiv.symm x)).symm
    rwa [g.toContinuousLinearEquiv.apply_symm_apply] at h⟩
/-- Composition of cone automorphisms (`trans g₁ g₂` applies `g₁` then `g₂`). -/
def trans (g₁ g₂ : ConeAut K) : ConeAut K :=
  ⟨g₁.toContinuousLinearEquiv.trans g₂.toContinuousLinearEquiv,
    fun x ↦ (g₂.map_mem_iff' (g₁ x)).trans (g₁.map_mem_iff' x)⟩
/-- Group structure on `ConeAut K` under composition of automorphisms. -/
instance instGroup : Group (ConeAut K) where
  one := refl K; mul g₁ g₂ := g₂.trans g₁; inv := symm
  mul_assoc _ _ _ := ext fun _ ↦ rfl; one_mul _ := ext fun _ ↦ rfl; mul_one _ := ext fun _ ↦ rfl
  inv_mul_cancel g := ext fun x ↦ g.toContinuousLinearEquiv.symm_apply_apply x
@[simp, grind =] lemma refl_apply (x : E) : refl K x = x := rfl
@[simp, grind =] lemma one_apply (x : E) : (1 : ConeAut K) x = x := rfl
@[simp, grind =] lemma mul_apply (g₁ g₂ : ConeAut K) (x : E) : (g₁ * g₂) x = g₁ (g₂ x) := rfl
@[simp, grind =] lemma trans_apply (g₁ g₂ : ConeAut K) (x : E) : g₁.trans g₂ x = g₂ (g₁ x) := rfl
@[simp, grind =] lemma inv_apply (g : ConeAut K) (x : E) : g⁻¹ x = g.symm x := rfl
/-- Evaluation of `ConeAut.symm`. -/
@[grind =] lemma symm_apply (g : ConeAut K) (x : E) :
    g.symm x = g.toContinuousLinearEquiv.symm x := rfl
@[simp] lemma symm_apply_apply (g : ConeAut K) (x : E) : g.symm (g x) = x :=
  g.toContinuousLinearEquiv.symm_apply_apply x
@[simp] lemma apply_symm_apply (g : ConeAut K) (x : E) : g (g.symm x) = x :=
  g.toContinuousLinearEquiv.apply_symm_apply x
@[simp] theorem map_mem_interior_iff (g : ConeAut K) {x : E} :
    g x ∈ interior (K : Set E) ↔ x ∈ interior (K : Set E) := by
  let h := g.toContinuousLinearEquiv.toHomeomorph
  have hp : h ⁻¹' (K : Set E) = K := Set.ext fun _ ↦ g.map_mem_iff
  change x ∈ h ⁻¹' interior (K : Set E) ↔ x ∈ interior (K : Set E); rw [h.preimage_interior, hp]
/-- Cone automorphisms preserve extreme rays of `K`. -/
theorem isFaceOf_hull_singleton_iff (g : ConeAut K) {x : E} :
    (PointedCone.hull ℝ ({g x} : Set E)).IsFaceOf K.toPointedCone ↔
      (PointedCone.hull ℝ ({x} : Set E)).IsFaceOf K.toPointedCone := by
  have hK : K.toPointedCone.map g.toContinuousLinearEquiv.toLinearMap = K.toPointedCone := by
    ext y; simp only [mem_toPointedCone]; exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy ▸ g.map_mem_iff.mpr hz,
      fun hy ↦ ⟨g.symm y, g.symm.map_mem_iff.mpr hy, g.apply_symm_apply y⟩⟩
  rw [show g x = g.toContinuousLinearEquiv.toLinearMap x from rfl,
    ← map_hull_singleton g.toContinuousLinearEquiv.toLinearMap x]
  (conv_lhs => rw [← hK]); exact PointedCone.isFaceOf_map_iff g.toContinuousLinearEquiv.injective
end ConeAut
/-- A proper cone `K` is *homogeneous* if `ConeAut K` acts transitively on `interior K`. -/
def IsHomogeneous (K : ProperCone ℝ E) : Prop :=
  ∀ ⦃x y : E⦄, x ∈ interior (K : Set E) → y ∈ interior (K : Set E) → ∃ g : ConeAut K, g x = y
lemma isHomogeneous_def (K : ProperCone ℝ E) : K.IsHomogeneous = ∀ ⦃x y : E⦄,
    x ∈ interior (K : Set E) → y ∈ interior (K : Set E) → ∃ g : ConeAut K, g x = y := rfl
@[simp, grind =] lemma isHomogeneous_iff {K : ProperCone ℝ E} : K.IsHomogeneous ↔ ∀ ⦃x y : E⦄,
    x ∈ interior (K : Set E) → y ∈ interior (K : Set E) → ∃ g : ConeAut K, g x = y := .rfl
/-- Transitivity of `ConeAut K` from a single basepoint `e` implies `K.IsHomogeneous`. -/
theorem isHomogeneous_of_forall_mem_interior {K : ProperCone ℝ E} {e : E}
    (h : ∀ y ∈ interior (K : Set E), ∃ g : ConeAut K, g e = y) : K.IsHomogeneous := fun _ _ hx hy ↦
  let ⟨g₁, hg₁⟩ := h _ hx; let ⟨g₂, hg₂⟩ := h _ hy
  ⟨g₂ * g₁⁻¹, by rw [← hg₁, ← hg₂, ConeAut.mul_apply, ConeAut.inv_apply, ConeAut.symm_apply_apply]⟩
end ConeAut
section SymmetricCone
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
/-- A proper cone `K` is *symmetric* if it is salient, solid, self-dual, and homogeneous. -/
def IsSymmetricCone (K : ProperCone ℝ E) : Prop :=
  K.IsSalient ∧ K.IsSolid ∧ K.IsSelfDual ∧ K.IsHomogeneous
lemma isSymmetricCone_def (K : ProperCone ℝ E) :
    K.IsSymmetricCone = (K.IsSalient ∧ K.IsSolid ∧ K.IsSelfDual ∧ K.IsHomogeneous) := rfl
@[simp, grind =] lemma isSymmetricCone_iff {K : ProperCone ℝ E} :
    K.IsSymmetricCone ↔ K.IsSalient ∧ K.IsSolid ∧ K.IsSelfDual ∧ K.IsHomogeneous := .rfl
/-- Every symmetric cone is salient. -/
theorem IsSymmetricCone.isSalient {K : ProperCone ℝ E} (h : K.IsSymmetricCone) : K.IsSalient := h.1
/-- Every symmetric cone is solid. -/
theorem IsSymmetricCone.isSolid {K : ProperCone ℝ E} (h : K.IsSymmetricCone) : K.IsSolid := h.2.1
/-- Every symmetric cone is regular (both salient and solid). -/
theorem IsSymmetricCone.isRegular {K : ProperCone ℝ E} (h : K.IsSymmetricCone) : K.IsRegular :=
  isRegular_iff.mpr ⟨h.isSalient, h.isSolid⟩
/-- Every symmetric cone is self-dual. -/
theorem IsSymmetricCone.isSelfDual {K} (h : IsSymmetricCone (E := E) K) : K.IsSelfDual := h.2.2.1
/-- Every symmetric cone is homogeneous. -/
theorem IsSymmetricCone.isHomogeneous {K} (h : IsSymmetricCone (E := E) K) : K.IsHomogeneous :=
  h.2.2.2
end SymmetricCone
/-- In finite dimensions, `K.IsSymmetricCone` is equivalent to `K.IsSelfDual ∧ K.IsHomogeneous`. -/
theorem isSymmetricCone_iff_isSelfDual_and_isHomogeneous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} :
    K.IsSymmetricCone ↔ K.IsSelfDual ∧ K.IsHomogeneous :=
  ⟨fun h ↦ ⟨h.isSelfDual, h.isHomogeneous⟩, fun ⟨hs, hh⟩ ↦ ⟨hs.isSalient, hs.isSolid, hs, hh⟩⟩
section ConeIso
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
/-- Surjective `ℝ`-linear isometric equivalence `E ≃ₗᵢ[ℝ] F` identifying `K ⊆ E` with `L ⊆ F`. -/
structure ConeIso (K : ProperCone ℝ E) (L : ProperCone ℝ F) where
  /-- Underlying surjective `ℝ`-linear isometry `E ≃ₗᵢ[ℝ] F`. -/
  toLinearIsometryEquiv : E ≃ₗᵢ[ℝ] F
  /-- Membership equivalence `toLinearIsometryEquiv x ∈ L ↔ x ∈ K`. -/
  map_mem_iff' : ∀ x : E, toLinearIsometryEquiv x ∈ L ↔ x ∈ K
namespace ConeIso
variable {K : ProperCone ℝ E} {L : ProperCone ℝ F} {M : ProperCone ℝ G}
/-- Construct a `ConeIso K L` from mutually inverse `ℝ`-linear maps preserving squared norms. -/
def ofNormSq (toFun : E → F) (invFun : F → E) (left_inv : Function.LeftInverse invFun toFun)
    (right_inv : Function.RightInverse invFun toFun)
    (hadd : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (hsmul : ∀ (c : ℝ) x, toFun (c • x) = c • toFun x) (hsq : ∀ x, ‖toFun x‖ ^ 2 = ‖x‖ ^ 2)
    (hmem : ∀ x, toFun x ∈ L ↔ x ∈ K) : ConeIso K L :=
  ⟨{ toFun, invFun, left_inv, right_inv, map_add' := hadd, map_smul' := hsmul,
     norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hsq x) }, hmem⟩
/-- Coercion of isometric cone equivalences to maps `E → F`. -/
instance instFunLike : FunLike (ConeIso K L) E F where
  coe e := e.toLinearIsometryEquiv
  coe_injective e₁ e₂ h := by cases e₁; cases e₂; congr; exact DFunLike.coe_injective h
@[simp, grind =] lemma coe_toLinearIsometryEquiv (e : ConeIso K L) (x : E) :
    e.toLinearIsometryEquiv x = e x := rfl
@[ext] theorem ext {e₁ e₂ : ConeIso K L} (h : ∀ x, e₁ x = e₂ x) : e₁ = e₂ := DFunLike.ext e₁ e₂ h
@[simp, grind =] theorem map_mem_iff (e : ConeIso K L) {x : E} : e x ∈ L ↔ x ∈ K := e.map_mem_iff' x
@[simp] lemma norm_map (e : ConeIso K L) (x : E) : ‖e x‖ = ‖x‖ := e.toLinearIsometryEquiv.norm_map x
@[simp] lemma map_zero (e : ConeIso K L) : e 0 = 0 := e.toLinearIsometryEquiv.map_zero
@[simp] lemma map_add (e : ConeIso K L) (x y : E) : e (x + y) = e x + e y :=
  e.toLinearIsometryEquiv.map_add x y
@[simp] lemma map_sub (e : ConeIso K L) (x y : E) : e (x - y) = e x - e y :=
  e.toLinearIsometryEquiv.map_sub x y
@[simp] lemma map_neg (e : ConeIso K L) (x : E) : e (-x) = -e x := e.toLinearIsometryEquiv.map_neg x
@[simp] lemma map_smul (e : ConeIso K L) (c : ℝ) (x : E) : e (c • x) = c • e x :=
  e.toLinearIsometryEquiv.map_smul c x
/-- Reflexive isometric cone equivalence. -/
def refl (K : ProperCone ℝ E) : ConeIso K K := ⟨LinearIsometryEquiv.refl ℝ E, fun _ ↦ .rfl⟩
/-- Inverse isometric cone equivalence. -/
def symm (e : ConeIso K L) : ConeIso L K := ⟨e.toLinearIsometryEquiv.symm, fun y ↦ by
    have h := (e.map_mem_iff' (e.toLinearIsometryEquiv.symm y)).symm
    rwa [e.toLinearIsometryEquiv.apply_symm_apply] at h⟩
/-- Composition of isometric cone equivalences. -/
def trans (e₁ : ConeIso K L) (e₂ : ConeIso L M) : ConeIso K M :=
  ⟨e₁.toLinearIsometryEquiv.trans e₂.toLinearIsometryEquiv,
    fun x ↦ (e₂.map_mem_iff' (e₁ x)).trans (e₁.map_mem_iff' x)⟩
@[simp, grind =] lemma refl_apply (x : E) : refl K x = x := rfl
/-- Evaluation of `ConeIso.symm`. -/
@[grind =] lemma symm_apply (e : ConeIso K L) (y : F) :
    e.symm y = e.toLinearIsometryEquiv.symm y := rfl
@[simp] lemma symm_apply_apply (e : ConeIso K L) (x) : e.symm (e x) = x :=
  e.toLinearIsometryEquiv.symm_apply_apply x
@[simp] lemma apply_symm_apply (e : ConeIso K L) (y) : e (e.symm y) = y :=
  e.toLinearIsometryEquiv.apply_symm_apply y
@[simp, grind =] lemma trans_apply (e₁ : ConeIso K L) (e₂ : ConeIso L M) (x) :
    e₁.trans e₂ x = e₂ (e₁ x) := rfl
@[simp] theorem map_mem_interior_iff (e : ConeIso K L) {x : E} :
    e x ∈ interior (L : Set F) ↔ x ∈ interior (K : Set E) := by
  let h := e.toLinearIsometryEquiv.toHomeomorph
  have hp : h ⁻¹' (L : Set F) = K := Set.ext fun _ ↦ e.map_mem_iff
  change x ∈ h ⁻¹' interior (L : Set F) ↔ x ∈ interior (K : Set E); rw [h.preimage_interior, hp]
/-- Conjugation of `ConeAut K` to `ConeAut L` along `e : ConeIso K L`. -/
def conjConeAut (e : ConeIso K L) (g : ConeAut K) : ConeAut L :=
  ⟨e.toLinearIsometryEquiv.symm.toContinuousLinearEquiv.trans
    (g.toContinuousLinearEquiv.trans e.toLinearIsometryEquiv.toContinuousLinearEquiv), fun y ↦ by
    change e (g (e.symm y)) ∈ L ↔ y ∈ L; rw [e.map_mem_iff, g.map_mem_iff, e.symm.map_mem_iff]⟩
@[simp, grind =] lemma conjConeAut_apply (e : ConeIso K L) (g : ConeAut K) (y : F) :
    e.conjConeAut g y = e (g (e.symm y)) := rfl
/-- Salience is invariant under `ConeIso`. -/
theorem isSalient_iff (e : ConeIso K L) : K.IsSalient ↔ L.IsSalient := by
  simp only [ProperCone.isSalient_iff]; refine ⟨fun hK y hy hny ↦ ?_, fun hL x hx hnx ↦ ?_⟩
  · have h := hK (e.symm.map_mem_iff.mpr hy) (by simpa [map_neg] using e.symm.map_mem_iff.mpr hny)
    simpa [h] using (e.apply_symm_apply y).symm
  · have h := hL (e.map_mem_iff.mpr hx) (by simpa [map_neg] using e.map_mem_iff.mpr hnx)
    simpa [h] using (e.symm_apply_apply x).symm
/-- Solidity is invariant under `ConeIso`. -/
theorem isSolid_iff (e : ConeIso K L) : K.IsSolid ↔ L.IsSolid :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨e x, e.map_mem_interior_iff.mpr hx⟩,
    fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.symm.map_mem_interior_iff.mpr hy⟩⟩
/-- Regularity is invariant under `ConeIso`. -/
theorem isRegular_iff (e : ConeIso K L) : K.IsRegular ↔ L.IsRegular := by
  rw [ProperCone.isRegular_iff, ProperCone.isRegular_iff, e.isSalient_iff, e.isSolid_iff]
/-- Homogeneity is invariant under `ConeIso`. -/
theorem isHomogeneous_iff (e : ConeIso K L) : K.IsHomogeneous ↔ L.IsHomogeneous := by
  simp only [ProperCone.isHomogeneous_iff]; refine ⟨fun hK x y hx hy ↦ ?_, fun hL x y hx hy ↦ ?_⟩
  · obtain ⟨g, hg⟩ := hK (e.symm.map_mem_interior_iff.mpr hx) (e.symm.map_mem_interior_iff.mpr hy)
    exact ⟨e.conjConeAut g, by rw [conjConeAut_apply, hg, e.apply_symm_apply]⟩
  · obtain ⟨g, hg⟩ := hL (e.map_mem_interior_iff.mpr hx) (e.map_mem_interior_iff.mpr hy)
    exact ⟨e.symm.conjConeAut g, by change e.symm (g (e x)) = y; rw [hg, e.symm_apply_apply]⟩
/-- Face preservation under `ConeIso`. -/
theorem isFaceOf_map_iff (e : ConeIso K L) {F₀ : PointedCone ℝ E} :
    (F₀.map e.toLinearIsometryEquiv.toLinearMap).IsFaceOf L.toPointedCone ↔
      F₀.IsFaceOf K.toPointedCone := by
  have hKL : K.toPointedCone.map e.toLinearIsometryEquiv.toLinearMap = L.toPointedCone := by
    ext y; simp only [mem_toPointedCone]; exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ e.map_mem_iff.mpr hx,
      fun hy ↦ ⟨e.symm y, e.symm.map_mem_iff.mpr hy, e.apply_symm_apply y⟩⟩
  rw [← hKL]; exact PointedCone.isFaceOf_map_iff e.toLinearIsometryEquiv.injective
/-- Extreme-ray preservation under `ConeIso`. -/
theorem isFaceOf_hull_singleton_iff (e : ConeIso K L) {x : E} :
    (PointedCone.hull ℝ ({e x} : Set F)).IsFaceOf L.toPointedCone ↔
      (PointedCone.hull ℝ ({x} : Set E)).IsFaceOf K.toPointedCone := by
  rw [show e x = e.toLinearIsometryEquiv.toLinearMap x from rfl, ← map_hull_singleton,
    e.isFaceOf_map_iff]
end ConeIso
end ConeIso
private noncomputable def coneIsoProdCongr {E₁ E₂ F₁ F₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {K₁ : ProperCone ℝ E₁} {K₂ : ProperCone ℝ E₂} {L₁ : ProperCone ℝ F₁} {L₂ : ProperCone ℝ F₂}
    (e₁ : ConeIso K₁ L₁) (e₂ : ConeIso K₂ L₂) : ConeIso (K₁.prodLp K₂) (L₁.prodLp L₂) :=
  let eq := (WithLp.equiv 2 (F₁ × F₂)).injective; let eq' := (WithLp.equiv 2 (E₁ × E₂)).injective
  ConeIso.ofNormSq (fun z ↦ WithLp.toLp 2 (e₁ z.fst, e₂ z.snd))
    (fun w ↦ WithLp.toLp 2 (e₁.symm w.fst, e₂.symm w.snd))
    (fun _ ↦ eq' (Prod.ext (e₁.symm_apply_apply _) (e₂.symm_apply_apply _)))
    (fun _ ↦ eq (Prod.ext (e₁.apply_symm_apply _) (e₂.apply_symm_apply _)))
    (fun _ _ ↦ eq (Prod.ext (e₁.map_add _ _) (e₂.map_add _ _)))
    (fun _ _ ↦ eq (Prod.ext (e₁.map_smul _ _) (e₂.map_smul _ _)))
    (fun _ ↦ by rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; simp)
    (fun _ ↦ and_congr e₁.map_mem_iff e₂.map_mem_iff)
section ConeIsoInner
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {K : ProperCone ℝ E} {L : ProperCone ℝ F}
@[simp] lemma ConeIso.inner_map_map (e : ConeIso K L) (x y : E) :
    inner ℝ (e x) (e y) = inner ℝ x y := e.toLinearIsometryEquiv.inner_map_map x y
/-- Dual-cone membership invariance under an isometric cone equivalence. -/
theorem ConeIso.map_mem_innerDual_iff [CompleteSpace E] [CompleteSpace F]
    (e : ConeIso K L) {x : E} :
    e x ∈ ProperCone.innerDual (L : Set F) ↔ x ∈ ProperCone.innerDual (K : Set E) := by
  simp only [mem_innerDual, SetLike.mem_coe]
  refine ⟨fun h z hz ↦ by simpa [e.inner_map_map] using h (e.map_mem_iff.mpr hz), fun h y hy ↦ ?_⟩
  have h₀ := h (e.symm.map_mem_iff.mpr hy); rwa [← e.inner_map_map, e.apply_symm_apply] at h₀
/-- Self-duality is invariant under `ConeIso`. -/
theorem ConeIso.isSelfDual_iff [CompleteSpace E] [CompleteSpace F] (e : ConeIso K L) :
    K.IsSelfDual ↔ L.IsSelfDual := by
  simp only [ProperCone.isSelfDual_iff, SetLike.ext_iff]
  exact ⟨fun h y ↦ by rw [← e.apply_symm_apply y, e.map_mem_innerDual_iff, e.map_mem_iff, h],
    fun h x ↦ by rw [← e.map_mem_innerDual_iff, ← e.map_mem_iff, h]⟩
/-- Symmetric-cone structure is invariant under `ConeIso`. -/
theorem ConeIso.isSymmetricCone_iff [CompleteSpace E] [CompleteSpace F] (e : ConeIso K L) :
    K.IsSymmetricCone ↔ L.IsSymmetricCone := by
  rw [ProperCone.isSymmetricCone_iff, ProperCone.isSymmetricCone_iff, e.isSalient_iff,
    e.isSolid_iff, e.isSelfDual_iff, e.isHomogeneous_iff]
end ConeIsoInner
section PiLp
variable {ι : Type*} {V : ι → Type*}
section Normed
variable [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
/-- The finite $L^2$ direct product of proper cones `C i ⊆ V i` inside `PiLp 2 V`. -/
def piLp (C : ∀ i, ProperCone ℝ (V i)) : ProperCone ℝ (PiLp 2 V) where
  carrier := {x | ∀ i, x i ∈ C i}; add_mem' ha hb i := (C i).add_mem (ha i) (hb i)
  zero_mem' i := (C i).zero_mem; smul_mem' c _ ha i := (C i).smul_mem (ha i) c.val_nonneg
  isClosed' := by
    rw [show {x : PiLp 2 V | ∀ i, x i ∈ C i} = ⋂ i, {x : PiLp 2 V | x i ∈ C i} by ext; simp]
    exact isClosed_iInter fun i ↦ (C i).isClosed.preimage (PiLp.continuous_apply 2 V i)
lemma piLp_def (C : ∀ i, ProperCone ℝ (V i)) :
    (piLp C : Set (PiLp 2 V)) = {x | ∀ i, x i ∈ C i} := rfl
@[simp, grind =] lemma mem_piLp_iff {C : ∀ i, ProperCone ℝ (V i)} {x : PiLp 2 V} :
    x ∈ piLp C ↔ ∀ i, x i ∈ C i := .rfl
/-- Interior of a finite `piLp` product cone is the coordinatewise product of interiors. -/
theorem mem_interior_piLp_iff [Finite ι] {C : ∀ i, ProperCone ℝ (V i)} {x : PiLp 2 V} :
    x ∈ interior (piLp C : Set (PiLp 2 V)) ↔ ∀ i, x i ∈ interior (C i : Set (V i)) := by
  let _ := Fintype.ofFinite ι; let e : PiLp 2 V ≃ₜ ∀ i, V i := PiLp.homeomorph 2 V
  have h : (piLp C : Set (PiLp 2 V)) = e ⁻¹' Set.univ.pi fun i ↦ (C i : Set (V i)) :=
    Set.ext fun z ↦ by simp [e, PiLp.homeomorph]
  rw [h, ← e.preimage_interior, Set.mem_preimage, interior_pi_set Set.finite_univ]
  simp [e, PiLp.homeomorph]
/-- Coordinatewise salience characterization for `piLp C`. -/
theorem isSalient_piLp_iff {C : ∀ i, ProperCone ℝ (V i)} :
    (piLp C).IsSalient ↔ ∀ i, (C i).IsSalient := by
  classical
  simp only [isSalient_iff, mem_piLp_iff]
  refine ⟨fun h i v hv hnv ↦ ?_, fun h x hx hnx ↦ by ext i; exact h i (hx i) (hnx i)⟩
  have hs (w : V i) (hw : w ∈ C i) (j : ι) : PiLp.single 2 i w j ∈ C j := by
    rcases eq_or_ne j i with rfl | hne <;> simp [*]
  simpa using congrArg (fun z : PiLp 2 V ↦ z i)
    (h (hs v hv) (by simpa only [PiLp.neg_apply, ← PiLp.single_neg] using hs (-v) hnv))
/-- Coordinatewise solidity characterization for a finite `piLp` product cone. -/
theorem isSolid_piLp_iff [Finite ι] {C : ∀ i, ProperCone ℝ (V i)} :
    (piLp C).IsSolid ↔ ∀ i, (C i).IsSolid := by
  simp only [isSolid_iff]; exact ⟨fun ⟨x, hx⟩ i ↦ ⟨x i, (mem_interior_piLp_iff.mp hx) i⟩,
    fun h ↦ ⟨WithLp.toLp 2 fun i ↦ (h i).some, mem_interior_piLp_iff.mpr fun i ↦ (h i).some_mem⟩⟩
/-- Coordinatewise regularity characterization for a finite `piLp` product cone. -/
theorem isRegular_piLp_iff [Finite ι] {C : ∀ i, ProperCone ℝ (V i)} :
    (piLp C).IsRegular ↔ ∀ i, (C i).IsRegular := by
  simp only [isRegular_iff, isSalient_piLp_iff, isSolid_piLp_iff, forall_and]
/-- A finite `piLp` product of homogeneous proper cones is homogeneous. -/
theorem isHomogeneous_piLp_of_forall [Finite ι] {C : ∀ i, ProperCone ℝ (V i)}
    (hC : ∀ i, (C i).IsHomogeneous) : (piLp C).IsHomogeneous := by
  let _ := Fintype.ofFinite ι; intro x y hx hy; rw [mem_interior_piLp_iff] at hx hy
  choose g hg using fun i ↦ hC i (hx i) (hy i); let e := (PiLp.continuousLinearEquiv 2 ℝ V).trans
    ((ContinuousLinearEquiv.piCongrRight fun i ↦ (g i).toContinuousLinearEquiv).trans
      (PiLp.continuousLinearEquiv 2 ℝ V).symm)
  exact ⟨⟨e, fun _ ↦ forall_congr' fun i ↦ (g i).map_mem_iff⟩, by ext i; exact hg i⟩
end Normed
section InnerDual
variable [Fintype ι] [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
  [∀ i, CompleteSpace (V i)]
@[simp] theorem innerDual_piLp (C : ∀ i, ProperCone ℝ (V i)) :
    ProperCone.innerDual (piLp C : Set (PiLp 2 V)) =
      piLp fun i ↦ ProperCone.innerDual (C i : Set (V i)) := by
  classical
  ext z; simp only [mem_innerDual, SetLike.mem_coe, mem_piLp_iff]
  refine ⟨fun h i v hv ↦ ?_, fun h x hx ↦ ?_⟩
  · have h0 := h (x := PiLp.single 2 i v) fun j ↦ by rcases eq_or_ne j i with rfl | hne <;> simp [*]
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)] at h0; simpa using h0
  · change 0 ≤ inner ℝ x z; rw [PiLp.inner_apply]; exact Finset.sum_nonneg fun i _ ↦ h i (hx i)
/-- Coordinatewise self-duality characterization for a finite `piLp` product cone. -/
theorem isSelfDual_piLp_iff {C : ∀ i, ProperCone ℝ (V i)} :
    (piLp C).IsSelfDual ↔ ∀ i, (C i).IsSelfDual := by
  classical
  simp only [isSelfDual_iff, innerDual_piLp]; refine ⟨fun h i ↦ ?_, fun h ↦ by simp_rw [h]⟩
  ext v; have hv := SetLike.ext_iff.mp h (PiLp.single 2 i v); simp only [mem_piLp_iff] at hv
  exact ⟨fun _ ↦ by simpa using hv.mp (fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*]) i,
    fun _ ↦ by simpa using hv.mpr (fun j ↦ by rcases eq_or_ne j i with rfl | h <;> simp [*]) i⟩
end InnerDual
end PiLp
section Irreducible
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- `K` is *irreducible* if `Nontrivial E` and `K` admits no nontrivial `prodLp` `ConeIso`. -/
def IsIrreducibleCone (K : ProperCone ℝ E) : Prop :=
  Nontrivial E ∧ ¬ ∃ (E₁ E₂ : Type u) (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℝ E₁)
    (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℝ E₂) (_ : Nontrivial E₁) (_ : Nontrivial E₂)
    (K₁ : ProperCone ℝ E₁) (K₂ : ProperCone ℝ E₂), Nonempty (ConeIso K (K₁.prodLp K₂))
lemma isIrreducibleCone_def (K : ProperCone ℝ E) : K.IsIrreducibleCone =
    (Nontrivial E ∧ ¬ ∃ (E₁ E₂ : Type u) (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℝ E₁)
      (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℝ E₂) (_ : Nontrivial E₁)
      (_ : Nontrivial E₂) (K₁ : ProperCone ℝ E₁) (K₂ : ProperCone ℝ E₂),
      Nonempty (ConeIso K (K₁.prodLp K₂))) := rfl
@[simp, grind =] lemma isIrreducibleCone_iff {K : ProperCone ℝ E} : K.IsIrreducibleCone ↔
    Nontrivial E ∧ ¬ ∃ (E₁ E₂ : Type u) (_ : NormedAddCommGroup E₁) (_ : InnerProductSpace ℝ E₁)
      (_ : NormedAddCommGroup E₂) (_ : InnerProductSpace ℝ E₂) (_ : Nontrivial E₁)
      (_ : Nontrivial E₂) (K₁ : ProperCone ℝ E₁) (K₂ : ProperCone ℝ E₂),
      Nonempty (ConeIso K (K₁.prodLp K₂)) := .rfl
/-- Ambient nontriviality of an irreducible cone. -/
theorem IsIrreducibleCone.nontrivial {K : ProperCone ℝ E} (h : K.IsIrreducibleCone) :
    Nontrivial E := h.1
/-- A proper cone `K` is an *irreducible symmetric cone* if it is both symmetric and irreducible. -/
def IsIrreducibleSymmetricCone [CompleteSpace E] (K : ProperCone ℝ E) : Prop :=
  K.IsSymmetricCone ∧ K.IsIrreducibleCone
lemma isIrreducibleSymmetricCone_def [CompleteSpace E] (K : ProperCone ℝ E) :
    K.IsIrreducibleSymmetricCone = (K.IsSymmetricCone ∧ K.IsIrreducibleCone) := rfl
@[simp, grind =] lemma isIrreducibleSymmetricCone_iff [CompleteSpace E] {K : ProperCone ℝ E} :
    K.IsIrreducibleSymmetricCone ↔ K.IsSymmetricCone ∧ K.IsIrreducibleCone := .rfl
/-- Underlying `IsSymmetricCone` projection from `IsIrreducibleSymmetricCone`. -/
theorem IsIrreducibleSymmetricCone.isSymmetricCone [CompleteSpace E] {K : ProperCone ℝ E}
    (h : K.IsIrreducibleSymmetricCone) : K.IsSymmetricCone := h.1
/-- Underlying `IsIrreducibleCone` projection from `IsIrreducibleSymmetricCone`. -/
theorem IsIrreducibleSymmetricCone.isIrreducibleCone [CompleteSpace E] {K : ProperCone ℝ E}
    (h : K.IsIrreducibleSymmetricCone) : K.IsIrreducibleCone := h.2
private lemma exists_submodule_prodLp_of_coneIso {F₁ F₂ : Type v}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [Nontrivial F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂] [Nontrivial F₂]
    {K : ProperCone ℝ E} {K₁ : ProperCone ℝ F₁} {K₂ : ProperCone ℝ F₂}
    (φ : ConeIso K (K₁.prodLp K₂)) : ∃ (W₁ W₂ : Submodule ℝ E) (_ : Nontrivial W₁)
      (_ : Nontrivial W₂) (L₁ : ProperCone ℝ W₁) (L₂ : ProperCone ℝ W₂),
      W₁ ⟂ W₂ ∧ Nonempty (ConeIso K (L₁.prodLp L₂)) := by
  let ι₁ : F₁ →ₗᵢ[ℝ] E := ⟨φ.symm.toLinearIsometryEquiv.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (F₁ × F₂)).symm.toLinearMap.comp (.inl ℝ F₁ F₂)), fun x₁ ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)⟩
  let ι₂ : F₂ →ₗᵢ[ℝ] E := ⟨φ.symm.toLinearIsometryEquiv.toLinearMap.comp
    ((WithLp.linearEquiv 2 ℝ (F₁ × F₂)).symm.toLinearMap.comp (.inr ℝ F₁ F₂)), fun x₂ ↦
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp)⟩
  let e₁ := ι₁.equivRange; let e₂ := ι₂.equivRange
  let L₁ := K₁.comap e₁.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let L₂ := K₂.comap e₂.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have horth : LinearMap.range ι₁.toLinearMap ⟂ LinearMap.range ι₂.toLinearMap := by
    rw [Submodule.isOrtho_iff_inner_eq]; rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩
    change inner ℝ (φ.symm (WithLp.toLp 2 (x₁, 0))) (φ.symm (WithLp.toLp 2 (0, x₂))) = 0
    rw [φ.symm.inner_map_map, WithLp.prod_inner_apply]; simp
  exact ⟨_, _, e₁.symm.toEquiv.nontrivial, e₂.symm.toEquiv.nontrivial, L₁, L₂, horth,
    ⟨φ.trans (coneIsoProdCongr ⟨e₁, fun _ ↦ by simp [L₁]⟩ ⟨e₂, fun _ ↦ by simp [L₂]⟩)⟩⟩
/-- Cone irreducibility is universe-polymorphically invariant under `ConeIso`. -/
theorem ConeIso.isIrreducibleCone_iff {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {K : ProperCone ℝ E} {L : ProperCone ℝ F} (e : ConeIso K L) :
    K.IsIrreducibleCone ↔ L.IsIrreducibleCone := by
  refine ⟨fun ⟨_, hno⟩ ↦ ⟨e.symm.toLinearIsometryEquiv.toEquiv.nontrivial,
      fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨φ⟩⟩ ↦ ?_⟩,
    fun ⟨_, hno⟩ ↦ ⟨e.toLinearIsometryEquiv.toEquiv.nontrivial,
      fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨φ⟩⟩ ↦ ?_⟩⟩
  · obtain ⟨W₁, W₂, h1, h2, L₁, L₂, -, ⟨ψ⟩⟩ := exists_submodule_prodLp_of_coneIso (e.trans φ)
    exact hno ⟨W₁, W₂, _, _, _, _, h1, h2, L₁, L₂, ⟨ψ⟩⟩
  · obtain ⟨W₁, W₂, h1, h2, L₁, L₂, -, ⟨ψ⟩⟩ := exists_submodule_prodLp_of_coneIso (e.symm.trans φ)
    exact hno ⟨W₁, W₂, _, _, _, _, h1, h2, L₁, L₂, ⟨ψ⟩⟩
/-- Every proper cone in a `1`-dimensional real inner product space is irreducible. -/
theorem isIrreducibleCone_of_finrank_eq_one [FiniteDimensional ℝ E] (hfin : Module.finrank ℝ E = 1)
    (K : ProperCone ℝ E) : K.IsIrreducibleCone := by
  refine ⟨Module.nontrivial_of_finrank_eq_succ hfin, fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨φ⟩⟩ ↦ ?_⟩
  obtain ⟨W₁, W₂, _, _, L₁, L₂, -, ⟨ψ⟩⟩ := exists_submodule_prodLp_of_coneIso φ
  have hsum : Module.finrank ℝ E = Module.finrank ℝ W₁ + Module.finrank ℝ W₂ :=
    (ψ.toLinearIsometryEquiv.toLinearEquiv.trans
      (WithLp.linearEquiv 2 ℝ (W₁ × W₂))).finrank_eq.trans
      (Module.finrank_prod (R := ℝ) (M := W₁) (M' := W₂))
  have h1 := Module.finrank_pos (R := ℝ) (M := W₁)
  have h2 := Module.finrank_pos (R := ℝ) (M := W₂); omega
/-- Irreducible symmetric cone structure is invariant under `ConeIso`. -/
theorem ConeIso.isIrreducibleSymmetricCone_iff [CompleteSpace E] {F : Type v}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {K : ProperCone ℝ E} {L : ProperCone ℝ F} (e : ConeIso K L) :
    K.IsIrreducibleSymmetricCone ↔ L.IsIrreducibleSymmetricCone :=
  and_congr e.isSymmetricCone_iff e.isIrreducibleCone_iff
end Irreducible
section ExtremeRays
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- **Krein–Milman**: salient finite-dimensional cones equal their closed extreme-ray conic hull. -/
theorem closure_hull_extremeRays_eq {K : ProperCone ℝ E} (hK : K.IsSalient) :
    closure (PointedCone.hull ℝ {e : E | e ∈ K ∧ e ≠ 0 ∧
      (PointedCone.hull ℝ ({e} : Set E)).IsFaceOf K.toPointedCone} : Set E) = (K : Set E) := by
  let Rset := {e : E | e ∈ K ∧ e ≠ 0 ∧ (PointedCone.hull ℝ ({e} : Set E)).IsFaceOf K.toPointedCone}
  let H : PointedCone ℝ E := PointedCone.hull ℝ Rset
  refine Set.Subset.antisymm (closure_minimal (Submodule.span_le.mpr fun e he ↦ he.1) K.isClosed) ?_
  obtain ⟨u, hu⟩ := isSolid_innerDual_iff_isSalient.mpr hK
  have hu_pos : ∀ x ∈ K, x ≠ 0 → 0 < inner ℝ u x := fun x hx hx0 ↦
    inner_pos_of_mem_interior_of_mem_innerDual (K := ProperCone.innerDual (K : Set E)) hu
      (by rwa [K.innerDual_innerDual]) hx0
  obtain ⟨δ, hδ, hcoerc⟩ := exists_pos_mul_norm_le_inner_of_forall_innerDual_pos
    (K := ProperCone.innerDual (K : Set E)) (x := u)
    (fun x hx hx0 ↦ hu_pos x (by rwa [K.innerDual_innerDual] at hx) hx0)
  let B : Set E := {x : E | x ∈ K ∧ inner ℝ u x = 1}
  have hB_comp : IsCompact B := Metric.isCompact_of_isClosed_isBounded
    (K.isClosed.inter (isClosed_eq (continuous_const.inner continuous_id) continuous_const))
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1 / δ, fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, le_div_iff₀' hδ]
      linarith [hcoerc x (by rw [K.innerDual_innerDual]; exact hx.1), hx.2]⟩)
  have hB_conv : Convex ℝ B := fun x hx y hy a b ha hb hab ↦
    ⟨K.convex hx.1 hy.1 ha hb hab, by simp [inner_add_right, inner_smul_right, hx.2, hy.2, hab]⟩
  have hmemB {v} (hv : v ∈ K) (hp : 0 < inner ℝ u v) : (inner ℝ u v)⁻¹ • v ∈ B :=
    ⟨K.smul_mem hv (inv_nonneg.mpr hp.le), by simp [inner_smul_right, inv_mul_cancel₀ hp.ne']⟩
  have hB_in : B ⊆ closure (H : Set E) := by
    rw [← closure_convexHull_extremePoints hB_comp hB_conv]
    refine closure_mono (convexHull_min (fun e he ↦ Submodule.subset_span
      ⟨he.1.1, fun h0 ↦ by simpa [h0] using he.1.2, PointedCone.IsFaceOf.of_mem_of_add_mem_left
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he.1.1)) fun {x y} hx hy hxy ↦ by
          rcases eq_or_ne x 0 with rfl | hx0; · exact zero_mem _
          rcases eq_or_ne y 0 with rfl | hy0; · simpa using hxy
          obtain ⟨c, -, hc⟩ := PointedCone.mem_hull_singleton.mp hxy
          have hα := hu_pos x hx hx0; have hβ := hu_pos y hy hy0
          have hc_eq : c = inner ℝ u x + inner ℝ u y := by
            simpa [inner_smul_right, inner_add_right, he.1.2] using congrArg (inner ℝ u) hc
          have hc_pos : 0 < c := by linarith
          have hseg : e ∈ openSegment ℝ ((inner ℝ u x)⁻¹ • x) ((inner ℝ u y)⁻¹ • y) :=
            ⟨inner ℝ u x / c, inner ℝ u y / c, div_pos hα hc_pos, div_pos hβ hc_pos,
              by rw [← add_div, ← hc_eq, div_self hc_pos.ne'], by
                rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm _ c⁻¹, mul_comm (inner ℝ u y) c⁻¹,
                  mul_smul, mul_smul, smul_inv_smul₀ hα.ne', smul_inv_smul₀ hβ.ne', ← smul_add,
                  ← hc, inv_smul_smul₀ hc_pos.ne']⟩
          exact PointedCone.mem_hull_singleton.mpr ⟨inner ℝ u x, hα.le, by
            rw [← he.2 (hmemB hx hα) (hmemB hy hβ) hseg]; exact smul_inv_smul₀ hα.ne' x⟩⟩) H.convex)
  intro x hx; rcases eq_or_ne x 0 with rfl | hx0; · exact subset_closure (zero_mem H)
  have hα := hu_pos x hx hx0
  exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact H.smul_mem hα.le hz)
    (image_closure_subset_closure_image (continuous_const_smul (inner ℝ u x))
      ⟨_, hB_in (hmemB hx hα), smul_inv_smul₀ hα.ne' x⟩)
/-- Extreme rays of any finite-dimensional regular proper cone span the ambient space `E`. -/
theorem span_extremeRays_eq_top {K : ProperCone ℝ E} (hK : K.IsRegular) :
    Submodule.span ℝ {e : E | e ∈ K ∧ e ≠ 0 ∧
      (PointedCone.hull ℝ ({e} : Set E)).IsFaceOf K.toPointedCone} = ⊤ := by
  let Rset := {e : E | e ∈ K ∧ e ≠ 0 ∧ (PointedCone.hull ℝ ({e} : Set E)).IsFaceOf K.toPointedCone}
  let W := Submodule.span ℝ Rset; have hK_le : (K : Set E) ⊆ W := by
    rw [← closure_hull_extremeRays_eq hK.isSalient]
    exact closure_minimal (Submodule.span_le.mpr (show Rset ⊆ (W.restrictScalars (Nonneg ℝ) : Set E)
      from Submodule.subset_span)) (Submodule.isClosed_of_finiteDimensional W)
  rw [eq_top_iff, ← hK.isSolid.span_eq_top]; exact Submodule.span_le.mpr hK_le
end ExtremeRays
section PiLpExtremeRays
variable {ι : Type*} {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
/-- Extreme rays of `piLp C` have singleton support and project to extreme rays of that factor. -/
theorem existsUnique_ne_zero_of_isFaceOf_piLp {C : ∀ i, ProperCone ℝ (V i)} {z : PiLp 2 V}
    (hz : z ∈ piLp C) (hz0 : z ≠ 0)
    (hface : (PointedCone.hull ℝ ({z} : Set (PiLp 2 V))).IsFaceOf (piLp C).toPointedCone) :
    (∃! i, z i ≠ 0) ∧
      ∀ i, z i ≠ 0 → (PointedCone.hull ℝ ({z i} : Set (V i))).IsFaceOf (C i).toPointedCone := by
  classical
  obtain ⟨i₀, hi₀⟩ : ∃ i, z i ≠ 0 := by by_contra! hall; exact hz0 (by ext i; exact hall i)
  have hsupp : ∀ j, j ≠ i₀ → z j = 0 := fun j hj ↦ by
    let u := PiLp.single 2 i₀ (z i₀)
    have hu : u ∈ (piLp C).toPointedCone := fun k ↦ by
      rcases eq_or_ne k i₀ with rfl | hne <;> simp [u, *, hz k]
    have hw : z - u ∈ (piLp C).toPointedCone := fun k ↦ by
      rcases eq_or_ne k i₀ with rfl | hne <;> simp [u, *, hz k]
    obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.mp (hface.mem_of_add_mem_left hu hw
      (by rw [add_sub_cancel]; exact Submodule.subset_span (Set.mem_singleton z)))
    have hri₀ : r • z i₀ = z i₀ := by simpa [u] using congrArg (fun x : PiLp 2 V ↦ x i₀) hr
    have hr1 : r = 1 := sub_eq_zero.mp
      ((smul_eq_zero.mp (by rw [sub_smul, one_smul, hri₀, sub_self])).resolve_right hi₀)
    simpa [u, hj, hr1] using congrArg (fun x : PiLp 2 V ↦ x j) hr
  refine ⟨⟨i₀, hi₀, fun j hj ↦ by_contra fun hne ↦ hj (hsupp j hne)⟩, fun i hi ↦ ?_⟩
  have hii₀ : i = i₀ := by_contra fun hne ↦ hi (hsupp i hne); subst hii₀
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hz i))) fun {a b} ha hb hab ↦ ?_
  obtain ⟨c, hc, hcab⟩ := PointedCone.mem_hull_singleton.mp hab
  have hsm (v : V i) (hv : v ∈ C i) : PiLp.single 2 i v ∈ (piLp C).toPointedCone := fun k ↦ by
    rcases eq_or_ne k i with rfl | hne <;> simp [*]
  obtain ⟨r, hr, hrua⟩ := PointedCone.mem_hull_singleton.mp <| hface.mem_of_add_mem_left (hsm a ha)
    (hsm b hb) (PointedCone.mem_hull_singleton.mpr ⟨c, hc, by
      ext k; rcases eq_or_ne k i with rfl | hne; · simpa using hcab
      · simp [hne, hsupp k hne]⟩)
  exact PointedCone.mem_hull_singleton.mpr
    ⟨r, hr, by simpa using congrArg (fun x : PiLp 2 V ↦ x i) hrua⟩
/-- Single-coordinate embedding of an extreme ray of `C i` is an extreme ray of `piLp C`. -/
theorem isFaceOf_single_piLp_of_isFaceOf [DecidableEq ι] {C : ∀ i, ProperCone ℝ (V i)}
    (hsal : ∀ i, (C i).IsSalient) (i : ι) {v : V i}
    (hface : (PointedCone.hull ℝ ({v} : Set (V i))).IsFaceOf (C i).toPointedCone) :
    (PointedCone.hull ℝ ({PiLp.single 2 i v} : Set (PiLp 2 V))).IsFaceOf
      (piLp C).toPointedCone := by
  have hvC : v ∈ C i := hface.le (Submodule.subset_span (Set.mem_singleton v))
  refine PointedCone.IsFaceOf.of_mem_of_add_mem_left
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr fun k ↦ by
      rcases eq_or_ne k i with rfl | hne <;> simp [*])) fun {x y} hx hy hxy ↦ ?_
  obtain ⟨c, hc, hcxy⟩ := PointedCone.mem_hull_singleton.mp hxy
  obtain ⟨r, hr, hrxi⟩ := PointedCone.mem_hull_singleton.mp <| hface.mem_of_add_mem_left (hx i)
    (hy i) (PointedCone.mem_hull_singleton.mpr ⟨c, hc,
      by simpa using congrArg (fun z : PiLp 2 V ↦ z i) hcxy⟩)
  refine PointedCone.mem_hull_singleton.mpr ⟨r, hr, by
    ext k; rcases eq_or_ne k i with rfl | hne; · simpa using hrxi
    · have h0 : x k + y k = 0 := by simpa [hne] using (congrArg (fun z : PiLp 2 V ↦ z k) hcxy).symm
      simp [hne, hsal k (hx k) ((eq_neg_of_add_eq_zero_right h0) ▸ hy k)]⟩
/-- Every extreme ray of a binary product `K₁.prodLp K₂` vanishes in at least one factor. -/
theorem isFaceOf_prodLp_or {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : ProperCone ℝ E₁} {K₂ : ProperCone ℝ E₂}
    {z : WithLp 2 (E₁ × E₂)} (hz : z ∈ K₁.prodLp K₂)
    (hface : (PointedCone.hull ℝ ({z} : Set (WithLp 2 (E₁ × E₂)))).IsFaceOf
      (K₁.prodLp K₂).toPointedCone) : z.snd = 0 ∨ z.fst = 0 := by
  by_contra! hne; let u := WithLp.toLp 2 (z.fst, (0 : E₂)); let w := WithLp.toLp 2 ((0 : E₁), z.snd)
  obtain ⟨r, -, hr⟩ := PointedCone.mem_hull_singleton.mp <| hface.mem_of_add_mem_left (x := u)
    (y := w) ⟨hz.1, K₂.zero_mem⟩ ⟨K₁.zero_mem, hz.2⟩ (by
      rw [show u + w = z from (WithLp.equiv 2 _).injective (Prod.ext (add_zero _) (zero_add _))]
      exact Submodule.subset_span (Set.mem_singleton z))
  have h1 : r • z.fst = z.fst := congrArg (fun x : WithLp 2 (E₁ × E₂) ↦ x.fst) hr
  have hr1 : r = 1 := sub_eq_zero.mp
    ((smul_eq_zero.mp (by rw [sub_smul, one_smul, h1, sub_self])).resolve_right hne.2)
  have h2 : (r • z).snd = 0 := congrArg (fun x : WithLp 2 (E₁ × E₂) ↦ x.snd) hr
  rw [hr1, one_smul] at h2; exact hne.1 h2
private lemma exists_extremeRay_proj_ne_zero {E F G : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [AddCommGroup G] [Module ℝ G] [Nontrivial G]
    {K : ProperCone ℝ E} (hK : K.IsRegular) {L : ProperCone ℝ F} (φ : ConeIso K L)
    (p : F →ₗ[ℝ] G) (hp : Function.Surjective p) :
    ∃ z ∈ K, z ≠ 0 ∧ (PointedCone.hull ℝ ({z} : Set E)).IsFaceOf K.toPointedCone ∧ p (φ z) ≠ 0 := by
  by_contra! hall; obtain ⟨y, hy⟩ := exists_ne (0 : G); obtain ⟨q, rfl⟩ := hp y
  have hker : Submodule.span ℝ {e : E | e ∈ K ∧ e ≠ 0 ∧
      (PointedCone.hull ℝ ({e} : Set E)).IsFaceOf K.toPointedCone} ≤
      LinearMap.ker (p.comp φ.toLinearIsometryEquiv.toLinearMap) :=
    Submodule.span_le.mpr fun e ⟨h1, h2, h3⟩ ↦ hall e h1 h2 h3
  rw [span_extremeRays_eq_top hK, top_le_iff] at hker
  have h0 := LinearMap.congr_fun (LinearMap.ker_eq_top.mp hker) (φ.symm q)
  change p (φ (φ.symm q)) = 0 at h0; rw [φ.apply_symm_apply] at h0; exact hy h0
private lemma exists_extremeRay_pair_of_prodLp {E E₁ E₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [Nontrivial E₂]
    {K : ProperCone ℝ E} (hK : K.IsRegular) {K₁ : ProperCone ℝ E₁} {K₂ : ProperCone ℝ E₂}
    (φ : ConeIso K (K₁.prodLp K₂)) :
    ∃ z₁ z₂ : E, z₁ ∈ K ∧ z₂ ∈ K ∧ z₁ ≠ 0 ∧ z₂ ≠ 0 ∧ inner ℝ z₁ z₂ = 0 ∧
      (PointedCone.hull ℝ ({z₁} : Set E)).IsFaceOf K.toPointedCone ∧
      (PointedCone.hull ℝ ({z₂} : Set E)).IsFaceOf K.toPointedCone ∧
      (φ z₁).snd = 0 ∧ (φ z₂).fst = 0 := by
  obtain ⟨z₁, hz₁K, hz₁0, hz₁f, h₁⟩ := exists_extremeRay_proj_ne_zero hK φ
    ((LinearMap.fst ℝ E₁ E₂).comp (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).toLinearMap)
    fun y ↦ ⟨WithLp.toLp 2 (y, 0), rfl⟩
  obtain ⟨z₂, hz₂K, hz₂0, hz₂f, h₂⟩ := exists_extremeRay_proj_ne_zero hK φ
    ((LinearMap.snd ℝ E₁ E₂).comp (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).toLinearMap)
    fun y ↦ ⟨WithLp.toLp 2 (0, y), rfl⟩
  have hs₁ : (φ z₁).snd = 0 := (isFaceOf_prodLp_or (φ.map_mem_iff.mpr hz₁K)
    (φ.isFaceOf_hull_singleton_iff.mpr hz₁f)).resolve_right h₁
  have hf₂ : (φ z₂).fst = 0 := (isFaceOf_prodLp_or (φ.map_mem_iff.mpr hz₂K)
    (φ.isFaceOf_hull_singleton_iff.mpr hz₂f)).resolve_left h₂
  refine ⟨z₁, z₂, hz₁K, hz₂K, hz₁0, hz₂0, ?_, hz₁f, hz₂f, hs₁, hf₂⟩
  rw [← φ.inner_map_map, WithLp.prod_inner_apply]; simp [hs₁, hf₂]
end PiLpExtremeRays
private noncomputable def piLpSingleCLM {ι : Type*} [Finite ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    (i : ι) : V i →L[ℝ] PiLp 2 V := let _ := Fintype.ofFinite ι; LinearMap.toContinuousLinearMap
    { toFun := PiLp.single 2 i, map_add' := fun _ _ ↦ PiLp.single_add 2 i
      map_smul' := fun _ _ ↦ by ext k; rcases eq_or_ne k i with rfl | hne <;> simp [*] }
section FactorPermutation
/-- Idempotent maps `P` with `P(K) ⊆ K` and `(1 - P)(K) ⊆ K` on self-dual cones are self-adjoint. -/
theorem isSelfAdjoint_of_idempotent_cone_summand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSelfDual)
    {P : E →L[ℝ] E} (hP_idem : P.comp P = P) (hPK : ∀ x ∈ K, P x ∈ K)
    (h1PK : ∀ x ∈ K, x - P x ∈ K) : ContinuousLinearMap.adjoint P = P := by
  let Q : E →L[ℝ] E := ContinuousLinearMap.adjoint P; have hQ_idem : Q.comp Q = Q := by
    change ContinuousLinearMap.adjoint P ∘L _ = _; rw [← ContinuousLinearMap.adjoint_comp, hP_idem]
  have hQK (y) (hy : y ∈ K) : Q y ∈ K := hK.mem_iff_forall_inner_nonneg.mpr fun z hz ↦ by
    rw [show Q y = ContinuousLinearMap.adjoint P y from rfl, ContinuousLinearMap.adjoint_inner_left]
    exact hK.mem_iff_forall_inner_nonneg.mp hy (P z) (hPK z hz)
  have h1QK (y) (hy : y ∈ K) : y - Q y ∈ K := hK.mem_iff_forall_inner_nonneg.mpr fun z hz ↦ by
    rw [inner_sub_left, show Q y = ContinuousLinearMap.adjoint P y from rfl,
      ContinuousLinearMap.adjoint_inner_left, ← inner_sub_right]
    exact hK.mem_iff_forall_inner_nonneg.mp hy (z - P z) (h1PK z hz)
  have hextr (T : E →L[ℝ] E) (hT : T.comp T = T) (hTK : ∀ x ∈ K, T x ∈ K)
      (h1TK : ∀ x ∈ K, x - T x ∈ K) {e : E} (heK : e ∈ K) (he0 : e ≠ 0)
      (hface : (PointedCone.hull ℝ ({e} : Set E)).IsFaceOf K.toPointedCone) :
      T e = 0 ∨ T e = e := by
    obtain ⟨α, -, hα⟩ := PointedCone.mem_hull_singleton.mp (hface.mem_of_add_mem_left (hTK e heK)
      (h1TK e heK) (by rw [add_sub_cancel]; exact Submodule.subset_span (Set.mem_singleton e)))
    have hTT : T (T e) = T e := DFunLike.congr_fun hT e; rw [← hα, map_smul, ← hα, smul_smul] at hTT
    rcases mul_eq_zero.mp (show α * (α - 1) = 0 by linarith [(smul_eq_zero.mp
      (by rw [sub_smul, hTT, sub_self] : (α * α - α) • e = 0)).resolve_right he0]) with rfl | h1
    · exact .inl (by simpa using hα.symm)
    · exact .inr (by rw [sub_eq_zero.mp h1, one_smul] at hα; exact hα.symm)
  have hker : Submodule.span ℝ {e : E | e ∈ K ∧ e ≠ 0 ∧
      (PointedCone.hull ℝ ({e} : Set E)).IsFaceOf K.toPointedCone} ≤
      LinearMap.ker (Q - P).toLinearMap := Submodule.span_le.mpr fun e ⟨heK, he0, hface⟩ ↦
    sub_eq_zero.mpr <| by
      change Q e = P e; have hadj := (ContinuousLinearMap.adjoint_inner_right P e e).symm
      have hn : inner ℝ e e ≠ 0 := by
        rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr he0)
      rcases hextr P hP_idem hPK h1PK heK he0 hface with hPe | hPe <;>
        rcases hextr Q hQ_idem hQK h1QK heK he0 hface with hQe | hQe <;> rw [hPe, hQe] at hadj ⊢
      · exact (hn (by simpa using hadj.symm)).elim
      · exact (hn (by simpa using hadj)).elim
  rw [span_extremeRays_eq_top hK.isRegular, top_le_iff] at hker
  ext x; exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.ker_eq_top.mp hker) x)
/-- On an irreducible self-dual cone, any idempotent cone-summand projection is `0` or `id`. -/
theorem eq_zero_or_eq_id_of_idempotent_cone_summand {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSelfDual)
    (hirr : K.IsIrreducibleCone) {P : E →L[ℝ] E} (hP_idem : P.comp P = P)
    (hPK : ∀ x ∈ K, P x ∈ K) (h1PK : ∀ x ∈ K, x - P x ∈ K) :
    P = 0 ∨ P = ContinuousLinearMap.id ℝ E := by
  have hP_sa := isSelfAdjoint_of_idempotent_cone_summand hK hP_idem hPK h1PK
  have hPP (x : E) : P (P x) = P x := DFunLike.congr_fun hP_idem x
  let U₁ := LinearMap.range P.toLinearMap; let U₂ := LinearMap.ker P.toLinearMap
  have hmem₁ (x : E) : P x ∈ U₁ := ⟨x, rfl⟩
  have hmem₂ (x : E) : x - P x ∈ U₂ := by change P (x - P x) = 0; rw [map_sub, hPP, sub_self]
  have horth (u₁ : U₁) (u₂ : U₂) : inner ℝ u₁.val u₂.val = 0 := by
    obtain ⟨x, hx⟩ := u₁.property; rw [← hx, show P.toLinearMap x = P x from rfl,
      ← ContinuousLinearMap.adjoint_inner_right, hP_sa,
      show P u₂.val = 0 from u₂.property, inner_zero_right]
  have hP_u₁ (u₁ : U₁) : P u₁.val = u₁.val := by
    obtain ⟨x, hx⟩ := u₁.property; rw [← hx]; exact hPP x
  let K₁ := K.comap U₁.subtypeL; let K₂ := K.comap U₂.subtypeL
  let iso : ConeIso K (K₁.prodLp K₂) := ConeIso.ofNormSq
    (fun x ↦ WithLp.toLp 2 (⟨P x, hmem₁ x⟩, ⟨x - P x, hmem₂ x⟩)) (fun z ↦ z.fst.val + z.snd.val)
    (fun x ↦ add_sub_cancel (P x) x)
    (fun z ↦ have hz2 : P z.snd.val = 0 := z.snd.property
      (WithLp.equiv 2 _).injective <| Prod.ext
        (Subtype.ext <| by change P (_ + _) = _; simp [map_add, hP_u₁, hz2])
        (Subtype.ext <| by change (_ + _) - P (_ + _) = _; simp [map_add, hP_u₁, hz2]))
    (fun x y ↦ (WithLp.equiv 2 _).injective <| Prod.ext (Subtype.ext (map_add P x y))
      (Subtype.ext <| by change (x + y) - P (x + y) = (x - P x) + (y - P y); rw [map_add]; abel))
    (fun c x ↦ (WithLp.equiv 2 _).injective <| Prod.ext (Subtype.ext (map_smul P c x))
      (Subtype.ext <| by change c • x - P (c • x) = c • (x - P x); rw [map_smul, smul_sub]))
    (fun x ↦ by rw [WithLp.prod_norm_sq_eq_of_L2]; have hp := norm_add_sq_real (P x) (x - P x)
                rw [add_sub_cancel, horth ⟨P x, hmem₁ x⟩ ⟨x - P x, hmem₂ x⟩, mul_zero,
                  add_zero] at hp; exact hp.symm)
    (fun x ↦ ⟨fun ⟨h₁, h₂⟩ ↦ add_sub_cancel (P x) x ▸ K.add_mem h₁ h₂,
      fun hx ↦ ⟨hPK x hx, h1PK x hx⟩⟩)
  by_contra! hne
  obtain ⟨x₁, hx₁⟩ : ∃ x, P x ≠ 0 := by by_contra! h0; exact hne.1 (ContinuousLinearMap.ext h0)
  obtain ⟨x₂, hx₂⟩ : ∃ x, x - P x ≠ 0 := by
    by_contra! hid; exact hne.2 (ContinuousLinearMap.ext fun x ↦ (sub_eq_zero.mp (hid x)).symm)
  exact hirr.2 ⟨U₁, U₂, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨⟨⟨P x₁, hmem₁ x₁⟩, 0, fun h ↦ hx₁ (congrArg Subtype.val h)⟩⟩,
    ⟨⟨⟨x₂ - P x₂, hmem₂ x₂⟩, 0, fun h ↦ hx₂ (congrArg Subtype.val h)⟩⟩, K₁, K₂, ⟨iso⟩⟩
variable {ι κ : Type*} [Finite ι] [Finite κ] {V : ι → Type*} {W : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)] [∀ j, FiniteDimensional ℝ (W j)]
private lemma existsUnique_target_of_coneCle_piLp [DecidableEq ι] {C : ∀ i, ProperCone ℝ (V i)}
    {D : ∀ j, ProperCone ℝ (W j)} (hCsd : ∀ i, (C i).IsSelfDual)
    (hCirr : ∀ i, (C i).IsIrreducibleCone) (Ψ : PiLp 2 V ≃L[ℝ] PiLp 2 W)
    (hΨ : ∀ x, Ψ x ∈ piLp D ↔ x ∈ piLp C) (i : ι) :
    ∃! j : κ, ∃ v : V i, Ψ (PiLp.single 2 i v) j ≠ 0 := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  have hdichot (j₀ : κ) : (∀ v : V i, Ψ (PiLp.single 2 i v) j₀ = 0) ∨
      (∀ (v : V i) (j : κ), j ≠ j₀ → Ψ (PiLp.single 2 i v) j = 0) := by
    let projJ := (piLpSingleCLM (V := W) j₀).comp (PiLp.proj (p := 2) (𝕜 := ℝ) W j₀)
    let Q := Ψ.symm.toContinuousLinearMap.comp (projJ.comp Ψ.toContinuousLinearMap)
    have hprojJ (w : PiLp 2 W) : projJ (projJ w) = projJ w := by ext k; simp [projJ, piLpSingleCLM]
    have hQ_idem (x : PiLp 2 V) : Q (Q x) = Q x := by
      change Ψ.symm (projJ (Ψ (Ψ.symm (projJ (Ψ x))))) = Ψ.symm (projJ (Ψ x))
      rw [Ψ.apply_symm_apply, hprojJ]
    have hQC (x : PiLp 2 V) (hx : x ∈ piLp C) : Q x ∈ piLp C ∧ x - Q x ∈ piLp C := by
      have hw := (hΨ x).mpr hx; have h1 : projJ (Ψ x) ∈ piLp D := fun k ↦ (eq_or_ne k j₀).elim
        (fun h ↦ by subst h; simpa [projJ, piLpSingleCLM] using hw k)
        (fun hne ↦ by simp [projJ, piLpSingleCLM, hne])
      have h2 : Ψ x - projJ (Ψ x) ∈ piLp D := fun k ↦ (eq_or_ne k j₀).elim
        (fun h ↦ by subst h; simp [projJ, piLpSingleCLM])
        (fun hne ↦ by simpa [projJ, piLpSingleCLM, hne] using hw k)
      have hsub : x - Q x = Ψ.symm (Ψ x - projJ (Ψ x)) := by rw [map_sub, Ψ.symm_apply_apply]; rfl
      exact ⟨(hΨ _).mp (by simpa [Q] using h1), hsub ▸ (hΨ _).mp (by simpa using h2)⟩
    have hsC (w : V i) (hw : w ∈ C i) : PiLp.single 2 i w ∈ piLp C := fun k ↦ by
      rcases eq_or_ne k i with rfl | hne <;> simp [*]
    have hQ_off (v : V i) (i' : ι) (hi' : i' ≠ i) : Q (PiLp.single 2 i v) i' = 0 := by
      let Lmap := (PiLp.proj (p := 2) (𝕜 := ℝ) V i').toLinearMap.comp
        (Q.toLinearMap.comp (piLpSingleCLM (V := V) i).toLinearMap)
      have hker : Submodule.span ℝ (C i : Set (V i)) ≤ LinearMap.ker Lmap :=
        Submodule.span_le.mpr fun w hw ↦ by
          obtain ⟨h₁, h₂⟩ := hQC (PiLp.single 2 i w) (hsC w hw)
          change (Q (PiLp.single 2 i w)).ofLp i' = 0
          exact (hCsd i').isSalient (h₁ i') (by simpa [hi'] using h₂ i')
      rw [(hCsd i).isSolid.span_eq_top, top_le_iff] at hker
      exact LinearMap.congr_fun (LinearMap.ker_eq_top.mp hker) v
    let P := (PiLp.proj (p := 2) (𝕜 := ℝ) V i).comp (Q.comp (piLpSingleCLM (V := V) i))
    have hQ_eq (v : V i) : Q (PiLp.single 2 i v) = PiLp.single 2 i (P v) := by
      ext k; rcases eq_or_ne k i with rfl | hne; · simp [P, piLpSingleCLM]
      · simp [hne, hQ_off v k hne]
    have hP_idem : P.comp P = P := by
      ext v; have hQQ := congrArg (fun z : PiLp 2 V ↦ z i) (hQ_idem (PiLp.single 2 i v))
      rw [hQ_eq v, hQ_eq (P v)] at hQQ; simpa using hQQ
    rcases eq_zero_or_eq_id_of_idempotent_cone_summand (hCsd i) (hCirr i) hP_idem
      (fun v hv ↦ by simpa [P, piLpSingleCLM] using (hQC _ (hsC v hv)).1 i)
      (fun v hv ↦ by simpa [P, piLpSingleCLM] using (hQC _ (hsC v hv)).2 i) with hP0 | hPid
    · left; intro v; simpa [projJ, piLpSingleCLM] using congrArg (fun w : PiLp 2 W ↦ w j₀)
        (by simpa [Q] using congrArg Ψ (by simp [hQ_eq v, hP0] : Q (PiLp.single 2 i v) = 0) :
          projJ (Ψ (PiLp.single 2 i v)) = 0)
    · right; intro v j hj; simpa [projJ, piLpSingleCLM, hj] using (congrArg (fun w : PiLp 2 W ↦ w j)
        (by simpa [Q] using congrArg Ψ (by simp [hQ_eq v, hPid] : Q (PiLp.single 2 i v) = _) :
          projJ (Ψ (PiLp.single 2 i v)) = Ψ (PiLp.single 2 i v))).symm
  have _ : Nontrivial (V i) := (hCirr i).nontrivial; obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V i)
  have hne0 : Ψ (PiLp.single 2 i v₀) ≠ 0 := fun h0 ↦
    (by simpa using hv₀ : PiLp.single 2 i v₀ ≠ 0) (Ψ.injective (by simpa using h0))
  obtain ⟨j₀, hj₀⟩ : ∃ j, Ψ (PiLp.single 2 i v₀) j ≠ 0 := by contrapose! hne0; ext j; exact hne0 j
  exact ⟨j₀, ⟨v₀, hj₀⟩, fun j₁ ⟨v₁, hv₁⟩ ↦ by_contra fun hj₁ ↦
    (hdichot j₀).elim (fun h0 ↦ hj₀ (h0 v₀)) (fun hall ↦ hv₁ (hall v₁ j₁ hj₁))⟩
/-- Cone equivalences between `piLp` products of irreducible self-dual cones permute factors. -/
theorem exists_equiv_of_coneCle_piLp {C : ∀ i, ProperCone ℝ (V i)} {D : ∀ j, ProperCone ℝ (W j)}
    (hC_sd : ∀ i, (C i).IsSelfDual) (hC_irr : ∀ i, (C i).IsIrreducibleCone)
    (hD_sd : ∀ j, (D j).IsSelfDual) (hD_irr : ∀ j, (D j).IsIrreducibleCone)
    (Φ : PiLp 2 V ≃L[ℝ] PiLp 2 W) (hΦ : ∀ x, Φ x ∈ piLp D ↔ x ∈ piLp C) :
    ∃ (σ : ι ≃ κ) (ϕ : ∀ i, V i ≃L[ℝ] W (σ i)),
      (∀ i v, ϕ i v ∈ D (σ i) ↔ v ∈ C i) ∧ ∀ x i, Φ x (σ i) = ϕ i (x i) := by
  classical
  let _ := Fintype.ofFinite ι; let _ := Fintype.ofFinite κ
  have hΨ (w) : Φ.symm w ∈ piLp C ↔ w ∈ piLp D := by conv_rhs => rw [← Φ.apply_symm_apply w, hΦ]
  choose σfun hσ_ex hσ_uniq using existsUnique_target_of_coneCle_piLp hC_sd hC_irr Φ hΦ
  choose τfun hτ_ex hτ_uniq using existsUnique_target_of_coneCle_piLp hD_sd hD_irr Φ.symm hΨ
  have hσ_zero (i : ι) (v : V i) (j : κ) (hj : j ≠ σfun i) : Φ (PiLp.single 2 i v) j = 0 :=
    by_contra fun hne ↦ hj (hσ_uniq i j ⟨v, hne⟩)
  have hτ_zero (j : κ) (w : W j) (i : ι) (hi : i ≠ τfun j) : Φ.symm (PiLp.single 2 j w) i = 0 :=
    by_contra fun hne ↦ hi (hτ_uniq j i ⟨w, hne⟩)
  have hσ_eq (i : ι) (v : V i) :
      Φ (PiLp.single 2 i v) = PiLp.single 2 (σfun i) (Φ (PiLp.single 2 i v) (σfun i)) := by
    ext j; rcases eq_or_ne j (σfun i) with rfl | hne; · simp
    · simp [hne, hσ_zero i v j hne]
  have hτ_eq (j : κ) (w : W j) : Φ.symm (PiLp.single 2 j w) =
      PiLp.single 2 (τfun j) (Φ.symm (PiLp.single 2 j w) (τfun j)) := by
    ext i; rcases eq_or_ne i (τfun j) with rfl | hne; · simp
    · simp [hne, hτ_zero j w i hne]
  have hleft_σ (i : ι) : τfun (σfun i) = i := by
    obtain ⟨v₀, hv₀⟩ := hσ_ex i; by_contra hne
    have h1 := hτ_zero (σfun i) (Φ (PiLp.single 2 i v₀) (σfun i)) i (Ne.symm hne)
    rw [← hσ_eq i v₀, Φ.symm_apply_apply, PiLp.single_eq_same] at h1
    exact hv₀ (by change (Φ (piLpSingleCLM i v₀)).ofLp _ = 0; rw [h1, map_zero, map_zero]; rfl)
  have hright_σ (j : κ) : σfun (τfun j) = j := by
    obtain ⟨w₀, hw₀⟩ := hτ_ex j; by_contra hne
    have h1 := hσ_zero (τfun j) (Φ.symm (PiLp.single 2 j w₀) (τfun j)) j (Ne.symm hne)
    rw [← hτ_eq j w₀, Φ.apply_symm_apply, PiLp.single_eq_same] at h1
    exact hw₀ (by change (Φ.symm (piLpSingleCLM j w₀)).ofLp _ = 0; rw [h1, map_zero, map_zero]; rfl)
  let σ : ι ≃ κ := ⟨σfun, τfun, hleft_σ, hright_σ⟩
  let ϕ : ∀ i, V i ≃L[ℝ] W (σ i) := fun i ↦ LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v ↦ Φ (PiLp.single 2 i v) (σ i)
      invFun := fun w ↦ Φ.symm (PiLp.single 2 (σ i) w) i
      map_add' := fun _ _ ↦ by simp [PiLp.single_add]
      map_smul' := fun c v ↦ by
        change (Φ (piLpSingleCLM i (c • v))).ofLp (σ i) = c • Φ (PiLp.single 2 i v) (σ i)
        rw [map_smul, map_smul]; rfl
      left_inv := fun v ↦ by
        simpa [σ] using (congrArg (fun x : PiLp 2 V ↦ x i) (congrArg Φ.symm (hσ_eq i v))).symm
      right_inv := fun w ↦ by
        have hτ := hτ_eq (σ i) w; generalize hts : τfun (σ i) = i' at hτ
        cases hts.symm.trans (hleft_σ i)
        simpa [σ] using (congrArg (fun y : PiLp 2 W ↦ y (σ i)) (congrArg Φ hτ)).symm }
  refine ⟨σ, ϕ, fun i v ↦ ?_, fun x i ↦ ?_⟩
  · have hmemD : ϕ i v ∈ D (σ i) ↔ PiLp.single 2 (σ i) (ϕ i v) ∈ piLp D :=
      ⟨fun hv j ↦ (eq_or_ne j (σ i)).elim (fun h ↦ by subst h; simpa using hv)
        (fun h ↦ by simp [h]), fun h ↦ by simpa using h (σ i)⟩
    have hmemC : PiLp.single 2 i v ∈ piLp C ↔ v ∈ C i := ⟨fun h ↦ by simpa using h i,
      fun hv k ↦ (eq_or_ne k i).elim (fun h ↦ by subst h; simpa using hv) (fun h ↦ by simp [h])⟩
    rw [hmemD, show PiLp.single 2 (σ i) (ϕ i v) = Φ (PiLp.single 2 i v) from (hσ_eq i v).symm,
      hΦ, hmemC]
  · have hx_sum : x = ∑ k : ι, PiLp.single 2 k (x k) := by
      ext k; change x k = PiLp.proj (p := 2) (𝕜 := ℝ) V k (∑ j : ι, PiLp.single 2 j (x j))
      rw [map_sum (PiLp.proj (p := 2) (𝕜 := ℝ) V k), Finset.sum_eq_single k
        (fun j _ hjk ↦ by simp [hjk.symm]) (by simp)]; simp
    conv_lhs => rw [hx_sum, map_sum]
    change PiLp.proj (p := 2) (𝕜 := ℝ) W (σ i) (∑ k : ι, Φ (PiLp.single 2 k (x k))) = ϕ i (x i)
    rw [map_sum (PiLp.proj (p := 2) (𝕜 := ℝ) W (σ i))]; exact Finset.sum_eq_single i
      (fun k _ hki ↦ hσ_zero k (x k) (σ i) (σ.injective.ne hki.symm)) (by simp)
/-- Cone automorphisms of `piLp C` for irreducible self-dual factors permute factors. -/
theorem exists_equiv_of_coneAut_piLp {C : ∀ i, ProperCone ℝ (V i)} (hC_sd : ∀ i, (C i).IsSelfDual)
    (hC_irr : ∀ i, (C i).IsIrreducibleCone) (g : ConeAut (piLp C)) :
    ∃ (σ : ι ≃ ι) (ϕ : ∀ i, V i ≃L[ℝ] V (σ i)),
      (∀ i v, ϕ i v ∈ C (σ i) ↔ v ∈ C i) ∧ ∀ x i, g x (σ i) = ϕ i (x i) :=
  exists_equiv_of_coneCle_piLp hC_sd hC_irr hC_sd hC_irr
    g.toContinuousLinearEquiv (fun _ ↦ g.map_mem_iff)
end FactorPermutation
section FactorPermutationIso
variable {ι κ : Type*} [Fintype ι] [Fintype κ] {V : ι → Type*} {W : κ → Type*}
  [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
  [∀ j, NormedAddCommGroup (W j)] [∀ j, InnerProductSpace ℝ (W j)] [∀ j, FiniteDimensional ℝ (W j)]
/-- **Uniqueness of orthogonal product decompositions into irreducible self-dual cones**. -/
theorem exists_equiv_coneIso_of_coneIso_piLp {C : ∀ i, ProperCone ℝ (V i)}
    {D : ∀ j, ProperCone ℝ (W j)} (hC_sd : ∀ i, (C i).IsSelfDual)
    (hC_irr : ∀ i, (C i).IsIrreducibleCone) (hD_sd : ∀ j, (D j).IsSelfDual)
    (hD_irr : ∀ j, (D j).IsIrreducibleCone) (Φ : ConeIso (piLp C) (piLp D)) :
    ∃ (σ : ι ≃ κ) (ϕ : ∀ i, ConeIso (C i) (D (σ i))), ∀ x i, Φ x (σ i) = ϕ i (x i) := by
  classical
  obtain ⟨σ, ϕ_cle, hmem, happly⟩ := exists_equiv_of_coneCle_piLp hC_sd hC_irr hD_sd hD_irr
    Φ.toLinearIsometryEquiv.toContinuousLinearEquiv (fun _ ↦ Φ.map_mem_iff)
  have hnorm (i : ι) (v : V i) : ‖ϕ_cle i v‖ = ‖v‖ := by
    have hsingle : Φ (PiLp.single 2 i v) = PiLp.single 2 (σ i) (ϕ_cle i v) := by
      ext j; obtain ⟨i', rfl⟩ := σ.surjective j
      rw [show (Φ (PiLp.single 2 i v)).ofLp (σ i') = ϕ_cle i' ((PiLp.single 2 i v).ofLp i') from
        happly (PiLp.single 2 i v) i']
      rcases eq_or_ne i' i with rfl | hne <;> simp [*, σ.injective.ne]
    have hsq := congrArg (· ^ 2) (Φ.norm_map (PiLp.single 2 i v))
    rw [hsingle, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
      Finset.sum_eq_single (σ i) (fun j _ hj ↦ by simp [hj]) (by simp),
      Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using hsq)
  exact ⟨σ, fun i ↦ ⟨⟨(ϕ_cle i).toLinearEquiv, hnorm i⟩, hmem i⟩, happly⟩
/-- Uniqueness of decomposition into irreducible symmetric cones up to permutation and `ConeIso`. -/
theorem coneIso_piLp_irreducible_unique {C : ∀ i, ProperCone ℝ (V i)} {D : ∀ j, ProperCone ℝ (W j)}
    (hC : ∀ i, (C i).IsIrreducibleSymmetricCone) (hD : ∀ j, (D j).IsIrreducibleSymmetricCone)
    (Φ : ConeIso (piLp C) (piLp D)) :
    ∃ (σ : ι ≃ κ) (ϕ : ∀ i, ConeIso (C i) (D (σ i))), ∀ x i, Φ x (σ i) = ϕ i (x i) :=
  exists_equiv_coneIso_of_coneIso_piLp
    (fun i ↦ (hC i).isSymmetricCone.isSelfDual) (fun i ↦ (hC i).isIrreducibleCone)
    (fun j ↦ (hD j).isSymmetricCone.isSelfDual) (fun j ↦ (hD j).isIrreducibleCone) Φ
end FactorPermutationIso
private def submoduleMapEquiv {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {W : Submodule ℝ F} (U : Submodule ℝ W) : U ≃ₗᵢ[ℝ] (U.map W.subtype) where
  toFun v := ⟨v.val.val, v.val, v.property, rfl⟩
  invFun w := ⟨⟨w.val, by obtain ⟨u, _, hu⟩ := w.property; exact hu ▸ u.property⟩, by
    obtain ⟨u, hu, heq⟩ := w.property
    exact (show (⟨w.val, heq ▸ u.property⟩ : W) = u from Subtype.ext heq.symm).symm ▸ hu⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl
  norm_map' _ := rfl
private noncomputable def coneIsoPiLpCongr {ι : Type*} [Fintype ι] {V W : ι → Type*}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)]
    {C : ∀ i, ProperCone ℝ (V i)} {D : ∀ i, ProperCone ℝ (W i)}
    (e : ∀ i, ConeIso (C i) (D i)) : ConeIso (piLp C) (piLp D) :=
  ConeIso.ofNormSq (fun x ↦ WithLp.toLp 2 fun i ↦ e i (x i))
    (fun y ↦ WithLp.toLp 2 fun i ↦ (e i).symm (y i))
    (fun x ↦ by ext i; exact (e i).symm_apply_apply (x.ofLp i))
    (fun y ↦ by ext i; exact (e i).apply_symm_apply (y.ofLp i))
    (fun x₁ x₂ ↦ by ext i; exact (e i).map_add (x₁.ofLp i) (x₂.ofLp i))
    (fun c x ↦ by ext i; exact (e i).map_smul c (x.ofLp i))
    (fun _ ↦ by rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
                exact Finset.sum_congr rfl fun i _ ↦ by dsimp; rw [(e i).norm_map])
    (fun _ ↦ forall_congr' fun i ↦ (e i).map_mem_iff)
/-- Finite-dimensional self-dual cones decompose into orthogonal irreducible self-dual cones. -/
theorem exists_coneIso_piLp_irreducible_of_isSelfDual {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSelfDual) :
    ∃ (r : ℕ) (V : Fin r → Submodule ℝ E) (C : ∀ i, ProperCone ℝ (V i)),
      (Pairwise fun i j ↦ V i ⟂ V j) ∧ (∀ i, (C i).IsSelfDual ∧ (C i).IsIrreducibleCone) ∧
      Nonempty (ConeIso K (piLp C)) := by
  suffices hrec : ∀ (n : ℕ) {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] (L : ProperCone ℝ F), Module.finrank ℝ F = n → L.IsSelfDual →
      ∃ (r : ℕ) (V : Fin r → Submodule ℝ F) (C : ∀ i, ProperCone ℝ (V i)),
        (Pairwise fun i j ↦ V i ⟂ V j) ∧ (∀ i, (C i).IsSelfDual ∧ (C i).IsIrreducibleCone) ∧
        Nonempty (ConeIso L (piLp C)) from hrec (Module.finrank ℝ E) K rfl hK
  intro n; induction n using Nat.strong_induction_on with | _ n ih =>
  intro F _ _ _ L hn hL; by_cases hnt : Nontrivial F
  · by_cases hirr : L.IsIrreducibleCone
    · let eTop : F ≃ₗᵢ[ℝ] (⊤ : Submodule ℝ F) :=
        { toFun := fun x ↦ ⟨x, trivial⟩, invFun := Subtype.val, left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          norm_map' := fun _ ↦ rfl }
      let C₀ := L.comap eTop.symm.toContinuousLinearEquiv.toContinuousLinearMap
      let iso₀ : ConeIso L C₀ := ⟨eTop, fun _ ↦ .rfl⟩
      exact ⟨1, fun _ ↦ ⊤, fun _ ↦ C₀, fun i j h ↦ (h (Subsingleton.elim i j)).elim,
        fun _ ↦ ⟨iso₀.isSelfDual_iff.mp hL, iso₀.isIrreducibleCone_iff.mp hirr⟩,
        ⟨ConeIso.ofNormSq (fun x ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ ⟨x, trivial⟩) (fun z ↦ (z 0).val)
          (fun _ ↦ rfl) (fun z ↦ by ext i; rw [Subsingleton.elim i 0]) (fun _ _ ↦ rfl)
          (fun _ _ ↦ rfl) (fun _ ↦ by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]; rfl)
          (fun _ ↦ ⟨fun h ↦ h 0, fun h _ ↦ h⟩)⟩⟩
    · rw [isIrreducibleCone_iff, not_and, Classical.not_not] at hirr
      obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨φ⟩⟩ := hirr hnt
      obtain ⟨W₁, W₂, _, _, L₁, L₂, horthW, ⟨ψ⟩⟩ := exists_submodule_prodLp_of_coneIso φ
      have hsum : Module.finrank ℝ F = Module.finrank ℝ W₁ + Module.finrank ℝ W₂ :=
        (ψ.toLinearIsometryEquiv.toLinearEquiv.trans
          (WithLp.linearEquiv 2 ℝ (W₁ × W₂))).finrank_eq.trans
          (Module.finrank_prod (R := ℝ) (M := W₁) (M' := W₂))
      have := Module.finrank_pos (R := ℝ) (M := W₁); have := Module.finrank_pos (R := ℝ) (M := W₂)
      obtain ⟨hL₁_sd, hL₂_sd⟩ := isSelfDual_prodLp_iff.mp (ψ.isSelfDual_iff.mp hL)
      obtain ⟨r₁, V₁, C₁, horth₁, hC₁, ⟨iso₁⟩⟩ := ih _ (by omega) L₁ rfl hL₁_sd
      obtain ⟨r₂, V₂, C₂, horth₂, hC₂, ⟨iso₂⟩⟩ := ih _ (by omega) L₂ rfl hL₂_sd
      let se₁ (i) := submoduleMapEquiv (V₁ i); let se₂ (j) := submoduleMapEquiv (V₂ j)
      let C₁' (i) := (C₁ i).comap (se₁ i).symm.toContinuousLinearEquiv.toContinuousLinearMap
      let C₂' (j) := (C₂ j).comap (se₂ j).symm.toContinuousLinearEquiv.toContinuousLinearMap
      let cIso₁ (i) : ConeIso (C₁ i) (C₁' i) := ⟨se₁ i, fun _ ↦ .rfl⟩
      let cIso₂ (j) : ConeIso (C₂ j) (C₂' j) := ⟨se₂ j, fun _ ↦ .rfl⟩
      let Vsum : Fin r₁ ⊕ Fin r₂ → Submodule ℝ F :=
        Sum.elim (fun i ↦ (V₁ i).map W₁.subtype) (fun j ↦ (V₂ j).map W₂.subtype)
      let Csum : ∀ s, ProperCone ℝ (Vsum s) := Sum.rec C₁' C₂'
      let e := (finSumFinEquiv (m := r₁) (n := r₂)).symm
      let prodToSum : ConeIso ((piLp C₁').prodLp (piLp C₂')) (piLp Csum) :=
        ConeIso.ofNormSq (fun z ↦ WithLp.toLp 2 fun | .inl i => z.fst i | .inr j => z.snd j)
          (fun w ↦ WithLp.toLp 2 (WithLp.toLp 2 fun i ↦ w (.inl i),
            WithLp.toLp 2 fun j ↦ w (.inr j)))
          (fun _ ↦ (WithLp.equiv 2 _).injective (Prod.ext (by ext; rfl) (by ext; rfl)))
          (fun _ ↦ by ext (_ | _) <;> rfl) (fun _ _ ↦ by ext (_ | _) <;> rfl)
          (fun _ _ ↦ by ext (_ | _) <;> rfl)
          (fun _ ↦ by rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type,
            WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl)
          (fun _ ↦ ⟨fun h ↦ ⟨fun i ↦ h (.inl i), fun j ↦ h (.inr j)⟩,
            fun ⟨h₁, h₂⟩ ↦ fun | .inl i => h₁ i | .inr j => h₂ j⟩)
      have hval {a b} (h : a = b) (x : Vsum a) : ((h ▸ x : Vsum b) : F) = (x : F) := by cases h; rfl
      let sumToFin : ConeIso (piLp Csum) (piLp fun k : Fin (r₁ + r₂) ↦ Csum (e k)) :=
        ConeIso.ofNormSq (fun w ↦ WithLp.toLp 2 fun k ↦ w (e k))
          (fun u ↦ WithLp.toLp 2 fun s ↦ (e.apply_symm_apply s) ▸ u (e.symm s))
          (fun w ↦ by ext s; dsimp; rw [hval, e.apply_symm_apply])
          (fun u ↦ by ext k; dsimp; rw [hval, e.symm_apply_apply]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
          (fun w ↦ by simp_rw [PiLp.norm_sq_eq_of_L2]; exact Equiv.sum_comp e fun s ↦ ‖w s‖ ^ 2)
          (fun w ↦ ⟨fun h s ↦ by
              have hk : w.ofLp (e (e.symm s)) ∈ Csum (e (e.symm s)) := h (e.symm s)
              have he := e.apply_symm_apply s; generalize e (e.symm s) = s' at he hk
              cases he; exact hk, fun h _ ↦ h _⟩)
      have hW := Submodule.isOrtho_iff_inner_eq.mp horthW
      have hWs := Submodule.isOrtho_iff_inner_eq.mp horthW.symm
      have horthSum : Pairwise fun s₁ s₂ ↦ Vsum s₁ ⟂ Vsum s₂ := by
        intro s₁ s₂ hne; rw [Submodule.isOrtho_iff_inner_eq]; match s₁, s₂ with
        | .inl _, .inl _ => rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩; exact
            Submodule.isOrtho_iff_inner_eq.mp (horth₁ (ne_of_apply_ne Sum.inl hne)) u₁ hu₁ u₂ hu₂
        | .inl _, .inr _ => rintro _ ⟨⟨u₁, h₁⟩, _, rfl⟩ _ ⟨⟨u₂, h₂⟩, _, rfl⟩; exact hW u₁ h₁ u₂ h₂
        | .inr _, .inl _ => rintro _ ⟨⟨u₁, h₁⟩, _, rfl⟩ _ ⟨⟨u₂, h₂⟩, _, rfl⟩; exact hWs u₁ h₁ u₂ h₂
        | .inr _, .inr _ => rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩; exact
            Submodule.isOrtho_iff_inner_eq.mp (horth₂ (ne_of_apply_ne Sum.inr hne)) u₁ hu₁ u₂ hu₂
      have hCsum : ∀ s, (Csum s).IsSelfDual ∧ (Csum s).IsIrreducibleCone
        | .inl i => ⟨(cIso₁ i).isSelfDual_iff.mp (hC₁ i).1,
            (cIso₁ i).isIrreducibleCone_iff.mp (hC₁ i).2⟩
        | .inr j => ⟨(cIso₂ j).isSelfDual_iff.mp (hC₂ j).1,
            (cIso₂ j).isIrreducibleCone_iff.mp (hC₂ j).2⟩
      exact ⟨r₁ + r₂, fun k ↦ Vsum (e k), fun k ↦ Csum (e k),
        fun _ _ hne ↦ horthSum (e.injective.ne hne), fun k ↦ hCsum (e k),
        ⟨(ψ.trans (coneIsoProdCongr (iso₁.trans (coneIsoPiLpCongr cIso₁))
          (iso₂.trans (coneIsoPiLpCongr cIso₂)))).trans (prodToSum.trans sumToFin)⟩⟩
  · have _ : Subsingleton F := not_nontrivial_iff_subsingleton.mp hnt
    let C : ∀ i : Fin 0, ProperCone ℝ (Fin.elim0 i : Submodule ℝ F) := fun i ↦ i.elim0
    exact ⟨0, Fin.elim0, C, fun i ↦ i.elim0, fun i ↦ i.elim0,
      ⟨ConeIso.ofNormSq (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ Subsingleton.elim _ _)
        (fun _ ↦ by ext i; exact i.elim0) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun x ↦ by rw [Subsingleton.elim x 0]; simp) (fun x ↦ by
          rw [Subsingleton.elim x 0]; exact ⟨fun _ ↦ L.zero_mem, fun _ ↦ (piLp C).zero_mem⟩)⟩⟩
private lemma isHomogeneous_of_isHomogeneous_piLp_irreducible {ι : Type*} [Finite ι]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] {C : ∀ i, ProperCone ℝ (V i)}
    (hC_sd : ∀ i, (C i).IsSelfDual) (hC_irr : ∀ i, (C i).IsIrreducibleCone)
    (hhom : (piLp C).IsHomogeneous) (i₀ : ι) : (C i₀).IsHomogeneous := by
  classical
  let _ := Fintype.ofFinite ι; intro x₀ y₀ hx₀ hy₀
  let Rel (i : ι) : Prop := ∃ ψ : V i₀ ≃L[ℝ] V i, ∀ v, ψ v ∈ C i ↔ v ∈ C i₀
  let pick (i : ι) (h : Rel i) : V i₀ ≃L[ℝ] V i := h.choose
  have hp_mem (i : ι) (h : Rel i) (v : V i₀) : pick i h v ∈ C i ↔ v ∈ C i₀ := h.choose_spec v
  have hp_int (i : ι) (h : Rel i) : pick i h x₀ ∈ interior (C i : Set (V i)) := by
    let he := (pick i h).toHomeomorph
    have hp : he ⁻¹' (C i : Set (V i)) = C i₀ := Set.ext (hp_mem i h)
    change x₀ ∈ he ⁻¹' interior (C i : Set (V i)); rwa [he.preimage_interior, hp]
  let X : PiLp 2 V :=
    WithLp.toLp 2 fun i ↦ if h : Rel i then pick i h x₀ else ((hC_sd i).isSolid).some
  let Y : PiLp 2 V := WithLp.toLp 2 (Function.update X.ofLp i₀ y₀)
  have hX : X ∈ interior (piLp C : Set (PiLp 2 V)) := mem_interior_piLp_iff.mpr fun i ↦ by
    change (if h : Rel i then _ else _) ∈ _; split_ifs with h
    exacts [hp_int i h, ((hC_sd i).isSolid).some_mem]
  have hY : Y ∈ interior (piLp C : Set (PiLp 2 V)) := mem_interior_piLp_iff.mpr fun i ↦ by
    rcases eq_or_ne i i₀ with rfl | hi; · simpa [Y] using hy₀
    · simpa [Y, hi] using mem_interior_piLp_iff.mp hX i
  obtain ⟨g, hgXY⟩ := hhom hX hY
  obtain ⟨σ, ϕ, hϕ_mem, hϕ_apply⟩ := exists_equiv_of_coneAut_piLp hC_sd hC_irr g⁻¹
  have hRel : Rel (σ i₀) := ⟨ϕ i₀, hϕ_mem i₀⟩; have hXσ : X (σ i₀) = pick (σ i₀) hRel x₀ := by
    change (if h : Rel (σ i₀) then pick (σ i₀) h x₀ else _) = _; split_ifs; rfl
  have hgx : pick (σ i₀) hRel x₀ = ϕ i₀ y₀ := by
    have h1 := hϕ_apply Y i₀; rw [show g⁻¹ Y = X by simp [← hgXY], hXσ] at h1; simpa [Y] using h1
  refine ⟨⟨(pick (σ i₀) hRel).trans (ϕ i₀).symm, fun v ↦ ?_⟩, ?_⟩
  · change (ϕ i₀).symm (pick (σ i₀) hRel v) ∈ C i₀ ↔ v ∈ C i₀
    rw [← hϕ_mem i₀, ContinuousLinearEquiv.apply_symm_apply, hp_mem (σ i₀) hRel v]
  · change (ϕ i₀).symm (pick (σ i₀) hRel x₀) = y₀; rw [hgx, ContinuousLinearEquiv.symm_apply_apply]
/-- For finite-dimensional self-dual cones, `(piLp C).IsHomogeneous ↔ ∀ i, (C i).IsHomogeneous`. -/
theorem isHomogeneous_piLp_iff {ι : Type*} [Finite ι] {V : ι → Type u}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] {C : ∀ i, ProperCone ℝ (V i)}
    (hC : ∀ i, (C i).IsSelfDual) : (piLp C).IsHomogeneous ↔ ∀ i, (C i).IsHomogeneous := by
  let _ := Fintype.ofFinite ι; refine ⟨fun hhom i₀ ↦ ?_, isHomogeneous_piLp_of_forall⟩
  choose r U D _ hD hiso using fun i ↦ exists_coneIso_piLp_irreducible_of_isSelfDual (hC i)
  let iso_i (i : ι) : ConeIso (C i) (piLp (D i)) := (hiso i).some
  let flatIso : ConeIso (piLp C) (piLp fun p : Σ i, Fin (r i) ↦ D p.fst p.snd) :=
    ConeIso.ofNormSq (fun x ↦ WithLp.toLp 2 fun p ↦ iso_i p.fst (x p.fst) p.snd)
      (fun z ↦ WithLp.toLp 2 fun i ↦ (iso_i i).symm (WithLp.toLp 2 fun a ↦ z ⟨i, a⟩))
      (fun x ↦ by ext i; exact (iso_i i).symm_apply_apply (x i))
      (fun z ↦ by ext ⟨i, a⟩; exact congrArg (fun w : PiLp 2 (fun b ↦ U i b) ↦ (w a).val)
                    ((iso_i i).apply_symm_apply (WithLp.toLp 2 fun b ↦ z ⟨i, b⟩)))
      (fun x₁ x₂ ↦ by ext ⟨i, a⟩; exact congrArg (fun w : PiLp 2 (fun b ↦ U i b) ↦ (w a).val)
                        ((iso_i i).map_add (x₁ i) (x₂ i)))
      (fun c x ↦ by ext ⟨i, a⟩; exact congrArg (fun w : PiLp 2 (fun b ↦ U i b) ↦ (w a).val)
                      ((iso_i i).map_smul c (x i)))
      (fun x ↦ by
        rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma, PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun i _ ↦ (PiLp.norm_sq_eq_of_L2 (β := fun b ↦ U i b)
          (iso_i i (x i))).symm.trans (congrArg (· ^ 2) ((iso_i i).norm_map (x i))))
      (fun _ ↦ by simp only [mem_piLp_iff, ← (iso_i _).map_mem_iff]
                  exact ⟨fun h i a ↦ h ⟨i, a⟩, fun h ⟨i, a⟩ ↦ h i a⟩)
  exact (iso_i i₀).isHomogeneous_iff.mpr (isHomogeneous_piLp_of_forall fun a ↦
    isHomogeneous_of_isHomogeneous_piLp_irreducible (fun p ↦ (hD p.fst p.snd).1)
      (fun p ↦ (hD p.fst p.snd).2) (flatIso.isHomogeneous_iff.mp hhom) ⟨i₀, a⟩)
/-- A finite `piLp` product of finite-dimensional proper cones is symmetric iff each factor is. -/
theorem isSymmetricCone_piLp_iff {ι : Type*} [Fintype ι] {V : ι → Type u}
    [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)] {C : ∀ i, ProperCone ℝ (V i)} :
    (piLp C).IsSymmetricCone ↔ ∀ i, (C i).IsSymmetricCone := by
  simp only [isSymmetricCone_iff_isSelfDual_and_isHomogeneous, isSelfDual_piLp_iff, forall_and]
  exact ⟨fun ⟨hsd, hhom⟩ ↦ ⟨hsd, (isHomogeneous_piLp_iff hsd).mp hhom⟩,
    fun ⟨hsd, hhom⟩ ↦ ⟨hsd, isHomogeneous_piLp_of_forall hhom⟩⟩
/-- Finite-dimensional symmetric cones decompose into orthogonal irreducible symmetric cones. -/
theorem exists_coneIso_piLp_irreducible {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {K : ProperCone ℝ E} (hK : K.IsSymmetricCone) :
    ∃ (r : ℕ) (V : Fin r → Submodule ℝ E) (C : ∀ i, ProperCone ℝ (V i)),
      (Pairwise fun i j ↦ V i ⟂ V j) ∧ (∀ i, (C i).IsIrreducibleSymmetricCone) ∧
      Nonempty (ConeIso K (piLp C)) := by
  obtain ⟨r, V, C, horth, hC, ⟨iso⟩⟩ := exists_coneIso_piLp_irreducible_of_isSelfDual hK.isSelfDual
  exact ⟨r, V, C, horth,
    fun i ↦ ⟨(isSymmetricCone_piLp_iff.mp (iso.isSymmetricCone_iff.mp hK)) i, (hC i).2⟩, ⟨iso⟩⟩
private noncomputable def smulCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : c ≠ 0) : E ≃L[ℝ] E :=
  .ofContinuousLinearMap (c • .id ℝ E) (c⁻¹ • .id ℝ E)
    (by ext x; exact smul_inv_smul₀ hc x) (by ext x; exact inv_smul_smul₀ hc x)
/-- `ProperCone.nonnegOrthant n` is homogeneous via positive diagonal scaling. -/
theorem isHomogeneous_nonnegOrthant (n : Type*) [Finite n] : (nonnegOrthant n).IsHomogeneous := by
  let _ := Fintype.ofFinite n
  refine isHomogeneous_of_forall_mem_interior (e := WithLp.toLp 2 fun _ : n ↦ (1 : ℝ)) fun y hy ↦ ?_
  have hy_pos : ∀ i, 0 < y.ofLp i := mem_interior_nonnegOrthant_iff.mp hy
  let f := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).trans
    ((ContinuousLinearEquiv.piCongrRight fun i ↦ smulCLE (E := ℝ) (hy_pos i).ne').trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : n ↦ ℝ)).symm)
  exact ⟨⟨f, fun _ ↦ forall_congr' fun i ↦ mul_nonneg_iff_of_pos_left (hy_pos i)⟩,
    by ext i; exact mul_one (y.ofLp i)⟩
/-- For every finite index type `n`, `ProperCone.nonnegOrthant n` is a symmetric cone. -/
theorem isSymmetricCone_nonnegOrthant (n : Type*) [Fintype n] : (nonnegOrthant n).IsSymmetricCone :=
  isSymmetricCone_iff_isSelfDual_and_isHomogeneous.mpr
    ⟨isSelfDual_nonnegOrthant n, isHomogeneous_nonnegOrthant n⟩
/-- The half-line `nonnegOrthant n` (`[Unique n]`) is an irreducible symmetric cone. -/
theorem isIrreducibleSymmetricCone_nonnegOrthant_unique (n : Type*) [Unique n] :
    (nonnegOrthant n).IsIrreducibleSymmetricCone := ⟨isSymmetricCone_nonnegOrthant n,
  isIrreducibleCone_of_finrank_eq_one (by rw [finrank_euclideanSpace, Fintype.card_unique]) _⟩
/-- Isometric cone equivalence `nonnegOrthant n ≃ piLp (fun _ : n ↦ nonnegOrthant (Fin 1))`. -/
noncomputable def nonnegOrthantPiLpIso (n : Type*) [Fintype n] :
    ConeIso (nonnegOrthant n) (piLp fun _ : n ↦ nonnegOrthant (Fin 1)) :=
  ConeIso.ofNormSq (fun x ↦ WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ x.ofLp i)
    (fun z ↦ WithLp.toLp 2 fun i ↦ (z i).ofLp 0) (fun _ ↦ rfl)
    (fun z ↦ by ext i j; rw [Subsingleton.elim j 0]) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ by rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl
                  fun _ _ ↦ by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one])
    (fun _ ↦ ⟨fun h i ↦ h i 0, fun h i _ ↦ h i⟩)
/-- For `2 ≤ Fintype.card n`, `nonnegOrthant n` is reducible. -/
theorem not_isIrreducibleCone_nonnegOrthant_of_two_le_card (n : Type*) [Fintype n]
    (hcard : 2 ≤ Fintype.card n) : ¬ (nonnegOrthant n).IsIrreducibleCone := by
  classical
  obtain ⟨i₀, i₁, hne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card n); intro hirr
  let P : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    (piLpSingleCLM (V := fun _ : n ↦ ℝ) i₀).comp (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ ↦ ℝ) i₀)
  rcases eq_zero_or_eq_id_of_idempotent_cone_summand (isSelfDual_nonnegOrthant n) hirr (P := P)
    (by ext x j; simp [P, piLpSingleCLM])
    (fun x hx j ↦ (eq_or_ne j i₀).elim (fun h ↦ by subst h; simpa [P, piLpSingleCLM] using hx j)
      (fun hj ↦ by simp [P, piLpSingleCLM, hj]))
    (fun x hx j ↦ (eq_or_ne j i₀).elim (fun h ↦ by subst h; simp [P, piLpSingleCLM])
      (fun hj ↦ by simpa [P, piLpSingleCLM, hj] using hx j)) with h0 | hid
  · simpa [P, piLpSingleCLM] using congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i₀)
      (DFunLike.congr_fun h0 (PiLp.single 2 i₀ (1 : ℝ)))
  · simpa [P, piLpSingleCLM, hne.symm] using congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i₁)
      (DFunLike.congr_fun hid (PiLp.single 2 i₁ (1 : ℝ)))
private noncomputable def lorentzBoostAux {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u : E) (a b s : ℝ) : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  let fstL := WithLp.fstL 2 ℝ ℝ E; let sndL := WithLp.sndL 2 ℝ ℝ E
  let iuL := (innerSL ℝ u).comp sndL
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap.comp
    ((a • fstL + b • iuL).prod ((b • fstL + (a - s) • iuL).smulRight u + s • sndL))
/-- The Lorentz / second-order cone `secondOrderCone E` is homogeneous via hyperbolic boosts. -/
theorem isHomogeneous_secondOrderCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (secondOrderCone E).IsHomogeneous := by
  refine isHomogeneous_of_forall_mem_interior (e := WithLp.toLp 2 ((1 : ℝ), (0 : E))) fun z hz ↦ ?_
  have hlt := mem_interior_secondOrderCone_iff.mp hz; have ht := (norm_nonneg z.snd).trans_lt hlt
  rcases eq_or_ne z.snd 0 with hz0 | hzne
  · exact ⟨⟨smulCLE ht.ne', fun w ↦ by
        change ‖z.fst • w.snd‖ ≤ z.fst * w.fst ↔ ‖w.snd‖ ≤ w.fst
        rw [norm_smul, Real.norm_of_nonneg ht.le]; exact mul_le_mul_iff_right₀ ht⟩,
      (WithLp.equiv 2 _).injective <| Prod.ext (mul_one _)
        (by change z.fst • (0 : E) = z.snd; rw [smul_zero, hz0])⟩
  · set a : ℝ := z.fst; set b : ℝ := ‖z.snd‖; have hb_pos : 0 < b := norm_pos_iff.mpr hzne
    have hsq_pos : 0 < a ^ 2 - b ^ 2 := by nlinarith
    set s : ℝ := √(a ^ 2 - b ^ 2); have hs_pos : 0 < s := Real.sqrt_pos.mpr hsq_pos
    have hs_sq : s ^ 2 = a ^ 2 - b ^ 2 := Real.sq_sqrt hsq_pos.le
    obtain ⟨u, hu_def⟩ : ∃ u : E, u = b⁻¹ • z.snd := ⟨_, rfl⟩; have hu_norm : ‖u‖ = 1 := by
      rw [hu_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le)]
      exact inv_mul_cancel₀ hb_pos.ne'
    have hu_in : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
    let Lf := lorentzBoostAux u a b s; let Li := lorentzBoostAux u (a / s ^ 2) (-b / s ^ 2) s⁻¹
    have hfst (a' b' s' : ℝ) (w) :
        (lorentzBoostAux u a' b' s' w).fst = a' * w.fst + b' * inner ℝ u w.snd := rfl
    have hsnd (a' b' s' : ℝ) (w) : (lorentzBoostAux u a' b' s' w).snd =
        (b' * w.fst + (a' - s') * inner ℝ u w.snd) • u + s' • w.snd := rfl
    have hmem_of (a' b' s' : ℝ) (ha' : 0 < a') (hab' : |b'| < a')
        (hs' : s' ^ 2 = a' ^ 2 - b' ^ 2) {w : WithLp 2 (ℝ × E)} (hw : w ∈ secondOrderCone E) :
        lorentzBoostAux u a' b' s' w ∈ secondOrderCone E := by
      rw [mem_secondOrderCone_iff] at hw ⊢; have hcs : |inner ℝ u w.snd| ≤ w.fst :=
        (abs_real_inner_le_norm u w.snd).trans (by rw [hu_norm, one_mul]; exact hw)
      have hfst0 : 0 ≤ (lorentzBoostAux u a' b' s' w).fst := by
        rw [hfst]; have h1 := mul_le_mul hab'.le hcs (abs_nonneg _) ha'.le
        rw [← abs_mul] at h1; linarith [neg_le_of_abs_le h1]
      have hq : (lorentzBoostAux u a' b' s' w).fst ^ 2 - ‖(lorentzBoostAux u a' b' s' w).snd‖ ^ 2 =
          s' ^ 2 * (w.fst ^ 2 - ‖w.snd‖ ^ 2) := by
        rw [hfst, hsnd, norm_add_sq_real, norm_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
          sq_abs, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_left, inner_smul_right,
          RCLike.conj_to_real]; linear_combination (w.fst ^ 2 - inner ℝ u w.snd ^ 2) * hs'.symm
      have hq0 := hq ▸ mul_nonneg (sq_nonneg s') (by nlinarith [norm_nonneg w.snd])
      nlinarith [norm_nonneg (lorentzBoostAux u a' b' s' w).snd]
    have hcomp (a₁ b₁ s₁ a₂ b₂ s₂ : ℝ) (w : WithLp 2 (ℝ × E))
        (h1 : a₂ * a₁ + b₂ * b₁ = 1) (h2 : a₂ * b₁ + b₂ * a₁ = 0) (h5 : s₂ * s₁ = 1) :
        lorentzBoostAux u a₂ b₂ s₂ (lorentzBoostAux u a₁ b₁ s₁ w) = w := by
      have hiu : inner ℝ u (lorentzBoostAux u a₁ b₁ s₁ w).snd =
          b₁ * w.fst + a₁ * inner ℝ u w.snd := by
        rw [hsnd, inner_add_right, inner_smul_right, inner_smul_right, hu_in]; ring
      refine (WithLp.equiv 2 _).injective <| Prod.ext
        (by change (lorentzBoostAux u a₂ b₂ s₂ (lorentzBoostAux u a₁ b₁ s₁ w)).fst = w.fst
            rw [hfst, hfst, hiu]; linear_combination w.fst * h1 + inner ℝ u w.snd * h2)
        (by change (lorentzBoostAux u a₂ b₂ s₂ (lorentzBoostAux u a₁ b₁ s₁ w)).snd = w.snd
            rw [hsnd, hfst, hiu, hsnd, smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul, h5,
              one_smul, show b₂ * (a₁ * w.fst + b₁ * inner ℝ u w.snd) +
                (a₂ - s₂) * (b₁ * w.fst + a₁ * inner ℝ u w.snd) +
                s₂ * (b₁ * w.fst + (a₁ - s₁) * inner ℝ u w.snd) = 0 by
                  linear_combination w.fst * h2 + inner ℝ u w.snd * (h1 - h5), zero_smul, zero_add])
    have hli : Li ∘L Lf = .id ℝ _ := ContinuousLinearMap.ext fun w ↦
      hcomp a b s (a / s ^ 2) (-b / s ^ 2) s⁻¹ w (by field_simp [hs_pos.ne']; linarith)
        (by field_simp [hs_pos.ne']; ring) (inv_mul_cancel₀ hs_pos.ne')
    have hri : Lf ∘L Li = .id ℝ _ := ContinuousLinearMap.ext fun w ↦
      hcomp (a / s ^ 2) (-b / s ^ 2) s⁻¹ a b s w (by field_simp [hs_pos.ne']; linarith)
        (by field_simp [hs_pos.ne']; ring) (mul_inv_cancel₀ hs_pos.ne')
    let cle := ContinuousLinearEquiv.ofContinuousLinearMap Lf Li hri hli
    refine ⟨⟨cle, fun w ↦ ⟨fun hw ↦ ?_,
        hmem_of a b s ht (by rw [abs_of_pos hb_pos]; exact hlt) hs_sq⟩⟩,
      (WithLp.equiv 2 _).injective <| Prod.ext (by change (Lf _).fst = a; rw [hfst]; simp)
        (by change (Lf _).snd = z.snd; rw [hsnd]; simp [hu_def, smul_inv_smul₀ hb_pos.ne'])⟩
    have hback := hmem_of (a / s ^ 2) (-b / s ^ 2) s⁻¹ (by positivity)
      (by rw [abs_div, abs_neg, abs_of_pos hb_pos, abs_of_pos (sq_pos_of_pos hs_pos)]
          exact div_lt_div_of_pos_right hlt (sq_pos_of_pos hs_pos))
      (by field_simp [hs_pos.ne']; linarith) hw
    rwa [show Li (cle w) = (Li ∘L Lf) w from rfl, hli] at hback
/-- Over any real Hilbert space `E`, `secondOrderCone E` is a symmetric cone. -/
theorem isSymmetricCone_secondOrderCone {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : (secondOrderCone E).IsSymmetricCone :=
  ⟨isSalient_secondOrderCone, isSolid_secondOrderCone, isSelfDual_secondOrderCone,
    isHomogeneous_secondOrderCone⟩
/-- For `2 ≤ Module.finrank ℝ E`, `secondOrderCone E` is an irreducible symmetric cone. -/
theorem isIrreducibleSymmetricCone_secondOrderCone {E : Type u} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E) :
    (secondOrderCone E).IsIrreducibleSymmetricCone := by
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  refine ⟨isSymmetricCone_secondOrderCone, inferInstance,
    fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨φ⟩⟩ ↦ ?_⟩
  obtain ⟨z₁, z₂, hz₁K, hz₂K, hz₁0, hz₂0, horth12, hz₁f, hz₂f, hφz₁, hφz₂⟩ :=
    exists_extremeRay_pair_of_prodLp isRegular_secondOrderCone φ
  have ht₁ := fst_pos_of_mem_secondOrderCone hz₁K hz₁0
  have ht₂ := fst_pos_of_mem_secondOrderCone hz₂K hz₂0
  have hunit {y : WithLp 2 (ℝ × E)} (hyK : y ∈ secondOrderCone E) (hy0 : y ≠ 0)
      (hyf : (PointedCone.hull ℝ ({y} : Set _)).IsFaceOf (secondOrderCone E).toPointedCone)
      (ht : 0 < y.fst) : ‖y.fst⁻¹ • y.snd‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le),
      (isFaceOf_secondOrderCone_iff hyK hy0).mp hyf, inv_mul_cancel₀ ht.ne']
  let u₁ : E := z₁.fst⁻¹ • z₁.snd; let u₂ : E := z₂.fst⁻¹ • z₂.snd
  have hu₁ : ‖u₁‖ = 1 := hunit hz₁K hz₁0 hz₁f ht₁; have hu₂ : ‖u₂‖ = 1 := hunit hz₂K hz₂0 hz₂f ht₂
  have hinner_u : inner ℝ u₁ u₂ = -1 := by
    have h0 : z₁.fst * z₂.fst + inner ℝ z₁.snd z₂.snd = 0 := by
      rwa [WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] at horth12
    have hmul : inner ℝ u₁ u₂ = (z₁.fst * z₂.fst)⁻¹ * inner ℝ z₁.snd z₂.snd := by
      dsimp [u₁, u₂]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    rw [hmul, show inner ℝ z₁.snd z₂.snd = -(z₁.fst * z₂.fst) by linarith, mul_neg,
      inv_mul_cancel₀ (mul_ne_zero ht₁.ne' ht₂.ne')]
  have hu₂_eq : u₂ = -u₁ := eq_neg_of_add_eq_zero_right <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp <| by rw [norm_add_sq_real, hu₁, hu₂, hinner_u]; ring
  have hbot : (Submodule.span ℝ ({u₁} : Set E))ᗮ ≠ ⊥ := fun h0 ↦ by
    have h1 := finrank_span_singleton (K := ℝ) (v := u₁) (fun h ↦ by simp [h] at hu₁)
    rw [Submodule.orthogonal_eq_bot_iff.mp h0, finrank_top] at h1; omega
  obtain ⟨w₀, hw₀_orth, hw₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  let w : E := ‖w₀‖⁻¹ • w₀; have hw_n : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w₀)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)]
  have hwu₁ : inner ℝ w u₁ = 0 := by
    dsimp [w]; rw [inner_smul_left, RCLike.conj_to_real,
      (Submodule.mem_orthogonal' _ _).mp hw₀_orth u₁ (Submodule.subset_span rfl), mul_zero]
  let z := WithLp.toLp 2 ((1 : ℝ), w); have hzK : z ∈ secondOrderCone E := by simp [z, hw_n]
  have hz0 : z ≠ 0 := fun h0 ↦ one_ne_zero (congrArg (fun q : WithLp 2 (ℝ × E) ↦ q.fst) h0)
  have hbad {y : WithLp 2 (ℝ × E)} (u : E) (ht : 0 < y.fst) (hy : y.snd = y.fst • u)
      (hwu : inner ℝ w u = 0) (horth : inner ℝ z y = 0) : False := by
    have hpos : inner ℝ z y = y.fst := by
      rw [WithLp.prod_inner_apply]; change inner ℝ (1 : ℝ) y.fst + inner ℝ w y.snd = y.fst
      rw [RCLike.inner_apply, conj_trivial, mul_one, hy, inner_smul_right, hwu]; ring
    linarith
  rcases isFaceOf_prodLp_or (φ.map_mem_iff.mpr hzK) (φ.isFaceOf_hull_singleton_iff.mpr
      ((isFaceOf_secondOrderCone_iff hzK hz0).mpr (by simp [z, hw_n]))) with h0 | h0
  · exact hbad u₂ ht₂ (smul_inv_smul₀ ht₂.ne' z₂.snd).symm
      (by rw [hu₂_eq, inner_neg_right, hwu₁, neg_zero])
      (by rw [← φ.inner_map_map, WithLp.prod_inner_apply]; simp [h0, hφz₂])
  · exact hbad u₁ ht₁ (smul_inv_smul₀ ht₁.ne' z₁.snd).symm hwu₁
      (by rw [← φ.inner_map_map, WithLp.prod_inner_apply]; simp [h0, hφz₁])
/-- `ConeIso` between `secondOrderCone (EuclideanSpace ℝ (Fin 1))` and `ℝ₊ × ℝ₊`. -/
noncomputable def secondOrderConeFinOneIso : ConeIso (secondOrderCone (EuclideanSpace ℝ (Fin 1)))
    ((nonnegOrthant (Fin 1)).prodLp (nonnegOrthant (Fin 1))) := ConeIso.ofNormSq
    (fun z ↦ WithLp.toLp 2 (WithLp.toLp 2 fun _ : Fin 1 ↦ (z.fst + z.snd.ofLp 0) / √2,
      WithLp.toLp 2 fun _ : Fin 1 ↦ (z.fst - z.snd.ofLp 0) / √2))
    (fun w ↦ WithLp.toLp 2 ((w.fst.ofLp 0 + w.snd.ofLp 0) / √2,
      WithLp.toLp 2 fun _ : Fin 1 ↦ (w.fst.ofLp 0 - w.snd.ofLp 0) / √2))
    (fun z ↦ (WithLp.equiv 2 _).injective <| Prod.ext
      (by change ((z.fst + z.snd.ofLp 0) / √2 + (z.fst - z.snd.ofLp 0) / √2) / √2 = z.fst
          rw [← add_div, div_div, Real.mul_self_sqrt zero_le_two]; ring)
      (by ext i; rw [Subsingleton.elim i 0]
          change ((z.fst + z.snd.ofLp 0) / √2 - (z.fst - z.snd.ofLp 0) / √2) / √2 = z.snd.ofLp 0
          rw [← sub_div, div_div, Real.mul_self_sqrt zero_le_two]; ring))
    (fun w ↦ (WithLp.equiv 2 _).injective <| Prod.ext
      (by ext i; rw [Subsingleton.elim i 0]
          change ((w.fst.ofLp 0 + w.snd.ofLp 0) / √2 + (w.fst.ofLp 0 - w.snd.ofLp 0) / √2) / √2 =
            w.fst.ofLp 0; rw [← add_div, div_div, Real.mul_self_sqrt zero_le_two]; ring)
      (by ext i; rw [Subsingleton.elim i 0]
          change ((w.fst.ofLp 0 + w.snd.ofLp 0) / √2 - (w.fst.ofLp 0 - w.snd.ofLp 0) / √2) / √2 =
            w.snd.ofLp 0; rw [← sub_div, div_div, Real.mul_self_sqrt zero_le_two]; ring))
    (fun _ _ ↦ (WithLp.equiv 2 _).injective <| Prod.ext (by ext; simp; ring) (by ext; simp; ring))
    (fun _ _ ↦ (WithLp.equiv 2 _).injective <| Prod.ext (by ext; simp; ring) (by ext; simp; ring))
    (fun z ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      simp_rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      change |(z.fst + z.snd.ofLp 0) / √2| ^ 2 + |(z.fst - z.snd.ofLp 0) / √2| ^ 2 =
        |z.fst| ^ 2 + |z.snd.ofLp 0| ^ 2
      simp only [sq_abs, div_pow, Real.sq_sqrt zero_le_two]; ring)
    (fun z ↦ by
      have h2 : (0 : ℝ) < √2 := (by positivity); have hn : ‖z.snd‖ = |z.snd.ofLp 0| := by
        rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq (abs_nonneg _)]
      change ((∀ _ : Fin 1, 0 ≤ (z.fst + z.snd.ofLp 0) / √2) ∧
        (∀ _ : Fin 1, 0 ≤ (z.fst - z.snd.ofLp 0) / √2)) ↔ ‖z.snd‖ ≤ z.fst
      rw [hn, abs_le]; refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun ⟨h₁, h₂⟩ ↦
        ⟨fun _ ↦ div_nonneg (by linarith) h2.le, fun _ ↦ div_nonneg (by linarith) h2.le⟩⟩
      have hs := mul_nonneg (h₁ 0) h2.le; have hd := mul_nonneg (h₂ 0) h2.le
      rw [div_mul_cancel₀ _ h2.ne'] at hs hd; constructor <;> linarith)
/-- The two-dimensional Lorentz cone `secondOrderCone (EuclideanSpace ℝ (Fin 1))` is reducible. -/
theorem not_isIrreducibleCone_secondOrderCone_fin_one :
    ¬ (secondOrderCone (EuclideanSpace ℝ (Fin 1))).IsIrreducibleCone := fun hirr ↦
  hirr.2 ⟨EuclideanSpace ℝ (Fin 1), EuclideanSpace ℝ (Fin 1), _, _, _, _, inferInstance,
    inferInstance, nonnegOrthant (Fin 1), nonnegOrthant (Fin 1), ⟨secondOrderConeFinOneIso⟩⟩
section PsdSymmetric
open Matrix.SymmFrobenius
open scoped MatrixOrder
/-- Frobenius inner product of rank-one outer products equals the squared vector inner product. -/
@[grind =] theorem inner_outerSelf_outerSelf {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    inner ℝ (outerSelf u) (outerSelf v) = inner ℝ u v ^ 2 := by
  rw [inner_outerSelf_left, PiLp.inner_apply]; simp only [toMatrix_outerSelf_apply, dotProduct,
    Matrix.mulVec, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Nonzero extreme rays of `psdCone n` are generated precisely by `outerSelf u` (`u ≠ 0`). -/
theorem isFaceOf_psdCone_iff {n : Type*} [Fintype n] {X : Matrix.SymmFrobenius n} (hX0 : X ≠ 0) :
    (PointedCone.hull ℝ ({X} : Set (Matrix.SymmFrobenius n))).IsFaceOf (psdCone n).toPointedCone ↔
      ∃ u : EuclideanSpace ℝ n, u ≠ 0 ∧ X = outerSelf u := by
  classical
  refine ⟨fun hface ↦ ?_, fun ⟨u, hu0, hXu⟩ ↦ ?_⟩
  · have hX_psd : X ∈ psdCone n := hface.le (Submodule.subset_span (Set.mem_singleton X))
    let R := CFC.sqrt X.toMatrix; let col (k : n) : EuclideanSpace ℝ n := WithLp.toLp 2 (R · k)
    have hR_symm : R.IsSymm := Matrix.isHermitian_iff_isSymm.mp
      (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg X.toMatrix)).isHermitian
    have hsum_X : ∑ k : n, outerSelf (col k) = X := by
      ext i j; rw [map_sum, Matrix.sum_apply, ← CFC.sqrt_mul_sqrt_self X.toMatrix hX_psd.nonneg,
        Matrix.mul_apply]; exact Finset.sum_congr rfl fun k _ ↦
        congrArg (R i k * ·) (congrFun (congrFun hR_symm k) j)
    obtain ⟨k₀, hk₀⟩ : ∃ k : n, outerSelf (col k) ≠ 0 := by
      by_contra! hall; exact hX0 (by rw [← hsum_X]; exact Finset.sum_eq_zero fun k _ ↦ hall k)
    obtain ⟨r, hr, hrX⟩ := PointedCone.mem_hull_singleton.mp <| hface.mem_of_sum_mem
      (fun k ↦ outerSelf_mem_psdCone (col k))
      (hsum_X.symm ▸ Submodule.subset_span (Set.mem_singleton X)) k₀
    have hr_pos : 0 < r := lt_of_le_of_ne hr fun h0 ↦ hk₀ (by rw [← hrX, ← h0, zero_smul])
    exact ⟨(√r)⁻¹ • col k₀, fun h0 ↦ hk₀ (by simp [(smul_eq_zero.mp h0).resolve_left
        (inv_ne_zero (Real.sqrt_ne_zero'.mpr hr_pos))]),
      by rw [outerSelf_smul, inv_pow, Real.sq_sqrt hr, ← hrX, inv_smul_smul₀ hr_pos.ne']⟩
  · subst hXu; refine PointedCone.IsFaceOf.of_mem_of_add_mem_left (Submodule.span_le.mpr
      (Set.singleton_subset_iff.mpr (outerSelf_mem_psdCone u))) fun {A B} hA hB hAB ↦ ?_
    obtain ⟨c, -, hcAB⟩ := PointedCone.mem_hull_singleton.mp hAB
    have hA_orth (w : EuclideanSpace ℝ n) (hw : inner ℝ u w = 0) :
        A.toMatrix.mulVec w.ofLp = 0 := by
      have hAB_w : inner ℝ A (outerSelf w) + inner ℝ B (outerSelf w) = 0 := by
        rw [← inner_add_left, ← hcAB, inner_smul_left, RCLike.conj_to_real,
          inner_outerSelf_outerSelf, hw]; simp
      have hmul := (inner_eq_zero_iff_mul_eq_zero_of_mem_psdCone hA (outerSelf_mem_psdCone w)).mp
        (le_antisymm (by linarith [inner_nonneg_of_mem_psdCone hB (outerSelf_mem_psdCone w)])
          (inner_nonneg_of_mem_psdCone hA (outerSelf_mem_psdCone w)))
      rcases eq_or_ne w 0 with rfl | hw0; · simp
      obtain ⟨j₀, hj₀⟩ : ∃ j, w.ofLp j ≠ 0 := by by_contra! hall; exact hw0 (by ext j; exact hall j)
      ext i; have hij := congrFun (congrFun hmul i) j₀
      simp only [Matrix.mul_apply, toMatrix_outerSelf_apply, Matrix.zero_apply] at hij
      exact (mul_eq_zero.mp (show A.toMatrix.mulVec w.ofLp i * w.ofLp j₀ = 0 by
        simpa [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc] using hij)).resolve_right hj₀
    have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
    let coeff : ℝ := inner ℝ A (outerSelf u) / ‖u‖ ^ 4
    refine PointedCone.mem_hull_singleton.mpr ⟨coeff, div_nonneg
      (inner_nonneg_of_mem_psdCone hA (outerSelf_mem_psdCone u)) (by positivity), ?_⟩
    have hquad_eq (v : EuclideanSpace ℝ n) :
        inner ℝ (coeff • outerSelf u) (outerSelf v) = inner ℝ A (outerSelf v) := by
      let t : ℝ := inner ℝ u v / ‖u‖ ^ 2; let w : EuclideanSpace ℝ n := v - t • u
      have hAw : A.toMatrix.mulVec w.ofLp = 0 := hA_orth w (by
        rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
        dsimp [t]; field_simp [hu_sq.ne']; ring)
      have hAv : A.toMatrix.mulVec v.ofLp = t • A.toMatrix.mulVec u.ofLp := by
        rw [show v.ofLp = t • u.ofLp + w.ofLp by simp [w], Matrix.mulVec_add, Matrix.mulVec_smul,
          hAw, add_zero]
      have hdot_w : w.ofLp ⬝ᵥ A.toMatrix.mulVec u.ofLp = 0 := by
        simp [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, A.transpose_toMatrix, hAw]
      rw [inner_smul_left, RCLike.conj_to_real, inner_outerSelf_outerSelf, inner_outerSelf_right,
        hAv, show v.ofLp = t • u.ofLp + w.ofLp by simp [w], add_dotProduct, smul_dotProduct,
        dotProduct_smul, dotProduct_smul, hdot_w, smul_zero, add_zero, smul_eq_mul, smul_eq_mul,
        ← inner_outerSelf_right]; dsimp [coeff, t]; field_simp [hu_sq.ne']
    let D := coeff • outerSelf u - A; have hD_quad (x : n → ℝ) : x ⬝ᵥ D.toMatrix.mulVec x = 0 := by
      simpa [inner_outerSelf_right] using show inner ℝ D (outerSelf (WithLp.toLp 2 x)) = 0 by
        rw [inner_sub_left, hquad_eq, sub_self]
    refine sub_eq_zero.mp (toMatrix_eq_zero_iff.mp ?_); ext i j; change D.toMatrix i j = 0
    have hpol := hD_quad (Pi.single i 1 + Pi.single j 1)
    have hi := hD_quad (Pi.single i 1); have hj := hD_quad (Pi.single j 1)
    have hs (a b : n) : Pi.single a (1 : ℝ) ⬝ᵥ D.toMatrix.mulVec (Pi.single b 1) = D.toMatrix a b :=
      by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hs, hs, hs, hs,
      D.toMatrix_apply_comm j i] at hpol; rw [hs] at hi hj; linarith
/-- Unit-norm characterization of extreme rays of `ProperCone.psdCone n`. -/
theorem isFaceOf_psdCone_iff_of_norm_eq_one {n : Type*} [Fintype n]
    {X : Matrix.SymmFrobenius n} (hX : ‖X‖ = 1) :
    (PointedCone.hull ℝ ({X} : Set (Matrix.SymmFrobenius n))).IsFaceOf (psdCone n).toPointedCone ↔
      ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧ X = outerSelf u := by
  rw [isFaceOf_psdCone_iff (fun h0 ↦ by simp [h0] at hX)]
  refine ⟨fun ⟨u, _, hu⟩ ↦ ⟨u, ?_, hu⟩, fun ⟨u, hu, hXu⟩ ↦ ⟨u, fun h0 ↦ by simp [h0] at hu, hXu⟩⟩
  rw [hu, norm_outerSelf, ← one_pow 2] at hX; exact (sq_eq_sq₀ (norm_nonneg u) zero_le_one).mp hX
/-- `ProperCone.psdCone n` is homogeneous via positive-definite congruence `X ↦ S X S`. -/
theorem isHomogeneous_psdCone (n : Type*) [Fintype n] : (psdCone n).IsHomogeneous := by
  classical
  refine isHomogeneous_of_forall_mem_interior (e := ofIsSymm 1 Matrix.isSymm_one) fun A hA ↦ ?_
  have hA_pd : A.toMatrix.PosDef := mem_interior_psdCone_iff.mp hA
  let S : Matrix n n ℝ := CFC.sqrt A.toMatrix; let Sinv : Matrix n n ℝ := S⁻¹
  have hS_symm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A.toMatrix)).isHermitian
  have hSS : S * S = A.toMatrix := CFC.sqrt_mul_sqrt_self A.toMatrix hA_pd.posSemidef.nonneg
  have hdet := (Matrix.isUnit_iff_isUnit_det S).mp (hA_pd.isStrictlyPositive.isUnit_cfcSqrt _)
  have hSinv_symm : Sinv.IsSymm := by
    change Matrix.transpose S⁻¹ = S⁻¹; rw [Matrix.transpose_nonsing_inv, hS_symm]
  have h1 : S * Sinv = 1 := Matrix.mul_nonsing_inv S hdet
  have h2 : Sinv * S = 1 := Matrix.nonsing_inv_mul S hdet
  have hcs (M : Matrix n n ℝ) (hM : M.IsSymm) (X : Matrix.SymmFrobenius n) :
      (M * X.toMatrix * M).IsSymm := by
    change Matrix.transpose (M * X.toMatrix * M) = M * X.toMatrix * M
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hM, X.transpose_toMatrix, Matrix.mul_assoc]
  have hcp (M : Matrix n n ℝ) (hM : M.IsSymm) {X : Matrix.SymmFrobenius n}
      (hX : X.toMatrix.PosSemidef) : (M * X.toMatrix * M).PosSemidef := by
    have hM' : M.conjTranspose = M := Matrix.isHermitian_iff_isSymm.mpr hM
    simpa only [hM', Matrix.mul_assoc] using hX.conjTranspose_mul_mul_same M
  have hcan (M₁ M₂ : Matrix n n ℝ) (h₁ : M₁ * M₂ = 1) (h₂ : M₂ * M₁ = 1) (X : Matrix n n ℝ) :
      M₁ * (M₂ * X * M₂) * M₁ = X := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h₁, one_mul, Matrix.mul_assoc, h₂, mul_one]
  let f : Matrix.SymmFrobenius n ≃L[ℝ] Matrix.SymmFrobenius n := LinearEquiv.toContinuousLinearEquiv
    { toFun := fun X ↦ ofIsSymm (S * X.toMatrix * S) (hcs S hS_symm X)
      invFun := fun Y ↦ ofIsSymm (Sinv * Y.toMatrix * Sinv) (hcs Sinv hSinv_symm Y)
      map_add' := fun _ _ ↦ by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ ↦ by ext i j; simp
      left_inv := fun X ↦ toMatrix_injective (hcan Sinv S h2 h1 X.toMatrix)
      right_inv := fun Y ↦ toMatrix_injective (hcan S Sinv h1 h2 Y.toMatrix) }
  refine ⟨⟨f, fun X ↦ ⟨fun h ↦ ?_, hcp S hS_symm⟩⟩,
    toMatrix_injective (by change S * 1 * S = A.toMatrix; rw [Matrix.mul_one, hSS])⟩
  have hb := hcp Sinv hSinv_symm h
  rwa [show Sinv * (f X).toMatrix * Sinv = X.toMatrix from hcan Sinv S h2 h1 X.toMatrix] at hb
/-- For every finite index type `n`, `ProperCone.psdCone n` is a symmetric cone. -/
theorem isSymmetricCone_psdCone (n : Type*) [Fintype n] : (psdCone n).IsSymmetricCone :=
  ⟨isSalient_psdCone n, isSolid_psdCone n, isSelfDual_psdCone n, isHomogeneous_psdCone n⟩
/-- For every nonempty finite index type `n`, `psdCone n` is an irreducible symmetric cone. -/
theorem isIrreducibleSymmetricCone_psdCone (n : Type u) [Fintype n] [Nonempty n] :
    (psdCone n).IsIrreducibleSymmetricCone := by
  refine ⟨isSymmetricCone_psdCone n, inferInstance, fun ⟨_, _, _, _, _, _, _, _, _, _, ⟨φ⟩⟩ ↦ ?_⟩
  obtain ⟨X₁, X₂, -, -, hX₁0, hX₂0, horthX, hX₁f, hX₂f, hφX₁, hφX₂⟩ :=
    exists_extremeRay_pair_of_prodLp (isRegular_psdCone n) φ
  obtain ⟨u₁, hu₁0, rfl⟩ := (isFaceOf_psdCone_iff hX₁0).mp hX₁f
  obtain ⟨u₂, hu₂0, rfl⟩ := (isFaceOf_psdCone_iff hX₂0).mp hX₂f
  have hu12 : inner ℝ u₁ u₂ = 0 := sq_eq_zero_iff.mp (by rwa [inner_outerSelf_outerSelf] at horthX)
  let w : EuclideanSpace ℝ n := u₁ + u₂; have hw0 : w ≠ 0 := fun h0 ↦ hu₁0 <| by
    have h1 : inner ℝ u₁ w = 0 := by rw [h0, inner_zero_right]
    rw [inner_add_right, hu12, add_zero, real_inner_self_eq_norm_sq] at h1
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h1)
  have hw_face := (isFaceOf_psdCone_iff (outerSelf_eq_zero_iff.not.mpr hw0)).mpr ⟨w, hw0, rfl⟩
  rcases isFaceOf_prodLp_or (φ.map_mem_iff.mpr (outerSelf_mem_psdCone w))
      (φ.isFaceOf_hull_singleton_iff.mpr hw_face) with h0 | h0
  · have hZZ₂ : inner ℝ (outerSelf w) (outerSelf u₂) = 0 := by
      rw [← φ.inner_map_map, WithLp.prod_inner_apply]; simp [h0, hφX₂]
    rw [inner_outerSelf_outerSelf, inner_add_left, hu12, zero_add,
      real_inner_self_eq_norm_sq] at hZZ₂
    exact hu₂0 (norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hZZ₂)))
  · have hZZ₁ : inner ℝ (outerSelf w) (outerSelf u₁) = 0 := by
      rw [← φ.inner_map_map, WithLp.prod_inner_apply]; simp [h0, hφX₁]
    rw [inner_outerSelf_outerSelf, inner_add_left, real_inner_comm u₁ u₂, hu12,
      add_zero, real_inner_self_eq_norm_sq] at hZZ₁
    exact hu₁0 (norm_eq_zero.mp (sq_eq_zero_iff.mp (sq_eq_zero_iff.mp hZZ₁)))
/-- Isometric cone equivalence `psdCone (Fin 2) ≃ secondOrderCone (EuclideanSpace ℝ (Fin 2))`. -/
noncomputable def psdTwoLorentzIso :
    ConeIso (psdCone (Fin 2)) (secondOrderCone (EuclideanSpace ℝ (Fin 2))) := ConeIso.ofNormSq
    (fun A ↦ WithLp.toLp 2 ((A.toMatrix 0 0 + A.toMatrix 1 1) / √2,
      !₂[(A.toMatrix 0 0 - A.toMatrix 1 1) / √2, √2 * A.toMatrix 0 1]))
    (fun z ↦ ofIsSymm (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => (z.fst + z.snd.ofLp 0) / √2 | 0, 1 => z.snd.ofLp 1 / √2
        | 1, 0 => z.snd.ofLp 1 / √2           | 1, 1 => (z.fst - z.snd.ofLp 0) / √2)
      (by ext i j; fin_cases i <;> fin_cases j <;> rfl))
    (fun A ↦ by
      have h2 : √(2 : ℝ) ≠ 0 := (by positivity); ext i j; fin_cases i <;> fin_cases j
      · change ((A.toMatrix 0 0 + A.toMatrix 1 1) / √2 + (A.toMatrix 0 0 - A.toMatrix 1 1) / √2) /
          √2 = A.toMatrix 0 0; rw [← add_div, div_div, Real.mul_self_sqrt zero_le_two]; ring
      · exact mul_div_cancel_left₀ (A.toMatrix 0 1) h2
      · change (√2 * A.toMatrix 0 1) / √2 = A.toMatrix 1 0
        rw [mul_div_cancel_left₀ _ h2, A.toMatrix_apply_comm 1 0]
      · change ((A.toMatrix 0 0 + A.toMatrix 1 1) / √2 - (A.toMatrix 0 0 - A.toMatrix 1 1) / √2) /
          √2 = A.toMatrix 1 1; rw [← sub_div, div_div, Real.mul_self_sqrt zero_le_two]; ring)
    (fun z ↦ by
      have h2 : √(2 : ℝ) ≠ 0 := (by positivity); refine (WithLp.equiv 2 _).injective <| Prod.ext
        (by change ((z.fst + z.snd.ofLp 0) / √2 + (z.fst - z.snd.ofLp 0) / √2) / √2 = z.fst
            rw [← add_div, div_div, Real.mul_self_sqrt zero_le_two]; ring) ?_
      ext i; fin_cases i
      · change ((z.fst + z.snd.ofLp 0) / √2 - (z.fst - z.snd.ofLp 0) / √2) / √2 = z.snd.ofLp 0
        rw [← sub_div, div_div, Real.mul_self_sqrt zero_le_two]; ring
      · exact mul_div_cancel₀ (z.snd.ofLp 1) h2)
    (fun _ _ ↦ (WithLp.equiv 2 _).injective <| Prod.ext (by simp; ring)
      (by ext i; fin_cases i <;> simp <;> ring))
    (fun _ _ ↦ (WithLp.equiv 2 _).injective <| Prod.ext (by simp; ring)
      (by ext i; fin_cases i <;> simp <;> ring))
    (fun A ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two,
        A.norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
        A.toMatrix_apply_comm 1 0]
      change |(A.toMatrix 0 0 + A.toMatrix 1 1) / √2| ^ 2 +
        (|(A.toMatrix 0 0 - A.toMatrix 1 1) / √2| ^ 2 + |√2 * A.toMatrix 0 1| ^ 2) =
        (A.toMatrix 0 0 ^ 2 + A.toMatrix 0 1 ^ 2) + (A.toMatrix 0 1 ^ 2 + A.toMatrix 1 1 ^ 2)
      simp only [sq_abs, div_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring)
    (fun A ↦ by
      have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two; have h2 : 0 < √2 := by positivity
      simp only [mem_secondOrderCone_iff, mem_psdCone_iff]; have hc := A.toMatrix_apply_comm 1 0
      set a := A.toMatrix 0 0; set b := A.toMatrix 1 1; set c := A.toMatrix 0 1
      have hnsq : ‖(!₂[(a - b) / √2, √2 * c] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          (a - b) ^ 2 / 2 + 2 * c ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        change |(a - b) / √2| ^ 2 + |√2 * c| ^ 2 = (a - b) ^ 2 / 2 + 2 * c ^ 2
        simp only [sq_abs, div_pow, mul_pow, hsq]
      change ‖(!₂[(a - b) / √2, √2 * c] : EuclideanSpace ℝ (Fin 2))‖ ≤ (a + b) / √2 ↔
        A.toMatrix.PosSemidef
      refine ⟨fun h ↦ ?_, fun hA ↦ ?_⟩
      · have hab0 := mul_nonneg ((norm_nonneg _).trans h) h2.le
        rw [div_mul_cancel₀ _ h2.ne'] at hab0
        have hsq_le := pow_le_pow_left₀ (norm_nonneg _) h 2; rw [hnsq, div_pow, hsq] at hsq_le
        have ha : 0 ≤ a := by nlinarith [sq_nonneg c]
        refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg A.isHermitian_toMatrix fun x ↦ ?_
        simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, hc]
        change 0 ≤ x 0 * (a * x 0 + c * x 1) + x 1 * (c * x 0 + b * x 1)
        rcases eq_or_lt_of_le ha with ha0 | hapos
        · rw [← ha0, show c = 0 by nlinarith [sq_nonneg c]]; nlinarith [sq_nonneg (x 1)]
        · nlinarith [sq_nonneg (a * x 0 + c * x 1), sq_nonneg (x 1)]
      · have q (v) := hA.dotProduct_mulVec_nonneg v
        have ha : 0 ≤ a := by simpa [a, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using q ![1, 0]
        have hb : 0 ≤ b := by simpa [b, dotProduct, Matrix.mulVec, Fin.sum_univ_two] using q ![0, 1]
        have hdet : 0 ≤ a * b - c ^ 2 := by
          simpa [Matrix.det_fin_two, a, b, c, hc, sq] using hA.det_nonneg
        exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg (by linarith) h2.le)).mp
          (by rw [hnsq, div_pow, hsq]; linarith))
end PsdSymmetric
end ProperCone
