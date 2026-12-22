module

public import PaperLib.RingTheory.GradedResolution.MinimalResolution
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.MvPolynomial
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

/-!
# Tensor Products of Graded Polynomial Modules and Minimal Free Resolutions

Over a field `k` and variable types `V₁`, `V₂`, this module constructs the external tensor product
`TauCeti.tensorGradedObj M₁ M₂` of graded modules over `MvPolynomial V₁ k` and `MvPolynomial V₂ k`
as a graded `MvPolynomial (V₁ ⊕ V₂) k`-module, proves its functoriality and compatibility with
graded free modules and ideal quotients, builds the tensor product total complex of two minimal
graded free resolutions via explicit `k`-linear contracting homotopies, and deduces the
multiplicativity of bigraded Betti series `TauCeti.polyBettiSeries_tensorGradedObj`.

## Main declarations

* `TauCeti.tensorModuleOfSum`, `TauCeti.tensorModuleOfSum_smul_tmul`,
  `TauCeti.tensorModuleOfSum_isScalarTower`, `TauCeti.tensorModuleOfSum_gradedSMul`,
  `TauCeti.tensorGradedObj`: external tensor product `M₁ ⊗[k] M₂` of graded polynomial modules
  over disjoint variable sets `V₁` and `V₂`.
* `TauCeti.tensorGradedHom`, `TauCeti.tensorGradedHom_id`,
  `TauCeti.tensorGradedHom_comp`, `TauCeti.tensorGradedIso`, `TauCeti.tensorGradedIso_hom`,
  `TauCeti.tensorGradedIso_inv`: functoriality of the external tensor product on morphisms and
  isomorphisms.
* `TauCeti.tensorFreeIso`: canonical graded isomorphism identifying the tensor product of two
  finite-rank graded free polynomial modules with a graded free module indexed by the product.
* `TauCeti.tensorQuotientIdealIso`: canonical graded isomorphism
  `(S₁ ⧸ I₁) ⊗[k] (S₂ ⧸ I₂) ≅ S ⧸ (I₁_ext ⊔ I₂_ext)` for homogeneous ideals in disjoint variables.
* `TauCeti.polyBettiSeries_tensorGradedObj`: bigraded Künneth formula
  `polyBettiSeries (tensorGradedObj M₁ M₂) = polyBettiSeries M₁ * polyBettiSeries M₂` for finitely
  generated graded polynomial modules.
-/

open scoped BigOperators DirectSum TensorProduct

namespace TauCeti

open CategoryTheory CategoryTheory.Abelian

/-! ### 1. Tensor product of graded polynomial modules and minimal free resolutions -/

section TensorResolutionKunneth

universe u

variable {V₁ V₂ k : Type u} [Field k]

attribute [local instance] mvPolynomialGradedAlgebra

private theorem tensorEquivSum_tmul (a : MvPolynomial V₁ k) (b : MvPolynomial V₂ k) :
    MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b) =
      MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inr b := by
  have h1 : (MvPolynomial.tensorEquivSum k V₁ V₂ k).toAlgHom.comp
      Algebra.TensorProduct.includeLeft = MvPolynomial.rename Sum.inl :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  have h2 : (MvPolynomial.tensorEquivSum k V₁ V₂ k).toAlgHom.comp
      Algebra.TensorProduct.includeRight = MvPolynomial.rename Sum.inr :=
    MvPolynomial.algHom_ext fun j ↦ by simp
  rw [show a ⊗ₜ[k] b = (a ⊗ₜ[k] 1) * (1 ⊗ₜ[k] b) by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul], map_mul]
  exact congrArg₂ (· * ·) (AlgHom.congr_fun h1 a) (AlgHom.congr_fun h2 b)

private theorem exists_contracting_homotopy {V : Type u}
    {M : GradedModuleCat.{u} (mvPolynomialGrade V k)}
    (r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V k) M.grading) :
    ∃ (h₀ : M →ₗ[k] r.X 0) (h : ∀ n, r.X n →ₗ[k] r.X (n + 1)),
      (∀ y : M, r.π (h₀ y) = y) ∧
      (∀ x : r.X 0, r.d 0 (h 0 x) + h₀ (r.π x) = x) ∧
      (∀ (n : ℕ) (x : r.X (n + 1)), r.d (n + 1) (h (n + 1) x) + h n (r.d n x) = x) := by
  let _ (n : ℕ) := r.addCommGroup n; let _ (n : ℕ) := r.module n
  let _ (n : ℕ) := r.moduleBase n; let _ (n : ℕ) := r.isScalarTower n
  have hsec : ∀ {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      [Module k A] [Module k B] [Module k C] (f : A →ₗ[k] B) (g : B →ₗ[k] C),
      Function.Exact f g → ∃ s : LinearMap.ker g →ₗ[k] A, ∀ z, f (s z) = z.val := by
    intro _ _ _ _ _ _ _ _ _ f g hex
    obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective
      (LinearMap.codRestrict (LinearMap.ker g) f fun x ↦
        LinearMap.mem_ker.mpr (hex.apply_apply_eq_zero x))
      (LinearMap.range_eq_top.mpr fun ⟨z, hz⟩ ↦
        let ⟨x, hx⟩ := (hex z).mp hz; ⟨x, Subtype.ext hx⟩)
    exact ⟨s, fun z ↦ congrArg Subtype.val (LinearMap.congr_fun hs z)⟩
  let πk : r.X 0 →ₗ[k] M := r.π.restrictScalars k
  let dk (n : ℕ) : r.X (n + 1) →ₗ[k] r.X n := (r.d n).restrictScalars k
  obtain ⟨h₀, hh₀⟩ := LinearMap.exists_rightInverse_of_surjective πk
    (LinearMap.range_eq_top.mpr r.surjective_π)
  have hπh₀ : ∀ y : M, r.π (h₀ y) = y := fun y ↦ LinearMap.congr_fun hh₀ y
  obtain ⟨s₀, hs₀⟩ := hsec (dk 0) πk r.exact_d_π
  choose s hs using fun n : ℕ ↦ hsec (dk (n + 1)) (dk n) (r.exact_d_d n)
  let h0 : r.X 0 →ₗ[k] r.X 1 := s₀.comp <| LinearMap.codRestrict (LinearMap.ker πk)
    (LinearMap.id - h₀.comp πk) fun x ↦ by
      rw [LinearMap.mem_ker]
      change r.π (x - h₀ (r.π x)) = 0
      rw [map_sub, hπh₀, sub_self]
  have hh0 : ∀ x : r.X 0, r.d 0 (h0 x) + h₀ (r.π x) = x := fun x ↦ by
    have h1 : r.d 0 (h0 x) = x - h₀ (r.π x) := hs₀ _
    rw [h1, sub_add_cancel]
  let Q (n : ℕ) := { f : r.X n →ₗ[k] r.X (n + 1) // ∀ x, r.d n (f (r.d n x)) = r.d n x }
  let step (m : ℕ) (prev : Q m) : Q (m + 1) :=
    let f : r.X (m + 1) →ₗ[k] r.X (m + 2) := (s m).comp <|
      LinearMap.codRestrict (LinearMap.ker (dk m))
        (LinearMap.id - prev.val.comp (dk m)) fun x ↦ by
          rw [LinearMap.mem_ker]
          change r.d m (x - prev.val (r.d m x)) = 0
          rw [map_sub, prev.property x, sub_self]
    ⟨f, fun x ↦ by
      have h1 : r.d (m + 1) (f (r.d (m + 1) x)) =
          r.d (m + 1) x - prev.val (r.d m (r.d (m + 1) x)) := hs m _
      rw [h1, (r.exact_d_d m).apply_apply_eq_zero, map_zero, sub_zero]⟩
  let buildQ : (n : ℕ) → Q n := Nat.rec
    ⟨h0, fun x ↦ by
      have h1 := hh0 (r.d 0 x); rwa [r.exact_d_π.apply_apply_eq_zero, map_zero, add_zero] at h1⟩
    step
  refine ⟨h₀, fun n ↦ (buildQ n).val, hπh₀, hh0, fun n x ↦ ?_⟩
  have h1 : r.d (n + 1) ((buildQ (n + 1)).val x) = x - (buildQ n).val (r.d n x) := hs n _
  rw [h1, sub_add_cancel]

section TensorModule

variable {M₁ M₂ : Type u} [AddCommGroup M₁] [AddCommGroup M₂] [Module k M₁] [Module k M₂]
  [Module (MvPolynomial V₁ k) M₁] [Module (MvPolynomial V₂ k) M₂]
  [IsScalarTower k (MvPolynomial V₁ k) M₁] [IsScalarTower k (MvPolynomial V₂ k) M₂]

@[instance_reducible]
private noncomputable def tensorRightModule : Module (MvPolynomial V₂ k) (M₁ ⊗[k] M₂) :=
  let e := TensorProduct.comm k M₁ M₂
  { smul := fun b z ↦ e.symm (b • e z)
    one_smul := fun z ↦ by change e.symm (1 • e z) = z; rw [one_smul, e.symm_apply_apply]
    mul_smul := fun b₁ b₂ z ↦ by
      change e.symm ((b₁ * b₂) • e z) = e.symm (b₁ • e (e.symm (b₂ • e z)))
      rw [e.apply_symm_apply, mul_smul]
    smul_zero := fun b ↦ by change e.symm (b • e 0) = 0; rw [map_zero, smul_zero, map_zero]
    smul_add := fun b z₁ z₂ ↦ by
      change e.symm (b • e (z₁ + z₂)) = e.symm (b • e z₁) + e.symm (b • e z₂)
      rw [map_add, smul_add, map_add]
    add_smul := fun b₁ b₂ z ↦ by
      change e.symm ((b₁ + b₂) • e z) = e.symm (b₁ • e z) + e.symm (b₂ • e z)
      rw [add_smul, map_add]
    zero_smul := fun z ↦ by change e.symm (0 • e z) = 0; rw [zero_smul, map_zero] }

@[instance_reducible]
private noncomputable def tensorProdModule :
    Module (MvPolynomial V₁ k ⊗[k] MvPolynomial V₂ k) (M₁ ⊗[k] M₂) :=
  let : Module (MvPolynomial V₂ k) (M₁ ⊗[k] M₂) := tensorRightModule
  let : IsScalarTower k (MvPolynomial V₂ k) (M₁ ⊗[k] M₂) :=
    ⟨fun c b z ↦ by
      change (TensorProduct.comm k M₁ M₂).symm ((c • b) • TensorProduct.comm k M₁ M₂ z) =
        c • (TensorProduct.comm k M₁ M₂).symm (b • TensorProduct.comm k M₁ M₂ z)
      rw [smul_assoc, map_smul]⟩
  let : SMulCommClass (MvPolynomial V₁ k) (MvPolynomial V₂ k) (M₁ ⊗[k] M₂) :=
    ⟨fun a b z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul x y => rfl
      | add u v hu hv => rw [smul_add, smul_add, smul_add, smul_add, hu, hv]⟩
  TensorProduct.Algebra.module

/-- Canonical `MvPolynomial (V₁ ⊕ V₂) k`-module structure on the external tensor product
`M₁ ⊗[k] M₂` of polynomial modules over disjoint variable sets `V₁` and `V₂`. -/
@[instance_reducible]
public noncomputable def tensorModuleOfSum :
    Module (MvPolynomial (V₁ ⊕ V₂) k) (M₁ ⊗[k] M₂) :=
  let : Module (MvPolynomial V₁ k ⊗[k] MvPolynomial V₂ k) (M₁ ⊗[k] M₂) := tensorProdModule
  Module.compHom (M₁ ⊗[k] M₂) (MvPolynomial.tensorEquivSum k V₁ V₂ k).symm.toRingHom

attribute [local instance] tensorModuleOfSum

/-- Scalar action of a pure tensor polynomial `MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)`
on a pure tensor `x ⊗ₜ[k] y` under `tensorModuleOfSum`. -/
public theorem tensorModuleOfSum_smul_tmul (a : MvPolynomial V₁ k) (b : MvPolynomial V₂ k)
    (x : M₁) (y : M₂) :
    (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)) • (x ⊗ₜ[k] y) =
      (a • x) ⊗ₜ[k] (b • y) := by
  let _ : Module (MvPolynomial V₁ k ⊗[k] MvPolynomial V₂ k) (M₁ ⊗[k] M₂) := tensorProdModule
  change ((MvPolynomial.tensorEquivSum k V₁ V₂ k).symm
      (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b))) • (x ⊗ₜ[k] y) = _
  rw [AlgEquiv.symm_apply_apply]; rfl

/-- Scalar tower `k → MvPolynomial (V₁ ⊕ V₂) k → M₁ ⊗[k] M₂` for `tensorModuleOfSum`. -/
public theorem tensorModuleOfSum_isScalarTower :
    IsScalarTower k (MvPolynomial (V₁ ⊕ V₂) k) (M₁ ⊗[k] M₂) := by
  refine ⟨fun c f z ↦ ?_⟩
  obtain ⟨w, rfl⟩ := (MvPolynomial.tensorEquivSum k V₁ V₂ k).surjective f
  induction w using TensorProduct.inductionOn with
  | add u v hu hv => rw [map_add, smul_add, add_smul, add_smul, smul_add, hu, hv]
  | tmul a b =>
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => rw [smul_add, smul_add, smul_add, hu, hv]
      | tmul x y =>
          rw [← map_smul, TensorProduct.smul_tmul', tensorModuleOfSum_smul_tmul,
            tensorModuleOfSum_smul_tmul, smul_assoc, ← TensorProduct.smul_tmul']

/-- Graded scalar multiplication compatibility for `tensorModuleOfSum` and tensor-product
gradings. -/
public theorem tensorModuleOfSum_gradedSMul {G₁ : InternalGrading k M₁ ℤ}
    {G₂ : InternalGrading k M₂ ℤ} [SetLike.GradedSMul (mvPolynomialGrade V₁ k) G₁.piece]
    [SetLike.GradedSMul (mvPolynomialGrade V₂ k) G₂.piece] :
    SetLike.GradedSMul (mvPolynomialGrade (V₁ ⊕ V₂) k) (G₁.tensorProduct G₂).piece := by
  classical
  have := tensorModuleOfSum_isScalarTower (V₁ := V₁) (V₂ := V₂) (k := k) (M₁ := M₁) (M₂ := M₂)
  refine ⟨fun {p q f z} hf hz ↦ ?_⟩
  rcases lt_or_ge p 0 with hp | hp
  · rw [mvPolynomialGrade_of_neg _ _ hp, Submodule.mem_bot] at hf
    rw [hf, zero_smul]; exact Submodule.zero_mem _
  · lift p to ℕ using hp
    rw [mvPolynomialGrade_natCast, MvPolynomial.mem_homogeneousSubmodule] at hf
    rw [MvPolynomial.as_sum f, Finset.sum_smul]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    have hs_deg : s.degree = p := by
      have h1 := hf (MvPolynomial.mem_support_iff.mp hs); rw [Finsupp.weight_apply] at h1
      simpa only [Finsupp.degree_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] using h1
    let s₁ : V₁ →₀ ℕ := s.comapDomain Sum.inl Sum.inl_injective.injOn
    let s₂ : V₂ →₀ ℕ := s.comapDomain Sum.inr Sum.inr_injective.injOn
    have hs_eq : Finsupp.mapDomain Sum.inl s₁ + Finsupp.mapDomain Sum.inr s₂ = s := by
      ext (v | w) <;>
        simp [s₁, s₂, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
          Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.mapDomain_of_notMem_range]
    have hs_split : MvPolynomial.monomial s (f.coeff s) = MvPolynomial.tensorEquivSum k V₁ V₂ k
        (MvPolynomial.monomial s₁ (f.coeff s) ⊗ₜ[k] MvPolynomial.monomial s₂ 1) := by
      rw [tensorEquivSum_tmul, MvPolynomial.rename_monomial, MvPolynomial.rename_monomial,
        MvPolynomial.monomial_mul_monomial, mul_one, hs_eq]
    have hdeg_add : s₁.degree + s₂.degree = p := by
      rw [← hs_deg, ← hs_eq]
      change s₁.sum (fun _ c ↦ c) + s₂.sum (fun _ c ↦ c) =
        (Finsupp.mapDomain Sum.inl s₁ + Finsupp.mapDomain Sum.inr s₂).sum (fun _ c ↦ c)
      rw [Finsupp.sum_add_index (fun _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl),
        Finsupp.sum_mapDomain_index (f := Sum.inl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_mapDomain_index (f := Sum.inr) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    let lsm : M₁ ⊗[k] M₂ →ₗ[k] M₁ ⊗[k] M₂ :=
      { toFun := fun w ↦ MvPolynomial.monomial s (f.coeff s) • w
        map_add' := smul_add _
        map_smul' := fun c u ↦ by simp only [RingHom.id_apply]; rw [smul_comm] }
    exact (InternalGrading.tensorProduct_piece_le G₁ G₂
      (C := ((G₁.tensorProduct G₂).piece ((p : ℤ) + q)).comap lsm) fun r x hx y hy ↦ by
        change MvPolynomial.monomial s (f.coeff s) • (x ⊗ₜ[k] y) ∈
          (G₁.tensorProduct G₂).piece ((p : ℤ) + q)
        rw [hs_split, tensorModuleOfSum_smul_tmul]
        have htot : ((s₁.degree : ℤ) + r) + ((s₂.degree : ℤ) + (q - r)) = (p : ℤ) + q := by omega
        exact htot ▸ InternalGrading.tmul_mem_tensorProduct G₁ G₂
          (SetLike.GradedSMul.smul_mem (monomial_mem_mvPolynomialGrade V₁ k s₁ (f.coeff s)) hx)
          (SetLike.GradedSMul.smul_mem (monomial_mem_mvPolynomialGrade V₂ k s₂ 1) hy)) hz

end TensorModule

attribute [local instance] tensorModuleOfSum tensorModuleOfSum_isScalarTower

/-- External tensor product `M₁ ⊗[k] M₂` of graded polynomial modules over disjoint variable
sets `V₁` and `V₂`, equipped with its canonical `MvPolynomial (V₁ ⊕ V₂) k`-module structure and
tensor-product `ℤ`-grading. -/
public noncomputable abbrev tensorGradedObj
    (M₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k))
    (M₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)) :
    GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k) where
  carrier := M₁ ⊗[k] M₂
  isModule := tensorModuleOfSum
  isScalarTower := tensorModuleOfSum_isScalarTower
  grading := M₁.grading.tensorProduct M₂.grading
  gradedSMul := tensorModuleOfSum_gradedSMul

private theorem of_eq_smul_freeGenerator {V J : Type u} [DecidableEq J] {d : J → ℤ}
    (j : J) (a : MvPolynomial V k) :
    DirectSum.of (fun _ : J ↦ MvPolynomial V k) j a =
      a • GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := d) j := by
  rw [GradedModuleCat.freeGenerator_eq_lof, ← map_smul]; simp [DirectSum.lof_eq_of]

/-- Canonical graded isomorphism identifying the external tensor product of two graded free
polynomial modules with a graded free module indexed by `J₁ × J₂`. -/
public noncomputable def tensorFreeIso {J₁ J₂ : Type u}
    (d₁ : J₁ → ℤ) (d₂ : J₂ → ℤ) :
    tensorGradedObj (GradedModuleCat.free (mvPolynomialGrade V₁ k) d₁)
        (GradedModuleCat.free (mvPolynomialGrade V₂ k) d₂) ≅
      GradedModuleCat.free (mvPolynomialGrade (V₁ ⊕ V₂) k)
        (fun p : J₁ × J₂ ↦ d₁ p.1 + d₂ p.2) := by
  classical
  let F₁ := GradedModuleCat.free (mvPolynomialGrade V₁ k) d₁
  let F₂ := GradedModuleCat.free (mvPolynomialGrade V₂ k) d₂
  let d : J₁ × J₂ → ℤ := fun p ↦ d₁ p.1 + d₂ p.2
  let F := GradedModuleCat.free (mvPolynomialGrade (V₁ ⊕ V₂) k) d
  let g : F ⟶ tensorGradedObj F₁ F₂ := GradedModuleCat.freeLift fun p : J₁ × J₂ ↦
    ⟨GradedModuleCat.freeGenerator p.1 ⊗ₜ[k] GradedModuleCat.freeGenerator p.2,
      InternalGrading.tmul_mem_tensorProduct F₁.grading F₂.grading
        (GradedModuleCat.freeGenerator_mem_free_piece p.1)
        (GradedModuleCat.freeGenerator_mem_free_piece p.2)⟩
  let invBil : F₁ →ₗ[k] F₂ →ₗ[k] F :=
    DirectSum.toModule k J₁ (F₂ →ₗ[k] F) fun i₁ ↦
      { toFun := fun a ↦ DirectSum.toModule k J₂ F fun i₂ ↦
          { toFun := fun b ↦
              (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)) •
                GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade (V₁ ⊕ V₂) k) (d := d) (i₁, i₂)
            map_add' := fun b₁ b₂ ↦ by rw [TensorProduct.tmul_add, map_add, add_smul]
            map_smul' := fun c b ↦ by
              simp only [RingHom.id_apply]; rw [TensorProduct.tmul_smul, map_smul, smul_assoc] }
        map_add' := fun a₁ a₂ ↦ DirectSum.linearMap_ext k fun i₂ ↦ LinearMap.ext fun b ↦ by
          simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof,
            LinearMap.coe_mk, AddHom.coe_mk]
          rw [TensorProduct.add_tmul, map_add, add_smul]
        map_smul' := fun c a ↦ DirectSum.linearMap_ext k fun i₂ ↦ LinearMap.ext fun b ↦ by
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, RingHom.id_apply,
            DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]
          rw [← TensorProduct.smul_tmul', map_smul, smul_assoc] }
  let invk : F₁ ⊗[k] F₂ →ₗ[k] F := TensorProduct.lift invBil
  have hinv_of : ∀ i₁ a i₂ b,
      invk (DirectSum.of (fun _ : J₁ ↦ MvPolynomial V₁ k) i₁ a ⊗ₜ[k]
          DirectSum.of (fun _ : J₂ ↦ MvPolynomial V₂ k) i₂ b) =
        (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)) •
          GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade (V₁ ⊕ V₂) k) (d := d) (i₁, i₂) :=
    fun i₁ a i₂ b ↦ by
      change (invBil (DirectSum.lof k J₁ _ i₁ a)) (DirectSum.lof k J₂ _ i₂ b) = _
      rw [DirectSum.toModule_lof]; exact DirectSum.toModule_lof k _ _
  have hfg : ∀ z : F₁ ⊗[k] F₂, g.hom (invk z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y =>
        induction x using DirectSum.induction_on with
        | zero => simp
        | add u v hu hv => rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
        | of i₁ a =>
            induction y using DirectSum.induction_on with
            | zero => simp
            | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
            | of i₂ b =>
                rw [hinv_of, map_smul, GradedModuleCat.freeLift_generator]
                change (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)) •
                    (GradedModuleCat.freeGenerator i₁ ⊗ₜ[k] GradedModuleCat.freeGenerator i₂) = _
                rw [tensorModuleOfSum_smul_tmul, ← of_eq_smul_freeGenerator,
                  ← of_eq_smul_freeGenerator]
  have hgf : ∀ x : F, invk (g.hom x) = x := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | of p f =>
        rw [of_eq_smul_freeGenerator (d := d) p f, map_smul, GradedModuleCat.freeLift_generator]
        obtain ⟨w, rfl⟩ := (MvPolynomial.tensorEquivSum k V₁ V₂ k).surjective f
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, add_smul, add_smul, map_add, hu, hv]
        | tmul a b =>
            change invk ((MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)) •
                (GradedModuleCat.freeGenerator p.1 ⊗ₜ[k] GradedModuleCat.freeGenerator p.2)) = _
            rw [tensorModuleOfSum_smul_tmul, ← of_eq_smul_freeGenerator,
              ← of_eq_smul_freeGenerator, hinv_of]
  have : IsIso g := (GradedModuleCat.isIso_iff_bijective g).mpr
    ⟨Function.LeftInverse.injective hgf, Function.RightInverse.surjective hfg⟩
  exact (asIso g).symm

/-- Canonical graded isomorphism identifying `(S₁ ⧸ I₁) ⊗[k] (S₂ ⧸ I₂)` with
`S ⧸ (I₁_ext ⊔ I₂_ext)` for homogeneous ideals `I₁`, `I₂` in disjoint variable sets. -/
public noncomputable def tensorQuotientIdealIso
    (I₁ : Ideal (MvPolynomial V₁ k)) (hI₁ : I₁.IsHomogeneous (mvPolynomialGrade V₁ k))
    (I₂ : Ideal (MvPolynomial V₂ k)) (hI₂ : I₂.IsHomogeneous (mvPolynomialGrade V₂ k)) :
    tensorGradedObj (quotientIdealObj V₁ k I₁ hI₁) (quotientIdealObj V₂ k I₂ hI₂) ≅
      quotientIdealObj (V₁ ⊕ V₂) k
        (Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
          Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂)
        ((isHomogeneous_map_rename Sum.inl hI₁).sup (isHomogeneous_map_rename Sum.inr hI₂)) := by
  let J : Ideal (MvPolynomial (V₁ ⊕ V₂) k) :=
    Ideal.map (MvPolynomial.rename Sum.inl).toRingHom I₁ ⊔
      Ideal.map (MvPolynomial.rename Sum.inr).toRingHom I₂
  have hJ : J.IsHomogeneous (mvPolynomialGrade (V₁ ⊕ V₂) k) :=
    (isHomogeneous_map_rename Sum.inl hI₁).sup (isHomogeneous_map_rename Sum.inr hI₂)
  let Q₁ := quotientIdealObj V₁ k I₁ hI₁
  let Q₂ := quotientIdealObj V₂ k I₂ hI₂
  have : SetLike.GradedSMul (mvPolynomialGrade (V₁ ⊕ V₂) k)
      (tensorGradedObj Q₁ Q₂).grading.piece := (tensorGradedObj Q₁ Q₂).gradedSMul
  have hsmul1 : ∀ a : MvPolynomial V₁ k, a • (1 : Q₁) = Ideal.Quotient.mk I₁ a := fun a ↦
    mul_one (Ideal.Quotient.mk I₁ a)
  have hsmul2 : ∀ b : MvPolynomial V₂ k, b • (1 : Q₂) = Ideal.Quotient.mk I₂ b := fun b ↦
    mul_one (Ideal.Quotient.mk I₂ b)
  let toT : MvPolynomial (V₁ ⊕ V₂) k →ₗ[MvPolynomial (V₁ ⊕ V₂) k] (tensorGradedObj Q₁ Q₂).carrier :=
    LinearMap.toSpanSingleton (MvPolynomial (V₁ ⊕ V₂) k) (tensorGradedObj Q₁ Q₂).carrier
      ((1 : Q₁) ⊗ₜ[k] (1 : Q₂))
  have hkerJ : J ≤ LinearMap.ker toT := sup_le
    (Ideal.map_le_iff_le_comap.mpr fun a ha ↦ by
      rw [Ideal.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      rw [show (MvPolynomial.rename Sum.inl).toRingHom a =
            MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] 1) by
          rw [tensorEquivSum_tmul, map_one, mul_one]; rfl,
        tensorModuleOfSum_smul_tmul, hsmul1,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, TensorProduct.zero_tmul])
    (Ideal.map_le_iff_le_comap.mpr fun b hb ↦ by
      rw [Ideal.mem_comap, LinearMap.mem_ker, LinearMap.toSpanSingleton_apply]
      rw [show (MvPolynomial.rename Sum.inr).toRingHom b =
            MvPolynomial.tensorEquivSum k V₁ V₂ k (1 ⊗ₜ[k] b) by
          rw [tensorEquivSum_tmul, map_one, one_mul]; rfl,
        tensorModuleOfSum_smul_tmul, hsmul2,
        Ideal.Quotient.eq_zero_iff_mem.mpr hb, TensorProduct.tmul_zero])
  let fwd : quotientIdealObj (V₁ ⊕ V₂) k J hJ ⟶ tensorGradedObj Q₁ Q₂ := GradedModuleCat.ofHom
    (Submodule.liftQ J toT hkerJ)
    (LinearMap.isHomogeneous_def.mpr fun p y hy ↦ by
      rw [add_zero]
      obtain ⟨a, ha, rfl⟩ := (mem_quotientIdealGrading_piece_iff (V₁ ⊕ V₂) k hJ).mp hy
      have h11 : ((1 : Q₁) ⊗ₜ[k] (1 : Q₂)) ∈ (tensorGradedObj Q₁ Q₂).grading.piece 0 :=
        (add_zero (0 : ℤ)) ▸ InternalGrading.tmul_mem_tensorProduct Q₁.grading Q₂.grading
          ((mem_quotientIdealGrading_piece_iff V₁ k hI₁).mpr ⟨1, SetLike.one_mem_graded _, rfl⟩)
          ((mem_quotientIdealGrading_piece_iff V₂ k hI₂).mpr ⟨1, SetLike.one_mem_graded _, rfl⟩)
      exact (add_zero p) ▸ SetLike.GradedSMul.smul_mem ha h11)
  let ψ₁ : (MvPolynomial V₁ k ⧸ I₁) →ₐ[k] MvPolynomial (V₁ ⊕ V₂) k ⧸ J :=
    Ideal.Quotient.liftₐ I₁ ((Ideal.Quotient.mkₐ k J).comp (MvPolynomial.rename Sum.inl))
      fun a ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ ha))
  let ψ₂ : (MvPolynomial V₂ k ⧸ I₂) →ₐ[k] MvPolynomial (V₁ ⊕ V₂) k ⧸ J :=
    Ideal.Quotient.liftₐ I₂ ((Ideal.Quotient.mkₐ k J).comp (MvPolynomial.rename Sum.inr))
      fun b hb ↦
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hb))
  let invA := Algebra.TensorProduct.lift ψ₁ ψ₂ (fun _ _ ↦ Commute.all _ _)
  have hrl : ∀ z : (tensorGradedObj Q₁ Q₂).carrier, fwd.hom (invA z) = z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₁) x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := I₂) y
        change (MvPolynomial.rename Sum.inl a * MvPolynomial.rename Sum.inr b) •
            ((1 : Q₁) ⊗ₜ[k] (1 : Q₂)) = _
        rw [← tensorEquivSum_tmul, tensorModuleOfSum_smul_tmul, hsmul1, hsmul2]
  have hlr : ∀ q : MvPolynomial (V₁ ⊕ V₂) k ⧸ J, invA (fwd.hom q) = q := fun q ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := J) q
    obtain ⟨w, rfl⟩ := (MvPolynomial.tensorEquivSum k V₁ V₂ k).surjective f
    induction w using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
    | tmul a b =>
        change invA ((MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)) •
            ((1 : Q₁) ⊗ₜ[k] (1 : Q₂))) = _
        rw [tensorModuleOfSum_smul_tmul, hsmul1, hsmul2, tensorEquivSum_tmul]
        exact (map_mul (Ideal.Quotient.mk J) _ _).symm
  have : IsIso fwd := (GradedModuleCat.isIso_iff_bijective fwd).mpr
    ⟨Function.LeftInverse.injective hlr, Function.RightInverse.surjective hrl⟩
  exact (asIso fwd).symm

/-- External tensor product of degree-zero graded morphisms over disjoint variable sets. -/
public noncomputable def tensorGradedHom
    {A₁ B₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    {A₂ B₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) :
    tensorGradedObj A₁ A₂ ⟶ tensorGradedObj B₁ B₂ :=
  let Fk : A₁ ⊗[k] A₂ →ₗ[k] B₁ ⊗[k] B₂ :=
    TensorProduct.map (f₁.hom.restrictScalars k) (f₂.hom.restrictScalars k)
  GradedModuleCat.ofHom
    { toFun := Fk, map_add' := map_add Fk
      map_smul' := fun s z ↦ by
        simp only [RingHom.id_apply]
        obtain ⟨w, rfl⟩ := (MvPolynomial.tensorEquivSum k V₁ V₂ k).surjective s
        induction w using TensorProduct.inductionOn with
        | add u v hu hv => rw [map_add, add_smul, add_smul, map_add, hu, hv]
        | tmul a b =>
            induction z using TensorProduct.inductionOn with
            | add u v hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
            | tmul x y =>
                rw [tensorModuleOfSum_smul_tmul]
                change f₁.hom (a • x) ⊗ₜ[k] f₂.hom (b • y) =
                  (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] b)) • (f₁.hom x ⊗ₜ[k] f₂.hom y)
                rw [tensorModuleOfSum_smul_tmul, map_smul, map_smul] }
    (LinearMap.isHomogeneous_def.mpr fun p z hz ↦ by
      rw [add_zero]
      exact (InternalGrading.tensorProduct_piece_le A₁.grading A₂.grading
        (C := ((B₁.grading.tensorProduct B₂.grading).piece p).comap Fk) fun r x hx y hy ↦ by
          change f₁.hom x ⊗ₜ[k] f₂.hom y ∈ (B₁.grading.tensorProduct B₂.grading).piece p
          exact (show r + (p - r) = p by omega) ▸
            InternalGrading.tmul_mem_tensorProduct B₁.grading B₂.grading
              (GradedModuleCat.map_mem f₁ hx) (GradedModuleCat.map_mem f₂ hy)) hz)

@[simp]
private theorem tensorGradedHom_tmul
    {A₁ B₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    {A₂ B₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)}
    (f₁ : A₁ ⟶ B₁) (f₂ : A₂ ⟶ B₂) (x : A₁) (y : A₂) :
    (tensorGradedHom f₁ f₂).hom (x ⊗ₜ[k] y) = f₁.hom x ⊗ₜ[k] f₂.hom y := rfl

/-- `tensorGradedHom` preserves identity morphisms. -/
@[simp]
public theorem tensorGradedHom_id
    {A₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    {A₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)} :
    tensorGradedHom (𝟙 A₁) (𝟙 A₂) = 𝟙 (tensorGradedObj A₁ A₂) :=
  GradedModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y => rfl

/-- `tensorGradedHom` preserves composition of morphisms. -/
@[simp]
public theorem tensorGradedHom_comp
    {A₁ B₁ C₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    {A₂ B₂ C₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)}
    (f₁ : A₁ ⟶ B₁) (g₁ : B₁ ⟶ C₁) (f₂ : A₂ ⟶ B₂) (g₂ : B₂ ⟶ C₂) :
    tensorGradedHom f₁ f₂ ≫ tensorGradedHom g₁ g₂ =
      tensorGradedHom (f₁ ≫ g₁) (f₂ ≫ g₂) :=
  GradedModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul x y => rfl

/-- External tensor product of graded module isomorphisms over disjoint variable sets. -/
@[expose]
public noncomputable def tensorGradedIso
    {A₁ B₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    {A₂ B₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) :
    tensorGradedObj A₁ A₂ ≅ tensorGradedObj B₁ B₂ :=
  ⟨tensorGradedHom e₁.hom e₂.hom, tensorGradedHom e₁.inv e₂.inv,
    by rw [tensorGradedHom_comp, e₁.hom_inv_id, e₂.hom_inv_id, tensorGradedHom_id],
    by rw [tensorGradedHom_comp, e₁.inv_hom_id, e₂.inv_hom_id, tensorGradedHom_id]⟩

/-- Forward morphism of `tensorGradedIso`. -/
@[simp]
public theorem tensorGradedIso_hom
    {A₁ B₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    {A₂ B₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) :
    (tensorGradedIso e₁ e₂).hom = tensorGradedHom e₁.hom e₂.hom := rfl

/-- Inverse morphism of `tensorGradedIso`. -/
@[simp]
public theorem tensorGradedIso_inv
    {A₁ B₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
    {A₂ B₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) :
    (tensorGradedIso e₁ e₂).inv = tensorGradedHom e₁.inv e₂.inv := rfl

private noncomputable def directSum_free_iso_sigma {V : Type u} {ι : Type}
    [DecidableEq ι] {fam : ι → GradedModuleCat.{u} (mvPolynomialGrade V k)}
    {J : ι → Type u} {deg : ∀ p, J p → ℤ}
    (isoFam : ∀ p, fam p ≅ GradedModuleCat.free (mvPolynomialGrade V k) (deg p)) :
    GradedModuleCat.directSumObj fam ≅
      GradedModuleCat.free (mvPolynomialGrade V k) (fun q : Σ p : ι, J p ↦ deg q.1 q.2) := by
  classical
  let S := MvPolynomial V k
  let Xobj := GradedModuleCat.directSumObj fam
  let d : (Σ p : ι, J p) → ℤ := fun q ↦ deg q.1 q.2
  let incl (p : ι) : fam p ⟶ Xobj :=
    GradedModuleCat.ofHom (DirectSum.lof S ι (fun q ↦ (fam q).carrier) p)
      (LinearMap.isHomogeneous_def.mpr fun m z hz ↦ by
        rw [add_zero, InternalGrading.directSum_piece]
        exact InternalGrading.lof_mem_directSumPiece (fun q ↦ (fam q).grading) m p ⟨z, hz⟩)
  let fwd : GradedModuleCat.free (mvPolynomialGrade V k) d ⟶ Xobj := GradedModuleCat.freeLift
    fun ⟨p, j⟩ ↦ ⟨(incl p).hom ((isoFam p).inv.hom (GradedModuleCat.freeGenerator j)),
      GradedModuleCat.map_mem (incl p)
        (GradedModuleCat.map_mem (isoFam p).inv (GradedModuleCat.freeGenerator_mem_free_piece j))⟩
  let invHom : Xobj.carrier →ₗ[S] (GradedModuleCat.free (mvPolynomialGrade V k) d).carrier :=
    DirectSum.toModule S ι _ fun p ↦
      (DirectSum.toModule S (J p) _ fun j ↦ LinearMap.toSpanSingleton S _
        (GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := d) ⟨p, j⟩)).comp
        (isoFam p).hom.hom
  have hinv_gen : ∀ (p : ι) (j : J p),
      invHom (DirectSum.lof S ι (fun q ↦ (fam q).carrier) p
        ((isoFam p).inv.hom (GradedModuleCat.freeGenerator j))) =
        GradedModuleCat.freeGenerator (𝒜 := mvPolynomialGrade V k) (d := d) ⟨p, j⟩ := fun p j ↦ by
    change DirectSum.toModule S ι _ _ (DirectSum.lof S ι _ p _) = _
    rw [DirectSum.toModule_lof, LinearMap.comp_apply]
    have hcomp := LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (isoFam p).inv_hom_id)
      (GradedModuleCat.freeGenerator j)
    rw [GradedModuleCat.hom_comp, LinearMap.comp_apply, GradedModuleCat.hom_id,
      LinearMap.id_apply] at hcomp
    rw [hcomp, GradedModuleCat.freeGenerator_eq_lof, DirectSum.toModule_lof,
      LinearMap.toSpanSingleton_apply, one_smul]
  have hlr : ∀ x, invHom (fwd.hom x) = x := fun x ↦ by
    induction x using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | of q a =>
        rcases q with ⟨p, j⟩
        rw [of_eq_smul_freeGenerator (d := d), map_smul, map_smul,
          GradedModuleCat.freeLift_generator, hinv_gen p j]
  have hrl : ∀ y, fwd.hom (invHom y) = y := fun y ↦ by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | of p z =>
        have hstep : ∀ w : (GradedModuleCat.free (mvPolynomialGrade V k) (deg p)).carrier,
            fwd.hom (invHom (DirectSum.lof S ι (fun q ↦ (fam q).carrier) p
              ((isoFam p).inv.hom w))) =
              DirectSum.lof S ι (fun q ↦ (fam q).carrier) p ((isoFam p).inv.hom w) := fun w ↦ by
          induction w using DirectSum.induction_on with
          | zero => simp
          | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
          | of j a =>
              rw [of_eq_smul_freeGenerator (d := deg p), map_smul, map_smul, map_smul, map_smul,
                hinv_gen p j, GradedModuleCat.freeLift_generator]
        have hz : z = (isoFam p).inv.hom ((isoFam p).hom.hom z) :=
          (LinearMap.congr_fun (congrArg GradedModuleCat.Hom.hom (isoFam p).hom_inv_id) z).symm
        change fwd.hom (invHom (DirectSum.lof S ι _ p z)) = DirectSum.lof S ι _ p z
        conv_lhs => rw [hz]
        conv_rhs => rw [hz]
        exact hstep ((isoFam p).hom.hom z)
  have : IsIso fwd := (GradedModuleCat.isIso_iff_bijective fwd).mpr
    ⟨Function.LeftInverse.injective hlr, Function.RightInverse.surjective hrl⟩
  exact (asIso fwd).symm

private theorem polyBettiSeries_eq_mul_of_free_card [Finite V₁] [Finite V₂]
    (M₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)) [Module.Finite (MvPolynomial V₁ k) M₁]
    (M₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)) [Module.Finite (MvPolynomial V₂ k) M₂]
    (M : GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k))
    [Module.Finite (MvPolynomial (V₁ ⊕ V₂) k) M]
    {J₁ J₂ : ℕ → Type u} [∀ n, Fintype (J₁ n)] [∀ n, Fintype (J₂ n)]
    {d₁ : ∀ n, J₁ n → ℤ} {d₂ : ∀ n, J₂ n → ℤ}
    (h1 : ∀ n j, polyBetti M₁ n j = (Finset.univ.filter fun i₁ : J₁ n ↦ d₁ n i₁ = j).card)
    (h2 : ∀ n j, polyBetti M₂ n j = (Finset.univ.filter fun i₂ : J₂ n ↦ d₂ n i₂ = j).card)
    (hM : ∀ n j, polyBetti M n j = ∑ p : Fin (n + 1),
      ((Finset.univ : Finset (J₁ p.val × J₂ (n - p.val))).filter
        fun q ↦ d₁ p.val q.1 + d₂ (n - p.val) q.2 = j).card) :
    polyBettiSeries M = polyBettiSeries M₁ * polyBettiSeries M₂ := by
  classical
  ext ⟨m, j⟩; rw [AddMonoidAlgebra.coeff_mul, coeff_polyBettiSeries]
  split_ifs with hm
  · lift m to ℕ using hm; rw [Int.toNat_natCast, hM m j]
    have hpair : ∀ p : Fin (m + 1),
        ((Finset.univ : Finset (J₁ p.val × J₂ (m - p.val))).filter
          fun q ↦ d₁ p.val q.1 + d₂ (m - p.val) q.2 = j).card =
        ∑ j₁ ∈ Finset.univ.image (d₁ p.val),
          polyBetti M₁ p.val j₁ * polyBetti M₂ (m - p.val) (j - j₁) := fun p ↦ by
      simp_rw [h1 p.val, h2 (m - p.val), ← Finset.card_product]; rw [← Finset.card_biUnion]
      · congr 1; ext ⟨i₁, i₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Finset.mem_product]
        exact ⟨fun h ↦ ⟨d₁ p.val i₁, ⟨i₁, rfl⟩, rfl, by omega⟩, fun ⟨_, _, rfl, h2'⟩ ↦ by omega⟩
      · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro ⟨i₁, i₂⟩ ha hb
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hab (ha.1.symm.trans hb.1)
    simp_rw [hpair]
    have hcoeff_prod : ∀ a₁ ∈ (polyBettiSeries M₁).coeff.support,
        (polyBettiSeries M₂).coeff.sum (fun a₂ b₂ ↦
          if a₁ + a₂ = ((m : ℤ), j) then (polyBettiSeries M₁).coeff a₁ * b₂ else 0) =
        (polyBettiSeries M₁).coeff a₁ * (polyBettiSeries M₂).coeff (((m : ℤ), j) - a₁) := by
      intro a₁ _; rw [Finsupp.sum]
      by_cases hmem : ((m : ℤ), j) - a₁ ∈ (polyBettiSeries M₂).coeff.support
      · rw [Finset.sum_eq_single (((m : ℤ), j) - a₁)]
        · simp [add_sub_cancel]
        · exact fun _ _ hne ↦ ite_eq_right_iff.mpr fun heq ↦ absurd (eq_sub_of_add_eq' heq) hne
        · exact fun h ↦ absurd hmem h
      · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
        exact Finset.sum_eq_zero fun _ ha₂ ↦
          ite_eq_right_iff.mpr fun heq ↦ absurd ((eq_sub_of_add_eq' heq) ▸ ha₂) hmem
    rw [Finsupp.sum, Finset.sum_congr rfl hcoeff_prod]
    let Tset : Finset (ℤ × ℤ) := Finset.univ.biUnion fun p : Fin (m + 1) ↦
      (Finset.univ.image (d₁ p.val)).image fun j₁ ↦ ((p.val : ℤ), j₁)
    let fterm : ℤ × ℤ → ℕ := fun a₁ ↦
      (polyBettiSeries M₁).coeff a₁ * (polyBettiSeries M₂).coeff (((m : ℤ), j) - a₁)
    have hsum_eq1 : ∑ a₁ ∈ (polyBettiSeries M₁).coeff.support, fterm a₁ =
        ∑ a₁ ∈ Tset, fterm a₁ := by
      refine (Finset.sum_subset Finset.subset_union_left fun a₁ _ ha₁ ↦ by
        simp [fterm, Finsupp.notMem_support_iff.mp ha₁]).trans
        (Finset.sum_subset Finset.subset_union_right fun a₁ _ ha₁ ↦ ?_).symm
      by_contra hne
      have ha1 := left_ne_zero_of_mul hne; have ha2 := right_ne_zero_of_mul hne
      rw [coeff_polyBettiSeries] at ha1 ha2
      split_ifs at ha1 with ha1'
      · split_ifs at ha2 with ha2'
        · simp only [Prod.fst_sub] at ha2'; rw [h1] at ha1
          obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero ha1)
          exact ha₁ (Finset.mem_biUnion.mpr ⟨⟨a₁.1.toNat, by omega⟩, Finset.mem_univ _,
            Finset.mem_image.mpr ⟨a₁.2,
              Finset.mem_image.mpr ⟨i₁, Finset.mem_univ i₁, (Finset.mem_filter.mp hi₁).2⟩,
              Prod.ext (Int.toNat_of_nonneg ha1') rfl⟩⟩)
        · exact ha2 rfl
      · exact ha1 rfl
    rw [hsum_eq1, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.ext_iff.mp h).2)]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      dsimp only [fterm]
      rw [coeff_polyBettiSeries, coeff_polyBettiSeries]
      have h2' : (0 : ℤ) ≤ (m : ℤ) - (p.val : ℤ) := by omega
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, Prod.fst_sub, Prod.snd_sub, h2']
      rw [show ((m : ℤ) - (p.val : ℤ)).toNat = m - p.val by omega]
    · intro p _ q _ hpq; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1; obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hx2
      exact hpq (Fin.ext (Int.ofNat.inj (Prod.ext_iff.mp heq).1.symm))
  · symm; rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun a₁ ha₁ ↦ ?_; rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun a₂ ha₂ ↦ ite_eq_right_iff.mpr fun heq ↦ False.elim ?_
    have ha1 : (polyBettiSeries M₁).coeff a₁ ≠ 0 := Finsupp.mem_support_iff.mp ha₁
    have ha2 : (polyBettiSeries M₂).coeff a₂ ≠ 0 := Finsupp.mem_support_iff.mp ha₂
    rw [coeff_polyBettiSeries] at ha1 ha2
    split_ifs at ha1 with ha1'
    · split_ifs at ha2 with ha2'
      · have hfst := congrArg Prod.fst heq; simp only [Prod.fst_add] at hfst; omega
      · exact ha2 rfl
    · exact ha1 rfl

section TensorResolution

variable {M₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)}
  {M₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)}
  (r₁ : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V₁ k) M₁.grading)
  (r₂ : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade V₂ k) M₂.grading)

private noncomputable abbrev tensorResFam (n : ℕ) (p : Fin (n + 1)) :
    GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k) :=
  tensorGradedObj (r₁.termObj p.val) (r₂.termObj (n - p.val))

private noncomputable abbrev tensorResX (n : ℕ) :
    GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k) :=
  GradedModuleCat.directSumObj (tensorResFam r₁ r₂ n)

private noncomputable def tensorResIncl (n : ℕ) (p : Fin (n + 1)) :
    tensorResFam r₁ r₂ n p ⟶ tensorResX r₁ r₂ n :=
  GradedModuleCat.ofHom
    (DirectSum.lof (MvPolynomial (V₁ ⊕ V₂) k) (Fin (n + 1))
      (fun q ↦ (tensorResFam r₁ r₂ n q).carrier) p)
    (LinearMap.isHomogeneous_def.mpr fun m z hz ↦ by
      rw [add_zero, InternalGrading.directSum_piece]
      exact InternalGrading.lof_mem_directSumPiece
        (fun q ↦ (tensorResFam r₁ r₂ n q).grading) m p ⟨z, hz⟩)

private noncomputable def tensorResInj {n p q : ℕ} (hpq : p + q = n) (x : r₁.X p) (y : r₂.X q) :
    (tensorResX r₁ r₂ n).carrier :=
  let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
  let _ := r₂.addCommGroup q; let _ := r₂.moduleBase q
  (tensorResIncl r₁ r₂ n ⟨p, by omega⟩).hom
    ((eqToIso (show tensorGradedObj (r₁.termObj p) (r₂.termObj q) =
        tensorResFam r₁ r₂ n ⟨p, by omega⟩ by
      simp only [tensorResFam, show n - p = q by omega])).hom.hom (x ⊗ₜ[k] y))

private theorem tensorResInj_zero_left {n p q : ℕ} (hpq : p + q = n) (y : r₂.X q) :
    let _ := r₁.addCommGroup p; tensorResInj r₁ r₂ hpq 0 y = 0 := by
  let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
  let _ := r₂.addCommGroup q; let _ := r₂.moduleBase q
  dsimp only [tensorResInj]; rw [TensorProduct.zero_tmul, map_zero, map_zero]

private theorem tensorResInj_zero_right {n p q : ℕ} (hpq : p + q = n) (x : r₁.X p) :
    let _ := r₂.addCommGroup q; tensorResInj r₁ r₂ hpq x 0 = 0 := by
  let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
  let _ := r₂.addCommGroup q; let _ := r₂.moduleBase q
  dsimp only [tensorResInj]; rw [TensorProduct.tmul_zero, map_zero, map_zero]

private theorem tensorResInj_add_left {n p q : ℕ} (hpq : p + q = n) (x₁ x₂ : r₁.X p) (y : r₂.X q) :
    let _ := r₁.addCommGroup p
    tensorResInj r₁ r₂ hpq (x₁ + x₂) y =
      tensorResInj r₁ r₂ hpq x₁ y + tensorResInj r₁ r₂ hpq x₂ y := by
  let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
  let _ := r₂.addCommGroup q; let _ := r₂.moduleBase q
  dsimp only [tensorResInj]; rw [TensorProduct.add_tmul, map_add, map_add]

private theorem tensorResInj_add_right {n p q : ℕ} (hpq : p + q = n) (x : r₁.X p) (y₁ y₂ : r₂.X q) :
    let _ := r₂.addCommGroup q
    tensorResInj r₁ r₂ hpq x (y₁ + y₂) =
      tensorResInj r₁ r₂ hpq x y₁ + tensorResInj r₁ r₂ hpq x y₂ := by
  let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
  let _ := r₂.addCommGroup q; let _ := r₂.moduleBase q
  dsimp only [tensorResInj]; rw [TensorProduct.tmul_add, map_add, map_add]

private noncomputable def tensorResCompD (n : ℕ) (p : Fin (n + 2)) :
    tensorResFam r₁ r₂ (n + 1) p ⟶ tensorResX r₁ r₂ n :=
  (if hp : 0 < p.val then
      let p' : Fin (n + 1) := ⟨p.val - 1, by omega⟩
      have h1 : p.val = p'.val + 1 := by simp [p']; omega
      have h2 : n + 1 - p.val = n - p'.val := by simp [p']; omega
      (eqToIso (show tensorResFam r₁ r₂ (n + 1) p =
          tensorGradedObj (r₁.termObj (p'.val + 1)) (r₂.termObj (n - p'.val)) by
        rw [tensorResFam, h2, h1])).hom ≫
        tensorGradedHom (r₁.differential p'.val) (𝟙 (r₂.termObj (n - p'.val))) ≫
        tensorResIncl r₁ r₂ n p'
    else 0) +
  (if hq : p.val < n + 1 then
      let p' : Fin (n + 1) := ⟨p.val, hq⟩
      have h2 : n + 1 - p.val = (n - p'.val) + 1 := by simp [p']; omega
      ((-1 : ℤ) ^ p.val) •
        ((eqToIso (show tensorResFam r₁ r₂ (n + 1) p =
            tensorGradedObj (r₁.termObj p'.val) (r₂.termObj ((n - p'.val) + 1)) by
          rw [tensorResFam, h2])).hom ≫
          tensorGradedHom (𝟙 (r₁.termObj p'.val)) (r₂.differential (n - p'.val)) ≫
          tensorResIncl r₁ r₂ n p')
    else 0)

private noncomputable def tensorResToModHom {n : ℕ}
    {B : GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k)}
    (f : ∀ p : Fin (n + 1), tensorResFam r₁ r₂ n p ⟶ B) : tensorResX r₁ r₂ n ⟶ B :=
  GradedModuleCat.ofHom
    (DirectSum.toModule (MvPolynomial (V₁ ⊕ V₂) k) (Fin (n + 1)) B fun p ↦ (f p).hom)
    (LinearMap.isHomogeneous_def.mpr fun m z hz ↦ by
      rw [add_zero]
      exact InternalGrading.toModule_mem_of_mem_directSumPiece
        (fun p ↦ (tensorResFam r₁ r₂ n p).grading) B.grading.piece _
        (fun p u hu ↦ by simpa using (LinearMap.isHomogeneous_def.mp (f p).isHomogeneous) m u hu)
        (by simpa only [GradedModuleCat.directSumObj, InternalGrading.directSum_piece] using hz))

private noncomputable def tensorResD (n : ℕ) : tensorResX r₁ r₂ (n + 1) ⟶ tensorResX r₁ r₂ n :=
  tensorResToModHom r₁ r₂ (tensorResCompD r₁ r₂ n)

private noncomputable def tensorResAug : tensorResX r₁ r₂ 0 ⟶ tensorGradedObj M₁ M₂ :=
  tensorResToModHom r₁ r₂ fun p ↦
    (eqToIso (show tensorResFam r₁ r₂ 0 p =
        tensorGradedObj (r₁.termObj 0) (r₂.termObj 0) by simp [tensorResFam])).hom ≫
      tensorGradedHom r₁.augmentation r₂.augmentation

private theorem eqToIso_hom_symm_hom {A B : GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k)}
    (h : A = B) (w : A) : (eqToIso h.symm).hom.hom ((eqToIso h).hom.hom w) = w := by subst h; rfl

private theorem eqToIso_conj_tensorGradedHom_tmul
    {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    {C : GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k)}
    (hC : C = tensorGradedObj (r₁.termObj a₂) (r₂.termObj b₂))
    {D : GradedModuleCat.{u} (mvPolynomialGrade (V₁ ⊕ V₂) k)}
    {c₁ d₁ : ℕ} (f₁ : r₁.termObj a₁ ⟶ r₁.termObj c₁) (f₂ : r₂.termObj b₁ ⟶ r₂.termObj d₁)
    (f₁' : r₁.termObj a₂ ⟶ r₁.termObj c₁) (f₂' : r₂.termObj b₂ ⟶ r₂.termObj d₁)
    (hf₁ : HEq f₁ f₁') (hf₂ : HEq f₂ f₂')
    (hD : tensorGradedObj (r₁.termObj c₁) (r₂.termObj d₁) = D) (g : D ⟶ tensorResX r₁ r₂ (c₁ + d₁))
    (x : r₁.X a₁) (y : r₂.X b₁)
    (hC' : tensorGradedObj (r₁.termObj a₁) (r₂.termObj b₁) = C) :
    ((eqToIso hC).hom ≫ tensorGradedHom f₁' f₂' ≫ (eqToIso hD).hom ≫ g).hom
        ((eqToIso hC').hom.hom (let _ := r₁.addCommGroup a₁; let _ := r₁.moduleBase a₁
          let _ := r₂.addCommGroup b₁; let _ := r₂.moduleBase b₁; x ⊗ₜ[k] y)) =
      g.hom ((eqToIso hD).hom.hom (let _ := r₁.addCommGroup c₁; let _ := r₁.moduleBase c₁
        let _ := r₂.addCommGroup d₁; let _ := r₂.moduleBase d₁; f₁.hom x ⊗ₜ[k] f₂.hom y)) := by
  subst ha; subst hb; subst hf₁; subst hf₂; subst hC'; subst hD
  let _ := r₁.addCommGroup a₁; let _ := r₁.moduleBase a₁
  let _ := r₂.addCommGroup b₁; let _ := r₂.moduleBase b₁
  simp; rfl

private theorem tensorResAug_inj (hpq : 0 + 0 = 0) (x : r₁.X 0) (y : r₂.X 0) :
    (tensorResAug r₁ r₂).hom (tensorResInj r₁ r₂ hpq x y) = r₁.π x ⊗ₜ[k] r₂.π y := by
  let _ := r₁.addCommGroup 0; let _ := r₁.moduleBase 0
  let _ := r₂.addCommGroup 0; let _ := r₂.moduleBase 0
  have h1 : (tensorResAug r₁ r₂).hom (tensorResInj r₁ r₂ hpq x y) =
      ((eqToIso (show tensorResFam r₁ r₂ 0 ⟨0, by omega⟩ =
          tensorGradedObj (r₁.termObj 0) (r₂.termObj 0) by simp [tensorResFam])).hom ≫
        tensorGradedHom r₁.augmentation r₂.augmentation).hom
        ((eqToIso (show tensorGradedObj (r₁.termObj 0) (r₂.termObj 0) =
          tensorResFam r₁ r₂ 0 ⟨0, by omega⟩ by simp [tensorResFam])).hom.hom (x ⊗ₜ[k] y)) :=
    DirectSum.toModule_lof _ _ _
  rw [h1]; rfl

private theorem tensorResD_inj_zero {n : ℕ} (hpq : 0 + (n + 1) = n + 1)
    (x : r₁.X 0) (y : r₂.X (n + 1)) :
    (tensorResD r₁ r₂ n).hom (tensorResInj r₁ r₂ hpq x y) =
      tensorResInj r₁ r₂ (Nat.zero_add n) x (r₂.d n y) := by
  let _ := r₁.addCommGroup 0; let _ := r₁.moduleBase 0
  let _ := r₂.addCommGroup (n + 1); let _ := r₂.moduleBase (n + 1)
  have heq : tensorGradedObj (r₁.termObj 0) (r₂.termObj (n + 1)) =
      tensorResFam r₁ r₂ (n + 1) ⟨0, by omega⟩ := rfl
  have h1 : (tensorResD r₁ r₂ n).hom (tensorResInj r₁ r₂ hpq x y) =
      (tensorResCompD r₁ r₂ n ⟨0, by omega⟩).hom ((eqToIso heq).hom.hom (x ⊗ₜ[k] y)) :=
    DirectSum.toModule_lof _ _ _
  rw [h1]
  simp only [tensorResCompD, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_lt_succ, pow_zero, one_zsmul,
    zero_add, eqToIso_refl, Iso.refl_hom, Category.id_comp, GradedModuleCat.hom_comp,
    LinearMap.comp_apply, GradedModuleCat.hom_id]
  change (tensorResIncl r₁ r₂ n ⟨0, by omega⟩).hom
    ((tensorGradedHom (𝟙 (r₁.termObj 0)) (r₂.differential n)).hom (x ⊗ₜ[k] y)) = _
  rw [tensorGradedHom_tmul]; rfl

private theorem tensorResCompD_left {n p q : ℕ} (hpq : (p + 1) + q = n + 1)
    (x : r₁.X (p + 1)) (y : r₂.X q)
    (heqF : tensorGradedObj (r₁.termObj (p + 1)) (r₂.termObj q) =
      tensorResFam r₁ r₂ (n + 1) ⟨p + 1, by omega⟩)
    (p' : Fin (n + 1)) (hp' : p'.val = p)
    (hF : tensorResFam r₁ r₂ (n + 1) ⟨p + 1, by omega⟩ =
      tensorGradedObj (r₁.termObj (p'.val + 1)) (r₂.termObj (n - p'.val))) :
    ((eqToIso hF).hom ≫ tensorGradedHom (r₁.differential p'.val) (𝟙 (r₂.termObj (n - p'.val))) ≫
      tensorResIncl r₁ r₂ n p').hom ((eqToIso heqF).hom.hom
        (let _ := r₁.addCommGroup (p + 1); let _ := r₁.moduleBase (p + 1)
         let _ := r₂.addCommGroup q; let _ := r₂.moduleBase q; x ⊗ₜ[k] y)) =
      tensorResInj r₁ r₂ (show p + q = n by omega) (r₁.d p x) y := by
  rcases p' with ⟨p'v, hp'lt⟩; dsimp only at hp'; subst hp'
  have hpn : p'v + q = n := by omega
  subst hpn
  let _ := r₁.addCommGroup (p'v + 1); let _ := r₁.moduleBase (p'v + 1)
  let _ := r₂.addCommGroup q; let _ := r₂.moduleBase q
  have hgen : ∀ (m : ℕ) (hm : q = m)
      (hF' : tensorResFam r₁ r₂ (p'v + q + 1) ⟨p'v + 1, by omega⟩ =
        tensorGradedObj (r₁.termObj (p'v + 1)) (r₂.termObj m))
      (hD : tensorGradedObj (r₁.termObj p'v) (r₂.termObj m) =
        tensorResFam r₁ r₂ (p'v + q) ⟨p'v, hp'lt⟩),
      ((eqToIso hF').hom ≫ tensorGradedHom (r₁.differential p'v) (𝟙 (r₂.termObj m)) ≫
        (eqToIso hD).hom ≫ tensorResIncl r₁ r₂ (p'v + q) ⟨p'v, hp'lt⟩).hom
          ((eqToIso heqF).hom.hom (x ⊗ₜ[k] y)) =
        tensorResInj r₁ r₂ rfl (r₁.d p'v x) y := by
    intro m hm hF' hD; subst hm
    exact eqToIso_conj_tensorGradedHom_tmul r₁ r₂ rfl rfl hF'
      (r₁.differential p'v) (𝟙 (r₂.termObj q))
      (r₁.differential p'v) (𝟙 (r₂.termObj q)) HEq.rfl HEq.rfl hD
      (tensorResIncl r₁ r₂ (p'v + q) ⟨p'v, hp'lt⟩) x y heqF
  simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using
    hgen (p'v + q - p'v) (Nat.add_sub_cancel_left p'v q).symm hF rfl

private theorem tensorResCompD_right {n p q : ℕ} (hpq : p + (q + 1) = n + 1)
    (x : r₁.X p) (y : r₂.X (q + 1)) (hlt : p < n + 1)
    (heqF : tensorGradedObj (r₁.termObj p) (r₂.termObj (q + 1)) =
      tensorResFam r₁ r₂ (n + 1) ⟨p, by omega⟩)
    (hF : tensorResFam r₁ r₂ (n + 1) ⟨p, by omega⟩ =
      tensorGradedObj (r₁.termObj p) (r₂.termObj ((n - p) + 1))) :
    ((eqToIso hF).hom ≫ tensorGradedHom (𝟙 (r₁.termObj p)) (r₂.differential (n - p)) ≫
      tensorResIncl r₁ r₂ n ⟨p, hlt⟩).hom ((eqToIso heqF).hom.hom
        (let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
         let _ := r₂.addCommGroup (q + 1); let _ := r₂.moduleBase (q + 1); x ⊗ₜ[k] y)) =
      tensorResInj r₁ r₂ (show p + q = n by omega) x (r₂.d q y) := by
  have hpn : p + q = n := by omega
  subst hpn
  let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
  let _ := r₂.addCommGroup (q + 1); let _ := r₂.moduleBase (q + 1)
  have hgen : ∀ (m : ℕ) (hm : q = m)
      (hF' : tensorResFam r₁ r₂ (p + q + 1) ⟨p, by omega⟩ =
        tensorGradedObj (r₁.termObj p) (r₂.termObj (m + 1)))
      (hD : tensorGradedObj (r₁.termObj p) (r₂.termObj m) =
        tensorResFam r₁ r₂ (p + q) ⟨p, hlt⟩),
      ((eqToIso hF').hom ≫ tensorGradedHom (𝟙 (r₁.termObj p)) (r₂.differential m) ≫
        (eqToIso hD).hom ≫ tensorResIncl r₁ r₂ (p + q) ⟨p, hlt⟩).hom
          ((eqToIso heqF).hom.hom (x ⊗ₜ[k] y)) =
        tensorResInj r₁ r₂ rfl x (r₂.d q y) := by
    intro m hm hF' hD; subst hm
    exact eqToIso_conj_tensorGradedHom_tmul r₁ r₂ rfl rfl hF'
      (𝟙 (r₁.termObj p)) (r₂.differential q)
      (𝟙 (r₁.termObj p)) (r₂.differential q) HEq.rfl HEq.rfl hD
      (tensorResIncl r₁ r₂ (p + q) ⟨p, hlt⟩) x y heqF
  simpa only [eqToIso_refl, Iso.refl_hom, Category.id_comp] using
    hgen (p + q - p) (Nat.add_sub_cancel_left p q).symm hF rfl

private theorem tensorResD_inj_top {n : ℕ} (hpq : (n + 1) + 0 = n + 1)
    (x : r₁.X (n + 1)) (y : r₂.X 0) :
    (tensorResD r₁ r₂ n).hom (tensorResInj r₁ r₂ hpq x y) =
      tensorResInj r₁ r₂ (Nat.add_zero n) (r₁.d n x) y := by
  let _ := r₁.addCommGroup (n + 1); let _ := r₁.moduleBase (n + 1)
  let _ := r₂.addCommGroup 0; let _ := r₂.moduleBase 0
  have heq : tensorGradedObj (r₁.termObj (n + 1)) (r₂.termObj 0) =
      tensorResFam r₁ r₂ (n + 1) ⟨n + 1, by omega⟩ := by simp only [tensorResFam, Nat.sub_self]
  have h1 : (tensorResD r₁ r₂ n).hom (tensorResInj r₁ r₂ hpq x y) =
      (tensorResCompD r₁ r₂ n ⟨n + 1, by omega⟩).hom ((eqToIso heq).hom.hom (x ⊗ₜ[k] y)) :=
    DirectSum.toModule_lof _ _ _
  rw [h1]; simp only [tensorResCompD, Nat.succ_pos, ↓reduceDIte, Nat.lt_irrefl, add_zero]
  exact tensorResCompD_left r₁ r₂ hpq x y heq ⟨n + 1 - 1, by omega⟩ (Nat.add_sub_cancel n 1) _

private theorem tensorResD_inj_mid {n p q : ℕ} (hpq : (p + 1) + (q + 1) = n + 1)
    (x : r₁.X (p + 1)) (y : r₂.X (q + 1)) :
    (tensorResD r₁ r₂ n).hom (tensorResInj r₁ r₂ hpq x y) =
      tensorResInj r₁ r₂ (show p + (q + 1) = n by omega) (r₁.d p x) y +
        ((-1 : ℤ) ^ (p + 1)) •
          tensorResInj r₁ r₂ (show (p + 1) + q = n by omega) x (r₂.d q y) := by
  let _ := r₁.addCommGroup (p + 1); let _ := r₁.moduleBase (p + 1)
  let _ := r₂.addCommGroup (q + 1); let _ := r₂.moduleBase (q + 1)
  have hlt : p + 1 < n + 1 := by omega
  have heqF : tensorGradedObj (r₁.termObj (p + 1)) (r₂.termObj (q + 1)) =
      tensorResFam r₁ r₂ (n + 1) ⟨p + 1, by omega⟩ := by
    simp only [tensorResFam, show n + 1 - (p + 1) = q + 1 by omega]
  have h1 : (tensorResD r₁ r₂ n).hom (tensorResInj r₁ r₂ hpq x y) =
      (tensorResCompD r₁ r₂ n ⟨p + 1, by omega⟩).hom ((eqToIso heqF).hom.hom (x ⊗ₜ[k] y)) :=
    DirectSum.toModule_lof _ _ _
  rw [h1]
  simp only [tensorResCompD, Nat.succ_pos, ↓reduceDIte, hlt, GradedModuleCat.hom_add,
    LinearMap.add_apply, GradedModuleCat.hom_zsmul, LinearMap.smul_apply]
  exact congrArg₂ (· + ((-1 : ℤ) ^ (p + 1)) • ·)
    (tensorResCompD_left r₁ r₂ hpq x y heqF ⟨p + 1 - 1, by omega⟩ (Nat.add_sub_cancel p 1) _)
    (tensorResCompD_right r₁ r₂ hpq x y hlt heqF _)

private theorem tensorRes_induction (n : ℕ) (P : (tensorResX r₁ r₂ n).carrier → Prop)
    (h0 : P 0) (hadd : ∀ u v, P u → P v → P (u + v))
    (hinj : ∀ (p q : ℕ) (hpq : p + q = n) (x : r₁.X p) (y : r₂.X q),
      P (tensorResInj r₁ r₂ hpq x y)) (z : tensorResX r₁ r₂ n) : P z := by
  induction z using DirectSum.induction_on with
  | zero => exact h0
  | add u v hu hv => exact hadd u v hu hv
  | of p w =>
      rcases p with ⟨p, hp⟩
      let _ := r₁.addCommGroup p; let _ := r₁.moduleBase p
      let _ := r₂.addCommGroup (n - p); let _ := r₂.moduleBase (n - p)
      induction w using TensorProduct.inductionOn with
      | add u v hu hv => rw [map_add]; exact hadd _ _ hu hv
      | tmul x y =>
          have heq : tensorResInj r₁ r₂ (show p + (n - p) = n by omega) x y =
              DirectSum.of (fun i ↦ (tensorResFam r₁ r₂ n i).carrier) ⟨p, hp⟩ (x ⊗ₜ[k] y) := by
            simp [tensorResInj, tensorResIncl, DirectSum.lof_eq_of]
          exact heq ▸ hinj p (n - p) (by omega) x y

private theorem tensorResAug_comp_D (z : tensorResX r₁ r₂ 1) :
    (tensorResAug r₁ r₂).hom ((tensorResD r₁ r₂ 0).hom z) = 0 :=
  tensorRes_induction r₁ r₂ 1 (fun z ↦ (tensorResAug r₁ r₂).hom ((tensorResD r₁ r₂ 0).hom z) = 0)
    (by simp) (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero])
    (fun p q hpq x y ↦ by
      rcases p with _ | p'
      · obtain rfl : q = 1 := by omega
        rw [tensorResD_inj_zero, tensorResAug_inj, r₂.exact_d_π.apply_apply_eq_zero,
          TensorProduct.tmul_zero]
      · obtain rfl : p' = 0 := by omega
        obtain rfl : q = 0 := by omega
        rw [tensorResD_inj_top, tensorResAug_inj, r₁.exact_d_π.apply_apply_eq_zero,
          TensorProduct.zero_tmul]) z

private theorem tensorResD_comp_D (n : ℕ) (z : tensorResX r₁ r₂ (n + 2)) :
    (tensorResD r₁ r₂ n).hom ((tensorResD r₁ r₂ (n + 1)).hom z) = 0 :=
  tensorRes_induction r₁ r₂ (n + 2)
    (fun z ↦ (tensorResD r₁ r₂ n).hom ((tensorResD r₁ r₂ (n + 1)).hom z) = 0)
    (by simp) (fun _ _ hu hv ↦ by rw [map_add, map_add, hu, hv, add_zero])
    (fun p q hpq x y ↦ by
      rcases p with _ | p'
      · obtain rfl : q = n + 2 := by omega
        rw [tensorResD_inj_zero, tensorResD_inj_zero,
          (r₂.exact_d_d n).apply_apply_eq_zero, tensorResInj_zero_right]
      · rcases q with _ | q'
        · obtain rfl : p' = n + 1 := by omega
          rw [tensorResD_inj_top, tensorResD_inj_top,
            (r₁.exact_d_d n).apply_apply_eq_zero, tensorResInj_zero_left]
        · rw [tensorResD_inj_mid r₁ r₂ hpq, map_add, map_zsmul]
          rcases p' with _ | p'' <;> rcases q' with _ | q''
          · obtain rfl : n = 0 := by omega
            rw [tensorResD_inj_zero, tensorResD_inj_top]; simp
          · obtain rfl : q'' + 1 = n := by omega
            rw [tensorResD_inj_zero, tensorResD_inj_mid, (r₂.exact_d_d q'').apply_apply_eq_zero,
              tensorResInj_zero_right, smul_zero, add_zero]; simp
          · obtain rfl : p'' + 1 = n := by omega
            rw [tensorResD_inj_mid, tensorResD_inj_top, (r₁.exact_d_d p'').apply_apply_eq_zero,
              tensorResInj_zero_left, zero_add, ← add_zsmul,
              show (-1 : ℤ) ^ (p'' + 1) + (-1 : ℤ) ^ (p'' + 2) = 0 by rw [pow_succ]; ring,
              zero_zsmul]
          · rw [tensorResD_inj_mid, tensorResD_inj_mid, (r₁.exact_d_d p'').apply_apply_eq_zero,
              tensorResInj_zero_left, zero_add, (r₂.exact_d_d q'').apply_apply_eq_zero,
              tensorResInj_zero_right, smul_zero, add_zero, ← add_zsmul,
              show (-1 : ℤ) ^ (p'' + 1) + (-1 : ℤ) ^ (p'' + 2) = 0 by rw [pow_succ]; ring,
              zero_zsmul]) z

private theorem tensorResExact :
    Function.Surjective (tensorResAug r₁ r₂).hom ∧
      Function.Exact (tensorResD r₁ r₂ 0).hom (tensorResAug r₁ r₂).hom ∧
      ∀ n, Function.Exact (tensorResD r₁ r₂ (n + 1)).hom (tensorResD r₁ r₂ n).hom := by
  obtain ⟨h₁₀, h₁, h₁π, h₁0, h₁s⟩ := exists_contracting_homotopy r₁
  obtain ⟨h₂₀, h₂, h₂π, h₂0, h₂s⟩ := exists_contracting_homotopy r₂
  let _ (p : ℕ) := r₁.addCommGroup p; let _ (p : ℕ) := r₁.moduleBase p
  let _ (q : ℕ) := r₂.addCommGroup q; let _ (q : ℕ) := r₂.moduleBase q
  let H₀ : (tensorGradedObj M₁ M₂).carrier →ₗ[k] (tensorResX r₁ r₂ 0).carrier :=
    ((tensorResIncl r₁ r₂ 0 0).hom.restrictScalars k).comp (TensorProduct.map h₁₀ h₂₀)
  have hsurj : Function.Surjective (tensorResAug r₁ r₂).hom := fun z ↦ ⟨H₀ z, by
    induction z using TensorProduct.inductionOn with
    | add u v hu hv => rw [map_add, map_add, hu, hv]
    | tmul a b =>
        exact (tensorResAug_inj r₁ r₂ rfl (h₁₀ a) (h₂₀ b)).trans (by rw [h₁π, h₂π])⟩
  let compH (n : ℕ) (p : Fin (n + 1)) :
      (tensorResFam r₁ r₂ n p).carrier →ₗ[k] (tensorResX r₁ r₂ (n + 1)).carrier :=
    let t1 : (tensorResFam r₁ r₂ n p).carrier →ₗ[k] (tensorResX r₁ r₂ (n + 1)).carrier :=
      ((tensorResIncl r₁ r₂ (n + 1) ⟨p.val + 1, by omega⟩).hom.restrictScalars k).comp
        (((eqToIso (show tensorGradedObj (r₁.termObj (p.val + 1)) (r₂.termObj (n - p.val)) =
            tensorResFam r₁ r₂ (n + 1) ⟨p.val + 1, by omega⟩ by
          simp only [tensorResFam,
            show n + 1 - (p.val + 1) = n - p.val by omega])).hom.hom.restrictScalars k).comp
          (TensorProduct.map (h₁ p.val) LinearMap.id))
    if hp0 : p.val = 0 then
      t1 + ((tensorResIncl r₁ r₂ (n + 1) ⟨0, by omega⟩).hom.restrictScalars k).comp
        ((TensorProduct.map (h₁₀.comp (r₁.π.restrictScalars k)) (h₂ n)).comp
          ((eqToIso (show tensorResFam r₁ r₂ n p =
              tensorGradedObj (r₁.termObj 0) (r₂.termObj n) by
            simp only [tensorResFam, hp0, Nat.sub_zero])).hom.hom.restrictScalars k))
    else t1
  let H (n : ℕ) : (tensorResX r₁ r₂ n).carrier →ₗ[k] (tensorResX r₁ r₂ (n + 1)).carrier :=
    DirectSum.toModule k (Fin (n + 1)) (tensorResX r₁ r₂ (n + 1)).carrier (compH n)
  have hH_zero : ∀ {n : ℕ} (hpq : 0 + n = n) (x : r₁.X 0) (y : r₂.X n),
      H n (tensorResInj r₁ r₂ hpq x y) =
        tensorResInj r₁ r₂ (show 1 + n = n + 1 by omega) (h₁ 0 x) y +
          tensorResInj r₁ r₂ (Nat.zero_add (n + 1)) (h₁₀ (r₁.π x)) (h₂ n y) := fun {n} _ x y ↦ by
    rw [tensorResInj]; change DirectSum.toModule k _ _ (compH n) (DirectSum.lof k _ _ _ _) = _
    rw [DirectSum.toModule_lof]; simp only [compH, ↓reduceDIte, LinearMap.add_apply,
      LinearMap.comp_apply]; rfl
  have hH_succ : ∀ {n p q : ℕ} (hpq : (p + 1) + q = n) (x : r₁.X (p + 1)) (y : r₂.X q),
      H n (tensorResInj r₁ r₂ hpq x y) =
        tensorResInj r₁ r₂ (show (p + 2) + q = n + 1 by omega) (h₁ (p + 1) x) y := by
    intro n p q hpq x y; obtain rfl : n - (p + 1) = q := by omega
    rw [tensorResInj]; change DirectSum.toModule k _ _ (compH n) (DirectSum.lof k _ _ _ _) = _
    rw [DirectSum.toModule_lof]; simp only [compH, Nat.succ_ne_zero, ↓reduceDIte,
      LinearMap.comp_apply]; rfl
  have hH0 : ∀ z : tensorResX r₁ r₂ 0,
      (tensorResD r₁ r₂ 0).hom (H 0 z) + H₀ ((tensorResAug r₁ r₂).hom z) = z :=
    tensorRes_induction r₁ r₂ 0 _ (by simp)
      (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, map_add, add_add_add_comm, hu, hv])
      fun p q hpq x y ↦ by
        obtain rfl : p = 0 := by omega
        obtain rfl : q = 0 := by omega
        rw [hH_zero hpq, map_add, tensorResD_inj_top, tensorResD_inj_zero, tensorResAug_inj]
        change tensorResInj r₁ r₂ rfl (r₁.d 0 (h₁ 0 x)) y +
            tensorResInj r₁ r₂ rfl (h₁₀ (r₁.π x)) (r₂.d 0 (h₂ 0 y)) +
            tensorResInj r₁ r₂ rfl (h₁₀ (r₁.π x)) (h₂₀ (r₂.π y)) = tensorResInj r₁ r₂ rfl x y
        rw [add_assoc, ← tensorResInj_add_right r₁ r₂ rfl, h₂0,
          ← tensorResInj_add_left r₁ r₂ rfl, h₁0]
  have hHs : ∀ (n : ℕ) (z : tensorResX r₁ r₂ (n + 1)),
      (tensorResD r₁ r₂ (n + 1)).hom (H (n + 1) z) + H n ((tensorResD r₁ r₂ n).hom z) = z := fun n ↦
    tensorRes_induction r₁ r₂ (n + 1) _ (by simp)
      (fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, map_add, add_add_add_comm, hu, hv])
      fun p q hpq x y ↦ by
        rcases p with _ | p'
        · obtain rfl : q = n + 1 := by omega
          rw [hH_zero hpq, map_add, tensorResD_inj_mid, tensorResD_inj_zero,
            tensorResD_inj_zero, hH_zero, show (-1 : ℤ) ^ (0 + 1) = -1 by norm_num, neg_one_zsmul]
          refine (show ∀ a b c d' : (tensorResX r₁ r₂ (n + 1)).carrier,
            a + -b + c + (b + d') = a + (c + d') from fun _ _ _ _ ↦ by abel) _ _ _ _ |>.trans ?_
          rw [← tensorResInj_add_right r₁ r₂ hpq, h₂s, ← tensorResInj_add_left r₁ r₂ hpq, h₁0]
        · rcases q with _ | q'
          · obtain rfl : p' = n := by omega
            rw [hH_succ hpq, tensorResD_inj_top, tensorResD_inj_top]
            rcases p' with _ | p''
            · rw [hH_zero, r₁.exact_d_π.apply_apply_eq_zero, map_zero, tensorResInj_zero_left]
              exact (congrArg (_ + ·) (add_zero _)).trans
                (by rw [← tensorResInj_add_left r₁ r₂ hpq, h₁s])
            · rw [hH_succ, ← tensorResInj_add_left r₁ r₂ hpq, h₁s]
          · rw [hH_succ hpq, tensorResD_inj_mid, tensorResD_inj_mid r₁ r₂ hpq, map_add, map_zsmul,
              hH_succ]
            have hL : H n (tensorResInj r₁ r₂ (show p' + (q' + 1) = n by omega) (r₁.d p' x) y) =
                tensorResInj r₁ r₂ hpq (h₁ p' (r₁.d p' x)) y := by
              rcases p' with _ | p''
              · obtain rfl : q' + 1 = n := by omega
                refine (hH_zero (Nat.zero_add (q' + 1)) (r₁.d 0 x) y).trans ?_
                rw [r₁.exact_d_π.apply_apply_eq_zero, map_zero, tensorResInj_zero_left, add_zero]
              · exact hH_succ (show (p'' + 1) + (q' + 1) = n by omega) _ _
            rw [hL]
            have hsign : (-1 : ℤ) ^ (p' + 2) + (-1 : ℤ) ^ (p' + 1) = 0 := by rw [pow_succ]; ring
            refine (show ∀ a b c : (tensorResX r₁ r₂ (n + 1)).carrier,
              a + (-1 : ℤ) ^ (p' + 2) • c + (b + (-1 : ℤ) ^ (p' + 1) • c) = a + b from
              fun a b c ↦ by
                rw [show a + (-1 : ℤ) ^ (p' + 2) • c + (b + (-1 : ℤ) ^ (p' + 1) • c) =
                  (a + b) + ((-1 : ℤ) ^ (p' + 2) + (-1 : ℤ) ^ (p' + 1)) • c by rw [add_zsmul]; abel,
                  hsign, zero_zsmul, add_zero]) _ _ _ |>.trans ?_
            rw [← tensorResInj_add_left r₁ r₂ hpq, h₁s]
  exact ⟨hsurj,
    fun z ↦ ⟨fun hz ↦ ⟨H 0 z, by have h := hH0 z; rwa [hz, map_zero, add_zero] at h⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ tensorResAug_comp_D r₁ r₂ u⟩,
    fun n z ↦ ⟨fun hz ↦ ⟨H (n + 1) z, by have h := hHs n z; rwa [hz, map_zero, add_zero] at h⟩,
      fun ⟨u, hu⟩ ↦ hu ▸ tensorResD_comp_D r₁ r₂ n u⟩⟩

private theorem tensorResMinimal (hr₁ : r₁.IsMinimal) (hr₂ : r₂.IsMinimal) (n : ℕ)
    (z : tensorResX r₁ r₂ (n + 1)) :
    (tensorResD r₁ r₂ n).hom z ∈
      (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade (V₁ ⊕ V₂) k i) •
        (⊤ : Submodule k (tensorResX r₁ r₂ n)) := by
  let Apos : Submodule k (MvPolynomial (V₁ ⊕ V₂) k) :=
    ⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade (V₁ ⊕ V₂) k i
  let _ (p : ℕ) := r₁.addCommGroup p; let _ (p : ℕ) := r₁.module p
  let _ (p : ℕ) := r₁.moduleBase p; let _ (p : ℕ) := r₁.isScalarTower p
  let _ (q : ℕ) := r₂.addCommGroup q; let _ (q : ℕ) := r₂.module q
  let _ (q : ℕ) := r₂.moduleBase q; let _ (q : ℕ) := r₂.isScalarTower q
  have h1min := GradedProjectiveResolution.isMinimal_iff.mp hr₁
  have h2min := GradedProjectiveResolution.isMinimal_iff.mp hr₂
  have hsmul1 : ∀ {p q : ℕ} (hpq : p + q = n) (x : r₁.X p) (y : r₂.X q),
      x ∈ (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V₁ k i) • (⊤ : Submodule k (r₁.X p)) →
      tensorResInj r₁ r₂ hpq x y ∈ Apos • (⊤ : Submodule k (tensorResX r₁ r₂ n)) :=
    fun {p q} hpq x y hx ↦ Submodule.smul_induction_on hx (fun a ha u _ ↦ by
      have ha' : MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] 1) ∈ Apos := by
        have hmem := (iSup₂_le fun i hi x hx ↦ Submodule.mem_iSup_of_mem i
          (Submodule.mem_iSup_of_mem hi (rename_mem_mvPolynomialGrade Sum.inl hx)) :
          (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V₁ k i) ≤
            Apos.comap (MvPolynomial.rename Sum.inl).toLinearMap) ha
        rwa [Submodule.mem_comap, AlgHom.toLinearMap_apply,
          ← mul_one (MvPolynomial.rename Sum.inl a),
          ← map_one (MvPolynomial.rename Sum.inr), ← tensorEquivSum_tmul] at hmem
      have heq : tensorResInj r₁ r₂ hpq (a • u) y =
          (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] 1)) • tensorResInj r₁ r₂ hpq u y := by
        dsimp only [tensorResInj]
        rw [show (a • u) ⊗ₜ[k] y = (MvPolynomial.tensorEquivSum k V₁ V₂ k (a ⊗ₜ[k] 1)) • (u ⊗ₜ[k] y)
          by rw [tensorModuleOfSum_smul_tmul (V₁ := V₁) (V₂ := V₂) a 1 u y, one_smul],
          map_smul, map_smul]
      rw [heq]; exact Submodule.smul_mem_smul ha' Submodule.mem_top)
      (fun _ _ hu hv ↦ by rw [tensorResInj_add_left]; exact Submodule.add_mem _ hu hv)
  have hsmul2 : ∀ {p q : ℕ} (hpq : p + q = n) (x : r₁.X p) (y : r₂.X q),
      y ∈ (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V₂ k i) • (⊤ : Submodule k (r₂.X q)) →
      tensorResInj r₁ r₂ hpq x y ∈ Apos • (⊤ : Submodule k (tensorResX r₁ r₂ n)) :=
    fun {p q} hpq x y hy ↦ Submodule.smul_induction_on hy (fun b hb v _ ↦ by
      have hb' : MvPolynomial.tensorEquivSum k V₁ V₂ k (1 ⊗ₜ[k] b) ∈ Apos := by
        have hmem := (iSup₂_le fun i hi y hy ↦ Submodule.mem_iSup_of_mem i
          (Submodule.mem_iSup_of_mem hi (rename_mem_mvPolynomialGrade Sum.inr hy)) :
          (⨆ (i : ℤ) (_ : 0 < i), mvPolynomialGrade V₂ k i) ≤
            Apos.comap (MvPolynomial.rename Sum.inr).toLinearMap) hb
        rwa [Submodule.mem_comap, AlgHom.toLinearMap_apply,
          ← one_mul (MvPolynomial.rename Sum.inr b),
          ← map_one (MvPolynomial.rename Sum.inl), ← tensorEquivSum_tmul] at hmem
      have heq : tensorResInj r₁ r₂ hpq x (b • v) =
          (MvPolynomial.tensorEquivSum k V₁ V₂ k (1 ⊗ₜ[k] b)) • tensorResInj r₁ r₂ hpq x v := by
        dsimp only [tensorResInj]
        rw [show x ⊗ₜ[k] (b • v) = (MvPolynomial.tensorEquivSum k V₁ V₂ k (1 ⊗ₜ[k] b)) • (x ⊗ₜ[k] v)
          by rw [tensorModuleOfSum_smul_tmul (V₁ := V₁) (V₂ := V₂) 1 b x v, one_smul],
          map_smul, map_smul]
      rw [heq]; exact Submodule.smul_mem_smul hb' Submodule.mem_top)
      (fun _ _ hu hv ↦ by rw [tensorResInj_add_right]; exact Submodule.add_mem _ hu hv)
  exact tensorRes_induction r₁ r₂ (n + 1)
    (fun w ↦ (tensorResD r₁ r₂ n).hom w ∈ Apos • (⊤ : Submodule k (tensorResX r₁ r₂ n)))
    (by simp) (fun _ _ hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
    (fun p q hpq x y ↦ by
      rcases p with _ | p'
      · obtain rfl : q = n + 1 := by omega
        rw [tensorResD_inj_zero]; exact hsmul2 _ x _ (h2min n y)
      · rcases q with _ | q'
        · obtain rfl : p' = n := by omega
          rw [tensorResD_inj_top]; exact hsmul1 _ _ y (h1min p' x)
        · rw [tensorResD_inj_mid r₁ r₂ hpq]
          exact Submodule.add_mem _ (hsmul1 _ _ y (h1min p' x))
            (zsmul_mem (hsmul2 _ x _ (h2min q' y)) _)) z

end TensorResolution

/-- **Bigraded Künneth formula for external tensor products**: the bigraded Betti series of the
external tensor product `tensorGradedObj M₁ M₂` equals the convolution product
`polyBettiSeries M₁ * polyBettiSeries M₂`. -/
public theorem polyBettiSeries_tensorGradedObj [Finite V₁] [Finite V₂]
    (M₁ : GradedModuleCat.{u} (mvPolynomialGrade V₁ k)) [Module.Finite (MvPolynomial V₁ k) M₁]
    (M₂ : GradedModuleCat.{u} (mvPolynomialGrade V₂ k)) [Module.Finite (MvPolynomial V₂ k) M₂]
    [Module.Finite (MvPolynomial (V₁ ⊕ V₂) k) (tensorGradedObj M₁ M₂)] :
    polyBettiSeries (tensorGradedObj M₁ M₂) = polyBettiSeries M₁ * polyBettiSeries M₂ := by
  classical
  obtain ⟨J₁, hJ₁, d₁, r₁, hr₁, hiso₁⟩ := exists_minimal_free_resolution M₁
  obtain ⟨J₂, hJ₂, d₂, r₂, hr₂, hiso₂⟩ := exists_minimal_free_resolution M₂
  obtain ⟨hsurj, hex0, hexS⟩ := tensorResExact r₁ r₂
  let J (n : ℕ) : Type u := Σ p : Fin (n + 1), J₁ p.val × J₂ (n - p.val)
  let d (n : ℕ) : J n → ℤ := fun ⟨p, i₁, i₂⟩ ↦ d₁ p.val i₁ + d₂ (n - p.val) i₂
  have hisoX (n : ℕ) : Nonempty (tensorResX r₁ r₂ n ≅
      GradedModuleCat.free (mvPolynomialGrade (V₁ ⊕ V₂) k) (d n)) :=
    ⟨directSum_free_iso_sigma fun p : Fin (n + 1) ↦
      tensorGradedIso (hiso₁ p.val).some (hiso₂ (n - p.val)).some ≪≫
        tensorFreeIso (d₁ p.val) (d₂ (n - p.val))⟩
  let r : GradedProjectiveResolution.{u, u, u, u} (mvPolynomialGrade (V₁ ⊕ V₂) k)
      (tensorGradedObj M₁ M₂).grading :=
    { X := fun n ↦ (tensorResX r₁ r₂ n).carrier
      addCommGroup := fun n ↦ (tensorResX r₁ r₂ n).isAddCommGroup
      module := fun n ↦ (tensorResX r₁ r₂ n).isModule
      moduleBase := fun n ↦ (tensorResX r₁ r₂ n).isModuleBase
      isScalarTower := fun n ↦ (tensorResX r₁ r₂ n).isScalarTower
      grading := fun n ↦ (tensorResX r₁ r₂ n).grading
      gradedSMul := fun n ↦ (tensorResX r₁ r₂ n).gradedSMul
      projective := fun n ↦ by
        have : Module.Projective (MvPolynomial (V₁ ⊕ V₂) k)
            (GradedModuleCat.free (mvPolynomialGrade (V₁ ⊕ V₂) k) (d n)) :=
          Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
        let e := (hisoX n).some
        exact Module.Projective.of_equiv (LinearEquiv.ofLinearMap e.inv.hom e.hom.hom
          (congrArg GradedModuleCat.Hom.hom e.hom_inv_id)
          (congrArg GradedModuleCat.Hom.hom e.inv_hom_id))
      d := fun n ↦ (tensorResD r₁ r₂ n).hom, π := (tensorResAug r₁ r₂).hom
      isHomogeneous_d := fun n ↦ (tensorResD r₁ r₂ n).isHomogeneous
      isHomogeneous_π := (tensorResAug r₁ r₂).isHomogeneous
      surjective_π := hsurj, exact_d_π := hex0, exact_d_d := hexS }
  have hr_min : r.IsMinimal :=
    GradedProjectiveResolution.isMinimal_iff.mpr fun n ↦ tensorResMinimal r₁ r₂ hr₁ hr₂ n
  refine polyBettiSeries_eq_mul_of_free_card M₁ M₂ (tensorGradedObj M₁ M₂)
    (fun n j ↦ polyBetti_eq_card_of_minimal_free hr₁ (hiso₁ n).some j)
    (fun n j ↦ polyBetti_eq_card_of_minimal_free hr₂ (hiso₂ n).some j) fun n j ↦ ?_
  rw [polyBetti_eq_card_of_minimal_free hr_min (hisoX n).some j, ← Finset.card_sigma]
  congr 1; ext ⟨p, i₁, i₂⟩
  rw [Finset.mem_filter, Finset.mem_sigma]; simp [d]

end TensorResolutionKunneth

end TauCeti
