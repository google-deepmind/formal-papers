module

public import PaperLib.LinearAlgebra.AffineSpace.SimplexChart
public import PaperLib.Order.Lattice.OrthomodularPoset.Compatibility
public import Mathlib.Analysis.Convex.Extreme

/-!
# Convex Affine Homeomorphisms, OMP State Spaces, and Product Simplex Realizations

This module develops convex affine homeomorphisms, standard simplex charts onto geometric
simplices, compact convex state spaces of orthomodular posets, and the product simplex
decomposition theorem:

1. **Convex affine homeomorphisms & simplices (`PaperLib.Convex.AffineHomeomorph`,
   `PaperLib.Affine.Simplex.stdSimplexAffineHomeomorph`)**:
   Affine homeomorphisms preserving convex combinations and `Set.extremePoints ℝ`, and the
   canonical affine homeomorphism from the `Convexity.StdSimplex ℝ (Fin (n + 1))` weight-range
   onto `K.closedSimplex`.
2. **States, compactness & product simplex theorems (`PaperLib.OrthomodularPoset.IsState`,
   `PaperLib.OrthomodularPoset.stateSpace`)**:
   Elementary state identities, pullback (`PaperLib.OrthoposetIso.stateSpaceAffineHomeomorph`),
   convexity, Tychonoff compactness (`PaperLib.OrthomodularPoset.isCompact_stateSpace`), the
   product simplex theorem (`PaperLib.OrthomodularPoset.piStateSpaceAffineHomeomorphStdSimplex`,
   `PaperLib.OrthomodularPoset.piStateSpaceAffineHomeomorphSimplex`), and
   `PaperLib.OrthomodularPoset.stateSpace_bool`.

## Main declarations

- `PaperLib.Convex.AffineHomeomorph`, `PaperLib.Convex.AffineHomeomorph.ofConvex`,
  `PaperLib.Convex.AffineHomeomorph.mem_extremePoints_iff`
- `PaperLib.Affine.Simplex.stdSimplexAffineHomeomorph`
- `PaperLib.OrthomodularPoset.IsState`, `PaperLib.OrthomodularPoset.stateSpace`,
  `PaperLib.OrthomodularPoset.IsState.finset_orth_lub_sum`,
  `PaperLib.OrthomodularPoset.convex_stateSpace`, `PaperLib.OrthomodularPoset.isCompact_stateSpace`
- `PaperLib.OrthoposetIso.stateSpaceAffineHomeomorph`,
  `PaperLib.OrthomodularPoset.piStateSpaceAffineHomeomorphStdSimplex`,
  `PaperLib.OrthomodularPoset.piStateSpaceAffineHomeomorphSimplex`,
  `PaperLib.OrthomodularPoset.stateSpace_bool`,
  `PaperLib.OrthomodularPoset.piBoolStateSpaceAffineHomeomorphSimplex`

## References

* Dominika Burešová, Pavel Pták, *Quantum Logics that are Symmetric-difference-closed*,
  arXiv:2401.13651 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section ConvexAffineHomeomorph
namespace Convex

/-- A **convex affine homeomorphism** between subsets `C ⊆ E` and `D ⊆ F` of real topological
vector spaces is a homeomorphism whose forward and inverse maps preserve convex combinations. -/
structure AffineHomeomorph {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (C : Set E) (D : Set F)
    extends C ≃ₜ D where
  /-- Forward preservation of convex combinations in `C`. -/
  map_combo' : ∀ (x y : C) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ hx : a • (x : E) + b • (y : E) ∈ C,
      (toFun ⟨a • (x : E) + b • (y : E), hx⟩ : F) = a • (toFun x : F) + b • (toFun y : F)
  /-- Inverse preservation of convex combinations in `D`. -/
  symm_map_combo' : ∀ (u v : D) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∀ hu : a • (u : F) + b • (v : F) ∈ D,
      (invFun ⟨a • (u : F) + b • (v : F), hu⟩ : E) = a • (invFun u : E) + b • (invFun v : E)

namespace AffineHomeomorph
variable {E F G : Type*}
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
  [AddCommGroup G] [Module ℝ G] [TopologicalSpace G] {C : Set E} {D : Set F} {K : Set G}

/-- `EquivLike` coercion on `Convex.AffineHomeomorph`. -/
@[instance_reducible]
instance instEquivLike : EquivLike (AffineHomeomorph C D) C D where
  coe f := f.toHomeomorph; inv f := f.toHomeomorph.symm
  left_inv f := f.toHomeomorph.left_inv; right_inv f := f.toHomeomorph.right_inv
  coe_injective' f g h _ := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp, grind =] theorem coe_toHomeomorph (f : AffineHomeomorph C D) : ⇑f.toHomeomorph = f := rfl

/-- Extensionality for convex affine homeomorphisms. -/
@[ext] theorem ext {f g : AffineHomeomorph C D} (h : ∀ x : C, f x = g x) : f = g :=
  DFunLike.ext f g h

variable (C) in
/-- Identity affine homeomorphism on a subset `C`. -/
def refl : AffineHomeomorph C C where
  toHomeomorph := Homeomorph.refl C
  map_combo' _ _ _ _ _ _ _ _ := rfl; symm_map_combo' _ _ _ _ _ _ _ _ := rfl

@[simp, grind =] theorem refl_apply (x : C) : refl C x = x := by
  dsimp only [refl]; rfl

/-- Inverse of an affine homeomorphism. -/
def symm (f : AffineHomeomorph C D) : AffineHomeomorph D C where
  toHomeomorph := f.toHomeomorph.symm
  map_combo' := f.symm_map_combo'; symm_map_combo' := f.map_combo'

/-- Composition of two affine homeomorphisms. -/
def trans (f : AffineHomeomorph C D) (g : AffineHomeomorph D K) : AffineHomeomorph C K where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  map_combo' x y a b ha hb hab hx := by
    change (g (f ⟨a • (x : E) + b • (y : E), hx⟩) : G) = _
    have hfx := f.map_combo' x y a b ha hb hab hx
    have hmem : a • (f x : F) + b • (f y : F) ∈ D :=
      hfx ▸ (f ⟨a • (x : E) + b • (y : E), hx⟩).property
    rw [show f ⟨a • (x : E) + b • (y : E), hx⟩ = ⟨a • (f x : F) + b • (f y : F), hmem⟩ from
      Subtype.ext hfx]
    exact g.map_combo' (f x) (f y) a b ha hb hab hmem
  symm_map_combo' u v a b ha hb hab hu := by
    change (f.symm (g.symm ⟨a • (u : G) + b • (v : G), hu⟩) : E) = _
    have hgu := g.symm_map_combo' u v a b ha hb hab hu
    have hmem : a • (g.symm u : F) + b • (g.symm v : F) ∈ D :=
      hgu ▸ (g.symm ⟨a • (u : G) + b • (v : G), hu⟩).property
    rw [show g.symm ⟨a • (u : G) + b • (v : G), hu⟩ =
        ⟨a • (g.symm u : F) + b • (g.symm v : F), hmem⟩ from Subtype.ext hgu]
    exact f.symm_map_combo' (g.symm u) (g.symm v) a b ha hb hab hmem

@[simp, grind =] theorem trans_apply (f : AffineHomeomorph C D) (g : AffineHomeomorph D K)
    (x : C) : (f.trans g) x = g (f x) := by
  dsimp only [trans]; rfl

@[simp, grind =] theorem apply_symm_apply (f : AffineHomeomorph C D) (y : D) :
    f (f.symm y) = y := f.toHomeomorph.apply_symm_apply y

@[simp, grind =] theorem symm_apply_apply (f : AffineHomeomorph C D) (x : C) :
    f.symm (f x) = x := f.toHomeomorph.symm_apply_apply x

/-- Forward preservation of convex combinations under an `AffineHomeomorph`. -/
theorem map_combo (f : AffineHomeomorph C D) (x y : C) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : a • (x : E) + b • (y : E) ∈ C) :
    (f ⟨a • (x : E) + b • (y : E), hx⟩ : F) = a • (f x : F) + b • (f y : F) :=
  f.map_combo' x y a b ha hb hab hx

/-- Inverse preservation of convex combinations under an `AffineHomeomorph`. -/
theorem symm_map_combo (f : AffineHomeomorph C D) (u v : D) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hu : a • (u : F) + b • (v : F) ∈ D) :
    (f.symm ⟨a • (u : F) + b • (v : F), hu⟩ : E) = a • (f.symm u : E) + b • (f.symm v : E) :=
  f.symm_map_combo' u v a b ha hb hab hu

/-- Constructs an `AffineHomeomorph` on a convex domain `C` from forward convex-combination
preservation alone, deriving inverse convex-combination preservation automatically. -/
def ofConvex (hC : Convex ℝ C) (e : C ≃ₜ D)
    (hmap : ∀ (x y : C) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ hx : a • (x : E) + b • (y : E) ∈ C,
        (e ⟨a • (x : E) + b • (y : E), hx⟩ : F) = a • (e x : F) + b • (e y : F)) :
    AffineHomeomorph C D where
  toHomeomorph := e; map_combo' := hmap
  symm_map_combo' u v a b ha hb hab hu := by
    have hx := hC (e.symm u).property (e.symm v).property ha hb hab
    have he_eq : e ⟨a • ((e.symm u : C) : E) + b • ((e.symm v : C) : E), hx⟩ =
        ⟨a • (u : F) + b • (v : F), hu⟩ :=
      Subtype.ext (by
        simpa only [Homeomorph.apply_symm_apply] using hmap (e.symm u) (e.symm v) a b ha hb hab hx)
    have hback := congrArg e.symm he_eq
    rw [e.symm_apply_apply] at hback; exact congrArg Subtype.val hback.symm

@[simp, grind =] theorem ofConvex_apply (hC : Convex ℝ C) (e : C ≃ₜ D)
    (hmap : ∀ (x y : C) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
      ∀ hx : a • (x : E) + b • (y : E) ∈ C,
        (e ⟨a • (x : E) + b • (y : E), hx⟩ : F) = a • (e x : F) + b • (e y : F))
    (x : C) : ofConvex hC e hmap x = e x := by
  dsimp only [ofConvex]; rfl

private lemma mem_extremePoints_forward {E' F' : Type*}
    [AddCommGroup E'] [Module ℝ E'] [TopologicalSpace E']
    [AddCommGroup F'] [Module ℝ F'] [TopologicalSpace F']
    {C' : Set E'} {D' : Set F'} (g : AffineHomeomorph C' D') (z : C')
    (hgz : (g z : F') ∈ D'.extremePoints ℝ) : (z : E') ∈ C'.extremePoints ℝ := by
  refine ⟨z.property, fun x₁ hx₁ x₂ hx₂ hz ↦ ?_⟩
  rcases hz with ⟨a, b, ha, hb, hab, hcomb⟩
  have hx_mem : a • x₁ + b • x₂ ∈ C' := hcomb ▸ z.property
  have hgz_eq : (g z : F') = a • (g ⟨x₁, hx₁⟩ : F') + b • (g ⟨x₂, hx₂⟩ : F') := by
    rw [show z = ⟨a • x₁ + b • x₂, hx_mem⟩ from Subtype.ext hcomb.symm]
    exact g.map_combo ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ ha.le hb.le hab hx_mem
  have hfx₁ : (g ⟨x₁, hx₁⟩ : F') = (g z : F') :=
    hgz.2 (g ⟨x₁, hx₁⟩).property (g ⟨x₂, hx₂⟩).property ⟨a, b, ha, hb, hab, hgz_eq.symm⟩
  exact congrArg Subtype.val (EquivLike.injective g (Subtype.ext hfx₁))

/-- Convex affine homeomorphisms preserve extreme points. -/
@[simp] theorem mem_extremePoints_iff (f : AffineHomeomorph C D) (x : C) :
    (f x : F) ∈ D.extremePoints ℝ ↔ (x : E) ∈ C.extremePoints ℝ :=
  ⟨mem_extremePoints_forward f x, fun hx ↦
    mem_extremePoints_forward f.symm (f x) (by simpa only [symm_apply_apply] using hx)⟩

end AffineHomeomorph

end Convex

namespace Affine.Simplex

/-- The canonical barycentric equivalence `K.barycentricEquiv` upgrades to a convex affine
homeomorphism from the `Convexity.StdSimplex ℝ (Fin (n + 1))` weight-range onto
`K.closedSimplex`. -/
noncomputable def stdSimplexAffineHomeomorph {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {n : ℕ} (K : _root_.Affine.Simplex ℝ E n) :
    Convex.AffineHomeomorph
      (Set.range (fun w : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ (w.weights : Fin (n + 1) → ℝ)))
      K.closedSimplex :=
  let S :=
    Set.range (fun w : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ (w.weights : Fin (n + 1) → ℝ))
  have hmem_iff : ∀ {f : Fin (n + 1) → ℝ}, f ∈ S ↔ (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 :=
    fun {f} ↦ by
      dsimp only [S]
      rw [Convexity.StdSimplex.range_toFun_comp_weights]
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  have hconvex : Convex ℝ S := fun f hf g hg a b ha hb hab ↦ by
    rw [hmem_iff] at hf hg ⊢
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hf.1 i)) (mul_nonneg hb (hg.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hf.2, hg.2, mul_one, mul_one, hab]
  have hclosed : IsClosed S := by
    have hset : S = (⋂ i : Fin (n + 1), {f : Fin (n + 1) → ℝ | 0 ≤ f i}) ∩
        {f : Fin (n + 1) → ℝ | ∑ i, f i = 1} := by
      ext f
      simp only [hmem_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hset]
    exact (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i)
        continuous_const)
  have hsub : S ⊆ Set.pi Set.univ fun _ : Fin (n + 1) ↦ Set.Icc (0 : ℝ) 1 := by
    intro f hf i _
    have ⟨h0, hsum⟩ := hmem_iff.mp hf
    refine ⟨h0 i, ?_⟩
    calc f i ≤ ∑ j : Fin (n + 1), f j :=
          Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
      _ = 1 := hsum
  let hcomp : CompactSpace S := isCompact_iff_compactSpace.mp
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub)
  let eEquiv : S ≃ K.closedSimplex :=
    { toFun := fun α ↦ K.barycentricEquiv ⟨α.val, hmem_iff.mp α.property⟩
      invFun := fun y ↦ ⟨(K.barycentricEquiv.symm y).val, hmem_iff.mpr
          (K.barycentricEquiv.symm y).property⟩
      left_inv := fun α ↦ Subtype.ext (congrArg
        (Subtype.val : {f : Fin (n + 1) → ℝ // (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1} → Fin (n + 1) → ℝ)
        (K.barycentricEquiv.symm_apply_apply ⟨α.val, hmem_iff.mp α.property⟩))
      right_inv := fun y ↦ K.barycentricEquiv.apply_symm_apply y }
  let hcont_val : Continuous fun α : S ↦
      ∑ i : Fin (n + 1), (α : Fin (n + 1) → ℝ) i • K.points i :=
    continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const
  let hcont : Continuous eEquiv := Continuous.subtype_mk
    (by simpa only [eEquiv, _root_.Affine.Simplex.barycentricEquiv_apply_coe] using hcont_val) _
  let eHomeo : S ≃ₜ K.closedSimplex :=
    @Continuous.homeoOfEquivCompactToT2 _ _ _ _ hcomp _ eEquiv hcont
  Convex.AffineHomeomorph.ofConvex hconvex eHomeo
    fun x y a b _ _ _ hx ↦ by
      change (K.barycentricEquiv ⟨a • (x : Fin (n + 1) → ℝ) + b • (y : Fin (n + 1) → ℝ),
          hmem_iff.mp hx⟩ : E) =
        a • (K.barycentricEquiv ⟨x.val, hmem_iff.mp x.property⟩ : E) +
          b • (K.barycentricEquiv ⟨y.val, hmem_iff.mp y.property⟩ : E)
      simp only [_root_.Affine.Simplex.barycentricEquiv_apply_coe, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

@[simp, grind =] theorem stdSimplexAffineHomeomorph_apply_coe {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {n : ℕ} (K : _root_.Affine.Simplex ℝ E n)
    (α : Set.range
      (fun w : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ (w.weights : Fin (n + 1) → ℝ))) :
    (stdSimplexAffineHomeomorph K α : E) = ∑ i, (α : Fin (n + 1) → ℝ) i • K.points i := by
  dsimp only [stdSimplexAffineHomeomorph]; rfl

end Affine.Simplex
end ConvexAffineHomeomorph

section StateSpaceSection
namespace OrthomodularPoset
section StateAPI
variable {P : Type*} [OrthomodularPoset P]

/-- A **state** on an orthomodular poset `P` is a normalized, nonnegative, finitely orthogonal-
additive function `P → ℝ`. -/
def IsState (s : P → ℝ) : Prop :=
  (∀ x : P, 0 ≤ s x) ∧ s ⊤ = 1 ∧
    ∀ ⦃x y : P⦄, Orthoposet.Orthogonal x y → ∀ ⦃z : P⦄, IsLUB {x, y} z → s z = s x + s y

/-- Definitional unfolding of `OrthomodularPoset.IsState`. -/
lemma isState_def (s : P → ℝ) :
    IsState s = ((∀ x : P, 0 ≤ s x) ∧ s ⊤ = 1 ∧
      ∀ ⦃x y : P⦄, Orthoposet.Orthogonal x y → ∀ ⦃z : P⦄, IsLUB {x, y} z → s z = s x + s y) := by
  dsimp only [IsState]

/-- Characterization of `PaperLib.OrthomodularPoset.IsState` using
`OrthomodularPoset.orthJoin`. -/
theorem isState_iff_orthJoin {s : P → ℝ} :
    IsState s ↔ (∀ x : P, 0 ≤ s x) ∧ s ⊤ = 1 ∧
      ∀ ⦃x y : P⦄ (hxy : Orthoposet.Orthogonal x y),
        s (OrthomodularPoset.orthJoin hxy) = s x + s y := by
  refine ⟨fun ⟨h0, h1, hadd⟩ ↦
      ⟨h0, h1, fun x y hxy ↦ hadd hxy (OrthomodularPoset.isLUB_orthJoin hxy)⟩,
    fun ⟨h0, h1, hadd⟩ ↦ ⟨h0, h1, fun x y hxy z hz ↦ ?_⟩⟩
  rw [OrthomodularPoset.eq_orthJoin_of_isLUB hxy hz]; exact hadd hxy

namespace IsState

/-- A state is nonnegative everywhere. -/
theorem nonneg {s : P → ℝ} (hs : IsState s) (x : P) : 0 ≤ s x := hs.1 x

/-- A state maps `⊤` to `1`. -/
theorem apply_top {s : P → ℝ} (hs : IsState s) : s ⊤ = 1 := hs.2.1

/-- A state is additive across least upper bounds of orthogonal pairs. -/
theorem apply_isLUB {s : P → ℝ} (hs : IsState s) {x y z : P} (hxy : Orthoposet.Orthogonal x y)
    (hz : IsLUB {x, y} z) : s z = s x + s y := hs.2.2 hxy hz

/-- A state is additive on `OrthomodularPoset.orthJoin`. -/
theorem apply_orthJoin {s : P → ℝ} (hs : IsState s) {x y : P} (hxy : Orthoposet.Orthogonal x y) :
    s (OrthomodularPoset.orthJoin hxy) = s x + s y :=
  hs.apply_isLUB hxy (OrthomodularPoset.isLUB_orthJoin hxy)

/-- Every state assigns `0` to `⊥`. -/
theorem apply_bot {s : P → ℝ} (hs : IsState s) : s ⊥ = 0 := by
  have hadd := hs.apply_orthJoin (Orthoposet.orthogonal_bot_left (⊤ : P))
  rw [OrthomodularPoset.orthJoin_bot_left] at hadd; linarith

/-- Every state satisfies `s xᶜ = 1 - s x`. -/
theorem apply_compl {s : P → ℝ} (hs : IsState s) (x : P) : s xᶜ = 1 - s x := by
  have hadd := hs.apply_orthJoin (Orthoposet.orthogonal_self_compl x)
  rw [OrthomodularPoset.orthJoin_self_compl, hs.apply_top] at hadd; linarith

/-- Every state is order-preserving. -/
theorem mono {s : P → ℝ} (hs : IsState s) {x y : P} (hxy : x ≤ y) : s x ≤ s y := by
  obtain ⟨d, hdx, hd_lub⟩ := OrthomodularPoset.orthomodular_exists hxy
  linarith [hs.apply_isLUB hdx hd_lub, hs.nonneg d]

/-- Every state is bounded above by `1`. -/
theorem le_one {s : P → ℝ} (hs : IsState s) (x : P) : s x ≤ 1 := by
  simpa only [hs.apply_top] using hs.mono (le_top : x ≤ ⊤)

/-- Every state takes values in `[0, 1]`. -/
theorem mem_Icc {s : P → ℝ} (hs : IsState s) (x : P) : s x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hs.nonneg x, hs.le_one x⟩

private lemma exists_finset_orth_lub_aux {ι : Type*} (t : Finset ι) (f : ι → P)
    (horth : (t : Set ι).Pairwise fun i j ↦ Orthoposet.Orthogonal (f i) (f j)) :
    ∃ z : P, IsLUB (f '' (t : Set ι)) z := by
  classical
  have hs : ((t.image f : Finset P) : Set P).Pairwise Orthoposet.Orthogonal := by
    rintro x hx y hy hxy
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨i, hi, rfl⟩ := hx; obtain ⟨j, hj, rfl⟩ := hy
    exact horth hi hj fun hij ↦ hxy (by rw [hij])
  simpa only [Finset.coe_image] using
    Orthoposet.exists_isLUB_finset_of_pairwise_orthogonal
      OrthomodularPoset.exists_isLUB_of_orthogonal hs

/-- Every state is additive over least upper bounds of finite pairwise-orthogonal families. -/
theorem finset_orth_lub_sum {s : P → ℝ} (hs : IsState s) {ι : Type*} (t : Finset ι)
    (f : ι → P) (horth : (t : Set ι).Pairwise fun i j ↦ Orthoposet.Orthogonal (f i) (f j))
    {z : P} (hz : IsLUB (f '' (t : Set ι)) z) : s z = ∑ i ∈ t, s (f i) := by
  classical
  induction t using Finset.induction_on generalizing z with
  | empty => have hzbot : z = ⊥ := hz.unique (by simp); simp [hzbot, hs.apply_bot]
  | insert a t ha ih =>
    have ht_orth : (t : Set ι).Pairwise fun i j ↦ Orthoposet.Orthogonal (f i) (f j) :=
      horth.mono (by simp)
    obtain ⟨w, hw⟩ := exists_finset_orth_lub_aux t f ht_orth
    have haw : Orthoposet.Orthogonal (f a) w :=
      Orthoposet.le_compl_iff_le_compl.mp (hw.2 (by
        rintro _ ⟨j, hj, rfl⟩
        exact horth (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj))
          (Finset.mem_coe.mpr (Finset.mem_insert_self a t)) (fun h ↦ ha (h ▸ hj))))
    have hzaw : IsLUB {f a, w} z := by
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · rcases Set.mem_insert_iff.mp hu with rfl | hu
        · exact hz.1 (Set.mem_image_of_mem f (Finset.mem_coe.mpr (Finset.mem_insert_self a t)))
        · rw [Set.mem_singleton_iff.mp hu]
          exact hw.2 fun y ⟨j, hj, hjy⟩ ↦ hjy ▸ hz.1
            (Set.mem_image_of_mem f (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)))
      · refine hz.2 ?_; rintro _ ⟨j, hj, rfl⟩
        rcases Finset.mem_insert.mp hj with rfl | hjt
        · exact hu (Set.mem_insert (f j) _)
        · exact (hw.1 (Set.mem_image_of_mem f hjt)).trans
            (hu (Set.mem_insert_of_mem (f a) (Set.mem_singleton w)))
    rw [hs.apply_isLUB haw hzaw, ih ht_orth hw, Finset.sum_insert ha]

end IsState
end StateAPI

/-- The **state space** of an orthomodular poset `P`, viewed as a subset of `P → ℝ`. -/
def stateSpace (P : Type*) [OrthomodularPoset P] : Set (P → ℝ) := {s | IsState s}

/-- Definitional unfolding of `OrthomodularPoset.stateSpace`. -/
theorem stateSpace_def (P : Type*) [OrthomodularPoset P] :
    stateSpace P = {s | IsState s} := by
  dsimp only [stateSpace]

@[simp, grind =] theorem mem_stateSpace_iff {P : Type*} [OrthomodularPoset P] {s : P → ℝ} :
    s ∈ stateSpace P ↔ IsState s := by
  dsimp only [stateSpace]; exact Iff.rfl

/-- The state space of any orthomodular poset is convex in `P → ℝ`. -/
theorem convex_stateSpace (P : Type*) [OrthomodularPoset P] : Convex ℝ (stateSpace P) := by
  intro s₁ hs₁ s₂ hs₂ a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hs₁.nonneg x)) (mul_nonneg hb (hs₂.nonneg x)),
    ?_, fun x y hxy z hz ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs₁.apply_top, hs₂.apply_top, mul_one, hab]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hs₁.apply_isLUB hxy hz,
      hs₂.apply_isLUB hxy hz]; ring

/-- Every state lies in the unit Tychonoff cube `[0, 1]^P`. -/
theorem stateSpace_subset_Icc (P : Type*) [OrthomodularPoset P] :
    stateSpace P ⊆ Set.pi Set.univ fun _ : P ↦ Set.Icc (0 : ℝ) 1 := fun _ hs x _ ↦ hs.mem_Icc x

/-- The state space of any orthomodular poset is closed in `P → ℝ`. -/
theorem isClosed_stateSpace (P : Type*) [OrthomodularPoset P] : IsClosed (stateSpace P) := by
  have hset : stateSpace P =
      (⋂ x : P, {s : P → ℝ | 0 ≤ s x}) ∩ {s : P → ℝ | s ⊤ = 1} ∩
        ⋂ x : P, ⋂ y : P, ⋂ _ : Orthoposet.Orthogonal x y, ⋂ z : P, ⋂ _ : IsLUB {x, y} z,
          {s : P → ℝ | s z = s x + s y} := by ext s; simp [stateSpace, IsState, and_assoc]
  rw [hset]
  exact ((isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter
    (isClosed_eq (continuous_apply ⊤) continuous_const)).inter
    (isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun z ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply z) ((continuous_apply x).add (continuous_apply y)))

/-- By Tychonoff's theorem, the state space of any orthomodular poset is compact. -/
theorem isCompact_stateSpace (P : Type*) [OrthomodularPoset P] : IsCompact (stateSpace P) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_stateSpace P) (stateSpace_subset_Icc P)

end OrthomodularPoset

namespace OrthoposetIso
open PaperLib.OrthomodularPoset
variable {P Q : Type*} [OrthomodularPoset P] [OrthomodularPoset Q]

/-- Pulling back a state along an orthoposet isomorphism yields a state. -/
theorem comp_mem_stateSpace (f : OrthoposetIso P Q) {t : Q → ℝ} (ht : t ∈ stateSpace Q) :
    t ∘ f ∈ stateSpace P := by
  refine ⟨fun x ↦ ht.nonneg (f x), ?_, fun x y hxy z hz ↦ ?_⟩
  · simp only [Function.comp_apply, f.map_top, ht.apply_top]
  · have hxy' : Orthoposet.Orthogonal (f x) (f y) := f.map_orthogonal_iff.mpr hxy
    have hz' : IsLUB {(f x), (f y)} (f z) := by
      simpa only [Set.image_pair, OrthoposetIso.toOrderIso_apply] using
        (f.toOrderIso.isLUB_image' (s := {x, y}) (x := z)).mpr hz
    exact ht.apply_isLUB hxy' hz'

/-- Pullback along `f : OrthoposetIso P Q` gives a convex affine homeomorphism
`stateSpace Q ≃ stateSpace P`. -/
def stateSpaceAffineHomeomorph (f : OrthoposetIso P Q) :
    Convex.AffineHomeomorph (stateSpace Q) (stateSpace P) :=
  let e : stateSpace Q ≃ₜ stateSpace P :=
    { toFun := fun t ↦ ⟨(t : Q → ℝ) ∘ f, comp_mem_stateSpace f t.property⟩
      invFun := fun s ↦ ⟨(s : P → ℝ) ∘ f.symm, comp_mem_stateSpace f.symm s.property⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ by simp)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun x ↦
        (continuous_apply (f x)).comp (continuous_subtypeVal :
          Continuous (fun t : stateSpace Q ↦ (t : Q → ℝ)))) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun y ↦
        (continuous_apply (f.symm y)).comp (continuous_subtypeVal :
          Continuous (fun s : stateSpace P ↦ (s : P → ℝ)))) _ }
  Convex.AffineHomeomorph.ofConvex (convex_stateSpace Q) e fun _ _ _ _ _ _ _ _ ↦ rfl

@[simp, grind =] theorem stateSpaceAffineHomeomorph_apply (f : OrthoposetIso P Q)
    (t : stateSpace Q) (x : P) :
    (stateSpaceAffineHomeomorph f t : P → ℝ) x = (t : Q → ℝ) (f x) := by
  dsimp only [stateSpaceAffineHomeomorph]; rfl

end OrthoposetIso

section ProductStateSimplex
namespace OrthomodularPoset
section FiniteProductSimplex

private lemma piBasisElem_pairwise {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] :
    Pairwise fun i j : ι ↦
      Orthoposet.Orthogonal (Function.update (⊥ : ∀ k, P k) i ⊤)
        (Function.update (⊥ : ∀ k, P k) j ⊤) := by
  intro i j hij k
  by_cases hkj : k = j
  · subst hkj; simp only [Function.update_of_ne hij.symm, Pi.compl_apply, Pi.bot_apply,
      Function.update_self, Orthoposet.compl_top, le_rfl]
  · simp only [Pi.compl_apply, Function.update_of_ne hkj, Pi.bot_apply,
      Orthoposet.compl_bot, le_top]

private lemma isLUB_range_piBasisElem {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] :
    IsLUB (Set.range fun i : ι ↦ Function.update (⊥ : ∀ k, P k) i ⊤) (⊤ : ∀ j, P j) :=
  ⟨fun _ _ ↦ le_top, fun _ hu k ↦ by
    simpa only [Function.update_self, Pi.top_apply] using hu ⟨k, rfl⟩ k⟩

private lemma piSlice_pairwise {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] (x : ∀ j, P j) :
    Pairwise fun i j : ι ↦
      Orthoposet.Orthogonal (Function.update (⊥ : ∀ k, P k) i (x i))
        (Function.update (⊥ : ∀ k, P k) j (x j)) := by
  intro i j hij k
  by_cases hkj : k = j
  · subst hkj; simp only [Function.update_of_ne hij.symm, Pi.bot_apply, bot_le]
  · simp only [Pi.compl_apply, Function.update_of_ne hkj, Pi.bot_apply,
      Orthoposet.compl_bot, le_top]

private lemma isLUB_range_piSlice {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] (x : ∀ j, P j) :
    IsLUB (Set.range fun i : ι ↦ Function.update (⊥ : ∀ k, P k) i (x i)) x := by
  refine ⟨?_, fun _ hu k ↦ ?_⟩
  · rintro _ ⟨i, rfl⟩ k
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki]
  · simpa only [Function.update_self] using hu ⟨k, rfl⟩ k

private lemma update_orth {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] {i : ι} {a b : P i} (hab : Orthoposet.Orthogonal a b) :
    Orthoposet.Orthogonal (Function.update (⊥ : ∀ k, P k) i a)
      (Function.update (⊥ : ∀ k, P k) i b) := fun k ↦ by
  by_cases hki : k = i
  · subst hki; simpa using hab
  · simp [Function.update_of_ne hki]

private lemma isLUB_update {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] {i : ι} {a b c : P i} (hc : IsLUB {a, b} c) :
    IsLUB {Function.update (⊥ : ∀ k, P k) i a, Function.update (⊥ : ∀ k, P k) i b}
      (Function.update (⊥ : ∀ k, P k) i c) := by
  refine (isLUB_pi (f := Function.update (⊥ : ∀ k, P k) i c)).mpr fun k ↦ ?_
  simp only [Set.image_pair]
  by_cases hki : k = i
  · subst hki; simpa only [Function.update_self] using hc
  · simp only [Function.update_of_ne hki, Pi.bot_apply, Set.pair_eq_singleton]
    exact isLUB_singleton

/-- Convex decomposition of any state on a finite product of singleton-state orthomodular
posets. -/
theorem piState_decompose {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] {s : ∀ i, P i → ℝ}
    (hs : ∀ i, stateSpace (P i) = {s i}) {μ : (∀ i, P i) → ℝ} (hμ : μ ∈ stateSpace (∀ i, P i))
    (x : ∀ i, P i) :
    μ x = ∑ i : ι, μ (Function.update (⊥ : ∀ k, P k) i ⊤) * s i (x i) := by
  let g : ι → ∀ k, P k := fun i ↦ Function.update ⊥ i (x i)
  have hsum_slice : μ x = ∑ i : ι, μ (g i) :=
    hμ.finset_orth_lub_sum Finset.univ g ((piSlice_pairwise x).set_pairwise _)
      (by simpa only [Finset.coe_univ, Set.image_univ] using isLUB_range_piSlice x)
  rw [hsum_slice]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h0 : μ (Function.update (⊥ : ∀ k, P k) i ⊤) = 0
  · have hle : g i ≤ Function.update (⊥ : ∀ k, P k) i ⊤ := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp [g]
      · simp [g, Function.update_of_ne hki]
    rw [le_antisymm (h0 ▸ hμ.mono hle) (hμ.nonneg _), h0, zero_mul]
  · have hpos : 0 < μ (Function.update (⊥ : ∀ k, P k) i ⊤) :=
      lt_of_le_of_ne (hμ.nonneg _) (Ne.symm h0)
    let t : P i → ℝ :=
      fun a ↦ (μ (Function.update (⊥ : ∀ k, P k) i ⊤))⁻¹ * μ (Function.update ⊥ i a)
    have ht_state : t ∈ stateSpace (P i) := by
      refine ⟨fun a ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (hμ.nonneg _), inv_mul_cancel₀ h0,
        fun a b hab c hc ↦ ?_⟩
      dsimp [t]; rw [hμ.apply_isLUB (update_orth hab) (isLUB_update hc), mul_add]
    rw [hs i] at ht_state
    have hval := congrFun (Set.mem_singleton_iff.mp ht_state) (x i)
    dsimp [t] at hval
    calc μ (g i)
      _ = μ (Function.update (⊥ : ∀ k, P k) i ⊤) *
          ((μ (Function.update (⊥ : ∀ k, P k) i ⊤))⁻¹ * μ (Function.update ⊥ i (x i))) := by
        rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]
      _ = μ (Function.update (⊥ : ∀ k, P k) i ⊤) * s i (x i) := by rw [hval]

/-- Every simplex combination of singleton coordinate states defines a state on the product. -/
theorem piState_reconstruct_mem {ι : Type*} [Fintype ι] {P : ι → Type*}
    [∀ i, OrthomodularPoset (P i)] {s : ∀ i, P i → ℝ}
    (hs : ∀ i, stateSpace (P i) = {s i}) {w : ι → ℝ}
    (hw : w ∈ Set.range (fun t : Convexity.StdSimplex ℝ ι ↦ (t.weights : ι → ℝ))) :
    (fun x : ∀ i, P i ↦ ∑ i : ι, w i * s i (x i)) ∈ stateSpace (∀ i, P i) := by
  obtain ⟨t, rfl⟩ := hw
  have hsi : ∀ i, IsState (s i) := fun i ↦ by
    rw [← mem_stateSpace_iff, hs i]; exact Set.mem_singleton _
  refine ⟨fun x ↦ Finset.sum_nonneg fun i _ ↦
      mul_nonneg (t.weights_nonneg i) ((hsi i).nonneg (x i)), ?_,
    fun x y hxy z hz ↦ ?_⟩
  · simp only [Pi.top_apply, fun i ↦ (hsi i).apply_top, mul_one,
      Convexity.StdSimplex.total_of_fintype]
  · have hz' : ∀ i : ι, IsLUB {x i, y i} (z i) := fun i ↦ by
      simpa only [Set.image_pair] using isLUB_pi.mp hz i
    simp only [fun i ↦ (hsi i).apply_isLUB (hxy i) (hz' i), mul_add, Finset.sum_add_distrib]

private lemma piState_basis_mem_stdSimplex {ι : Type*} [Finite ι] [DecidableEq ι]
    {P : ι → Type*} [∀ i, OrthomodularPoset (P i)] {μ : (∀ i, P i) → ℝ}
    (hμ : μ ∈ stateSpace (∀ i, P i)) :
    (fun i : ι ↦ μ (Function.update (⊥ : ∀ k, P k) i ⊤)) ∈
      Set.range (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ)) := by
  let _ := Fintype.ofFinite ι
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  refine ⟨Set.mem_iInter.mpr fun _ ↦ hμ.nonneg _, ?_⟩
  change ∑ i : ι, μ (Function.update (⊥ : ∀ k, P k) i ⊤) = 1
  have htop_sum := hμ.finset_orth_lub_sum Finset.univ
    (fun i ↦ Function.update (⊥ : ∀ k, P k) i ⊤)
    (piBasisElem_pairwise.set_pairwise _)
    (by simpa only [Finset.coe_univ, Set.image_univ] using isLUB_range_piBasisElem)
  rw [hμ.apply_top] at htop_sum
  exact htop_sum.symm

/-- For any finite family of orthomodular posets `(P i)` whose individual state spaces are
singletons `{s i}`, `stateSpace (∀ i, P i)` is affinely homeomorphic to the weight-range of
`Convexity.StdSimplex ℝ ι`. -/
noncomputable def fintypePiStateSpaceAffineHomeomorphStdSimplex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : ι → Type*} [∀ i, OrthomodularPoset (P i)] (s : ∀ i, P i → ℝ)
    (hs : ∀ i, stateSpace (P i) = {s i}) :
    Convex.AffineHomeomorph (stateSpace (∀ i, P i))
      (Set.range (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ))) :=
  let S := Set.range (fun w : Convexity.StdSimplex ℝ ι ↦ (w.weights : ι → ℝ))
  let hsi : ∀ i, IsState (s i) := fun i ↦ by
    rw [← mem_stateSpace_iff, hs i]; exact Set.mem_singleton _
  let basis : ι → ∀ j, P j := fun i ↦ Function.update (⊥ : ∀ k, P k) i ⊤
  let toFun : stateSpace (∀ i, P i) → S := fun μ ↦
    ⟨fun i ↦ (μ : (∀ j, P j) → ℝ) (basis i), piState_basis_mem_stdSimplex μ.property⟩
  let invFun : S → stateSpace (∀ i, P i) := fun w ↦
    ⟨fun x ↦ ∑ i : ι, (w : ι → ℝ) i * s i (x i), piState_reconstruct_mem hs w.property⟩
  let e : stateSpace (∀ i, P i) ≃ₜ S :=
    { toFun := toFun, invFun := invFun
      left_inv := fun μ ↦ Subtype.ext (funext fun x ↦ (piState_decompose hs μ.property x).symm)
      right_inv := fun w ↦ Subtype.ext (funext fun i ↦ by
        dsimp [toFun, invFun]
        rw [Finset.sum_eq_single i]
        · simp [basis, (hsi i).apply_top]
        · intro j _ hji
          simp [basis, Function.update_of_ne hji, Pi.bot_apply, (hsi j).apply_bot]
        · intro hi; exact False.elim (hi (Finset.mem_univ i)))
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun i ↦
        (continuous_apply (basis i)).comp (continuous_subtypeVal :
          Continuous (fun μ : stateSpace (∀ j, P j) ↦ (μ : (∀ j, P j) → ℝ)))) _
      continuous_invFun := Continuous.subtype_mk (continuous_pi fun x ↦
        continuous_finsetSum Finset.univ fun i _ ↦
          ((continuous_apply i).comp (continuous_subtypeVal :
            Continuous (fun w : S ↦ (w : ι → ℝ)))).mul continuous_const) _ }
  Convex.AffineHomeomorph.ofConvex (convex_stateSpace (∀ i, P i)) e fun _ _ _ _ _ _ _ _ ↦ rfl

end FiniteProductSimplex

section SimplexTheorem

variable {n : ℕ} {P : Fin (n + 1) → Type*} [∀ i, OrthomodularPoset (P i)]

/-- For any `(n + 1)`-tuple of orthomodular posets `(P i)` with singleton state spaces `{s i}`,
`stateSpace (∀ i, P i)` is affinely homeomorphic to the weight-range of
`Convexity.StdSimplex ℝ (Fin (n + 1))`. -/
noncomputable def piStateSpaceAffineHomeomorphStdSimplex (s : ∀ i, P i → ℝ)
    (hs : ∀ i, stateSpace (P i) = {s i}) :
    Convex.AffineHomeomorph (stateSpace (∀ i, P i))
      (Set.range
        (fun w : Convexity.StdSimplex ℝ (Fin (n + 1)) ↦ (w.weights : Fin (n + 1) → ℝ))) :=
  fintypePiStateSpaceAffineHomeomorphStdSimplex s hs

/-- For any `(n + 1)`-tuple of orthomodular posets `(P i)` with singleton state spaces `{s i}` and
any `n`-simplex `K` in a Hausdorff real TVS `E`, `stateSpace (∀ i, P i)` is affinely homeomorphic
to `K.closedSimplex`. -/
noncomputable def piStateSpaceAffineHomeomorphSimplex {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] (K : _root_.Affine.Simplex ℝ E n) (s : ∀ i, P i → ℝ)
    (hs : ∀ i, stateSpace (P i) = {s i}) :
    Convex.AffineHomeomorph (stateSpace (∀ i, P i)) K.closedSimplex :=
  (piStateSpaceAffineHomeomorphStdSimplex s hs).trans
    (Affine.Simplex.stdSimplexAffineHomeomorph K)

end SimplexTheorem

section BoolWitness

/-- `Bool` has a unique state, sending `true ↦ 1` and `false ↦ 0`. -/
theorem stateSpace_bool : stateSpace Bool = {fun b ↦ if b then 1 else 0} := by
  ext s
  simp only [mem_stateSpace_iff, Set.mem_singleton_iff]
  constructor
  · intro hs; funext b; cases b <;> [exact hs.apply_bot; exact hs.apply_top]
  · rintro rfl
    refine ⟨fun x ↦ by cases x <;> norm_num, rfl, fun x y hxy z hz ↦ ?_⟩
    cases x <;> cases y
    · have hz' : z = false := hz.unique (by simp)
      subst hz'; norm_num
    · have hz' : z = true := by
        cases z <;> [exact absurd (hz.1 (Set.mem_insert_of_mem false (Set.mem_singleton true)))
          (by decide); rfl]
      subst hz'; norm_num
    · have hz' : z = true := by
        cases z <;> [exact absurd (hz.1 (Set.mem_insert true _)) (by decide); rfl]
      subst hz'; norm_num
    · have h1 : (true : Bool) ≤ (true : Bool)ᶜ := hxy
      exact absurd h1 (by decide)

/-- Concrete non-vacuous instantiation: `stateSpace (Fin (n + 1) → Bool)` is affinely
homeomorphic to `K.closedSimplex`. -/
noncomputable def piBoolStateSpaceAffineHomeomorphSimplex {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [T2Space E] {n : ℕ} (K : _root_.Affine.Simplex ℝ E n) :
    Convex.AffineHomeomorph (stateSpace (Fin (n + 1) → Bool)) K.closedSimplex :=
  piStateSpaceAffineHomeomorphSimplex K (fun _ b ↦ if b then 1 else 0)
    (fun _ ↦ stateSpace_bool)

end BoolWitness

end OrthomodularPoset

end ProductStateSimplex

end StateSpaceSection

end PaperLib
