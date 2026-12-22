module

public import PaperLib.Algebra.Bialgebra.ComoduleAlgebra
public import PaperLib.RingTheory.Noncommutative.QuantumPrincipalBundles.Canonical
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal

/-!
# Monoid and Group Gradings on Algebras and Monoid-Algebra Comodule Algebras

Develops internal monoid and group gradings `Algebra.GroupGrading R G A` on associative
`R`-algebras, their characterization via homogeneous submodules (`GroupGrading.ofGroup` when `G` is
a group), graded automorphisms and grading isomorphisms (`GroupGrading.Isomorphic`,
`GroupGrading.isomorphic_iff_map_eq`), the Montgomery bijection with right `R[G]`-comodule algebra
structures (`TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra`), and concrete `[Nontrivial]`
witnesses over `ℚ` including `DualNumber ℚ` and the nonabelian group algebra `ℚ[S₃]`.

## Main declarations

- `Algebra.GroupGrading`: bundled internal `G`-grading on an `R`-algebra `A` indexed by a monoid
  `G`, equipped with `FunLike`, `@[ext]`, `Algebra.GroupGrading.ofGroup` (for groups `G`, where
  `1 ∈ A₁` follows automatically), `Algebra.GroupGrading.trivial`,
  `Algebra.GroupGrading.toGradedAlgebra`, and `Algebra.GroupGrading.ofGradedAlgebra`.
- `Algebra.GroupGrading.symm_map_mem`, `Algebra.GroupGrading.map_mem_iff`,
  `Algebra.GroupGrading.forall_map_mem_iff_map_eq`, `Algebra.GroupGrading.Isomorphic`,
  `Algebra.GroupGrading.isomorphic_iff_map_eq`, `Algebra.GroupGrading.isomorphicSetoid`:
  automatic inverse homogeneity and grading isomorphism equivalence relation.
- `Algebra.GroupGrading.toComoduleAlgebra`,
  `Algebra.GroupGrading.ofComoduleAlgebra`,
  `TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra`,
  `Algebra.GroupGrading.isomorphic_iff_nonempty_comoduleEquiv`: Montgomery's bijection between
  `G`-gradings on `A` and right `R[G]`-comodule algebra structures on `A`.
- `Algebra.GroupGrading.monoidAlgebraSelf`,
  `Algebra.GroupGrading.toComoduleAlgebra_monoidAlgebraSelf`,
  `Algebra.GroupGrading.dualNumberParity`,
  `Algebra.GroupGrading.not_isomorphic_dualNumberParity_trivial`,
  `Algebra.GroupGrading.permThreeNonabelian_witness`: concrete positive, negative, and nonabelian
  `[Nontrivial]` witnesses over `ℚ`.

## References

* G. Militaru, *The automorphisms group and the classification of gradings of finite dimensional
  associative algebras*, arXiv:2105.12669 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace Algebra

/-! ### 1. Monoid and group gradings on algebras -/

/-- An internal `G`-grading on an `R`-algebra `A` indexed by a monoid `G`: a family of
`R`-submodules `A_g` whose internal direct sum is `A`, with `1 ∈ A₁` and `A_g * A_h ⊆ A_{g * h}`. -/
@[ext]
structure GroupGrading (R : Type*) (G : Type*) (A : Type*)
    [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A] where
  /-- The homogeneous component `A_g` of degree `g : G`. -/
  carrier : G → Submodule R A
  /-- `A` is the internal direct sum of the homogeneous components `carrier g`. -/
  isInternal' : let _ := Classical.decEq G; DirectSum.IsInternal carrier
  /-- The identity `1 : A` belongs to `carrier 1`. -/
  one_mem' : (1 : A) ∈ carrier 1
  /-- Multiplication maps `carrier g × carrier h` into `carrier (g * h)`. -/
  mul_mem' : ∀ {g h : G} {a b : A}, a ∈ carrier g → b ∈ carrier h → a * b ∈ carrier (g * h)

namespace GroupGrading

section Basic

variable {R : Type*} {G : Type*} {A : Type*}
  [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]

/-- Coercion from `Algebra.GroupGrading R G A` to homogeneous component maps `G → Submodule R A`. -/
instance instFunLike : FunLike (GroupGrading R G A) G (Submodule R A) where
  coe 𝒜 := 𝒜.carrier
  coe_injective 𝒜 ℬ h := by cases 𝒜; cases ℬ; congr

@[simp]
theorem coe_mk (c : G → Submodule R A)
    (hi : let _ := Classical.decEq G; DirectSum.IsInternal c) (h1 : (1 : A) ∈ c 1)
    (hm : ∀ {g h : G} {a b : A}, a ∈ c g → b ∈ c h → a * b ∈ c (g * h)) (g : G) :
    (mk c hi h1 hm : G → Submodule R A) g = c g := rfl

/-- `A` is the internal direct sum of the homogeneous components of `𝒜 : GroupGrading R G A`. -/
theorem isInternal (𝒜 : GroupGrading R G A) [DecidableEq G] :
    DirectSum.IsInternal (𝒜 : G → Submodule R A) := by
  convert 𝒜.isInternal'

/-- The multiplicative identity `1 : A` lies in `𝒜 1`. -/
@[simp]
theorem one_mem (𝒜 : GroupGrading R G A) : (1 : A) ∈ 𝒜 1 := 𝒜.one_mem'

/-- Products of homogeneous elements of degrees `g` and `h` lie in degree `g * h`. -/
theorem mul_mem (𝒜 : GroupGrading R G A) {g h : G} {a b : A} (ha : a ∈ 𝒜 g) (hb : b ∈ 𝒜 h) :
    a * b ∈ 𝒜 (g * h) :=
  𝒜.mul_mem' ha hb

/-- Every homogeneous component `𝒜 g` contains `0`. -/
theorem zero_mem (𝒜 : GroupGrading R G A) (g : G) : (0 : A) ∈ 𝒜 g := (𝒜 g).zero_mem

end Basic

/-! ### 2. Automatic `1 ∈ A₁` for group gradings and trivial grading -/

section GroupConstructor

/-- For a group `G` and an internal direct-sum decomposition `A = ⨁ g, 𝒜 g` satisfying
`𝒜 g * 𝒜 h ⊆ 𝒜 (g * h)`, the identity element `1 : A` automatically lies in `𝒜 1` by left
cancellation in `G`. -/
theorem one_mem_of_isInternal {R G A : Type*} [CommSemiring R] [Group G] [Semiring A]
    [Algebra R A] (𝒜 : G → Submodule R A)
    (hInt : let _ := Classical.decEq G; DirectSum.IsInternal 𝒜)
    (hMul : ∀ {g h : G} {a b : A}, a ∈ 𝒜 g → b ∈ 𝒜 h → a * b ∈ 𝒜 (g * h)) :
    (1 : A) ∈ 𝒜 1 := by
  classical
  have hInt' : DirectSum.IsInternal 𝒜 := hInt
  let _ := hInt'.chooseDecomposition
  let u : ⨁ g : G, 𝒜 g := DirectSum.decompose 𝒜 (1 : A)
  have hu_sum : (1 : A) = ∑ s ∈ u.support, (u s : A) :=
    (DirectSum.sum_support_decompose 𝒜 (1 : A)).symm
  have hkill_hom : ∀ {s : G}, s ≠ 1 → ∀ {τ : G} {y : A}, y ∈ 𝒜 τ → y * (u s : A) = 0 := by
    intro s hs τ y hy
    by_cases hmem : s ∈ u.support
    · have hy_sum : y = ∑ t ∈ u.support, y * (u t : A) := by
        conv_lhs => rw [← mul_one y, hu_sum, Finset.mul_sum]
      have hdecomp := congrArg (fun z : A ↦ DirectSum.decompose 𝒜 z) hy_sum
      have hlhs : (DirectSum.decompose 𝒜 y (τ * s) : A) = 0 := by
        have hne : τ * s ≠ τ := fun h ↦ hs (mul_left_cancel (h.trans (mul_one τ).symm))
        rw [DirectSum.decompose_of_mem 𝒜 hy, DirectSum.of_eq_of_ne τ (τ * s) _ hne]
        rfl
      have hrhs : (DirectSum.decompose 𝒜 (∑ t ∈ u.support, y * (u t : A)) (τ * s) : A) =
          y * (u s : A) := by
        rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum,
          Finset.sum_eq_single s]
        · rw [DirectSum.decompose_of_mem 𝒜 (hMul hy (u s).property), DirectSum.of_eq_same]
        · intro t _ hts
          have hne : τ * s ≠ τ * t := fun h ↦ hts (mul_left_cancel h.symm)
          rw [DirectSum.decompose_of_mem 𝒜 (hMul hy (u t).property),
            DirectSum.of_eq_of_ne (τ * t) (τ * s) _ hne]
          rfl
        · intro hns; exact absurd hmem hns
      have hval := congrArg (fun w : ⨁ g : G, 𝒜 g ↦ (w (τ * s) : A)) hdecomp
      exact ((hlhs.symm.trans hval).trans hrhs).symm
    · have hu0 : (u s : A) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hmem]; rfl
      rw [hu0, mul_zero]
  have hkill : ∀ {s : G}, s ≠ 1 → (u s : A) = 0 := fun {s} hs ↦ by
    calc
      (u s : A) = (1 : A) * (u s : A) := (one_mul _).symm
      _ = (∑ τ ∈ u.support, (u τ : A)) * (u s : A) := by rw [← hu_sum]
      _ = ∑ τ ∈ u.support, (u τ : A) * (u s : A) := Finset.sum_mul _ _ _
      _ = 0 := Finset.sum_eq_zero fun τ _ ↦ hkill_hom hs (u τ).property
  have h1eq : (1 : A) = (u 1 : A) := by
    rw [hu_sum]
    by_cases h1 : (1 : G) ∈ u.support
    · exact Finset.sum_eq_single 1 (fun s _ hs ↦ hkill hs) (fun h ↦ absurd h1 h)
    · have hu0 : (u 1 : A) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp h1]; rfl
      rw [hu0]
      exact Finset.sum_eq_zero fun s hs ↦ hkill fun heq ↦ h1 (heq ▸ hs)
  rw [h1eq]
  exact (u 1).property

/-- Construct a `GroupGrading` indexed by a group `G` from an internal direct-sum decomposition
`A = ⨁ g, 𝒜 g` satisfying `𝒜 g * 𝒜 h ⊆ 𝒜 (g * h)`; the condition `1 ∈ 𝒜 1` follows
automatically from cancellation in `G`. -/
def ofGroup {R G A : Type*} [CommSemiring R] [Group G] [Semiring A] [Algebra R A]
    (carrier : G → Submodule R A)
    (isInternal : let _ := Classical.decEq G; DirectSum.IsInternal carrier)
    (mul_mem : ∀ {g h : G} {a b : A}, a ∈ carrier g → b ∈ carrier h → a * b ∈ carrier (g * h)) :
    GroupGrading R G A where
  carrier := carrier
  isInternal' := isInternal
  one_mem' := one_mem_of_isInternal carrier isInternal mul_mem
  mul_mem' := mul_mem

@[simp]
theorem ofGroup_apply {R G A : Type*} [CommSemiring R] [Group G] [Semiring A] [Algebra R A]
    (carrier : G → Submodule R A)
    (hi : let _ := Classical.decEq G; DirectSum.IsInternal carrier)
    (hm : ∀ {g h : G} {a b : A}, a ∈ carrier g → b ∈ carrier h → a * b ∈ carrier (g * h))
    (g : G) :
    ofGroup carrier hi hm g = carrier g := rfl

variable (R G A : Type*) [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]

/-- The trivial `G`-grading on `A`, placing all of `A` in degree `1` and `⊥` in every degree
`g ≠ 1`. -/
noncomputable def trivial : GroupGrading R G A where
  carrier g := @ite (Submodule R A) (g = 1) (Classical.propDecidable (g = 1)) ⊤ ⊥
  isInternal' := by
    classical
    let c : G → Submodule R A := fun g ↦ if g = 1 then ⊤ else ⊥
    have hInt : DirectSum.IsInternal c := by
      have hval : ∀ z : ⨁ h : G, c h, DirectSum.coeAddMonoidHom c z = (z 1 : A) := by
        intro z
        induction z using DirectSum.induction_on with
        | zero => simp
        | of h v =>
          rw [DirectSum.coeAddMonoidHom_of]
          by_cases hh : h = 1
          · subst hh; rw [DirectSum.of_eq_same]
          · have hv : (v : A) = 0 := by
              have := v.property
              simp only [c, hh, ↓reduceIte, Submodule.mem_bot] at this
              exact this
            have hof : ((DirectSum.of (fun h ↦ c h) h v) 1 : A) = 0 := by
              rw [DirectSum.of_apply]
              simp [hh]
            rw [hv, hof]
        | add _ _ hx hy =>
          rw [map_add, DirectSum.add_apply, Submodule.coe_add, hx, hy]
      refine ⟨fun x y hxy ↦ DFinsupp.ext fun g ↦ Subtype.ext ?_, fun a ↦ ?_⟩
      · by_cases hg : g = 1
        · subst hg; exact (hval x).symm.trans (hxy.trans (hval y))
        · have hx0 : (x g : A) = 0 := by
            have := (x g).property; simp only [c, hg, ↓reduceIte, Submodule.mem_bot] at this;
                exact this
          have hy0 : (y g : A) = 0 := by
            have := (y g).property; simp only [c, hg, ↓reduceIte, Submodule.mem_bot] at this;
                exact this
          exact hx0.trans hy0.symm
      · refine ⟨DirectSum.of (fun h ↦ c h) 1 ⟨a, by simp [c]⟩, ?_⟩
        rw [DirectSum.coeAddMonoidHom_of]
    convert hInt
  one_mem' := by
    classical
    simp
  mul_mem' := by
    classical
    intro g h a b ha hb
    change a ∈ if g = (1 : G) then (⊤ : Submodule R A) else ⊥ at ha
    change b ∈ if h = (1 : G) then (⊤ : Submodule R A) else ⊥ at hb
    by_cases hg : g = 1 <;> by_cases hh : h = 1
    · subst hg; subst hh; simp
    · simp only [hh, ↓reduceIte, Submodule.mem_bot] at hb; simp [hb]
    · simp only [hg, ↓reduceIte, Submodule.mem_bot] at ha; simp [ha]
    · simp only [hg, ↓reduceIte, Submodule.mem_bot] at ha; simp [ha]

@[simp, grind =]
theorem trivial_apply_one : GroupGrading.trivial R G A 1 = ⊤ := by
  change @ite (Submodule R A) ((1 : G) = 1) (Classical.propDecidable ((1 : G) = 1)) ⊤ ⊥ = ⊤
  split_ifs with h
  · rfl
  · exact absurd rfl h

@[simp, grind =]
theorem trivial_apply_ne {g : G} (hg : g ≠ 1) : GroupGrading.trivial R G A g = ⊥ := by
  change @ite (Submodule R A) (g = 1) (Classical.propDecidable (g = 1)) ⊤ ⊥ = ⊥
  split_ifs with h
  · exact absurd h hg
  · rfl

end GroupConstructor

/-! ### 3. Bridge with Mathlib's `GradedAlgebra` -/

section GradedAlgebraBridge

private lemma eqRec_submodule_coe {R ι M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f : ι → Submodule R M} {a b : ι} (h : a = b) (x : f a) :
    ((Eq.recOn h x : f b) : M) = (x : M) := by
  subst h; rfl

private lemma isInternal_comp_equiv {R ι κ M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [DecidableEq ι] [DecidableEq κ] (c : κ → Submodule R M) (e : ι ≃ κ)
    (hc : DirectSum.IsInternal c) : DirectSum.IsInternal (fun i ↦ c (e i)) := by
  let fwd : (⨁ i : ι, c (e i)) →+ ⨁ k : κ, c k :=
    DirectSum.toAddMonoid fun i ↦ DirectSum.of (fun k ↦ c k) (e i)
  let bwd : (⨁ k : κ, c k) →+ ⨁ i : ι, c (e i) :=
    DirectSum.toAddMonoid fun k ↦
      { toFun := fun v ↦ DirectSum.of (fun i ↦ c (e i)) (e.symm k) ⟨v.val, by simp⟩
        map_zero' := by
          change (DirectSum.of (fun i ↦ c (e i)) (e.symm k)) (0 : c (e (e.symm k))) = 0
          rw [map_zero]
        map_add' := fun u w ↦ by
          have had : (⟨(u + w : c k), by rw [e.apply_symm_apply]; exact (u + w).property⟩ :
              c (e (e.symm k))) =
              ⟨u.val, by rw [e.apply_symm_apply]; exact u.property⟩ +
                ⟨w.val, by rw [e.apply_symm_apply]; exact w.property⟩ := Subtype.ext rfl
          rw [had, map_add] }
  have hfb : ∀ z, fwd (bwd z) = z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of k v =>
      dsimp only [bwd, fwd]
      rw [DirectSum.toAddMonoid_of]
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      rw [DirectSum.toAddMonoid_of]
      refine DirectSum.ext fun k' ↦ Subtype.ext ?_
      rw [DirectSum.of_apply, DirectSum.of_apply]
      split_ifs with h1 h2 h2
      · rw [eqRec_submodule_coe h1, eqRec_submodule_coe h2]
      · exact absurd ((e.apply_symm_apply k).symm.trans h1) h2
      · exact absurd ((e.apply_symm_apply k).trans h2) h1
      · rfl
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hbf : ∀ z, bwd (fwd z) = z := fun z ↦ by
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of i v =>
      dsimp only [fwd, bwd]
      rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      refine DirectSum.ext fun i' ↦ Subtype.ext ?_
      rw [DirectSum.of_apply, DirectSum.of_apply]
      split_ifs with h1 h2 h2
      · rw [eqRec_submodule_coe (f := fun j ↦ c (e j)) h1,
          eqRec_submodule_coe (f := fun j ↦ c (e j)) h2]
      · exact absurd ((e.symm_apply_apply i).symm.trans h1) h2
      · exact absurd ((e.symm_apply_apply i).trans h2) h1
      · rfl
    | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  have hcoe : DirectSum.coeAddMonoidHom (fun i : ι ↦ c (e i)) =
      (DirectSum.coeAddMonoidHom c).comp fwd := by
    apply DirectSum.addHom_ext
    intro i v
    dsimp only [fwd]
    rw [AddMonoidHom.comp_apply, DirectSum.toAddMonoid_of]
    simp only [DirectSum.coeAddMonoidHom_of]
  rw [DirectSum.IsInternal, hcoe, AddMonoidHom.coe_comp]
  exact hc.comp (Function.bijective_iff_has_inverse.mpr ⟨bwd, hbf, hfb⟩)

variable {R G A : Type*} [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]

/-- View the homogeneous components of `𝒜 : GroupGrading R G A` as a family indexed by
`Additive G`. -/
def additiveFamily (𝒜 : GroupGrading R G A) : Additive G → Submodule R A :=
  fun x ↦ 𝒜 (Additive.toMul x)

@[simp, grind =]
theorem additiveFamily_apply (𝒜 : GroupGrading R G A) (x : Additive G) :
    𝒜.additiveFamily x = 𝒜 (Additive.toMul x) := rfl

/-- `SetLike.GradedMonoid` instance for `𝒜.additiveFamily`. -/
instance instGradedMonoidAdditiveFamily (𝒜 : GroupGrading R G A) :
    SetLike.GradedMonoid 𝒜.additiveFamily where
  one_mem := 𝒜.one_mem
  mul_mem := fun {_ _ _ _} ha hb ↦ 𝒜.mul_mem ha hb

/-- Internal direct-sum property for `𝒜.additiveFamily` indexed by `Additive G`. -/
theorem isInternal_additiveFamily (𝒜 : GroupGrading R G A) [DecidableEq G] :
    DirectSum.IsInternal 𝒜.additiveFamily :=
  isInternal_comp_equiv (𝒜 : G → Submodule R A) Additive.toMul 𝒜.isInternal

/-- Canonical `GradedAlgebra` instance on `𝒜.additiveFamily`. -/
@[instance_reducible]
noncomputable def toGradedAlgebra (𝒜 : GroupGrading R G A) [DecidableEq G] :
    GradedAlgebra 𝒜.additiveFamily :=
  (𝒜.isInternal_additiveFamily).gradedAlgebra

/-- Construct an `Algebra.GroupGrading R G A` from an `Additive G`-indexed `GradedAlgebra`. -/
def ofGradedAlgebra [DecidableEq G] (ℬ : Additive G → Submodule R A) [GradedAlgebra ℬ] :
    GroupGrading R G A where
  carrier := fun g ↦ ℬ (Additive.ofMul g)
  isInternal' := by
    have hbij : Function.Bijective (DirectSum.coeAddMonoidHom ℬ) :=
      Function.bijective_iff_has_inverse.mpr ⟨DirectSum.decompose ℬ,
        DirectSum.Decomposition.right_inv (ℳ := ℬ), DirectSum.Decomposition.left_inv (ℳ := ℬ)⟩
    have hInt := isInternal_comp_equiv ℬ Additive.ofMul hbij
    convert hInt
  one_mem' := by
    change (1 : A) ∈ ℬ 0
    exact SetLike.GradedOne.one_mem
  mul_mem' ha hb := by
    change _ ∈ ℬ (Additive.ofMul _ + Additive.ofMul _)
    exact SetLike.GradedMul.mul_mem ha hb

@[simp]
theorem ofGradedAlgebra_apply [DecidableEq G] (ℬ : Additive G → Submodule R A) [GradedAlgebra ℬ]
    (g : G) :
    ofGradedAlgebra ℬ g = ℬ (Additive.ofMul g) := rfl

@[simp]
theorem ofGradedAlgebra_toGradedAlgebra [DecidableEq G] (𝒜 : GroupGrading R G A) :
    let _ := 𝒜.toGradedAlgebra
    ofGradedAlgebra 𝒜.additiveFamily = 𝒜 := by
  ext g a; rfl

end GradedAlgebraBridge

/-! ### 4. Homogeneous automorphisms and grading isomorphisms -/

section Isomorphism

variable {R G A : Type*} [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]

private noncomputable def mapDirectSumByAlgEquiv (𝒜 ℬ : GroupGrading R G A) (w : A ≃ₐ[R] A)
    (hw : ∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g) [DecidableEq G] :
    (⨁ g : G, 𝒜 g) →+ ⨁ g : G, ℬ g :=
  DirectSum.toAddMonoid fun g ↦
    (DirectSum.of (fun h ↦ ℬ h) g).comp
      { toFun := fun v ↦ ⟨w v, hw g v.val v.property⟩
        map_zero' := Subtype.ext (map_zero w)
        map_add' := fun a b ↦ Subtype.ext (map_add w a.val b.val) }

private lemma coeAddMonoidHom_mapDirectSumByAlgEquiv (𝒜 ℬ : GroupGrading R G A)
    (w : A ≃ₐ[R] A) (hw : ∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g) [DecidableEq G] (z : ⨁ g : G, 𝒜 g) :
    DirectSum.coeAddMonoidHom (ℬ : G → Submodule R A)
        (mapDirectSumByAlgEquiv 𝒜 ℬ w hw z) =
      w (DirectSum.coeAddMonoidHom (𝒜 : G → Submodule R A) z) := by
  induction z using DirectSum.induction_on with
  | zero => simp
  | of g v =>
    rw [mapDirectSumByAlgEquiv, DirectSum.toAddMonoid_of]
    simp
  | add _ _ h₁ h₂ => simp [h₁, h₂]

/-- Automatic inverse homogeneity for internal `G`-gradings: if an `R`-algebra automorphism
`w : A ≃ₐ[R] A` satisfies `w(𝒜 g) ⊆ ℬ g` for all `g : G`, then `w.symm(ℬ g) ⊆ 𝒜 g` for all
`g : G`. -/
theorem symm_map_mem (𝒜 ℬ : GroupGrading R G A) (w : A ≃ₐ[R] A)
    (hw : ∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g) {g : G} {y : A} (hy : y ∈ ℬ g) :
    w.symm y ∈ 𝒜 g := by
  classical
  have hIntA : DirectSum.IsInternal (𝒜 : G → Submodule R A) := 𝒜.isInternal
  have hIntB : DirectSum.IsInternal (ℬ : G → Submodule R A) := ℬ.isInternal
  let _ := hIntA.chooseDecomposition
  let z : ⨁ h : G, 𝒜 h := DirectSum.decompose (𝒜 : G → Submodule R A) (w.symm y)
  have hcoe_z : DirectSum.coeAddMonoidHom (𝒜 : G → Submodule R A) z = w.symm y :=
    DirectSum.Decomposition.left_inv (ℳ := (𝒜 : G → Submodule R A)) (w.symm y)
  have hcoe_eq : DirectSum.coeAddMonoidHom (ℬ : G → Submodule R A)
      (mapDirectSumByAlgEquiv 𝒜 ℬ w hw z) =
      DirectSum.coeAddMonoidHom (ℬ : G → Submodule R A)
        (DirectSum.of (fun h ↦ ℬ h) g ⟨y, hy⟩) := by
    rw [coeAddMonoidHom_mapDirectSumByAlgEquiv, hcoe_z, AlgEquiv.apply_symm_apply,
      DirectSum.coeAddMonoidHom_of]
  have hdir := hIntB.1 hcoe_eq
  have hkill : ∀ h : G, h ≠ g → (z h : A) = 0 := fun h hne ↦ by
    have hmem : ((mapDirectSumByAlgEquiv 𝒜 ℬ w hw z) h : A) = 0 := by
      rw [hdir, DirectSum.of_eq_of_ne g h _ hne]
      rfl
    have hev : ∀ u : ⨁ k : G, 𝒜 k,
        ((mapDirectSumByAlgEquiv 𝒜 ℬ w hw u) h : A) = w (u h : A) := by
      intro u
      induction u using DirectSum.induction_on with
      | zero => simp
      | of k v =>
        dsimp only [mapDirectSumByAlgEquiv]
        rw [DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp, Function.comp_apply]
        by_cases hkh : k = h
        · subst hkh; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]; rfl
        · rw [DirectSum.of_eq_of_ne k h _ (Ne.symm hkh),
            DirectSum.of_eq_of_ne k h _ (Ne.symm hkh)]
          simp
      | add _ _ hu₁ hu₂ =>
        rw [map_add, DirectSum.add_apply, Submodule.coe_add, hu₁, hu₂, DirectSum.add_apply,
          Submodule.coe_add, map_add]
    exact w.injective ((hev z).symm.trans hmem |>.trans (map_zero w).symm)
  have hsum : w.symm y = (z g : A) := by
    rw [← DirectSum.sum_support_decompose (𝒜 : G → Submodule R A) (w.symm y)]
    by_cases hg : g ∈ z.support
    · exact Finset.sum_eq_single g (fun h _ hhg ↦ hkill h hhg) (fun h ↦ absurd hg h)
    · have hz0 : (z g : A) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hg]; rfl
      rw [hz0]
      exact Finset.sum_eq_zero fun h hh ↦ hkill h fun heq ↦ hg (heq ▸ hh)
  rw [hsum]
  exact (z g).property

/-- A forward degree-preserving algebra automorphism satisfies `w a ∈ ℬ g ↔ a ∈ 𝒜 g`. -/
theorem map_mem_iff (𝒜 ℬ : GroupGrading R G A) (w : A ≃ₐ[R] A)
    (hw : ∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g) {g : G} {a : A} :
    w a ∈ ℬ g ↔ a ∈ 𝒜 g :=
  ⟨fun h ↦ w.symm_apply_apply a ▸ symm_map_mem 𝒜 ℬ w hw h, fun h ↦ hw g a h⟩

/-- Inclusion of every graded piece under an algebra automorphism is equivalent to equality of
every mapped graded piece. -/
theorem forall_map_mem_iff_map_eq (𝒜 ℬ : GroupGrading R G A) (w : A ≃ₐ[R] A) :
    (∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g) ↔ (∀ g, (𝒜 g).map w.toLinearMap = ℬ g) := by
  constructor
  · intro hw g
    refine le_antisymm ?_ fun y hy ↦ ⟨w.symm y, symm_map_mem 𝒜 ℬ w hw hy, w.apply_symm_apply y⟩
    rintro _ ⟨a, ha, rfl⟩
    exact hw g a ha
  · intro hw g a ha
    rw [← hw g]
    exact Submodule.mem_map_of_mem ha

/-- Two `G`-gradings `𝒜` and `ℬ` on the same `R`-algebra `A` are isomorphic if there exists an
`R`-algebra automorphism `w : A ≃ₐ[R] A` mapping `𝒜 g` into `ℬ g` for every `g : G`. -/
def Isomorphic (𝒜 ℬ : GroupGrading R G A) : Prop :=
  ∃ w : A ≃ₐ[R] A, ∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g

/-- Definitional unfolding of `Algebra.GroupGrading.Isomorphic`. -/
theorem isomorphic_def (𝒜 ℬ : GroupGrading R G A) :
    𝒜.Isomorphic ℬ = ∃ w : A ≃ₐ[R] A, ∀ g a, a ∈ 𝒜 g → w a ∈ ℬ g := rfl

/-- Characterization of grading isomorphism in terms of exact equality `w(𝒜 g) = ℬ g`. -/
theorem isomorphic_iff_map_eq (𝒜 ℬ : GroupGrading R G A) :
    𝒜.Isomorphic ℬ ↔ ∃ w : A ≃ₐ[R] A, ∀ g, (𝒜 g).map w.toLinearMap = ℬ g := by
  simp only [isomorphic_def, forall_map_mem_iff_map_eq]

/-- Grading isomorphism is an equivalence relation on `Algebra.GroupGrading R G A`. -/
theorem isomorphic_equivalence : Equivalence (Isomorphic (R := R) (G := G) (A := A)) where
  refl _ := ⟨AlgEquiv.refl, fun _ _ h ↦ h⟩
  symm := fun {𝒜 ℬ} ⟨w, hw⟩ ↦ ⟨w.symm, fun _ _ h ↦ symm_map_mem 𝒜 ℬ w hw h⟩
  trans := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
    ⟨w₁.trans w₂, fun g a ha ↦ hw₂ g (w₁ a) (hw₁ g a ha)⟩

variable (R G A) in
/-- Setoid of isomorphism of `G`-gradings on `A`. -/
def isomorphicSetoid : Setoid (GroupGrading R G A) where
  r := Isomorphic
  iseqv := isomorphic_equivalence

@[simp]
theorem isomorphicSetoid_r (𝒜 ℬ : GroupGrading R G A) :
    (isomorphicSetoid R G A).r 𝒜 ℬ ↔ 𝒜.Isomorphic ℬ := Iff.rfl

end Isomorphism

/-! ### 5. Montgomery's correspondence with monoid-algebra comodule algebras -/

section MontgomeryCorrespondence

variable {R : Type*} {G : Type*} {A : Type*}
  [CommSemiring R] [Monoid G] [Semiring A] [Algebra R A]

/-- Underlying right `R[G]`-comodule structure associated with an internal `G`-grading `𝒜`. -/
@[instance_reducible]
noncomputable def toComodule (𝒜 : GroupGrading R G A) :
    TauCeti.Comodule R (MonoidAlgebra R G) A :=
  let _ := Classical.decEq G
  (𝒜.isInternal).monoidAlgebraComodule

/-- Right `R[G]`-comodule algebra structure associated with an internal `G`-grading `𝒜`. -/
@[instance_reducible]
noncomputable def toComoduleAlgebra (𝒜 : GroupGrading R G A) :
    TauCeti.ComoduleAlgebra R (MonoidAlgebra R G) A where
  toComodule := 𝒜.toComodule
  coact_one := by
    let _ := Classical.decEq G
    have hcoact := DirectSum.IsInternal.coact_monoidAlgebraComodule_of_mem 𝒜.isInternal 𝒜.one_mem
    change (𝒜.toComodule).coact 1 = 1
    rw [toComodule]
    convert hcoact using 2
  coact_mul a b := by
    classical
    have hInt : DirectSum.IsInternal (𝒜 : G → Submodule R A) := 𝒜.isInternal
    let _ := hInt.chooseDecomposition
    let _ : TauCeti.Comodule R (MonoidAlgebra R G) A := 𝒜.toComodule
    have ha : a = ∑ g ∈ (DirectSum.decompose (𝒜 : G → Submodule R A) a).support,
        (DirectSum.decompose (𝒜 : G → Submodule R A) a g : A) :=
      (DirectSum.sum_support_decompose (𝒜 : G → Submodule R A) a).symm
    have hb : b = ∑ h ∈ (DirectSum.decompose (𝒜 : G → Submodule R A) b).support,
        (DirectSum.decompose (𝒜 : G → Submodule R A) b h : A) :=
      (DirectSum.sum_support_decompose (𝒜 : G → Submodule R A) b).symm
    conv_lhs => rw [ha, hb, Finset.sum_mul]
    simp_rw [Finset.mul_sum, map_sum]
    conv_rhs => rw [ha, hb, map_sum, map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    have hga := (DirectSum.decompose (𝒜 : G → Submodule R A) a g).property
    have hhb := (DirectSum.decompose (𝒜 : G → Submodule R A) b h).property
    have hprod := 𝒜.mul_mem hga hhb
    have hg_co : TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G)
        (DirectSum.decompose (𝒜 : G → Submodule R A) a g : A) =
        (DirectSum.decompose (𝒜 : G → Submodule R A) a g : A) ⊗ₜ[R]
          MonoidAlgebra.single g (1 : R) :=
      DirectSum.IsInternal.coact_monoidAlgebraComodule_of_mem hInt hga
    have hh_co : TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G)
        (DirectSum.decompose (𝒜 : G → Submodule R A) b h : A) =
        (DirectSum.decompose (𝒜 : G → Submodule R A) b h : A) ⊗ₜ[R]
          MonoidAlgebra.single h (1 : R) :=
      DirectSum.IsInternal.coact_monoidAlgebraComodule_of_mem hInt hhb
    have hgh_co : TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G)
        ((DirectSum.decompose (𝒜 : G → Submodule R A) a g : A) *
          (DirectSum.decompose (𝒜 : G → Submodule R A) b h : A)) =
        ((DirectSum.decompose (𝒜 : G → Submodule R A) a g : A) *
          (DirectSum.decompose (𝒜 : G → Submodule R A) b h : A)) ⊗ₜ[R]
            MonoidAlgebra.single (g * h) (1 : R) :=
      DirectSum.IsInternal.coact_monoidAlgebraComodule_of_mem hInt hprod
    change TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G) _ =
      TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G) _ *
        TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G) _
    rw [hgh_co, hg_co, hh_co, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
      one_mul]

/-- The coaction of `𝒜.toComoduleAlgebra` on an element `a ∈ 𝒜 g` is `a ↦ a ⊗ [g]`. -/
theorem coact_toComoduleAlgebra_of_mem (𝒜 : GroupGrading R G A) {g : G} {a : A}
    (ha : a ∈ 𝒜 g) :
    let _ := 𝒜.toComoduleAlgebra
    TauCeti.Comodule.coact (R := R) (C := MonoidAlgebra R G) a =
      a ⊗ₜ[R] MonoidAlgebra.single g (1 : R) := by
  let _ := Classical.decEq G
  exact DirectSum.IsInternal.coact_monoidAlgebraComodule_of_mem 𝒜.isInternal ha

/-- Weight spaces of `𝒜.toComoduleAlgebra` recover the homogeneous components `𝒜 g`. -/
theorem weightSpace_toComoduleAlgebra (𝒜 : GroupGrading R G A) (g : G) :
    let _ := 𝒜.toComoduleAlgebra
    TauCeti.Comodule.weightSpace R G A g = 𝒜 g := by
  let _ := Classical.decEq G
  exact DirectSum.IsInternal.weightSpace_monoidAlgebraComodule 𝒜.isInternal g

/-- The internal `G`-grading induced by a right `R[G]`-comodule algebra structure on `A`,
whose `g`-component is `{a ∈ A | coact a = a ⊗ [g]}`. -/
def ofComoduleAlgebra (c : TauCeti.ComoduleAlgebra R (MonoidAlgebra R G) A) :
    GroupGrading R G A where
  carrier := @TauCeti.Comodule.weightSpace R G A _ _ _ c.toComodule
  isInternal' := @TauCeti.Comodule.isInternal_weightSpace R G A _ _ _ c.toComodule
  one_mem' := by
    let _ := c
    rw [TauCeti.Comodule.mem_weightSpace, c.coact_one, Algebra.TensorProduct.one_def,
      MonoidAlgebra.one_def]
  mul_mem' {g h a b} ha hb := by
    let _ := c
    rw [TauCeti.Comodule.mem_weightSpace] at ha hb ⊢
    rw [c.coact_mul, ha, hb, Algebra.TensorProduct.tmul_mul_tmul, MonoidAlgebra.single_mul_single,
      one_mul]

@[simp, grind =]
theorem ofComoduleAlgebra_apply (c : TauCeti.ComoduleAlgebra R (MonoidAlgebra R G) A) (g : G) :
    ofComoduleAlgebra c g = @TauCeti.Comodule.weightSpace R G A _ _ _ c.toComodule g := rfl

@[simp]
theorem ofComoduleAlgebra_toComoduleAlgebra (𝒜 : GroupGrading R G A) :
    ofComoduleAlgebra 𝒜.toComoduleAlgebra = 𝒜 := by
  ext g a
  change a ∈ (ofComoduleAlgebra 𝒜.toComoduleAlgebra) g ↔ a ∈ 𝒜 g
  rw [ofComoduleAlgebra_apply]
  exact SetLike.ext_iff.mp (weightSpace_toComoduleAlgebra 𝒜 g) a

@[simp]
theorem toComoduleAlgebra_ofComoduleAlgebra
    (c : TauCeti.ComoduleAlgebra R (MonoidAlgebra R G) A) :
    (ofComoduleAlgebra c).toComoduleAlgebra = c := by
  let _ := Classical.decEq G
  apply TauCeti.ComoduleAlgebra.ext
  have huniq : c.toComodule =
      (ofComoduleAlgebra c).isInternal.monoidAlgebraComodule :=
    DirectSum.IsInternal.monoidAlgebraComodule_unique _ c.toComodule fun g v ↦
      (@TauCeti.Comodule.mem_weightSpace R G A _ _ _ c.toComodule g v.val).mp v.property
  exact huniq.symm

variable (R G A) in
/-- **Montgomery's bijection**: internal `G`-gradings on an `R`-algebra `A` are in canonical
bijection with right `R[G]`-comodule algebra structures on `A`, sending `𝒜` to `𝒜.toComoduleAlgebra`
and conversely mapping `ρ : A →ₐ[R] A ⊗ R[G]` to `A_g = {a ∈ A | ρ(a) = a ⊗ [g]}`. -/
noncomputable def _root_.TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra :
    GroupGrading R G A ≃ TauCeti.ComoduleAlgebra R (MonoidAlgebra R G) A where
  toFun := toComoduleAlgebra
  invFun := ofComoduleAlgebra
  left_inv := ofComoduleAlgebra_toComoduleAlgebra
  right_inv := toComoduleAlgebra_ofComoduleAlgebra

/-- Definitional unfolding of `TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra`. -/
theorem groupGradingEquivComoduleAlgebra_def :
    TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra R G A =
      { toFun := toComoduleAlgebra
        invFun := ofComoduleAlgebra
        left_inv := ofComoduleAlgebra_toComoduleAlgebra
        right_inv := toComoduleAlgebra_ofComoduleAlgebra } := rfl

@[simp, grind =]
theorem groupGradingEquivComoduleAlgebra_apply (𝒜 : GroupGrading R G A) :
    TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra R G A 𝒜 = 𝒜.toComoduleAlgebra := rfl

@[simp, grind =]
theorem groupGradingEquivComoduleAlgebra_symm_apply
    (c : TauCeti.ComoduleAlgebra R (MonoidAlgebra R G) A) (g : G) :
    (TauCeti.ComoduleAlgebra.groupGradingEquivComoduleAlgebra R G A).symm c g =
      @TauCeti.Comodule.weightSpace R G A _ _ _ c.toComodule g := rfl

/-- Under Montgomery's correspondence, the trivial `G`-grading corresponds to the trivial right
`R[G]`-comodule algebra `TauCeti.Comodule.isRightComoduleAlgebra_trivial.toComoduleAlgebra`. -/
theorem toComoduleAlgebra_trivial :
    (GroupGrading.trivial R G A).toComoduleAlgebra =
      (TauCeti.Comodule.isRightComoduleAlgebra_trivial (R := R) (C := MonoidAlgebra R G)
        (A := A)).toComoduleAlgebra := by
  apply TauCeti.ComoduleAlgebra.ext
  apply TauCeti.Comodule.ext
  ext a
  have hmem : a ∈ GroupGrading.trivial R G A 1 := by simp
  have hco := coact_toComoduleAlgebra_of_mem (GroupGrading.trivial R G A) hmem
  change (GroupGrading.trivial R G A).toComodule.coact a =
    (TauCeti.Comodule.isRightComoduleAlgebra_trivial (R := R) (C := MonoidAlgebra R G)
      (A := A)).toComoduleAlgebra.toComodule.coact a
  rw [hco, TauCeti.IsRightComoduleAlgebra.toComoduleAlgebra_toComodule, ← MonoidAlgebra.one_def]
  exact (TauCeti.Comodule.trivial_coact_apply (R := R) (C := MonoidAlgebra R G) a).symm

/-- Two `G`-gradings on `A` are isomorphic as gradings if and only if their associated right
`R[G]`-comodule algebras are isomorphic as right `R[G]`-comodule algebras. -/
theorem isomorphic_iff_nonempty_comoduleEquiv (𝒜 ℬ : GroupGrading R G A) :
    𝒜.Isomorphic ℬ ↔
      Nonempty (@TauCeti.ComoduleAlgebra.Equiv R (MonoidAlgebra R G) A A _ _ _ _ _
        𝒜.toComoduleAlgebra _ _ ℬ.toComoduleAlgebra) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨@TauCeti.ComoduleAlgebra.Equiv.mk R (MonoidAlgebra R G) A A _ _ _ _ _
      𝒜.toComoduleAlgebra _ _ ℬ.toComoduleAlgebra w ?_⟩
    classical
    let _ := 𝒜.isInternal.chooseDecomposition
    apply AlgHom.ext
    intro a
    simp only [AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply]
    conv_lhs => rw [← DirectSum.sum_support_decompose (𝒜 : G → Submodule R A) a]
    conv_rhs => rw [← DirectSum.sum_support_decompose (𝒜 : G → Submodule R A) a]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hmem : (DirectSum.decompose (𝒜 : G → Submodule R A) a g : A) ∈ 𝒜 g :=
      (DirectSum.decompose (𝒜 : G → Submodule R A) a g).property
    have hcoA := coact_toComoduleAlgebra_of_mem 𝒜 hmem
    have hcoB := coact_toComoduleAlgebra_of_mem ℬ (hw g _ hmem)
    change ℬ.toComodule.coact (w (DirectSum.decompose (𝒜 : G → Submodule R A) a g : A)) =
      (Algebra.TensorProduct.map (w : A →ₐ[R] A) (AlgHom.id R (MonoidAlgebra R G)))
        (𝒜.toComodule.coact (DirectSum.decompose (𝒜 : G → Submodule R A) a g : A))
    rw [hcoA, hcoB, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    rfl
  · rintro ⟨⟨w, hw⟩⟩
    refine ⟨w, fun g a ha ↦ ?_⟩
    have hco := DFunLike.congr_fun hw a
    simp only [AlgHom.comp_apply, TauCeti.ComoduleAlgebra.coactAlgHom_apply] at hco
    have hcoA := coact_toComoduleAlgebra_of_mem 𝒜 ha
    change ℬ.toComodule.coact (w a) =
      (Algebra.TensorProduct.map (w : A →ₐ[R] A) (AlgHom.id R (MonoidAlgebra R G)))
        (𝒜.toComodule.coact a) at hco
    rw [hcoA, Algebra.TensorProduct.map_tmul, AlgHom.id_apply] at hco
    let _ := ℬ.toComoduleAlgebra
    rw [← weightSpace_toComoduleAlgebra ℬ g, TauCeti.Comodule.mem_weightSpace]
    exact hco

end MontgomeryCorrespondence

/-! ### 6. Monoid-algebra grading and concrete `[Nontrivial]` witnesses over `ℚ` -/

section Witnesses

variable (R : Type*) (G : Type*) [CommSemiring R] [Monoid G]

/-- The canonical `G`-grading on the monoid algebra `MonoidAlgebra R G`, whose `g`-homogeneous
component is the `R`-span of `MonoidAlgebra.single g 1`. -/
noncomputable def monoidAlgebraSelf : GroupGrading R G (MonoidAlgebra R G) where
  carrier := fun g ↦ R ∙ MonoidAlgebra.single g (1 : R)
  isInternal' := by
    let _ := Classical.decEq G
    let c : G → Submodule R (MonoidAlgebra R G) := fun g ↦ R ∙ MonoidAlgebra.single g (1 : R)
    refine ⟨fun x y hxy ↦ DFinsupp.ext fun g ↦ Subtype.ext ?_, fun p ↦ ?_⟩
    · have hcoeff : ∀ (z : ⨁ h : G, c h),
          (DirectSum.coeAddMonoidHom c z).coeff g = (z g : MonoidAlgebra R G).coeff g := by
        intro z
        induction z using DirectSum.induction_on with
        | zero => simp
        | of h v =>
          rw [DirectSum.coeAddMonoidHom_of]
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp v.property
          by_cases hhg : h = g
          · subst hhg; rw [DirectSum.of_eq_same]
          · rw [DirectSum.of_apply]
            simp [← hr, hhg]
        | add _ _ hx hy =>
          rw [map_add, DirectSum.add_apply, Submodule.coe_add]
          change (DirectSum.coeAddMonoidHom c _).coeff g +
              (DirectSum.coeAddMonoidHom c _).coeff g =
            (↑(_ : c g) : MonoidAlgebra R G).coeff g + (↑(_ : c g) : MonoidAlgebra R G).coeff g
          rw [hx, hy]
      obtain ⟨rx, hrx⟩ := Submodule.mem_span_singleton.mp (x g).property
      obtain ⟨ry, hry⟩ := Submodule.mem_span_singleton.mp (y g).property
      have hcg := (hcoeff x).symm.trans (congrArg (fun p : MonoidAlgebra R G ↦ p.coeff g) hxy)
        |>.trans (hcoeff y)
      rw [← hrx, ← hry] at hcg ⊢
      simp only [MonoidAlgebra.smul_single, smul_eq_mul, mul_one, MonoidAlgebra.coeff_single,
        Finsupp.single_eq_same] at hcg
      rw [hcg]
    · refine ⟨∑ g ∈ p.coeff.support,
          DirectSum.of (fun h ↦ R ∙ MonoidAlgebra.single h (1 : R)) g
            ⟨p.coeff g • MonoidAlgebra.single g (1 : R),
              Submodule.smul_mem _ _ (Submodule.subset_span rfl)⟩, ?_⟩
      rw [map_sum]
      simp_rw [DirectSum.coeAddMonoidHom_of, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      exact MonoidAlgebra.sum_coeff_single p
  one_mem' := by
    rw [MonoidAlgebra.one_def]
    exact Submodule.subset_span rfl
  mul_mem' {g h a b} ha hb := by
    obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, MonoidAlgebra.single_mul_single, mul_one,
      smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

@[simp]
theorem monoidAlgebraSelf_apply (g : G) :
    monoidAlgebraSelf R G g = R ∙ MonoidAlgebra.single g (1 : R) := rfl

/-- Under Montgomery's correspondence, `monoidAlgebraSelf R G` matches the regular comodule
algebra `TauCeti.ComoduleAlgebra.instSelf R (MonoidAlgebra R G)`. -/
theorem toComoduleAlgebra_monoidAlgebraSelf :
    (monoidAlgebraSelf R G).toComoduleAlgebra =
      TauCeti.ComoduleAlgebra.instSelf R (MonoidAlgebra R G) := by
  apply TauCeti.ComoduleAlgebra.ext
  apply TauCeti.Comodule.ext
  refine MonoidAlgebra.lhom_ext' fun g ↦ LinearMap.ext fun r ↦ ?_
  simp only [LinearMap.comp_apply, MonoidAlgebra.lsingle_apply]
  have hr : r • MonoidAlgebra.single g (1 : R) = MonoidAlgebra.single g r := by
    simp [MonoidAlgebra.smul_single]
  have h1 : MonoidAlgebra.single g r ∈ monoidAlgebraSelf R G g := by
    rw [← hr]
    exact Submodule.smul_mem _ r (Submodule.subset_span rfl)
  have hco := coact_toComoduleAlgebra_of_mem (monoidAlgebraSelf R G) h1
  change (monoidAlgebraSelf R G).toComodule.coact (MonoidAlgebra.single g r) =
    (TauCeti.ComoduleAlgebra.instSelf R (MonoidAlgebra R G)).toComodule.coact
      (MonoidAlgebra.single g r)
  rw [hco]
  change MonoidAlgebra.single g r ⊗ₜ[R] MonoidAlgebra.single g (1 : R) =
    Coalgebra.comul (R := R) (MonoidAlgebra.single g r)
  rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply, _root_.TensorProduct.map_tmul,
    MonoidAlgebra.lsingle_apply, MonoidAlgebra.lsingle_apply, ← hr, _root_.TensorProduct.tmul_smul,
    ← _root_.TensorProduct.smul_tmul']

/-- Positive `[Nontrivial]` witness over `ℚ`: the `Multiplicative (ZMod 2)`-parity grading on
`DualNumber ℚ` placing `ℚ ∙ 1` in degree `1` and `ℚ ∙ ε` in degree `Multiplicative.ofAdd 1`. -/
noncomputable def dualNumberParity :
    GroupGrading ℚ (Multiplicative (ZMod 2)) (DualNumber ℚ) :=
  ofGroup
    (fun g : Multiplicative (ZMod 2) ↦
      if g = 1 then ℚ ∙ (1 : DualNumber ℚ) else ℚ ∙ (DualNumber.eps : DualNumber ℚ))
    (by
      let c : Multiplicative (ZMod 2) → Submodule ℚ (DualNumber ℚ) :=
        fun g ↦ if g = 1 then ℚ ∙ (1 : DualNumber ℚ) else ℚ ∙ (DualNumber.eps : DualNumber ℚ)
      let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      have hσ : σ ≠ 1 := by decide
      have hne_all : ∀ g : Multiplicative (ZMod 2), g ≠ 1 → g = σ := by
        intro g hg
        fin_cases g
        · exact absurd rfl hg
        · rfl
      have hInt : DirectSum.IsInternal c := by
        refine ⟨fun x y hxy ↦ DFinsupp.ext fun g ↦ Subtype.ext ?_, fun v ↦ ?_⟩
        · have hexpand : ∀ z : ⨁ h : Multiplicative (ZMod 2), c h,
              DirectSum.coeAddMonoidHom c z = (z 1 : DualNumber ℚ) + (z σ : DualNumber ℚ) := by
            intro z
            induction z using DirectSum.induction_on with
            | zero => simp
            | of h w =>
              rw [DirectSum.coeAddMonoidHom_of]
              by_cases hh : h = 1
              · subst hh
                have h0 : ((DirectSum.of (fun h ↦ c h) 1 w) σ : DualNumber ℚ) = 0 := by
                  rw [DirectSum.of_apply]
                  simp [hσ.symm]
                rw [DirectSum.of_eq_same, h0, add_zero]
              · obtain rfl := hne_all h hh
                have h0 : ((DirectSum.of (fun h ↦ c h) σ w) 1 : DualNumber ℚ) = 0 := by
                  rw [DirectSum.of_apply]
                  simp [hσ]
                rw [DirectSum.of_eq_same, h0, zero_add]
            | add _ _ hx hy =>
              rw [map_add, DirectSum.add_apply, DirectSum.add_apply, Submodule.coe_add,
                Submodule.coe_add, hx, hy]
              abel
          have hsum := (hexpand x).symm.trans (hxy.trans (hexpand y))
          obtain ⟨a1, ha1⟩ := Submodule.mem_span_singleton.mp <| by
            have := (x 1).property; simpa [c] using this
          obtain ⟨a2, ha2⟩ := Submodule.mem_span_singleton.mp <| by
            have := (x σ).property; simpa [c, hσ] using this
          obtain ⟨b1, hb1⟩ := Submodule.mem_span_singleton.mp <| by
            have := (y 1).property; simpa [c] using this
          obtain ⟨b2, hb2⟩ := Submodule.mem_span_singleton.mp <| by
            have := (y σ).property; simpa [c, hσ] using this
          rw [← ha1, ← ha2, ← hb1, ← hb2] at hsum
          have hfst := congrArg TrivSqZeroExt.fst hsum
          have hsnd := congrArg TrivSqZeroExt.snd hsum
          simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.fst_smul,
            TrivSqZeroExt.snd_smul, smul_eq_mul, TrivSqZeroExt.fst_one, DualNumber.fst_eps,
            TrivSqZeroExt.snd_one, DualNumber.snd_eps, mul_one, mul_zero, add_zero, zero_add]
            at hfst hsnd
          by_cases hg : g = 1
          · subst hg; rw [← ha1, ← hb1, hfst]
          · obtain rfl := hne_all g hg; rw [← ha2, ← hb2, hsnd]
        · have hv1 : v.fst • (1 : DualNumber ℚ) ∈ c 1 := by
            simp only [c, ↓reduceIte]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          have hv2 : v.snd • (DualNumber.eps : DualNumber ℚ) ∈ c σ := by
            simp only [c, hσ, ↓reduceIte]
            exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
          refine ⟨DirectSum.of (fun h ↦ c h) 1 ⟨_, hv1⟩ +
              DirectSum.of (fun h ↦ c h) σ ⟨_, hv2⟩, ?_⟩
          rw [map_add, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]
          ext <;> simp
      convert hInt)
    (by
      intro g h a b ha hb
      by_cases hg : g = 1 <;> by_cases hh : h = 1
      · subst hg; subst hh
        simp only [↓reduceIte, mul_one] at ha hb ⊢
        obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · subst hg
        simp only [↓reduceIte, hh, one_mul] at ha hb ⊢
        obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · subst hh
        simp only [↓reduceIte, hg, mul_one] at ha hb ⊢
        obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_one, smul_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · have hgh : g * h = 1 := by
          fin_cases g <;> fin_cases h <;> first | exact absurd rfl hg | exact absurd rfl hh | rfl
        simp only [hg, hh, hgh, ↓reduceIte] at ha hb ⊢
        obtain ⟨ra, rfl⟩ := Submodule.mem_span_singleton.mp ha
        obtain ⟨rb, rfl⟩ := Submodule.mem_span_singleton.mp hb
        rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, DualNumber.eps_mul_eps, smul_zero,
          smul_zero]
        exact Submodule.zero_mem _)

@[simp]
theorem dualNumberParity_apply (g : Multiplicative (ZMod 2)) :
    dualNumberParity g =
      if g = 1 then ℚ ∙ (1 : DualNumber ℚ) else ℚ ∙ (DualNumber.eps : DualNumber ℚ) := rfl

/-- Negative `[Nontrivial]` witness over `ℚ`: `dualNumberParity` is not isomorphic as a grading
to the trivial `Multiplicative (ZMod 2)`-grading on `DualNumber ℚ`. -/
theorem not_isomorphic_dualNumberParity_trivial :
    ¬ dualNumberParity.Isomorphic
      (GroupGrading.trivial ℚ (Multiplicative (ZMod 2)) (DualNumber ℚ)) := by
  intro ⟨w, hw⟩
  let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hσ : σ ≠ 1 := by decide
  have hmem : (DualNumber.eps : DualNumber ℚ) ∈ dualNumberParity σ := by
    rw [dualNumberParity_apply]
    simp only [hσ, ↓reduceIte]
    exact Submodule.subset_span rfl
  have hw0 := hw σ DualNumber.eps hmem
  rw [trivial_apply_ne ℚ (Multiplicative (ZMod 2)) (DualNumber ℚ) hσ, Submodule.mem_bot] at hw0
  have heps0 : (DualNumber.eps : DualNumber ℚ) = 0 := w.injective (hw0.trans (map_zero w).symm)
  have h1 : (1 : ℚ) = 0 := congrArg TrivSqZeroExt.snd heps0
  exact one_ne_zero h1

/-- Nonabelian `[Group G]` grading witness over `ℚ`: the `S₃ = Equiv.Perm (Fin 3)`-grading on
`ℚ[S₃]` has non-commuting homogeneous elements whose grading isomorphism equivalence translates
directly into a comodule-algebra automorphism witness. -/
theorem permThreeNonabelian_witness :
    ∃ (σ τ : Equiv.Perm (Fin 3)),
      σ * τ ≠ τ * σ ∧
        MonoidAlgebra.single σ (1 : ℚ) * MonoidAlgebra.single τ (1 : ℚ) ∈
          monoidAlgebraSelf ℚ (Equiv.Perm (Fin 3)) (σ * τ) ∧
        (monoidAlgebraSelf ℚ (Equiv.Perm (Fin 3))).Isomorphic
          (monoidAlgebraSelf ℚ (Equiv.Perm (Fin 3))) := by
  refine ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide, ?_,
    isomorphic_equivalence.refl _⟩
  exact (monoidAlgebraSelf ℚ (Equiv.Perm (Fin 3))).mul_mem
    (Submodule.subset_span rfl) (Submodule.subset_span rfl)

end Witnesses

end GroupGrading

end Algebra
