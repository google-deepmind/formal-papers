module

public import PaperLib.Topology.Compactification.GleasonCover.BaireModMeager

import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.UrysohnsLemma

/-!
# Yosida Spectrum, Closed Unital Sublattice Duality, and Gleason Witnesses

This module develops Yosida's representation and contravariant spectral duality for closed unital
vector sublattices of `C(K, ℝ)` alongside nontriviality and sharpness witnesses for the Gleason
cover, category-preserving maps, and closed unital sublattices:

1. **Closed unital sublattices and unital Riesz homomorphisms**:
   `ContinuousMap.ClosedUnitalSublattice`, its complete lattice structure,
   `ContinuousMap.UnitalRieszHom`, contractivity, and isometry of injective unital Riesz
   homomorphisms.
2. **Yosida spectrum and duality**: the weak$^*$-compact Hausdorff `ContinuousMap.RieszSpectrum L`,
   surjectivity of point evaluation `evalSpectrum`, Yosida's representation theorem
   `yosidaEquiv : L ≃ₗᵢ[ℝ] C(RieszSpectrum L, ℝ)`, contravariant spectral functoriality, and
   spatial recovery `K ≃ₜ RieszSpectrum (⊤ : ClosedUnitalSublattice K)` for compact Hausdorff `K`.
3. **Witnesses**: homeomorphic Gleason cover on `Bool`, non-extremal disconnectedness and
   non-injective Gleason covering map on $[0, 1]$, a continuous map on $[0, 1]$ failing
   `IsCategoryPreserving`, and nontriviality `⊥ < ⊤` of `ClosedUnitalSublattice` on $[0, 1]$.

## Main declarations

- `ContinuousMap.ClosedUnitalSublattice`, `ContinuousMap.UnitalRieszHom`,
  `ContinuousMap.RieszSpectrum`, `ContinuousMap.RieszSpectrum.evalSpectrum`,
  `ContinuousMap.RieszSpectrum.evalSpectrum_surjective`,
  `ContinuousMap.RieszSpectrum.yosidaEquiv`, `ContinuousMap.RieszSpectrum.ofLE`,
  `ContinuousMap.RieszSpectrum.comap`, `ContinuousMap.RieszSpectrum.comapHomeomorph`,
  `ContinuousMap.RieszSpectrum.evalHomeomorph`
- `TopologicalSpace.gleasonCoverBoolHomeomorph`,
  `TopologicalSpace.extremallyDisconnected_gleasonCover_Icc_zero_one`,
  `TopologicalSpace.not_extremallyDisconnected_Icc_zero_one`,
  `TopologicalSpace.not_injective_gleasonCoverMap_Icc_zero_one`,
  `TopologicalSpace.not_isCategoryPreserving_const_Icc_zero_one`,
  `ContinuousMap.ClosedUnitalSublattice.bot_lt_top_Icc_zero_one`
-/

@[expose] public section

open Filter Function Order Set Topology

/-! ### 4. Yosida Spectrum and Duality for Closed Unital Vector Sublattices -/

namespace ContinuousMap

/-- A **closed unital vector sublattice** of `C(K, ℝ)` on a compact space `K`: a topologically
closed `ℝ`-submodule containing `1` and closed under pointwise binary joins `⊔` and meets `⊓`. -/
structure ClosedUnitalSublattice (K : Type*) [TopologicalSpace K] [CompactSpace K]
    extends Submodule ℝ C(K, ℝ) where
  /-- Closedness in the uniform norm topology on `C(K, ℝ)`. -/
  isClosed' : IsClosed (carrier : Set C(K, ℝ))
  /-- Containment of the constant unit function `1`. -/
  one_mem' : (1 : C(K, ℝ)) ∈ carrier
  /-- Closure under binary supremum `⊔`. -/
  sup_mem' : ∀ ⦃f g : C(K, ℝ)⦄, f ∈ carrier → g ∈ carrier → f ⊔ g ∈ carrier
  /-- Closure under binary infimum `⊓`. -/
  inf_mem' : ∀ ⦃f g : C(K, ℝ)⦄, f ∈ carrier → g ∈ carrier → f ⊓ g ∈ carrier

namespace ClosedUnitalSublattice

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

instance instSetLike : SetLike (ClosedUnitalSublattice K) C(K, ℝ) where
  coe L := L.carrier
  coe_injective L₁ L₂ h := by
    cases L₁; cases L₂; congr; exact SetLike.coe_injective h

@[ext] theorem ext {L₁ L₂ : ClosedUnitalSublattice K} (h : ∀ f, f ∈ L₁ ↔ f ∈ L₂) : L₁ = L₂ :=
  SetLike.ext h

instance instAddSubgroupClass : AddSubgroupClass (ClosedUnitalSublattice K) C(K, ℝ) where
  add_mem {L _ _} hf hg := L.add_mem' hf hg
  zero_mem L := L.zero_mem'
  neg_mem {L _} hf := L.toSubmodule.neg_mem hf

instance instSMulMemClass : SMulMemClass (ClosedUnitalSublattice K) ℝ C(K, ℝ) where
  smul_mem := by intro L c _ hf; exact L.smul_mem' c hf

instance instOneMemClass : OneMemClass (ClosedUnitalSublattice K) C(K, ℝ) where
  one_mem L := L.one_mem'

lemma isClosed (L : ClosedUnitalSublattice K) : IsClosed (L : Set C(K, ℝ)) := L.isClosed'

lemma sup_mem {L : ClosedUnitalSublattice K} {f g : C(K, ℝ)} (hf : f ∈ L) (hg : g ∈ L) :
    f ⊔ g ∈ L := L.sup_mem' hf hg

lemma inf_mem {L : ClosedUnitalSublattice K} {f g : C(K, ℝ)} (hf : f ∈ L) (hg : g ∈ L) :
    f ⊓ g ∈ L := L.inf_mem' hf hg

instance instCompleteSpace (L : ClosedUnitalSublattice K) : CompleteSpace L :=
  L.isClosed'.completeSpace_coe

instance instMaxCoe (L : ClosedUnitalSublattice K) : Max L :=
  ⟨fun f g ↦ ⟨f.val ⊔ g.val, L.sup_mem' f.property g.property⟩⟩

instance instMinCoe (L : ClosedUnitalSublattice K) : Min L :=
  ⟨fun f g ↦ ⟨f.val ⊓ g.val, L.inf_mem' f.property g.property⟩⟩

@[simp, norm_cast] lemma coe_one (L : ClosedUnitalSublattice K) :
    ((1 : L) : C(K, ℝ)) = 1 := rfl

@[simp, norm_cast] lemma coe_sup {L : ClosedUnitalSublattice K} (f g : L) :
    ((f ⊔ g : L) : C(K, ℝ)) = (f : C(K, ℝ)) ⊔ (g : C(K, ℝ)) := rfl

@[simp, norm_cast] lemma coe_inf {L : ClosedUnitalSublattice K} (f g : L) :
    ((f ⊓ g : L) : C(K, ℝ)) = (f : C(K, ℝ)) ⊓ (g : C(K, ℝ)) := rfl

instance instDistribLatticeCoe (L : ClosedUnitalSublattice K) : DistribLattice L :=
  { Subtype.coe_injective.lattice Subtype.val .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    le_sup_inf := fun _ _ _ _ ↦ le_sup_inf }

lemma inf_eq_neg_sup_neg {L : ClosedUnitalSublattice K} (f g : L) :
    f ⊓ g = -((-f) ⊔ (-g)) := by
  apply Subtype.ext; ext x
  change min (f.val x) (g.val x) = -max (-f.val x) (-g.val x)
  simp only [min_def, max_def]; split_ifs <;> linarith

lemma neg_norm_smul_one_le {L : ClosedUnitalSublattice K} (f : L) : -‖f‖ • (1 : L) ≤ f :=
  fun x ↦ by
    simpa using neg_le_of_abs_le ((f : C(K, ℝ)).norm_coe_le_norm x)

lemma le_norm_smul_one {L : ClosedUnitalSublattice K} (f : L) : f ≤ ‖f‖ • (1 : L) :=
  fun x ↦ by
    simpa using (le_abs_self _).trans ((f : C(K, ℝ)).norm_coe_le_norm x)

instance instPartialOrder : PartialOrder (ClosedUnitalSublattice K) :=
  PartialOrder.lift SetLike.coe SetLike.coe_injective

instance instTop : Top (ClosedUnitalSublattice K) where
  top :=
    { toSubmodule := ⊤
      isClosed' := isClosed_univ
      one_mem' := trivial
      sup_mem' := fun _ _ _ _ ↦ trivial
      inf_mem' := fun _ _ _ _ ↦ trivial }

@[simp] lemma mem_top (f : C(K, ℝ)) : f ∈ (⊤ : ClosedUnitalSublattice K) := trivial

instance instInfSet : InfSet (ClosedUnitalSublattice K) where
  sInf S :=
    { carrier := ⋂ L ∈ S, (L : Set C(K, ℝ))
      zero_mem' := mem_iInter₂.mpr fun L _ ↦ zero_mem L
      add_mem' := by
        intro _ _ hf hg
        exact mem_iInter₂.mpr fun L hL ↦ add_mem (mem_iInter₂.mp hf L hL) (mem_iInter₂.mp hg L hL)
      smul_mem' := fun c _ hf ↦ mem_iInter₂.mpr fun L hL ↦
        SMulMemClass.smul_mem c (mem_iInter₂.mp hf L hL)
      isClosed' := isClosed_biInter fun L _ ↦ L.isClosed'
      one_mem' := mem_iInter₂.mpr fun L _ ↦ L.one_mem'
      sup_mem' := by
        intro _ _ hf hg
        exact mem_iInter₂.mpr fun L hL ↦
          L.sup_mem' (mem_iInter₂.mp hf L hL) (mem_iInter₂.mp hg L hL)
      inf_mem' := by
        intro _ _ hf hg
        exact mem_iInter₂.mpr fun L hL ↦
          L.inf_mem' (mem_iInter₂.mp hf L hL) (mem_iInter₂.mp hg L hL) }

@[simp] lemma mem_sInf {S : Set (ClosedUnitalSublattice K)} {f : C(K, ℝ)} :
    f ∈ sInf S ↔ ∀ L ∈ S, f ∈ L := mem_iInter₂

noncomputable instance instCompleteLattice : CompleteLattice (ClosedUnitalSublattice K) :=
  { completeLatticeOfInf (ClosedUnitalSublattice K) fun _ ↦
      ⟨fun L hL _ hf ↦ mem_sInf.mp hf L hL, fun _ hM _ hf ↦ mem_sInf.mpr fun _ hL ↦ hM hL hf⟩ with
    le := (· ≤ ·)
    lt := (· < ·)
    top := instTop.top
    le_top := fun _ _ _ ↦ trivial }

/-- Canonical inclusion `L₁ → L₂` for `L₁ ≤ L₂`. -/
def inclusion {L₁ L₂ : ClosedUnitalSublattice K} (h : L₁ ≤ L₂) (f : L₁) : L₂ :=
  ⟨f.val, h f.property⟩

@[simp] lemma coe_inclusion {L₁ L₂ : ClosedUnitalSublattice K} (h : L₁ ≤ L₂) (f : L₁) :
    (inclusion h f : C(K, ℝ)) = f := rfl

end ClosedUnitalSublattice

/-- Bundled **unital Riesz (linear lattice) homomorphism** between `ℝ`-modules equipped with a
lattice structure and distinguished unit `1`. -/
@[ext]
structure UnitalRieszHom (A B : Type*) [AddCommGroup A] [Module ℝ A] [Lattice A] [One A]
    [AddCommGroup B] [Module ℝ B] [Lattice B] [One B] where
  /-- Underlying function `A → B`. -/
  toFun : A → B
  /-- Preservation of addition. -/
  map_add' : ∀ x y : A, toFun (x + y) = toFun x + toFun y
  /-- Preservation of real scalar multiplication. -/
  map_smul' : ∀ (c : ℝ) (x : A), toFun (c • x) = c • toFun x
  /-- Preservation of binary joins `⊔`. -/
  map_sup' : ∀ x y : A, toFun (x ⊔ y) = toFun x ⊔ toFun y
  /-- Preservation of the unit `1`. -/
  map_one' : toFun 1 = 1

namespace UnitalRieszHom

section General

variable {A B C : Type*} [AddCommGroup A] [Module ℝ A] [Lattice A] [One A]
  [AddCommGroup B] [Module ℝ B] [Lattice B] [One B]
  [AddCommGroup C] [Module ℝ C] [Lattice C] [One C]

instance instFunLike : FunLike (UnitalRieszHom A B) A B where
  coe := toFun
  coe_injective | ⟨_, _, _, _, _⟩, ⟨_, _, _, _, _⟩, rfl => rfl

/-- Underlying `ℝ`-linear map of a `UnitalRieszHom`. -/
def toLinearMap (T : UnitalRieszHom A B) : A →ₗ[ℝ] B where
  toFun := T
  map_add' := T.map_add'
  map_smul' := T.map_smul'

@[simp] lemma coe_toLinearMap (T : UnitalRieszHom A B) : (T.toLinearMap : A → B) = T := rfl

@[simp] lemma map_add (T : UnitalRieszHom A B) (x y : A) : T (x + y) = T x + T y := T.map_add' x y

@[simp] lemma map_smul (T : UnitalRieszHom A B) (c : ℝ) (x : A) : T (c • x) = c • T x :=
  T.map_smul' c x

@[simp] lemma map_sup (T : UnitalRieszHom A B) (x y : A) : T (x ⊔ y) = T x ⊔ T y := T.map_sup' x y

@[simp] lemma map_one (T : UnitalRieszHom A B) : T 1 = 1 := T.map_one'

@[simp] lemma map_zero (T : UnitalRieszHom A B) : T 0 = 0 := T.toLinearMap.map_zero

@[simp] lemma map_neg (T : UnitalRieszHom A B) (x : A) : T (-x) = -T x := T.toLinearMap.map_neg x

@[simp] lemma map_sub (T : UnitalRieszHom A B) (x y : A) : T (x - y) = T x - T y :=
  T.toLinearMap.map_sub x y

theorem monotone (T : UnitalRieszHom A B) : Monotone T := fun x y hxy ↦ by
  have h : T x ⊔ T y = T y := by rw [← T.map_sup, sup_eq_right.mpr hxy]
  exact sup_eq_right.mp h

/-- Composition of unital Riesz homomorphisms. -/
def comp (S : UnitalRieszHom B C) (T : UnitalRieszHom A B) : UnitalRieszHom A C where
  toFun := S ∘ T
  map_add' x y := by simp
  map_smul' c x := by simp
  map_sup' x y := by simp
  map_one' := by simp

@[simp] lemma comp_apply (S : UnitalRieszHom B C) (T : UnitalRieszHom A B) (x : A) :
    S.comp T x = S (T x) := rfl

/-- Inverse of a bijective unital Riesz homomorphism. -/
noncomputable def ofBijectiveSymm {T : UnitalRieszHom A B} (hT : Bijective T) :
    UnitalRieszHom B A :=
  let e := Equiv.ofBijective T hT
  have he : ∀ y, T (e.symm y) = y := e.apply_symm_apply
  { toFun := e.symm
    map_add' x y := e.injective <| by
      change T (e.symm (x + y)) = T (e.symm x + e.symm y)
      rw [he, T.map_add, he, he]
    map_smul' c x := e.injective <| by
      change T (e.symm (c • x)) = T (c • e.symm x)
      rw [he, T.map_smul, he]
    map_sup' x y := e.injective <| by
      change T (e.symm (x ⊔ y)) = T (e.symm x ⊔ e.symm y)
      rw [he, T.map_sup, he, he]
    map_one' := e.injective <| by
      change T (e.symm 1) = T 1
      rw [he, T.map_one] }

@[simp] lemma ofBijectiveSymm_apply_apply {T : UnitalRieszHom A B} (hT : Bijective T) (x : A) :
    ofBijectiveSymm hT (T x) = x :=
  (Equiv.ofBijective T hT).symm_apply_apply x

@[simp] lemma apply_ofBijectiveSymm_apply {T : UnitalRieszHom A B} (hT : Bijective T) (y : B) :
    T (ofBijectiveSymm hT y) = y :=
  (Equiv.ofBijective T hT).apply_symm_apply y

end General

/-- Identity unital Riesz homomorphism. -/
def id (A : Type*) [AddCommGroup A] [Module ℝ A] [Lattice A] [One A] : UnitalRieszHom A A where
  toFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_one' := rfl

@[simp] lemma id_apply {A : Type*} [AddCommGroup A] [Module ℝ A] [Lattice A] [One A] (x : A) :
    UnitalRieszHom.id A x = x := rfl

section SublatticeProps

variable {K₁ K₂ : Type*} [TopologicalSpace K₁] [CompactSpace K₁]
  [TopologicalSpace K₂] [CompactSpace K₂]
  {L₁ : ClosedUnitalSublattice K₁} {L₂ : ClosedUnitalSublattice K₂}

/-- Inclusion `L₁ ≤ L₂` as a `UnitalRieszHom`. -/
def ofLE {L L' : ClosedUnitalSublattice K₁} (h : L ≤ L') : UnitalRieszHom L L' where
  toFun := ClosedUnitalSublattice.inclusion h
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_sup' _ _ := rfl
  map_one' := rfl

@[simp] lemma map_inf_real (φ : UnitalRieszHom L₁ ℝ) (f g : L₁) : φ (f ⊓ g) = φ f ⊓ φ g := by
  rw [ClosedUnitalSublattice.inf_eq_neg_sup_neg, map_neg, map_sup, map_neg, map_neg]
  change -max (-φ f) (-φ g) = min (φ f) (φ g)
  simp only [min_def, max_def]; split_ifs <;> linarith

@[simp] lemma map_inf (T : UnitalRieszHom L₁ L₂) (f g : L₁) : T (f ⊓ g) = T f ⊓ T g := by
  rw [ClosedUnitalSublattice.inf_eq_neg_sup_neg, map_neg, map_sup, map_neg, map_neg,
    ClosedUnitalSublattice.inf_eq_neg_sup_neg]

theorem abs_apply_le_norm (φ : UnitalRieszHom L₁ ℝ) (f : L₁) : |φ f| ≤ ‖f‖ := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have h := φ.monotone (ClosedUnitalSublattice.neg_norm_smul_one_le f)
    simpa using h
  · have h := φ.monotone (ClosedUnitalSublattice.le_norm_smul_one f)
    simpa using h

/-- Every unital Riesz homomorphism between closed unital sublattices is contractive. -/
theorem norm_map_le (T : UnitalRieszHom L₁ L₂) (f : L₁) : ‖T f‖ ≤ ‖f‖ := by
  have hlo : -‖f‖ • (1 : L₂) ≤ T f := by
    simpa using T.monotone (ClosedUnitalSublattice.neg_norm_smul_one_le f)
  have hhi : T f ≤ ‖f‖ • (1 : L₂) := by
    simpa using T.monotone (ClosedUnitalSublattice.le_norm_smul_one f)
  refine (ContinuousMap.norm_le (T f : C(K₂, ℝ)) (norm_nonneg f)).mpr fun y ↦ abs_le.mpr ?_
  exact ⟨by simpa using hlo y, by simpa using hhi y⟩

/-- Every injective unital Riesz homomorphism between closed unital sublattices is isometric. -/
theorem norm_map_of_injective {T : UnitalRieszHom L₁ L₂} (hT : Injective T) (f : L₁) :
    ‖T f‖ = ‖f‖ := by
  refine le_antisymm (T.norm_map_le f) ?_
  let r : ℝ := ‖T f‖
  have hneg_le : -T f ≤ r • (1 : L₂) := fun y ↦ by
    simpa [r] using neg_le.mp (neg_le_of_abs_le ((T f : C(K₂, ℝ)).norm_coe_le_norm y))
  have habs_le : T (f ⊔ -f) ≤ r • (1 : L₂) := by
    rw [T.map_sup, T.map_neg]
    exact sup_le (ClosedUnitalSublattice.le_norm_smul_one (T f)) hneg_le
  have heq : T ((f ⊔ -f) ⊔ r • 1) = T (r • 1) := by
    rw [T.map_sup, T.map_smul, T.map_one]
    exact sup_eq_right.mpr habs_le
  have hle : f ⊔ -f ≤ r • (1 : L₁) := sup_eq_right.mp (hT heq)
  refine (ContinuousMap.norm_le (f : C(K₁, ℝ)) (norm_nonneg (T f))).mpr fun x ↦ ?_
  have hx : max (f.val x) (-f.val x) ≤ r := by simpa using hle x
  exact abs_le.mpr ⟨neg_le.mp ((le_max_right _ _).trans hx), (le_max_left _ _).trans hx⟩

end SublatticeProps

end UnitalRieszHom

/-- The **Riesz (Yosida) spectrum** $\Sigma(L)$ of a closed unital vector sublattice `L` of
`C(K, ℝ)`, consisting of all unital Riesz homomorphisms `φ : L → ℝ` equipped with the weak$^*$
topology of pointwise convergence on `L`. -/
@[ext]
structure RieszSpectrum {K : Type*} [TopologicalSpace K] [CompactSpace K]
    (L : ClosedUnitalSublattice K) extends UnitalRieszHom L ℝ

namespace RieszSpectrum

section Basic

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

instance instFunLike {L : ClosedUnitalSublattice K} : FunLike (RieszSpectrum L) L ℝ where
  coe φ := φ.toFun
  coe_injective
    | ⟨⟨_, _, _, _, _⟩⟩, ⟨⟨_, _, _, _, _⟩⟩, rfl => rfl

@[ext] lemma ext_apply {L : ClosedUnitalSublattice K} {φ ψ : RieszSpectrum L}
    (h : ∀ f : L, φ f = ψ f) : φ = ψ := DFunLike.ext φ ψ h

@[simp] lemma coe_mk {L : ClosedUnitalSublattice K} (φ : UnitalRieszHom L ℝ) :
    ((⟨φ⟩ : RieszSpectrum L) : L → ℝ) = φ := rfl

@[simp] lemma map_add {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) (f g : L) :
    φ (f + g) = φ f + φ g := φ.toUnitalRieszHom.map_add f g

@[simp] lemma map_smul {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) (c : ℝ) (f : L) :
    φ (c • f) = c * φ f := φ.toUnitalRieszHom.map_smul c f

@[simp] lemma map_sup {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) (f g : L) :
    φ (f ⊔ g) = max (φ f) (φ g) := φ.toUnitalRieszHom.map_sup f g

@[simp] lemma map_inf {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) (f g : L) :
    φ (f ⊓ g) = min (φ f) (φ g) := φ.toUnitalRieszHom.map_inf_real f g

@[simp] lemma map_one {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) : φ 1 = 1 :=
  φ.toUnitalRieszHom.map_one

@[simp] lemma map_zero {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) : φ 0 = 0 :=
  φ.toUnitalRieszHom.map_zero

@[simp] lemma map_neg {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) (f : L) :
    φ (-f) = -φ f := φ.toUnitalRieszHom.map_neg f

@[simp] lemma map_sub {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) (f g : L) :
    φ (f - g) = φ f - φ g := φ.toUnitalRieszHom.map_sub f g

theorem monotone {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) : Monotone φ :=
  φ.toUnitalRieszHom.monotone

theorem abs_apply_le_norm {L : ClosedUnitalSublattice K} (φ : RieszSpectrum L) (f : L) :
    |φ f| ≤ ‖f‖ := φ.toUnitalRieszHom.abs_apply_le_norm f

/-- Weak$^*$ topology on `RieszSpectrum L`, induced from the product space `L → ℝ`. -/
instance instTopologicalSpace {L : ClosedUnitalSublattice K} :
    TopologicalSpace (RieszSpectrum L) :=
  TopologicalSpace.induced (DFunLike.coe : RieszSpectrum L → (L → ℝ)) inferInstance

lemma isInducing_coe {L : ClosedUnitalSublattice K} :
    Topology.IsInducing (DFunLike.coe : RieszSpectrum L → (L → ℝ)) := ⟨rfl⟩

theorem continuous_iff {X : Type*} [TopologicalSpace X] {L : ClosedUnitalSublattice K}
    {g : X → RieszSpectrum L} :
    Continuous g ↔ ∀ f : L, Continuous fun x ↦ g x f := by
  rw [isInducing_coe.continuous_iff, continuous_pi_iff]; rfl

@[continuity, fun_prop]
theorem continuous_eval {L : ClosedUnitalSublattice K} (f : L) :
    Continuous fun φ : RieszSpectrum L ↦ φ f :=
  (continuous_apply f).comp isInducing_coe.continuous

instance instT2Space {L : ClosedUnitalSublattice K} : T2Space (RieszSpectrum L) :=
  Topology.IsEmbedding.t2Space ⟨isInducing_coe, DFunLike.coe_injective⟩

instance instCompactSpace {L : ClosedUnitalSublattice K} : CompactSpace (RieszSpectrum L) := by
  constructor
  rw [isInducing_coe.isCompact_iff, image_univ]
  let box : Set (L → ℝ) := Set.pi Set.univ fun f : L ↦ Set.Icc (-‖f‖) ‖f‖
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Set.range (DFunLike.coe : RieszSpectrum L → (L → ℝ)) ⊆ box := by
    rintro _ ⟨φ, rfl⟩ f -
    exact abs_le.mp (φ.abs_apply_le_norm f)
  let S_one : Set (L → ℝ) := {Φ | Φ 1 = 1}
  let S_add : Set (L → ℝ) := ⋂ (f : L) (g : L), {Φ | Φ (f + g) = Φ f + Φ g}
  let S_smul : Set (L → ℝ) := ⋂ (c : ℝ) (f : L), {Φ | Φ (c • f) = c * Φ f}
  let S_sup : Set (L → ℝ) := ⋂ (f : L) (g : L), {Φ | Φ (f ⊔ g) = max (Φ f) (Φ g)}
  have hrange : Set.range (DFunLike.coe : RieszSpectrum L → (L → ℝ)) =
      S_one ∩ S_add ∩ S_smul ∩ S_sup := by
    ext Φ
    simp only [mem_range, S_one, S_add, S_smul, S_sup, mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨by rintro ⟨φ, rfl⟩; exact ⟨⟨⟨φ.map_one, φ.map_add⟩, φ.map_smul⟩, φ.map_sup⟩,
      fun ⟨⟨⟨h1, hadd⟩, hsmul⟩, hsup⟩ ↦ ⟨⟨⟨Φ, hadd, hsmul, hsup, h1⟩⟩, rfl⟩⟩
  have hclosed : IsClosed (Set.range (DFunLike.coe : RieszSpectrum L → (L → ℝ))) := by
    rw [hrange]
    refine (((isClosed_eq (continuous_apply 1) continuous_const).inter ?_).inter ?_).inter ?_
    · exact isClosed_iInter fun f ↦ isClosed_iInter fun g ↦
        isClosed_eq (continuous_apply (f + g)) ((continuous_apply f).add (continuous_apply g))
    · exact isClosed_iInter fun c ↦ isClosed_iInter fun f ↦
        isClosed_eq (continuous_apply (c • f)) (continuous_const.mul (continuous_apply f))
    · exact isClosed_iInter fun f ↦ isClosed_iInter fun g ↦
        isClosed_eq (continuous_apply (f ⊔ g)) ((continuous_apply f).max (continuous_apply g))
  exact hbox.of_isClosed_subset hclosed hsub

/-- Natural point-evaluation map `K → RieszSpectrum L` sending `x : K` to `f ↦ f x`. -/
def evalSpectrum (L : ClosedUnitalSublattice K) (x : K) : RieszSpectrum L :=
  ⟨{ toFun := fun f ↦ (f : C(K, ℝ)) x
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl
     map_sup' := fun _ _ ↦ rfl
     map_one' := rfl }⟩

@[simp] lemma evalSpectrum_apply (L : ClosedUnitalSublattice K) (x : K) (f : L) :
    evalSpectrum L x f = (f : C(K, ℝ)) x := rfl

@[continuity, fun_prop]
theorem continuous_evalSpectrum (L : ClosedUnitalSublattice K) :
    Continuous (evalSpectrum L) :=
  continuous_iff.mpr fun f ↦ (f : C(K, ℝ)).continuous

/-- **Kakutani–Krein–Yosida Character Theorem**: every unital Riesz homomorphism `φ : L → ℝ` on a
closed unital sublattice `L` of `C(K, ℝ)` (`K` compact) is point evaluation at some `x : K`. -/
theorem evalSpectrum_surjective (L : ClosedUnitalSublattice K) :
    Surjective (evalSpectrum L) := by
  intro φ
  have hneK : Nonempty K := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h10 : (1 : L) = 0 := Subtype.ext (ContinuousMap.ext fun x ↦ (IsEmpty.false x).elim)
    have h1 : (1 : ℝ) = 0 := by
      calc (1 : ℝ) = φ 1 := φ.map_one.symm
        _ = φ 0 := congrArg φ h10
        _ = 0 := φ.map_zero
    exact one_ne_zero h1
  by_contra hnot
  have hsep : ∀ x : K, ∃ f : L, (f : C(K, ℝ)) x ≠ φ f := fun x ↦ by
    by_contra hall
    push Not at hall
    exact hnot ⟨x, ext_apply hall⟩
  choose f hf using hsep
  let g : K → L := fun x ↦ (f x - φ (f x) • 1) ⊔ -(f x - φ (f x) • 1)
  have hφg : ∀ x : K, φ (g x) = 0 := fun x ↦ by
    simp [g]
  have hg_val : ∀ x y : K, (g x : C(K, ℝ)) y = |(f x : C(K, ℝ)) y - φ (f x)| := fun x y ↦ by
    change max ((f x : C(K, ℝ)) y - φ (f x) * 1) (-((f x : C(K, ℝ)) y - φ (f x) * 1)) = _
    rw [mul_one, ← abs_eq_max_neg]
  have hcov : (Set.univ : Set K) ⊆ ⋃ x : K, {y : K | 0 < (g x : C(K, ℝ)) y} := fun x _ ↦
    mem_iUnion.mpr ⟨x, by rw [mem_ofPred_eq, hg_val]; exact abs_pos.mpr (sub_ne_zero.mpr (hf x))⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : K ↦ {y : K | 0 < (g x : C(K, ℝ)) y})
    (fun x ↦ isOpen_lt continuous_const (g x : C(K, ℝ)).continuous) hcov
  let G : L := ∑ x ∈ t, g x
  have hφG : φ G = 0 := by
    change φ.toUnitalRieszHom.toLinearMap (∑ x ∈ t, g x) = 0
    rw [map_sum]; exact Finset.sum_eq_zero fun x _ ↦ hφg x
  have hGpos : ∀ y : K, 0 < (G : C(K, ℝ)) y := fun y ↦ by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.mp (ht (mem_univ y))
    let ev : L →+ ℝ :=
      { toFun := fun h ↦ (h : C(K, ℝ)) y, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    have hval : (G : C(K, ℝ)) y = ∑ z ∈ t, (g z : C(K, ℝ)) y := map_sum ev g t
    rw [hval]
    exact lt_of_lt_of_le hyx
      (Finset.single_le_sum (f := fun z ↦ (g z : C(K, ℝ)) y)
        (fun z _ ↦ by rw [hg_val]; exact abs_nonneg _) hxt)
  obtain ⟨y₀, -, hy₀_min⟩ :=
    isCompact_univ.exists_isMinOn univ_nonempty (G : C(K, ℝ)).continuous.continuousOn
  let m : ℝ := (G : C(K, ℝ)) y₀
  have hm_pos : 0 < m := hGpos y₀
  have hm_le : m • (1 : L) ≤ G := fun y ↦ by
    simpa [m] using hy₀_min (mem_univ y)
  have hle0 : m ≤ 0 := by
    have h := φ.monotone hm_le
    simpa [hφG] using h
  linarith

/-- Linear isometry `L →ₗᵢ[ℝ] C(RieszSpectrum L, ℝ)` prior to upgrading to Yosida's equivalence. -/
noncomputable def yosidaLI (L : ClosedUnitalSublattice K) :
    L →ₗᵢ[ℝ] C(RieszSpectrum L, ℝ) where
  toFun f := ⟨fun φ ↦ φ f, continuous_eval f⟩
  map_add' _ _ := by ext φ; exact φ.map_add _ _
  map_smul' _ _ := by ext φ; exact φ.map_smul _ _
  norm_map' f := le_antisymm
    ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun φ ↦ φ.abs_apply_le_norm f)
    ((ContinuousMap.norm_le (f : C(K, ℝ)) (norm_nonneg _)).mpr fun x ↦ by
      simpa using (⟨fun φ ↦ φ f, continuous_eval f⟩ : C(RieszSpectrum L, ℝ)).norm_coe_le_norm
        (evalSpectrum L x))

lemma yosidaLI_one (L : ClosedUnitalSublattice K) : yosidaLI L 1 = 1 := by
  ext φ; exact φ.map_one

lemma yosidaLI_sup (L : ClosedUnitalSublattice K) (f g : L) :
    yosidaLI L (f ⊔ g) = yosidaLI L f ⊔ yosidaLI L g := by
  ext φ; exact φ.map_sup f g

lemma yosidaLI_inf (L : ClosedUnitalSublattice K) (f g : L) :
    yosidaLI L (f ⊓ g) = yosidaLI L f ⊓ yosidaLI L g := by
  ext φ; exact φ.map_inf f g

theorem surjective_yosidaLI (L : ClosedUnitalSublattice K) : Surjective (yosidaLI L) := by
  let Φ := yosidaLI L
  let S : Submodule ℝ C(RieszSpectrum L, ℝ) := LinearMap.range Φ.toLinearMap
  have hS_coe : (S : Set C(RieszSpectrum L, ℝ)) = Set.range Φ := LinearMap.coe_range Φ.toLinearMap
  have hclosed : IsClosed (S : Set C(RieszSpectrum L, ℝ)) :=
    hS_coe ▸ Φ.isometry.isUniformInducing.isComplete_range.isClosed
  have honeS : (1 : C(RieszSpectrum L, ℝ)) ∈ S :=
    LinearMap.mem_range.mpr ⟨1, yosidaLI_one L⟩
  have hsupS : ∀ u ∈ (S : Set C(RieszSpectrum L, ℝ)), ∀ v ∈ (S : Set C(RieszSpectrum L, ℝ)),
      u ⊔ v ∈ (S : Set C(RieszSpectrum L, ℝ)) := by
    intro u hu v hv
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hu)
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hv)
    exact LinearMap.mem_range.mpr ⟨f ⊔ g, yosidaLI_sup L f g⟩
  have hinfS : ∀ u ∈ (S : Set C(RieszSpectrum L, ℝ)), ∀ v ∈ (S : Set C(RieszSpectrum L, ℝ)),
      u ⊓ v ∈ (S : Set C(RieszSpectrum L, ℝ)) := by
    intro u hu v hv
    obtain ⟨f, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hu)
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp (SetLike.mem_coe.mp hv)
    exact LinearMap.mem_range.mpr ⟨f ⊓ g, yosidaLI_inf L f g⟩
  have hsepStrong : (S : Set C(RieszSpectrum L, ℝ)).SeparatesPointsStrongly := by
    intro v φ ψ
    by_cases hxy : φ = ψ
    · subst hxy
      exact ⟨v φ • (1 : C(RieszSpectrum L, ℝ)), S.smul_mem (v φ) honeS, by simp, by simp⟩
    · obtain ⟨f, hf⟩ := not_forall.mp (mt ext_apply hxy)
      let u : C(RieszSpectrum L, ℝ) := Φ f
      have huS : u ∈ S := LinearMap.mem_range_self Φ.toLinearMap f
      have hsub : u φ - u ψ ≠ 0 := sub_ne_zero.mpr hf
      let g : C(RieszSpectrum L, ℝ) :=
        ((v φ - v ψ) / (u φ - u ψ)) • (u - u ψ • (1 : C(RieszSpectrum L, ℝ))) + v ψ • 1
      have hgS : g ∈ S := S.add_mem
        (S.smul_mem _ (S.sub_mem huS (S.smul_mem _ honeS))) (S.smul_mem _ honeS)
      exact ⟨g, hgS, by simp [g, div_mul_cancel₀ _ hsub], by simp [g]⟩
  have htop := ContinuousMap.sublattice_closure_eq_top (S : Set C(RieszSpectrum L, ℝ))
    ⟨1, honeS⟩ hinfS hsupS hsepStrong
  rw [hclosed.closure_eq] at htop
  intro u
  have hu : u ∈ S := SetLike.mem_coe.mp (htop.symm ▸ trivial)
  exact LinearMap.mem_range.mp hu

/-- **Yosida Representation Theorem**: canonical surjective linear lattice isometry
`L ≃ₗᵢ[ℝ] C(RieszSpectrum L, ℝ)` sending `f : L` to evaluation `φ ↦ φ f`. -/
noncomputable def yosidaEquiv (L : ClosedUnitalSublattice K) :
    L ≃ₗᵢ[ℝ] C(RieszSpectrum L, ℝ) :=
  LinearIsometryEquiv.ofSurjective (yosidaLI L) (surjective_yosidaLI L)

@[simp] lemma yosidaEquiv_apply (L : ClosedUnitalSublattice K) (f : L) (φ : RieszSpectrum L) :
    yosidaEquiv L f φ = φ f := rfl

@[simp] lemma yosidaEquiv_one (L : ClosedUnitalSublattice K) : yosidaEquiv L 1 = 1 :=
  yosidaLI_one L

@[simp] lemma yosidaEquiv_sup (L : ClosedUnitalSublattice K) (f g : L) :
    yosidaEquiv L (f ⊔ g) = yosidaEquiv L f ⊔ yosidaEquiv L g :=
  yosidaLI_sup L f g

@[simp] lemma yosidaEquiv_inf (L : ClosedUnitalSublattice K) (f g : L) :
    yosidaEquiv L (f ⊓ g) = yosidaEquiv L f ⊓ yosidaEquiv L g :=
  yosidaLI_inf L f g

@[simp] lemma yosidaEquiv_evalSpectrum (L : ClosedUnitalSublattice K) (f : L) (x : K) :
    yosidaEquiv L f (evalSpectrum L x) = (f : C(K, ℝ)) x := rfl

end Basic

section Functoriality

variable {K₁ K₂ K₃ : Type*} [TopologicalSpace K₁] [CompactSpace K₁]
  [TopologicalSpace K₂] [CompactSpace K₂] [TopologicalSpace K₃] [CompactSpace K₃]
  {L₁ : ClosedUnitalSublattice K₁} {L₂ : ClosedUnitalSublattice K₂}
  {L₃ : ClosedUnitalSublattice K₃}

/-- Contravariant spectral map `RieszSpectrum L₂ → RieszSpectrum L₁` induced by a unital Riesz
homomorphism `T : UnitalRieszHom L₁ L₂` via precomposition (`ψ ↦ ψ ∘ T`). -/
noncomputable def comap (T : UnitalRieszHom L₁ L₂) (ψ : RieszSpectrum L₂) : RieszSpectrum L₁ :=
  ⟨ψ.toUnitalRieszHom.comp T⟩

@[simp] lemma comap_apply (T : UnitalRieszHom L₁ L₂) (ψ : RieszSpectrum L₂) (f : L₁) :
    comap T ψ f = ψ (T f) := rfl

@[continuity, fun_prop]
theorem continuous_comap (T : UnitalRieszHom L₁ L₂) : Continuous (comap T) :=
  continuous_iff.mpr fun f ↦ continuous_eval (T f)

@[simp] theorem comap_id :
    comap (UnitalRieszHom.id L₁) = _root_.id := by
  funext φ; ext f; rfl

@[simp] theorem comap_comp (S : UnitalRieszHom L₂ L₃) (T : UnitalRieszHom L₁ L₂) :
    comap (S.comp T) = comap T ∘ comap S := by
  funext χ; ext f; rfl

/-- Restriction map `RieszSpectrum L' → RieszSpectrum L` associated to an inclusion `h : L ≤ L'`
of closed unital sublattices of `C(K₁, ℝ)`. -/
noncomputable def ofLE {L L' : ClosedUnitalSublattice K₁} (h : L ≤ L') :
    RieszSpectrum L' → RieszSpectrum L :=
  comap (UnitalRieszHom.ofLE h)

@[simp] lemma ofLE_apply {L L' : ClosedUnitalSublattice K₁} (h : L ≤ L')
    (ψ : RieszSpectrum L') (f : L) :
    ofLE h ψ f = ψ (ClosedUnitalSublattice.inclusion h f) := rfl

@[continuity, fun_prop]
theorem continuous_ofLE {L L' : ClosedUnitalSublattice K₁} (h : L ≤ L') :
    Continuous (ofLE h) :=
  continuous_comap (UnitalRieszHom.ofLE h)

@[simp] theorem ofLE_evalSpectrum {L L' : ClosedUnitalSublattice K₁} (h : L ≤ L') (x : K₁) :
    ofLE h (evalSpectrum L' x) = evalSpectrum L x := by
  ext f; rfl

/-- Restriction `ofLE h : RieszSpectrum L' → RieszSpectrum L` is surjective for any `L ≤ L'`. -/
theorem ofLE_surjective {L L' : ClosedUnitalSublattice K₁} (h : L ≤ L') :
    Surjective (ofLE h) := by
  have hcomp : ofLE h ∘ evalSpectrum L' = evalSpectrum L := funext (ofLE_evalSpectrum h)
  exact Surjective.of_comp (hcomp.symm ▸ evalSpectrum_surjective L)

/-- Homeomorphism `RieszSpectrum L₂ ≃ₜ RieszSpectrum L₁` induced by a bijective unital Riesz
homomorphism `T : UnitalRieszHom L₁ L₂`. -/
noncomputable def comapHomeomorph {T : UnitalRieszHom L₁ L₂} (hT : Bijective T) :
    RieszSpectrum L₂ ≃ₜ RieszSpectrum L₁ where
  toFun := comap T
  invFun := comap (UnitalRieszHom.ofBijectiveSymm hT)
  left_inv ψ := by ext g; simp
  right_inv φ := by ext f; simp
  continuous_toFun := continuous_comap T
  continuous_invFun := continuous_comap _

@[simp] lemma comapHomeomorph_apply {T : UnitalRieszHom L₁ L₂} (hT : Bijective T)
    (ψ : RieszSpectrum L₂) (f : L₁) :
    comapHomeomorph hT ψ f = ψ (T f) := rfl

/-- If `T : UnitalRieszHom L₁ L₂` is injective (equivalently, isometric), then
`RieszSpectrum.comap T : RieszSpectrum L₂ → RieszSpectrum L₁` is surjective. -/
theorem comap_surjective_of_injective {T : UnitalRieszHom L₁ L₂} (hT : Injective T) :
    Surjective (comap T) := by
  let valT : L₁ →ₗᵢ[ℝ] C(K₂, ℝ) :=
    { toFun := fun f ↦ (T f : C(K₂, ℝ))
      map_add' := fun f g ↦ congrArg Subtype.val (T.map_add f g)
      map_smul' := fun c f ↦ congrArg Subtype.val (T.map_smul c f)
      norm_map' := fun f ↦ T.norm_map_of_injective hT f }
  let M : ClosedUnitalSublattice K₂ :=
    { carrier := Set.range valT
      zero_mem' := ⟨0, _root_.map_zero valT⟩
      add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, _root_.map_add valT f g⟩
      smul_mem' := by rintro c _ ⟨f, rfl⟩; exact ⟨c • f, _root_.map_smul valT c f⟩
      isClosed' := valT.isometry.isUniformInducing.isComplete_range.isClosed
      one_mem' := ⟨1, congrArg Subtype.val T.map_one⟩
      sup_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f ⊔ g, congrArg Subtype.val (T.map_sup f g)⟩
      inf_mem' := by
        rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
        exact ⟨f ⊓ g, congrArg Subtype.val (T.map_inf f g)⟩ }
  have hML₂ : M ≤ L₂ := by
    rintro _ ⟨f, rfl⟩; exact (T f).property
  let T₀ : UnitalRieszHom L₁ M :=
    { toFun := fun f ↦ ⟨valT f, ⟨f, rfl⟩⟩
      map_add' := fun f g ↦ Subtype.ext (_root_.map_add valT f g)
      map_smul' := fun c f ↦ Subtype.ext (_root_.map_smul valT c f)
      map_sup' := fun f g ↦
        Subtype.ext (congrArg Subtype.val (T.map_sup f g) : valT (f ⊔ g) = valT f ⊔ valT g)
      map_one' := Subtype.ext (congrArg Subtype.val T.map_one : valT 1 = 1) }
  have hT₀ : Bijective T₀ :=
    ⟨fun f g h ↦ hT (Subtype.ext (congrArg (Subtype.val : M → C(K₂, ℝ)) h)),
     fun ⟨_, ⟨f, hf⟩⟩ ↦ ⟨f, Subtype.ext hf⟩⟩
  have hfac : T = (UnitalRieszHom.ofLE hML₂).comp T₀ := DFunLike.ext _ _ fun _ ↦ Subtype.ext rfl
  rw [hfac, comap_comp]
  exact (comapHomeomorph hT₀).surjective.comp (ofLE_surjective hML₂)

theorem comap_surjective_of_isometry {T : UnitalRieszHom L₁ L₂} (hT : Isometry T) :
    Surjective (comap T) :=
  comap_surjective_of_injective hT.injective

/-- Spatial recovery when `L = ⊤` on a compact Hausdorff space `K`: `evalSpectrum ⊤` is a
homeomorphism `K ≃ₜ RieszSpectrum (⊤ : ClosedUnitalSublattice K)`. -/
noncomputable def evalHomeomorph (K : Type*) [TopologicalSpace K] [CompactSpace K] [T2Space K] :
    K ≃ₜ RieszSpectrum (⊤ : ClosedUnitalSublattice K) :=
  have hinj : Injective (evalSpectrum (⊤ : ClosedUnitalSublattice K)) := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨f, hfx, hfy, -⟩ := exists_continuous_zero_one_of_isClosed
      (isClosed_singleton (x := x)) (isClosed_singleton (x := y))
      (disjoint_singleton.mpr hne)
    have heq : f x = f y :=
      congrArg (fun φ : RieszSpectrum (⊤ : ClosedUnitalSublattice K) ↦ φ ⟨f, trivial⟩) hxy
    rw [hfx (mem_singleton x), hfy (mem_singleton y)] at heq
    exact zero_ne_one heq
  (continuous_evalSpectrum ⊤).homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨hinj, evalSpectrum_surjective ⊤⟩)

@[simp] lemma evalHomeomorph_apply {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
    (x : K) :
    evalHomeomorph K x = evalSpectrum ⊤ x := rfl

end Functoriality

end RieszSpectrum

end ContinuousMap

/-! ### 5. Nontrivial Witnesses and Sharpness Examples -/

namespace TopologicalSpace

section Witnesses

instance instExtremallyDisconnectedOfDiscrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] : ExtremallyDisconnected X where
  open_closure _ _ := isOpen_discrete _

/-- For the discrete two-point space `Bool`, `gleasonCoverMap Bool` is a homeomorphism
`GleasonCover Bool ≃ₜ Bool`. -/
noncomputable def gleasonCoverBoolHomeomorph : GleasonCover Bool ≃ₜ Bool :=
  gleasonCoverHomeomorphOfExtremallyDisconnected

/-- The Gleason cover of the unit interval `Set.Icc (0 : ℝ) 1` is extremally disconnected. -/
theorem extremallyDisconnected_gleasonCover_Icc_zero_one :
    ExtremallyDisconnected (GleasonCover (Set.Icc (0 : ℝ) 1)) := inferInstance

/-- The unit interval `Set.Icc (0 : ℝ) 1` is not extremally disconnected. -/
theorem not_extremallyDisconnected_Icc_zero_one :
    ¬ ExtremallyDisconnected (Set.Icc (0 : ℝ) 1) := by
  intro hed
  let U : Set (Set.Icc (0 : ℝ) 1) := {x | (x : ℝ) < 1 / 2}
  have hUo : IsOpen U := isOpen_lt continuous_subtypeVal continuous_const
  have hcl_sub : closure U ⊆ {x | (x : ℝ) ≤ 1 / 2} :=
    closure_minimal (fun _ (hx : (_ : ℝ) < 1 / 2) ↦ le_of_lt hx)
      (isClosed_le continuous_subtypeVal continuous_const)
  let m : Set.Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num⟩
  have hm : m ∈ closure U := Metric.mem_closure_iff.mpr fun ε hε ↦ by
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨⟨1 / 2 - δ, ⟨by linarith [min_le_right (ε / 2) (1 / 2)], by linarith⟩⟩,
      show (1 / 2 - δ : ℝ) < 1 / 2 by linarith, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    have habs : |(1 / 2 : ℝ) - (1 / 2 - δ)| = δ := by
      rw [show (1 / 2 : ℝ) - (1 / 2 - δ) = δ by ring, abs_of_pos hδ_pos]
    exact habs.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hed.open_closure U hUo) m hm
  let δ : ℝ := min (ε / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
  let y : Set.Icc (0 : ℝ) 1 :=
    ⟨1 / 2 + δ, ⟨by linarith, by linarith [min_le_right (ε / 2) (1 / 2)]⟩⟩
  have hy_ball : y ∈ Metric.ball m ε := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
      show (1 / 2 + δ : ℝ) - 1 / 2 = δ by ring, abs_of_pos hδ_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hy_le : (1 / 2 + δ : ℝ) ≤ 1 / 2 := hcl_sub (hball hy_ball)
  linarith

/-- Consequently, `gleasonCoverMap (Set.Icc (0 : ℝ) 1)` is not injective. -/
theorem not_injective_gleasonCoverMap_Icc_zero_one :
    ¬ Injective (gleasonCoverMap (Set.Icc (0 : ℝ) 1)) := by
  intro hinj
  let e : GleasonCover (Set.Icc (0 : ℝ) 1) ≃ₜ Set.Icc (0 : ℝ) 1 :=
    continuous_gleasonCoverMap.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective _ ⟨hinj, surjective_gleasonCoverMap⟩)
  refine not_extremallyDisconnected_Icc_zero_one ⟨fun U hU ↦ ?_⟩
  have hopen := ExtremallyDisconnected.open_closure (e ⁻¹' U) (hU.preimage e.continuous)
  have him : e '' closure (e ⁻¹' U) = closure U := by
    rw [e.image_closure, e.surjective.image_preimage]
  exact him ▸ e.isOpenMap _ hopen

/-- A constant map on `Set.Icc (0 : ℝ) 1` is continuous yet not category-preserving. -/
theorem not_isCategoryPreserving_const_Icc_zero_one :
    ¬ IsCategoryPreserving
      (fun _ : Set.Icc (0 : ℝ) 1 ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) := by
  let z : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  intro hc
  have hnd : IsNowhereDense ({z} : Set (Set.Icc (0 : ℝ) 1)) := by
    rw [IsNowhereDense, isClosed_singleton.closure_eq]
    refine eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hxz : x = z := interior_subset hx
    subst hxz
    let δ : ℝ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (half_pos hε) zero_lt_one
    let w : Set.Icc (0 : ℝ) 1 := ⟨δ, ⟨hδ_pos.le, min_le_right _ _⟩⟩
    have hw : w ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hwz : (w : ℝ) = 0 :=
      congrArg Subtype.val (mem_singleton_iff.mp (interior_subset (hball hw)))
    linarith [show (w : ℝ) = δ from rfl]
  have hpre := hc.preimage_isNowhereDense hnd
  have huniv : (fun _ : Set.Icc (0 : ℝ) 1 ↦ z) ⁻¹' {z} = Set.univ := by ext; simp
  rw [huniv, IsNowhereDense, closure_univ, interior_univ] at hpre
  exact Set.univ_nonempty.ne_empty hpre

end Witnesses

end TopologicalSpace

/-- `ClosedUnitalSublattice (Set.Icc (0 : ℝ) 1)` is nontrivial (`⊥ < ⊤`). -/
theorem ContinuousMap.ClosedUnitalSublattice.bot_lt_top_Icc_zero_one :
    (⊥ : ContinuousMap.ClosedUnitalSublattice (Set.Icc (0 : ℝ) 1)) < ⊤ := by
  have hcont : ∀ x : Set.Icc (0 : ℝ) 1,
      Continuous fun f : C(Set.Icc (0 : ℝ) 1, ℝ) ↦ f x := fun x ↦
    Metric.continuous_iff.mpr fun _ ε hε ↦
      ⟨ε, hε, fun {_} hfg ↦ (ContinuousMap.dist_apply_le_dist x).trans_lt hfg⟩
  let C : ContinuousMap.ClosedUnitalSublattice (Set.Icc (0 : ℝ) 1) :=
    { carrier := {f | ∀ x y, f x = f y}
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := by intro _ _ hf hg x y; simp [hf x y, hg x y]
      smul_mem' := fun _ _ hf x y ↦ by simp [hf x y]
      isClosed' := by
        have heq : {f : C(Set.Icc (0 : ℝ) 1, ℝ) | ∀ x y, f x = f y} =
            ⋂ (x : Set.Icc (0 : ℝ) 1) (y : Set.Icc (0 : ℝ) 1), {f | f x = f y} := by
          ext f; simp only [mem_ofPred_eq, mem_iInter]
        exact heq ▸ isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
          isClosed_eq (hcont x) (hcont y)
      one_mem' := fun _ _ ↦ rfl
      sup_mem' := by intro _ _ hf hg x y; simp [hf x y, hg x y]
      inf_mem' := by intro _ _ hf hg x y; simp [hf x y, hg x y] }
  refine lt_of_le_of_lt (b := C) bot_le (lt_of_le_of_ne le_top fun htop ↦ ?_)
  let f : C(Set.Icc (0 : ℝ) 1, ℝ) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hfC : f ∈ C := htop.symm ▸ trivial
  have h01 : (0 : ℝ) = 1 :=
    hfC ⟨0, by norm_num⟩ ⟨1, by norm_num⟩
  exact zero_ne_one h01
