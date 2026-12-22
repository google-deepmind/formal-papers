module

public import PaperLib.RepresentationTheory.Reductive.Satake
public import PaperLib.RepresentationTheory.Reductive.SmoothAdmissible.Basic

/-!
# Left-Coset Permutation Representations and Double-Coset Hecke Actions

For a topological group `G` and a compact open subgroup `K ≤ G`, `G` commensurates `K`
(`OpenSubgroup.isHeckeTriple_top`), equipping `𝕋 (⊤ : Submonoid G) K.toSubgroup k` with a unital
associative convolution `k`-algebra structure (`HeckeCosetModule.instAlgebraHeckeRing`) acting
faithfully on the right of `LeftCosetModule (⊤ : Submonoid G) K.toSubgroup k`.

Over any commutative ring `k`, this module equips `HeckeCoset (⊤ : Submonoid G) ⊥ K` with its left
`G`-action, constructs the smooth permutation representation `Representation.leftCosetRep`, proves
commutation with right Hecke operators, establishes the Frobenius evaluation isomorphism
`Representation.leftCosetHomEquiv` onto `invariants (ρ.comp K.subtype)`, transports the
precomposition Hecke module structure onto `K`-invariants, proves the explicit double-coset orbit
formula and functoriality (`Representation.IntertwiningMap.invariantsHeckeLinearMap`,
`Representation.Equiv.invariantsHeckeLinearEquiv`), and constructs the `k`-algebra isomorphism
`Representation.heckeOpAlgEquivEnd` onto equivariant endomorphisms of `leftCosetRep K k` together
with the left Hecke module isomorphism `Representation.heckeEquivLeftCosetInvariants`.

## Main declarations

* `HeckeCoset.instMulActionTopBot`, `HeckeCoset.smul_one_topBot_eq_one_of_mem`,
  `LeftCosetModule.rightActionLinearMap`,
  `Representation.leftCosetRep`, `Representation.op_smul_leftCosetRep`,
  `Representation.leftCosetRightHecke`, `Representation.isSmooth_leftCosetRep`,
  `Representation.span_asModule_single_one_leftCosetRep`,
  `Representation.eq_top_of_single_one_mem_subrepresentation`.
* `Representation.leftCosetHomEquiv`, `Representation.leftCosetSingleOneInvariant`,
  `Representation.IntertwiningMap.instModuleHeckeRing`,
  `Representation.instModuleHeckeInvariants`, `Representation.leftCosetHomHeckeLinearEquiv`,
  `Representation.coe_hecke_single_smul_invariants`,
  `Representation.coe_hecke_single_smul_invariants_decomp`,
  `Representation.IntertwiningMap.invariantsHeckeLinearMap`,
  `Representation.Equiv.invariantsHeckeLinearEquiv`,
  `Representation.heckeOpAlgEquivEnd`, `Representation.heckeEquivLeftCosetInvariants`.
-/

public section

open scoped HeckeCosetModule MonoidAlgebra

/-! ### Left `G`-action on left cosets and right Hecke linear operators -/

namespace HeckeCoset

variable {G : Type*} [Group G] {K : Subgroup G}

/-- Left multiplication of `G` on the left-coset space `HeckeCoset (⊤ : Submonoid G) ⊥ K`,
sending a left coset `q = y K` to `g y K`. -/
noncomputable instance instMulActionTopBot : MulAction G (HeckeCoset (⊤ : Submonoid G) ⊥ K) where
  smul g q := mk ⊥ K ⟨g * (q.rep : G), Submonoid.mem_top _⟩
  one_smul q := by
    change mk ⊥ K ⟨1 * (q.rep : G), Submonoid.mem_top _⟩ = q
    rw [show (⟨1 * (q.rep : G), Submonoid.mem_top _⟩ : (⊤ : Submonoid G)) = q.rep from
      Subtype.ext (one_mul _), mk_rep]
  mul_smul g₁ g₂ q := by
    change mk ⊥ K ⟨(g₁ * g₂) * (q.rep : G), Submonoid.mem_top _⟩ =
      mk ⊥ K ⟨g₁ * ((mk ⊥ K ⟨g₂ * (q.rep : G), Submonoid.mem_top _⟩).rep : G), Submonoid.mem_top _⟩
    rw [mk_bot_eq_mk_bot]
    have hmem := inv_rep_mul_mem (H := K) ⟨g₂ * (q.rep : G), Submonoid.mem_top _⟩
    have hEq : (g₁ * g₂ * (q.rep : G))⁻¹ *
        (g₁ * ((mk ⊥ K ⟨g₂ * (q.rep : G), Submonoid.mem_top _⟩).rep : G)) =
      ((((mk ⊥ K ⟨g₂ * (q.rep : G), Submonoid.mem_top _⟩).rep : G))⁻¹ *
        (g₂ * (q.rep : G)))⁻¹ := by simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    exact hEq ▸ K.inv_mem hmem

/-- Unfolding the left `G`-action on `HeckeCoset (⊤ : Submonoid G) ⊥ K` via chosen
representatives. -/
theorem smul_topBot_def (g : G) (q : HeckeCoset (⊤ : Submonoid G) ⊥ K) :
    g • q = mk ⊥ K ⟨g * (q.rep : G), Submonoid.mem_top _⟩ := (rfl)

/-- Left multiplication by `g : G` sends the coset `mk ⊥ K y` to `mk ⊥ K (g * y)`. -/
@[simp, grind =]
theorem smul_mk_topBot (g : G) (y : (⊤ : Submonoid G)) :
    g • mk ⊥ K y = mk ⊥ K ⟨g * (y : G), Submonoid.mem_top _⟩ := by
  rw [smul_topBot_def, mk_bot_eq_mk_bot]
  have hEq : (g * ((mk ⊥ K y).rep : G))⁻¹ * (g * (y : G)) =
      (((mk ⊥ K y).rep : G))⁻¹ * (y : G) := by
    simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  exact hEq ▸ inv_rep_mul_mem (H := K) y

/-- Every element of `K` fixes the identity left coset `1 = 1 K`. -/
theorem smul_one_topBot_eq_one_of_mem {x : G} (hx : x ∈ K) :
    x • (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K) = 1 := by
  rw [one_bot_def, smul_mk_topBot, mk_bot_eq_mk_bot]; simpa only [mul_one] using K.inv_mem hx

end HeckeCoset

namespace LeftCosetModule

variable {G : Type*} [Group G] {K : Subgroup G} [IsHeckeTriple ⊤ K K]
  {R : Type*} [Semiring R]

/-- Right convolution action of `h : 𝕋 (⊤ : Submonoid G) K R` on `LeftCosetModule` bundled as an
`R`-linear endomorphism `m ↦ MulOpposite.op h • m`. -/
noncomputable def rightActionLinearMap (h : 𝕋 (⊤ : Submonoid G) K R) :
    LeftCosetModule (⊤ : Submonoid G) K R →ₗ[R] LeftCosetModule (⊤ : Submonoid G) K R where
  toFun m := MulOpposite.op h • m
  map_add' := smul_add (MulOpposite.op h)
  map_smul' r m := by simp only [RingHom.id_apply]; exact smul_comm (MulOpposite.op h) r m

/-- Underlying function of `LeftCosetModule.rightActionLinearMap h`. -/
theorem rightActionLinearMap_def (h : 𝕋 (⊤ : Submonoid G) K R) :
    ⇑(rightActionLinearMap h) = fun m : LeftCosetModule (⊤ : Submonoid G) K R ↦
      MulOpposite.op h • m := (rfl)

/-- Pointwise evaluation of `LeftCosetModule.rightActionLinearMap h` on `m`. -/
@[simp, grind =]
theorem rightActionLinearMap_apply (h : 𝕋 (⊤ : Submonoid G) K R)
    (m : LeftCosetModule (⊤ : Submonoid G) K R) :
    rightActionLinearMap h m = MulOpposite.op h • m := (rfl)

end LeftCosetModule

namespace Representation

/-! ### Left-coset permutation representation and Hecke commutation -/

section LeftCosetRep

variable {G : Type*} [Group G] (K : Subgroup G) (k : Type*) [Semiring k]

/-- The left-coset permutation representation `(λ_K, k[G / K])` of a group `G` on
`LeftCosetModule (⊤ : Submonoid G) K k`, acting on basis elements by `g ↦ ([y K] ↦ [g y K])`. -/
noncomputable def leftCosetRep : Representation k G (LeftCosetModule (⊤ : Submonoid G) K k) where
  toFun g := Finsupp.lmapDomain k k (g • ·)
  map_one' := by ext q r; simp [Finsupp.lmapDomain_apply]
  map_mul' g₁ g₂ := by ext q r; simp [Finsupp.lmapDomain_apply, mul_smul]

/-- Unfolding `leftCosetRep K k g` as `Finsupp.lmapDomain k k (g • ·)`. -/
theorem leftCosetRep_def (g : G) : leftCosetRep K k g = Finsupp.lmapDomain k k (g • ·) := (rfl)

/-- Action of `leftCosetRep K k g` on a single left-coset basis vector. -/
@[simp, grind =]
theorem leftCosetRep_single (g : G) (q : HeckeCoset (⊤ : Submonoid G) ⊥ K) (c : k) :
    leftCosetRep K k g (Finsupp.single q c) = Finsupp.single (g • q) c := by
  rw [leftCosetRep_def, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

variable {K k}

/-- Evaluating `leftCosetRep K k g m` at the translated coset `g • q` recovers `m q`. -/
@[simp, grind =]
theorem leftCosetRep_apply_smul (g : G) (m : LeftCosetModule (⊤ : Submonoid G) K k)
    (q : HeckeCoset (⊤ : Submonoid G) ⊥ K) :
    leftCosetRep K k g m (g • q) = m q := by
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero, zero_apply]
  | add m₁ m₂ hm₁ hm₂ => simp only [map_add, add_apply, hm₁, hm₂]
  | single q' c =>
    classical
    rw [leftCosetRep_single, Finsupp.single_apply, Finsupp.single_apply,
      (MulAction.injective g).eq_iff]

/-- The identity coset basis vector `Finsupp.single 1 1` is fixed by every element of `K`. -/
theorem leftCosetRep_single_one_of_mem {x : G} (hx : x ∈ K) (c : k) :
    leftCosetRep K k x (Finsupp.single 1 c) = Finsupp.single 1 c := by
  rw [leftCosetRep_single, HeckeCoset.smul_one_topBot_eq_one_of_mem hx]

/-- Left `G`-translation on `LeftCosetModule (⊤ : Submonoid G) K k` commutes with the right
double-coset Hecke action of `(𝕋 (⊤ : Submonoid G) K k)ᵐᵒᵖ`. -/
theorem op_smul_leftCosetRep [IsHeckeTriple ⊤ K K]
    (h : 𝕋 (⊤ : Submonoid G) K k) (g : G) (m : LeftCosetModule (⊤ : Submonoid G) K k) :
    MulOpposite.op h • leftCosetRep K k g m = leftCosetRep K k g (MulOpposite.op h • m) := by
  induction m using Finsupp.induction_linear with
  | zero => simp only [map_zero, smul_zero]
  | add m₁ m₂ hm₁ hm₂ => simp only [map_add, smul_add, hm₁, hm₂]
  | single q c =>
    induction h using HeckeCosetModule.induction_linear with
    | h0 => rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero]
    | hadd h₁ h₂ hh₁ hh₂ =>
      rw [MulOpposite.op_add, LeftCosetModule.add_smul, LeftCosetModule.add_smul, map_add, hh₁, hh₂]
    | hsingle D a =>
      classical
      have hcongr : HeckeCoset.mk ⊥ K (g • q).rep =
          HeckeCoset.mk ⊥ K ⟨g * (q.rep : G), Submonoid.mem_top _⟩ := HeckeCoset.mk_rep (g • q)
      rw [leftCosetRep_single, LeftCosetModule.single_smul_single,
        LeftCosetModule.single_smul_single, HeckeCoset.smulOrbit_congr D.rep hcongr, map_sum,
        HeckeCoset.smulOrbit_eq_image, HeckeCoset.smulOrbit_eq_image,
        Finset.sum_image (fun _ _ _ _ heq ↦ HeckeCoset.smulOrbit_map_injective D.rep _ heq),
        Finset.sum_image (fun _ _ _ _ heq ↦ HeckeCoset.smulOrbit_map_injective D.rep _ heq)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
      rw [leftCosetRep_single, HeckeCoset.smul_mk_topBot]
      refine congrArg (fun x ↦ Finsupp.single x (c * a)) (congrArg (HeckeCoset.mk ⊥ K) ?_)
      exact Subtype.ext (by simp only [_root_.mul_assoc])

/-- Right action by `h : 𝕋 (⊤ : Submonoid G) K k` on `LeftCosetModule (⊤ : Submonoid G) K k`
bundled as a `G`-equivariant endomorphism of `leftCosetRep K k`. -/
noncomputable def leftCosetRightHecke [IsHeckeTriple ⊤ K K]
    (h : 𝕋 (⊤ : Submonoid G) K k) :
    IntertwiningMap (leftCosetRep K k) (leftCosetRep K k) where
  toLinearMap := LeftCosetModule.rightActionLinearMap h
  isIntertwining' g := LinearMap.ext fun m ↦ op_smul_leftCosetRep h g m

/-- Underlying linear map of `leftCosetRightHecke h`. -/
theorem leftCosetRightHecke_def [IsHeckeTriple ⊤ K K]
    (h : 𝕋 (⊤ : Submonoid G) K k) :
    (leftCosetRightHecke h).toLinearMap = LeftCosetModule.rightActionLinearMap h := (rfl)

/-- Pointwise evaluation of `leftCosetRightHecke h` on `m`. -/
@[simp, grind =]
theorem leftCosetRightHecke_apply [IsHeckeTriple ⊤ K K]
    (h : 𝕋 (⊤ : Submonoid G) K k) (m : LeftCosetModule (⊤ : Submonoid G) K k) :
    leftCosetRightHecke h m = MulOpposite.op h • m := (rfl)

end LeftCosetRep

section SmoothAndGeneration

variable {G : Type*} [Group G]

/-- For every open subgroup `K : OpenSubgroup G` of a topological group `G`, the left-coset
permutation representation `leftCosetRep K.toSubgroup k` is smooth. -/
theorem isSmooth_leftCosetRep [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (k : Type*) [Semiring k] :
    (leftCosetRep K.toSubgroup k).IsSmooth := by
  rw [isSmooth_iff_exists_openSubgroup]; intro m
  induction m using Finsupp.induction_linear with
  | zero => exact ⟨⊤, fun _ _ ↦ map_zero _⟩
  | add m₁ m₂ hm₁ hm₂ =>
    obtain ⟨U₁, hU₁⟩ := hm₁; obtain ⟨U₂, hU₂⟩ := hm₂
    exact ⟨U₁ ⊓ U₂, fun g hg ↦ by
      rw [mem_stabilizer, map_add, mem_stabilizer.mp (hU₁ hg.1), mem_stabilizer.mp (hU₂ hg.2)]⟩
  | single q c =>
    refine ⟨K.comap (MulAut.conj (q.rep : G)⁻¹)
      (IsTopologicalGroup.continuous_conj (q.rep : G)⁻¹), fun g hg ↦ ?_⟩
    rw [mem_stabilizer, leftCosetRep_single]
    refine congrArg (fun x ↦ Finsupp.single x c) ?_
    conv_rhs => rw [← HeckeCoset.mk_rep q]
    rw [HeckeCoset.smul_topBot_def, HeckeCoset.mk_bot_eq_mk_bot]
    have hconj : (q.rep : G)⁻¹ * g * (q.rep : G) ∈ K := by
      change MulAut.conj (q.rep : G)⁻¹ g ∈ K at hg; rwa [MulAut.conj_apply, inv_inv] at hg
    have hEq : (g * (q.rep : G))⁻¹ * (q.rep : G) = ((q.rep : G)⁻¹ * g * (q.rep : G))⁻¹ := by
      simp only [mul_inv_rev, inv_inv, mul_assoc]
    exact hEq ▸ K.toSubgroup.inv_mem hconj

/-- Over any commutative semiring `k`, the identity coset vector `Finsupp.single 1 1` generates
`(leftCosetRep K k).asModule` over the group algebra `k[G]`. -/
theorem span_asModule_single_one_leftCosetRep (K : Subgroup G) (k : Type*) [CommSemiring k] :
    Submodule.span k[G] {(leftCosetRep K k).asModuleEquiv.symm (Finsupp.single 1 1)} = ⊤ := by
  rw [eq_top_iff]; intro x _
  rw [← (leftCosetRep K k).asModuleEquiv.symm_apply_apply x]
  induction (leftCosetRep K k).asModuleEquiv x using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add m₁ m₂ hm₁ hm₂ => rw [map_add]; exact Submodule.add_mem _ hm₁ hm₂
  | single q c =>
    have hq : Finsupp.single q c =
        (leftCosetRep K k).asAlgebraHom (MonoidAlgebra.single (q.rep : G) c)
          (Finsupp.single 1 1) := by
      rw [asAlgebraHom_single, LinearMap.smul_apply, leftCosetRep_single,
        Finsupp.smul_single, smul_eq_mul, mul_one, HeckeCoset.one_bot_def,
        HeckeCoset.smul_mk_topBot]
      rw [show (⟨(q.rep : G) * 1, Submonoid.mem_top _⟩ : (⊤ : Submonoid G)) = q.rep from
        Subtype.ext (mul_one _), HeckeCoset.mk_rep]
    have hsmul : (leftCosetRep K k).asModuleEquiv.symm (Finsupp.single q c) =
        MonoidAlgebra.single (q.rep : G) c •
          (leftCosetRep K k).asModuleEquiv.symm (Finsupp.single 1 1) :=
      (leftCosetRep K k).asModuleEquiv.injective (by
        rw [LinearEquiv.apply_symm_apply, asModuleEquiv_map_smul,
          LinearEquiv.apply_symm_apply, hq])
    rw [hsmul]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- Any `G`-subrepresentation of `leftCosetRep K k` containing `Finsupp.single 1 1` is `⊤`. -/
theorem eq_top_of_single_one_mem_subrepresentation {K : Subgroup G} {k : Type*} [CommSemiring k]
    {N : Subrepresentation (leftCosetRep K k)} (hN : Finsupp.single 1 1 ∈ N) :
    N = ⊤ := by
  apply (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := leftCosetRep K k)).injective
  rw [map_top, eq_top_iff, ← span_asModule_single_one_leftCosetRep K k, Submodule.span_le,
    Set.singleton_subset_iff]
  exact hN

end SmoothAndGeneration

/-! ### Frobenius evaluation isomorphism and Hecke action on `K`-invariants -/

section FrobeniusEval

variable {G : Type*} [Group G] {K : Subgroup G} {k : Type*} [CommRing k]
  {V : Type*} [AddCommGroup V] [Module k V]

private theorem apply_mk_rep_eq_of_mem_invariants (ρ : Representation k G V)
    (v : invariants (ρ.comp K.subtype)) (y : (⊤ : Submonoid G)) :
    ρ ((HeckeCoset.mk ⊥ K y).rep : G) v.val = ρ (y : G) v.val := by
  have hmem : (((HeckeCoset.mk ⊥ K y).rep : G))⁻¹ * (y : G) ∈ K :=
    HeckeCoset.inv_rep_mul_mem (H := K) y
  have hEq : (y : G) = ((HeckeCoset.mk ⊥ K y).rep : G) *
      ((((HeckeCoset.mk ⊥ K y).rep : G))⁻¹ * (y : G)) := by simp only [mul_inv_cancel_left]
  calc
    ρ ((HeckeCoset.mk ⊥ K y).rep : G) v.val =
        ρ ((HeckeCoset.mk ⊥ K y).rep : G)
          (ρ ((((HeckeCoset.mk ⊥ K y).rep : G))⁻¹ * (y : G)) v.val) :=
      congrArg (ρ _) (v.property ⟨_, hmem⟩).symm
    _ = ρ (y : G) v.val := by rw [← mul_apply_eq_comp, ← map_mul, ← hEq]

/-- The Frobenius evaluation `k`-linear isomorphism `Hom_G(k[G / K], V) ≃ₗ[k] V^K`, sending a
`G`-equivariant map `Φ` to `Φ (Finsupp.single 1 1)` with inverse `v ↦ ([y K] ↦ ρ y v)`. -/
noncomputable def leftCosetHomEquiv (ρ : Representation k G V) :
    IntertwiningMap (leftCosetRep K k) ρ ≃ₗ[k] invariants (ρ.comp K.subtype) where
  toFun Φ :=
    ⟨Φ (Finsupp.single 1 1), fun x ↦ by
      change ρ x.val (Φ (Finsupp.single 1 1)) = Φ (Finsupp.single 1 1)
      rw [← IntertwiningMap.isIntertwining _ _ Φ x.val, leftCosetRep_single_one_of_mem x.property]⟩
  invFun v :=
    { toLinearMap := Finsupp.linearCombination k fun q : HeckeCoset (⊤ : Submonoid G) ⊥ K ↦
        ρ (q.rep : G) v.val
      isIntertwining' g := by
        refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, leftCosetRep_single,
          Finsupp.linearCombination_single, one_smul]
        exact (apply_mk_rep_eq_of_mem_invariants ρ v ⟨g * (q.rep : G), Submonoid.mem_top _⟩).trans
          (by rw [map_mul, mul_apply_eq_comp]) }
  left_inv Φ := by
    apply IntertwiningMap.ext; refine Finsupp.lhom_ext' fun q ↦ LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply,
      Finsupp.linearCombination_single, one_smul, IntertwiningMap.toLinearMap_apply]
    have hq : (q.rep : G) • (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K) = q := by
      rw [HeckeCoset.one_bot_def, HeckeCoset.smul_mk_topBot]
      rw [show (⟨(q.rep : G) * 1, Submonoid.mem_top _⟩ : (⊤ : Submonoid G)) = q.rep from
        Subtype.ext (mul_one _), HeckeCoset.mk_rep]
    rw [← IntertwiningMap.isIntertwining _ _ Φ (q.rep : G), leftCosetRep_single, hq]
  right_inv v := Subtype.ext <| by
    simp only [IntertwiningMap.coe_mk, Finsupp.linearCombination_single, one_smul]
    rw [HeckeCoset.one_bot_def, apply_mk_rep_eq_of_mem_invariants, map_one, one_apply_eq_self]
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

/-- Underlying vector of `leftCosetHomEquiv ρ Φ` as evaluation at `Finsupp.single 1 1`. -/
@[simp, grind =]
theorem coe_leftCosetHomEquiv_apply (ρ : Representation k G V)
    (Φ : IntertwiningMap (leftCosetRep K k) ρ) :
    (leftCosetHomEquiv ρ Φ : V) = Φ (Finsupp.single 1 1) := (rfl)

/-- Formula for the inverse `(leftCosetHomEquiv ρ).symm v` on `m`. -/
@[simp, grind =]
theorem leftCosetHomEquiv_symm_apply (ρ : Representation k G V)
    (v : invariants (ρ.comp K.subtype)) (m : LeftCosetModule (⊤ : Submonoid G) K k) :
    (leftCosetHomEquiv ρ).symm v m =
      Finsupp.linearCombination k
        (fun q : HeckeCoset (⊤ : Submonoid G) ⊥ K ↦ ρ (q.rep : G) v.val) m := (rfl)

/-- Evaluating the inverse Frobenius map `(leftCosetHomEquiv ρ).symm v` on an explicit left-coset
basis element `Finsupp.single (HeckeCoset.mk ⊥ K y) c` yields `c • ρ y v`. -/
@[grind =]
theorem leftCosetHomEquiv_symm_single_mk (ρ : Representation k G V)
    (v : invariants (ρ.comp K.subtype)) (y : (⊤ : Submonoid G)) (c : k) :
    (leftCosetHomEquiv ρ).symm v (Finsupp.single (HeckeCoset.mk ⊥ K y) c) =
      c • ρ (y : G) v.val := by
  rw [leftCosetHomEquiv_symm_apply, Finsupp.linearCombination_single,
    apply_mk_rep_eq_of_mem_invariants]

/-- The identity coset vector `Finsupp.single 1 1` bundled as a `K`-invariant element of
`leftCosetRep K k`. -/
noncomputable def leftCosetSingleOneInvariant : invariants ((leftCosetRep K k).comp K.subtype) :=
  leftCosetHomEquiv (leftCosetRep K k) (IntertwiningMap.id (leftCosetRep K k))

/-- Underlying left-coset vector of `leftCosetSingleOneInvariant`. -/
@[simp, grind =]
theorem coe_leftCosetSingleOneInvariant :
    ((leftCosetSingleOneInvariant : invariants ((leftCosetRep K k).comp K.subtype)) :
      LeftCosetModule (⊤ : Submonoid G) K k) = Finsupp.single 1 1 := (rfl)

private theorem leftCosetHomEquiv_symm_singleOne :
    (leftCosetHomEquiv (leftCosetRep K k)).symm leftCosetSingleOneInvariant =
      IntertwiningMap.id (leftCosetRep K k) :=
  (leftCosetHomEquiv (leftCosetRep K k)).symm_apply_apply _

end FrobeniusEval

section HeckeOnInvariants

variable {G : Type*} [Group G] {K : Subgroup G} [IsHeckeTriple ⊤ K K]
  {k : Type*} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

namespace IntertwiningMap

/-- Precomposition scalar multiplication of `𝕋 (⊤ : Submonoid G) K k` on
`IntertwiningMap (leftCosetRep K k) τ`, defined by `(h • Φ) m = Φ (MulOpposite.op h • m)`. -/
noncomputable instance instSMulHeckeRing {U : Type*} [AddCommMonoid U]
    [Module k U] {τ : Representation k G U} :
    SMul (𝕋 (⊤ : Submonoid G) K k) (IntertwiningMap (leftCosetRep K k) τ) := ⟨fun h Φ ↦
  Φ.comp (leftCosetRightHecke h)⟩

/-- Unfolding the Hecke action `h • Φ` as precomposition with `leftCosetRightHecke h`. -/
theorem hecke_smul_def {U : Type*} [AddCommMonoid U] [Module k U]
    {τ : Representation k G U} (h : 𝕋 (⊤ : Submonoid G) K k)
    (Φ : IntertwiningMap (leftCosetRep K k) τ) : h • Φ = Φ.comp (leftCosetRightHecke h) := (rfl)

/-- Pointwise evaluation of `(h • Φ) m` under the precomposition Hecke action. -/
@[simp, grind =]
theorem hecke_smul_apply {U : Type*} [AddCommMonoid U] [Module k U]
    {τ : Representation k G U} (h : 𝕋 (⊤ : Submonoid G) K k)
    (Φ : IntertwiningMap (leftCosetRep K k) τ) (m : LeftCosetModule (⊤ : Submonoid G) K k) :
    (h • Φ) m = Φ (MulOpposite.op h • m) := (rfl)

/-- Left `𝕋 (⊤ : Submonoid G) K k`-module structure on `IntertwiningMap (leftCosetRep K k) τ`
via precomposition with the right Hecke action on `leftCosetRep K k`. -/
noncomputable instance instModuleHeckeRing {U : Type*} [AddCommMonoid U]
    [Module k U] {τ : Representation k G U} :
    Module (𝕋 (⊤ : Submonoid G) K k) (IntertwiningMap (leftCosetRep K k) τ) where
  one_smul Φ := DFunLike.ext _ _ fun m ↦ by simp
  mul_smul h₁ h₂ Φ := DFunLike.ext _ _ fun m ↦ by simp [← mul_smul, ← MulOpposite.op_mul]
  smul_zero h := DFunLike.ext _ _ fun m ↦ rfl
  smul_add h Φ₁ Φ₂ := DFunLike.ext _ _ fun m ↦ rfl
  add_smul h₁ h₂ Φ := DFunLike.ext _ _ fun m ↦ by simp [LeftCosetModule.add_smul]
  zero_smul Φ := DFunLike.ext _ _ fun m ↦ by simp

/-- Compatibility of the `k`-module and `𝕋 (⊤ : Submonoid G) K k`-module structures on
`IntertwiningMap (leftCosetRep K k) τ`. -/
noncomputable instance instIsScalarTowerHeckeRing {U : Type*} [AddCommMonoid U]
    [Module k U] {τ : Representation k G U} :
    IsScalarTower k (𝕋 (⊤ : Submonoid G) K k) (IntertwiningMap (leftCosetRep K k) τ) :=
  ⟨fun c h Φ ↦ DFunLike.ext _ _ fun m ↦ by
    rw [hecke_smul_apply, MulOpposite.op_smul, smul_assoc, map_smul]; rfl⟩

end IntertwiningMap

/-- Scalar action of `𝕋 (⊤ : Submonoid G) K k` on `invariants (ρ.comp K.subtype)` transported
across `leftCosetHomEquiv`. -/
noncomputable instance instSMulHeckeInvariants (ρ : Representation k G V) :
    SMul (𝕋 (⊤ : Submonoid G) K k) (invariants (ρ.comp K.subtype)) :=
  ⟨fun h v ↦ leftCosetHomEquiv ρ (h • (leftCosetHomEquiv ρ).symm v)⟩

/-- Unfolding the Hecke action on `K`-invariants via `leftCosetHomEquiv`. -/
theorem hecke_smul_invariants_def (ρ : Representation k G V) (h : 𝕋 (⊤ : Submonoid G) K k)
    (v : invariants (ρ.comp K.subtype)) :
    h • v = leftCosetHomEquiv ρ (h • (leftCosetHomEquiv ρ).symm v) := (rfl)

/-- Canonical left `𝕋 (⊤ : Submonoid G) K k`-module structure on the `K`-invariant space
`invariants (ρ.comp K.subtype)`. -/
noncomputable instance instModuleHeckeInvariants (ρ : Representation k G V) :
    Module (𝕋 (⊤ : Submonoid G) K k) (invariants (ρ.comp K.subtype)) :=
  Function.Injective.module (𝕋 (⊤ : Submonoid G) K k)
    (leftCosetHomEquiv ρ).symm.toAddMonoidHom (leftCosetHomEquiv ρ).symm.injective
    fun h v ↦ (leftCosetHomEquiv ρ).symm_apply_apply (h • (leftCosetHomEquiv ρ).symm v)

/-- Compatibility of the `k`-module and `𝕋 (⊤ : Submonoid G) K k`-module structures on
`invariants (ρ.comp K.subtype)`. -/
noncomputable instance instIsScalarTowerHeckeInvariants (ρ : Representation k G V) :
    IsScalarTower k (𝕋 (⊤ : Submonoid G) K k) (invariants (ρ.comp K.subtype)) :=
  ⟨fun c h v ↦ by rw [hecke_smul_invariants_def, hecke_smul_invariants_def, smul_assoc, map_smul]⟩

/-- The Frobenius evaluation isomorphism upgraded to a `𝕋 (⊤ : Submonoid G) K k`-linear
equivalence `IntertwiningMap (leftCosetRep K k) ρ ≃ₗ[𝕋 (⊤ : Submonoid G) K k] V^K`. -/
noncomputable def leftCosetHomHeckeLinearEquiv (ρ : Representation k G V) :
    IntertwiningMap (leftCosetRep K k) ρ ≃ₗ[𝕋 (⊤ : Submonoid G) K k]
      invariants (ρ.comp K.subtype) where
  toAddEquiv := (leftCosetHomEquiv ρ).toAddEquiv
  map_smul' h Φ := by
    change leftCosetHomEquiv ρ (h • Φ) =
      leftCosetHomEquiv ρ (h • (leftCosetHomEquiv ρ).symm (leftCosetHomEquiv ρ Φ))
    rw [LinearEquiv.symm_apply_apply]

/-- Underlying additive equivalence of `leftCosetHomHeckeLinearEquiv ρ`. -/
theorem leftCosetHomHeckeLinearEquiv_def (ρ : Representation k G V) :
    (leftCosetHomHeckeLinearEquiv (K := K) ρ).toAddEquiv =
      (leftCosetHomEquiv (K := K) ρ).toAddEquiv := (rfl)

/-- Underlying vector of `leftCosetHomHeckeLinearEquiv ρ Φ` as evaluation at
`Finsupp.single 1 1`. -/
@[simp, grind =]
theorem coe_leftCosetHomHeckeLinearEquiv_apply (ρ : Representation k G V)
    (Φ : IntertwiningMap (leftCosetRep K k) ρ) :
    (leftCosetHomHeckeLinearEquiv (K := K) ρ Φ : V) = Φ (Finsupp.single 1 1) := (rfl)

/-! ### Explicit double-coset formulas, functoriality, and endomorphism algebra -/

/-- Explicit orbit-sum formula for the action of a double-coset basis element
`HeckeCosetModule.single k D a` on `v : invariants (ρ.comp K.subtype)`. -/
@[simp, grind =]
theorem coe_hecke_single_smul_invariants {ρ : Representation k G V}
    (D : HeckeCoset (⊤ : Submonoid G) K K) (a : k) (v : invariants (ρ.comp K.subtype)) :
    ((HeckeCosetModule.single k D a • v : invariants (ρ.comp K.subtype)) : V) =
      a • ∑ q ∈ HeckeCoset.smulOrbit K D.rep (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep,
        ρ (q.rep : G) v.val := by
  rw [hecke_smul_invariants_def, coe_leftCosetHomEquiv_apply, IntertwiningMap.hecke_smul_apply,
    LeftCosetModule.single_smul_single, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [one_mul, leftCosetHomEquiv_symm_apply, Finsupp.linearCombination_single]

/-- Explicit decomposition-quotient formula for the action of a double-coset basis element
`[D] = HeckeCosetModule.single k D 1` on `v : invariants (ρ.comp K.subtype)`:
`[D] • v = ∑ i : DoubleCoset.DecompQuotient K K D.rep, ρ (i.out * D.rep) v`. -/
theorem coe_hecke_single_smul_invariants_decomp {ρ : Representation k G V}
    (D : HeckeCoset (⊤ : Submonoid G) K K) (v : invariants (ρ.comp K.subtype)) :
    ((HeckeCosetModule.single k D 1 • v : invariants (ρ.comp K.subtype)) : V) =
      ∑ i : DoubleCoset.DecompQuotient K K (D.rep : G),
        ρ ((i.out : G) * (D.rep : G)) v.val := by
  classical
  have hmk1 : HeckeCoset.mk ⊥ K ((1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep) =
      HeckeCoset.mk ⊥ K ⟨1, Submonoid.mem_top 1⟩ :=
    (HeckeCoset.mk_rep _).trans HeckeCoset.one_bot_def
  rw [coe_hecke_single_smul_invariants, one_smul, HeckeCoset.smulOrbit_congr D.rep hmk1,
    HeckeCoset.smulOrbit_eq_image,
    Finset.sum_image (fun _ _ _ _ heq ↦ HeckeCoset.smulOrbit_map_injective D.rep _ heq)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
  rw [apply_mk_rep_eq_of_mem_invariants]
  change ρ (1 * (i.out : G) * (D.rep : G)) v.val = _; rw [one_mul]

/-- Restriction of a `G`-intertwining map `f : IntertwiningMap ρ σ` to `K`-invariants is
`𝕋 (⊤ : Submonoid G) K k`-linear. -/
noncomputable def IntertwiningMap.invariantsHeckeLinearMap
    {ρ : Representation k G V} {σ : Representation k G W} (f : IntertwiningMap ρ σ) :
    invariants (ρ.comp K.subtype) →ₗ[𝕋 (⊤ : Submonoid G) K k]
      invariants (σ.comp K.subtype) where
  toFun v := ⟨f v.val, fun x ↦ by
    change σ x.val (f v.val) = f v.val
    rw [← IntertwiningMap.isIntertwining _ _ f x.val]; exact congrArg f (v.property x)⟩
  map_add' u v := Subtype.ext (map_add f u.val v.val)
  map_smul' h v := Subtype.ext <| by
    simp only [RingHom.id_apply, hecke_smul_invariants_def, coe_leftCosetHomEquiv_apply,
      IntertwiningMap.hecke_smul_apply]
    set m := MulOpposite.op h • (Finsupp.single 1 1 : LeftCosetModule (⊤ : Submonoid G) K k)
    induction m using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add m₁ m₂ hm₁ hm₂ => simp only [map_add, hm₁, hm₂]
    | single q c =>
      simp only [leftCosetHomEquiv_symm_apply, Finsupp.linearCombination_single, map_smul,
        IntertwiningMap.isIntertwining]

/-- Underlying vector of `f.invariantsHeckeLinearMap v` is `f v`. -/
@[simp, grind =]
theorem IntertwiningMap.coe_invariantsHeckeLinearMap_apply {ρ : Representation k G V}
    {σ : Representation k G W} (f : IntertwiningMap ρ σ) (v : invariants (ρ.comp K.subtype)) :
    (f.invariantsHeckeLinearMap (K := K) v : W) = f v.val := (rfl)

/-- The identity intertwining map induces the identity Hecke-linear map on `K`-invariants. -/
@[simp]
theorem IntertwiningMap.invariantsHeckeLinearMap_id (ρ : Representation k G V) :
    (IntertwiningMap.id ρ).invariantsHeckeLinearMap (K := K) = LinearMap.id :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- Restriction to `K`-invariants respects composition of intertwining maps. -/
@[simp]
theorem IntertwiningMap.invariantsHeckeLinearMap_comp
    {U : Type*} [AddCommGroup U] [Module k U]
    {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}
    (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ) :
    (g.comp f).invariantsHeckeLinearMap (K := K) =
      (g.invariantsHeckeLinearMap (K := K)).comp (f.invariantsHeckeLinearMap (K := K)) :=
  LinearMap.ext fun _ ↦ Subtype.ext rfl

/-- A `G`-equivariant equivalence `e : ρ.Equiv σ` restricts to an isomorphism of left
`𝕋 (⊤ : Submonoid G) K k`-modules on `K`-invariants. -/
noncomputable def Equiv.invariantsHeckeLinearEquiv
    {ρ : Representation k G V} {σ : Representation k G W} (e : ρ.Equiv σ) :
    invariants (ρ.comp K.subtype) ≃ₗ[𝕋 (⊤ : Submonoid G) K k]
      invariants (σ.comp K.subtype) :=
  LinearEquiv.ofLinearMap
    (e.toIntertwiningMap.invariantsHeckeLinearMap (K := K))
    (e.symm.toIntertwiningMap.invariantsHeckeLinearMap (K := K))
    (LinearMap.ext fun y ↦ Subtype.ext (e.apply_symm_apply y.val))
    (LinearMap.ext fun x ↦ Subtype.ext (e.symm_apply_apply x.val))

/-- Underlying Hecke-linear map of `e.invariantsHeckeLinearEquiv`. -/
theorem Equiv.invariantsHeckeLinearEquiv_def {ρ : Representation k G V}
    {σ : Representation k G W} (e : ρ.Equiv σ) :
    (e.invariantsHeckeLinearEquiv (K := K)).toLinearMap =
      e.toIntertwiningMap.invariantsHeckeLinearMap (K := K) := (rfl)

/-- Underlying vector of `e.invariantsHeckeLinearEquiv v` is `e v`. -/
@[simp, grind =]
theorem Equiv.coe_invariantsHeckeLinearEquiv_apply {ρ : Representation k G V}
    {σ : Representation k G W} (e : ρ.Equiv σ) (v : invariants (ρ.comp K.subtype)) :
    (e.invariantsHeckeLinearEquiv (K := K) v : W) = e v.val := (rfl)

/-- Underlying vector of `(e.invariantsHeckeLinearEquiv).symm w` is `e.symm w`. -/
@[simp, grind =]
theorem Equiv.coe_invariantsHeckeLinearEquiv_symm_apply {ρ : Representation k G V}
    {σ : Representation k G W} (e : ρ.Equiv σ) (w : invariants (σ.comp K.subtype)) :
    ((e.invariantsHeckeLinearEquiv (K := K)).symm w : V) = e.symm w.val := (rfl)

private theorem coeff_eq_of_mem_leftCoset_invariants
    {m : LeftCosetModule (⊤ : Submonoid G) K k}
    (hm : m ∈ invariants ((leftCosetRep K k).comp K.subtype))
    {D : HeckeCoset (⊤ : Submonoid G) K K} {q : HeckeCoset (⊤ : Submonoid G) ⊥ K}
    (hq : q ∈ HeckeCoset.smulOrbit K D.rep (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep) :
    m q = m (HeckeCoset.mk ⊥ K D.rep) := by
  have hmk1 : HeckeCoset.mk ⊥ K ((1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep) =
      HeckeCoset.mk ⊥ K ⟨1, Submonoid.mem_top 1⟩ :=
    (HeckeCoset.mk_rep _).trans HeckeCoset.one_bot_def
  rw [HeckeCoset.smulOrbit_congr D.rep hmk1] at hq
  obtain ⟨i, rfl⟩ := HeckeCoset.mem_smulOrbit.mp hq
  have hcos : HeckeCoset.mk ⊥ K
      (⟨(1 : G) * (i.out : G) * (D.rep : G), Submonoid.mem_top _⟩ : (⊤ : Submonoid G)) =
      (i.out : G) • HeckeCoset.mk ⊥ K D.rep := by
    rw [HeckeCoset.smul_mk_topBot]
    refine congrArg (HeckeCoset.mk ⊥ K) (Subtype.ext ?_)
    change 1 * (i.out : G) * (D.rep : G) = (i.out : G) * (D.rep : G); rw [one_mul]
  rw [hcos]
  have happ := leftCosetRep_apply_smul (i.out : G) m (HeckeCoset.mk ⊥ K D.rep)
  rwa [show leftCosetRep K k (i.out : G) m = m from hm i.out] at happ

private theorem exists_hecke_of_mem_leftCoset_invariants
    {m : LeftCosetModule (⊤ : Submonoid G) K k}
    (hm : m ∈ invariants ((leftCosetRep K k).comp K.subtype)) :
    ∃ h : 𝕋 (⊤ : Submonoid G) K k,
      MulOpposite.op h • (Finsupp.single 1 1 : LeftCosetModule (⊤ : Submonoid G) K k) = m := by
  classical
  let proj : HeckeCoset (⊤ : Submonoid G) ⊥ K → HeckeCoset (⊤ : Submonoid G) K K :=
    HeckeCoset.map le_rfl bot_le le_rfl
  let S : Finset (HeckeCoset (⊤ : Submonoid G) K K) := m.support.image proj
  refine ⟨∑ D ∈ S, HeckeCosetModule.single k D (m (HeckeCoset.mk ⊥ K D.rep)), ?_⟩
  ext q
  have hsum : MulOpposite.op
      (∑ D ∈ S, HeckeCosetModule.single k D (m (HeckeCoset.mk ⊥ K D.rep))) •
      (Finsupp.single 1 1 : LeftCosetModule (⊤ : Submonoid G) K k) =
      ∑ D ∈ S, ∑ x ∈ HeckeCoset.smulOrbit K D.rep (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep,
        Finsupp.single x (m (HeckeCoset.mk ⊥ K D.rep)) := by
    induction S using Finset.induction with
    | empty => simp
    | insert D s hDs ih =>
      rw [Finset.sum_insert hDs, MulOpposite.op_add, LeftCosetModule.add_smul, ih,
        Finset.sum_insert hDs, LeftCosetModule.single_smul_single]
      simp only [one_mul]
  rw [hsum, sum_apply]
  set Dq : HeckeCoset (⊤ : Submonoid G) K K := proj q
  have hmk1 : HeckeCoset.mk ⊥ K ((1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep) =
      HeckeCoset.mk ⊥ K ⟨1, Submonoid.mem_top 1⟩ :=
    (HeckeCoset.mk_rep _).trans HeckeCoset.one_bot_def
  have hDq : Dq = HeckeCoset.mk K K q.rep := by
    change HeckeCoset.map le_rfl bot_le le_rfl q = _
    conv_lhs => rw [← HeckeCoset.mk_rep q]
    rw [HeckeCoset.map_mk]; rfl
  have hq_mem : q ∈ HeckeCoset.smulOrbit K Dq.rep (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep := by
    rw [HeckeCoset.smulOrbit_congr Dq.rep hmk1, ← HeckeCoset.mk_rep q,
      HeckeCoset.mk_bot_mem_smulOrbit_iff]
    change (1 : G)⁻¹ * (q.rep : G) ∈ DoubleCoset.doubleCoset (Dq.rep : G) (K : Set G) K
    rw [inv_one, one_mul, ← HeckeCoset.toSet_eq_doubleCoset_rep, hDq, HeckeCoset.toSet_mk]
    exact DoubleCoset.mem_doubleCoset_self K K _
  have hdisj : ∀ D : HeckeCoset (⊤ : Submonoid G) K K, D ≠ Dq →
      q ∉ HeckeCoset.smulOrbit K D.rep (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep := fun D hne h ↦
    Finset.disjoint_left.mp
      (HeckeCoset.smulOrbit_disjoint _ (by simpa only [HeckeCoset.mk_rep] using hne)) h hq_mem
  have hterm : ∀ D : HeckeCoset (⊤ : Submonoid G) K K,
      (∑ x ∈ HeckeCoset.smulOrbit K D.rep (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep,
        Finsupp.single x (m (HeckeCoset.mk ⊥ K D.rep)) :
        LeftCosetModule (⊤ : Submonoid G) K k) q =
      if q ∈ HeckeCoset.smulOrbit K D.rep (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep then
        m (HeckeCoset.mk ⊥ K D.rep) else 0 := fun D ↦ by
    rw [sum_apply]; simp only [Finsupp.single_apply]; rw [Finset.sum_ite_eq]
  simp_rw [hterm]
  by_cases hDqS : Dq ∈ S
  · rw [Finset.sum_eq_single Dq (fun D _ hne ↦ ite_eq_right (hdisj D hne))
      (fun hnot ↦ absurd hDqS hnot), ite_eq_left hq_mem]
    exact (coeff_eq_of_mem_leftCoset_invariants hm hq_mem).symm
  · have hmq : m q = 0 := by
      by_contra h0; exact hDqS (Finset.mem_image_of_mem proj (Finsupp.mem_support_iff.mpr h0))
    rw [hmq]
    exact Finset.sum_eq_zero fun D hDS ↦ ite_eq_right (hdisj D fun hEq ↦ hDqS (hEq ▸ hDS))

private noncomputable def heckeOpAlgHomEnd :
    (𝕋 (⊤ : Submonoid G) K k)ᵐᵒᵖ →ₐ[k] IntertwiningMap (leftCosetRep K k) (leftCosetRep K k) where
  toFun x := leftCosetRightHecke x.unop
  map_one' := DFunLike.ext _ _ fun m ↦ by simp [leftCosetRightHecke_apply]
  map_mul' x y := DFunLike.ext _ _ fun m ↦ by simp [leftCosetRightHecke_apply, mul_smul]
  map_zero' := DFunLike.ext _ _ fun m ↦ by simp [leftCosetRightHecke_apply]
  map_add' x y := DFunLike.ext _ _ fun m ↦ by
    simp [leftCosetRightHecke_apply, LeftCosetModule.add_smul]
  commutes' c := DFunLike.ext _ _ fun m ↦ by
    simp [leftCosetRightHecke_apply, Algebra.algebraMap_eq_smul_one, smul_assoc]

/-- Right convolution on `LeftCosetModule (⊤ : Submonoid G) K k` defines a `k`-algebra isomorphism
`(𝕋 (⊤ : Submonoid G) K k)ᵐᵒᵖ ≃ₐ[k] IntertwiningMap (leftCosetRep K k) (leftCosetRep K k)`. -/
noncomputable def heckeOpAlgEquivEnd :
    (𝕋 (⊤ : Submonoid G) K k)ᵐᵒᵖ ≃ₐ[k] IntertwiningMap (leftCosetRep K k) (leftCosetRep K k) :=
  AlgEquiv.ofBijective heckeOpAlgHomEnd
    ⟨fun x y hxy ↦ MulOpposite.unop_injective <|
      LeftCosetModule.eq_of_smul_eq_smul fun m ↦ DFunLike.congr_fun hxy m,
     fun Φ ↦ by
      obtain ⟨h, hh⟩ := exists_hecke_of_mem_leftCoset_invariants
        (leftCosetHomEquiv (leftCosetRep K k) Φ).property
      exact ⟨MulOpposite.op h, (leftCosetHomEquiv (leftCosetRep K k)).injective (Subtype.ext hh)⟩⟩

/-- Unfolding `heckeOpAlgEquivEnd x` as `leftCosetRightHecke x.unop`. -/
theorem heckeOpAlgEquivEnd_def (x : (𝕋 (⊤ : Submonoid G) K k)ᵐᵒᵖ) :
    heckeOpAlgEquivEnd x = leftCosetRightHecke x.unop := (rfl)

/-- Pointwise evaluation of `heckeOpAlgEquivEnd x` on `m`. -/
@[simp, grind =]
theorem heckeOpAlgEquivEnd_apply (x : (𝕋 (⊤ : Submonoid G) K k)ᵐᵒᵖ)
    (m : LeftCosetModule (⊤ : Submonoid G) K k) :
    heckeOpAlgEquivEnd x m = x • m := by
  change MulOpposite.op x.unop • m = x • m; rw [MulOpposite.op_unop]

private noncomputable def heckeToLeftCosetInvariantsLinearMap :
    𝕋 (⊤ : Submonoid G) K k →ₗ[𝕋 (⊤ : Submonoid G) K k]
      invariants ((leftCosetRep K k).comp K.subtype) :=
  LinearMap.toSpanSingleton (𝕋 (⊤ : Submonoid G) K k)
    (invariants ((leftCosetRep K k).comp K.subtype)) leftCosetSingleOneInvariant

/-- Acting on `[1 K]` (`leftCosetSingleOneInvariant`) defines an isomorphism of left
`𝕋 (⊤ : Submonoid G) K k`-modules
`𝕋 (⊤ : Submonoid G) K k ≃ₗ[𝕋 (⊤ : Submonoid G) K k] k[G / K]^K`. -/
noncomputable def heckeEquivLeftCosetInvariants :
    𝕋 (⊤ : Submonoid G) K k ≃ₗ[𝕋 (⊤ : Submonoid G) K k]
      invariants ((leftCosetRep K k).comp K.subtype) :=
  LinearEquiv.ofBijective heckeToLeftCosetInvariantsLinearMap
    ⟨fun h₁ h₂ heq ↦ by
      have heval : ∀ h : 𝕋 (⊤ : Submonoid G) K k,
          leftCosetHomEquiv (leftCosetRep K k) (leftCosetRightHecke h) =
            heckeToLeftCosetInvariantsLinearMap h := fun h ↦ by
        change _ = leftCosetHomEquiv (leftCosetRep K k)
          (h • (leftCosetHomEquiv (leftCosetRep K k)).symm leftCosetSingleOneInvariant)
        rw [leftCosetHomEquiv_symm_singleOne]
        exact congrArg (leftCosetHomEquiv (leftCosetRep K k)) (DFunLike.ext _ _ fun _ ↦ rfl)
      have hΦ : leftCosetRightHecke h₁ = leftCosetRightHecke h₂ :=
        (leftCosetHomEquiv (leftCosetRep K k)).injective
          ((heval h₁).trans (heq.trans (heval h₂).symm))
      exact LeftCosetModule.eq_of_smul_eq_smul fun m ↦ DFunLike.congr_fun hΦ m,
     fun v ↦ by
      obtain ⟨h, hh⟩ := exists_hecke_of_mem_leftCoset_invariants v.property
      refine ⟨h, Subtype.ext ?_⟩
      change (leftCosetHomEquiv (leftCosetRep K k)
        (h • (leftCosetHomEquiv (leftCosetRep K k)).symm leftCosetSingleOneInvariant) :
          LeftCosetModule (⊤ : Submonoid G) K k) = v.val
      rw [leftCosetHomEquiv_symm_singleOne, coe_leftCosetHomEquiv_apply,
        IntertwiningMap.hecke_smul_apply, IntertwiningMap.id_apply]
      exact hh⟩

/-- Unfolding `heckeEquivLeftCosetInvariants h` as `h • leftCosetSingleOneInvariant`. -/
theorem heckeEquivLeftCosetInvariants_def (h : 𝕋 (⊤ : Submonoid G) K k) :
    heckeEquivLeftCosetInvariants h = h • leftCosetSingleOneInvariant := (rfl)

/-- Underlying left-coset vector of `heckeEquivLeftCosetInvariants h`. -/
@[simp, grind =]
theorem coe_heckeEquivLeftCosetInvariants_apply (h : 𝕋 (⊤ : Submonoid G) K k) :
    (heckeEquivLeftCosetInvariants h : LeftCosetModule (⊤ : Submonoid G) K k) =
      MulOpposite.op h • Finsupp.single 1 1 := by
  change (leftCosetHomEquiv (leftCosetRep K k)
    (h • (leftCosetHomEquiv (leftCosetRep K k)).symm leftCosetSingleOneInvariant) :
      LeftCosetModule (⊤ : Submonoid G) K k) = _
  rw [leftCosetHomEquiv_symm_singleOne, coe_leftCosetHomEquiv_apply,
    IntertwiningMap.hecke_smul_apply, IntertwiningMap.id_apply]

/-- `heckeEquivLeftCosetInvariants` sends `1` to `leftCosetSingleOneInvariant`. -/
@[simp, grind =]
theorem heckeEquivLeftCosetInvariants_one :
    heckeEquivLeftCosetInvariants (1 : 𝕋 (⊤ : Submonoid G) K k) = leftCosetSingleOneInvariant := by
  rw [heckeEquivLeftCosetInvariants_def, one_smul]

end HeckeOnInvariants

end Representation
