module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Topology.Algebra.OpenSubgroup
public import TauCeti.NumberTheory.HeckeRing.LeftCosetModule.Action

import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
public import TauCeti.NumberTheory.HeckeRing.Algebra

/-!
# Spherical Hecke Algebras, the Satake Transform, and the Satake Isomorphism

Every compact open subgroup `K` of a topological group `G` is commensurated by `G`
(`OpenSubgroup.isHeckeTriple_top`), making `𝕋 (⊤ : Submonoid G) K R` an associative unital
`R`-algebra (`HeckeCosetModule.instAlgebraHeckeRing`).

Given an Iwasawa decomposition `G = B K`, a coweight homomorphism `ω : B →* Λ` trivial on `B ∩ K`,
and a normalizing character `δ : Λ →* Rˣ`, we define the Iwasawa coweight
`HeckeCosetModule.iwasawaWeight` on `G / K` and construct the twisted Iwasawa--Satake `R`-algebra
homomorphism `HeckeCosetModule.satakeTransform` via the right action on `LeftCosetModule`. Under
Weyl-orbit uniqueness and dominance triangularity, we construct the orbit-sum `R`-basis
`HeckeCosetModule.orbitSumBasis` of `HeckeCosetModule.wInvariantSubalgebra`, prove injectivity and
commutativity (`HeckeCosetModule.satakeTransform_injective`, `HeckeCosetModule.satake_mul_comm`),
and establish the abstract Satake isomorphism `HeckeCosetModule.satakeAlgEquiv` together with
character parameterization (`HeckeCosetModule.satakeAlgHomEquiv`, `HeckeCosetModule.wOrbitAlgHom`)
and functorial spherical Hecke transfer (`HeckeCosetModule.sphericalHeckeTransfer`).

## Main declarations

* `OpenSubgroup.isHeckeTriple_top`, 
  `HeckeCosetModule.instIsHeckeTripleTopBot`
* `HeckeCosetModule.iwasawaWeight`, `HeckeCosetModule.satakeTransform`,
  `HeckeCosetModule.satakeTransform_single`
* `HeckeCosetModule.wInvariantSubalgebra`, `HeckeCosetModule.orbitSum`,
  `HeckeCosetModule.orbitSumBasis`
* `HeckeCosetModule.satakeTransform_injective`, `HeckeCosetModule.satake_mul_comm`,
  `HeckeCosetModule.satakeToInvariants`, `HeckeCosetModule.satakeAlgEquiv`
* `HeckeCosetModule.satakeAlgHomEquiv`, `HeckeCosetModule.wOrbitChar`,
  `HeckeCosetModule.wOrbitAlgHom`, `HeckeCosetModule.sphericalHeckeTransfer`
* `HeckeCosetModule.exists_wInvariantSubalgebra_intUnits_witness`,
  `HeckeCosetModule.exists_nontrivial_satakeAlgEquiv_witness`: domain-authentic `[Nontrivial]`
  witnesses for `wInvariantSubalgebra` and `satakeAlgEquiv`.

## References

* Victor P. Snaith, *Derived Langlands VIII: Local GLn*, arXiv:2106.10729 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Pointwise HeckeCosetModule

namespace OpenSubgroup
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every compact open subgroup `K` of a topological group `G` is commensurated by `G`, forming a
diagonal Hecke triple `IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup`. -/
theorem isHeckeTriple_top (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) :
    IsHeckeTriple (⊤ : Submonoid G) K.toSubgroup K.toSubgroup :=
  IsHeckeTriple.of_diagonal le_top
    (Subgroup.Commensurable.commensurator_eq_top_of_isCompact_of_isOpen hK K.isOpen).ge
end OpenSubgroup

namespace HeckeCosetModule
section HeckeAlgebraInstance
variable {G : Type*} [Group G] {Δ : Submonoid G}

/-- Evaluation of `algebraMap R (𝕋 Δ H R)` as the scalar single-coset element `single R 1 r`. -/
@[simp]
theorem algebraMap_heckeRing_apply {H : Subgroup G} [IsHeckeTriple Δ H H]
    {R : Type*} [CommSemiring R] (r : R) : algebraMap R (𝕋 Δ H R) r = single R 1 r := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, smul_single_one]
end HeckeAlgebraInstance

section SatakeTransform
variable {G : Type*} [Group G] {K B : Subgroup G} {Λ : Type*} [CommGroup Λ]
  (hBK : ∀ g : G, ∃ b ∈ B, ∃ x ∈ K, g = b * x)

/-- The Iwasawa coweight `G / K → Λ` attached to `G = B K` and `ω : B →* Λ` trivial on `B ∩ K`,
sending `b x K` (`b ∈ B`, `x ∈ K`) to `ω b`. -/
noncomputable def iwasawaWeight (ω : B →* Λ) (q : HeckeCoset (⊤ : Submonoid G) ⊥ K) : Λ :=
  ω ⟨(hBK (q.rep : G)).choose, (hBK (q.rep : G)).choose_spec.1⟩

/-- Definitional unfolding of `HeckeCosetModule.iwasawaWeight`. -/
theorem iwasawaWeight_def (ω : B →* Λ) (q : HeckeCoset (⊤ : Submonoid G) ⊥ K) :
    iwasawaWeight hBK ω q = ω ⟨(hBK (q.rep : G)).choose, (hBK (q.rep : G)).choose_spec.1⟩ := (rfl)

/-- Evaluation of `iwasawaWeight` on any explicit factorization `g = b * x` (`b ∈ B`, `x ∈ K`). -/
theorem iwasawaWeight_mk_of_eq_mul {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker) {g b x : G}
    (hb : b ∈ B) (hx : x ∈ K) (hg : g = b * x) :
    iwasawaWeight hBK ω (HeckeCoset.mk ⊥ K ⟨g, Submonoid.mem_top g⟩) = ω ⟨b, hb⟩ := by
  rw [iwasawaWeight_def]
  set q : HeckeCoset (⊤ : Submonoid G) ⊥ K := HeckeCoset.mk ⊥ K ⟨g, Submonoid.mem_top g⟩
  set b₀ : G := (hBK (q.rep : G)).choose
  obtain ⟨x₀, hx₀, hrep⟩ := (hBK (q.rep : G)).choose_spec.2
  have hmemK : ((q.rep : G))⁻¹ * g ∈ K := HeckeCoset.inv_rep_mul_mem ⟨g, Submonoid.mem_top g⟩
  have hbb : b₀⁻¹ * b ∈ K := by
    have hrewrite : b₀⁻¹ * b = x₀ * (((b₀ * x₀)⁻¹ * (b * x)) * x⁻¹) := by group
    rw [hrewrite, ← hrep, ← hg]; exact K.mul_mem hx₀ (K.mul_mem hmemK (K.inv_mem hx))
  have hker : (⟨b₀, (hBK (q.rep : G)).choose_spec.1⟩ : B)⁻¹ * ⟨b, hb⟩ ∈ ω.ker :=
    hω (Subgroup.mem_subgroupOf.mpr hbb)
  exact inv_mul_eq_one.mp (by simpa [map_mul, map_inv] using hker)

/-- Evaluation of `HeckeCosetModule.iwasawaWeight` on a product `b * x` with `b ∈ B`, `x ∈ K`. -/
@[simp, grind =]
theorem iwasawaWeight_mk_mul {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker) (b : B) (x : K) :
    iwasawaWeight hBK ω (HeckeCoset.mk ⊥ K ⟨(b : G) * (x : G), Submonoid.mem_top _⟩) = ω b :=
  iwasawaWeight_mk_of_eq_mul hBK hω b.property x.property rfl

/-- Evaluation of `HeckeCosetModule.iwasawaWeight` at the identity coset `1`. -/
@[simp, grind =]
theorem iwasawaWeight_one {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker) : iwasawaWeight hBK ω 1 = 1 :=
  by rw [HeckeCoset.one_bot_def]; simpa using iwasawaWeight_mk_mul hBK hω 1 1

/-- Left-`B` equivariance of `iwasawaWeight` on left cosets `G / K`. -/
theorem iwasawaWeight_mk_left_mul {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker) (b : B) (g : G) :
    iwasawaWeight hBK ω (HeckeCoset.mk ⊥ K ⟨(b : G) * g, Submonoid.mem_top _⟩) =
      ω b * iwasawaWeight hBK ω (HeckeCoset.mk ⊥ K ⟨g, Submonoid.mem_top g⟩) := by
  obtain ⟨b', hb', x', hx', rfl⟩ := hBK g
  rw [iwasawaWeight_mk_of_eq_mul hBK hω (B.mul_mem b.property hb') hx'
      (_root_.mul_assoc (b : G) b' x').symm,
    iwasawaWeight_mk_of_eq_mul hBK hω hb' hx' rfl, ← map_mul]; rfl

variable {R : Type*} [CommSemiring R]

private noncomputable def iwasawaProj (ω : B →* Λ) (δ : Λ →* Rˣ) :
    LeftCosetModule (⊤ : Submonoid G) K R →ₗ[R] MonoidAlgebra R Λ :=
  Finsupp.linearCombination R fun q : HeckeCoset (⊤ : Submonoid G) ⊥ K ↦
    MonoidAlgebra.single (iwasawaWeight hBK ω q) (δ (iwasawaWeight hBK ω q) : R)

private theorem iwasawaProj_single (ω : B →* Λ) (δ : Λ →* Rˣ)
    (q : HeckeCoset (⊤ : Submonoid G) ⊥ K) (r : R) :
    iwasawaProj hBK ω δ (Finsupp.single q r) =
      MonoidAlgebra.single (iwasawaWeight hBK ω q) (r * (δ (iwasawaWeight hBK ω q) : R)) := by
  simp [iwasawaProj, Finsupp.linearCombination_single]

private theorem iwasawaProj_single_one {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker) (δ : Λ →* Rˣ) :
    iwasawaProj hBK ω δ (Finsupp.single 1 1) = 1 := by
  rw [iwasawaProj_single, iwasawaWeight_one hBK hω, map_one, Units.val_one, _root_.mul_one]; rfl

private theorem iwasawaProj_op_smul [IsHeckeTriple (⊤ : Submonoid G) K K] {ω : B →* Λ}
    (hω : K.subgroupOf B ≤ ω.ker) (δ : Λ →* Rˣ) (m : LeftCosetModule (⊤ : Submonoid G) K R)
    (f : 𝕋 (⊤ : Submonoid G) K R) :
    iwasawaProj hBK ω δ (MulOpposite.op f • m) = iwasawaProj hBK ω δ m *
      iwasawaProj hBK ω δ
        (MulOpposite.op f • (Finsupp.single 1 1 : LeftCosetModule (⊤ : Submonoid G) K R)) := by
  induction m using Finsupp.induction_linear with
  | zero => rw [smul_zero, map_zero, MulZeroClass.zero_mul]
  | add m₁ m₂ hm₁ hm₂ => rw [smul_add, map_add, map_add, hm₁, hm₂, _root_.add_mul]
  | single q c =>
    induction f using HeckeCosetModule.induction_linear with
    | h0 => rw [MulOpposite.op_zero, zero_smul, zero_smul, map_zero, MulZeroClass.mul_zero]
    | hadd f₁ f₂ hf₁ hf₂ =>
      rw [MulOpposite.op_add, LeftCosetModule.add_smul, LeftCosetModule.add_smul,
        map_add, map_add, hf₁, hf₂, _root_.mul_add]
    | hsingle D a =>
      classical
      obtain ⟨b₀, hb₀, x₀, hx₀, hqrep⟩ := hBK (q.rep : G)
      have hmk_b₀ : HeckeCoset.mk ⊥ K (q.rep : (⊤ : Submonoid G)) =
          HeckeCoset.mk ⊥ K ⟨b₀, Submonoid.mem_top b₀⟩ := by
        rw [HeckeCoset.mk_bot_eq_mk_bot, hqrep]
        have hxinv : (b₀ * x₀)⁻¹ * b₀ = x₀⁻¹ := by group
        exact hxinv ▸ K.inv_mem hx₀
      have hmk_one : HeckeCoset.mk ⊥ K ((1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep) =
          HeckeCoset.mk ⊥ K ⟨1, Submonoid.mem_top 1⟩ :=
        (HeckeCoset.mk_rep _).trans HeckeCoset.one_bot_def
      have hwq : iwasawaWeight hBK ω q = ω ⟨b₀, hb₀⟩ := by
        conv_lhs => rw [← HeckeCoset.mk_rep q]
        exact iwasawaWeight_mk_of_eq_mul hBK hω hb₀ hx₀ hqrep
      rw [LeftCosetModule.single_smul_single, LeftCosetModule.single_smul_single,
        HeckeCoset.smulOrbit_congr D.rep hmk_b₀, HeckeCoset.smulOrbit_congr D.rep hmk_one,
        map_sum, map_sum, HeckeCoset.smulOrbit_eq_image, HeckeCoset.smulOrbit_eq_image,
        Finset.sum_image (fun _ _ _ _ h ↦ HeckeCoset.smulOrbit_map_injective D.rep _ h),
        Finset.sum_image (fun _ _ _ _ h ↦ HeckeCoset.smulOrbit_map_injective D.rep _ h),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; dsimp only
      rw [iwasawaProj_single, iwasawaProj_single, iwasawaProj_single, hwq]
      have hcos_b₀ : HeckeCoset.mk ⊥ K
          (⟨(⟨b₀, Submonoid.mem_top b₀⟩ : (⊤ : Submonoid G)).val * (i.out : G) * (D.rep : G),
            (⊤ : Submonoid G).mul_mem ((⊤ : Submonoid G).mul_mem (Submonoid.mem_top b₀)
              (IsHeckeTriple.mem_of_mem_left K i.out.property)) D.rep.property⟩
                : (⊤ : Submonoid G)) =
          HeckeCoset.mk ⊥ K
            ⟨((⟨b₀, hb₀⟩ : B) : G) * ((i.out : G) * (D.rep : G)), Submonoid.mem_top _⟩ :=
        congrArg (HeckeCoset.mk ⊥ K) (Subtype.ext (_root_.mul_assoc b₀ (i.out : G) (D.rep : G)))
      have hcos_one : HeckeCoset.mk ⊥ K
          (⟨(⟨1, Submonoid.mem_top 1⟩ : (⊤ : Submonoid G)).val * (i.out : G) * (D.rep : G),
            (⊤ : Submonoid G).mul_mem
              ((⊤ : Submonoid G).mul_mem (⟨1, Submonoid.mem_top 1⟩ : (⊤ : Submonoid G)).property
                (IsHeckeTriple.mem_of_mem_left K i.out.property)) D.rep.property⟩
                  : (⊤ : Submonoid G)) =
          HeckeCoset.mk ⊥ K ⟨(i.out : G) * (D.rep : G), Submonoid.mem_top _⟩ :=
        congrArg (HeckeCoset.mk ⊥ K) (Subtype.ext <| by
          change (1 : G) * (i.out : G) * (D.rep : G) = _; rw [_root_.one_mul])
      rw [hcos_b₀, hcos_one, _root_.one_mul, iwasawaWeight_mk_left_mul hBK hω ⟨b₀, hb₀⟩,
        map_mul, Units.val_mul, MonoidAlgebra.single_mul_single]
      exact congrArg (MonoidAlgebra.single _) (by ring)

/-- The twisted Iwasawa--Satake transform `𝕋 (⊤ : Submonoid G) K R →ₐ[R] MonoidAlgebra R Λ`,
constructed via the right action of `𝕋 (⊤ : Submonoid G) K R` on `LeftCosetModule`. -/
noncomputable def satakeTransform [IsHeckeTriple (⊤ : Submonoid G) K K] {ω : B →* Λ}
    (hω : K.subgroupOf B ≤ ω.ker) (δ : Λ →* Rˣ) : 𝕋 (⊤ : Submonoid G) K R →ₐ[R] MonoidAlgebra R Λ
    where
  toFun f := iwasawaProj hBK ω δ
    (MulOpposite.op f • (Finsupp.single 1 1 : LeftCosetModule (⊤ : Submonoid G) K R))
  map_one' := by rw [MulOpposite.op_one, one_smul, iwasawaProj_single_one hBK hω δ]
  map_mul' f₁ f₂ := by rw [MulOpposite.op_mul, mul_smul, iwasawaProj_op_smul hBK hω δ]
  map_zero' := by rw [MulOpposite.op_zero, zero_smul, map_zero]
  map_add' f₁ f₂ := by rw [MulOpposite.op_add, LeftCosetModule.add_smul, map_add]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, MulOpposite.op_smul, smul_assoc, MulOpposite.op_one,
      one_smul, map_smul, iwasawaProj_single_one hBK hω δ, Algebra.algebraMap_eq_smul_one]

/-- Explicit double-coset formula for `satakeTransform` on `[K g K]` over `smulOrbit K g 1`. -/
theorem satakeTransform_single_smulOrbit [IsHeckeTriple (⊤ : Submonoid G) K K] {ω : B →* Λ}
    (hω : K.subgroupOf B ≤ ω.ker) (δ : Λ →* Rˣ) (g : (⊤ : Submonoid G)) (r : R) :
    satakeTransform hBK hω δ (single R (HeckeCoset.mk K K g) r) =
      r • ∑ z ∈ HeckeCoset.smulOrbit K g 1,
        MonoidAlgebra.single (iwasawaWeight hBK ω z) (δ (iwasawaWeight hBK ω z) : R) := by
  classical
  change iwasawaProj hBK ω δ
    (MulOpposite.op (single R (HeckeCoset.mk K K g) r) • Finsupp.single 1 1) = _
  have horb₁ := (HeckeCoset.smulOrbit_congr_left (H := K)
    (1 : HeckeCoset (⊤ : Submonoid G) ⊥ K).rep (HeckeCoset.mk_rep (HeckeCoset.mk K K g))).trans
    (HeckeCoset.smulOrbit_congr g ((HeckeCoset.mk_rep _).trans (HeckeCoset.one_bot_def (H := K))))
  rw [LeftCosetModule.single_smul_single, horb₁, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by
    rw [iwasawaProj_single, _root_.one_mul, MonoidAlgebra.smul_single']

/-- Explicit double-coset formula for `satakeTransform` on `[K g K]` indexed by
`DoubleCoset.DecompQuotient K K (g : G)` (`K g K = ⊔ᵢ σᵢ g K`). -/
@[simp]
theorem satakeTransform_single [IsHeckeTriple (⊤ : Submonoid G) K K] {ω : B →* Λ}
    (hω : K.subgroupOf B ≤ ω.ker) (δ : Λ →* Rˣ) (g : (⊤ : Submonoid G)) (r : R) :
    satakeTransform hBK hω δ (single R (HeckeCoset.mk K K g) r) =
      r • ∑ i : DoubleCoset.DecompQuotient K K (g : G),
        MonoidAlgebra.single
          (iwasawaWeight hBK ω (HeckeCoset.mk ⊥ K ⟨(i.out : G) * (g : G), Submonoid.mem_top _⟩))
          (δ (iwasawaWeight hBK ω
            (HeckeCoset.mk ⊥ K ⟨(i.out : G) * (g : G), Submonoid.mem_top _⟩)) : R) := by
  classical
  rw [satakeTransform_single_smulOrbit hBK hω δ g r, HeckeCoset.smulOrbit_eq_image,
    Finset.sum_image (fun _ _ _ _ h ↦ HeckeCoset.smulOrbit_map_injective _ _ h)]
  refine congrArg (r • ·) (Finset.sum_congr rfl fun i _ ↦ ?_); dsimp only
  have h1 : (⟨(1 : (⊤ : Submonoid G)).val * (i.out : G) * (g : G),
      (⊤ : Submonoid G).mul_mem ((⊤ : Submonoid G).mul_mem (1 : (⊤ : Submonoid G)).property
        (IsHeckeTriple.mem_of_mem_left K i.out.property)) g.property⟩ : (⊤ : Submonoid G)) =
      ⟨(i.out : G) * (g : G), Submonoid.mem_top _⟩ :=
    Subtype.ext (by change (1 : G) * (i.out : G) * (g : G) = _; rw [_root_.one_mul])
  rw [h1]
end SatakeTransform

section WeylInvariants
variable (W R Λ : Type*) [Group W] [CommSemiring R] [Monoid Λ] [MulDistribMulAction W Λ]

/-- The Weyl-invariant subalgebra `R[Λ]^W` of `MonoidAlgebra R Λ`. -/
noncomputable def wInvariantSubalgebra : Subalgebra R (MonoidAlgebra R Λ) where
  carrier := {p | ∀ w : W, MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ w) p = p}
  mul_mem' {a b} ha hb w := by rw [map_mul, ha w, hb w]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb w := by rw [map_add, ha w, hb w]
  zero_mem' _ := map_zero _
  algebraMap_mem' r _ := AlgEquiv.commutes _ r

variable {W R Λ}

/-- Definitional membership characterization of `wInvariantSubalgebra` via `domCongr`. -/
theorem mem_wInvariantSubalgebra_domCongr {p : MonoidAlgebra R Λ} :
    p ∈ wInvariantSubalgebra W R Λ ↔
      ∀ w : W, MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ w) p = p := (Iff.rfl)

/-- Coefficient invariance: `p ∈ R[Λ]^W` iff `p.coeff (w • ν) = p.coeff ν` for all `w` and `ν`. -/
@[simp, grind =]
theorem mem_wInvariantSubalgebra_iff {p : MonoidAlgebra R Λ} :
    p ∈ wInvariantSubalgebra W R Λ ↔ ∀ (w : W) (ν : Λ), p.coeff (w • ν) = p.coeff ν := by
  rw [mem_wInvariantSubalgebra_domCongr]
  refine ⟨fun h w ν ↦ ?_, fun h w ↦ ?_⟩
  · simpa [MonoidAlgebra.coeff_domCongr] using congrArg (fun q ↦ q.coeff ν) (h w⁻¹)
  · ext ν; simpa [MonoidAlgebra.coeff_domCongr] using h w⁻¹ ν

private theorem coeff_val_sum_smul {ι : Type*} (s : Finset ι) (r : ι → R)
    (f : ι → wInvariantSubalgebra W R Λ) (ν : Λ) :
    ((∑ i ∈ s, r i • f i : wInvariantSubalgebra W R Λ) : MonoidAlgebra R Λ).coeff ν =
      ∑ i ∈ s, r i * (f i : MonoidAlgebra R Λ).coeff ν := by
  change ((wInvariantSubalgebra W R Λ).val (∑ i ∈ s, r i • f i)).coeff ν = _
  rw [map_sum, MonoidAlgebra.coeff_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AlgHom.map_smul_of_tower, MonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul]; rfl

section OrbitSum
variable [Finite W]

private theorem coeff_sum_orbit_single (ν μ : Λ) [Decidable (∃ w : W, w • ν = μ)] :
    (∑ x ∈ (Set.finite_range fun w : W ↦ w • ν).toFinset,
      MonoidAlgebra.single x (1 : R)).coeff μ = if ∃ w : W, w • ν = μ then 1 else 0 := by
  classical
  rw [MonoidAlgebra.coeff_sum, _root_.sum_apply]
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_ite_eq]; simp only [Set.Finite.mem_toFinset, Set.mem_range]

variable (W R) in
/-- The `W`-orbit sum `m_ν = ∑_{μ ∈ W • ν} e^μ` as an element of `wInvariantSubalgebra W R Λ`. -/
noncomputable def orbitSum (ν : Λ) : wInvariantSubalgebra W R Λ :=
  ⟨∑ μ ∈ (Set.finite_range fun w : W ↦ w • ν).toFinset, MonoidAlgebra.single μ (1 : R), by
    rw [mem_wInvariantSubalgebra_iff]; intro w μ; classical
    rw [coeff_sum_orbit_single, coeff_sum_orbit_single]
    have hiff : (∃ y : W, y • ν = w • μ) ↔ (∃ y : W, y • ν = μ) :=
      ⟨fun ⟨y, hy⟩ ↦ ⟨w⁻¹ * y, by rw [mul_smul, hy, inv_smul_smul]⟩,
       fun ⟨y, hy⟩ ↦ ⟨w * y, by rw [mul_smul, hy]⟩⟩
    split_ifs with h₁ h₂ h₂
    · rfl
    · exact absurd (hiff.mp h₁) h₂
    · exact absurd (hiff.mpr h₂) h₁
    · rfl⟩

/-- Coercion of `HeckeCosetModule.orbitSum` to `MonoidAlgebra R Λ`. -/
theorem coe_orbitSum_def (ν : Λ) :
    (orbitSum W R ν : MonoidAlgebra R Λ) =
      ∑ μ ∈ (Set.finite_range fun w : W ↦ w • ν).toFinset, MonoidAlgebra.single μ (1 : R) := (rfl)

/-- For any `μ` in the `W`-orbit of `ν`, the `μ`-coefficient of `orbitSum W R ν` equals `1`. -/
theorem coeff_orbitSum_of_exists {ν μ : Λ} (h : ∃ w : W, w • ν = μ) :
    (orbitSum W R ν : MonoidAlgebra R Λ).coeff μ = 1 := by
  classical rw [coe_orbitSum_def, coeff_sum_orbit_single, ite_eq_left h]

/-- For any `μ` outside the `W`-orbit of `ν`, the `μ`-coefficient of `orbitSum W R ν` vanishes. -/
theorem coeff_orbitSum_of_not_exists {ν μ : Λ} (h : ¬ ∃ w : W, w • ν = μ) :
    (orbitSum W R ν : MonoidAlgebra R Λ).coeff μ = 0 := by
  classical rw [coe_orbitSum_def, coeff_sum_orbit_single, ite_eq_right h]

/-- The `ν`-coefficient of `HeckeCosetModule.orbitSum W R ν` equals `1`. -/
@[simp, grind =]
theorem coeff_orbitSum_self (ν : Λ) : (orbitSum W R ν : MonoidAlgebra R Λ).coeff ν = 1 :=
  coeff_orbitSum_of_exists ⟨1, one_smul W ν⟩

/-- When every `W`-orbit in `Λ` meets `Λpos` in a unique dominant element, the orbit sums
`{orbitSum W R (lam : Λ)}_{lam : Λpos}` form a free `R`-basis of `wInvariantSubalgebra W R Λ`. -/
noncomputable def orbitSumBasis {Λpos : Set Λ}
    (horbit : ∀ ν : Λ, ∃! lam : Λpos, ∃ w : W, w • (lam : Λ) = ν) :
    Module.Basis Λpos R (wInvariantSubalgebra W R Λ) :=
  Module.Basis.ofRepr
    { toFun p := p.val.coeff.comapDomain Subtype.val Subtype.val_injective.injOn
      map_add' p q := by ext lam; simp [Finsupp.comapDomain_apply]
      map_smul' r p := by ext lam; simp [Finsupp.comapDomain_apply]
      invFun f := Finsupp.linearCombination R (fun lam : Λpos ↦ orbitSum W R (lam : Λ)) f
      left_inv p := by
        apply Subtype.ext; ext ν
        obtain ⟨lam₀, ⟨w₀, hw₀⟩, hlam₀_uniq⟩ := horbit ν; classical
        set g : Λpos →₀ R := p.val.coeff.comapDomain Subtype.val Subtype.val_injective.injOn
        change ((Finsupp.linearCombination R (fun lam : Λpos ↦ orbitSum W R (lam : Λ)) g :
          wInvariantSubalgebra W R Λ) : MonoidAlgebra R Λ).coeff ν = p.val.coeff ν
        rw [Finsupp.linearCombination_apply, Finsupp.sum, coeff_val_sum_smul]
        have hzero : ∀ lam ∈ g.support, lam ≠ lam₀ →
            g lam * (orbitSum W R (lam : Λ) : MonoidAlgebra R Λ).coeff ν = 0 := fun lam _ hne ↦ by
          rw [coeff_orbitSum_of_not_exists fun hex ↦ hne (hlam₀_uniq lam hex),
            MulZeroClass.mul_zero]
        have hp_inv : g lam₀ = p.val.coeff ν := by
          change p.val.coeff (lam₀ : Λ) = p.val.coeff ν
          rw [← hw₀, (mem_wInvariantSubalgebra_iff.mp p.property) w₀ (lam₀ : Λ)]
        by_cases hmem : lam₀ ∈ g.support
        · rw [Finset.sum_eq_single_of_mem lam₀ hmem hzero,
            coeff_orbitSum_of_exists ⟨w₀, hw₀⟩, _root_.mul_one, hp_inv]
        · rw [Finset.sum_eq_zero fun lam hlam ↦ hzero lam hlam (ne_of_mem_of_not_mem hlam hmem)]
          exact (hp_inv.symm.trans (Finsupp.notMem_support_iff.mp hmem)).symm
      right_inv f := by
        ext μ; classical
        simp only [Finsupp.comapDomain_apply, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [coeff_val_sum_smul]
        obtain ⟨lam₀, -, hlam₀_uniq⟩ := horbit (μ : Λ)
        have hμ_eq : μ = lam₀ := hlam₀_uniq μ ⟨1, one_smul W (μ : Λ)⟩
        have hzero : ∀ lam ∈ f.support, lam ≠ μ →
            f lam * (orbitSum W R (lam : Λ) : MonoidAlgebra R Λ).coeff (μ : Λ) = 0 :=
          fun lam _ hne ↦ by
            rw [coeff_orbitSum_of_not_exists fun hex ↦
              hne ((hlam₀_uniq lam hex).trans hμ_eq.symm), MulZeroClass.mul_zero]
        by_cases hmem : μ ∈ f.support
        · rw [Finset.sum_eq_single_of_mem μ hmem hzero, coeff_orbitSum_self, _root_.mul_one]
        · rw [Finset.sum_eq_zero fun lam hlam ↦ hzero lam hlam (ne_of_mem_of_not_mem hlam hmem)]
          exact (Finsupp.notMem_support_iff.mp hmem).symm }

/-- Evaluation of `HeckeCosetModule.orbitSumBasis` at `lam : Λpos`. -/
@[simp, grind =]
theorem orbitSumBasis_apply {Λpos : Set Λ}
    (horbit : ∀ ν : Λ, ∃! lam : Λpos, ∃ w : W, w • (lam : Λ) = ν) (lam : Λpos) :
    orbitSumBasis horbit lam = orbitSum W R (lam : Λ) := by
  simp [orbitSumBasis, Module.Basis.coe_ofRepr, Finsupp.linearCombination_single]

/-- Coordinate of `p ∈ wInvariantSubalgebra W R Λ` with respect to `orbitSumBasis`. -/
@[simp, grind =]
theorem orbitSumBasis_repr_apply {Λpos : Set Λ}
    (horbit : ∀ ν : Λ, ∃! lam : Λpos, ∃ w : W, w • (lam : Λ) = ν)
    (p : wInvariantSubalgebra W R Λ) (lam : Λpos) :
    (orbitSumBasis horbit).repr p lam = p.val.coeff (lam : Λ) := by
  simp [orbitSumBasis, Finsupp.comapDomain_apply]
end OrbitSum
end WeylInvariants

section SatakeIsomorphism
variable {G : Type*} [Group G] {K B : Subgroup G} [IsHeckeTriple (⊤ : Submonoid G) K K]
  {Λ : Type*} [CommGroup Λ] {R : Type*} [CommRing R]

section Triangular
variable (hBK : ∀ g : G, ∃ b ∈ B, ∃ x ∈ K, g = b * x) {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker)
  (δ : Λ →* Rˣ) {Λpos : Set Λ} [PartialOrder Λpos]
  (c : Module.Basis Λpos R (𝕋 (⊤ : Submonoid G) K R))
  (hlead : ∀ lam : Λpos, IsUnit ((satakeTransform hBK hω δ (c lam)).coeff (lam : Λ)))
  (hsupp : ∀ lam μ : Λpos, (satakeTransform hBK hω δ (c lam)).coeff (μ : Λ) ≠ 0 → μ ≤ lam)

include c hlead hsupp in
/-- Triangularity implies injectivity of `satakeTransform`. -/
theorem satakeTransform_injective : Function.Injective (satakeTransform hBK hω δ) := by
  refine (injective_iff_map_eq_zero (satakeTransform hBK hω δ)).mpr fun f hf ↦ ?_
  by_contra hf0
  have hrepr0 : c.repr f ≠ 0 := fun h ↦ hf0 (c.repr.map_eq_zero_iff.mp h)
  obtain ⟨lam₀, hlam₀⟩ := Finset.exists_maximal (Finsupp.support_nonempty_iff.mpr hrepr0)
  have hmem₀ : lam₀ ∈ (c.repr f).support := hlam₀.prop
  have hexp : f = ∑ lam ∈ (c.repr f).support, (c.repr f lam) • c lam := by
    conv_lhs => rw [← c.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hexp, map_sum] at hf
  have hcoeff := congrArg (fun p : MonoidAlgebra R Λ ↦ p.coeff (lam₀ : Λ)) hf
  rw [MonoidAlgebra.coeff_zero, MonoidAlgebra.coeff_sum, _root_.sum_apply] at hcoeff
  have hother : ∀ lam ∈ (c.repr f).support, lam ≠ lam₀ →
      ((satakeTransform hBK hω δ) ((c.repr f lam) • c lam)).coeff (lam₀ : Λ) = 0 := by
    intro lam hlam hne
    rw [AlgHom.map_smul_of_tower, MonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul]
    by_cases hc0 : (satakeTransform hBK hω δ (c lam)).coeff (lam₀ : Λ) = 0
    · rw [hc0, MulZeroClass.mul_zero]
    · exact absurd
        (le_antisymm (hsupp lam lam₀ hc0) (hlam₀.le_of_ge hlam (hsupp lam lam₀ hc0))).symm hne
  rw [Finset.sum_eq_single_of_mem lam₀ hmem₀ hother, AlgHom.map_smul_of_tower,
    MonoidAlgebra.coeff_smul, _root_.smul_apply, smul_eq_mul] at hcoeff
  exact (Finsupp.mem_support_iff.mp hmem₀) ((hlead lam₀).mul_left_eq_zero.mp hcoeff)

include c hlead hsupp in
/-- Under triangularity of `satakeTransform`, `𝕋 (⊤ : Submonoid G) K R` is commutative. -/
theorem satake_mul_comm (f₁ f₂ : 𝕋 (⊤ : Submonoid G) K R) : f₁ * f₂ = f₂ * f₁ :=
  satakeTransform_injective hBK hω δ c hlead hsupp (by rw [map_mul, map_mul, mul_comm])
end Triangular

/-- Codomain restriction of `satakeTransform` to `wInvariantSubalgebra W R Λ`. -/
noncomputable def satakeToInvariants {W : Type*} [Group W] [MulDistribMulAction W Λ]
    (hBK : ∀ g : G, ∃ b ∈ B, ∃ x ∈ K, g = b * x) {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker)
    (δ : Λ →* Rˣ) (hinv : ∀ f : 𝕋 (⊤ : Submonoid G) K R,
      satakeTransform hBK hω δ f ∈ wInvariantSubalgebra W R Λ) :
    𝕋 (⊤ : Submonoid G) K R →ₐ[R] wInvariantSubalgebra W R Λ :=
  (satakeTransform hBK hω δ).codRestrict (wInvariantSubalgebra W R Λ) hinv

/-- Coercion of `HeckeCosetModule.satakeToInvariants` to `MonoidAlgebra R Λ`. -/
@[simp, grind =]
theorem coe_satakeToInvariants_apply {W : Type*} [Group W] [MulDistribMulAction W Λ]
    (hBK : ∀ g : G, ∃ b ∈ B, ∃ x ∈ K, g = b * x) {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker)
    (δ : Λ →* Rˣ) (hinv : ∀ f : 𝕋 (⊤ : Submonoid G) K R,
      satakeTransform hBK hω δ f ∈ wInvariantSubalgebra W R Λ) (f : 𝕋 (⊤ : Submonoid G) K R) :
    (satakeToInvariants hBK hω δ hinv f : MonoidAlgebra R Λ) = satakeTransform hBK hω δ f := (rfl)

section SatakeEquiv
variable {W : Type*} [Group W] [Finite W] [MulDistribMulAction W Λ]
  (hBK : ∀ g : G, ∃ b ∈ B, ∃ x ∈ K, g = b * x) {ω : B →* Λ} (hω : K.subgroupOf B ≤ ω.ker)
  (δ : Λ →* Rˣ) (hinv : ∀ f : 𝕋 (⊤ : Submonoid G) K R,
    satakeTransform hBK hω δ f ∈ wInvariantSubalgebra W R Λ) {Λpos : Set Λ} [PartialOrder Λpos]
  (c : Module.Basis Λpos R (𝕋 (⊤ : Submonoid G) K R))
  (horbit : ∀ ν : Λ, ∃! lam : Λpos, ∃ w : W, w • (lam : Λ) = ν)
  (hfin : ∀ lam : Λpos, {μ : Λpos | μ ≤ lam}.Finite)
  (hlead : ∀ lam : Λpos, IsUnit ((satakeTransform hBK hω δ (c lam)).coeff (lam : Λ)))
  (hsupp : ∀ lam μ : Λpos, (satakeTransform hBK hω δ (c lam)).coeff (μ : Λ) ≠ 0 → μ ≤ lam)

include c horbit hfin hlead hsupp in
private theorem orbitSum_mem_range_satakeToInvariants (lam : Λpos) :
    orbitSum W R (lam : Λ) ∈ (satakeToInvariants hBK hω δ hinv).range := by
  classical
  set S := satakeToInvariants hBK hω δ hinv; set mBasis := orbitSumBasis (R := R) horbit
  induction hn : (hfin lam).toFinset.card using Nat.strong_induction_on generalizing lam with
  | _ n ih =>
    set p : wInvariantSubalgebra W R Λ := S (c lam)
    have hsupp_sub : (mBasis.repr p).support ⊆ (hfin lam).toFinset := fun μ hμ ↦ by
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      rw [Finsupp.mem_support_iff, orbitSumBasis_repr_apply] at hμ; exact hsupp lam μ hμ
    have hexp : p = ∑ μ ∈ (hfin lam).toFinset, (mBasis.repr p μ) • orbitSum W R (μ : Λ) := by
      have h1 : p = ∑ μ ∈ (hfin lam).toFinset, (mBasis.repr p μ) • mBasis μ := by
        conv_lhs => rw [← mBasis.linearCombination_repr p, Finsupp.linearCombination_apply]
        exact Finsupp.sum_of_support_subset _ hsupp_sub _ fun _ _ ↦ zero_smul _ _
      exact h1.trans (Finset.sum_congr rfl fun μ _ ↦ by rw [orbitSumBasis_apply])
    have hlam_mem : lam ∈ (hfin lam).toFinset := by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    have hsplit : p = (mBasis.repr p lam) • orbitSum W R (lam : Λ) +
        ∑ μ ∈ (hfin lam).toFinset.erase lam, (mBasis.repr p μ) • orbitSum W R (μ : Λ) := by
      conv_lhs => rw [hexp]; rw [← Finset.add_sum_erase _ _ hlam_mem]
    obtain ⟨u, hu⟩ := hlead lam
    have hrest_mem :
        (∑ μ ∈ (hfin lam).toFinset.erase lam, (mBasis.repr p μ) • orbitSum W R (μ : Λ)) ∈
          S.range := Subalgebra.sum_mem S.range fun μ hμ ↦ by
      obtain ⟨hμ_ne, hμ_le_fin⟩ := Finset.mem_erase.mp hμ
      have hμ_le : μ ≤ lam := (Set.Finite.mem_toFinset _).mp hμ_le_fin
      have hcard_lt : (hfin μ).toFinset.card < n := hn ▸ Finset.card_lt_card
        ⟨fun ν hν ↦ by
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hν ⊢; exact le_trans hν hμ_le,
         fun hc ↦ hμ_ne (le_antisymm hμ_le ((Set.Finite.mem_toFinset _).mp (hc hlam_mem)))⟩
      exact Subalgebra.smul_mem S.range (ih _ hcard_lt μ rfl) (mBasis.repr p μ)
    have hlead_term : (u : R) • orbitSum W R (lam : Λ) =
        p - ∑ μ ∈ (hfin lam).toFinset.erase lam, (mBasis.repr p μ) • orbitSum W R (μ : Λ) := by
      rw [hu.trans (orbitSumBasis_repr_apply horbit p lam).symm, eq_sub_iff_add_eq]
      exact hsplit.symm
    have hsmul_inv :
        orbitSum W R (lam : Λ) = (↑u⁻¹ : R) • ((u : R) • orbitSum W R (lam : Λ)) := by
      rw [← mul_smul, Units.inv_mul, one_smul]
    rw [hsmul_inv, hlead_term]
    exact Subalgebra.smul_mem S.range (S.range.sub_mem ⟨c lam, rfl⟩ hrest_mem) (↑u⁻¹ : R)

/-- The abstract Satake isomorphism `𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ`
under Weyl-orbit uniqueness and dominance triangularity of `satakeTransform`. -/
noncomputable def satakeAlgEquiv :
    𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ :=
  AlgEquiv.ofBijective (satakeToInvariants hBK hω δ hinv)
    ⟨fun _ _ h ↦ satakeTransform_injective hBK hω δ c hlead hsupp (congrArg Subtype.val h),
     fun p ↦ by
       set mBasis := orbitSumBasis (R := R) horbit
       have hp_eq : p = (mBasis.repr p).sum fun lam r ↦ r • orbitSum W R (lam : Λ) := by
         conv_lhs => rw [← mBasis.linearCombination_repr p, Finsupp.linearCombination_apply]
         exact Finsupp.sum_congr fun lam _ ↦ by rw [orbitSumBasis_apply]
       rw [hp_eq, Finsupp.sum]
       exact Subalgebra.sum_mem _ fun lam _ ↦ Subalgebra.smul_mem _
         (orbitSum_mem_range_satakeToInvariants hBK hω δ hinv c horbit hfin hlead hsupp lam) _⟩

/-- Coercion of `HeckeCosetModule.satakeAlgEquiv` to `MonoidAlgebra R Λ`. -/
@[simp, grind =]
theorem coe_satakeAlgEquiv_apply (f : 𝕋 (⊤ : Submonoid G) K R) :
    ((satakeAlgEquiv hBK hω δ hinv c horbit hfin hlead hsupp f :
        wInvariantSubalgebra W R Λ) : MonoidAlgebra R Λ) = satakeTransform hBK hω δ f := (rfl)
end SatakeEquiv
end SatakeIsomorphism

section SatakeParameters
section Characters
variable {G W Λ R : Type*} [Group G] {K : Subgroup G} [IsHeckeTriple (⊤ : Submonoid G) K K]
  [Group W] [Monoid Λ] [MulDistribMulAction W Λ] [CommSemiring R]

/-- Canonical bijection between `R`-algebra homomorphisms `R[Λ]^W →ₐ[R] S` and spherical Hecke
`R`-algebra homomorphisms `𝕋 (⊤ : Submonoid G) K R →ₐ[R] S` via precomposition with `S_eqv`. -/
noncomputable def satakeAlgHomEquiv (S : Type*) [Semiring S] [Algebra R S]
    (S_eqv : 𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ) :
    (wInvariantSubalgebra W R Λ →ₐ[R] S) ≃ (𝕋 (⊤ : Submonoid G) K R →ₐ[R] S) where
  toFun θ := θ.comp S_eqv.toAlgHom
  invFun η := η.comp S_eqv.symm.toAlgHom
  left_inv θ := AlgHom.ext fun p ↦ congrArg θ (S_eqv.apply_symm_apply p)
  right_inv η := AlgHom.ext fun f ↦ congrArg η (S_eqv.symm_apply_apply f)

/-- Forward evaluation of `HeckeCosetModule.satakeAlgHomEquiv` on an algebra homomorphism. -/
@[simp, grind =]
theorem satakeAlgHomEquiv_apply {S : Type*} [Semiring S] [Algebra R S]
    (S_eqv : 𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ)
    (θ : wInvariantSubalgebra W R Λ →ₐ[R] S) (f : 𝕋 (⊤ : Submonoid G) K R) :
    satakeAlgHomEquiv S S_eqv θ f = θ (S_eqv f) := (rfl)

/-- Inverse evaluation of `HeckeCosetModule.satakeAlgHomEquiv` on an algebra homomorphism. -/
@[simp, grind =]
theorem satakeAlgHomEquiv_symm_apply {S : Type*} [Semiring S] [Algebra R S]
    (S_eqv : 𝕋 (⊤ : Submonoid G) K R ≃ₐ[R] wInvariantSubalgebra W R Λ)
    (η : 𝕋 (⊤ : Submonoid G) K R →ₐ[R] S) (p : wInvariantSubalgebra W R Λ) :
    (satakeAlgHomEquiv S S_eqv).symm η p = η (S_eqv.symm p) := (rfl)
end Characters

section OrbitChar
variable {W Λ R S : Type*} [Group W] [Monoid Λ] [MulDistribMulAction W Λ]

/-- Left `W`-action `(w • χ)(ν) = χ(w⁻¹ • ν)` on group characters `Λ →* Sˣ`. -/
def wOrbitChar [Monoid S] (w : W) (χ : Λ →* Sˣ) : Λ →* Sˣ :=
  χ.comp (MulDistribMulAction.toMulEquiv Λ w⁻¹).toMonoidHom

/-- Pointwise evaluation of `HeckeCosetModule.wOrbitChar`. -/
@[simp, grind =]
theorem wOrbitChar_apply [Monoid S] (w : W) (χ : Λ →* Sˣ) (ν : Λ) :
    wOrbitChar w χ ν = χ (w⁻¹ • ν) := (rfl)

/-- Identity action of `HeckeCosetModule.wOrbitChar`. -/
@[simp]
theorem wOrbitChar_one [Monoid S] (χ : Λ →* Sˣ) : wOrbitChar (1 : W) χ = χ := by ext; simp

/-- Multiplicative compatibility of `HeckeCosetModule.wOrbitChar`. -/
@[simp]
theorem wOrbitChar_mul [Monoid S] (w₁ w₂ : W) (χ : Λ →* Sˣ) :
    wOrbitChar (w₁ * w₂) χ = wOrbitChar w₁ (wOrbitChar w₂ χ) := by ext; simp [mul_smul]

variable [CommSemiring R] [Semiring S] [Algebra R S]

variable (R) in
/-- `R`-algebra homomorphism `wInvariantSubalgebra W R Λ →ₐ[R] S` induced by `χ : Λ →* Sˣ`. -/
noncomputable def wOrbitAlgHom (χ : Λ →* Sˣ) : wInvariantSubalgebra W R Λ →ₐ[R] S :=
  (MonoidAlgebra.lift R S Λ ((Units.coeHom S).comp χ)).comp (wInvariantSubalgebra W R Λ).val

/-- Evaluation of `HeckeCosetModule.wOrbitAlgHom` on `p ∈ wInvariantSubalgebra W R Λ`. -/
@[simp, grind =]
theorem wOrbitAlgHom_apply (χ : Λ →* Sˣ) (p : wInvariantSubalgebra W R Λ) :
    wOrbitAlgHom R (W := W) χ p = MonoidAlgebra.lift R S Λ ((Units.coeHom S).comp χ) p.val := (rfl)

/-- `W`-orbit invariance: `wOrbitAlgHom R (wOrbitChar w χ) = wOrbitAlgHom R χ`. -/
@[simp]
theorem wOrbitAlgHom_wOrbitChar (w : W) (χ : Λ →* Sˣ) :
    wOrbitAlgHom R (W := W) (wOrbitChar w χ) = wOrbitAlgHom R (W := W) χ := by
  ext p
  have hcomp : MonoidAlgebra.lift R S Λ ((Units.coeHom S).comp (wOrbitChar w χ)) =
      (MonoidAlgebra.lift R S Λ ((Units.coeHom S).comp χ)).comp
        (MonoidAlgebra.domCongr R R (MulDistribMulAction.toMulEquiv Λ w⁻¹)).toAlgHom := by
    refine MonoidAlgebra.algHom_ext (fun ν ↦ by simp) ?_; apply AlgHom.ext; intro r; simp
  rw [wOrbitAlgHom_apply, wOrbitAlgHom_apply, hcomp, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    mem_wInvariantSubalgebra_domCongr.mp p.property w⁻¹]
end OrbitChar

section Transfer
variable {G₁ G₂ G₃ W₁ W₂ W₃ Λ₁ Λ₂ Λ₃ R : Type*}
  [Group G₁] [Group G₂] [Group G₃] {K₁ : Subgroup G₁} {K₂ : Subgroup G₂} {K₃ : Subgroup G₃}
  [IsHeckeTriple (⊤ : Submonoid G₁) K₁ K₁] [IsHeckeTriple (⊤ : Submonoid G₂) K₂ K₂]
  [IsHeckeTriple (⊤ : Submonoid G₃) K₃ K₃]
  [Group W₁] [Group W₂] [Group W₃] [Monoid Λ₁] [Monoid Λ₂] [Monoid Λ₃]
  [MulDistribMulAction W₁ Λ₁] [MulDistribMulAction W₂ Λ₂] [MulDistribMulAction W₃ Λ₃]
  [CommSemiring R]

/-- Functorial spherical Hecke transfer `b_Φ = S₂⁻¹ ∘ Φ ∘ S₁` across `S₁` and `S₂`. -/
noncomputable def sphericalHeckeTransfer
    (S₁ : 𝕋 (⊤ : Submonoid G₁) K₁ R ≃ₐ[R] wInvariantSubalgebra W₁ R Λ₁)
    (S₂ : 𝕋 (⊤ : Submonoid G₂) K₂ R ≃ₐ[R] wInvariantSubalgebra W₂ R Λ₂)
    (Φ : wInvariantSubalgebra W₁ R Λ₁ →ₐ[R] wInvariantSubalgebra W₂ R Λ₂) :
    𝕋 (⊤ : Submonoid G₁) K₁ R →ₐ[R] 𝕋 (⊤ : Submonoid G₂) K₂ R :=
  S₂.symm.toAlgHom.comp (Φ.comp S₁.toAlgHom)

section TwoGroups
variable (S₁ : 𝕋 (⊤ : Submonoid G₁) K₁ R ≃ₐ[R] wInvariantSubalgebra W₁ R Λ₁)
  (S₂ : 𝕋 (⊤ : Submonoid G₂) K₂ R ≃ₐ[R] wInvariantSubalgebra W₂ R Λ₂)
  (Φ : wInvariantSubalgebra W₁ R Λ₁ →ₐ[R] wInvariantSubalgebra W₂ R Λ₂)

/-- Definitional unfolding of `HeckeCosetModule.sphericalHeckeTransfer`. -/
theorem sphericalHeckeTransfer_def :
    sphericalHeckeTransfer S₁ S₂ Φ = S₂.symm.toAlgHom.comp (Φ.comp S₁.toAlgHom) := (rfl)

/-- Pointwise evaluation of `HeckeCosetModule.sphericalHeckeTransfer`. -/
@[simp, grind =]
theorem sphericalHeckeTransfer_apply (f : 𝕋 (⊤ : Submonoid G₁) K₁ R) :
    sphericalHeckeTransfer S₁ S₂ Φ f = S₂.symm (Φ (S₁ f)) := (rfl)

/-- Intertwining identity `S₂ ∘ b_Φ = Φ ∘ S₁`. -/
@[simp]
theorem comp_sphericalHeckeTransfer :
    S₂.toAlgHom.comp (sphericalHeckeTransfer S₁ S₂ Φ) = Φ.comp S₁.toAlgHom :=
  AlgHom.ext fun f ↦ S₂.apply_symm_apply (Φ (S₁ f))

/-- Uniqueness of `sphericalHeckeTransfer`: `S₂ ∘ b = Φ ∘ S₁` iff
`b = sphericalHeckeTransfer S₁ S₂ Φ`. -/
theorem eq_sphericalHeckeTransfer_iff
    (b : 𝕋 (⊤ : Submonoid G₁) K₁ R →ₐ[R] 𝕋 (⊤ : Submonoid G₂) K₂ R) :
    S₂.toAlgHom.comp b = Φ.comp S₁.toAlgHom ↔ b = sphericalHeckeTransfer S₁ S₂ Φ := by
  refine ⟨fun h ↦ AlgHom.ext fun f ↦ S₂.injective ?_,
    fun h ↦ h ▸ comp_sphericalHeckeTransfer S₁ S₂ Φ⟩
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, sphericalHeckeTransfer_apply,
    S₂.apply_symm_apply] using AlgHom.congr_fun h f
end TwoGroups

/-- Functorial identity law `b_{id} = id` for `sphericalHeckeTransfer`. -/
@[simp]
theorem sphericalHeckeTransfer_id
    (S₁ : 𝕋 (⊤ : Submonoid G₁) K₁ R ≃ₐ[R] wInvariantSubalgebra W₁ R Λ₁) :
    sphericalHeckeTransfer S₁ S₁ (AlgHom.id R (wInvariantSubalgebra W₁ R Λ₁)) =
      AlgHom.id R (𝕋 (⊤ : Submonoid G₁) K₁ R) :=
  AlgHom.ext fun f ↦ S₁.symm_apply_apply f

/-- Functorial composition law `b_{Ψ ∘ Φ} = b_Ψ ∘ b_Φ` for `sphericalHeckeTransfer`. -/
theorem sphericalHeckeTransfer_comp
    (S₁ : 𝕋 (⊤ : Submonoid G₁) K₁ R ≃ₐ[R] wInvariantSubalgebra W₁ R Λ₁)
    (S₂ : 𝕋 (⊤ : Submonoid G₂) K₂ R ≃ₐ[R] wInvariantSubalgebra W₂ R Λ₂)
    (S₃ : 𝕋 (⊤ : Submonoid G₃) K₃ R ≃ₐ[R] wInvariantSubalgebra W₃ R Λ₃)
    (Φ : wInvariantSubalgebra W₁ R Λ₁ →ₐ[R] wInvariantSubalgebra W₂ R Λ₂)
    (Ψ : wInvariantSubalgebra W₂ R Λ₂ →ₐ[R] wInvariantSubalgebra W₃ R Λ₃) :
    sphericalHeckeTransfer S₁ S₃ (Ψ.comp Φ) =
      (sphericalHeckeTransfer S₂ S₃ Ψ).comp (sphericalHeckeTransfer S₁ S₂ Φ) := by
  ext f; simp [sphericalHeckeTransfer_apply]
end Transfer
end SatakeParameters

private def intUnitsMulAut : ℤˣ →* MulAut (Multiplicative ℤ) where
  toFun u :=
    { toFun x := Multiplicative.ofAdd ((u : ℤ) * Multiplicative.toAdd x)
      invFun x := Multiplicative.ofAdd ((↑u⁻¹ : ℤ) * Multiplicative.toAdd x)
      left_inv x := Multiplicative.toAdd.injective (by
        simp [← _root_.mul_assoc])
      right_inv x := Multiplicative.toAdd.injective (by
        simp [← _root_.mul_assoc])
      map_mul' x y := Multiplicative.toAdd.injective (by simp [_root_.mul_add]) }
  map_one' := by ext x; exact Multiplicative.toAdd.injective (by simp)
  map_mul' u v := by ext x; exact Multiplicative.toAdd.injective (by simp [_root_.mul_assoc])

/-- Positive and negative `[Nontrivial]` witnesses for `wInvariantSubalgebra` on
`MonoidAlgebra ℚ (Multiplicative ℤ)` under an action of `ℤˣ` by group automorphisms:
exhibits a nonzero `ℤˣ`-invariant element alongside a non-invariant element. -/
theorem exists_wInvariantSubalgebra_intUnits_witness :
    ∃ (_ : MulDistribMulAction ℤˣ (Multiplicative ℤ)),
      (∃ p : MonoidAlgebra ℚ (Multiplicative ℤ),
        p ≠ 0 ∧ p ∈ wInvariantSubalgebra ℤˣ ℚ (Multiplicative ℤ)) ∧
      (∃ q : MonoidAlgebra ℚ (Multiplicative ℤ),
        q ∉ wInvariantSubalgebra ℤˣ ℚ (Multiplicative ℤ)) := by
  let act : MulDistribMulAction ℤˣ (Multiplicative ℤ) :=
    MulDistribMulAction.compHom (Multiplicative ℤ) intUnitsMulAut
  refine ⟨act, ?_⟩
  have h1_ne_inv : (Multiplicative.ofAdd (1 : ℤ))⁻¹ ≠ Multiplicative.ofAdd (1 : ℤ) := fun h ↦ by
    have hadd := congrArg Multiplicative.toAdd h; rw [toAdd_inv, toAdd_ofAdd] at hadd; omega
  refine ⟨⟨MonoidAlgebra.single (Multiplicative.ofAdd 1) 1 +
      MonoidAlgebra.single (Multiplicative.ofAdd (-1)) 1, ?_, ?_⟩,
    ⟨MonoidAlgebra.single (Multiplicative.ofAdd 1) 1, ?_⟩⟩
  · intro h0
    have h1 := congrArg (fun x ↦ x.coeff (Multiplicative.ofAdd 1)) h0
    rw [ofAdd_neg, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
      MonoidAlgebra.coeff_zero, _root_.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h1_ne_inv.symm, _root_.zero_apply, add_zero] at h1
    exact one_ne_zero h1
  · rw [mem_wInvariantSubalgebra_iff]; intro u ν
    rcases Int.units_eq_one_or u with rfl | rfl
    · have hu : (1 : ℤˣ) • ν = ν := one_smul ℤˣ ν; rw [hu]
    · have hsmul : (-1 : ℤˣ) • ν = ν⁻¹ := by
        change Multiplicative.ofAdd ((-1 : ℤ) * Multiplicative.toAdd ν) = ν⁻¹
        rw [neg_one_mul, ofAdd_neg, ofAdd_toAdd]
      rw [hsmul]; simp only [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single,
        _root_.add_apply, Finsupp.single_apply]
      have h1 : (ν⁻¹ = Multiplicative.ofAdd (1 : ℤ)) ↔ (ν = Multiplicative.ofAdd (-1 : ℤ)) := by
        rw [← inv_inj, inv_inv, ← ofAdd_neg]
      have h2 : (ν⁻¹ = Multiplicative.ofAdd (-1 : ℤ)) ↔ (ν = Multiplicative.ofAdd (1 : ℤ)) := by
        rw [← inv_inj, inv_inv, ← ofAdd_neg, neg_neg]
      simp only [h1, h2]; exact add_comm _ _
  · rw [mem_wInvariantSubalgebra_iff]; intro h
    have hneg := h (-1 : ℤˣ) (Multiplicative.ofAdd 1)
    have hsmul : (-1 : ℤˣ) • Multiplicative.ofAdd (1 : ℤ) = (Multiplicative.ofAdd (1 : ℤ))⁻¹ := by
      rw [← ofAdd_neg]; rfl
    rw [hsmul, MonoidAlgebra.coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h1_ne_inv] at hneg
    exact zero_ne_one hneg

/-- The trivial subgroup `⊥` of any group `G` forms a diagonal Hecke triple `(⊤, ⊥, ⊥)`. -/
instance instIsHeckeTripleTopBot {G : Type*} [Group G] :
    IsHeckeTriple (⊤ : Submonoid G) ⊥ ⊥ :=
  IsHeckeTriple.of_diagonal le_top fun g _ ↦ by
    change g ∈ Subgroup.Commensurable.commensurator ⊥
    rw [Subgroup.Commensurable.commensurator_mem_iff]
    have hbot : MulAut.conj g • (⊥ : Subgroup G) = ⊥ := by ext x; simp
    rw [hbot]

/-- Nontrivial Satake isomorphism witness on `G = Multiplicative (ZMod 2)` (`K = ⊥`, `B = ⊤`,
`R = ℚ`, `W = ℤˣ`): exhibits an explicit `ℚ`-algebra isomorphism
`𝕋 (⊤ : Submonoid (Multiplicative (ZMod 2))) ⊥ ℚ ≃ₐ[ℚ] ...` between `[Nontrivial]` carriers. -/
theorem exists_nontrivial_satakeAlgEquiv_witness :
    ∃ (_ : MulDistribMulAction ℤˣ (Multiplicative (ZMod 2))),
      Nontrivial (𝕋 (⊤ : Submonoid (Multiplicative (ZMod 2))) ⊥ ℚ) ∧
      Nonempty (𝕋 (⊤ : Submonoid (Multiplicative (ZMod 2))) ⊥ ℚ ≃ₐ[ℚ]
        wInvariantSubalgebra ℤˣ ℚ (Multiplicative (ZMod 2))) := by
  let G₂ := Multiplicative (ZMod 2)
  let act : MulDistribMulAction ℤˣ G₂ := MulDistribMulAction.compHom G₂ (1 : ℤˣ →* MulAut G₂)
  let hBK : ∀ g : G₂, ∃ b ∈ (⊤ : Subgroup G₂), ∃ x ∈ (⊥ : Subgroup G₂), g = b * x :=
    fun g ↦ ⟨g, Subgroup.mem_top g, 1, Subgroup.one_mem _, (_root_.mul_one g).symm⟩
  let ω : (⊤ : Subgroup G₂) →* G₂ := Subgroup.subtype ⊤
  have hω : (⊥ : Subgroup G₂).subgroupOf ⊤ ≤ ω.ker := fun b hb ↦ by
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_bot] at hb; exact hb
  let δ : G₂ →* ℚˣ := 1
  refine ⟨act, ⟨0, 1, fun h01 ↦ zero_ne_one (α := MonoidAlgebra ℚ G₂)
    (by simpa using congrArg (satakeTransform hBK hω δ) h01)⟩, ?_⟩
  let Λpos : Set G₂ := Set.univ
  let _ : PartialOrder Λpos :=
    PartialOrder.lift (fun x : Λpos ↦ ZMod.val (Multiplicative.toAdd x.val))
    fun x y h ↦ Subtype.ext (Multiplicative.toAdd.injective (ZMod.val_injective 2 h))
  let cosetEquiv : Λpos ≃ HeckeCoset (⊤ : Submonoid G₂) ⊥ ⊥ :=
    { toFun x := HeckeCoset.mk ⊥ ⊥ ⟨x.val, Submonoid.mem_top x.val⟩,
      invFun D := ⟨(D.rep : G₂), trivial⟩,
      left_inv := fun x ↦ Subtype.ext <| by
        have hmem := HeckeCoset.inv_rep_mul_mem (H := (⊥ : Subgroup G₂))
          (⟨x.val, Submonoid.mem_top x.val⟩ : (⊤ : Submonoid G₂))
        rwa [Subgroup.mem_bot, inv_mul_eq_one] at hmem,
      right_inv := HeckeCoset.mk_rep }
  let ofEquiv : (HeckeCoset (⊤ : Submonoid G₂) ⊥ ⊥ →₀ ℚ) ≃ₗ[ℚ] 𝕋 (⊤ : Submonoid G₂) ⊥ ℚ :=
    { HeckeCosetModule.of with
      map_add' := fun _ _ ↦ by ext; simp [HeckeCosetModule.of_apply, add_apply],
      map_smul' := fun _ _ ↦ by ext; simp [HeckeCosetModule.of_apply, smul_apply] }
  let c : Module.Basis Λpos ℚ (𝕋 (⊤ : Submonoid G₂) ⊥ ℚ) :=
    Module.Basis.ofRepr (ofEquiv.symm.trans (Finsupp.domLCongr cosetEquiv.symm))
  have hc_apply : ∀ x : Λpos, satakeTransform hBK hω δ (c x) = MonoidAlgebra.single x.val 1 := by
    intro x
    have hcx : c x = single ℚ (HeckeCoset.mk ⊥ ⊥ ⟨x.val, Submonoid.mem_top x.val⟩) 1 := by
      ext D; classical
      change HeckeCosetModule.of
        ((Finsupp.domLCongr cosetEquiv.symm).symm (Finsupp.single x 1)) D = _
      rw [HeckeCosetModule.of_apply, Finsupp.domLCongr_symm, Finsupp.domLCongr_single,
        Equiv.symm_symm, Finsupp.single_apply, single_apply]
      exact if_congr eq_comm rfl rfl
    rw [hcx, satakeTransform_single, one_smul]
    have huniq : Unique (DoubleCoset.DecompQuotient (⊥ : Subgroup G₂) (⊥ : Subgroup G₂)
        ((⟨x.val, Submonoid.mem_top x.val⟩ : (⊤ : Submonoid G₂)) : G₂)) :=
      { default := QuotientGroup.mk 1, uniq := fun q ↦ Quotient.inductionOn q fun y ↦ by
          have hy : y = 1 := Subtype.ext (Subgroup.mem_bot.mp y.property); subst hy; rfl }
    rw [@Finset.univ_unique _ _ huniq, Finset.sum_singleton]
    set q0 := HeckeCoset.mk (⊥ : Subgroup G₂) ⊥
      ⟨(huniq.default.out : G₂) * ((⟨x.val, Submonoid.mem_top x.val⟩ : (⊤ : Submonoid G₂)) : G₂),
        Submonoid.mem_top _⟩
    have hw : iwasawaWeight hBK ω q0 = x.val := by
      have hout : (huniq.default.out : G₂) = 1 := Subgroup.mem_bot.mp huniq.default.out.property
      exact iwasawaWeight_mk_of_eq_mul hBK hω (Subgroup.mem_top x.val) (Subgroup.one_mem _) <| by
        change (huniq.default.out : G₂) * x.val =
          x.val * 1; rw [hout, _root_.one_mul, _root_.mul_one]
    exact (congrArg₂ MonoidAlgebra.single hw (congrArg (fun ν ↦ (δ ν : ℚ)) hw)).trans rfl
  refine ⟨satakeAlgEquiv hBK hω δ
    (fun _ ↦ by rw [mem_wInvariantSubalgebra_iff]; intro _ _; rfl) c
    (fun ν ↦ ⟨⟨ν, trivial⟩, ⟨1, rfl⟩, fun _ ⟨_, hw⟩ ↦ Subtype.ext hw⟩)
    (fun _ ↦ Set.toFinite _)
    (fun lam ↦ by
      rw [hc_apply lam, MonoidAlgebra.coeff_single, Finsupp.single_eq_same]; exact isUnit_one)
    (fun lam μ hne ↦ by
      rw [hc_apply lam, MonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
      exact if h : μ.val = lam.val then le_of_eq (Subtype.ext h)
        else absurd (ite_eq_right h) hne)⟩
end HeckeCosetModule
