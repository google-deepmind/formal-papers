module

public import PaperLib.Algebra.Jordan.CocycleRadical
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel

/-!
# Bilinear Transport, Central-Component Criteria, and Orbit Equivalence of Jordan Extensions

Reusable theory of Jordan structures and linear transport on `LinearMap.BilinAlg`,
quotient-annihilator central extension realizations, and cohomological criteria for central
components and isomorphism of central extensions of commutative Jordan algebras:

1. **Jordan structures and linear transport on `LinearMap.BilinAlg`**: commutative Jordan ring
   constructors (`CommJordan.bilinAlgCommRingOfSymm`, `CommJordan.bilinAlgIsCommJordanOf`) and
   linear-equivalence transport (`CommJordan.transportMul`, `CommJordan.transportAlgEquiv`).
2. **Coordinate central-extension realization**
   (`CommJordan.CentralExt.exists_equiv_fin_quotient_annihilator`): every Jordan `K`-algebra `J`
   with `s`-dimensional annihilator is isomorphic to `CentralExt θ` for some
   `θ : cocycleSubmodule K (J ⧸ annihilatorIdeal K J) (Fin s → K)` with `Z(J ⧸ Z(J)) ∩ θ^⊥ = ⊥`.
3. **Central-component criterion**
   (`CommJordan.CentralExt.hasCentralComponent_iff_not_linearIndependent`): when `Z(J) ∩ θ^⊥ = ⊥`,
   `CentralExt θ` has a nonzero central component iff the coordinate classes `[θᵢ] ∈ H²(J, K)`
   are linearly dependent.
4. **Isomorphism criterion** (`CommJordan.CentralExt.equiv_iff_exists_aut_map_coordSpan`): two
   central-component-free central extensions `CentralExt θ` and `CentralExt θ'` are isomorphic iff
   their coordinate spans `coordSpan θ` and `coordSpan θ'` lie in the same `Aut(J)`-orbit in
   `H²(J, K)`.

## Main declarations

- `CommJordan.bilinAlgCommRingOfSymm`, `CommJordan.bilinAlgIsCommJordanOf`,
  `CommJordan.transportMul`, `CommJordan.transportAlgEquiv`
- `CommJordan.CentralExt.exists_equiv_fin_quotient_annihilator`
- `CommJordan.CentralExt.hasCentralComponent_iff_not_linearIndependent`
- `CommJordan.CentralExt.equiv_iff_exists_aut_map_coordSpan`

## References

* A. S. Hegazi, H. Abdelwahab, *Construction of Nilpotent Jordan Algebras Over any Arbitrary
  Fields*, arXiv:1301.6349 (2013) (source licensed under CC-PDDC).
-/

@[expose] public section

open scoped NonUnitalAlgEquiv

namespace CommJordan

open LinearMap (BilinAlg)

/-! ### 1. Bilinear Jordan Structures and Linear-Equivalence Transport -/

section BilinAlgSection

section Instances

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {μ : V →ₗ[R] V →ₗ[R] V}

/-- Commutative non-unital non-associative ring structure on `LinearMap.BilinAlg μ` from
symmetry of `μ`. -/
@[instance_reducible]
def bilinAlgCommRingOfSymm (hsymm : ∀ x y : V, μ x y = μ y x) :
    NonUnitalNonAssocCommRing (BilinAlg μ) where
  __ := LinearMap.BilinAlg.instNonUnitalNonAssocRing
  mul_comm x y := BilinAlg.ext (hsymm x.val y.val)

/-- `IsCommJordan` structure on `LinearMap.BilinAlg μ` from symmetry and the Jordan identity on
`μ`. -/
theorem bilinAlgIsCommJordanOf (hsymm : ∀ x y : V, μ x y = μ y x)
    (hjord : ∀ x y : V, μ (μ x x) (μ x y) = μ x (μ (μ x x) y)) :
    @IsCommJordan (BilinAlg μ) (bilinAlgCommRingOfSymm hsymm).toCommMagma :=
  let _inst : CommMagma (BilinAlg μ) := (bilinAlgCommRingOfSymm hsymm).toCommMagma
  { lmul_comm_rmul_rmul := fun x y ↦ by
      refine BilinAlg.ext ?_
      change μ (μ x.val y.val) (μ x.val x.val) = μ x.val (μ y.val (μ x.val x.val))
      rw [hsymm (μ x.val y.val) (μ x.val x.val), hsymm y.val (μ x.val x.val)]
      exact hjord x.val y.val }

end Instances

section Transport

variable {R J V : Type*} [CommRing R] [NonUnitalNonAssocCommRing J] [Module R J]
  [IsScalarTower R J J] [SMulCommClass R J J] [AddCommGroup V] [Module R V]

/-- Bilinear multiplication transported from `J` to `V` along `e : J ≃ₗ[R] V`. -/
def transportMul (e : J ≃ₗ[R] V) : V →ₗ[R] V →ₗ[R] V :=
  LinearMap.mk₂ R (fun x y ↦ e (e.symm x * e.symm y))
    (fun x₁ x₂ y ↦ by rw [map_add, add_mul, map_add])
    (fun r x y ↦ by rw [map_smul, smul_mul_assoc, map_smul])
    (fun x y₁ y₂ ↦ by rw [map_add, mul_add, map_add])
    (fun r x y ↦ by rw [map_smul, mul_smul_comm, map_smul])

@[simp, grind =]
theorem transportMul_apply (e : J ≃ₗ[R] V) (x y : V) :
    transportMul e x y = e (e.symm x * e.symm y) :=
  rfl

theorem transportMul_symm (e : J ≃ₗ[R] V) (x y : V) :
    transportMul e x y = transportMul e y x := by
  simp only [transportMul_apply, mul_comm]

theorem transportMul_jordan [IsCommJordan J] (e : J ≃ₗ[R] V) (x y : V) :
    transportMul e (transportMul e x x) (transportMul e x y) =
      transportMul e x (transportMul e (transportMul e x x) y) := by
  simp only [transportMul_apply, e.symm_apply_apply]
  rw [mul_comm (e.symm x * e.symm x) (e.symm x * e.symm y),
    IsCommJordan.lmul_comm_rmul_rmul (e.symm x) (e.symm y), mul_comm (e.symm y)]

/-- Non-unital `R`-algebra equivalence `J ≃ₙₐ[R] LinearMap.BilinAlg (transportMul e)`. -/
def transportAlgEquiv (e : J ≃ₗ[R] V) : J ≃ₙₐ[R] BilinAlg (transportMul e) where
  toFun x := ⟨e x⟩
  invFun v := e.symm v.val
  left_inv x := e.symm_apply_apply x
  right_inv v := BilinAlg.ext (e.apply_symm_apply v.val)
  map_mul' x y := BilinAlg.ext (by simp)
  map_add' x y := BilinAlg.ext (map_add e x y)
  map_smul' r x := BilinAlg.ext (map_smul e r x)

end Transport

end BilinAlgSection

/-! ### 2. Coordinate Realization, Splitness Criterion, and Orbit Criterion -/

namespace CentralExt

section Realization

/-- Every commutative Jordan `K`-algebra `J` with `s`-dimensional annihilator is isomorphic to
`CentralExt θ` for some `θ : cocycleSubmodule K (J ⧸ annihilatorIdeal K J) (Fin s → K)`
satisfying `Z(J ⧸ Z(J)) ⊓ θ^⊥ = ⊥`. -/
theorem exists_equiv_fin_quotient_annihilator {K J : Type*} [Field K]
    [NonUnitalNonAssocCommRing J] [Module K J] [IsScalarTower K J J] [SMulCommClass K J J]
    [IsCommJordan J] [FiniteDimensional K (NonAssocAlgebra.annihilator K J)] {s : ℕ}
    (hs : Module.finrank K (NonAssocAlgebra.annihilator K J) = s) :
    ∃ θ : cocycleSubmodule K (J ⧸ annihilatorIdeal K J) (Fin s → K),
      NonAssocAlgebra.annihilator K (J ⧸ annihilatorIdeal K J) ⊓
        cocycleRadical (θ : _ →ₗ[K] _ →ₗ[K] (Fin s → K)) = ⊥ ∧
        Nonempty (CentralExt θ ≃ₙₐ[K] J) := by
  let I := annihilatorIdeal K J
  have hExt : IsCentralExtension I.subtype I.mkQ := isCentralExtension_ideal_quotient K I le_rfl
  obtain ⟨sec, hsec⟩ :=
    (NonAssocAlgebra.Ideal.homToLinearMap I.mkQ).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr I.mkQ_surjective)
  have hsec' : ∀ m : J ⧸ I, I.mkQ (sec m) = m := fun m ↦ LinearMap.congr_fun hsec m
  let θ₀ := sectionCocycle hExt sec hsec'
  let Φ₀ : J ≃ₙₐ[K] CentralExt θ₀ := centralExtEquivOfSection hExt sec hsec'
  have hθ₀ : NonAssocAlgebra.annihilator K (J ⧸ I) ⊓
      cocycleRadical (θ₀ : _ →ₗ[K] _ →ₗ[K] I) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    have hxann : (⟨x, 0⟩ : CentralExt θ₀) ∈ NonAssocAlgebra.annihilator K (CentralExt θ₀) :=
      CentralExt.mem_annihilator_iff.mpr (Submodule.mem_inf.mp hx)
    have hpre : Φ₀.symm ⟨x, 0⟩ ∈ NonAssocAlgebra.annihilator K J := by
      have hm := NonAssocAlgebra.annihilator_map Φ₀.symm
      rw [← hm]
      exact ⟨⟨x, 0⟩, hxann, rfl⟩
    have hsymm : Φ₀.symm ⟨x, 0⟩ = sec x := by
      rw [centralExtEquivOfSection_symm_apply]
      change sec x + (0 : J) = sec x
      exact add_zero (sec x)
    rw [hsymm] at hpre
    have hmemI : sec x ∈ I := (mem_annihilatorIdeal_iff K).mpr hpre
    have hq : I.mkQ (sec x) = 0 := NonAssocAlgebra.Ideal.mkQ_eq_zero_iff.mpr hmemI
    rw [hsec'] at hq
    exact (Submodule.mem_bot K).mpr hq
  let _instFinI : FiniteDimensional K I :=
    inferInstanceAs (FiniteDimensional K (NonAssocAlgebra.annihilator K J))
  let ψ : I ≃ₗ[K] (Fin s → K) :=
    ((Module.finBasis K I).reindex (finCongr hs)).equivFun
  let θ : cocycleSubmodule K (J ⧸ I) (Fin s → K) :=
    postcompCocycle (ψ : I →ₗ[K] (Fin s → K)) θ₀
  have hθ : NonAssocAlgebra.annihilator K (J ⧸ I) ⊓
      cocycleRadical (θ : _ →ₗ[K] _ →ₗ[K] (Fin s → K)) = ⊥ := by
    rw [← hθ₀]
    ext x
    simp only [Submodule.mem_inf, mem_cocycleRadical_iff, θ, postcompCocycle_coe,
      postcompBilin_apply, LinearEquiv.coe_toLinearMap]
    exact ⟨fun ⟨ha, hc⟩ ↦ ⟨ha, fun y ↦ ψ.injective (by simpa using hc y)⟩,
      fun ⟨ha, hc⟩ ↦ ⟨ha, fun y ↦ by simp [hc y]⟩⟩
  exact ⟨θ, hθ, ⟨(CentralExt.postcompEquiv ψ θ₀).trans Φ₀.symm⟩⟩

end Realization

section SplitnessCriterion

variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]

private lemma cocycle_finset_sum_apply {R A : Type*} [CommRing R] [NonUnitalNonAssocCommRing A]
    [Module R A] {ι : Type*} (t : Finset ι) (f : ι → cocycleSubmodule R A R) (x y : A) :
    ((∑ i ∈ t, f i : cocycleSubmodule R A R) : A →ₗ[R] A →ₗ[R] R) x y =
      ∑ i ∈ t, (f i : A →ₗ[R] A →ₗ[R] R) x y := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add, LinearMap.add_apply,
      LinearMap.add_apply, ih]

private lemma linearProj_of_notMem {V : Type*} [AddCommGroup V] [Module K V]
    (S : Submodule K V) {z : V} (hz : z ∉ S) :
    ∃ ξ : V →ₗ[K] K, ξ z = 1 ∧ ∀ x ∈ S, ξ x = 0 := by
  have hqz : S.mkQ z ≠ 0 := fun h0 ↦ hz ((Submodule.Quotient.mk_eq_zero S).mp h0)
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span K {S.mkQ z})
  let e : Submodule.span K {S.mkQ z} ≃ₗ[K] K :=
    (LinearEquiv.toSpanNonzeroSingleton K (V ⧸ S) (S.mkQ z) hqz).symm
  let ξ : V →ₗ[K] K :=
    ((e : _ →ₗ[K] K).comp (Submodule.projectionOnto (Submodule.span K {S.mkQ z}) Q hQ)).comp
      S.mkQ
  refine ⟨ξ, ?_, fun x hx ↦ ?_⟩
  · have h1 : Submodule.projectionOnto (Submodule.span K {S.mkQ z}) Q hQ (S.mkQ z) =
        ⟨S.mkQ z, Submodule.mem_span_singleton_self (S.mkQ z)⟩ :=
      Submodule.projectionOnto_apply_left hQ
        ⟨S.mkQ z, Submodule.mem_span_singleton_self (S.mkQ z)⟩
    change e (Submodule.projectionOnto (Submodule.span K {S.mkQ z}) Q hQ (S.mkQ z)) = 1
    rw [h1]
    exact (LinearEquiv.symm_apply_eq _).mpr
      (LinearEquiv.toSpanNonzeroSingleton_one K (V ⧸ S) (S.mkQ z) hqz).symm
  · change e (Submodule.projectionOnto (Submodule.span K {S.mkQ z}) Q hQ (S.mkQ x)) = 0
    have hqx : S.mkQ x = 0 := (S.mkQ_apply x).trans ((Submodule.Quotient.mk_eq_zero S).mpr hx)
    rw [hqx, map_zero, map_zero]

/-- Central-component criterion for `CentralExt θ` (`θ : cocycleSubmodule K J (Fin s → K)`):
when `Z(J) ∩ θ^⊥ = ⊥`, `CentralExt θ` admits a nonzero central component if and only if
the coordinate cohomology classes `fun i ↦ H2.mk K J K (coordCocycle θ i)` are linearly
dependent. -/
theorem hasCentralComponent_iff_not_linearIndependent {s : ℕ}
    (θ : cocycleSubmodule K J (Fin s → K))
    (hθ : NonAssocAlgebra.annihilator K J ⊓
      cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) = ⊥) :
    HasCentralComponent K (CentralExt θ) ↔
      ¬ LinearIndependent K (fun i : Fin s ↦ H2.mk K J K (coordCocycle θ i)) := by
  rw [hasCentralComponent_iff_not_annihilator_le_squareSubmodule]
  let S := NonAssocAlgebra.squareSubmodule K (CentralExt θ)
  constructor
  · intro hnot
    obtain ⟨z, hzann, hzS⟩ := not_le_iff_exists_mem_notMem.mp hnot
    have hzbase : z.base = 0 := by
      have hker : z ∈ (NonAssocAlgebra.Ideal.ker (proj θ)).toSubmodule := by
        rwa [← (CentralExt.annihilator_eq_ker_proj_iff θ).mpr hθ]
      exact NonAssocAlgebra.Ideal.mem_ker.mp (NonAssocAlgebra.Ideal.mem_toSubmodule.mp hker)
    obtain ⟨ξ, hξz, hξS⟩ := linearProj_of_notMem S hzS
    let ξ₀ : (Fin s → K) →ₗ[K] K :=
      { toFun := fun v ↦ ξ ⟨0, v⟩
        map_add' := fun u v ↦ by
          have h0 : (⟨0, u + v⟩ : CentralExt θ) = ⟨0, u⟩ + ⟨0, v⟩ :=
            CentralExt.ext (add_zero 0).symm rfl
          rw [h0, map_add]
        map_smul' := fun r v ↦ by
          have h0 : (⟨0, r • v⟩ : CentralExt θ) = r • (⟨0, v⟩ : CentralExt θ) :=
            CentralExt.ext (smul_zero r).symm rfl
          rw [h0, map_smul]; rfl }
    let c : Fin s → K := fun i ↦ ξ₀ (Pi.single i 1)
    let μ : J →ₗ[K] K :=
      { toFun := fun x ↦ -ξ ⟨x, 0⟩
        map_add' := fun x y ↦ by
          have h0 : (⟨x + y, 0⟩ : CentralExt θ) = ⟨x, 0⟩ + ⟨y, 0⟩ :=
            CentralExt.ext rfl (add_zero 0).symm
          rw [h0, map_add, neg_add]
        map_smul' := fun r x ↦ by
          have h0 : (⟨r • x, 0⟩ : CentralExt θ) = r • (⟨x, 0⟩ : CentralExt θ) :=
            CentralExt.ext rfl (smul_zero r).symm
          rw [h0, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_neg] }
    have hc_ne : c ≠ 0 := by
      intro hc0
      have hzvec : z.center = ∑ i : Fin s, z.center i • Pi.single i (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have h1 : ξ z = 0 := by
        have hzeq : z = ⟨0, z.center⟩ := CentralExt.ext hzbase rfl
        rw [hzeq]
        change ξ₀ z.center = 0
        rw [hzvec, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, show ξ₀ (Pi.single i 1) = c i from rfl, hc0, Pi.zero_apply,
          mul_zero]
      rw [hξz] at h1
      exact one_ne_zero h1
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hc_ne
    have hcob : coboundaryBilin μ =
        ((∑ i : Fin s, c i • coordCocycle θ i : cocycleSubmodule K J K) :
          J →ₗ[K] J →ₗ[K] K) := by
      refine LinearMap.ext₂ fun x y ↦ ?_
      have hmulS : (⟨x * y, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ : CentralExt θ) ∈ S :=
        NonAssocAlgebra.mul_mem_squareSubmodule (⟨x, 0⟩ : CentralExt θ) (⟨y, 0⟩ : CentralExt θ)
      have hξ0 := hξS _ hmulS
      have hsplit : (⟨x * y, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ : CentralExt θ) =
          (⟨x * y, 0⟩ : CentralExt θ) +
            (⟨0, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ : CentralExt θ) :=
        CentralExt.ext (add_zero _).symm (zero_add _).symm
      rw [hsplit, map_add] at hξ0
      have hvec : (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y =
          ∑ i : Fin s, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y i • Pi.single i (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hθsum : ξ₀ ((θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y) =
          ∑ i : Fin s, c i * (coordCocycle θ i : J →ₗ[K] J →ₗ[K] K) x y := by
        rw [hvec, map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      have hμ : μ (x * y) = -ξ ⟨x * y, 0⟩ := rfl
      rw [coboundaryBilin_apply, hμ, cocycle_finset_sum_apply]
      have heq : -ξ ⟨x * y, 0⟩ = ξ₀ ((θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y) :=
        neg_eq_iff_add_eq_zero.mpr hξ0
      rw [heq, hθsum]
      refine Finset.sum_congr rfl fun i _ ↦ rfl
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨c, ?_, i₀, hi₀⟩
    simp_rw [← map_smul, ← map_sum]
    exact H2.mk_eq_zero_iff.mpr (mem_coboundarySubmodule_iff.mpr ⟨μ, hcob.symm⟩)
  · intro hdep hle
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨c, hsum, i₀, hi₀⟩ := hdep
    have hsum' : H2.mk K J K (∑ i : Fin s, c i • coordCocycle θ i) = 0 := by
      simpa [map_sum, map_smul] using hsum
    obtain ⟨μ, hμ⟩ := mem_coboundarySubmodule_iff.mp (H2.mk_eq_zero_iff.mp hsum')
    let ξ : CentralExt θ →ₗ[K] K :=
      { toFun := fun p ↦ (∑ i : Fin s, c i * p.center i) - μ p.base
        map_add' := fun p q ↦ by
          simp only [CentralExt.add_center, Pi.add_apply, CentralExt.add_base, map_add, mul_add,
            Finset.sum_add_distrib]
          ring
        map_smul' := fun r p ↦ by
          simp only [CentralExt.smul_center, Pi.smul_apply, smul_eq_mul, CentralExt.smul_base,
            map_smul, RingHom.id_apply, mul_left_comm, ← Finset.mul_sum]
          ring }
    have hS_ker : S ≤ LinearMap.ker ξ := by
      dsimp only [S]
      rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro p _ q _
      rw [LinearMap.mem_ker]
      have hmul := LinearMap.congr_fun (LinearMap.congr_fun hμ p.base) q.base
      rw [cocycle_finset_sum_apply, coboundaryBilin_apply] at hmul
      change (∑ i : Fin s, c i * (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) p.base q.base i) -
        μ (p.base * q.base) = 0
      rw [sub_eq_zero, ← hmul]
      refine Finset.sum_congr rfl fun i _ ↦ rfl
    have hzann : (⟨0, Pi.single i₀ (1 : K)⟩ : CentralExt θ) ∈
        NonAssocAlgebra.annihilator K (CentralExt θ) :=
      CentralExt.mem_annihilator_iff.mpr ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩
    have hzS : (⟨0, Pi.single i₀ (1 : K)⟩ : CentralExt θ) ∈ S := hle hzann
    have hξ0 : ξ ⟨0, Pi.single i₀ (1 : K)⟩ = 0 := hS_ker hzS
    have hval : ξ ⟨0, Pi.single i₀ (1 : K)⟩ = c i₀ := by
      change (∑ i : Fin s, c i * (Pi.single i₀ (1 : K) : Fin s → K) i) - μ 0 = c i₀
      simp [Pi.single_apply]
    rw [hval] at hξ0
    exact hi₀ hξ0

end SplitnessCriterion

section IsoCriterion

variable {K J : Type*} [Field K] [NonUnitalNonAssocCommRing J] [Module K J]
  [IsScalarTower K J J] [SMulCommClass K J J] [IsCommJordan J]

private lemma coordSpan_map_actH2_le_of_rel {s : ℕ}
    (θ θ' : cocycleSubmodule K J (Fin s → K))
    (φ : J ≃ₙₐ[K] J) (ψ : (Fin s → K) ≃ₗ[K] (Fin s → K))
    (μ : J →ₗ[K] (Fin s → K))
    (hrel : ∀ x y : J,
      (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) (φ x) (φ y) =
        ψ ((θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y) + μ (x * y)) :
    (coordSpan θ').map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K) ≤ coordSpan θ := by
  rw [coordSpan_def, Submodule.map_span, Submodule.span_le]
  rintro c ⟨d, ⟨i, rfl⟩, rfl⟩
  let M : Fin s → K := fun j ↦ ψ (Pi.single j 1) i
  have hψ_coord : ∀ v : Fin s → K, ψ v i = ∑ j : Fin s, M j * v j := fun v ↦ by
    have hv : v = ∑ j : Fin s, v j • Pi.single j (1 : K) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, M, mul_comm]
  let μᵢ : J →ₗ[K] K := (LinearMap.proj i).comp μ
  have hcob : coboundaryBilin μᵢ =
      actBilin (V := K) φ (coordCocycle θ' i : J →ₗ[K] J →ₗ[K] K) -
        ((∑ j : Fin s, M j • coordCocycle θ j : cocycleSubmodule K J K) :
          J →ₗ[K] J →ₗ[K] K) := by
    refine LinearMap.ext₂ fun x y ↦ ?_
    change μ (x * y) i =
      (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) (φ x) (φ y) i -
        ((∑ j : Fin s, M j • coordCocycle θ j : cocycleSubmodule K J K) :
          J →ₗ[K] J →ₗ[K] K) x y
    rw [hrel, Pi.add_apply, hψ_coord, cocycle_finset_sum_apply]
    simp [smul_eq_mul]
  have hcob' : (actCocycle (V := K) φ (coordCocycle θ' i) : J →ₗ[K] J →ₗ[K] K) =
      ((∑ j : Fin s, M j • coordCocycle θ j : cocycleSubmodule K J K) :
        J →ₗ[K] J →ₗ[K] K) + coboundaryBilin μᵢ := by
    rw [actCocycle_apply_coe, hcob]
    abel
  have heq : actH2 (V := K) φ (H2.mk K J K (coordCocycle θ' i)) =
      ∑ j : Fin s, M j • H2.mk K J K (coordCocycle θ j) := by
    rw [actH2_mk]
    simp_rw [← map_smul, ← map_sum]
    exact H2.mk_eq_mk_iff.mpr ⟨μᵢ, hcob'⟩
  change actH2 (V := K) φ (H2.mk K J K (coordCocycle θ' i)) ∈ coordSpan θ
  rw [heq]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Isomorphism criterion for central extensions without central components: when
`Z(J) ∩ θ^⊥ = Z(J) ∩ θ'^⊥ = ⊥` and neither `CentralExt θ` nor `CentralExt θ'` has a nonzero
central component, `CentralExt θ ≃ₙₐ[K] CentralExt θ'` if and only if `coordSpan θ` and
`coordSpan θ'` lie in the same `Aut(J)`-orbit inside `H²(J, K)`. -/
theorem equiv_iff_exists_aut_map_coordSpan {s : ℕ}
    (θ θ' : cocycleSubmodule K J (Fin s → K))
    (hθ : NonAssocAlgebra.annihilator K J ⊓
      cocycleRadical (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) = ⊥)
    (hθ' : NonAssocAlgebra.annihilator K J ⊓
      cocycleRadical (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) = ⊥)
    (hns : ¬ HasCentralComponent K (CentralExt θ))
    (hns' : ¬ HasCentralComponent K (CentralExt θ')) :
    Nonempty (CentralExt θ ≃ₙₐ[K] CentralExt θ') ↔
      ∃ φ : J ≃ₙₐ[K] J,
        (coordSpan θ).map (actH2 (V := K) φ : H2 K J K →ₗ[K] H2 K J K) = coordSpan θ' := by
  have hann1 : NonAssocAlgebra.annihilator K (CentralExt θ) =
      (NonAssocAlgebra.Ideal.ker (proj θ)).toSubmodule :=
    (CentralExt.annihilator_eq_ker_proj_iff θ).mpr hθ
  have hann2 : NonAssocAlgebra.annihilator K (CentralExt θ') =
      (NonAssocAlgebra.Ideal.ker (proj θ')).toSubmodule :=
    (CentralExt.annihilator_eq_ker_proj_iff θ').mpr hθ'
  refine ⟨fun ⟨Φ⟩ ↦ ?_, fun ⟨φ, hmap⟩ ↦ ?_⟩
  · have hbase0 : ∀ v : Fin s → K, (Φ ⟨0, v⟩).base = 0 := fun v ↦ by
      have hm : Φ ⟨0, v⟩ ∈ NonAssocAlgebra.annihilator K (CentralExt θ') := by
        rw [← NonAssocAlgebra.annihilator_map Φ]
        exact ⟨⟨0, v⟩,
          CentralExt.mem_annihilator_iff.mpr ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, rfl⟩
      rw [hann2, NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker,
        proj_apply] at hm
      exact hm
    have hbase0_symm : ∀ v : Fin s → K, (Φ.symm ⟨0, v⟩).base = 0 := fun v ↦ by
      have hm : Φ.symm ⟨0, v⟩ ∈ NonAssocAlgebra.annihilator K (CentralExt θ) := by
        rw [← NonAssocAlgebra.annihilator_map Φ.symm]
        exact ⟨⟨0, v⟩,
          CentralExt.mem_annihilator_iff.mpr ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩, rfl⟩
      rw [hann1, NonAssocAlgebra.Ideal.mem_toSubmodule, NonAssocAlgebra.Ideal.mem_ker,
        proj_apply] at hm
      exact hm
    let ψ : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
      { toFun := fun v ↦ (Φ ⟨0, v⟩).center
        invFun := fun v ↦ (Φ.symm ⟨0, v⟩).center
        left_inv := fun v ↦ by
          have h0 : (⟨0, (Φ ⟨0, v⟩).center⟩ : CentralExt θ') = Φ ⟨0, v⟩ :=
            CentralExt.ext (hbase0 v).symm rfl
          change (Φ.symm ⟨0, (Φ ⟨0, v⟩).center⟩).center = v
          rw [h0, Φ.symm_apply_apply]
        right_inv := fun v ↦ by
          have h0 : (⟨0, (Φ.symm ⟨0, v⟩).center⟩ : CentralExt θ) = Φ.symm ⟨0, v⟩ :=
            CentralExt.ext (hbase0_symm v).symm rfl
          change (Φ ⟨0, (Φ.symm ⟨0, v⟩).center⟩).center = v
          rw [h0, Φ.apply_symm_apply]
        map_add' := fun u v ↦ by
          have h0 : (⟨0, u + v⟩ : CentralExt θ) = ⟨0, u⟩ + ⟨0, v⟩ :=
            CentralExt.ext (add_zero 0).symm rfl
          rw [h0, map_add, CentralExt.add_center]
        map_smul' := fun r v ↦ by
          have h0 : (⟨0, r • v⟩ : CentralExt θ) = r • (⟨0, v⟩ : CentralExt θ) :=
            CentralExt.ext (smul_zero r).symm rfl
          rw [h0, map_smul, CentralExt.smul_center]; rfl }
    have hΦ_mk0 : ∀ v : Fin s → K, Φ ⟨0, v⟩ = ⟨0, ψ v⟩ := fun v ↦ CentralExt.ext (hbase0 v) rfl
    have hΦ_symm_mk0 : ∀ v : Fin s → K, Φ.symm ⟨0, v⟩ = ⟨0, ψ.symm v⟩ := fun v ↦
      CentralExt.ext (hbase0_symm v) rfl
    let φ₀ : J ≃ₙₐ[K] J :=
      { toFun := fun x ↦ (Φ ⟨x, 0⟩).base
        invFun := fun x ↦ (Φ.symm ⟨x, 0⟩).base
        left_inv := fun x ↦ by
          have h1 : Φ ⟨x, 0⟩ = ⟨(Φ ⟨x, 0⟩).base, 0⟩ + ⟨0, (Φ ⟨x, 0⟩).center⟩ :=
            CentralExt.ext (add_zero _).symm (zero_add _).symm
          have h2 := congrArg Φ.symm h1
          rw [Φ.symm_apply_apply, map_add, hΦ_symm_mk0] at h2
          simpa using (congrArg CentralExt.base h2).symm
        right_inv := fun x ↦ by
          have h1 : Φ.symm ⟨x, 0⟩ = ⟨(Φ.symm ⟨x, 0⟩).base, 0⟩ + ⟨0, (Φ.symm ⟨x, 0⟩).center⟩ :=
            CentralExt.ext (add_zero _).symm (zero_add _).symm
          have h2 := congrArg Φ h1
          rw [Φ.apply_symm_apply, map_add, hΦ_mk0] at h2
          simpa using (congrArg CentralExt.base h2).symm
        map_add' := fun x y ↦ by
          have h0 : (⟨x + y, 0⟩ : CentralExt θ) = ⟨x, 0⟩ + ⟨y, 0⟩ :=
            CentralExt.ext rfl (add_zero 0).symm
          rw [h0, map_add, CentralExt.add_base]
        map_smul' := fun r x ↦ by
          have h0 : (⟨r • x, 0⟩ : CentralExt θ) = r • (⟨x, 0⟩ : CentralExt θ) :=
            CentralExt.ext rfl (smul_zero r).symm
          rw [h0, map_smul, CentralExt.smul_base]
        map_mul' := fun x y ↦ by
          have h0 : (⟨x * y, 0⟩ : CentralExt θ) =
              (⟨x, 0⟩ : CentralExt θ) * ⟨y, 0⟩ -
                ⟨0, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ :=
            CentralExt.ext (sub_zero _).symm (sub_self _).symm
          rw [h0, map_sub, map_mul, hΦ_mk0, CentralExt.sub_base, CentralExt.mul_base, sub_zero] }
    let μtilde : J →ₗ[K] (Fin s → K) :=
      { toFun := fun x ↦ (Φ ⟨x, 0⟩).center
        map_add' := fun x y ↦ by
          have h0 : (⟨x + y, 0⟩ : CentralExt θ) = ⟨x, 0⟩ + ⟨y, 0⟩ :=
            CentralExt.ext rfl (add_zero 0).symm
          rw [h0, map_add, CentralExt.add_center]
        map_smul' := fun r x ↦ by
          have h0 : (⟨r • x, 0⟩ : CentralExt θ) = r • (⟨x, 0⟩ : CentralExt θ) :=
            CentralExt.ext rfl (smul_zero r).symm
          rw [h0, map_smul, CentralExt.smul_center]; rfl }
    let μtilde' : J →ₗ[K] (Fin s → K) :=
      { toFun := fun x ↦ (Φ.symm ⟨x, 0⟩).center
        map_add' := fun x y ↦ by
          have h0 : (⟨x + y, 0⟩ : CentralExt θ') = ⟨x, 0⟩ + ⟨y, 0⟩ :=
            CentralExt.ext rfl (add_zero 0).symm
          rw [h0, map_add, CentralExt.add_center]
        map_smul' := fun r x ↦ by
          have h0 : (⟨r • x, 0⟩ : CentralExt θ') = r • (⟨x, 0⟩ : CentralExt θ') :=
            CentralExt.ext rfl (smul_zero r).symm
          rw [h0, map_smul, CentralExt.smul_center]; rfl }
    have hrel : ∀ x y : J,
        (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) (φ₀ x) (φ₀ y) =
          ψ ((θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y) + μtilde (x * y) := fun x y ↦ by
      have hprod := congrArg CentralExt.center (Φ.map_mul ⟨x, 0⟩ ⟨y, 0⟩)
      have hdecomp : (⟨x * y, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ : CentralExt θ) =
          ⟨x * y, 0⟩ + ⟨0, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ :=
        CentralExt.ext (add_zero _).symm (zero_add _).symm
      change (Φ ⟨x * y, (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩).center =
        (Φ ⟨x, 0⟩ * Φ ⟨y, 0⟩).center at hprod
      rw [hdecomp, map_add, CentralExt.add_center, hΦ_mk0, CentralExt.mul_center] at hprod
      exact hprod.symm.trans (add_comm _ _)
    have hrel' : ∀ x y : J,
        (θ : J →ₗ[K] J →ₗ[K] (Fin s → K)) (φ₀.symm x) (φ₀.symm y) =
          ψ.symm ((θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y) + μtilde' (x * y) := fun x y ↦ by
      have hprod := congrArg CentralExt.center (Φ.symm.map_mul ⟨x, 0⟩ ⟨y, 0⟩)
      have hdecomp : (⟨x * y, (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ : CentralExt θ') =
          ⟨x * y, 0⟩ + ⟨0, (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩ :=
        CentralExt.ext (add_zero _).symm (zero_add _).symm
      change (Φ.symm ⟨x * y, (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) x y⟩).center =
        (Φ.symm ⟨x, 0⟩ * Φ.symm ⟨y, 0⟩).center at hprod
      rw [hdecomp, map_add, CentralExt.add_center, hΦ_symm_mk0, CentralExt.mul_center] at hprod
      exact hprod.symm.trans (add_comm _ _)
    have hle1 := coordSpan_map_actH2_le_of_rel θ θ' φ₀ ψ μtilde hrel
    have hle2 := coordSpan_map_actH2_le_of_rel θ' θ φ₀.symm ψ.symm μtilde' hrel'
    refine ⟨φ₀.symm, le_antisymm hle2 fun c hc ↦ ?_⟩
    have hc' : actH2 (V := K) φ₀ c ∈ coordSpan θ := hle1 (Submodule.mem_map_of_mem hc)
    have hcomp : actH2 (V := K) φ₀.symm (actH2 (V := K) φ₀ c) = c := by
      rw [← actH2_symm]
      exact (actH2 (V := K) φ₀).symm_apply_apply c
    rw [← hcomp]
    exact Submodule.mem_map_of_mem hc'
  · have hli : LinearIndependent K (fun i : Fin s ↦ H2.mk K J K (coordCocycle θ i)) := by
      by_contra hdep
      exact hns ((hasCentralComponent_iff_not_linearIndependent θ hθ).mpr hdep)
    have hli' : LinearIndependent K (fun i : Fin s ↦ H2.mk K J K (coordCocycle θ' i)) := by
      by_contra hdep
      exact hns' ((hasCentralComponent_iff_not_linearIndependent θ' hθ').mpr hdep)
    let b : Module.Basis (Fin s) K (coordSpan θ) := Module.Basis.span hli
    let b' : Module.Basis (Fin s) K (coordSpan θ') := Module.Basis.span hli'
    let E : coordSpan θ ≃ₗ[K] coordSpan θ' :=
      ((actH2 (V := K) φ).submoduleMap (coordSpan θ)).trans (LinearEquiv.ofEq _ _ hmap)
    have hE_apply : ∀ c : coordSpan θ,
        (E c : H2 K J K) = actH2 (V := K) φ c.val := fun _ ↦ rfl
    let C : Fin s → Fin s → K := fun i j ↦ b.repr (E.symm (b' i)) j
    let D : Fin s → Fin s → K := fun j k ↦ b'.repr (E (b j)) k
    have hCD : ∀ i k : Fin s, (∑ j : Fin s, C i j * D j k) = if i = k then 1 else 0 := fun i k ↦ by
      have h1 : b' i = E (E.symm (b' i)) := (E.apply_symm_apply (b' i)).symm
      have h2 : E.symm (b' i) = ∑ j : Fin s, C i j • b j := (b.sum_repr (E.symm (b' i))).symm
      have h3 : ∀ j, E (b j) = ∑ k : Fin s, D j k • b' k := fun j ↦ (b'.sum_repr (E (b j))).symm
      have h4 : b' i = ∑ k : Fin s, (∑ j : Fin s, C i j * D j k) • b' k := by
        conv_lhs => rw [h1, h2, map_sum]
        simp_rw [map_smul, h3, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Finset.sum_smul]
      have h5 := congrArg (fun x ↦ b'.repr x k) h4
      simpa [b'.repr_self, Finsupp.single_apply, eq_comm] using h5
    have hDC : ∀ j l : Fin s, (∑ i : Fin s, D j i * C i l) = if j = l then 1 else 0 := fun j l ↦ by
      have h1 : b j = E.symm (E (b j)) := (E.symm_apply_apply (b j)).symm
      have h2 : E (b j) = ∑ i : Fin s, D j i • b' i := (b'.sum_repr (E (b j))).symm
      have h3 : ∀ i, E.symm (b' i) = ∑ l : Fin s, C i l • b l :=
        fun i ↦ (b.sum_repr (E.symm (b' i))).symm
      have h4 : b j = ∑ l : Fin s, (∑ i : Fin s, D j i * C i l) • b l := by
        conv_lhs => rw [h1, h2, map_sum]
        simp_rw [map_smul, h3, Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_smul]
      have h5 := congrArg (fun x ↦ b.repr x l) h4
      simpa [b.repr_self, Finsupp.single_apply, eq_comm] using h5
    let ψ : (Fin s → K) ≃ₗ[K] (Fin s → K) :=
      { toFun := fun v i ↦ ∑ j : Fin s, C i j * v j
        invFun := fun w j ↦ ∑ i : Fin s, D j i * w i
        left_inv := fun v ↦ funext fun l ↦ by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp [← Finset.sum_mul, hDC]
        right_inv := fun w ↦ funext fun k ↦ by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, hCD, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
            Finset.mem_univ, ite_true]
        map_add' := fun u v ↦ funext fun i ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun r v ↦ funext fun i ↦ by simp [Finset.mul_sum, mul_left_comm] }
    let η : cocycleSubmodule K J (Fin s → K) :=
      postcompCocycle (ψ : (Fin s → K) →ₗ[K] (Fin s → K)) (comapCocycle φ.symm.symm θ)
    have hcoord_eq : ∀ i : Fin s,
        H2.mk K J K (coordCocycle η i) = H2.mk K J K (coordCocycle θ' i) := fun i ↦ by
      have h1 : (E (E.symm (b' i)) : H2 K J K) = (b' i : H2 K J K) :=
        congrArg Subtype.val (E.apply_symm_apply (b' i))
      have h2 : E.symm (b' i) = ∑ j : Fin s, C i j • b j := (b.sum_repr (E.symm (b' i))).symm
      have hb_val : ∀ j : Fin s, (b j : H2 K J K) = H2.mk K J K (coordCocycle θ j) :=
        fun j ↦ Module.Basis.coe_span_apply (hli := hli) j
      have hb'_val : (b' i : H2 K J K) = H2.mk K J K (coordCocycle θ' i) :=
        Module.Basis.coe_span_apply (hli := hli') i
      rw [h2, map_sum] at h1
      simp only [map_smul, Submodule.coe_sum, SetLike.val_smul, hE_apply, hb_val, hb'_val] at h1
      have h3 : (∑ j : Fin s, C i j • actH2 (V := K) φ (H2.mk K J K (coordCocycle θ j))) =
          H2.mk K J K (coordCocycle η i) := by
        have hsum : (∑ j : Fin s, C i j • actH2 (V := K) φ (H2.mk K J K (coordCocycle θ j))) =
            H2.mk K J K (∑ j : Fin s, C i j • actCocycle (V := K) φ (coordCocycle θ j)) := by
          simp_rw [actH2_mk, ← map_smul, ← map_sum]
        rw [hsum]
        congr 1
        refine Subtype.ext (LinearMap.ext₂ fun x y ↦ ?_)
        rw [cocycle_finset_sum_apply]
        simp only [coordCocycle_apply, η, postcompCocycle_coe, postcompBilin_apply,
          LinearEquiv.coe_toLinearMap, comapCocycle_coe, comapBilin_apply,
              NonUnitalAlgEquiv.symm_symm,
          SetLike.val_smul, LinearMap.smul_apply, smul_eq_mul, actCocycle_apply_coe, actBilin_apply]
        rfl
      exact h3.symm.trans h1
    choose μᵢ hμᵢ using fun i ↦ H2.mk_eq_mk_iff.mp (hcoord_eq i)
    let μ : J →ₗ[K] (Fin s → K) :=
      { toFun := fun x i ↦ μᵢ i x
        map_add' := fun x y ↦ funext fun i ↦ map_add (μᵢ i) x y
        map_smul' := fun r x ↦ funext fun i ↦ map_smul (μᵢ i) r x }
    have hcob : (η : J →ₗ[K] J →ₗ[K] (Fin s → K)) =
        (θ' : J →ₗ[K] J →ₗ[K] (Fin s → K)) + coboundaryBilin μ := by
      refine LinearMap.ext₂ fun x y ↦ funext fun i ↦ ?_
      have hi := LinearMap.congr_fun (LinearMap.congr_fun (hμᵢ i) x) y
      simpa [coboundaryBilin_apply, μ] using hi
    let Φ₁ : CentralExt θ ≃ₙₐ[K] CentralExt η := (CentralExt.equivOfEquiv φ.symm ψ θ).symm
    let Φ₂ : CentralExt η ≃ₙₐ[K] CentralExt θ' := (shearEquiv μ hcob).symm
    exact ⟨Φ₁.trans Φ₂⟩

end IsoCriterion

end CentralExt

end CommJordan
