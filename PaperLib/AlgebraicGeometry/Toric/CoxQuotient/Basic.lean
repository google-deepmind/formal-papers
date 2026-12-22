module

public import PaperLib.AlgebraicGeometry.Toric.CoxRing
public import PaperLib.AlgebraicGeometry.Toric.SupportFunction.Convexity
public import PaperLib.Geometry.Toric.SimplicialCone
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Height

import PaperLib.AlgebraicGeometry.Toric.OrbitClosure
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.MvPolynomial.Funext
import TauCeti.FieldTheory.IsAlgClosed.Units
import TauCeti.GroupTheory.Divisible.Basic

/-!
# Cox Section Lattice Polyhedra, Torus Exact Sequence, and Irrelevant Locus

For a finite fan `Φ` in an integral lattice `i : N →+ V`, David Cox's homogeneous coordinate
construction pairs the section polyhedron `P_D` of a torus-invariant Weil divisor `D` with
the graded pieces of the Cox ring `Φ.CoxRing R`, and acts diagonally on `k^{Φ(1)}` via the
character group `Φ.CoxGroup k = Hom(Cl(Φ), kˣ)` away from the irrelevant locus `Z_k(Φ)`.

We establish:
1. **Lattice section polyhedra and Cox graded pieces**: `Φ.sectionLatticePoints D` is the
   preimage of `Φ.sectionPolytope D` under `realCharacter`, degree-`[D]` monomial exponents
   biject canonically with `Φ.sectionLatticePoints D` under `Φ.HasSpanningRays` yielding the
   monomial `R`-basis `Φ.coxHomogeneousBasis`, and on complete fans every
   `Φ.sectionLatticePoints D` is finite, every graded piece is finite of `finrank` equal to
   `Nat.card (Φ.sectionLatticePoints D)`, and `S_0 = R · 1`.
2. **Cox character group, torus exact sequence, semi-invariants, and irrelevant locus**: the
   diagonal `Φ.CoxGroup k` action on `Φ.Ray → k`, the exact sequence
   `1 → Φ.CoxGroup k → (Φ.Ray → kˣ) → Hom(M, kˣ) → 1`, the semi-invariant polynomial
   characterization over algebraically closed fields of characteristic zero, the irrelevant locus
   `Φ.coxIrrelevantLocus k`, the regular open `Φ.coxRegularOpen k`, codimension `≥ 2`
   (`2 ≤ (Φ.coxIrrelevantIdeal k).height`), and `Φ.coxIrrelevantLocus k = {0}` on complete fans of
   rational class rank `1`.

## Main declarations

- `TauCeti.Toric.Fan.sectionLatticePoints`,
  `TauCeti.Toric.Fan.realCharacter_mem_sectionPolytope_iff`,
  `TauCeti.Toric.Fan.coxExponentEquivSectionLatticePoints`,
  `TauCeti.Toric.Fan.coxHomogeneousBasis`,
  `TauCeti.Toric.Fan.IsComplete.finite_sectionLatticePoints`,
  `TauCeti.Toric.Fan.IsComplete.finite_coxHomogeneousSubmodule`,
  `TauCeti.Toric.Fan.IsComplete.finrank_coxHomogeneousSubmodule`,
  `TauCeti.Toric.Fan.IsComplete.sectionLatticePoints_zero`,
  `TauCeti.Toric.Fan.IsComplete.coxHomogeneousSubmodule_zero`.
- `TauCeti.Toric.Fan.CoxGroup`, `TauCeti.Toric.Fan.CoxGroup.evalClass`,
  `TauCeti.Toric.Fan.coxGroupToRayTorus`, `TauCeti.Toric.Fan.rayTorusToCharHom`,
  `TauCeti.Toric.Fan.ker_rayTorusToCharHom`, `TauCeti.Toric.Fan.surjective_rayTorusToCharHom`,
  `TauCeti.Toric.Fan.mem_range_coxGroupToRayTorus_iff_basis`,
  `TauCeti.Toric.Fan.mem_coxHomogeneousSubmodule_iff_eval_smul`.
- `TauCeti.Toric.Fan.coxIrrelevantLocus`, `TauCeti.Toric.Fan.coxRegularOpen`,
  `TauCeti.Toric.Fan.coxChartOpen`,
  `TauCeti.Toric.Fan.mem_coxIrrelevantLocus_iff_forall_cone_exists_ray`,
  `TauCeti.Toric.Fan.exists_mem_coxRegularOpen_apply_eq_zero`,
  `TauCeti.Toric.Fan.two_le_height_coxIrrelevantIdeal`,
  `TauCeti.Toric.Fan.IsComplete.coxIrrelevantLocus_eq_singleton_zero_of_finrank_eq_one`.

## References

* Miguel Rodríguez Peña, *The Poincar\'e Problem for foliations on Compact Toric Orbifolds*,
  arXiv:1904.12229 (2019) (source licensed under CC BY 4.0).
-/

public section

open AlgebraicGeometry CategoryTheory Multiplicative
open scoped TensorProduct

namespace TauCeti.Toric.Fan

/-! ### 1. Lattice Section Polyhedra and Cox Graded Piece Dimension -/

section SectionLatticePoints

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The set of integral lattice points `P_D ∩ M = {m : N →+ ℤ | ∀ ρ, -D(ρ) ≤ m(u_ρ)}` inside the
section polyhedron of a torus-invariant Weil divisor `D : Φ.Ray →₀ ℤ`. -/
def sectionLatticePoints (Φ : Fan i) (D : Φ.Ray →₀ ℤ) : Set (N →+ ℤ) :=
  {m | ∀ ρ : Φ.Ray, -D ρ ≤ m (Φ.rayGenerator ρ)}

/-- Definitional unfolding of `Φ.sectionLatticePoints D`. -/
theorem sectionLatticePoints_def (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    Φ.sectionLatticePoints D = {m | ∀ ρ : Φ.Ray, -D ρ ≤ m (Φ.rayGenerator ρ)} := (rfl)

@[simp, grind =] theorem mem_sectionLatticePoints_iff (Φ : Fan i) (D : Φ.Ray →₀ ℤ) {m : N →+ ℤ} :
    m ∈ Φ.sectionLatticePoints D ↔ ∀ ρ : Φ.Ray, -D ρ ≤ m (Φ.rayGenerator ρ) := Iff.rfl

/-- `m ∈ Φ.sectionLatticePoints D` iff `Φ.lattice.realCharacter m ∈ Φ.sectionPolytope D`. -/
@[simp, grind =]
theorem realCharacter_mem_sectionPolytope_iff (Φ : Fan i) (D : Φ.Ray →₀ ℤ) (m : N →+ ℤ) :
    Φ.lattice.realCharacter m ∈ Φ.sectionPolytope D ↔ m ∈ Φ.sectionLatticePoints D := by
  rw [mem_sectionPolytope_iff, mem_sectionLatticePoints_iff]
  exact forall_congr' fun ρ ↦ by rw [Φ.lattice.realCharacter_apply, ← Int.cast_neg, Int.cast_le]

/-- `Φ.sectionLatticePoints D` is the preimage of `Φ.sectionPolytope D` under `realCharacter`. -/
theorem preimage_realCharacter_sectionPolytope (Φ : Fan i) (D : Φ.Ray →₀ ℤ) :
    Φ.lattice.realCharacter ⁻¹' Φ.sectionPolytope D = Φ.sectionLatticePoints D :=
  Set.ext (Φ.realCharacter_mem_sectionPolytope_iff D)

private theorem coxDivisorHom_sub_mem_range {Φ : Fan i} {D : Φ.Ray →₀ ℤ} {a : Φ.Ray →₀ ℕ}
    (ha : Φ.coxDegreeHom a = Φ.toToricClassGroup D) :
    Φ.coxDivisorHom a - D ∈ Φ.principalDivisorHom.range :=
  (Φ.toToricClassGroup_eq_iff).1 ((Φ.coxDegreeHom_apply a).symm.trans ha)

private noncomputable def sectionLatticePointToExp (Φ : Fan i) (D : Φ.Ray →₀ ℤ)
    (m : Φ.sectionLatticePoints D) :
    {a : Φ.Ray →₀ ℕ // Φ.coxDegreeHom a = Φ.toToricClassGroup D} :=
  ⟨Finsupp.equivFunOnFinite.symm fun ρ ↦ (D ρ + m.val (Φ.rayGenerator ρ)).toNat, by
    have hdiv : Φ.coxDivisorHom
        (Finsupp.equivFunOnFinite.symm fun ρ ↦ (D ρ + m.val (Φ.rayGenerator ρ)).toNat) =
        D + Φ.principalDivisorHom m.val := by
      ext ρ; have h0 : 0 ≤ D ρ + m.val (Φ.rayGenerator ρ) := by have := m.property ρ; omega
      simp [Int.toNat_of_nonneg h0]
    rw [coxDegreeHom_apply, hdiv, map_add, toToricClassGroup_principalDivisorHom, add_zero]⟩

private noncomputable def expToSectionLatticePoint (Φ : Fan i) (D : Φ.Ray →₀ ℤ)
    (a : {a : Φ.Ray →₀ ℕ // Φ.coxDegreeHom a = Φ.toToricClassGroup D}) :
    Φ.sectionLatticePoints D := by
  have hmem := coxDivisorHom_sub_mem_range a.property
  refine ⟨hmem.choose, fun ρ ↦ ?_⟩
  have hρ := DFunLike.congr_fun hmem.choose_spec ρ
  simp only [principalDivisorHom_apply, FunLike.coe_sub, Pi.sub_apply, coxDivisorHom_apply] at hρ
  omega

/-- Under `Φ.HasSpanningRays`, degree-`[D]` Cox monomial exponents biject canonically with
`Φ.sectionLatticePoints D` via `D(a) - D = div(χ^m)`. -/
noncomputable def coxExponentEquivSectionLatticePoints {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (D : Φ.Ray →₀ ℤ) :
    {a : Φ.Ray →₀ ℕ // Φ.coxDegreeHom a = Φ.toToricClassGroup D} ≃ Φ.sectionLatticePoints D where
  toFun := Φ.expToSectionLatticePoint D
  invFun := Φ.sectionLatticePointToExp D
  left_inv a := Subtype.ext <| Finsupp.ext fun ρ ↦ by
    have hρ := DFunLike.congr_fun (coxDivisorHom_sub_mem_range a.property).choose_spec ρ
    simp only [principalDivisorHom_apply, FunLike.coe_sub, Pi.sub_apply, coxDivisorHom_apply] at hρ
    change (D ρ + (coxDivisorHom_sub_mem_range a.property).choose (Φ.rayGenerator ρ)).toNat =
        a.val ρ; omega
  right_inv m := Subtype.ext <| ((Φ.principalDivisorHom_injective_iff).2 hspan) <| by
    have hspec : Φ.principalDivisorHom (Φ.expToSectionLatticePoint D
        (Φ.sectionLatticePointToExp D m)).val =
        Φ.coxDivisorHom (Φ.sectionLatticePointToExp D m).val - D :=
      (coxDivisorHom_sub_mem_range (Φ.sectionLatticePointToExp D m).property).choose_spec
    rw [hspec]; ext ρ
    have h0 : 0 ≤ D ρ + m.val (Φ.rayGenerator ρ) := by have := m.property ρ; omega
    simp [sectionLatticePointToExp, Int.toNat_of_nonneg h0]

@[simp, grind =]
theorem principalDivisorHom_coxExponentEquivSectionLatticePoints {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (D : Φ.Ray →₀ ℤ)
    (a : {a : Φ.Ray →₀ ℕ // Φ.coxDegreeHom a = Φ.toToricClassGroup D}) :
    Φ.principalDivisorHom (Φ.coxExponentEquivSectionLatticePoints hspan D a : N →+ ℤ) =
      Φ.coxDivisorHom a.val - D :=
  (coxDivisorHom_sub_mem_range a.property).choose_spec

@[simp, grind =]
theorem coxExponentEquivSectionLatticePoints_symm_apply {Φ : Fan i}
    (hspan : Φ.HasSpanningRays) (D : Φ.Ray →₀ ℤ) (m : Φ.sectionLatticePoints D) (ρ : Φ.Ray) :
    ((Φ.coxExponentEquivSectionLatticePoints hspan D).symm m).val ρ =
      (D ρ + m.val (Φ.rayGenerator ρ)).toNat := by
  simp [coxExponentEquivSectionLatticePoints, sectionLatticePointToExp]

private noncomputable def coxHomogeneousMonomialBasis (Φ : Fan i) (R : Type*) [CommSemiring R]
    (α : Φ.ToricClassGroup) :
    Module.Basis {a : Φ.Ray →₀ ℕ // Φ.coxDegreeHom a = α} R (Φ.coxHomogeneousSubmodule R α) := by
  classical
  let sEmb (f : Φ.coxHomogeneousSubmodule R α) :
      {x : Φ.Ray →₀ ℕ // x ∈ f.val.support} → {a : Φ.Ray →₀ ℕ // Φ.coxDegreeHom a = α} :=
    fun x ↦ ⟨x.val, (Φ.mem_coxHomogeneousSubmodule_iff.1 f.property) x.val x.property⟩
  let fEmb (f : Φ.coxHomogeneousSubmodule R α) :
      {x : Φ.Ray →₀ ℕ // x ∈ f.val.support} ↪ {a : Φ.Ray →₀ ℕ // Φ.coxDegreeHom a = α} :=
    { toFun := sEmb f
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h) }
  refine Module.Basis.ofRepr
    { toFun := fun f ↦ Finsupp.onFinset (f.val.support.attach.map (fEmb f))
        (fun a ↦ f.val.coeff a.val) fun a ha ↦ Finset.mem_map.2
          ⟨⟨a.val, MvPolynomial.mem_support_iff.2 ha⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
      invFun := fun c ↦ ⟨c.sum fun a r ↦ MvPolynomial.monomial a.val r,
        Submodule.sum_mem _ fun a _ ↦ by
          have hm := Φ.monomial_mem_coxHomogeneousSubmodule R a.val (c a); rwa [a.property] at hm⟩
      left_inv := fun f ↦ Subtype.ext <| MvPolynomial.ext _ _ fun d ↦ by
        simp only [Finsupp.sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
          Finsupp.onFinset_apply]
        by_cases hd : d ∈ f.val.support
        · rw [Finset.sum_eq_single ⟨d, (Φ.mem_coxHomogeneousSubmodule_iff.1 f.property) d hd⟩]
          · simp
          · exact fun b _ hb ↦ ite_eq_right fun hEq ↦ hb (Subtype.ext hEq.symm)
          · exact fun hnot ↦
              (hnot (Finsupp.mem_support_iff.2 (MvPolynomial.mem_support_iff.1 hd))).elim
        · rw [MvPolynomial.notMem_support_iff.1 hd]
          refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right ?_
          rintro rfl
          have hne := Finsupp.mem_support_iff.1 hb
          simp only [Finsupp.onFinset_apply] at hne
          exact hne (MvPolynomial.notMem_support_iff.1 hd)
      right_inv := fun c ↦ Finsupp.ext fun a ↦ by
        simp only [Finsupp.onFinset_apply, Finsupp.sum, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_monomial]
        by_cases ha : a ∈ c.support
        · rw [Finset.sum_eq_single a]
          · simp
          · exact fun b _ hba ↦ ite_eq_right fun hEq ↦ hba (Subtype.ext hEq.symm)
          · exact fun hnot ↦ (hnot ha).elim
        · rw [Finsupp.notMem_support_iff.1 ha]
          refine Finset.sum_eq_zero fun b hb ↦ ite_eq_right fun hEq ↦ ?_
          have hba : b = a := Subtype.ext hEq.symm; exact ha (hba ▸ hb)
      map_add' := fun _ _ ↦ Finsupp.ext fun _ ↦ by simp [AddMonoidAlgebra.coeff_add]
      map_smul' := fun _ _ ↦ Finsupp.ext fun _ ↦ by simp }

/-- Monomial `R`-basis of `Φ.coxHomogeneousSubmodule R (Φ.toToricClassGroup D)` indexed by
`Φ.sectionLatticePoints D` when `Φ.HasSpanningRays`. -/
noncomputable def coxHomogeneousBasis {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (R : Type*) [CommSemiring R] (D : Φ.Ray →₀ ℤ) :
    Module.Basis (Φ.sectionLatticePoints D) R
      (Φ.coxHomogeneousSubmodule R (Φ.toToricClassGroup D)) :=
  (Φ.coxHomogeneousMonomialBasis R (Φ.toToricClassGroup D)).reindex
    (Φ.coxExponentEquivSectionLatticePoints hspan D)

@[simp, grind =] theorem coe_coxHomogeneousBasis_apply {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (R : Type*) [CommSemiring R] (D : Φ.Ray →₀ ℤ) (m : Φ.sectionLatticePoints D) :
    (Φ.coxHomogeneousBasis hspan R D m : MvPolynomial Φ.Ray R) =
      MvPolynomial.monomial ((Φ.coxExponentEquivSectionLatticePoints hspan D).symm m).val 1 := by
  classical
  simp only [coxHomogeneousBasis, Module.Basis.reindex_apply]
  simp [coxHomogeneousMonomialBasis]

@[simp, grind =] theorem coxHomogeneousBasis_repr_apply {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    (R : Type*) [CommSemiring R] (D : Φ.Ray →₀ ℤ)
    (f : Φ.coxHomogeneousSubmodule R (Φ.toToricClassGroup D)) (m : Φ.sectionLatticePoints D) :
    (Φ.coxHomogeneousBasis hspan R D).repr f m =
      f.val.coeff ((Φ.coxExponentEquivSectionLatticePoints hspan D).symm m).val := by
  classical simp [coxHomogeneousBasis, coxHomogeneousMonomialBasis]

private theorem exists_nonneg_sum_of_mem_cone {Φ : Fan i} (σ : Φ.cones) {x : V} (hx : x ∈ σ.val) :
    let _ := Fintype.ofFinite Φ.Ray
    ∃ b : Φ.Ray → ℝ, (∀ ρ, 0 ≤ b ρ) ∧ (∀ ρ, ¬ ρ.toCone ≤ σ → b ρ = 0) ∧
      x = ∑ ρ : Φ.Ray, b ρ • i (Φ.rayGenerator ρ) := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  have hcone : x ∈ PointedCone.hull ℝ ((i ∘ Φ.rayGenerator) '' {ρ : Φ.Ray | ρ.toCone ≤ σ}) := by
    rwa [Φ.hull_rayGenerator_eq_cone σ]
  clear hx; induction hcone using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨ν, hν, rfl⟩ := hy
    exact ⟨Pi.single ν 1, fun ρ ↦ by simp [Pi.single_apply]; split_ifs <;> norm_num,
      fun ρ hρ ↦ Pi.single_eq_of_ne (fun hEq : ρ = ν ↦ hρ (hEq ▸ hν)) 1, by simp [Pi.single_apply]⟩
  | zero => exact ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, by simp⟩
  | add _ _ _ _ hx₁ hx₂ =>
    obtain ⟨bx, hbx0, hbx_out, rfl⟩ := hx₁; obtain ⟨by', hby0, hby_out, rfl⟩ := hx₂
    exact ⟨bx + by', fun ρ ↦ add_nonneg (hbx0 ρ) (hby0 ρ),
      fun ρ hρ ↦ by simp [hbx_out ρ hρ, hby_out ρ hρ], by simp [add_smul, Finset.sum_add_distrib]⟩
  | smul r _ _ hx₁ =>
    obtain ⟨bx, hbx0, hbx_out, rfl⟩ := hx₁
    refine ⟨(r : ℝ) • bx, fun ρ ↦ mul_nonneg r.val_nonneg
        (hbx0 ρ), fun ρ hρ ↦ by simp [hbx_out ρ hρ], ?_⟩
    rw [← Nonneg.coe_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [smul_smul]

private theorem exists_nonneg_sum_rayGenerator {Φ : Fan i} {v : V} (hv : v ∈ Φ.support) :
    let _ := Fintype.ofFinite Φ.Ray
    ∃ c : Φ.Ray → ℝ, (∀ ρ : Φ.Ray, 0 ≤ c ρ) ∧ v = ∑ ρ : Φ.Ray, c ρ • i (Φ.rayGenerator ρ) := by
  obtain ⟨σ, hσ, hvσ⟩ := Φ.mem_support.1 hv
  obtain ⟨b, hb0, -, hbeq⟩ := exists_nonneg_sum_of_mem_cone ⟨σ, hσ⟩ hvσ; exact ⟨b, hb0, hbeq⟩

/-- On a complete fan `Φ`, `(Φ.sectionLatticePoints D).Finite` holds for every Weil divisor `D`. -/
theorem IsComplete.finite_sectionLatticePoints {Φ : Fan i} (hcomp : Φ.IsComplete)
    (D : Φ.Ray →₀ ℤ) : (Φ.sectionLatticePoints D).Finite := by
  classical
  let _ := Φ.lattice.free; let _ := Φ.lattice.finite; let _ := Fintype.ofFinite Φ.Ray
  let b := Module.Free.chooseBasis ℤ N
  have hbound : ∀ v : V, ∃ L : ℝ, ∀ m ∈ Φ.sectionLatticePoints D,
      L ≤ Φ.lattice.realCharacter m v := fun v ↦ by
    obtain ⟨σ, hσ, hvσ⟩ := Φ.isComplete_iff.1 hcomp v
    obtain ⟨c, hc0, rfl⟩ := exists_nonneg_sum_rayGenerator (Φ.subset_support hσ hvσ)
    refine ⟨∑ ρ : Φ.Ray, c ρ * -(D ρ : ℝ), fun m hm ↦ ?_⟩
    rw [map_sum]; refine Finset.sum_le_sum fun ρ _ ↦ ?_
    rw [map_smul, Φ.lattice.realCharacter_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hm ρ) (hc0 ρ)
  choose Lpos hLpos using fun j ↦ hbound (i (b j))
  choose Lneg hLneg using fun j ↦ hbound (-i (b j))
  have hinj : Function.Injective (fun (m : N →+ ℤ) j ↦ m (b j)) := fun _ _ hm ↦
    AddMonoidHom.toIntLinearMap_injective (b.ext fun j ↦ congrFun hm j)
  have hbox_fin : (Set.univ.pi fun j ↦ Set.Icc ⌊Lpos j⌋ ⌈-Lneg j⌉).Finite :=
    Set.Finite.pi fun j ↦ Set.finite_Icc ⌊Lpos j⌋ ⌈-Lneg j⌉
  refine Set.Finite.of_finite_image (hbox_fin.subset ?_) hinj.injOn
  rintro _ ⟨m, hm, rfl⟩ j -
  have h1 := hLpos j m hm; have h2 := hLneg j m hm
  rw [Φ.lattice.realCharacter_apply] at h1; rw [map_neg, Φ.lattice.realCharacter_apply] at h2
  exact ⟨Int.floor_le_iff.2 (by linarith), Int.le_ceil_iff.2 (by linarith)⟩

/-- On a complete fan `Φ`, every graded piece `Φ.coxHomogeneousSubmodule R α` is a finite
`R`-module. -/
theorem IsComplete.finite_coxHomogeneousSubmodule {Φ : Fan i} (hcomp : Φ.IsComplete)
    (R : Type*) [CommSemiring R] (α : Φ.ToricClassGroup) :
    Module.Finite R (Φ.coxHomogeneousSubmodule R α) := by
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective α
  have : Finite (Φ.sectionLatticePoints D) := (hcomp.finite_sectionLatticePoints D).to_subtype
  exact Module.Finite.of_basis (Φ.coxHomogeneousBasis hcomp.hasSpanningRays R D)

/-- On a complete fan `Φ`, the `R`-rank of `Φ.coxHomogeneousSubmodule R (Φ.toToricClassGroup D)`
equals `Nat.card (Φ.sectionLatticePoints D)`. -/
theorem IsComplete.finrank_coxHomogeneousSubmodule {Φ : Fan i} (hcomp : Φ.IsComplete)
    (R : Type*) [CommRing R] [StrongRankCondition R] (D : Φ.Ray →₀ ℤ) :
    Module.finrank R (Φ.coxHomogeneousSubmodule R (Φ.toToricClassGroup D)) =
      Nat.card (Φ.sectionLatticePoints D) :=
  Module.finrank_eq_nat_card_basis (Φ.coxHomogeneousBasis hcomp.hasSpanningRays R D)

/-- On a complete fan `Φ`, the lattice section polyhedron of the zero divisor is `{0}`. -/
@[grind =] theorem IsComplete.sectionLatticePoints_zero {Φ : Fan i} (hcomp : Φ.IsComplete) :
    Φ.sectionLatticePoints 0 = {0} := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  refine Set.Subset.antisymm (fun m hm ↦ ?_) (by simp [sectionLatticePoints_def])
  have hnonneg : ∀ v : V, 0 ≤ Φ.lattice.realCharacter m v := fun v ↦ by
    obtain ⟨σ, hσ, hvσ⟩ := Φ.isComplete_iff.1 hcomp v
    obtain ⟨c, hc0, rfl⟩ := exists_nonneg_sum_rayGenerator (Φ.subset_support hσ hvσ)
    rw [map_sum]; refine Finset.sum_nonneg fun ρ _ ↦ ?_
    rw [map_smul, Φ.lattice.realCharacter_apply, smul_eq_mul]
    exact mul_nonneg (hc0 ρ) (by exact_mod_cast (show 0 ≤ m (Φ.rayGenerator ρ) by simpa using hm ρ))
  ext n; have h1 : (0 : ℝ) ≤ m n := by simpa using hnonneg (i n)
  have h2 : (0 : ℝ) ≤ -(m n : ℝ) := by simpa using hnonneg (-i n)
  exact_mod_cast (le_antisymm (by linarith) h1 : (m n : ℝ) = 0)

/-- On a complete fan `Φ`, the degree-zero graded piece of `Φ.CoxRing R` is `R · 1`. -/
theorem IsComplete.coxHomogeneousSubmodule_zero {Φ : Fan i} (hcomp : Φ.IsComplete)
    (R : Type*) [CommSemiring R] :
    Φ.coxHomogeneousSubmodule R 0 = LinearMap.range (Algebra.linearMap R (Φ.CoxRing R)) := by
  have hexp0 : ∀ a : Φ.Ray →₀ ℕ, Φ.coxDegreeHom a = 0 ↔ a = 0 := fun a ↦ by
    refine ⟨fun ha ↦ ?_, fun h ↦ by simp [h]⟩
    have ha' : Φ.coxDegreeHom a = Φ.toToricClassGroup 0 := by simpa using ha
    let m := Φ.coxExponentEquivSectionLatticePoints hcomp.hasSpanningRays 0 ⟨a, ha'⟩
    have hm0 : m = ⟨0, by simp⟩ :=
      Subtype.ext (Set.mem_singleton_iff.1 (hcomp.sectionLatticePoints_zero ▸ m.property))
    have hsymm := congrArg (fun x ↦ ((Φ.coxExponentEquivSectionLatticePoints
      hcomp.hasSpanningRays 0).symm x).val) hm0
    rw [Equiv.symm_apply_apply] at hsymm; ext ρ; simpa using DFunLike.congr_fun hsymm ρ
  ext f; rw [Φ.mem_coxHomogeneousSubmodule_iff, LinearMap.mem_range]
  refine ⟨fun hf ↦ ⟨f.coeff 0, ?_⟩, ?_⟩
  · ext d; rw [Algebra.linearMap_apply, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C]
    split_ifs with hd
    · subst hd; rfl
    · exact by_contra fun hne ↦
        hd ((hexp0 d).1 (hf d (MvPolynomial.mem_support_iff.2 (Ne.symm hne))))
  · rintro ⟨r, rfl⟩ a ha; rw [Algebra.linearMap_apply, MvPolynomial.algebraMap_eq] at ha
    obtain rfl : a = 0 := by_contra fun hne ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, ite_eq_right hne] at ha
      exact ha rfl
    exact map_zero _

end SectionLatticePoints

/-! ### 2. Cox Character Group, Torus Exact Sequence, Semi-Invariants, and Irrelevant Locus -/

section CoxGroupAndIrrelevantLocus

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The Cox character group `G_k(Φ) = Hom(Cl(Φ), kˣ)` of multiplicative characters on
`Φ.ToricClassGroup` with values in `kˣ`. -/
@[expose] def CoxGroup (Φ : Fan i) (k : Type*) [CommMonoid k] : Type _ :=
  Multiplicative Φ.ToricClassGroup →* kˣ

/-- Commutative group structure on `Φ.CoxGroup k`. -/
noncomputable instance instCommGroupCoxGroup (Φ : Fan i) (k : Type*) [CommMonoid k] :
    CommGroup (Φ.CoxGroup k) :=
  inferInstanceAs (CommGroup (Multiplicative Φ.ToricClassGroup →* kˣ))

/-- Function coercion on `Φ.CoxGroup k`. -/
noncomputable instance instFunLikeCoxGroup (Φ : Fan i) (k : Type*) [CommMonoid k] :
    FunLike (Φ.CoxGroup k) (Multiplicative Φ.ToricClassGroup) kˣ :=
  inferInstanceAs (FunLike (Multiplicative Φ.ToricClassGroup →* kˣ) _ _)

/-- Monoid-homomorphism class on `Φ.CoxGroup k`. -/
noncomputable instance instMonoidHomClassCoxGroup (Φ : Fan i) (k : Type*) [CommMonoid k] :
    MonoidHomClass (Φ.CoxGroup k) (Multiplicative Φ.ToricClassGroup) kˣ :=
  inferInstanceAs (MonoidHomClass (Multiplicative Φ.ToricClassGroup →* kˣ) _ _)

namespace CoxGroup

/-- Evaluation of `g : Φ.CoxGroup k` on an additive divisor class `α : Φ.ToricClassGroup`. -/
noncomputable def evalClass {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (α : Φ.ToricClassGroup) : kˣ := g (Multiplicative.ofAdd α)

/-- Definitional unfolding of `CoxGroup.evalClass`. -/
theorem evalClass_def {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (α : Φ.ToricClassGroup) : g.evalClass α = g (Multiplicative.ofAdd α) := (rfl)

@[ext] theorem ext {Φ : Fan i} {k : Type*} [CommMonoid k] {g₁ g₂ : Φ.CoxGroup k}
    (h : ∀ α : Φ.ToricClassGroup, g₁.evalClass α = g₂.evalClass α) : g₁ = g₂ :=
  MonoidHom.ext fun x ↦ h (Multiplicative.toAdd x)

@[simp, grind =] theorem evalClass_zero {Φ : Fan i} {k : Type*} [CommMonoid k]
    (g : Φ.CoxGroup k) : g.evalClass 0 = 1 := map_one g

@[simp, grind =] theorem evalClass_add {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (α β : Φ.ToricClassGroup) : g.evalClass (α + β) = g.evalClass α * g.evalClass β := by
  rw [evalClass_def, evalClass_def, evalClass_def, ofAdd_add, map_mul]

@[simp, grind =] theorem evalClass_neg {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (α : Φ.ToricClassGroup) : g.evalClass (-α) = (g.evalClass α)⁻¹ := by
  rw [evalClass_def, evalClass_def, ofAdd_neg, map_inv]

@[simp, grind =] theorem evalClass_sub {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (α β : Φ.ToricClassGroup) : g.evalClass (α - β) = g.evalClass α * (g.evalClass β)⁻¹ := by
  rw [sub_eq_add_neg, evalClass_add, evalClass_neg]

@[simp, grind =] theorem evalClass_nsmul {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (n : ℕ) (α : Φ.ToricClassGroup) : g.evalClass (n • α) = g.evalClass α ^ n := by
  rw [evalClass_def, evalClass_def, ofAdd_nsmul, map_pow]

@[simp, grind =] theorem evalClass_zsmul {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (n : ℤ) (α : Φ.ToricClassGroup) : g.evalClass (n • α) = g.evalClass α ^ n := by
  rw [evalClass_def, evalClass_def, ofAdd_zsmul, map_zpow]

@[simp, grind =] theorem one_evalClass {Φ : Fan i} {k : Type*} [CommMonoid k]
    (α : Φ.ToricClassGroup) : (1 : Φ.CoxGroup k).evalClass α = 1 := (rfl)

@[simp, grind =] theorem mul_evalClass {Φ : Fan i} {k : Type*} [CommMonoid k]
    (g₁ g₂ : Φ.CoxGroup k) (α : Φ.ToricClassGroup) :
    (g₁ * g₂).evalClass α = g₁.evalClass α * g₂.evalClass α := (rfl)

@[simp, grind =] theorem inv_evalClass {Φ : Fan i} {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (α : Φ.ToricClassGroup) : g⁻¹.evalClass α = (g.evalClass α)⁻¹ := (rfl)

/-- Construct an element of `Φ.CoxGroup k` from an additive homomorphism into `Additive kˣ`. -/
noncomputable def ofAddMonoidHom {Φ : Fan i} {k : Type*} [CommMonoid k]
    (φ : Φ.ToricClassGroup →+ Additive kˣ) : Φ.CoxGroup k where
  toFun x := Additive.toMul (φ (Multiplicative.toAdd x))
  map_one' := by change Additive.toMul (φ 0) = 1; rw [map_zero]; rfl
  map_mul' x y := by change Additive.toMul (φ (toAdd x + toAdd y)) = _; rw [map_add]; rfl

@[simp, grind =] theorem evalClass_ofAddMonoidHom {Φ : Fan i} {k : Type*} [CommMonoid k]
    (φ : Φ.ToricClassGroup →+ Additive kˣ) (α : Φ.ToricClassGroup) :
    (ofAddMonoidHom φ).evalClass α = Additive.toMul (φ α) := (rfl)

end CoxGroup

/-- Diagonal scaling action of `Φ.CoxGroup k` on Cox coordinate space `Φ.Ray → k`. -/
noncomputable instance instMulActionCoxGroupPi (Φ : Fan i) (k : Type*) [CommMonoid k] :
    MulAction (Φ.CoxGroup k) (Φ.Ray → k) where
  smul g z ρ := ((g.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * z ρ
  one_smul z := funext fun ρ ↦ by
    change (((1 : Φ.CoxGroup k).evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * z ρ = z ρ
    rw [CoxGroup.one_evalClass, Units.val_one, one_mul]
  mul_smul g₁ g₂ z := funext fun ρ ↦ by
    change (((g₁ * g₂).evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * z ρ =
      ((g₁.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) *
        (((g₂.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * z ρ)
    rw [CoxGroup.mul_evalClass, Units.val_mul, mul_assoc]

@[simp] theorem smul_coxGroup_apply (Φ : Fan i) {k : Type*} [CommMonoid k] (g : Φ.CoxGroup k)
    (z : Φ.Ray → k) (ρ : Φ.Ray) :
    (g • z) ρ = ((g.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * z ρ := (rfl)

/-- Group homomorphism `Φ.CoxGroup k →* (Φ.Ray → kˣ)` evaluating on `[D_ρ]`. -/
noncomputable def coxGroupToRayTorus (Φ : Fan i) {k : Type*} [CommMonoid k] :
    Φ.CoxGroup k →* (Φ.Ray → kˣ) where
  toFun g ρ := g.evalClass (Φ.coxRayWeight ρ)
  map_one' := funext fun _ ↦ CoxGroup.one_evalClass _
  map_mul' _ _ := funext fun _ ↦ CoxGroup.mul_evalClass _ _ _

@[simp, grind =] theorem coxGroupToRayTorus_apply (Φ : Fan i) {k : Type*} [CommMonoid k]
    (g : Φ.CoxGroup k) (ρ : Φ.Ray) :
    Φ.coxGroupToRayTorus g ρ = g.evalClass (Φ.coxRayWeight ρ) := (rfl)

/-- `Φ.coxGroupToRayTorus` is injective since the ray classes `[D_ρ]` generate `Cl(Φ)`. -/
theorem coxGroupToRayTorus_injective (Φ : Fan i) {k : Type*} [CommMonoid k] :
    Function.Injective (Φ.coxGroupToRayTorus (k := k)) := by
  intro g₁ g₂ h; refine CoxGroup.ext fun α ↦ ?_
  obtain ⟨D, rfl⟩ := Φ.toToricClassGroup_surjective α; rw [← Φ.sum_primeDivisor D]
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ =>
    rw [Finsupp.sum_add_index' (fun ρ ↦ zero_smul ℤ (Φ.primeDivisor ρ))
        (fun ρ b₁ b₂ ↦ add_smul b₁ b₂ (Φ.primeDivisor ρ)),
      map_add, CoxGroup.evalClass_add, CoxGroup.evalClass_add, h₁, h₂]
  | single ρ c =>
    rw [Finsupp.sum_single_index (zero_smul ℤ (Φ.primeDivisor ρ)), map_zsmul,
      CoxGroup.evalClass_zsmul, CoxGroup.evalClass_zsmul, ← coxRayWeight_apply]
    exact congrArg (· ^ c) (congrFun h ρ)

/-- Algebraic torus homomorphism `(Φ.Ray → kˣ) →* (Multiplicative (N →+ ℤ) →* kˣ)` dual to
`Φ.principalDivisorHom`, sending `t` to `m ↦ ∏_ρ t(ρ)^{m(u_ρ)}`. -/
noncomputable def rayTorusToCharHom (Φ : Fan i) {k : Type*} [CommMonoid k] :
    (Φ.Ray → kˣ) →* (Multiplicative (N →+ ℤ) →* kˣ) :=
  let _ := Fintype.ofFinite Φ.Ray
  { toFun := fun t ↦
      { toFun := fun m ↦ ∏ ρ : Φ.Ray, t ρ ^ (Multiplicative.toAdd m) (Φ.rayGenerator ρ)
        map_one' := by simp
        map_mul' := fun _ _ ↦ by simp [toAdd_mul, zpow_add, Finset.prod_mul_distrib] }
    map_one' := by apply MonoidHom.ext; intro _; simp
    map_mul' := fun _ _ ↦ by
      apply MonoidHom.ext; intro _; simp [mul_zpow, Finset.prod_mul_distrib] }

@[simp] theorem rayTorusToCharHom_ofAdd (Φ : Fan i) {k : Type*} [CommMonoid k] (t : Φ.Ray → kˣ)
    (m : N →+ ℤ) :
    let _ := Fintype.ofFinite Φ.Ray
    Φ.rayTorusToCharHom t (Multiplicative.ofAdd m) =
      ∏ ρ : Φ.Ray, t ρ ^ m (Φ.rayGenerator ρ) := (rfl)

/-- Additive evaluation `Additive.ofMul (Φ.rayTorusToCharHom t (ofAdd m)) = ∑_ρ m(u_ρ) • t(ρ)`. -/
theorem ofMul_rayTorusToCharHom_ofAdd (Φ : Fan i) {k : Type*} [CommMonoid k] (t : Φ.Ray → kˣ)
    (m : N →+ ℤ) :
    let _ := Fintype.ofFinite Φ.Ray
    Additive.ofMul (Φ.rayTorusToCharHom t (Multiplicative.ofAdd m)) =
      ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Additive.ofMul (t ρ) := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [rayTorusToCharHom_ofAdd, ofMul_prod]; exact Finset.sum_congr rfl fun _ _ ↦ rfl

/-- Exactness at `Φ.Ray → kˣ`: `MonoidHom.ker Φ.rayTorusToCharHom = Φ.coxGroupToRayTorus.range`. -/
@[simp] theorem ker_rayTorusToCharHom (Φ : Fan i) {k : Type*} [CommMonoid k] :
    MonoidHom.ker (Φ.rayTorusToCharHom (k := k)) = (Φ.coxGroupToRayTorus (k := k)).range := by
  let _ := Fintype.ofFinite Φ.Ray
  ext t; rw [MonoidHom.mem_ker, MonoidHom.mem_range]; constructor
  · intro ht
    let φ : (Φ.Ray →₀ ℤ) →+ Additive kˣ :=
      Finsupp.liftAddHom fun ρ ↦ zmultiplesHom (Additive kˣ) (Additive.ofMul (t ρ))
    have hφ : ∀ m : N →+ ℤ, φ (Φ.principalDivisorHom m) = 0 := fun m ↦ by
      change (Φ.principalDivisorHom m).sum (fun ρ c ↦ c • Additive.ofMul (t ρ)) = 0
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simp only [principalDivisorHom_apply, ← ofMul_rayTorusToCharHom_ofAdd]
      rw [ht, MonoidHom.one_apply, ofMul_one]
    exact ⟨CoxGroup.ofAddMonoidHom (Φ.liftToricClassGroup φ hφ), funext fun ρ ↦ by
      simp [coxRayWeight_apply, primeDivisor_def, φ]⟩
  · rintro ⟨g, rfl⟩; apply MonoidHom.ext; intro x
    let m := Multiplicative.toAdd x
    change Φ.rayTorusToCharHom (Φ.coxGroupToRayTorus g) (Multiplicative.ofAdd m) = 1
    rw [rayTorusToCharHom_ofAdd]
    have hsum : ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Φ.coxRayWeight ρ = 0 := by
      have hdiv : ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Φ.primeDivisor ρ =
          Φ.principalDivisorHom m := by
        classical ext ν; simp [sum_apply, primeDivisor_def, Finsupp.single_apply]
      have hmap : ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Φ.coxRayWeight ρ =
          Φ.toToricClassGroup (∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Φ.primeDivisor ρ) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ by rw [coxRayWeight_apply, map_zsmul]
      rw [hmap, hdiv, Φ.toToricClassGroup_principalDivisorHom]
    have hprod : (∏ ρ : Φ.Ray, Φ.coxGroupToRayTorus g ρ ^ m (Φ.rayGenerator ρ)) =
        g.evalClass (∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Φ.coxRayWeight ρ) := by
      rw [CoxGroup.evalClass_def, ofAdd_sum, map_prod]
      exact Finset.prod_congr rfl fun ρ _ ↦ by
        rw [coxGroupToRayTorus_apply, ← CoxGroup.evalClass_zsmul]; rfl
    rw [hprod, hsum, CoxGroup.evalClass_zero]

/-- Over an algebraically closed field `k`, `Φ.rayTorusToCharHom` is surjective whenever
`Φ.HasSpanningRays`. -/
theorem surjective_rayTorusToCharHom {Φ : Fan i} (hspan : Φ.HasSpanningRays)
    {k : Type*} [Field k] [IsAlgClosed k] :
    Function.Surjective (Φ.rayTorusToCharHom (k := k)) := by
  let _ := Fintype.ofFinite Φ.Ray; intro χ
  let χAdd : (N →+ ℤ) →+ Additive kˣ :=
    { toFun := fun m ↦ Additive.ofMul (χ (Multiplicative.ofAdd m))
      map_zero' := by simp
      map_add' := fun _ _ ↦ by rw [ofAdd_add, map_mul, ofMul_mul] }
  obtain ⟨θ, hθ⟩ := Module.Baer.extension_property_addMonoidHom
    (Module.Baer.of_isDivisibleBy (Additive kˣ))
    Φ.principalDivisorHom ((Φ.principalDivisorHom_injective_iff).2 hspan) χAdd
  refine ⟨fun ρ ↦ Additive.toMul (θ (Φ.primeDivisor ρ)), MonoidHom.ext fun x ↦ ?_⟩
  let m := Multiplicative.toAdd x
  change Φ.rayTorusToCharHom _ (Multiplicative.ofAdd m) = χ (Multiplicative.ofAdd m)
  apply Additive.ofMul.injective; rw [ofMul_rayTorusToCharHom_ofAdd]
  have hdiv : Φ.principalDivisorHom m = ∑ ρ : Φ.Ray, m (Φ.rayGenerator ρ) • Φ.primeDivisor ρ := by
    classical ext ν; simp [sum_apply, primeDivisor_def, Finsupp.single_apply]
  have hm := DFunLike.congr_fun hθ m
  simp only [AddMonoidHom.comp_apply, χAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hm
  rw [← hm, hdiv, map_sum]; exact Finset.sum_congr rfl fun ρ _ ↦ (map_zsmul θ _ _).symm

/-- `ℤ`-basis equation cutting out `Φ.coxGroupToRayTorus.range` inside `Φ.Ray → kˣ`. -/
theorem mem_range_coxGroupToRayTorus_iff_basis (Φ : Fan i) {k : Type*} [CommMonoid k]
    {ι : Type*} (b : Module.Basis ι ℤ (N →+ ℤ)) (t : Φ.Ray → kˣ) :
    let _ := Fintype.ofFinite Φ.Ray
    t ∈ (Φ.coxGroupToRayTorus (k := k)).range ↔
      ∀ j : ι, ∏ ρ : Φ.Ray, t ρ ^ (b j (Φ.rayGenerator ρ)) = 1 := by
  let _ := Fintype.ofFinite Φ.Ray
  rw [← Φ.ker_rayTorusToCharHom, MonoidHom.mem_ker]
  refine ⟨fun ht j ↦ by simpa using DFunLike.congr_fun ht (Multiplicative.ofAdd (b j)),
    fun hj ↦ MonoidHom.ext fun x ↦ ?_⟩
  let φ : (N →+ ℤ) →ₗ[ℤ] Additive kˣ :=
    (AddMonoidHom.mk' (fun m ↦ Additive.ofMul (Φ.rayTorusToCharHom t (Multiplicative.ofAdd m)))
      fun _ _ ↦ by rw [ofAdd_add, map_mul, ofMul_mul]).toIntLinearMap
  have hφ0 : φ = 0 := b.ext fun j ↦ by
    change Additive.ofMul (Φ.rayTorusToCharHom t (Multiplicative.ofAdd (b j))) = 0
    rw [rayTorusToCharHom_ofAdd, hj j, ofMul_one]
  exact Additive.ofMul.injective (LinearMap.congr_fun hφ0 (Multiplicative.toAdd x))

/-- Monomial semi-invariance under the diagonal `Φ.CoxGroup k` action. -/
theorem eval_smul_monomial (Φ : Fan i) {k : Type*} [CommSemiring k] (g : Φ.CoxGroup k)
    (z : Φ.Ray → k) (a : Φ.Ray →₀ ℕ) (r : k) :
    MvPolynomial.eval (g • z) (MvPolynomial.monomial a r) =
      ((g.evalClass (Φ.coxDegreeHom a) : kˣ) : k) *
        MvPolynomial.eval z (MvPolynomial.monomial a r) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
  have hprod : (a.prod fun ρ n ↦ (g • z) ρ ^ n) =
      ((g.evalClass (Φ.coxDegreeHom a) : kˣ) : k) * (a.prod fun ρ n ↦ z ρ ^ n) := by
    have hmul : (a.prod fun ρ n ↦ (((g.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * z ρ) ^ n) =
        (a.prod fun ρ n ↦ ((g.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) ^ n) *
          (a.prod fun ρ n ↦ z ρ ^ n) := by simp_rw [mul_pow]; exact Finsupp.prod_mul
    change (a.prod fun ρ n ↦ (((g.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * z ρ) ^ n) = _
    rw [hmul]; clear hmul; congr 1
    rw [← Φ.weight_coxRayWeight_apply, Finsupp.weight_apply]
    have hunit : (a.prod fun ρ n ↦ g.evalClass (Φ.coxRayWeight ρ) ^ n) =
        g.evalClass (a.sum fun ρ n ↦ n • Φ.coxRayWeight ρ) := by
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a₁ a₂ h₁ h₂ =>
        rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ add_nsmul _ _ _),
          CoxGroup.evalClass_add, h₁, h₂]
      | single ρ n => simp [CoxGroup.evalClass_nsmul]
    have hval := congrArg (Units.coeHom k) hunit
    rw [map_finsuppProd] at hval
    simpa [Units.coeHom_apply, Units.val_pow_eq_pow_val] using hval
  rw [hprod]; ring

/-- Every `α`-homogeneous Cox polynomial transforms with character `g.evalClass α`. -/
theorem eval_smul_of_mem_coxHomogeneousSubmodule (Φ : Fan i) {k : Type*} [CommSemiring k]
    {α : Φ.ToricClassGroup} {f : MvPolynomial Φ.Ray k}
    (hf : f ∈ Φ.coxHomogeneousSubmodule k α) (g : Φ.CoxGroup k) (z : Φ.Ray → k) :
    MvPolynomial.eval (g • z) f = ((g.evalClass α : kˣ) : k) * MvPolynomial.eval z f := by
  rw [coxHomogeneousSubmodule_def, MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at hf
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hp hq ↦ by simp [hp, hq, mul_add])
    (fun _ _ _ hp ↦ by
      simp only [Algebra.smul_def, map_mul, MvPolynomial.algebraMap_eq, MvPolynomial.eval_C, hp]
      ring) hf
  rintro _ ⟨a, ha, rfl⟩
  have ha' : Φ.coxDegreeHom a = α := by rwa [Set.mem_ofPred_eq, Φ.weight_coxRayWeight_apply] at ha
  dsimp only; rw [MvPolynomial.single_eq_monomial, Φ.eval_smul_monomial g z a 1, ha']

private theorem exists_addMonoidHom_ne_zero_of_ne_zero {A k : Type*} [AddCommGroup A]
    [Field k] [IsAlgClosed k] [CharZero k] {γ : A} (hγ : γ ≠ 0) :
    ∃ φ : A →+ Additive kˣ, φ γ ≠ 0 := by
  by_cases hfin : IsOfFinAddOrder γ
  · let d := addOrderOf γ
    have hd_gt1 : 1 < d := by
      have := hfin.addOrderOf_pos; by_contra hle; have hd1 : d = 1 := by omega
      exact hγ (by simpa [d, hd1] using addOrderOf_nsmul_eq_zero γ)
    let p := d.minFac; have hp : p.Prime := Nat.minFac_prime hd_gt1.ne'
    let P : Polynomial k := ∑ j ∈ Finset.range p, Polynomial.X ^ j
    have hPcoeff : P.coeff (p - 1) = 1 := by
      change Polynomial.lcoeff k (p - 1) P = 1; rw [map_sum, Finset.sum_eq_single (p - 1)]
      · simp
      · intro j _ hne; change (Polynomial.X ^ j : Polynomial k).coeff (p - 1) = 0
        rw [Polynomial.coeff_X_pow, ite_eq_right hne.symm]
      · have := hp.two_le; simp [Finset.mem_range]; omega
    have hPne : P.degree ≠ 0 := fun hdeg0 ↦ by
      have hp1 : p - 1 ≠ 0 := by have := hp.two_le; omega
      have hc0 := congrArg (fun q : Polynomial k ↦ q.coeff (p - 1))
        (Polynomial.eq_C_of_degree_eq_zero hdeg0)
      rw [hPcoeff, Polynomial.coeff_C, ite_eq_right hp1] at hc0; exact one_ne_zero hc0
    obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root P hPne
    have hsum0 : ∑ j ∈ Finset.range p, ζ ^ j = 0 := by
      have hroot : Polynomial.evalRingHom ζ P = 0 := hζ; simpa [P, map_sum] using hroot
    have hζp : ζ ^ p = 1 := sub_eq_zero.1 ((geom_sum_mul ζ p).symm.trans (by rw [hsum0, zero_mul]))
    have hζ0 : ζ ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_pow hp.ne_zero] at hζp)
    have hζ1 : ζ ≠ 1 := fun h1 ↦ by
      have hs : (p : k) = 0 := by simpa [h1] using hsum0
      exact Nat.cast_ne_zero.2 hp.ne_zero hs
    obtain ⟨q, hdq⟩ := Nat.minFac_dvd d
    let u : kˣ := Units.mk0 ζ hζ0
    have hud : u ^ d = 1 := Units.ext <| by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, hdq, pow_mul, hζp, one_pow, Units.val_one]
    let f := (zmultiplesHom A γ).rangeRestrict
    let g : ℤ →+ Additive kˣ := zmultiplesHom (Additive kˣ) (Additive.ofMul u)
    have hker : f.ker ≤ g.ker := fun n hn ↦ by
      obtain ⟨c, rfl⟩ := addOrderOf_dvd_iff_zsmul_eq_zero.2 (congrArg Subtype.val hn)
      change ((d : ℤ) * c) • Additive.ofMul u = 0
      have hd0 : (d : ℤ) • Additive.ofMul u = 0 := by
        rw [natCast_zsmul, ← ofMul_pow, hud, ofMul_one]
      rw [mul_comm, mul_smul, hd0, smul_zero]
    let eRange := QuotientAddGroup.quotientKerEquivOfSurjective f
      (zmultiplesHom A γ).rangeRestrict_surjective
    let ψ₀ := (QuotientAddGroup.lift f.ker g hker).comp eRange.symm.toAddMonoidHom
    obtain ⟨φ, hφ⟩ := Module.Baer.extension_property_addMonoidHom
      (Module.Baer.of_isDivisibleBy (Additive kˣ)) (zmultiplesHom A γ).range.subtype
      Subtype.val_injective ψ₀
    refine ⟨φ, ?_⟩
    have h1 := DFunLike.congr_fun hφ (f 1)
    have hf1 : (f 1 : A) = γ := by change zmultiplesHom A γ 1 = γ; simp
    have hψ1 : ψ₀ (f 1) = Additive.ofMul u := by
      rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
        show eRange.symm (f 1) = QuotientAddGroup.mk' f.ker 1 from eRange.symm_apply_eq.2 rfl]
      change g 1 = Additive.ofMul u; simp [g]
    rw [AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, hf1, hψ1] at h1
    rw [h1]; exact fun h0 ↦ hζ1 (congrArg Units.val (Additive.ofMul.injective h0))
  · have hinj : Function.Injective (zmultiplesHom A γ) := by
      rw [injective_iff_map_eq_zero]; intro n hn; by_contra hn0
      have hnsmul : n.natAbs • γ = 0 := by
        rcases Int.natAbs_eq n with hEq | hEq
        · exact_mod_cast (hEq ▸ hn : (n.natAbs : ℤ) • γ = 0)
        · have hneg : (-(n.natAbs : ℤ)) • γ = 0 := hEq ▸ hn
          rw [neg_zsmul, neg_eq_zero] at hneg; exact_mod_cast hneg
      exact hfin (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n.natAbs, Int.natAbs_pos.2 hn0, hnsmul⟩)
    obtain ⟨φ, hφ⟩ := Module.Baer.extension_property_addMonoidHom
      (Module.Baer.of_isDivisibleBy (Additive kˣ)) (zmultiplesHom A γ) hinj
      (zmultiplesHom (Additive kˣ) (Additive.ofMul (Units.mk0 (2 : k) two_ne_zero)))
    refine ⟨φ, ?_⟩
    have h1 := DFunLike.congr_fun hφ 1
    simp only [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_zsmul] at h1
    rw [h1]; intro h0
    have h21 : (2 : k) = 1 := congrArg Units.val (Additive.ofMul.injective h0); norm_num at h21

/-- Semi-invariance characterization of `Φ.coxHomogeneousSubmodule k α` over an algebraically
closed field `k` of characteristic zero. -/
theorem mem_coxHomogeneousSubmodule_iff_eval_smul (Φ : Fan i) {k : Type*}
    [Field k] [IsAlgClosed k] [CharZero k] (α : Φ.ToricClassGroup) (f : MvPolynomial Φ.Ray k) :
    f ∈ Φ.coxHomogeneousSubmodule k α ↔
      ∀ (g : Φ.CoxGroup k) (z : Φ.Ray → k),
        MvPolynomial.eval (g • z) f = ((g.evalClass α : kˣ) : k) * MvPolynomial.eval z f := by
  refine ⟨fun hf g z ↦ Φ.eval_smul_of_mem_coxHomogeneousSubmodule hf g z, fun hsemi ↦ ?_⟩
  rw [Φ.mem_coxHomogeneousSubmodule_iff]; intro a ha; by_contra hne
  obtain ⟨φ, hφ⟩ := exists_addMonoidHom_ne_zero_of_ne_zero (k := k) (sub_ne_zero.2 hne)
  let g : Φ.CoxGroup k := CoxGroup.ofAddMonoidHom φ
  let actPoly : MvPolynomial Φ.Ray k →ₐ[k] MvPolynomial Φ.Ray k :=
    MvPolynomial.aeval fun ρ ↦
      MvPolynomial.C ((g.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * MvPolynomial.X ρ
  have hpoly : actPoly f = MvPolynomial.C ((g.evalClass α : kˣ) : k) * f :=
    MvPolynomial.funext fun z ↦ by
      have hcomp : (MvPolynomial.aeval z).comp actPoly = MvPolynomial.aeval (g • z) :=
        MvPolynomial.algHom_ext fun ρ ↦ by simp [actPoly]
      rw [show MvPolynomial.eval z (actPoly f) = MvPolynomial.eval (g • z) f from
        DFunLike.congr_fun hcomp f, map_mul, MvPolynomial.eval_C, hsemi g z]
  have hact_mon : ∀ (d : Φ.Ray →₀ ℕ) (r : k), actPoly (MvPolynomial.monomial d r) =
      MvPolynomial.monomial d (((g.evalClass (Φ.coxDegreeHom d) : kˣ) : k) * r) := fun d r ↦ by
    dsimp only [actPoly]; rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    have hprod : (d.prod fun ρ n ↦
        (MvPolynomial.C ((g.evalClass (Φ.coxRayWeight ρ) : kˣ) : k) * MvPolynomial.X ρ) ^ n) =
        MvPolynomial.C ((g.evalClass (Φ.coxDegreeHom d) : kˣ) : k) * MvPolynomial.monomial d 1 := by
      induction d using Finsupp.induction_linear with
      | zero => simp
      | add d₁ d₂ hd₁ hd₂ =>
        have hmon : (MvPolynomial.monomial (d₁ + d₂) 1 : MvPolynomial Φ.Ray k) =
            MvPolynomial.monomial d₁ 1 * MvPolynomial.monomial d₂ 1 := by
          rw [MvPolynomial.monomial_mul_monomial, mul_one]
        rw [Finsupp.prod_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ pow_add _ _ _),
          hd₁, hd₂, map_add, CoxGroup.evalClass_add, Units.val_mul, map_mul, hmon]; ring
      | single ρ n =>
        rw [Finsupp.prod_single_index (by simp), mul_pow, ← map_pow, coxDegreeHom_single,
          CoxGroup.evalClass_nsmul, Units.val_pow_eq_pow_val, ← coxRayWeight_apply,
          MvPolynomial.X_pow_eq_monomial]
    rw [hprod, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial, mul_one, mul_comm r]
  have hcoeff_act : (actPoly f).coeff a =
      ((g.evalClass (Φ.coxDegreeHom a) : kˣ) : k) * f.coeff a := by
    conv_lhs => rw [f.as_sum]
    rw [map_sum, MvPolynomial.coeff_sum]; simp_rw [hact_mon, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single a]
    · simp
    · exact fun d _ hda ↦ ite_eq_right hda.symm
    · exact fun hnot ↦ (hnot ha).elim
  have hcoeff_eq := congrArg (fun p : MvPolynomial Φ.Ray k ↦ p.coeff a) hpoly
  rw [hcoeff_act, MvPolynomial.coeff_C_mul] at hcoeff_eq
  have hu_eq : g.evalClass (Φ.coxDegreeHom a) = g.evalClass α :=
    Units.ext (mul_right_cancel₀ (MvPolynomial.mem_support_iff.1 ha) hcoeff_eq)
  have hsub1 : g.evalClass (Φ.coxDegreeHom a - α) = 1 := by
    rw [CoxGroup.evalClass_sub, hu_eq, mul_inv_cancel]
  have hφ0 : φ (Φ.coxDegreeHom a - α) = 0 := Additive.toMul.injective <| by
    change Additive.toMul (φ (Φ.coxDegreeHom a - α)) = Additive.toMul 0
    rw [toMul_zero]; exact hsub1
  exact hφ hφ0

/-- The Cox irrelevant locus `Z_k(Φ) = V(B_k(Φ)) ⊆ (Φ.Ray → k)`. -/
def coxIrrelevantLocus (Φ : Fan i) (k : Type*) [CommSemiring k] : Set (Φ.Ray → k) :=
  {z | ∀ f ∈ Φ.coxIrrelevantIdeal k, MvPolynomial.eval z f = 0}

/-- Definitional unfolding of `Φ.coxIrrelevantLocus k`. -/
theorem coxIrrelevantLocus_def (Φ : Fan i) (k : Type*) [CommSemiring k] :
    Φ.coxIrrelevantLocus k = {z | ∀ f ∈ Φ.coxIrrelevantIdeal k, MvPolynomial.eval z f = 0} := (rfl)

@[simp, grind =] theorem mem_coxIrrelevantLocus_iff (Φ : Fan i) {k : Type*} [CommSemiring k]
    {z : Φ.Ray → k} :
    z ∈ Φ.coxIrrelevantLocus k ↔ ∀ f ∈ Φ.coxIrrelevantIdeal k, MvPolynomial.eval z f = 0 := Iff.rfl

/-- `z ∈ Φ.coxIrrelevantLocus k` iff every cone-complement monomial `x̂_σ` vanishes at `z`. -/
theorem mem_coxIrrelevantLocus_iff_forall_coxConeMonomial (Φ : Fan i) {k : Type*}
    [CommSemiring k] {z : Φ.Ray → k} :
    z ∈ Φ.coxIrrelevantLocus k ↔
      ∀ σ : Φ.cones, MvPolynomial.eval z (Φ.coxConeMonomial k σ) = 0 := by
  rw [mem_coxIrrelevantLocus_iff]
  refine ⟨fun hz σ ↦ hz _ (Φ.coxConeMonomial_mem_coxIrrelevantIdeal k σ), fun h f hf ↦ ?_⟩
  rw [coxIrrelevantIdeal_def] at hf
  refine Submodule.span_induction ?_ (map_zero _) (fun _ _ _ _ hp hq ↦ by simp [hp, hq])
    (fun _ _ _ hp ↦ by simp [hp]) hf
  rintro _ ⟨σ, rfl⟩; exact h σ

/-- Over a nontrivial semiring without zero divisors, `z ∈ Φ.coxIrrelevantLocus k` iff for every
cone `σ` of `Φ` some coordinate `z ρ` with `¬ ρ.toCone ≤ σ` vanishes. -/
theorem mem_coxIrrelevantLocus_iff_forall_cone_exists_ray (Φ : Fan i) {k : Type*}
    [CommSemiring k] [NoZeroDivisors k] [Nontrivial k] {z : Φ.Ray → k} :
    z ∈ Φ.coxIrrelevantLocus k ↔ ∀ σ : Φ.cones, ∃ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ ∧ z ρ = 0 := by
  rw [mem_coxIrrelevantLocus_iff_forall_coxConeMonomial]
  exact forall_congr' fun σ ↦ by
    rw [coxConeMonomial_def, map_prod, Finset.prod_eq_zero_iff]; simp [mem_complRayFinset]

/-- The basic Cox chart open `W_σ(k) = {z : Φ.Ray → k | x̂_σ(z) ≠ 0}` of a cone `σ : Φ.cones`. -/
def coxChartOpen (Φ : Fan i) (k : Type*) [CommSemiring k] (σ : Φ.cones) : Set (Φ.Ray → k) :=
  {z | MvPolynomial.eval z (Φ.coxConeMonomial k σ) ≠ 0}

/-- Definitional unfolding of `Φ.coxChartOpen k σ`. -/
theorem coxChartOpen_def (Φ : Fan i) (k : Type*) [CommSemiring k] (σ : Φ.cones) :
    Φ.coxChartOpen k σ = {z | MvPolynomial.eval z (Φ.coxConeMonomial k σ) ≠ 0} := (rfl)

@[simp, grind =] theorem mem_coxChartOpen_iff (Φ : Fan i) {k : Type*} [CommSemiring k]
    (σ : Φ.cones) {z : Φ.Ray → k} :
    z ∈ Φ.coxChartOpen k σ ↔ MvPolynomial.eval z (Φ.coxConeMonomial k σ) ≠ 0 := Iff.rfl

/-- Over `[NoZeroDivisors k] [Nontrivial k]`, `z ∈ Φ.coxChartOpen k σ` iff `z ρ ≠ 0` outside `σ`. -/
theorem mem_coxChartOpen_iff_forall_ne_zero (Φ : Fan i) {k : Type*} [CommSemiring k]
    [NoZeroDivisors k] [Nontrivial k] (σ : Φ.cones) {z : Φ.Ray → k} :
    z ∈ Φ.coxChartOpen k σ ↔ ∀ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ → z ρ ≠ 0 := by
  rw [mem_coxChartOpen_iff, coxConeMonomial_def, map_prod, Finset.prod_ne_zero_iff]
  simp [mem_complRayFinset]

/-- The Cox regular coordinate open `k^{Φ(1)} \ Z_k(Φ)` complement to `Φ.coxIrrelevantLocus k`. -/
def coxRegularOpen (Φ : Fan i) (k : Type*) [CommSemiring k] : Set (Φ.Ray → k) :=
  Set.univ \ Φ.coxIrrelevantLocus k

/-- Definitional unfolding of `Φ.coxRegularOpen k`. -/
theorem coxRegularOpen_def (Φ : Fan i) (k : Type*) [CommSemiring k] :
    Φ.coxRegularOpen k = Set.univ \ Φ.coxIrrelevantLocus k := (rfl)

@[simp, grind =] theorem mem_coxRegularOpen_iff (Φ : Fan i) {k : Type*} [CommSemiring k]
    {z : Φ.Ray → k} : z ∈ Φ.coxRegularOpen k ↔ z ∉ Φ.coxIrrelevantLocus k := by
  simp [coxRegularOpen_def]

/-- `Φ.coxRegularOpen k` is covered by the basic chart opens `Φ.coxChartOpen k σ`. -/
theorem iUnion_coxChartOpen_eq_coxRegularOpen (Φ : Fan i) (k : Type*) [CommSemiring k] :
    (⋃ σ : Φ.cones, Φ.coxChartOpen k σ) = Φ.coxRegularOpen k := by
  ext z
  rw [Set.mem_iUnion, mem_coxRegularOpen_iff, mem_coxIrrelevantLocus_iff_forall_coxConeMonomial]
  push Not; rfl

/-- Each basic chart open `Φ.coxChartOpen k σ` is `Φ.CoxGroup k`-invariant. -/
@[grind =] theorem smul_mem_coxChartOpen_iff (Φ : Fan i) {k : Type*} [CommSemiring k] (σ : Φ.cones)
    (g : Φ.CoxGroup k) {z : Φ.Ray → k} :
    g • z ∈ Φ.coxChartOpen k σ ↔ z ∈ Φ.coxChartOpen k σ := by
  rw [mem_coxChartOpen_iff, mem_coxChartOpen_iff,
    Φ.eval_smul_of_mem_coxHomogeneousSubmodule (Φ.coxConeMonomial_mem_coxHomogeneousSubmodule k σ)
      g z]
  let u := g.evalClass (Φ.coxDegreeHom (Φ.complRayExponent σ))
  refine ⟨fun h hz ↦ h (by rw [hz, mul_zero]), fun hz h ↦ hz ?_⟩
  have hinv := congrArg (((u⁻¹ : kˣ) : k) * ·) h
  simpa [u, ← mul_assoc, ← Units.val_mul] using hinv

/-- `Φ.coxIrrelevantLocus k` is `Φ.CoxGroup k`-invariant. -/
@[grind =] theorem smul_mem_coxIrrelevantLocus_iff (Φ : Fan i) {k : Type*} [CommSemiring k]
    (g : Φ.CoxGroup k) {z : Φ.Ray → k} :
    g • z ∈ Φ.coxIrrelevantLocus k ↔ z ∈ Φ.coxIrrelevantLocus k := by
  rw [mem_coxIrrelevantLocus_iff_forall_coxConeMonomial,
    mem_coxIrrelevantLocus_iff_forall_coxConeMonomial]
  exact forall_congr' fun σ ↦ by
    simpa only [mem_coxChartOpen_iff, not_not] using (Φ.smul_mem_coxChartOpen_iff σ g).not

/-- `Φ.coxRegularOpen k` is `Φ.CoxGroup k`-invariant. -/
@[grind =] theorem smul_mem_coxRegularOpen_iff (Φ : Fan i) {k : Type*} [CommSemiring k]
    (g : Φ.CoxGroup k) {z : Φ.Ray → k} :
    g • z ∈ Φ.coxRegularOpen k ↔ z ∈ Φ.coxRegularOpen k := by
  rw [mem_coxRegularOpen_iff, mem_coxRegularOpen_iff, smul_mem_coxIrrelevantLocus_iff]

/-- Induced action of `Φ.CoxGroup k` on `Φ.coxRegularOpen k`. -/
noncomputable instance instMulActionCoxGroupRegularOpen (Φ : Fan i) (k : Type*) [CommSemiring k] :
    MulAction (Φ.CoxGroup k) (Φ.coxRegularOpen k) where
  smul g z := ⟨g • z.val, (Φ.smul_mem_coxRegularOpen_iff g).2 z.property⟩
  one_smul z := Subtype.ext (one_smul _ z.val)
  mul_smul g₁ g₂ z := Subtype.ext (mul_smul g₁ g₂ z.val)

/-- Induced action of `Φ.CoxGroup k` on each chart open `Φ.coxChartOpen k σ`. -/
noncomputable instance instMulActionCoxGroupChartOpen (Φ : Fan i) (k : Type*) [CommSemiring k]
    (σ : Φ.cones) : MulAction (Φ.CoxGroup k) (Φ.coxChartOpen k σ) where
  smul g z := ⟨g • z.val, (Φ.smul_mem_coxChartOpen_iff σ g).2 z.property⟩
  one_smul z := Subtype.ext (one_smul _ z.val)
  mul_smul g₁ g₂ z := Subtype.ext (mul_smul g₁ g₂ z.val)

/-- Codimension `≥ 2` on coordinates: no coordinate hyperplane `{z | z ρ = 0}` is contained in
`Φ.coxIrrelevantLocus k` over `[CommSemiring k] [Nontrivial k]`. -/
theorem exists_mem_coxRegularOpen_apply_eq_zero (Φ : Fan i) {k : Type*} [CommSemiring k]
    [Nontrivial k] (ρ : Φ.Ray) : ∃ z ∈ Φ.coxRegularOpen k, z ρ = 0 := by
  classical
  let z : Φ.Ray → k := fun ν ↦ if ν = ρ then 0 else 1
  refine ⟨z, ?_, by simp [z]⟩
  rw [← Φ.iUnion_coxChartOpen_eq_coxRegularOpen k, Set.mem_iUnion]
  refine ⟨ρ.toCone, ?_⟩
  rw [mem_coxChartOpen_iff, coxConeMonomial_def, map_prod, Finset.prod_eq_one fun ν hν ↦ by
    have hne : ν ≠ ρ := fun hEq ↦ (Φ.mem_complRayFinset ρ.toCone ν).1 hν (hEq ▸ le_rfl)
    simp [z, hne]]
  exact one_ne_zero

/-- Algebraic codimension `≥ 2`: over any integral domain `k` (in particular any `[Field k]`),
whenever `Φ.cones.Nonempty`, the height of `Φ.coxIrrelevantIdeal k` is at least `2`. -/
theorem two_le_height_coxIrrelevantIdeal (Φ : Fan i) (k : Type*) [CommRing k] [IsDomain k]
    (hne : Φ.cones.Nonempty) : 2 ≤ (Φ.coxIrrelevantIdeal k).height := by
  rw [Ideal.height_eq_inf_minimalPrimes]; refine le_iInf₂ fun J hJ ↦ ?_
  have : J.IsPrime := hJ.isPrime; have hle : Φ.coxIrrelevantIdeal k ≤ J := hJ.le
  let σbot : Φ.cones := ⟨⊥, Φ.bot_mem hne.some_mem⟩
  have hbot_mem := hle (Φ.coxConeMonomial_mem_coxIrrelevantIdeal k σbot)
  rw [coxConeMonomial_def] at hbot_mem
  obtain ⟨ρ₁, -, hX₁⟩ := hJ.isPrime.prod_mem_iff.1 hbot_mem
  have hρ₁_mem := hle (Φ.coxConeMonomial_mem_coxIrrelevantIdeal k ρ₁.toCone)
  rw [coxConeMonomial_def] at hρ₁_mem
  obtain ⟨ρ₂, hρ₂_compl, hX₂⟩ := hJ.isPrime.prod_mem_iff.1 hρ₁_mem
  have hne12 : ρ₂ ≠ ρ₁ := fun hEq ↦ (Φ.mem_complRayFinset ρ₁.toCone ρ₂).1 hρ₂_compl (hEq ▸ le_rfl)
  let P₁ : Ideal (MvPolynomial Φ.Ray k) := Ideal.span (MvPolynomial.X '' ({ρ₁} : Set Φ.Ray))
  let P₂ : Ideal (MvPolynomial Φ.Ray k) := Ideal.span (MvPolynomial.X '' ({ρ₁, ρ₂} : Set Φ.Ray))
  have _ : P₁.IsPrime := MvPolynomial.span_X_image_isPrime {ρ₁}
  have _ : P₂.IsPrime := MvPolynomial.span_X_image_isPrime {ρ₁, ρ₂}
  have hlt1 : (⊥ : Ideal (MvPolynomial Φ.Ray k)) < P₁ :=
    lt_of_le_of_ne bot_le fun hEq ↦ MvPolynomial.X_ne_zero ρ₁ <| by
      have hmem : (MvPolynomial.X ρ₁ : MvPolynomial Φ.Ray k) ∈ P₁ :=
        Ideal.subset_span (Set.mem_image_of_mem _ rfl)
      rw [← hEq, Ideal.mem_bot] at hmem; exact hmem
  have hlt2 : P₁ < P₂ := lt_of_le_of_ne
    (Ideal.span_mono (Set.image_mono fun _ h ↦ Or.inl (Set.mem_singleton_iff.1 h))) fun hEq ↦ by
      have hX2P : (MvPolynomial.X ρ₂ : MvPolynomial Φ.Ray k) ∈ P₂ :=
        Ideal.subset_span ⟨ρ₂, Or.inr rfl, rfl⟩
      rw [← hEq, MvPolynomial.mem_ideal_span_X_image] at hX2P
      obtain ⟨ν, hν, hsupp⟩ := hX2P (Finsupp.single ρ₂ 1) (by simp)
      rw [Set.mem_singleton_iff] at hν; subst hν; exact hsupp (Finsupp.single_eq_of_ne hne12.symm)
  have hP2J : P₂ ≤ J := Ideal.span_le.2 (by rintro _ ⟨_, rfl | rfl, rfl⟩ <;> assumption)
  have h1 : 1 ≤ P₁.height := by simpa using Ideal.height_add_one_le_of_lt_of_isPrime hlt1
  exact (add_le_add_left h1 1).trans <|
    (Ideal.height_add_one_le_of_lt_of_isPrime hlt2).trans (Ideal.height_mono hP2J)

/-- Rank-`1` criterion: if `Φ` is complete, `Nonempty Φ.Ray`, and
`Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) = 1`, then `Φ.coxIrrelevantLocus k = {0}` over any
integral domain `k` (in particular any `[Field k]`). -/
theorem IsComplete.coxIrrelevantLocus_eq_singleton_zero_of_finrank_eq_one {Φ : Fan i}
    (hcomp : Φ.IsComplete) [Nonempty Φ.Ray]
    (hrk : Module.finrank ℚ (ℚ ⊗[ℤ] Φ.ToricClassGroup) = 1)
    (k : Type*) [CommRing k] [IsDomain k] :
    Φ.coxIrrelevantLocus k = {0} := by
  classical
  let _ := Fintype.ofFinite Φ.Ray
  have _ : FiniteDimensional ℝ V := Φ.lattice.finiteDimensional
  have hspan := hcomp.hasSpanningRays
  have hcard : Fintype.card Φ.Ray = Module.finrank ℝ V + 1 := by
    have hrn := Φ.finrank_rat_toricClassGroup_add_finrank_eq hspan
    rw [hrk, Φ.lattice.finrank_eq, Nat.card_eq_fintype_card] at hrn; omega
  have hno_all : ∀ σ : Φ.cones, ∃ ρ : Φ.Ray, ¬ ρ.toCone ≤ σ := fun σ ↦ by
    by_contra! hall; obtain ⟨ρ₀⟩ := ‹Nonempty Φ.Ray›
    have hv₀ : i (Φ.rayGenerator ρ₀) ∈ σ.val := hall ρ₀ (Φ.rayGenerator_mem ρ₀)
    obtain ⟨τ, hτ, hneg⟩ := Φ.isComplete_iff.1 hcomp (-i (Φ.rayGenerator ρ₀))
    have hτσ : (⟨τ, hτ⟩ : Φ.cones) ≤ σ := (Φ.forall_ray_le_iff_forall_le σ).1 hall ⟨τ, hτ⟩
    exact (Φ.isToricCone σ.property).salient (i (Φ.rayGenerator ρ₀)) hv₀
      (Φ.map_rayGenerator_ne_zero ρ₀) (hτσ hneg)
  let L : (Φ.Ray → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c ↦ ∑ ρ : Φ.Ray, c ρ • i (Φ.rayGenerator ρ)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hLsurj : LinearMap.range L = ⊤ := by
    rw [eq_top_iff, ← (Φ.hasSpanningRays_def).1 hspan, Submodule.span_le, Set.range_subset_iff]
    exact fun ρ ↦ ⟨Pi.single ρ 1, by simp [L, Pi.single_apply]⟩
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hLsurj, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hrn; omega
  obtain ⟨σsum, hσsum, hsum_mem⟩ := Φ.isComplete_iff.1 hcomp (-∑ ρ : Φ.Ray, i (Φ.rayGenerator ρ))
  obtain ⟨a, ha0, ha_eq⟩ := exists_nonneg_sum_rayGenerator (Φ.subset_support hσsum hsum_mem)
  let c₀ : Φ.Ray → ℝ := fun ρ ↦ a ρ + 1
  have hc₀_pos : ∀ ρ : Φ.Ray, 0 < c₀ ρ := fun ρ ↦ by have := ha0 ρ; dsimp [c₀]; linarith
  have hc₀_ker : c₀ ∈ LinearMap.ker L := by
    change ∑ ρ : Φ.Ray, (a ρ + 1) • i (Φ.rayGenerator ρ) = 0
    simp only [add_smul, one_smul, Finset.sum_add_distrib, ← ha_eq, neg_add_cancel]
  have hc₀_ne : (⟨c₀, hc₀_ker⟩ : LinearMap.ker L) ≠ 0 := by
    obtain ⟨ρ₀⟩ := ‹Nonempty Φ.Ray›; intro h0
    have hval : c₀ ρ₀ = 0 := congrFun (congrArg Subtype.val h0) ρ₀; linarith [hc₀_pos ρ₀]
  have hker_span : Submodule.span ℝ {⟨c₀, hc₀_ker⟩} = (⊤ : Submodule ℝ (LinearMap.ker L)) :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hc₀_ne).trans hker_dim.symm)
  ext z; rw [Set.mem_singleton_iff, mem_coxIrrelevantLocus_iff_forall_cone_exists_ray]
  refine ⟨fun hz ↦ funext fun ρ₀ ↦ ?_, fun h σ ↦ ?_⟩
  · obtain ⟨σ, hσ, hneg_mem⟩ := Φ.isComplete_iff.1 hcomp (-i (Φ.rayGenerator ρ₀))
    obtain ⟨b, hb0, hb_out, hbeq⟩ := exists_nonneg_sum_of_mem_cone ⟨σ, hσ⟩ hneg_mem
    let d : Φ.Ray → ℝ := fun ρ ↦ b ρ + if ρ = ρ₀ then 1 else 0
    have hd_ker : d ∈ LinearMap.ker L := by
      change ∑ ρ : Φ.Ray, (b ρ + if ρ = ρ₀ then 1 else 0) • i (Φ.rayGenerator ρ) = 0
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← hbeq, neg_add_cancel]
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
      (hker_span.symm ▸ Submodule.mem_top : (⟨d, hd_ker⟩ : LinearMap.ker L) ∈ _)
    have ht_fun : ∀ ρ : Φ.Ray, t * c₀ ρ = d ρ := fun ρ ↦ congrFun (congrArg Subtype.val ht) ρ
    have ht_pos : 0 < t := by
      have hρ₀ := ht_fun ρ₀; have hd0 : 1 ≤ d ρ₀ := by have := hb0 ρ₀; simp [d]; linarith
      exact pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (by linarith)) (hc₀_pos ρ₀).le
    have hle_other : ∀ ρ : Φ.Ray, ρ ≠ ρ₀ → ρ.toCone ≤ ⟨σ, hσ⟩ := fun ρ hne ↦ by
      by_contra hnot
      have hd_zero : d ρ = 0 := by simp [d, hb_out ρ hnot, hne]
      linarith [ht_fun ρ, mul_pos ht_pos (hc₀_pos ρ)]
    obtain ⟨ν, hνnot, hzν⟩ := hz ⟨σ, hσ⟩
    obtain rfl : ν = ρ₀ := by_contra fun hne ↦ hνnot (hle_other ν hne); exact hzν
  · subst h; obtain ⟨ρ, hρ⟩ := hno_all σ; exact ⟨ρ, hρ, rfl⟩

end CoxGroupAndIrrelevantLocus

end TauCeti.Toric.Fan
