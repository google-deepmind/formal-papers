module

public import PaperLib.AlgebraicGeometry.Toric.InvariantDivisor
public import PaperLib.Geometry.Toric.PlanarCone
public import PaperLib.Geometry.Toric.SimplicialCone
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision

import PaperLib.Geometry.Toric.LatticeConeChain
import TauCeti.Geometry.Convex.Cone.Face.Basic

/-!
# Complete Planar Toric Fans, Fake Toric Projective Planes, and Toric Contractions

Two-dimensional complete cyclic toric fans on `intCastVec : (Fin 2 → ℤ) →+ (Fin 2 → ℝ)`, fake toric
projective planes, opposite-ray projections to `projectiveLineFan`, and ray-deletion subdivisions
onto coarser complete planar fans and fake toric projective planes, built directly on
`TauCeti.Toric.Fan`, `TauCeti.Toric.FanHom`, and `TauCeti.Toric.Fan.IsSubdivision`.

## Main declarations

- **Cyclic indexing & two-ray regularity**: `cyclicNext`, `cyclicPrev`, `finTwoDet_mul_finTwoDet`,
  `isIntegralLattice_intCastVec`, `isSimplicialCone_planarTwoRayCone`,
  `isRegularCone_planarTwoRayCone_iff`, `planarTwoRayCone_inf_eq_bot_of_separating`.
- **Cyclic complete planar fans**: `planarCyclicMaxCone`, `IsCyclicPlanarFanRays`,
  `isCyclicPlanarFanRays_of_nonadjacent_disjoint`, `isCyclicPlanarFanRays_iff_nonadjacent_disjoint`,
  `IsCyclicPlanarFanRays.injective`, `IsCyclicPlanarFanRays.nonadjacent_inf_eq_bot`,
  `IsCyclicPlanarFanRays.notMem_cone_of_ne`, `planarCyclicFan`, `isComplete_planarCyclicFan`,
  `isSimplicial_planarCyclicFan`, `isRegular_planarCyclicFan_iff`, `planarCyclicFanRay`,
  `planarCyclicFanRayEquiv`, `rayGenerator_planarCyclicFanRayEquiv`, `card_ray_planarCyclicFan`.
- **Fake toric projective planes**: `IsFakeProjPlaneRays`,
  `IsFakeProjPlaneRays.isCyclicPlanarFanRays`, `fakeProjPlaneFan`, `isComplete_fakeProjPlaneFan`,
  `isSimplicial_fakeProjPlaneFan`, `isRegular_fakeProjPlaneFan_iff`,
  `isRegular_fakeProjPlaneFan_iff_exists_det_natAbs_eq_one`,
  `finrank_rat_toricClassGroup_fakeProjPlaneFan`.
- **Toric morphisms & witnesses**: `oppositeRayQuotHom`, `oppositeRayQuotHom_surjective`,
  `oppositeRayRealMap`, `planarCyclicFan.toProjectiveLineFanHom`,
  `planarCyclicFan.isSubdivision_of_subset`, `planarCyclicFan.isSubdivision_fakeProjPlaneFan`,
  `stdProjPlaneRays`, `singularFakeProjPlaneRays`, `p1ProdP1Rays`, `p1ProdP1ToProjectiveLine`,
  `hirzebruchOneRays`, `hirzebruchOneToProjectiveLine`, `hirzebruchOne_isSubdivision_stdProjPlane`.

## References

* Alessio Cela, Carl Lian, *A Brill-Noether Theorem for (toric) surfaces*, arXiv:2503.18905
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped TensorProduct

namespace TauCeti.Toric

/-! ### 1. Cyclic Indexing, Planar Grassmann–Plücker Identity, and Two-Ray Regularity -/

section CyclicAndPlanarCone

/-- Cyclic successor `i ↦ (i + 1) mod c` on `Fin c`, avoiding a `[NeZero c]` typeclass binder. -/
def cyclicNext {c : ℕ} (i : Fin c) : Fin c :=
  ⟨(i.val + 1) % c, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))⟩

@[simp, grind =] theorem cyclicNext_val {c : ℕ} (i : Fin c) :
    (cyclicNext i).val = (i.val + 1) % c := (rfl)

/-- Cyclic predecessor `i ↦ (i + c - 1) mod c` on `Fin c`. -/
def cyclicPrev {c : ℕ} (i : Fin c) : Fin c :=
  ⟨(i.val + c - 1) % c, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0))⟩

@[simp, grind =] theorem cyclicPrev_val {c : ℕ} (i : Fin c) :
    (cyclicPrev i).val = (i.val + c - 1) % c := (rfl)

@[simp] theorem cyclicNext_cyclicPrev {c : ℕ} (i : Fin c) : cyclicNext (cyclicPrev i) = i := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  ext; simp only [cyclicNext_val, cyclicPrev_val]
  by_cases hi : i.val = 0
  · rw [hi, zero_add, Nat.mod_eq_of_lt (by omega : c - 1 < c), Nat.sub_add_cancel hc, Nat.mod_self]
  · rw [show i.val + c - 1 = (i.val - 1) + c by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < c), Nat.sub_add_cancel (by omega : 1 ≤ i.val),
      Nat.mod_eq_of_lt i.isLt]

@[simp] theorem cyclicPrev_cyclicNext {c : ℕ} (i : Fin c) : cyclicPrev (cyclicNext i) = i := by
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; exact i.elim0)
  ext; simp only [cyclicNext_val, cyclicPrev_val]
  by_cases hi : i.val + 1 < c
  · rw [Nat.mod_eq_of_lt hi, show i.val + 1 + c - 1 = i.val + c by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt i.isLt]
  · rw [show i.val + 1 = c by omega, Nat.mod_self, zero_add,
      Nat.mod_eq_of_lt (by omega : c - 1 < c)]; omega

/-- `cyclicNext` is injective on `Fin c`. -/
theorem cyclicNext_injective {c : ℕ} : Function.Injective (cyclicNext (c := c)) :=
  Function.LeftInverse.injective cyclicPrev_cyclicNext

/-- When `2 ≤ c`, `cyclicNext i ≠ i`. -/
theorem cyclicNext_ne_self {c : ℕ} (hc : 2 ≤ c) (i : Fin c) : cyclicNext i ≠ i := by
  intro h; have hv := congrArg Fin.val h; rw [cyclicNext_val] at hv
  by_cases hi : i.val + 1 < c
  · rw [Nat.mod_eq_of_lt hi] at hv; omega
  · rw [show i.val + 1 = c by omega, Nat.mod_self] at hv; omega

/-- **Planar Grassmann–Plücker identity**:
`det(a, b) * det(u, v) = det(a, v) * det(u, b) - det(a, u) * det(v, b)`. -/
theorem finTwoDet_mul_finTwoDet {R : Type*} [CommRing R] (a b u v : Fin 2 → R) :
    finTwoDet a b * finTwoDet u v =
      finTwoDet a v * finTwoDet u b - finTwoDet a u * finTwoDet v b := by
  simp only [finTwoDet_apply]; ring

/-- The standard embedding `intCastVec : (Fin d → ℤ) →+ (Fin d → ℝ)` is an integral lattice. -/
theorem isIntegralLattice_intCastVec (d : ℕ) : IsIntegralLattice (intCastVec (d := d)) := by
  rw [intCastVec_def]; exact isIntegralLattice_intCast d

private lemma linearIndependent_pair_of_finTwoDet_ne_zero {u v : Fin 2 → ℝ}
    (hdet : finTwoDet u v ≠ 0) : LinearIndependent ℝ ![u, v] := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hsum : a 0 • u + a 1 • v = 0 := by simpa [Fin.sum_univ_two] using ha
  have ha0 : a 0 = 0 := (mul_eq_zero.mp (by
    simpa [finTwoDet_add_left] using congrArg (fun z ↦ finTwoDet z v) hsum)).resolve_right hdet
  have ha1 : a 1 = 0 := (mul_eq_zero.mp (by
    simpa [finTwoDet_add_right] using congrArg (fun z ↦ finTwoDet u z) hsum)).resolve_right hdet
  intro k; fin_cases k <;> assumption

private lemma planarTwoRayCone_eq_hull_range_pair (u v : Fin 2 → ℝ) :
    planarTwoRayCone u v = PointedCone.hull ℝ (Set.range ![u, v]) := by
  rw [planarTwoRayCone_def]; congr 1; ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]; tauto

private lemma span_planarTwoRayCone_eq_top {u v : Fin 2 → ℝ} (hdet : finTwoDet u v ≠ 0) :
    Submodule.span ℝ (planarTwoRayCone u v : Set (Fin 2 → ℝ)) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  rw [show x = (finTwoDet x v / finTwoDet u v) • u + (finTwoDet u x / finTwoDet u v) • v by
    ext i; have hi := congrFun (finTwoDet_smul_eq u v x) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢; field_simp [hdet]; linarith]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (fst_mem_planarTwoRayCone u v)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (snd_mem_planarTwoRayCone u v)))

private lemma finrank_span_planarTwoRayCone {u v : Fin 2 → ℝ} (hdet : finTwoDet u v ≠ 0) :
    Module.finrank ℝ (Submodule.span ℝ (planarTwoRayCone u v : Set (Fin 2 → ℝ))) = 2 := by
  rw [span_planarTwoRayCone_eq_top hdet, finrank_top, Module.finrank_fin_fun]

/-- A non-degenerate planar two-ray lattice cone (`finTwoDet u v ≠ 0`) is simplicial. -/
theorem isSimplicialCone_planarTwoRayCone {u v : Fin 2 → ℤ} (hdet : finTwoDet u v ≠ 0) :
    IsSimplicialCone (intCastVec (d := 2)) (planarTwoRayCone (intCastVec u) (intCastVec v)) := by
  have hli := linearIndependent_pair_of_finTwoDet_ne_zero
    (by rw [finTwoDet_intCastVec]; exact_mod_cast hdet : finTwoDet (intCastVec u) _ ≠ 0)
  exact ⟨by rw [intCastVec_def]; exact isToricCone_planarTwoRayCone_of_det_ne_zero hdet,
    Set.range ![intCastVec u, intCastVec v], Set.finite_range _,
    (linearIndepOn_id_range_iff hli.injective).2 hli,
    (planarTwoRayCone_eq_hull_range_pair _ _).symm⟩

private lemma int_basis_of_finTwoDet_abs_eq_one {u v : Fin 2 → ℤ} (hdet : |finTwoDet u v| = 1) :
    ∃ b : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ), b 0 = u ∧ b 1 = v := by
  let sgn : ℤ := if finTwoDet u v = 1 then 1 else -1
  have hsgn : sgn * finTwoDet u v = 1 := by
    rcases (abs_eq (by positivity : (0 : ℤ) ≤ 1)).1 hdet with h | h <;> simp [sgn, h]
  have hsgn' : sgn * (u 0 * v 1 - u 1 * v 0) = 1 := by
    simpa only [finTwoDet_apply] using hsgn
  let f : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun a ↦ a 0 • u + a 1 • v
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul]; abel
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  let g : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) :=
    { toFun := fun x ↦ ![sgn * finTwoDet x v, sgn * finTwoDet u x]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [finTwoDet_add_left, finTwoDet_add_right, mul_add]
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · change sgn * finTwoDet (c • x) v = c * (sgn * finTwoDet x v)
          simp only [finTwoDet_apply, Pi.smul_apply, smul_eq_mul]; ring
        · change sgn * finTwoDet u (c • x) = c * (sgn * finTwoDet u x)
          simp only [finTwoDet_apply, Pi.smul_apply, smul_eq_mul]; ring }
  have hfg : ∀ x, f (g x) = x := fun x ↦ by
    have hc := congrArg (sgn • ·) (finTwoDet_smul_eq u v x)
    rw [smul_smul, hsgn, one_smul, smul_add, smul_smul, smul_smul] at hc; simpa [f, g] using hc.symm
  have hgf : ∀ a, g (f a) = a := fun a ↦ by
    ext i; fin_cases i
    · change sgn * finTwoDet (a 0 • u + a 1 • v) v = a 0
      simp only [finTwoDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a 0 * hsgn'
    · change sgn * finTwoDet u (a 0 • u + a 1 • v) = a 1
      simp only [finTwoDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a 1 * hsgn'
  exact ⟨(Pi.basisFun ℤ (Fin 2)).map
    (LinearEquiv.ofLinearMap f g (LinearMap.ext hfg) (LinearMap.ext hgf)),
    by ext i; simp [f], by ext i; simp [f]⟩

/-- For primitive `u, v : Fin 2 → ℤ` with `finTwoDet u v ≠ 0`, `planarTwoRayCone` is regular
iff `|finTwoDet u v| = 1`. -/
theorem isRegularCone_planarTwoRayCone_iff {u v : Fin 2 → ℤ}
    (hu : IsPrimitive u) (hv : IsPrimitive v) (hdet : finTwoDet u v ≠ 0) :
    IsRegularCone (intCastVec (d := 2)) (planarTwoRayCone (intCastVec u) (intCastVec v)) ↔
      |finTwoDet u v| = 1 := by
  have hdetR : finTwoDet (intCastVec u) (intCastVec v) ≠ 0 := by
    rw [finTwoDet_intCastVec]; exact_mod_cast hdet
  have hi := isIntegralLattice_intCastVec 2
  have hli := linearIndependent_pair_of_finTwoDet_ne_zero hdetR
  have hcone := planarTwoRayCone_eq_hull_range_pair (intCastVec u) (intCastVec v)
  let e := toricRayEquivOfLinearIndependent ![intCastVec u, intCastVec v] hli hcone
  have htoric : IsToricCone (intCastVec (d := 2))
      (planarTwoRayCone (intCastVec u) (intCastVec v)) := by
    rw [intCastVec_def]; exact isToricCone_planarTwoRayCone_of_det_ne_zero hdet
  have hprim (ρ : ToricRay (planarTwoRayCone (intCastVec u) (intCastVec v))) :
      primitiveGenerator hi htoric ρ = ![u, v] (e ρ) := by
    have himg : intCastVec (![u, v] (e ρ)) = ![intCastVec u, intCastVec v] (e ρ) := by
      rcases Fin.exists_fin_two.1 ⟨e ρ, rfl⟩ with hk | hk <;> simp [hk]
    have hmem := himg ▸ (apply_mem_iff_toricRayEquivOfLinearIndependent _ hli hcone ρ (e ρ)).2 rfl
    have hpr : IsPrimitive (![u, v] (e ρ)) := by
      rcases Fin.exists_fin_two.1 ⟨e ρ, rfl⟩ with hk | hk <;> simp [hk, hu, hv]
    exact ((isPrimitiveGenerator_iff.2 ⟨hmem, hpr⟩).eq_primitiveGenerator hi htoric).symm
  constructor
  · intro hreg
    have hsub := ((isSimplicialCone_planarTwoRayCone hdet).coneMultiplicity_eq_one_iff hi).1
      (hreg.coneMultiplicity_eq_one hi)
    have hcone_top : coneSublattice (intCastVec (d := 2))
        (planarTwoRayCone (intCastVec u) (intCastVec v)) = ⊤ :=
      eq_top_iff.2 fun _ _ ↦ by
        rw [mem_coneSublattice, span_planarTwoRayCone_eq_top hdetR]; trivial
    rw [hcone_top] at hsub
    let C : LatticeCone 2 2 :=
      { vec := ![u, v]
        primitive := fun k ↦ by fin_cases k <;> assumption }
    have hCsub : C.sublattice = ⊤ := by
      rw [← hsub, LatticeCone.sublattice_def, raySublattice_def]; congr 1; ext w
      simp only [Set.mem_range, hprim]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨e.symm k, by simpa using hk⟩, fun ⟨ρ, hρ⟩ ↦ ⟨e ρ, hρ⟩⟩
    have hCdet : C.det = finTwoDet u v := by
      rw [LatticeCone.det_def, Matrix.det_fin_two, finTwoDet_apply]
      simp only [C, LatticeCone.generatorMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    have hns := ((LatticeCone.isNonsingular_tfae
      (by rw [LatticeCone.isNondegenerate_iff, hCdet]; exact hdet)).out 1 3).2 hCsub
    rwa [LatticeCone.isNonsingular_iff, hCdet] at hns
  · intro habs; obtain ⟨b, hb0, hb1⟩ := int_basis_of_finTwoDet_abs_eq_one habs
    rw [show planarTwoRayCone (intCastVec u) (intCastVec v) =
        PointedCone.hull ℝ (intCastVec '' (b '' Set.univ)) by
      rw [planarTwoRayCone_def]; congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.image_univ, Set.mem_image,
        Set.mem_range, Fin.exists_fin_two, hb0, hb1]
      exact ⟨fun hx ↦ hx.elim (fun h ↦ ⟨u, Or.inl rfl, h.symm⟩) (fun h ↦ ⟨v, Or.inr rfl, h.symm⟩),
        fun ⟨_, hy, hyx⟩ ↦ hy.elim (fun h ↦ Or.inl (h ▸ hyx.symm))
          (fun h ↦ Or.inr (h ▸ hyx.symm))⟩]
    exact isRegularCone_hull_image_basis hi b Set.univ

private lemma hull_singleton_eq_iff_eq_of_isPrimitive {u v : Fin 2 → ℤ}
    (hu : IsPrimitive u) (hv : IsPrimitive v) :
    PointedCone.hull ℝ {intCastVec u} = PointedCone.hull ℝ {intCastVec v} ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  obtain ⟨t, ht, htu⟩ := PointedCone.mem_hull_singleton.mp
    (h ▸ PointedCone.subset_hull (by simp) : intCastVec u ∈ PointedCone.hull ℝ {intCastVec v})
  have htpos : 0 < t := lt_of_le_of_ne ht fun h0 ↦
    hu.ne_zero (intCastVec_eq_zero_iff.mp (by rw [← htu, ← h0, zero_smul]))
  obtain ⟨f, hf⟩ := isPrimitive_def.1 hv
  have hfR : (f u : ℝ) = t := by
    have h1 := congrArg ((isIntegralLattice_intCastVec 2).realCharacter f.toAddMonoidHom) htu
    rw [map_smul, smul_eq_mul, IsIntegralLattice.realCharacter_apply,
      IsIntegralLattice.realCharacter_apply] at h1
    change t * (f v : ℝ) = (f u : ℝ) at h1; rw [hf, Int.cast_one, mul_one] at h1; exact h1.symm
  have hveq : u = (f u) • v := intCastVec_injective (by rw [intCastVec_zsmul, hfR, htu])
  exact hu.eq_of_pos_zsmul_eq hv zero_lt_one
    (by exact_mod_cast (hfR.symm ▸ htpos : (0 : ℝ) < (f u : ℝ))) (by simpa using hveq)

/-- Separating-functional criterion: if `det(w, u₁), det(w, v₁) ≤ 0 ≤ det(w, u₂), det(w, v₂)` with
both inequalities strict on at least one side, then `cone(u₁, v₁) ⊓ cone(u₂, v₂) = ⊥`. -/
theorem planarTwoRayCone_inf_eq_bot_of_separating {u₁ v₁ u₂ v₂ : Fin 2 → ℤ} (w : Fin 2 → ℤ)
    (h1u : finTwoDet w u₁ ≤ 0) (h1v : finTwoDet w v₁ ≤ 0)
    (h2u : 0 ≤ finTwoDet w u₂) (h2v : 0 ≤ finTwoDet w v₂)
    (hstrict : (finTwoDet w u₁ < 0 ∧ finTwoDet w v₁ < 0) ∨
      (0 < finTwoDet w u₂ ∧ 0 < finTwoDet w v₂)) :
    planarTwoRayCone (intCastVec u₁) (intCastVec v₁) ⊓
      planarTwoRayCone (intCastVec u₂) (intCastVec v₂) = ⊥ := by
  apply le_antisymm _ bot_le; intro x ⟨hx1, hx2⟩; rw [Submodule.mem_bot]
  obtain ⟨s₁, t₁, hs₁, ht₁, hxe1⟩ := mem_planarTwoRayCone_iff_exists.mp hx1
  obtain ⟨s₂, t₂, hs₂, ht₂, hxe2⟩ := mem_planarTwoRayCone_iff_exists.mp hx2
  have hdet_eq (a b : Fin 2 → ℤ) (s t : ℝ) (hx : x = s • intCastVec a + t • intCastVec b) :
      finTwoDet (intCastVec w) x =
        s * ((finTwoDet w a : ℤ) : ℝ) + t * ((finTwoDet w b : ℤ) : ℝ) := by
    rw [hx, finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right,
      finTwoDet_intCastVec, finTwoDet_intCastVec]
  have hwx1 := hdet_eq u₁ v₁ s₁ t₁ hxe1; have hwx2 := hdet_eq u₂ v₂ s₂ t₂ hxe2
  have : ((finTwoDet w u₁ : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr h1u
  have : ((finTwoDet w v₁ : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr h1v
  have : (0 : ℝ) ≤ ((finTwoDet w u₂ : ℤ) : ℝ) := Int.cast_nonneg h2u
  have : (0 : ℝ) ≤ ((finTwoDet w v₂ : ℤ) : ℝ) := Int.cast_nonneg h2v
  have hwx0 : finTwoDet (intCastVec w) x = 0 :=
    le_antisymm (by rw [hwx1]; nlinarith) (by rw [hwx2]; nlinarith)
  rcases hstrict with ⟨hu1, hv1⟩ | ⟨hu2, hv2⟩
  · have : ((finTwoDet w u₁ : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr hu1
    have : ((finTwoDet w v₁ : ℤ) : ℝ) < 0 := Int.cast_lt_zero.mpr hv1
    simp [hxe1, show s₁ = 0 by nlinarith, show t₁ = 0 by nlinarith]
  · have : (0 : ℝ) < ((finTwoDet w u₂ : ℤ) : ℝ) := Int.cast_pos.mpr hu2
    have : (0 : ℝ) < ((finTwoDet w v₂ : ℤ) : ℝ) := Int.cast_pos.mpr hv2
    simp [hxe2, show s₂ = 0 by nlinarith, show t₂ = 0 by nlinarith]

end CyclicAndPlanarCone

/-! ### 2. Cyclic Complete Planar Fans -/

section PlanarCyclicFan

/-- The maximal two-dimensional cone `σ_i = cone(r i, r (cyclicNext i))`. -/
noncomputable def planarCyclicMaxCone {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i : Fin c) :
    PointedCone ℝ (Fin 2 → ℝ) :=
  planarTwoRayCone (intCastVec (r i)) (intCastVec (r (cyclicNext i)))

theorem planarCyclicMaxCone_def {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) (i : Fin c) :
    planarCyclicMaxCone r i =
      planarTwoRayCone (intCastVec (r i)) (intCastVec (r (cyclicNext i))) := (rfl)

/-- A cyclic complete planar fan ray system `r : Fin c → (Fin 2 → ℤ)`: `3 ≤ c`, injective,
primitive, strictly counter-clockwise adjacent cones covering `ℝ²` and meeting along faces. -/
def IsCyclicPlanarFanRays {c : ℕ} (r : Fin c → (Fin 2 → ℤ)) : Prop :=
  3 ≤ c ∧ Function.Injective r ∧ (∀ i : Fin c, IsPrimitive (r i)) ∧
    (∀ i : Fin c, 0 < finTwoDet (r i) (r (cyclicNext i))) ∧
    (∀ x : Fin 2 → ℝ, ∃ i : Fin c, x ∈ planarCyclicMaxCone r i) ∧
    (∀ i j : Fin c, (planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j).IsFaceOf
      (planarCyclicMaxCone r i))

@[simp, grind =] theorem isCyclicPlanarFanRays_iff {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} :
    IsCyclicPlanarFanRays r ↔
      3 ≤ c ∧ Function.Injective r ∧ (∀ i : Fin c, IsPrimitive (r i)) ∧
      (∀ i : Fin c, 0 < finTwoDet (r i) (r (cyclicNext i))) ∧
      (∀ x : Fin 2 → ℝ, ∃ i : Fin c, x ∈ planarCyclicMaxCone r i) ∧
      (∀ i j : Fin c, (planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j).IsFaceOf
        (planarCyclicMaxCone r i)) := Iff.rfl

/-- Constructor for `IsCyclicPlanarFanRays` from `3 ≤ c`, primitivity, positive adjacent
determinants, completeness, and trivial non-adjacent intersections. -/
theorem isCyclicPlanarFanRays_of_nonadjacent_disjoint {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (hc : 3 ≤ c) (hprim : ∀ i : Fin c, IsPrimitive (r i))
    (hdet : ∀ i : Fin c, 0 < finTwoDet (r i) (r (cyclicNext i)))
    (hcov : ∀ x : Fin 2 → ℝ, ∃ i : Fin c, x ∈ planarCyclicMaxCone r i)
    (hdisj : ∀ i j : Fin c, j ≠ i → j ≠ cyclicNext i → i ≠ cyclicNext j →
      planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j = ⊥) :
    IsCyclicPlanarFanRays r := by
  have hinj : Function.Injective r := by
    intro i j hij; by_contra hne
    by_cases hjn : j = cyclicNext i
    · have h0 := hdet i; rw [← hjn, ← hij, finTwoDet_self] at h0; omega
    · by_cases hin : i = cyclicNext j
      · have h0 := hdet j; rw [← hin, hij, finTwoDet_self] at h0; omega
      · have hmem : intCastVec (r i) ∈ planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j :=
          ⟨fst_mem_planarTwoRayCone _ _, hij ▸ fst_mem_planarTwoRayCone _ _⟩
        rw [hdisj i j (Ne.symm hne) hjn hin, Submodule.mem_bot, intCastVec_eq_zero_iff] at hmem
        exact (hprim i).ne_zero hmem
  refine ⟨hc, hinj, hprim, hdet, hcov, fun i j ↦ ?_⟩
  have hdetR (k : Fin c) : 0 < finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast hdet k
  by_cases hji : j = i
  · subst hji; rw [inf_idem]
  · by_cases hjn : j = cyclicNext i
    · subst hjn
      rw [planarCyclicMaxCone_def, planarCyclicMaxCone_def,
        planarTwoRayCone_inf_eq_ray (hdetR i) (hdetR (cyclicNext i))]
      exact hull_singleton_snd_isFaceOf_planarTwoRayCone (hdetR i).ne'
    · by_cases hin : i = cyclicNext j
      · subst hin
        rw [inf_comm, planarCyclicMaxCone_def, planarCyclicMaxCone_def,
          planarTwoRayCone_inf_eq_ray (hdetR j) (hdetR (cyclicNext j))]
        exact hull_singleton_fst_isFaceOf_planarTwoRayCone (hdetR (cyclicNext j)).ne'
      · rw [hdisj i j hji hjn hin, planarCyclicMaxCone_def]
        exact (salient_planarTwoRayCone_of_det_ne_zero (hdetR i).ne').bot_isFaceOf

section CyclicFanProps

variable {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}

/-- The ray indexing `r : Fin c → (Fin 2 → ℤ)` of a cyclic planar fan is injective. -/
theorem IsCyclicPlanarFanRays.injective (h : IsCyclicPlanarFanRays r) : Function.Injective r :=
  h.2.1

/-- Every ray vector of a cyclic planar fan is primitive. -/
theorem IsCyclicPlanarFanRays.isPrimitive (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    IsPrimitive (r i) := h.2.2.1 i

/-- Adjacent rays of a cyclic planar fan have strictly positive determinant. -/
theorem IsCyclicPlanarFanRays.det_pos (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    0 < finTwoDet (r i) (r (cyclicNext i)) := h.2.2.2.1 i

/-- Non-adjacent maximal cones of a cyclic planar fan meet only at `⊥`. -/
theorem IsCyclicPlanarFanRays.nonadjacent_inf_eq_bot (h : IsCyclicPlanarFanRays r)
    {i j : Fin c} (hji : j ≠ i) (hjn : j ≠ cyclicNext i) (hin : i ≠ cyclicNext j) :
    planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j = ⊥ := by
  have hdetR (k : Fin c) : 0 < finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) := by
    rw [finTwoDet_intCastVec]; exact_mod_cast h.2.2.2.1 k
  have hface_j : (planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j).IsFaceOf
      (planarCyclicMaxCone r j) := by rw [inf_comm]; exact h.2.2.2.2.2 j i
  have hray_in_cone {m k : Fin c}
      (hfk : (PointedCone.hull ℝ {intCastVec (r m)}).IsFaceOf (planarCyclicMaxCone r k)) :
      m = k ∨ m = cyclicNext k := by
    rcases (isFaceOf_planarTwoRayCone_iff (hdetR k).ne').1 hfk with h0 | h1 | h2 | h3
    · exfalso
      have h0' : intCastVec (r m) ∈ (⊥ : PointedCone ℝ (Fin 2 → ℝ)) :=
        h0 ▸ PointedCone.subset_hull (by simp)
      rw [Submodule.mem_bot, intCastVec_eq_zero_iff] at h0'; exact (h.2.2.1 m).ne_zero h0'
    · exact Or.inl (h.injective ((hull_singleton_eq_iff_eq_of_isPrimitive
        (h.2.2.1 m) (h.2.2.1 k)).1 h1))
    · exact Or.inr (h.injective ((hull_singleton_eq_iff_eq_of_isPrimitive
        (h.2.2.1 m) (h.2.2.1 (cyclicNext k))).1 h2))
    · exfalso
      have h1d := PointedCone.finrank_span_coe_hull_singleton (R := ℝ)
        (mt intCastVec_eq_zero_iff.mp (h.2.2.1 m).ne_zero)
      rw [h3, finrank_span_planarTwoRayCone (hdetR k).ne'] at h1d; omega
  rcases (isFaceOf_planarTwoRayCone_iff (hdetR i).ne').1 (h.2.2.2.2.2 i j) with
    hbot | hfst | hsnd | hfull
  · exact hbot
  · exfalso; rw [hfst] at hface_j
    rcases hray_in_cone hface_j with rfl | rfl <;> [exact hji rfl; exact hin rfl]
  · exfalso; rw [hsnd] at hface_j
    rcases hray_in_cone hface_j with heq | heq
    · exact hjn heq.symm
    · exact hji (cyclicNext_injective heq).symm
  · exfalso; rw [hfull] at hface_j
    rcases hray_in_cone ((hull_singleton_fst_isFaceOf_planarTwoRayCone
      (hdetR i).ne').trans hface_j) with rfl | rfl <;> [exact hji rfl; exact hin rfl]

/-- Equivalent characterization of `IsCyclicPlanarFanRays` via trivial non-adjacent
intersections. -/
theorem isCyclicPlanarFanRays_iff_nonadjacent_disjoint :
    IsCyclicPlanarFanRays r ↔
      3 ≤ c ∧ (∀ i : Fin c, IsPrimitive (r i)) ∧
      (∀ i : Fin c, 0 < finTwoDet (r i) (r (cyclicNext i))) ∧
      (∀ x : Fin 2 → ℝ, ∃ i : Fin c, x ∈ planarCyclicMaxCone r i) ∧
      (∀ i j : Fin c, j ≠ i → j ≠ cyclicNext i → i ≠ cyclicNext j →
        planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j = ⊥) :=
  ⟨fun h ↦ ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, fun _ _ ↦ h.nonadjacent_inf_eq_bot⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ isCyclicPlanarFanRays_of_nonadjacent_disjoint h1 h2 h3 h4 h5⟩

/-- If `k ≠ i` and `k ≠ cyclicNext i`, then `intCastVec (r k) ∉ planarCyclicMaxCone r i`. -/
theorem IsCyclicPlanarFanRays.notMem_cone_of_ne (h : IsCyclicPlanarFanRays r)
    {i k : Fin c} (hki : k ≠ i) (hkn : k ≠ cyclicNext i) :
    intCastVec (r k) ∉ planarCyclicMaxCone r i := by
  intro hmem
  by_cases hik : i = cyclicNext k
  · have hdetR (m : Fin c) :
        0 < finTwoDet (intCastVec (r m)) (intCastVec (r (cyclicNext m))) := by
      rw [finTwoDet_intCastVec]; exact_mod_cast h.2.2.2.1 m
    have hinf : planarCyclicMaxCone r k ⊓ planarCyclicMaxCone r i =
        PointedCone.hull ℝ {intCastVec (r i)} := by
      rw [planarCyclicMaxCone_def, planarCyclicMaxCone_def, hik]
      exact planarTwoRayCone_inf_eq_ray (hdetR k) (hdetR (cyclicNext k))
    obtain ⟨t, _, ht⟩ := PointedCone.mem_hull_singleton.mp
      (hinf ▸ ⟨fst_mem_planarTwoRayCone _ _, hmem⟩ :
        intCastVec (r k) ∈ PointedCone.hull ℝ {intCastVec (r i)})
    have h0 : finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) = 0 := by
      rw [← hik, ← ht, finTwoDet_smul_left, finTwoDet_self, mul_zero]
    linarith [hdetR k]
  · have hkin : intCastVec (r k) ∈ planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r k :=
      ⟨hmem, fst_mem_planarTwoRayCone _ _⟩
    rw [h.nonadjacent_inf_eq_bot hki hkn hik, Submodule.mem_bot, intCastVec_eq_zero_iff] at hkin
    exact (h.2.2.1 k).ne_zero hkin

/-- The genuine `TauCeti.Toric.Fan (intCastVec (d := 2))` generated by `planarCyclicMaxCone r`. -/
noncomputable def planarCyclicFan (h : IsCyclicPlanarFanRays r) : Fan (intCastVec (d := 2)) :=
  Fan.ofCones (isIntegralLattice_intCastVec 2) (Set.range (planarCyclicMaxCone r))
    (Set.finite_range _)
    (by rintro _ ⟨i, rfl⟩; rw [intCastVec_def]
        exact isToricCone_planarTwoRayCone_of_det_ne_zero (h.2.2.2.1 i).ne')
    (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact h.2.2.2.2.2 i j)

theorem planarCyclicFan_def (h : IsCyclicPlanarFanRays r) :
    planarCyclicFan h =
      Fan.ofCones (isIntegralLattice_intCastVec 2) (Set.range (planarCyclicMaxCone r))
        (Set.finite_range _)
        (by rintro _ ⟨i, rfl⟩; rw [intCastVec_def]
            exact isToricCone_planarTwoRayCone_of_det_ne_zero (h.2.2.2.1 i).ne')
        (by rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩; exact h.2.2.2.2.2 i j) := (rfl)

/-- A pointed cone belongs to `planarCyclicFan h` iff it is a face of some maximal cone `σ_i`. -/
@[simp, grind =] theorem mem_planarCyclicFan_cones (h : IsCyclicPlanarFanRays r)
    {τ : PointedCone ℝ (Fin 2 → ℝ)} :
    τ ∈ (planarCyclicFan h).cones ↔ ∃ i : Fin c, τ.IsFaceOf (planarCyclicMaxCone r i) := by
  rw [planarCyclicFan_def, Fan.mem_ofCones_cones]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩,
    fun ⟨i, hi⟩ ↦ ⟨planarCyclicMaxCone r i, ⟨i, rfl⟩, hi⟩⟩

/-- Every maximal cone `planarCyclicMaxCone r i` belongs to `planarCyclicFan h`. -/
theorem planarCyclicMaxCone_mem_planarCyclicFan (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    planarCyclicMaxCone r i ∈ (planarCyclicFan h).cones :=
  (mem_planarCyclicFan_cones h).2 ⟨i, PointedCone.IsFaceOf.refl _⟩

/-- Every single ray `ℝ≥0 · intCastVec (r i)` belongs to `planarCyclicFan h`. -/
theorem hull_ray_mem_planarCyclicFan (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    PointedCone.hull ℝ {intCastVec (r i)} ∈ (planarCyclicFan h).cones :=
  (mem_planarCyclicFan_cones h).2 ⟨i, hull_singleton_fst_isFaceOf_planarTwoRayCone
    (by rw [finTwoDet_intCastVec]; exact_mod_cast (h.2.2.2.1 i).ne')⟩

/-- Every cone of `planarCyclicFan h` is either `⊥`, a ray `ℝ≥0 · r_i`, or a maximal cone `σ_i`. -/
theorem mem_planarCyclicFan_cones_iff_cases (h : IsCyclicPlanarFanRays r)
    {τ : PointedCone ℝ (Fin 2 → ℝ)} :
    τ ∈ (planarCyclicFan h).cones ↔
      τ = ⊥ ∨ (∃ i : Fin c, τ = PointedCone.hull ℝ {intCastVec (r i)}) ∨
        (∃ i : Fin c, τ = planarCyclicMaxCone r i) := by
  rw [mem_planarCyclicFan_cones h]; constructor
  · rintro ⟨i, hi⟩
    have hdetR : finTwoDet (intCastVec (r i)) (intCastVec (r (cyclicNext i))) ≠ 0 := by
      rw [finTwoDet_intCastVec]; exact_mod_cast (h.2.2.2.1 i).ne'
    rcases (isFaceOf_planarTwoRayCone_iff hdetR).1 hi with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inl ⟨cyclicNext i, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)
  · rintro (rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    · let i0 : Fin c := ⟨0, by linarith [h.1]⟩
      exact ⟨i0, (salient_planarTwoRayCone_of_det_ne_zero
        (by rw [finTwoDet_intCastVec]; exact_mod_cast (h.2.2.2.1 i0).ne')).bot_isFaceOf⟩
    · exact (mem_planarCyclicFan_cones h).1 (hull_ray_mem_planarCyclicFan h i)
    · exact ⟨i, PointedCone.IsFaceOf.refl _⟩

/-- Every cyclic planar fan is complete. -/
theorem isComplete_planarCyclicFan (h : IsCyclicPlanarFanRays r) :
    (planarCyclicFan h).IsComplete := by
  rw [Fan.isComplete_iff]; intro x; obtain ⟨i, hi⟩ := h.2.2.2.2.1 x
  exact ⟨planarCyclicMaxCone r i, planarCyclicMaxCone_mem_planarCyclicFan h i, hi⟩

/-- Every cyclic planar fan is simplicial. -/
theorem isSimplicial_planarCyclicFan (h : IsCyclicPlanarFanRays r) :
    (planarCyclicFan h).IsSimplicial := by
  rw [planarCyclicFan_def, Fan.isSimplicial_ofCones_iff]
  rintro _ ⟨i, rfl⟩; exact isSimplicialCone_planarTwoRayCone (h.2.2.2.1 i).ne'

/-- A cyclic planar fan is regular (smooth) iff every adjacent cone determinant equals `1`. -/
theorem isRegular_planarCyclicFan_iff (h : IsCyclicPlanarFanRays r) :
    (planarCyclicFan h).IsRegular ↔ ∀ i : Fin c, finTwoDet (r i) (r (cyclicNext i)) = 1 := by
  rw [planarCyclicFan_def, Fan.isRegular_ofCones_iff]; constructor
  · intro hreg i
    have h1 := (isRegularCone_planarTwoRayCone_iff (h.2.2.1 i) (h.2.2.1 (cyclicNext i))
      (h.2.2.2.1 i).ne').1 (hreg _ ⟨i, rfl⟩)
    rwa [abs_of_pos (h.2.2.2.1 i)] at h1
  · rintro h1 _ ⟨i, rfl⟩
    exact (isRegularCone_planarTwoRayCone_iff (h.2.2.1 i) (h.2.2.1 (cyclicNext i))
      (h.2.2.2.1 i).ne').2 (by rw [h1 i, abs_one])

/-- The `i`-th ray of `planarCyclicFan h` as an element of `(planarCyclicFan h).Ray`. -/
noncomputable def planarCyclicFanRay (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    (planarCyclicFan h).Ray :=
  ⟨⟨PointedCone.hull ℝ {intCastVec (r i)}, hull_ray_mem_planarCyclicFan h i⟩,
    PointedCone.finrank_span_coe_hull_singleton
      (mt intCastVec_eq_zero_iff.mp (h.2.2.1 i).ne_zero)⟩

@[simp, grind =] theorem toCone_planarCyclicFanRay (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    (planarCyclicFanRay h i).toCone.val = PointedCone.hull ℝ {intCastVec (r i)} := (rfl)

/-- The canonical primitive ray generator of `planarCyclicFanRay h i` is `r i`. -/
@[simp, grind =] theorem rayGenerator_planarCyclicFanRay (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    (planarCyclicFan h).rayGenerator (planarCyclicFanRay h i) = r i := by
  rw [Fan.rayGenerator_def]; symm
  refine (isPrimitiveGenerator_iff.2 ⟨?_, h.2.2.1 i⟩).eq_primitiveGenerator
    (planarCyclicFan h).lattice ((planarCyclicFan h).isToricCone
        (planarCyclicFanRay h i).toCone.property)
  change intCastVec (r i) ∈ ((planarCyclicFanRay h i).toToricRay (planarCyclicFan h)
    (planarCyclicFanRay h i).toCone le_rfl).toPointedCone
  rw [Fan.Ray.toPointedCone_toToricRay, toCone_planarCyclicFanRay]
  exact PointedCone.subset_hull (by simp)

/-- Canonical bijection `Fin c ≃ (planarCyclicFan h).Ray` sending `i ↦ ℝ≥0 · intCastVec (r i)`. -/
noncomputable def planarCyclicFanRayEquiv (h : IsCyclicPlanarFanRays r) :
    Fin c ≃ (planarCyclicFan h).Ray :=
  Equiv.ofBijective (planarCyclicFanRay h)
    ⟨fun i j hij ↦ h.injective (by
        simpa only [rayGenerator_planarCyclicFanRay] using
          congrArg (planarCyclicFan h).rayGenerator hij),
      fun ρ ↦ by
        rcases (mem_planarCyclicFan_cones_iff_cases h).1 ρ.toCone.property with
          hbot | ⟨i, hi⟩ | ⟨i, hi⟩
        · exact (Fan.Ray.toCone_ne_bot _ ρ hbot).elim
        · exact ⟨i, Subtype.ext (Subtype.ext hi.symm)⟩
        · exfalso; have h1 := ρ.finrank_span
          rw [hi, planarCyclicMaxCone_def, finrank_span_planarTwoRayCone
            (by rw [finTwoDet_intCastVec]; exact_mod_cast (h.2.2.2.1 i).ne')] at h1; omega⟩

@[simp, grind =] theorem toCone_planarCyclicFanRayEquiv (h : IsCyclicPlanarFanRays r) (i : Fin c) :
    (planarCyclicFanRayEquiv h i).toCone.val = PointedCone.hull ℝ {intCastVec (r i)} := (rfl)

/-- Under `planarCyclicFanRayEquiv h`, the primitive ray generator of the `i`-th ray is `r i`. -/
@[simp, grind =] theorem rayGenerator_planarCyclicFanRayEquiv (h : IsCyclicPlanarFanRays r)
    (i : Fin c) : (planarCyclicFan h).rayGenerator (planarCyclicFanRayEquiv h i) = r i :=
  rayGenerator_planarCyclicFanRay h i

/-- A cyclic planar fan with `c` rays has exactly `c` fan rays. -/
@[simp] theorem card_ray_planarCyclicFan (h : IsCyclicPlanarFanRays r) :
    Nat.card (planarCyclicFan h).Ray = c := by
  rw [← Nat.card_congr (planarCyclicFanRayEquiv h), Nat.card_fin]
end CyclicFanProps
end PlanarCyclicFan

/-! ### 3. Fake Toric Projective Planes -/

section FakeProjPlane
/-- A primitive triple `(n₁, n₂, n₃)` in `ℤ²` defining a *fake toric projective plane*:
`n₁ + n₂ + n₃ = 0` and `0 < finTwoDet n₁ n₂`. -/
def IsFakeProjPlaneRays (n₁ n₂ n₃ : Fin 2 → ℤ) : Prop :=
  IsPrimitive n₁ ∧ IsPrimitive n₂ ∧ IsPrimitive n₃ ∧ n₁ + n₂ + n₃ = 0 ∧ 0 < finTwoDet n₁ n₂

@[simp, grind =] theorem isFakeProjPlaneRays_iff {n₁ n₂ n₃ : Fin 2 → ℤ} :
    IsFakeProjPlaneRays n₁ n₂ n₃ ↔
      IsPrimitive n₁ ∧ IsPrimitive n₂ ∧ IsPrimitive n₃ ∧
        n₁ + n₂ + n₃ = 0 ∧ 0 < finTwoDet n₁ n₂ := Iff.rfl

/-- `det(n₂, n₃) = det(n₁, n₂)` for a fake toric projective plane. -/
theorem IsFakeProjPlaneRays.det_snd_trd {n₁ n₂ n₃ : Fin 2 → ℤ}
    (h : IsFakeProjPlaneRays n₁ n₂ n₃) : finTwoDet n₂ n₃ = finTwoDet n₁ n₂ := by
  rw [eq_neg_of_add_eq_zero_right h.2.2.2.1, finTwoDet_neg_right, finTwoDet_add_right,
    finTwoDet_self, add_zero, finTwoDet_swap, neg_neg]

/-- `det(n₃, n₁) = det(n₁, n₂)` for a fake toric projective plane. -/
theorem IsFakeProjPlaneRays.det_trd_fst {n₁ n₂ n₃ : Fin 2 → ℤ}
    (h : IsFakeProjPlaneRays n₁ n₂ n₃) : finTwoDet n₃ n₁ = finTwoDet n₁ n₂ := by
  rw [eq_neg_of_add_eq_zero_right h.2.2.2.1, finTwoDet_neg_left, finTwoDet_add_left,
    finTwoDet_self, zero_add, finTwoDet_swap, neg_neg]

/-- Any balanced positively oriented primitive triple forms a cyclic planar fan ray system. -/
theorem IsFakeProjPlaneRays.isCyclicPlanarFanRays {n₁ n₂ n₃ : Fin 2 → ℤ}
    (h : IsFakeProjPlaneRays n₁ n₂ n₃) : IsCyclicPlanarFanRays ![n₁, n₂, n₃] := by
  refine isCyclicPlanarFanRays_of_nonadjacent_disjoint le_rfl ?_ ?_ ?_ ?_
  · intro i; fin_cases i; exacts [h.1, h.2.1, h.2.2.1]
  · intro i; fin_cases i
    · exact h.2.2.2.2
    · change 0 < finTwoDet n₂ n₃; rw [h.det_snd_trd]; exact h.2.2.2.2
    · change 0 < finTwoDet n₃ n₁; rw [h.det_trd_fst]; exact h.2.2.2.2
  · intro x
    have hd12 : 0 < finTwoDet (intCastVec n₁) (intCastVec n₂) := by
      rw [finTwoDet_intCastVec]; exact_mod_cast h.2.2.2.2
    have hd23 : 0 < finTwoDet (intCastVec n₂) (intCastVec n₃) := by
      rw [finTwoDet_intCastVec, h.det_snd_trd]; exact_mod_cast h.2.2.2.2
    have hd31 : 0 < finTwoDet (intCastVec n₃) (intCastVec n₁) := by
      rw [finTwoDet_intCastVec, h.det_trd_fst]; exact_mod_cast h.2.2.2.2
    have hdsum : finTwoDet (intCastVec n₁) x + finTwoDet (intCastVec n₂) x +
        finTwoDet (intCastVec n₃) x = 0 := by
      rw [← finTwoDet_add_left, ← finTwoDet_add_left, ← map_add, ← map_add, h.2.2.2.1, map_zero,
        finTwoDet_zero_left]
    have hcone {a b : Fin 2 → ℝ} (hab : 0 < finTwoDet a b) (ha : 0 ≤ finTwoDet a x)
        (hb : finTwoDet b x ≤ 0) : x ∈ planarTwoRayCone a b := by
      rw [mem_planarTwoRayCone_iff_det hab, finTwoDet_swap b x]; exact ⟨ha, by linarith⟩
    by_cases h1 : 0 ≤ finTwoDet (intCastVec n₁) x
    · by_cases h2 : finTwoDet (intCastVec n₂) x ≤ 0
      · exact ⟨0, hcone hd12 h1 h2⟩
      · exact ⟨1, (hcone hd23 (by linarith) (by linarith) :
          x ∈ planarTwoRayCone (intCastVec n₂) (intCastVec n₃))⟩
    · by_cases h3 : 0 ≤ finTwoDet (intCastVec n₃) x
      · exact ⟨2, (hcone hd31 h3 (by linarith) :
          x ∈ planarTwoRayCone (intCastVec n₃) (intCastVec n₁))⟩
      · exact ⟨1, (hcone hd23 (by linarith) (by linarith) :
          x ∈ planarTwoRayCone (intCastVec n₂) (intCastVec n₃))⟩
  · intro i j hji hjn hin; fin_cases i <;> fin_cases j <;> simp_all [cyclicNext]

/-- The complete planar fan of the fake toric projective plane determined by `(n₁, n₂, n₃)`. -/
noncomputable def fakeProjPlaneFan {n₁ n₂ n₃ : Fin 2 → ℤ} (h : IsFakeProjPlaneRays n₁ n₂ n₃) :
    Fan (intCastVec (d := 2)) := planarCyclicFan h.isCyclicPlanarFanRays

theorem fakeProjPlaneFan_def {n₁ n₂ n₃ : Fin 2 → ℤ} (h : IsFakeProjPlaneRays n₁ n₂ n₃) :
    fakeProjPlaneFan h = planarCyclicFan h.isCyclicPlanarFanRays := (rfl)

/-- Every fake toric projective plane fan is complete. -/
theorem isComplete_fakeProjPlaneFan {n₁ n₂ n₃ : Fin 2 → ℤ} (h : IsFakeProjPlaneRays n₁ n₂ n₃) :
    (fakeProjPlaneFan h).IsComplete := isComplete_planarCyclicFan h.isCyclicPlanarFanRays

/-- Every fake toric projective plane fan is simplicial. -/
theorem isSimplicial_fakeProjPlaneFan {n₁ n₂ n₃ : Fin 2 → ℤ} (h : IsFakeProjPlaneRays n₁ n₂ n₃) :
    (fakeProjPlaneFan h).IsSimplicial := isSimplicial_planarCyclicFan h.isCyclicPlanarFanRays

/-- A fake toric projective plane fan is regular (isomorphic to `ℙ²`) iff `finTwoDet n₁ n₂ = 1`. -/
theorem isRegular_fakeProjPlaneFan_iff {n₁ n₂ n₃ : Fin 2 → ℤ} (h : IsFakeProjPlaneRays n₁ n₂ n₃) :
    (fakeProjPlaneFan h).IsRegular ↔ finTwoDet n₁ n₂ = 1 := by
  rw [fakeProjPlaneFan_def, isRegular_planarCyclicFan_iff]
  refine ⟨fun h1 ↦ h1 0, fun h1 i ↦ ?_⟩; fin_cases i
  · exact h1
  · change finTwoDet n₂ n₃ = 1; rw [h.det_snd_trd]; exact h1
  · change finTwoDet n₃ n₁ = 1; rw [h.det_trd_fst]; exact h1

/-- A fake toric projective plane fan is regular iff any pair among `{n₁, n₂, n₃}` has unit
determinant. -/
theorem isRegular_fakeProjPlaneFan_iff_exists_det_natAbs_eq_one {n₁ n₂ n₃ : Fin 2 → ℤ}
    (h : IsFakeProjPlaneRays n₁ n₂ n₃) :
    (fakeProjPlaneFan h).IsRegular ↔
      (finTwoDet n₁ n₂).natAbs = 1 ∨ (finTwoDet n₂ n₃).natAbs = 1 ∨
        (finTwoDet n₃ n₁).natAbs = 1 := by
  rw [isRegular_fakeProjPlaneFan_iff h, h.det_snd_trd, h.det_trd_fst, or_self, or_self]
  have := h.2.2.2.2; omega

/-- Every fake toric projective plane has rational divisor class-group rank `1`. -/
theorem finrank_rat_toricClassGroup_fakeProjPlaneFan {n₁ n₂ n₃ : Fin 2 → ℤ}
    (h : IsFakeProjPlaneRays n₁ n₂ n₃) :
    Module.finrank ℚ (ℚ ⊗[ℤ] (fakeProjPlaneFan h).ToricClassGroup) = 1 := by
  have hrk := Fan.finrank_rat_toricClassGroup_add_finrank_eq
    (isComplete_fakeProjPlaneFan h).hasSpanningRays
  have hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by
    simp [Module.finrank_eq_card_basis (Pi.basisFun ℤ (Fin 2))]
  have hR : Nat.card (fakeProjPlaneFan h).Ray = 3 := by
    rw [fakeProjPlaneFan_def, card_ray_planarCyclicFan]
  omega
end FakeProjPlane

/-! ### 4. Genuine Toric Morphisms: Opposite-Ray Projections and Ray-Deletion Subdivisions -/

section ToricMorphisms
/-- Lattice quotient homomorphism `w ↦ fun _ ↦ finTwoDet v w : ℤ² →+ ℤ¹` killing `ℤ · v`. -/
def oppositeRayQuotHom (v : Fin 2 → ℤ) : (Fin 2 → ℤ) →+ (Fin 1 → ℤ) where
  toFun w _ := finTwoDet v w
  map_zero' := by ext _; simp
  map_add' x y := by ext _; simp [finTwoDet_add_right]

@[simp, grind =] theorem oppositeRayQuotHom_apply (v w : Fin 2 → ℤ) (k : Fin 1) :
    oppositeRayQuotHom v w k = finTwoDet v w := (rfl)

@[simp] theorem oppositeRayQuotHom_self (v : Fin 2 → ℤ) :
    oppositeRayQuotHom v v = 0 := by ext _; simp

/-- If `u + w = 0`, then `oppositeRayQuotHom u` kills `w`. -/
theorem oppositeRayQuotHom_apply_of_add_eq_zero {u w : Fin 2 → ℤ} (h : u + w = 0) :
    oppositeRayQuotHom u w = 0 := by ext _; simp [eq_neg_of_add_eq_zero_right h]

/-- When `v : Fin 2 → ℤ` is primitive, `oppositeRayQuotHom v : ℤ² →+ ℤ¹` is surjective. -/
theorem oppositeRayQuotHom_surjective {v : Fin 2 → ℤ} (hv : IsPrimitive v) :
    Function.Surjective (oppositeRayQuotHom v) := by
  obtain ⟨f, hf⟩ := isPrimitive_def.1 hv
  let w : Fin 2 → ℤ := ![-f (Pi.single 1 1), f (Pi.single 0 1)]
  have hdet1 : finTwoDet v w = 1 := by
    have hfval := congrArg f
      (show v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 by ext j; fin_cases j <;> simp)
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hf] at hfval
    rw [finTwoDet_apply]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  intro a; refine ⟨a 0 • w, ?_⟩
  ext k; rw [Subsingleton.elim k 0, oppositeRayQuotHom_apply, finTwoDet_smul_right, hdet1, mul_one]

/-- The real linear map extending `oppositeRayQuotHom v`. -/
def oppositeRayRealMap (v : Fin 2 → ℤ) : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) where
  toFun x _ := finTwoDet (intCastVec v) x
  map_add' x y := by ext _; simp [finTwoDet_add_right]
  map_smul' c x := by ext _; simp [finTwoDet_smul_right]

@[simp, grind =] theorem oppositeRayRealMap_apply (v : Fin 2 → ℤ) (x : Fin 2 → ℝ) (k : Fin 1) :
    oppositeRayRealMap v x k = finTwoDet (intCastVec v) x := (rfl)

/-- **Opposite-ray toric projection to `ℙ¹`**: given a cyclic complete planar fan
`h : IsCyclicPlanarFanRays r` and opposite rays `r i + r j = 0`, `oppositeRayQuotHom (r i)` induces
a genuine `FanHom (planarCyclicFan h) projectiveLineFan`. -/
noncomputable def planarCyclicFan.toProjectiveLineFanHom {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) {i j : Fin c} (h_opp : r i + r j = 0) :
    FanHom (planarCyclicFan h) projectiveLineFan where
  latticeMap := oppositeRayQuotHom (r i)
  realMap := oppositeRayRealMap (r i)
  map_lattice n := by ext _; exact finTwoDet_intCastVec (r i) n
  map_cone σ hσ := by
    obtain ⟨k, hk⟩ := (mem_planarCyclicFan_cones h).1 hσ
    have hdetk : 0 < finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k))) := by
      rw [finTwoDet_intCastVec]; exact_mod_cast h.2.2.2.1 k
    have hno_cross : (0 ≤ finTwoDet (r i) (r k) ∧ 0 ≤ finTwoDet (r i) (r (cyclicNext k))) ∨
        (finTwoDet (r i) (r k) ≤ 0 ∧ finTwoDet (r i) (r (cyclicNext k)) ≤ 0) := by
      by_contra hnot; push Not at hnot
      have hbad (m : Fin c) (hm1 : finTwoDet (r m) (r k) < 0)
          (hm2 : 0 < finTwoDet (r m) (r (cyclicNext k))) : False :=
        h.notMem_cone_of_ne (i := k) (k := m)
          (fun heq ↦ by rw [heq, finTwoDet_self] at hm1; omega)
          (fun heq ↦ by rw [heq, finTwoDet_self] at hm2; omega) (by
            rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det hdetk,
              finTwoDet_swap (intCastVec (r m)) (intCastVec (r k)),
              finTwoDet_intCastVec, finTwoDet_intCastVec]
            exact ⟨by exact_mod_cast (show 0 ≤ -finTwoDet (r m) (r k) by omega),
              by exact_mod_cast hm2.le⟩)
      rcases lt_or_ge (finTwoDet (r i) (r k)) 0 with hlt | hge
      · exact hbad i hlt (hnot.2 hlt.le)
      · have hlt2 := hnot.1 hge
        have hgt1 : 0 < finTwoDet (r i) (r k) :=
          hge.lt_or_eq.resolve_right fun heq ↦ (hnot.2 (by omega)).not_ge hlt2.le
        have hrj : r j = -r i := eq_neg_of_add_eq_zero_right h_opp
        exact hbad j (by rw [hrj, finTwoDet_neg_left]; omega)
          (by rw [hrj, finTwoDet_neg_left]; omega)
    rcases hno_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨affineRayCone, affineRayCone_mem_projectiveLineFan, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; rw [mem_affineRayCone_iff]
      obtain ⟨s, t, hs, ht, hxe⟩ := mem_planarTwoRayCone_iff_exists.mp (hk.le hx)
      change 0 ≤ finTwoDet (intCastVec (r i)) x
      rw [hxe, finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right,
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact add_nonneg (mul_nonneg hs (Int.cast_nonneg h1)) (mul_nonneg ht (Int.cast_nonneg h2))
    · refine ⟨negativeRayCone, negativeRayCone_mem_projectiveLineFan, ?_⟩
      rintro _ ⟨x, hx, rfl⟩; rw [mem_negativeRayCone_iff]
      obtain ⟨s, t, hs, ht, hxe⟩ := mem_planarTwoRayCone_iff_exists.mp (hk.le hx)
      change finTwoDet (intCastVec (r i)) x ≤ 0
      rw [hxe, finTwoDet_add_right, finTwoDet_smul_right, finTwoDet_smul_right,
        finTwoDet_intCastVec, finTwoDet_intCastVec]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hs (Int.cast_nonpos.mpr h1))
        (mul_nonpos_of_nonneg_of_nonpos ht (Int.cast_nonpos.mpr h2))

@[simp, grind =] theorem planarCyclicFan.toProjectiveLineFanHom_latticeMap {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsCyclicPlanarFanRays r) {i j : Fin c} (h_opp : r i + r j = 0) :
    (planarCyclicFan.toProjectiveLineFanHom h h_opp).latticeMap = oppositeRayQuotHom (r i) := (rfl)

@[simp, grind =] theorem planarCyclicFan.toProjectiveLineFanHom_realMap {c : ℕ}
    {r : Fin c → (Fin 2 → ℤ)} (h : IsCyclicPlanarFanRays r) {i j : Fin c} (h_opp : r i + r j = 0) :
    (planarCyclicFan.toProjectiveLineFanHom h h_opp).realMap = oppositeRayRealMap (r i) := (rfl)

private lemma planarCyclicMaxCone_le_of_midpoint_mem {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) {k ia ib : Fin c} (hab : 0 < finTwoDet (r ia) (r ib))
    (hmid : intCastVec (r k) + intCastVec (r (cyclicNext k)) ∈
      planarTwoRayCone (intCastVec (r ia)) (intCastVec (r ib))) :
    planarCyclicMaxCone r k ≤ planarTwoRayCone (intCastVec (r ia)) (intCastVec (r ib)) := by
  set a : Fin 2 → ℝ := intCastVec (r ia); set b : Fin 2 → ℝ := intCastVec (r ib)
  set u : Fin 2 → ℝ := intCastVec (r k); set v : Fin 2 → ℝ := intCastVec (r (cyclicNext k))
  have habR : 0 < finTwoDet a b := by
    change 0 < finTwoDet (intCastVec (r ia)) (intCastVec (r ib))
    rw [finTwoDet_intCastVec]; exact_mod_cast hab
  have huvR : 0 < finTwoDet u v := by
    change 0 < finTwoDet (intCastVec (r k)) (intCastVec (r (cyclicNext k)))
    rw [finTwoDet_intCastVec]; exact_mod_cast h.2.2.2.1 k
  obtain ⟨hmid1, hmid2⟩ := (mem_planarTwoRayCone_iff_det habR).mp hmid
  rw [finTwoDet_add_right] at hmid1; rw [finTwoDet_add_left] at hmid2
  have hau : 0 ≤ finTwoDet a u := by
    by_contra hlt; push Not at hlt; have hav : 0 < finTwoDet a v := by linarith
    refine h.notMem_cone_of_ne (i := k) (k := ia)
      (fun heq ↦ by linarith [show finTwoDet a u = 0 by simp [a, u, heq]])
      (fun heq ↦ by linarith [show finTwoDet a v = 0 by simp [a, v, heq]]) ?_
    rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det huvR]
    change 0 ≤ finTwoDet u a ∧ 0 ≤ finTwoDet a v; rw [finTwoDet_swap a u]
    exact ⟨by linarith, hav.le⟩
  have hvb : 0 ≤ finTwoDet v b := by
    by_contra hlt; push Not at hlt; have hub : 0 < finTwoDet u b := by linarith
    refine h.notMem_cone_of_ne (i := k) (k := ib)
      (fun heq ↦ by linarith [show finTwoDet u b = 0 by simp [u, b, heq]])
      (fun heq ↦ by linarith [show finTwoDet v b = 0 by simp [v, b, heq]]) ?_
    rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det huvR]
    change 0 ≤ finTwoDet u b ∧ 0 ≤ finTwoDet b v; rw [finTwoDet_swap v b]
    exact ⟨hub.le, by linarith⟩
  have hgp := finTwoDet_mul_finTwoDet a b u v
  have hprod_pos : 0 < finTwoDet a v * finTwoDet u b := by nlinarith
  have hav : 0 ≤ finTwoDet a v := by
    by_contra hlt; push Not at hlt; have : finTwoDet u b < 0 := by nlinarith
    nlinarith
  have hub : 0 ≤ finTwoDet u b := by nlinarith
  rw [planarCyclicMaxCone_def, planarTwoRayCone_le_iff,
    mem_planarTwoRayCone_iff_det habR, mem_planarTwoRayCone_iff_det habR]
  exact ⟨⟨hau, hub⟩, ⟨hav, hvb⟩⟩

/-- **General ray-deletion subdivision of complete planar fans**: if every ray of `r₂` appears
among the rays of `r₁`, then `planarCyclicFan h₁` is a `Fan.IsSubdivision` of
`planarCyclicFan h₂`. -/
theorem planarCyclicFan.isSubdivision_of_subset {c₁ c₂ : ℕ}
    {r₁ : Fin c₁ → (Fin 2 → ℤ)} {r₂ : Fin c₂ → (Fin 2 → ℤ)}
    (h₁ : IsCyclicPlanarFanRays r₁) (h₂ : IsCyclicPlanarFanRays r₂)
    (hsub : ∀ j : Fin c₂, ∃ i : Fin c₁, r₁ i = r₂ j) :
    (planarCyclicFan h₁).IsSubdivision (planarCyclicFan h₂) where
  exists_cone_le σ hσ := by
    obtain ⟨k, hk⟩ := (mem_planarCyclicFan_cones h₁).1 hσ
    obtain ⟨j, hj⟩ := h₂.2.2.2.2.1 (intCastVec (r₁ k) + intCastVec (r₁ (cyclicNext k)))
    obtain ⟨ia, hia⟩ := hsub j; obtain ⟨ib, hib⟩ := hsub (cyclicNext j)
    refine ⟨planarCyclicMaxCone r₂ j, planarCyclicMaxCone_mem_planarCyclicFan h₂ j, ?_⟩
    rw [planarCyclicMaxCone_def, ← hia, ← hib]
    exact hk.le.trans (planarCyclicMaxCone_le_of_midpoint_mem h₁
      (by rw [hia, hib]; exact h₂.2.2.2.1 j) (by rwa [hia, hib]))
  support_eq := by
    ext x; simp only [Fan.mem_support]
    exact ⟨fun _ ↦ (Fan.isComplete_iff _).1 (isComplete_planarCyclicFan h₂) x,
      fun _ ↦ (Fan.isComplete_iff _).1 (isComplete_planarCyclicFan h₁) x⟩

/-- **Ray-deletion birational contraction to a fake toric projective plane**: given three rays
`r i₁, r i₂, r i₃` of `h : IsCyclicPlanarFanRays r` with `r i₁ + r i₂ + r i₃ = 0` and
`0 < finTwoDet (r i₁) (r i₂)`, `planarCyclicFan h` is a `Fan.IsSubdivision` of the corresponding
`fakeProjPlaneFan`. -/
theorem planarCyclicFan.isSubdivision_fakeProjPlaneFan {c : ℕ} {r : Fin c → (Fin 2 → ℤ)}
    (h : IsCyclicPlanarFanRays r) {i₁ i₂ i₃ : Fin c}
    (hsum : r i₁ + r i₂ + r i₃ = 0) (hdet : 0 < finTwoDet (r i₁) (r i₂)) :
    (planarCyclicFan h).IsSubdivision
      (fakeProjPlaneFan (isFakeProjPlaneRays_iff.2
        ⟨h.isPrimitive i₁, h.isPrimitive i₂, h.isPrimitive i₃, hsum, hdet⟩)) :=
  planarCyclicFan.isSubdivision_of_subset h _ fun j ↦ by
    fin_cases j; exacts [⟨i₁, rfl⟩, ⟨i₂, rfl⟩, ⟨i₃, rfl⟩]
end ToricMorphisms

/-! ### 5. Concrete Smooth, Singular, Morphism, and Negative Witnesses -/

section Witnesses
private lemma isPrim1 {v : Fin 2 → ℤ} (k : Fin 2) (hk : v k = 1) : IsPrimitive v :=
  isPrimitive_def.2 ⟨LinearMap.proj k, hk⟩

private lemma isPrimNeg1 {v : Fin 2 → ℤ} (k : Fin 2) (hk : v k = -1) : IsPrimitive v :=
  isPrimitive_def.2 ⟨-LinearMap.proj k, by simp [hk]⟩

private lemma mem_cone_pos {u v : Fin 2 → ℤ} {x : Fin 2 → ℝ} (hdet : 0 < finTwoDet u v)
    (h1 : 0 ≤ (u 0 : ℝ) * x 1 - (u 1 : ℝ) * x 0)
    (h2 : 0 ≤ x 0 * (v 1 : ℝ) - x 1 * (v 0 : ℝ)) :
    x ∈ planarTwoRayCone (intCastVec u) (intCastVec v) :=
  (mem_planarTwoRayCone_iff_det (by rw [finTwoDet_intCastVec]; exact_mod_cast hdet)).2 ⟨h1, h2⟩

private lemma maxCone_disj {c : ℕ} {r : Fin c → (Fin 2 → ℤ)} {i j : Fin c} (w : Fin 2 → ℤ)
    (h1 : finTwoDet w (r i) < 0) (h2 : finTwoDet w (r (cyclicNext i)) < 0)
    (h3 : 0 ≤ finTwoDet w (r j)) (h4 : 0 ≤ finTwoDet w (r (cyclicNext j))) :
    planarCyclicMaxCone r i ⊓ planarCyclicMaxCone r j = ⊥ :=
  planarTwoRayCone_inf_eq_bot_of_separating w h1.le h2.le h3 h4 (Or.inl ⟨h1, h2⟩)

/-- The standard three primitive rays `(1, 0)`, `(0, 1)`, `(-1, -1)` of `ℙ²`. -/
def stdProjPlaneRays : Fin 3 → (Fin 2 → ℤ) := ![![1, 0], ![0, 1], ![-1, -1]]

@[simp, grind =] theorem stdProjPlaneRays_zero : stdProjPlaneRays 0 = ![1, 0] := (rfl)

@[simp, grind =] theorem stdProjPlaneRays_one : stdProjPlaneRays 1 = ![0, 1] := (rfl)

@[simp, grind =] theorem stdProjPlaneRays_two : stdProjPlaneRays 2 = ![-1, -1] := (rfl)

/-- The standard `ℙ²` rays satisfy `IsFakeProjPlaneRays`. -/
theorem isFakeProjPlaneRays_stdProjPlane : IsFakeProjPlaneRays ![1, 0] ![0, 1] ![-1, -1] :=
  ⟨isPrim1 0 rfl, isPrim1 1 rfl, isPrimNeg1 0 rfl, by decide, by decide⟩

/-- The standard `ℙ²` fan is regular (smooth). -/
theorem isRegular_fakeProjPlaneFan_stdProjPlane :
    (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane).IsRegular :=
  (isRegular_fakeProjPlaneFan_iff isFakeProjPlaneRays_stdProjPlane).2 (by decide)

/-- The primitive rays `(-2, 1)`, `(1, -2)`, `(1, 1)` of `ℙ² / (ℤ/3ℤ)` (determinant `3`). -/
def singularFakeProjPlaneRays : Fin 3 → (Fin 2 → ℤ) := ![![-2, 1], ![1, -2], ![1, 1]]

@[simp, grind =] theorem singularFakeProjPlaneRays_zero :
    singularFakeProjPlaneRays 0 = ![-2, 1] := (rfl)

@[simp, grind =] theorem singularFakeProjPlaneRays_one :
    singularFakeProjPlaneRays 1 = ![1, -2] := (rfl)

@[simp, grind =] theorem singularFakeProjPlaneRays_two :
    singularFakeProjPlaneRays 2 = ![1, 1] := (rfl)

/-- The rays `(-2, 1)`, `(1, -2)`, `(1, 1)` satisfy `IsFakeProjPlaneRays`. -/
theorem isFakeProjPlaneRays_singularFakeProjPlane :
    IsFakeProjPlaneRays ![-2, 1] ![1, -2] ![1, 1] :=
  ⟨isPrim1 1 rfl, isPrim1 0 rfl, isPrim1 0 rfl, by decide, by decide⟩

/-- The singular fake toric projective plane `ℙ² / (ℤ/3ℤ)` is not regular (determinant `3`). -/
theorem not_isRegular_fakeProjPlaneFan_singularFakeProjPlane :
    ¬ (fakeProjPlaneFan isFakeProjPlaneRays_singularFakeProjPlane).IsRegular := by
  rw [isRegular_fakeProjPlaneFan_iff]; decide

/-- The four primitive rays `(1, 0)`, `(0, 1)`, `(-1, 0)`, `(0, -1)` of `ℙ¹ × ℙ¹`. -/
def p1ProdP1Rays : Fin 4 → (Fin 2 → ℤ) := ![![1, 0], ![0, 1], ![-1, 0], ![0, -1]]

@[simp, grind =] theorem p1ProdP1Rays_zero : p1ProdP1Rays 0 = ![1, 0] := (rfl)

@[simp, grind =] theorem p1ProdP1Rays_one : p1ProdP1Rays 1 = ![0, 1] := (rfl)

@[simp, grind =] theorem p1ProdP1Rays_two : p1ProdP1Rays 2 = ![-1, 0] := (rfl)

@[simp, grind =] theorem p1ProdP1Rays_three : p1ProdP1Rays 3 = ![0, -1] := (rfl)

/-- `p1ProdP1Rays` is a complete cyclic planar fan ray system. -/
theorem isCyclicPlanarFanRays_p1ProdP1 : IsCyclicPlanarFanRays p1ProdP1Rays := by
  refine isCyclicPlanarFanRays_of_nonadjacent_disjoint (by decide) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [isPrim1 0 rfl, isPrim1 1 rfl, isPrimNeg1 0 rfl, isPrimNeg1 1 rfl]
  · intro i; fin_cases i <;> decide
  · intro x; by_cases hx0 : 0 ≤ x 0 <;> by_cases hx1 : 0 ≤ x 1
    · exact ⟨0, mem_cone_pos (u := ![1, 0]) (v := ![0, 1]) (by decide) (by simpa) (by simpa)⟩
    · exact ⟨3, mem_cone_pos (u := ![0, -1]) (v := ![1, 0])
        (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
    · exact ⟨1, mem_cone_pos (u := ![0, 1]) (v := ![-1, 0])
        (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
    · exact ⟨2, mem_cone_pos (u := ![-1, 0]) (v := ![0, -1])
        (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
  · intro i j hji hjn hin; fin_cases i <;> fin_cases j <;> first
      | exact (hji rfl).elim | exact (hjn rfl).elim | exact (hin rfl).elim
      | exact maxCone_disj ![-1, 1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![1, 1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![1, -1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![-1, -1] (by decide) (by decide) (by decide) (by decide)

/-- The fan of `ℙ¹ × ℙ¹` is regular (smooth). -/
theorem isRegular_planarCyclicFan_p1ProdP1 :
    (planarCyclicFan isCyclicPlanarFanRays_p1ProdP1).IsRegular :=
  (isRegular_planarCyclicFan_iff isCyclicPlanarFanRays_p1ProdP1).2 fun i ↦ by fin_cases i <;> decide

/-- Explicit opposite-ray toric projection `ℙ¹ × ℙ¹ → ℙ¹` killing `(1, 0)` and `(-1, 0)`. -/
noncomputable def p1ProdP1ToProjectiveLine :
    FanHom (planarCyclicFan isCyclicPlanarFanRays_p1ProdP1) projectiveLineFan :=
  planarCyclicFan.toProjectiveLineFanHom isCyclicPlanarFanRays_p1ProdP1 (i := 0) (j := 2)
    (by decide)

@[simp, grind =] theorem p1ProdP1ToProjectiveLine_latticeMap :
    p1ProdP1ToProjectiveLine.latticeMap = oppositeRayQuotHom ![1, 0] := (rfl)

/-- The four primitive rays `(1, 0)`, `(0, 1)`, `(-1, 0)`, `(-1, -1)` of `Bl₁ ℙ²`. -/
def hirzebruchOneRays : Fin 4 → (Fin 2 → ℤ) := ![![1, 0], ![0, 1], ![-1, 0], ![-1, -1]]

@[simp, grind =] theorem hirzebruchOneRays_zero : hirzebruchOneRays 0 = ![1, 0] := (rfl)

@[simp, grind =] theorem hirzebruchOneRays_one : hirzebruchOneRays 1 = ![0, 1] := (rfl)

@[simp, grind =] theorem hirzebruchOneRays_two : hirzebruchOneRays 2 = ![-1, 0] := (rfl)

@[simp, grind =] theorem hirzebruchOneRays_three : hirzebruchOneRays 3 = ![-1, -1] := (rfl)

/-- `hirzebruchOneRays` is a complete cyclic planar fan ray system. -/
theorem isCyclicPlanarFanRays_hirzebruchOne : IsCyclicPlanarFanRays hirzebruchOneRays := by
  refine isCyclicPlanarFanRays_of_nonadjacent_disjoint (by decide) ?_ ?_ ?_ ?_
  · intro i; fin_cases i
    exacts [isPrim1 0 rfl, isPrim1 1 rfl, isPrimNeg1 0 rfl, isPrimNeg1 0 rfl]
  · intro i; fin_cases i <;> decide
  · intro x; by_cases hx1 : 0 ≤ x 1
    · by_cases hx0 : 0 ≤ x 0
      · exact ⟨0, mem_cone_pos (u := ![1, 0]) (v := ![0, 1]) (by decide) (by simpa) (by simpa)⟩
      · exact ⟨1, mem_cone_pos (u := ![0, 1]) (v := ![-1, 0])
          (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
    · by_cases hxy : x 0 ≤ x 1
      · exact ⟨2, mem_cone_pos (u := ![-1, 0]) (v := ![-1, -1])
          (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
      · exact ⟨3, mem_cone_pos (u := ![-1, -1]) (v := ![1, 0])
          (by decide) (by norm_num; linarith) (by norm_num; linarith)⟩
  · intro i j hji hjn hin; fin_cases i <;> fin_cases j <;> first
      | exact (hji rfl).elim | exact (hjn rfl).elim | exact (hin rfl).elim
      | exact maxCone_disj ![-1, 1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![-2, -1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![1, -1] (by decide) (by decide) (by decide) (by decide)
      | exact maxCone_disj ![2, 1] (by decide) (by decide) (by decide) (by decide)

/-- The fan of `Bl₁ ℙ²` is regular (smooth). -/
theorem isRegular_planarCyclicFan_hirzebruchOne :
    (planarCyclicFan isCyclicPlanarFanRays_hirzebruchOne).IsRegular :=
  (isRegular_planarCyclicFan_iff isCyclicPlanarFanRays_hirzebruchOne).2 fun i ↦ by
    fin_cases i <;> decide

/-- Explicit opposite-ray toric ruling `Bl₁ ℙ² → ℙ¹` killing `(1, 0)` and `(-1, 0)`. -/
noncomputable def hirzebruchOneToProjectiveLine :
    FanHom (planarCyclicFan isCyclicPlanarFanRays_hirzebruchOne) projectiveLineFan :=
  planarCyclicFan.toProjectiveLineFanHom isCyclicPlanarFanRays_hirzebruchOne (i := 0) (j := 2)
    (by decide)

@[simp, grind =] theorem hirzebruchOneToProjectiveLine_latticeMap :
    hirzebruchOneToProjectiveLine.latticeMap = oppositeRayQuotHom ![1, 0] := (rfl)

/-- Explicit ray-deletion subdivision `Bl₁ ℙ² → ℙ²` deleting the exceptional ray `(-1, 0)`. -/
theorem hirzebruchOne_isSubdivision_stdProjPlane :
    (planarCyclicFan isCyclicPlanarFanRays_hirzebruchOne).IsSubdivision
      (fakeProjPlaneFan isFakeProjPlaneRays_stdProjPlane) :=
  planarCyclicFan.isSubdivision_fakeProjPlaneFan isCyclicPlanarFanRays_hirzebruchOne
    (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide)

/-- Negative witness for `IsFakeProjPlaneRays`: `((1, 0), (0, 1), (-1, 0))` does not sum to `0`. -/
theorem not_isFakeProjPlaneRays_unbalanced :
    ¬ IsFakeProjPlaneRays ![1, 0] ![0, 1] ![-1, 0] := by
  intro h; have h1 := congrFun h.2.2.2.1 1; simp at h1

/-- Negative witness for `IsCyclicPlanarFanRays`: a two-ray family fails `3 ≤ c`. -/
theorem not_isCyclicPlanarFanRays_two_rays :
    ¬ IsCyclicPlanarFanRays (![![1, 0], ![-1, 0]] : Fin 2 → (Fin 2 → ℤ)) :=
  fun h ↦ by have := h.1; omega
end Witnesses
end TauCeti.Toric
