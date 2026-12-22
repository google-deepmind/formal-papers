module

public import PaperLib.AlgebraicTopology.Sphere.Degree
public import PaperLib.Topology.Circle.Bruschlinsky

import Mathlib.Topology.Covering.FundamentalGroupCircle
import TauCeti.AlgebraicTopology.Sphere.PointedMap
import TauCeti.Geometry.Sphere.Circle

/-!
# Surjectivity of Integer Degrees and the Hopf Degree Classification Theorem

This module determines the exact image of `ContinuousMap.sphereDegree` in every sphere dimension
and proves the pointed and free Hopf degree theorems classifying continuous self-maps of spheres of
dimension `n ≥ 1` up to pointed and free homotopy.

## Main declarations

- `ContinuousMap.range_sphereDegree_of_finrank_eq_one`, `ContinuousMap.range_sphereDegree_fin_one`,
  `ContinuousMap.two_notMem_range_sphereDegree_fin_one`: on `0`-dimensional spheres
  (`Module.finrank ℝ E = 1`), the image of `ContinuousMap.sphereDegree` is `{-1, 0, 1}`.
- `TauCeti.sphereDegreeMap`, `TauCeti.sphereDegreeMap_sphereNorthPole`,
  `TauCeti.sphereDegree_sphereDegreeMap`, `TauCeti.exists_pointed_sphereDegree_eq`,
  `ContinuousMap.surjective_sphereDegree_euclideanSpace`, `ContinuousMap.surjective_sphereDegree`:
  pointed continuous self-maps of `Sⁿ` (`n ≥ 1`) realizing every integer degree `d ∈ ℤ` and
  surjectivity of `ContinuousMap.sphereDegree` whenever `2 ≤ Module.finrank ℝ E`.
- `ContinuousMap.homotopicRel_sphereNorthPole_iff_sphereDegree_eq`,
  `ContinuousMap.homotopic_iff_sphereDegree_eq`,
  `ContinuousMap.homotopic_iff_sphereDegree_eq_of_finrank_eq`,
  `ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace`: pointed and free Hopf degree
  classification theorems (`f ≃ g ↔ deg(f) = deg(g)` for `n ≥ 1`).
- `ContinuousMap.nullhomotopic_iff_sphereDegree_eq_zero`,
  `ContinuousMap.exists_homotopic_comp_id_iff_isUnit_sphereDegree`,
  `ContinuousMap.Homotopic.sphereDegreeEquiv`,
  `ContinuousMap.Homotopic.sphereDegreeEuclideanEquiv`: null-homotopy and homotopy-invertibility
  characterizations and the canonical bijection `[S(E), S(E)] ≃ ℤ` for `2 ≤ Module.finrank ℝ E`,
  paired with a negative boundary witness on `S⁰`.
-/

public section

noncomputable section

open CategoryTheory Metric Module Set
open scoped unitInterval Topology Topology.Homotopy ContinuousMap

/-! ### 1. Image of `sphereDegree` on `0`-spheres (`dim_ℝ E = 1`) -/

namespace ContinuousMap

section ZeroSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E]

/-- On the unit `0`-sphere of any `1`-dimensional real normed space `E`, the range of
`ContinuousMap.sphereDegree` is `{-1, 0, 1}`. -/
theorem range_sphereDegree_of_finrank_eq_one (hE : Module.finrank ℝ E = 1) :
    Set.range (ContinuousMap.sphereDegree (E := E)) = {-1, 0, 1} := by
  obtain ⟨p₀, hp₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  let p : sphere (0 : E) 1 := ⟨p₀, hp₀⟩
  have hpair (y : sphere (0 : E) 1) : y = p ∨ y = -p := by
    rcases (TauCeti.sphere_eq_pair_of_finrank_eq_one hE p.property).subset y.property with hy | hy
    · exact Or.inl (Subtype.ext hy)
    · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hy))
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨f, rfl⟩
    rcases hpair (f p) with hfp | hfp <;> rcases hpair (f (-p)) with hfm | hfm
    · have hf : f = ContinuousMap.const _ p := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      simp [hf]
    · have hf : f = ContinuousMap.id _ := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      simp [hf]
    · have hf : f = ContinuousMap.sphereAntipodal E := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      simp [hf, hE]
    · have hf : f = ContinuousMap.const _ (-p) := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      simp [hf]
  · intro d hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨ContinuousMap.sphereAntipodal E, by simp [hE]⟩
    · exact ⟨ContinuousMap.const _ p, sphereDegree_const p⟩
    · exact ⟨ContinuousMap.id _, sphereDegree_id⟩

/-- On the standard `0`-sphere `S⁰ = sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`, the range of
`ContinuousMap.sphereDegree` is `{-1, 0, 1}`. -/
@[simp]
theorem range_sphereDegree_fin_one :
    Set.range (ContinuousMap.sphereDegree (E := EuclideanSpace ℝ (Fin 1))) = {-1, 0, 1} :=
  range_sphereDegree_of_finrank_eq_one (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))

/-- Negative witness on `S⁰`: integer degree `2` is not realized by any continuous self-map of
`sphere (0 : EuclideanSpace ℝ (Fin 1)) 1`. -/
theorem two_notMem_range_sphereDegree_fin_one :
    (2 : ℤ) ∉ Set.range (ContinuousMap.sphereDegree (E := EuclideanSpace ℝ (Fin 1))) := by
  rw [range_sphereDegree_fin_one]
  decide

end ZeroSphere

end ContinuousMap

/-! ### 2. Realization of all integer degrees on `Sⁿ` (`n ≥ 1`) -/

namespace TauCeti

section DegreeRealization

/-- Pointed continuous self-map of `Sⁿ = sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` fixing
`TauCeti.sphereNorthPole n` and having mapping degree `d` whenever `1 ≤ n` (defaulting to the
identity map at `n = 0`). -/
def sphereDegreeMap (n : ℕ) (d : ℤ) :
    C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  match n with
  | 0 => ContinuousMap.id _
  | m + 1 =>
    let ι₀ : HomotopyGroup (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
        (sphereNorthPole (m + 1)) := Quotient.mk _ (sphereGenLoop (m + 1))
    GenLoop.toSphere (Additive.toMul (d • Additive.ofMul ι₀)).out

/-- Explicit definition of `TauCeti.sphereDegreeMap`. -/
theorem sphereDegreeMap_def (n : ℕ) (d : ℤ) :
    sphereDegreeMap n d =
      match n with
      | 0 => ContinuousMap.id _
      | m + 1 =>
        let ι₀ : HomotopyGroup (Fin (m + 1)) (sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)
            (sphereNorthPole (m + 1)) := Quotient.mk _ (sphereGenLoop (m + 1))
        GenLoop.toSphere (Additive.toMul (d • Additive.ofMul ι₀)).out :=
  (rfl)

/-- `TauCeti.sphereDegreeMap n d` fixes the north pole `TauCeti.sphereNorthPole n`. -/
@[simp, grind =]
theorem sphereDegreeMap_sphereNorthPole (n : ℕ) (d : ℤ) :
    sphereDegreeMap n d (sphereNorthPole n) = sphereNorthPole n := by
  cases n with
  | zero => rfl
  | succ m => exact GenLoop.toSphere_sphereNorthPole _

/-- For every `m : ℕ` and `d : ℤ`, `TauCeti.sphereDegreeMap (m + 1) d` has mapping degree `d`. -/
@[simp, grind =]
theorem sphereDegree_sphereDegreeMap_succ (m : ℕ) (d : ℤ) :
    (sphereDegreeMap (m + 1) d).sphereDegree = d := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1
  let N := sphereNorthPole (m + 1)
  let ι := sphereGenLoop (m + 1)
  let ι₀ : HomotopyGroup (Fin (m + 1)) S N := Quotient.mk _ ι
  let c : HomotopyGroup (Fin (m + 1)) S N := Additive.toMul (d • Additive.ofMul ι₀)
  let p : Ω^ (Fin (m + 1)) S N := c.out
  have hp : (Quotient.mk _ p : HomotopyGroup (Fin (m + 1)) S N) = c := Quotient.out_eq c
  change (GenLoop.toSphere p).sphereDegree = d
  have : IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι) :=
    isIso_hurewicz_sphereGenLoop m (ModuleCat.of ℤ ℤ)
  let e₀ := (asIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι)).toLinearEquiv
  let g₀ := (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι).hom (1 : ℤ)
  have he₀ (k : ℤ) : e₀ k = k • g₀ := by
    change (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι).hom k = k • g₀
    rw [← map_zsmul, smul_eq_mul, mul_one]
  have h₁ : (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 = d • g₀ := by
    have hmk := congrArg (fun φ ↦ ModuleCat.Hom.hom φ (1 : ℤ))
      (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) m p)
    rw [← hmk, hp, ← HomotopyGroup.hurewiczIntHom_apply S N m (d • Additive.ofMul ι₀),
      map_zsmul, HomotopyGroup.hurewiczIntHom_apply, toMul_ofMul]
    exact congrArg (fun φ ↦ d • ModuleCat.Hom.hom φ (1 : ℤ))
      (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) m ι)
  have h₂ : (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) p).hom 1 =
      (GenLoop.toSphere p).sphereDegree • g₀ := by
    rw [GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp (ModuleCat.of ℤ ℤ) p,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact LinearMap.congr_fun
      ((GenLoop.toSphere p).singularHomologyMap_eq_sphereDegree_smul
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2))) g₀
  refine e₀.injective ?_
  rw [he₀, he₀, ← h₂, h₁]

/-- For every `n ≥ 1` and `d ∈ ℤ`, `TauCeti.sphereDegreeMap n d` has mapping degree `d`. -/
theorem sphereDegree_sphereDegreeMap {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    (sphereDegreeMap n d).sphereDegree = d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  exact sphereDegree_sphereDegreeMap_succ m d

/-- For every `n ≥ 1` and `d ∈ ℤ`, there exists a pointed continuous self-map of `Sⁿ` fixing
`TauCeti.sphereNorthPole n` and having mapping degree `d`. -/
theorem exists_pointed_sphereDegree_eq {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    ∃ f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      f (sphereNorthPole n) = sphereNorthPole n ∧ f.sphereDegree = d :=
  ⟨sphereDegreeMap n d, sphereDegreeMap_sphereNorthPole n d, sphereDegree_sphereDegreeMap hn d⟩

end DegreeRealization

end TauCeti

namespace ContinuousMap

section SphereHomeomorphConj

private def conjHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₜ Y) (f : C(X, X)) : C(Y, Y) :=
  ContinuousMap.comp ⟨h, h.continuous⟩ (f.comp ⟨h.symm, h.symm.continuous⟩)

private def euclideanSphereHomeomorph {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] :
    sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1 + 1))) 1 ≃ₜ sphere (0 : E) 1 :=
  TauCeti.sphereHomeomorphOfFinrankEq
    ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := Module.finrank ℝ E - 1 + 1)).trans
      (Nat.sub_add_cancel (Module.finrank_pos (R := ℝ) (M := E))))

private lemma sphereDegree_conjHomeomorph {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [Nontrivial F] (h : sphere (0 : E) 1 ≃ₜ sphere (0 : F) 1)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    (conjHomeomorph h f).sphereDegree = f.sphereDegree :=
  f.sphereDegree_conj_homeomorph h

end SphereHomeomorphConj

section Surjectivity

/-- On `Sⁿ = sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` with `1 ≤ n`, the mapping degree
`ContinuousMap.sphereDegree` is surjective onto `ℤ`. -/
theorem surjective_sphereDegree_euclideanSpace {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (ContinuousMap.sphereDegree (E := EuclideanSpace ℝ (Fin (n + 1)))) :=
  fun d ↦ ⟨TauCeti.sphereDegreeMap n d, TauCeti.sphereDegree_sphereDegreeMap hn d⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- On the unit sphere of any finite-dimensional real normed space `E` with
`2 ≤ Module.finrank ℝ E`, `ContinuousMap.sphereDegree` is surjective onto `ℤ`. -/
theorem surjective_sphereDegree (hE : 2 ≤ Module.finrank ℝ E) :
    Function.Surjective (ContinuousMap.sphereDegree (E := E)) := fun d ↦
  ⟨conjHomeomorph euclideanSphereHomeomorph (TauCeti.sphereDegreeMap (Module.finrank ℝ E - 1) d),
    by rw [sphereDegree_conjHomeomorph, TauCeti.sphereDegree_sphereDegreeMap (by omega)]⟩

/-- If `Module.finrank ℝ E = n + 1` with `1 ≤ n`, then `ContinuousMap.sphereDegree` on `S(E)` is
surjective onto `ℤ`. -/
theorem surjective_sphereDegree_of_finrank_eq {n : ℕ} (hE : Module.finrank ℝ E = n + 1)
    (hn : 1 ≤ n) : Function.Surjective (ContinuousMap.sphereDegree (E := E)) :=
  surjective_sphereDegree (by omega)

end Surjectivity

/-! ### 3. Pointed Hopf degree theorem (`n ≥ 1`) -/

section PointedHopf

private lemma injective_hurewiczIntHom_sphere_one :
    Function.Injective
      (HomotopyGroup.hurewiczIntHom (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
        (TauCeti.sphereNorthPole 1) 0) := by
  let S₁ := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let N₁ := TauCeti.sphereNorthPole 1
  let ι₁ := TauCeti.sphereGenLoop 1
  let φ : S₁ ≃ₜ AddCircle (1 : ℝ) :=
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.trans
      (AddCircle.homeomorphCircle one_ne_zero).symm
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let emul : π_ 1 S₁ N₁ ≃* Multiplicative ℤ :=
    (HomotopyGroup.homeomorphMulEquiv (N := Fin 1) φ N₁).trans
      (HomotopyGroup.pi1MulEquivFundamentalGroup.trans (AddCircle.windingNumberIso (φ N₁)))
  let eadd : Additive (HomotopyGroup (Fin 1) S₁ N₁) ≃+ ℤ :=
    { toEquiv := Additive.toMul.trans (emul.toEquiv.trans Multiplicative.toAdd)
      map_add' a b := by simp }
  have : IsIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι₁) :=
    TauCeti.isIso_hurewicz_sphereGenLoop 0 (ModuleCat.of ℤ ℤ)
  let eH := (asIso (GenLoop.hurewicz (ModuleCat.of ℤ ℤ) ι₁)).toLinearEquiv.toAddEquiv
  let ψ : ℤ →+ ℤ :=
    eH.symm.toAddMonoidHom.comp
      ((HomotopyGroup.hurewiczIntHom S₁ N₁ 0).comp eadd.symm.toAddMonoidHom)
  let c₁ : HomotopyGroup (Fin 1) S₁ N₁ := Quotient.mk _ ι₁
  have hψ_gen : ψ (eadd (Additive.ofMul c₁)) = 1 := by
    simp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    have h1 : HomotopyGroup.hurewiczIntHom S₁ N₁ 0 (Additive.ofMul c₁) = eH 1 := by
      rw [HomotopyGroup.hurewiczIntHom_apply, toMul_ofMul]
      exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ (1 : ℤ))
        (HomotopyGroup.hurewicz_mk (ModuleCat.of ℤ ℤ) 0 ι₁)
    rw [h1, AddEquiv.symm_apply_apply]
  have hψ_mul (k : ℤ) : ψ k = k * ψ 1 := by
    have hk : ψ (k • (1 : ℤ)) = k • ψ 1 := map_zsmul ψ k 1
    simpa only [smul_eq_mul, mul_one] using hk
  have hψ1_ne : ψ 1 ≠ 0 := by
    intro h0
    have := hψ_gen
    rw [hψ_mul, h0, mul_zero] at this
    exact zero_ne_one this
  have hψ_inj : Function.Injective ψ := fun a b hab ↦ by
    rw [hψ_mul a, hψ_mul b] at hab
    exact mul_right_cancel₀ hψ1_ne hab
  intro x y hxy
  have hxy' : ψ (eadd x) = ψ (eadd y) := by
    simp only [ψ, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
    exact congrArg eH.symm hxy
  exact eadd.injective (hψ_inj hxy')

/-- **Pointed Hopf degree theorem on `S^{m+1}`**: two continuous pointed self-maps of
`sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1` fixing `TauCeti.sphereNorthPole (m + 1)` are
homotopic relative to `{TauCeti.sphereNorthPole (m + 1)}` if and only if they have equal mapping
degree. -/
theorem homotopicRel_sphereNorthPole_succ_iff_sphereDegree_eq {m : ℕ}
    {f g : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)}
    (hf : f (TauCeti.sphereNorthPole (m + 1)) = TauCeti.sphereNorthPole (m + 1))
    (hg : g (TauCeti.sphereNorthPole (m + 1)) = TauCeti.sphereNorthPole (m + 1)) :
    f.HomotopicRel g {TauCeti.sphereNorthPole (m + 1)} ↔ f.sphereDegree = g.sphereDegree := by
  refine ⟨fun h ↦ h.homotopic.sphereDegree_eq, fun hd ↦ ?_⟩
  have hhom : f.singularHomologyMap ℤ (m + 1) = g.singularHomologyMap ℤ (m + 1) := by
    rw [f.singularHomologyMap_eq_sphereDegree_smul
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2)),
      g.singularHomologyMap_eq_sphereDegree_smul
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := m + 2)), hd]
  cases m with
  | zero =>
    let S₁ := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
    let N₁ := TauCeti.sphereNorthPole 1
    let e := GenLoop.sphereEquiv 1 S₁ N₁
    have hp : GenLoop.toSphere (e.symm ⟨f, hf⟩) = f :=
      (GenLoop.coe_sphereEquiv_apply _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
    have hq : GenLoop.toSphere (e.symm ⟨g, hg⟩) = g :=
      (GenLoop.coe_sphereEquiv_apply _).symm.trans (congrArg Subtype.val (e.apply_symm_apply _))
    let cf : HomotopyGroup (Fin 1) S₁ N₁ := Quotient.mk _ (e.symm ⟨f, hf⟩)
    let cg : HomotopyGroup (Fin 1) S₁ N₁ := Quotient.mk _ (e.symm ⟨g, hg⟩)
    have hpq : cf = cg := by
      refine Additive.ofMul.injective (injective_hurewiczIntHom_sphere_one ?_)
      rw [HomotopyGroup.hurewiczIntHom_apply, HomotopyGroup.hurewiczIntHom_apply,
        toMul_ofMul, toMul_ofMul]
      change (HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) 0 (Quotient.mk _ (e.symm ⟨f, hf⟩))).hom 1 =
        (HomotopyGroup.hurewicz (ModuleCat.of ℤ ℤ) 0 (Quotient.mk _ (e.symm ⟨g, hg⟩))).hom 1
      rw [HomotopyGroup.hurewicz_mk, HomotopyGroup.hurewicz_mk,
        GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp _ (e.symm ⟨f, hf⟩),
        GenLoop.hurewicz_eq_hurewicz_sphereGenLoop_comp _ (e.symm ⟨g, hg⟩),
        hp, hq, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.comp_apply, LinearMap.comp_apply]
      exact LinearMap.congr_fun hhom _
    simpa only [hp, hq] using GenLoop.homotopic_iff_toSphere.mp (Quotient.exact hpq)
  | succ k =>
    exact homotopicRel_of_singularHomologyMap_eq
      (fun j hj ↦ TauCeti.subsingleton_homotopyGroup_sphere_of_lt (n := k + 2) (by simp)
        (by simpa using hj) _)
      hf hg hhom

/-- **Pointed Hopf degree theorem (`n ≥ 1`)**: for `1 ≤ n`, two continuous pointed self-maps of
`Sⁿ = sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` fixing `TauCeti.sphereNorthPole n` are
homotopic relative to `{TauCeti.sphereNorthPole n}` if and only if they have equal mapping
degree. -/
theorem homotopicRel_sphereNorthPole_iff_sphereDegree_eq {n : ℕ} (hn : 1 ≤ n)
    {f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hf : f (TauCeti.sphereNorthPole n) = TauCeti.sphereNorthPole n)
    (hg : g (TauCeti.sphereNorthPole n) = TauCeti.sphereNorthPole n) :
    f.HomotopicRel g {TauCeti.sphereNorthPole n} ↔ f.sphereDegree = g.sphereDegree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  exact homotopicRel_sphereNorthPole_succ_iff_sphereDegree_eq hf hg

end PointedHopf

/-! ### 4. Free Hopf degree theorem and corollaries (`dim_ℝ E ≥ 2`) -/

section FreeHopf

private lemma exists_pointed_homotopic_euclideanSpace_succ {m : ℕ}
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) :
    ∃ f₀ : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1),
      f₀ (TauCeti.sphereNorthPole (m + 1)) = TauCeti.sphereNorthPole (m + 1) ∧ f.Homotopic f₀ := by
  let F := EuclideanSpace ℝ (Fin (m + 2))
  let N := TauCeti.sphereNorthPole (m + 1)
  let p := f N
  have hrot : ∃ R : ℝ → F ≃ₗᵢ[ℝ] F, Continuous (fun q : ℝ × F ↦ R q.1 q.2) ∧
      (∀ x, R 0 x = x) ∧ R 1 (p : F) = (N : F) := by
    by_cases hpN : (p : F) = -(N : F)
    · obtain ⟨r, hr_det, hr_neg⟩ := TauCeti.exists_det_eq_one_apply_eq_neg (𝕜 := ℝ) (E := F)
        (by rw [finrank_euclideanSpace_fin]; omega) (-(N : F))
      obtain ⟨R, hR_diff, hR0, hR1⟩ := r.exists_contDiff_path_of_det_eq_one hr_det
      refine ⟨R, hR_diff.continuous, hR0, ?_⟩
      rw [hpN, hR1, hr_neg, neg_neg]
    · obtain ⟨R, hR_diff, hR0, hR1, -⟩ := TauCeti.exists_contDiff_path_apply_eq
        (mem_sphere_zero_iff_norm.mp p.property) (mem_sphere_zero_iff_norm.mp N.property) hpN
      exact ⟨R, hR_diff.continuous, hR0, hR1⟩
  obtain ⟨R, hR_cont, hR0, hR1⟩ := hrot
  let f₀ : C(sphere (0 : F) 1, sphere (0 : F) 1) :=
    ⟨fun x ↦ ⟨R 1 (f x : F), mem_sphere_zero_iff_norm.mpr
      (((R 1).norm_map _).trans (mem_sphere_zero_iff_norm.mp (f x).property))⟩,
      (hR_cont.comp (continuous_const.prodMk
        (continuous_subtypeVal.comp f.continuous))).subtype_mk _⟩
  have hf₀N : f₀ N = N := Subtype.ext hR1
  have hH_cont : Continuous (fun z : I × sphere (0 : F) 1 ↦ R (z.1 : ℝ) (f z.2 : F)) :=
    hR_cont.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_subtypeVal.comp (f.continuous.comp continuous_snd)))
  refine ⟨f₀, hf₀N, ⟨{
    toFun z := ⟨R (z.1 : ℝ) (f z.2 : F), mem_sphere_zero_iff_norm.mpr
      (((R (z.1 : ℝ)).norm_map _).trans (mem_sphere_zero_iff_norm.mp (f z.2).property))⟩
    continuous_toFun := hH_cont.subtype_mk _
    map_zero_left x := Subtype.ext (hR0 (f x : F))
    map_one_left x := Subtype.ext (by simp [f₀]) }⟩⟩

/-- **Free Hopf degree theorem on `S^{m+1}`**: two continuous self-maps of
`sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1` are freely homotopic if and only if they have equal
mapping degree. -/
theorem homotopic_iff_sphereDegree_eq_euclideanSpace_succ {m : ℕ}
    {f g : C(sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)} :
    f.Homotopic g ↔ f.sphereDegree = g.sphereDegree := by
  refine ⟨fun h ↦ h.sphereDegree_eq, fun hd ↦ ?_⟩
  obtain ⟨f₀, hf₀N, hff₀⟩ := exists_pointed_homotopic_euclideanSpace_succ f
  obtain ⟨g₀, hg₀N, hgg₀⟩ := exists_pointed_homotopic_euclideanSpace_succ g
  have hd₀ : f₀.sphereDegree = g₀.sphereDegree :=
    hff₀.symm.sphereDegree_eq.trans (hd.trans hgg₀.sphereDegree_eq)
  have hrel := (homotopicRel_sphereNorthPole_succ_iff_sphereDegree_eq hf₀N hg₀N).mpr hd₀
  exact hff₀.trans (hrel.homotopic.trans hgg₀.symm)

/-- **Free Hopf degree theorem on `Sⁿ` (`n ≥ 1`)**: for `1 ≤ n`, two continuous self-maps of
`Sⁿ = sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` are freely homotopic if and only if they have
equal mapping degree. -/
theorem homotopic_iff_sphereDegree_eq_euclideanSpace {n : ℕ} (hn : 1 ≤ n)
    {f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} :
    f.Homotopic g ↔ f.sphereDegree = g.sphereDegree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := n) (by omega)
  exact homotopic_iff_sphereDegree_eq_euclideanSpace_succ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- **Free Hopf degree theorem**: on the unit sphere of any finite-dimensional real normed space
`E` with `2 ≤ Module.finrank ℝ E`, two continuous self-maps are freely homotopic if and only if
they have equal mapping degree. -/
theorem homotopic_iff_sphereDegree_eq (hE : 2 ≤ Module.finrank ℝ E)
    {f g : C(sphere (0 : E) 1, sphere (0 : E) 1)} :
    f.Homotopic g ↔ f.sphereDegree = g.sphereDegree := by
  refine ⟨fun h ↦ h.sphereDegree_eq, fun hd ↦ ?_⟩
  let h := (euclideanSphereHomeomorph (E := E)).symm
  have hfg' : (conjHomeomorph h f).Homotopic (conjHomeomorph h g) := by
    rw [homotopic_iff_sphereDegree_eq_euclideanSpace (by omega),
      sphereDegree_conjHomeomorph, sphereDegree_conjHomeomorph]
    exact hd
  have hback : (conjHomeomorph h.symm (conjHomeomorph h f)).Homotopic
      (conjHomeomorph h.symm (conjHomeomorph h g)) :=
    Homotopic.comp (.refl ⟨h.symm, h.symm.continuous⟩)
      (Homotopic.comp hfg' (.refl ⟨h, h.continuous⟩))
  have hcancel (u : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
      conjHomeomorph h.symm (conjHomeomorph h u) = u := by ext x : 1; simp [conjHomeomorph]
  rwa [hcancel, hcancel] at hback

/-- **Free Hopf degree theorem (indexed dimension form)**: if `Module.finrank ℝ E = n + 1` with
`1 ≤ n`, two continuous self-maps of `sphere (0 : E) 1` are freely homotopic if and only if they
have equal mapping degree. -/
theorem homotopic_iff_sphereDegree_eq_of_finrank_eq {n : ℕ} (hE : Module.finrank ℝ E = n + 1)
    (hn : 1 ≤ n) {f g : C(sphere (0 : E) 1, sphere (0 : E) 1)} :
    f.Homotopic g ↔ f.sphereDegree = g.sphereDegree :=
  homotopic_iff_sphereDegree_eq (by omega)

/-- On the unit sphere of any finite-dimensional real normed space `E` with
`2 ≤ Module.finrank ℝ E`, a continuous self-map `f` is null-homotopic if and only if
`f.sphereDegree = 0`. -/
theorem nullhomotopic_iff_sphereDegree_eq_zero (hE : 2 ≤ Module.finrank ℝ E)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} :
    f.Nullhomotopic ↔ f.sphereDegree = 0 := by
  refine ⟨fun hf ↦ hf.sphereDegree_eq_zero, fun hd ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := NormedSpace.sphere_nonempty (E := E) (x := 0) (r := 1) |>.mpr zero_le_one
  let c : sphere (0 : E) 1 := ⟨p₀, hp₀⟩
  refine ⟨c, (homotopic_iff_sphereDegree_eq hE).mpr ?_⟩
  rw [hd, sphereDegree_const]

/-- On `Sⁿ = sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` with `1 ≤ n`, a continuous self-map `f`
is null-homotopic if and only if `f.sphereDegree = 0`. -/
theorem nullhomotopic_iff_sphereDegree_eq_zero_euclideanSpace {n : ℕ} (hn : 1 ≤ n)
    {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} :
    f.Nullhomotopic ↔ f.sphereDegree = 0 :=
  nullhomotopic_iff_sphereDegree_eq_zero (by rw [finrank_euclideanSpace_fin]; omega)

/-- On the unit sphere of any finite-dimensional real normed space `E` with
`2 ≤ Module.finrank ℝ E`, a continuous self-map `f` admits a two-sided homotopy inverse if and only
if `IsUnit f.sphereDegree`. -/
theorem exists_homotopic_comp_id_iff_isUnit_sphereDegree (hE : 2 ≤ Module.finrank ℝ E)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} :
    (∃ g : C(sphere (0 : E) 1, sphere (0 : E) 1),
      (g.comp f).Homotopic (.id _) ∧ (f.comp g).Homotopic (.id _)) ↔
        IsUnit f.sphereDegree := by
  refine ⟨fun ⟨g, hgf, _⟩ ↦ ?_, fun hu ↦ ?_⟩
  · have hmul : f.sphereDegree * g.sphereDegree = 1 := by
      rw [mul_comm, ← sphereDegree_comp, hgf.sphereDegree_eq, sphereDegree_id]
    exact IsUnit.of_mul_eq_one g.sphereDegree hmul
  · obtain ⟨g, hg⟩ := surjective_sphereDegree hE f.sphereDegree
    have hsq : f.sphereDegree * f.sphereDegree = 1 := by
      rcases Int.isUnit_iff.mp hu with h1 | hm1
      · simp [h1]
      · simp [hm1]
    refine ⟨g, (homotopic_iff_sphereDegree_eq hE).mpr ?_,
      (homotopic_iff_sphereDegree_eq hE).mpr ?_⟩
    · rw [sphereDegree_comp, hg, hsq, sphereDegree_id]
    · rw [sphereDegree_comp, hg, hsq, sphereDegree_id]

/-- On the unit sphere of any finite-dimensional real normed space `E` with
`2 ≤ Module.finrank ℝ E`, `f` admits a two-sided homotopy inverse if and only if
`f.sphereDegree = 1 ∨ f.sphereDegree = -1`. -/
theorem exists_homotopic_comp_id_iff_sphereDegree_eq_one_or_neg_one (hE : 2 ≤ Module.finrank ℝ E)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} :
    (∃ g : C(sphere (0 : E) 1, sphere (0 : E) 1),
      (g.comp f).Homotopic (.id _) ∧ (f.comp g).Homotopic (.id _)) ↔
        f.sphereDegree = 1 ∨ f.sphereDegree = -1 :=
  (exists_homotopic_comp_id_iff_isUnit_sphereDegree hE).trans Int.isUnit_iff

/-- On the unit sphere of any finite-dimensional real normed space `E` with
`2 ≤ Module.finrank ℝ E`, `f` admits a two-sided homotopy inverse if and only if
`|f.sphereDegree| = 1`. -/
theorem exists_homotopic_comp_id_iff_abs_sphereDegree_eq_one (hE : 2 ≤ Module.finrank ℝ E)
    {f : C(sphere (0 : E) 1, sphere (0 : E) 1)} :
    (∃ g : C(sphere (0 : E) 1, sphere (0 : E) 1),
      (g.comp f).Homotopic (.id _) ∧ (f.comp g).Homotopic (.id _)) ↔
        |f.sphereDegree| = 1 :=
  (exists_homotopic_comp_id_iff_sphereDegree_eq_one_or_neg_one hE).trans
    ⟨fun h ↦ by rcases h with h | h <;> simp [h], fun h ↦ eq_or_eq_neg_of_abs_eq h⟩

/-- On `Sⁿ = sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` with `1 ≤ n`, `f` admits a two-sided
homotopy inverse if and only if `IsUnit f.sphereDegree`. -/
theorem exists_homotopic_comp_id_iff_isUnit_sphereDegree_euclideanSpace {n : ℕ} (hn : 1 ≤ n)
    {f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)} :
    (∃ g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (g.comp f).Homotopic (.id _) ∧ (f.comp g).Homotopic (.id _)) ↔
        IsUnit f.sphereDegree :=
  exists_homotopic_comp_id_iff_isUnit_sphereDegree (by rw [finrank_euclideanSpace_fin]; omega)

end FreeHopf

/-! ### 5. Canonical bijection `[S(E), S(E)] ≃ ℤ` on free homotopy classes -/

namespace Homotopic

section SphereDegreeEquiv

attribute [local instance] setoid

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- Canonical bijection `[S(E), S(E)] ≃ ℤ` induced by `ContinuousMap.sphereDegree` for any
finite-dimensional real normed space `E` with `2 ≤ Module.finrank ℝ E`. -/
def sphereDegreeEquiv (hE : 2 ≤ Module.finrank ℝ E) :
    _root_.Quotient (setoid (sphere (0 : E) 1) (sphere (0 : E) 1)) ≃ ℤ where
  toFun := _root_.Quotient.lift ContinuousMap.sphereDegree
    fun _ _ h ↦ (setoid_r_iff.mp h).sphereDegree_eq
  invFun d := _root_.Quotient.mk (setoid _ _)
    (conjHomeomorph euclideanSphereHomeomorph
      (TauCeti.sphereDegreeMap (Module.finrank ℝ E - 1) d))
  left_inv q := _root_.Quotient.inductionOn q fun f ↦
    _root_.Quotient.sound <| setoid_r_iff.mpr <|
      (homotopic_iff_sphereDegree_eq hE).mpr <| by
        rw [_root_.Quotient.lift_mk, sphereDegree_conjHomeomorph,
          TauCeti.sphereDegree_sphereDegreeMap (by omega)]
  right_inv d := by
    rw [_root_.Quotient.lift_mk, sphereDegree_conjHomeomorph,
      TauCeti.sphereDegree_sphereDegreeMap (by omega)]

/-- Explicit definition of `ContinuousMap.Homotopic.sphereDegreeEquiv`. -/
theorem sphereDegreeEquiv_def (hE : 2 ≤ Module.finrank ℝ E) :
    sphereDegreeEquiv hE =
      { toFun := _root_.Quotient.lift ContinuousMap.sphereDegree
          fun _ _ h ↦ (setoid_r_iff.mp h).sphereDegree_eq
        invFun d :=
          let n := Module.finrank ℝ E - 1
          let h := TauCeti.sphereHomeomorphOfFinrankEq
            ((finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1)).trans
              (show Module.finrank ℝ E = n + 1 by omega).symm)
          _root_.Quotient.mk (setoid _ _)
            (ContinuousMap.comp ⟨h, h.continuous⟩
              ((TauCeti.sphereDegreeMap n d).comp ⟨h.symm, h.symm.continuous⟩))
        left_inv := fun q ↦ _root_.Quotient.inductionOn q fun f ↦
          _root_.Quotient.sound <| setoid_r_iff.mpr <|
            (homotopic_iff_sphereDegree_eq hE).mpr <| by
              rw [_root_.Quotient.lift_mk, sphereDegree_conj_homeomorph,
                TauCeti.sphereDegree_sphereDegreeMap (by omega)]
        right_inv := fun d ↦ by
          rw [_root_.Quotient.lift_mk, sphereDegree_conj_homeomorph,
            TauCeti.sphereDegree_sphereDegreeMap (by omega)] } :=
  (rfl)

/-- Evaluating `sphereDegreeEquiv hE` at the homotopy class of `f` yields `f.sphereDegree`. -/
@[simp, grind =]
theorem sphereDegreeEquiv_mk (hE : 2 ≤ Module.finrank ℝ E)
    (f : C(sphere (0 : E) 1, sphere (0 : E) 1)) :
    sphereDegreeEquiv hE (_root_.Quotient.mk (setoid _ _) f) = f.sphereDegree :=
  (rfl)

/-- A chosen representative of `(sphereDegreeEquiv hE).symm d` has mapping degree `d`. -/
@[simp]
theorem sphereDegree_out_sphereDegreeEquiv_symm (hE : 2 ≤ Module.finrank ℝ E) (d : ℤ) :
    ((sphereDegreeEquiv hE).symm d).out.sphereDegree = d := by
  have hmk : _root_.Quotient.mk (setoid _ _) ((sphereDegreeEquiv hE).symm d).out =
      (sphereDegreeEquiv hE).symm d := _root_.Quotient.out_eq _
  simpa only [← sphereDegreeEquiv_mk hE] using
    (congrArg (sphereDegreeEquiv hE) hmk).trans ((sphereDegreeEquiv hE).apply_symm_apply d)

/-- Canonical bijection `[Sⁿ, Sⁿ] ≃ ℤ` (`1 ≤ n`) sending `⟦f⟧ ↦ f.sphereDegree` with explicit
inverse `d ↦ ⟦TauCeti.sphereDegreeMap n d⟧`. -/
def sphereDegreeEuclideanEquiv {n : ℕ} (hn : 1 ≤ n) :
    _root_.Quotient (setoid (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) ≃ ℤ where
  toFun := _root_.Quotient.lift ContinuousMap.sphereDegree
    fun _ _ h ↦ (setoid_r_iff.mp h).sphereDegree_eq
  invFun d := _root_.Quotient.mk (setoid _ _) (TauCeti.sphereDegreeMap n d)
  left_inv q := _root_.Quotient.inductionOn q fun f ↦
    _root_.Quotient.sound <| setoid_r_iff.mpr <|
      (homotopic_iff_sphereDegree_eq_euclideanSpace hn).mpr <| by
        rw [_root_.Quotient.lift_mk, TauCeti.sphereDegree_sphereDegreeMap hn]
  right_inv d := TauCeti.sphereDegree_sphereDegreeMap hn d

/-- Explicit definition of `ContinuousMap.Homotopic.sphereDegreeEuclideanEquiv`. -/
theorem sphereDegreeEuclideanEquiv_def {n : ℕ} (hn : 1 ≤ n) :
    sphereDegreeEuclideanEquiv hn =
      { toFun := _root_.Quotient.lift ContinuousMap.sphereDegree
          fun _ _ h ↦ (setoid_r_iff.mp h).sphereDegree_eq
        invFun d := _root_.Quotient.mk (setoid _ _) (TauCeti.sphereDegreeMap n d)
        left_inv := fun q ↦ _root_.Quotient.inductionOn q fun f ↦
          _root_.Quotient.sound <| setoid_r_iff.mpr <|
            (homotopic_iff_sphereDegree_eq_euclideanSpace hn).mpr <| by
              rw [_root_.Quotient.lift_mk, TauCeti.sphereDegree_sphereDegreeMap hn]
        right_inv := fun d ↦ TauCeti.sphereDegree_sphereDegreeMap hn d } :=
  (rfl)

/-- Evaluating `sphereDegreeEuclideanEquiv hn` at the homotopy class of `f` yields
`f.sphereDegree`. -/
@[simp, grind =]
theorem sphereDegreeEuclideanEquiv_mk {n : ℕ} (hn : 1 ≤ n)
    (f : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    sphereDegreeEuclideanEquiv hn (_root_.Quotient.mk (setoid _ _) f) = f.sphereDegree :=
  (rfl)

/-- The inverse of `sphereDegreeEuclideanEquiv hn` maps `d` to the class of
`TauCeti.sphereDegreeMap n d`. -/
@[simp, grind =]
theorem sphereDegreeEuclideanEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (d : ℤ) :
    (sphereDegreeEuclideanEquiv hn).symm d =
      _root_.Quotient.mk (setoid _ _) (TauCeti.sphereDegreeMap n d) :=
  (rfl)

end SphereDegreeEquiv

end Homotopic

/-! ### 6. Negative boundary witness on `S⁰` (`n = 0`) -/

section BoundaryWitness

/-- Negative boundary witness on `S⁰` showing necessity of `n ≥ 1` in the Hopf degree theorem: the
constant self-maps of `sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` at `sphereNorthPole 0` and
`-sphereNorthPole 0` both have degree `0`, yet are not homotopic. -/
theorem not_homotopic_const_sphereNorthPole_zero_neg :
    ¬ (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (TauCeti.sphereNorthPole 0)).Homotopic
        (ContinuousMap.const (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1)
          (-TauCeti.sphereNorthPole 0)) := by
  rintro ⟨H⟩
  have := TauCeti.discreteTopology_sphere_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) 0 1
  let γ : Path (TauCeti.sphereNorthPole 0) (-TauCeti.sphereNorthPole 0) :=
    H.evalAt (TauCeti.sphereNorthPole 0)
  exact ne_neg_of_mem_unit_sphere ℝ (TauCeti.sphereNorthPole 0)
    (ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace (ZerothHomotopy.sound γ))

/-- Existential boundary witness on `S⁰`: there exist two continuous self-maps of
`sphere (0 : EuclideanSpace ℝ (Fin 1)) 1` with equal `sphereDegree` (`0`) that are not
homotopic. -/
theorem exists_sphereDegree_eq_and_not_homotopic_fin_one :
    ∃ f g : C(sphere (0 : EuclideanSpace ℝ (Fin 1)) 1, sphere (0 : EuclideanSpace ℝ (Fin 1)) 1),
      f.sphereDegree = g.sphereDegree ∧ ¬ f.Homotopic g :=
  ⟨ContinuousMap.const _ (TauCeti.sphereNorthPole 0),
    ContinuousMap.const _ (-TauCeti.sphereNorthPole 0),
    by simp, not_homotopic_const_sphereNorthPole_zero_neg⟩

end BoundaryWitness

end ContinuousMap

end
