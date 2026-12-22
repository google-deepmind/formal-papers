module

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.Algebra.Lie.Cohomology.ChevalleyEilenberg

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Garland's Exterior-Square Central Cover, Second Homology, and Universal Coefficients

This module constructs Garland's exterior-square central cover `LieAlgebra.GarlandCover R L`,
second Lie algebra homology `LieAlgebra.SecondHomology R L`, and the universal coefficient pairing
`LieAlgebra.cohomologyToHomSecondHomology` (with Baer, injective, and field isomorphisms) over an
arbitrary commutative ring `R`.

## Main declarations

* `LieAlgebra.exteriorBracket`, `LieAlgebra.jacobiRelator`, `LieAlgebra.jacobiSubmodule`,
  `LieAlgebra.GarlandCover`, `LieAlgebra.GarlandCover.pair`, `LieAlgebra.GarlandCover.proj`,
  `LieAlgebra.SecondHomology`: Garland's exterior-square cover and second homology `H₂(L; R)`.
* `LieAlgebra.cohomologyToHomSecondHomology`, `LieAlgebra.cohomologyToHomSecondHomologyEquivOfBaer`,
  `LieAlgebra.cohomologyToHomSecondHomologyEquivOfInjective`,
  `LieAlgebra.cohomologyToHomSecondHomologyEquivOfField`: universal coefficient pairing and
  isomorphisms.
-/

public section

universe uR uL uM

namespace LieAlgebra

section GarlandConstruction

private theorem alt_two_swap {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ω : V [⋀^Fin 2]→ₗ[R] N) (x y : V) : ω ![y, x] = -ω ![x, y] := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [h, AlternatingMap.map_swap _ _ (by decide)]

private theorem alt_two_neg_left {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ω : V [⋀^Fin 2]→ₗ[R] N) (x y : V) : ω ![-x, y] = -ω ![x, y] := by
  have h := ω.map_update_smul ![x, y] 0 (-1 : R) x
  have hup₁ : Function.update ![x, y] 0 ((-1 : R) • x) = ![-x, y] := by ext i; fin_cases i <;> simp
  have hup₂ : Function.update ![x, y] 0 x = ![x, y] := by ext i; fin_cases i <;> simp
  rwa [hup₁, hup₂, neg_one_smul] at h

private theorem alt_two_neg_right {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ω : V [⋀^Fin 2]→ₗ[R] N) (x y : V) : ω ![x, -y] = -ω ![x, y] := by
  have h := ω.map_update_smul ![x, y] 1 (-1 : R) y
  have hup₁ : Function.update ![x, y] 1 ((-1 : R) • y) = ![x, -y] := by ext i; fin_cases i <;> simp
  have hup₂ : Function.update ![x, y] 1 y = ![x, y] := by ext i; fin_cases i <;> simp
  rwa [hup₁, hup₂, neg_one_smul] at h

private theorem alt_two_zero_left {R V N : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup N] [Module R N] (ω : V [⋀^Fin 2]→ₗ[R] N) (y : V) : ω ![0, y] = 0 :=
  ω.map_coord_zero 0 rfl

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]

/-- The Lie bracket on `L`, bundled as an alternating map `L [⋀^Fin 2]→ₗ[R] L`. -/
def bracketAlternating : L [⋀^Fin 2]→ₗ[R] L where
  toFun v := ⁅v 0, v 1⁆
  map_update_add' v i a b := by fin_cases i <;> simp [add_lie, lie_add]
  map_update_smul' v i r a := by fin_cases i <;> simp [smul_lie, lie_smul]
  map_eq_zero_of_eq' v i j hv hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (dsimp at hv; rw [hv, lie_self])

variable {R L} in
@[simp, grind =]
theorem bracketAlternating_apply (v : Fin 2 → L) : bracketAlternating R L v = ⁅v 0, v 1⁆ := by rfl

/-- The canonical `R`-linear bracket homomorphism `⋀[R]^2 L →ₗ[R] L` sending `x ∧ y` to `⁅x, y⁆`. -/
noncomputable def exteriorBracket : ⋀[R]^2 L →ₗ[R] L :=
  exteriorPower.alternatingMapLinearEquiv (bracketAlternating R L)

/-- Explicit universal-property formula for `LieAlgebra.exteriorBracket`. -/
theorem exteriorBracket_def :
    exteriorBracket R L = exteriorPower.alternatingMapLinearEquiv (bracketAlternating R L) := by rfl

variable {R L} in
/-- `LieAlgebra.exteriorBracket` evaluates on `exteriorPower.ιMulti R 2 v` as `⁅v 0, v 1⁆`. -/
@[simp, grind =]
theorem exteriorBracket_ιMulti (v : Fin 2 → L) :
    exteriorBracket R L (exteriorPower.ιMulti R 2 v) = ⁅v 0, v 1⁆ := by simp [exteriorBracket_def]

variable {L} in
/-- The Jacobi relator `⁅x, y⁆ ∧ z + ⁅y, z⁆ ∧ x + ⁅z, x⁆ ∧ y` in `⋀[R]^2 L`. -/
def jacobiRelator (x y z : L) : ⋀[R]^2 L :=
  exteriorPower.ιMulti R 2 ![⁅x, y⁆, z] +
    exteriorPower.ιMulti R 2 ![⁅y, z⁆, x] + exteriorPower.ιMulti R 2 ![⁅z, x⁆, y]

variable {L} in
/-- Definitional expansion of `LieAlgebra.jacobiRelator`. -/
theorem jacobiRelator_def (x y z : L) :
    jacobiRelator R x y z =
      exteriorPower.ιMulti R 2 ![⁅x, y⁆, z] +
        exteriorPower.ιMulti R 2 ![⁅y, z⁆, x] + exteriorPower.ιMulti R 2 ![⁅z, x⁆, y] := by rfl

variable {R L} in
/-- Every Jacobi relator lies in the kernel of `LieAlgebra.exteriorBracket`. -/
@[simp, grind =]
theorem exteriorBracket_jacobiRelator (x y z : L) :
    exteriorBracket R L (jacobiRelator R x y z) = 0 := by
  simp only [jacobiRelator_def, map_add, exteriorBracket_ιMulti, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : ⁅⁅y, z⁆, x⁆ = -⁅x, ⁅y, z⁆⁆ := (lie_skew ⁅y, z⁆ x).symm
  have h2 : ⁅⁅z, x⁆, y⁆ = ⁅y, ⁅x, z⁆⁆ := by
    rw [← lie_skew z x, neg_lie, ← lie_skew ⁅x, z⁆ y, neg_neg]
  rw [lie_lie, h1, h2]
  abel

/-- The `R`-submodule of `⋀[R]^2 L` spanned by all Jacobi relators `jacobiRelator R x y z`. -/
def jacobiSubmodule : Submodule R (⋀[R]^2 L) :=
  Submodule.span R {u | ∃ x y z : L, jacobiRelator R x y z = u}

/-- Explicit span formula for `LieAlgebra.jacobiSubmodule`. -/
theorem jacobiSubmodule_def :
    jacobiSubmodule R L = Submodule.span R {u | ∃ x y z : L, jacobiRelator R x y z = u} := by rfl

/-- Characterization of `jacobiSubmodule R L ≤ K` for an `R`-submodule `K`. -/
theorem jacobiSubmodule_le_iff {K : Submodule R (⋀[R]^2 L)} :
    jacobiSubmodule R L ≤ K ↔ ∀ x y z : L, jacobiRelator R x y z ∈ K := by
  rw [jacobiSubmodule_def, Submodule.span_le]
  exact ⟨fun h x y z ↦ h ⟨x, y, z, rfl⟩, by rintro h _ ⟨x, y, z, rfl⟩; exact h x y z⟩

/-- Characterization of `jacobiSubmodule R L = ⊥`. -/
theorem jacobiSubmodule_eq_bot_iff :
    jacobiSubmodule R L = ⊥ ↔ ∀ x y z : L, jacobiRelator R x y z = 0 := by
  rw [jacobiSubmodule_def, Submodule.span_eq_bot]
  exact ⟨fun h x y z ↦ h _ ⟨x, y, z, rfl⟩, by rintro h _ ⟨x, y, z, rfl⟩; exact h x y z⟩

/-- The Jacobi submodule `jacobiSubmodule R L` is contained in `ker (exteriorBracket R L)`. -/
theorem jacobiSubmodule_le_ker_exteriorBracket :
    jacobiSubmodule R L ≤ LinearMap.ker (exteriorBracket R L) :=
  (jacobiSubmodule_le_iff R L).mpr fun x y z ↦
    LinearMap.mem_ker.mpr (exteriorBracket_jacobiRelator x y z)

/-- Garland's exterior-square central cover `(⋀[R]^2 L) ⧸ jacobiSubmodule R L` of `L`. -/
def GarlandCover : Type (max uR uL) := (⋀[R]^2 L) ⧸ jacobiSubmodule R L

/-- Additive commutative group structure on `LieAlgebra.GarlandCover R L`. -/
instance GarlandCover.instAddCommGroup : AddCommGroup (GarlandCover R L) :=
  inferInstanceAs (AddCommGroup ((⋀[R]^2 L) ⧸ jacobiSubmodule R L))

/-- `R`-module structure on `LieAlgebra.GarlandCover R L`. -/
instance GarlandCover.instModule : Module R (GarlandCover R L) :=
  inferInstanceAs (Module R ((⋀[R]^2 L) ⧸ jacobiSubmodule R L))

namespace GarlandCover

/-- Quotient map `⋀[R]^2 L →ₗ[R] GarlandCover R L` modulo `jacobiSubmodule R L`. -/
def mkQ : ⋀[R]^2 L →ₗ[R] GarlandCover R L := (jacobiSubmodule R L).mkQ

/-- Surjectivity of `GarlandCover.mkQ`. -/
theorem mkQ_surjective : Function.Surjective (mkQ R L) := (jacobiSubmodule R L).mkQ_surjective

@[simp, grind =]
theorem ker_mkQ : LinearMap.ker (mkQ R L) = jacobiSubmodule R L := (jacobiSubmodule R L).ker_mkQ

/-- Universal quotient descent from `⋀[R]^2 L` to `GarlandCover R L`. -/
def liftQ {N : Type*} [AddCommGroup N] [Module R N] (f : ⋀[R]^2 L →ₗ[R] N)
    (hf : jacobiSubmodule R L ≤ LinearMap.ker f) : GarlandCover R L →ₗ[R] N :=
  (jacobiSubmodule R L).liftQ f hf

@[simp, grind =]
theorem liftQ_mkQ {N : Type*} [AddCommGroup N] [Module R N] (f : ⋀[R]^2 L →ₗ[R] N)
    (hf : jacobiSubmodule R L ≤ LinearMap.ker f) (w : ⋀[R]^2 L) :
    liftQ R L f hf (mkQ R L w) = f w := by rfl

/-- Canonical alternating pairing `L [⋀^Fin 2]→ₗ[R] GarlandCover R L` sending `![x, y]` to the
coset `⟨x, y⟩` of `x ∧ y` modulo Jacobi relators. -/
def pair : L [⋀^Fin 2]→ₗ[R] GarlandCover R L :=
  (mkQ R L).compAlternatingMap (exteriorPower.ιMulti R 2)

/-- The quotient map `GarlandCover.mkQ` sends the exterior product `ιMulti R 2 v` to
`GarlandCover.pair R L v`. -/
theorem mkQ_ιMulti (v : Fin 2 → L) : mkQ R L (exteriorPower.ιMulti R 2 v) = pair R L v := by rfl

variable {R L} in
/-- Two `R`-linear maps out of `GarlandCover R L` agree iff they agree on all `pair R L ![x, y]`. -/
theorem linearMap_ext {N : Type*} [AddCommGroup N] [Module R N] {f g : GarlandCover R L →ₗ[R] N}
    (h : ∀ x y : L, f (pair R L ![x, y]) = g (pair R L ![x, y])) : f = g := by
  have hmk : f.comp (mkQ R L) = g.comp (mkQ R L) :=
    exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
      rw [← FinVec.etaExpand_eq v]; exact h (v 0) (v 1)
  refine LinearMap.ext fun u ↦ ?_
  obtain ⟨w, rfl⟩ := mkQ_surjective R L u
  exact LinearMap.congr_fun hmk w

/-- Cyclic Jacobi vanishing of `GarlandCover.pair`. -/
@[simp, grind =]
theorem pair_jacobi (x y z : L) :
    pair R L ![⁅x, y⁆, z] + pair R L ![⁅y, z⁆, x] + pair R L ![⁅z, x⁆, y] = 0 := by
  rw [← mkQ_ιMulti, ← mkQ_ιMulti, ← mkQ_ιMulti, ← map_add, ← map_add]
  exact LinearMap.mem_ker.mp ((ker_mkQ R L).symm ▸ Submodule.subset_span ⟨x, y, z, rfl⟩)

/-- The `R`-linear projection `GarlandCover R L →ₗ[R] L` descended from `exteriorBracket R L`. -/
noncomputable def projLinear : GarlandCover R L →ₗ[R] L :=
  liftQ R L (exteriorBracket R L) (jacobiSubmodule_le_ker_exteriorBracket R L)

@[simp, grind =]
theorem projLinear_mkQ (w : ⋀[R]^2 L) :
    projLinear R L (mkQ R L w) = exteriorBracket R L w := by rfl

/-- `GarlandCover.projLinear` maps `pair R L v` to `⁅v 0, v 1⁆`. -/
@[simp, grind =]
theorem projLinear_pair (v : Fin 2 → L) : projLinear R L (pair R L v) = ⁅v 0, v 1⁆ := by
  rw [← mkQ_ιMulti, projLinear_mkQ, exteriorBracket_ιMulti]

private noncomputable def pairBilin : L →ₗ[R] L →ₗ[R] GarlandCover R L :=
  (pair R L).toMultilinearMap.toBilinMap

private theorem pairBilin_apply (x y : L) : pairBilin R L x y = pair R L ![x, y] :=
  MultilinearMap.toBilinMap_apply _ x y

/-- Garland's Lie ring structure on `GarlandCover R L`, with bracket
`⁅u, w⁆ = pair R L ![projLinear R L u, projLinear R L w]`. -/
noncomputable instance instLieRing : LieRing (GarlandCover R L) where
  bracket u w := pair R L ![projLinear R L u, projLinear R L w]
  add_lie u₁ u₂ w := by simp only [map_add, ← pairBilin_apply]; exact LinearMap.add_apply _ _ _
  lie_add u w₁ w₂ := by simp only [map_add, ← pairBilin_apply]
  lie_self u := (pair R L).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  leibniz_lie u₁ u₂ u₃ := by
    change pair R L ![projLinear R L u₁,
        projLinear R L (pair R L ![projLinear R L u₂, projLinear R L u₃])] =
      pair R L ![projLinear R L (pair R L ![projLinear R L u₁, projLinear R L u₂]),
        projLinear R L u₃] +
      pair R L ![projLinear R L u₂,
        projLinear R L (pair R L ![projLinear R L u₁, projLinear R L u₃])]
    set a := projLinear R L u₁; set b := projLinear R L u₂; set c := projLinear R L u₃
    simp only [projLinear_pair, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hbc : pair R L ![a, ⁅b, c⁆] = -pair R L ![⁅b, c⁆, a] := alt_two_swap (pair R L) _ _
    have hac : pair R L ![b, ⁅a, c⁆] = pair R L ![⁅c, a⁆, b] := by
      rw [← lie_skew a c, alt_two_neg_right, alt_two_swap (pair R L) ⁅c, a⁆ b, neg_neg]
    rw [hbc, hac, neg_eq_iff_add_eq_zero]
    calc pair R L ![⁅b, c⁆, a] + (pair R L ![⁅a, b⁆, c] + pair R L ![⁅c, a⁆, b])
        = pair R L ![⁅a, b⁆, c] + pair R L ![⁅b, c⁆, a] + pair R L ![⁅c, a⁆, b] := by
          rw [add_left_comm, add_assoc]
      _ = 0 := pair_jacobi R L a b c

/-- Explicit bracket formula on `GarlandCover R L`. -/
theorem bracket_def (u w : GarlandCover R L) :
    ⁅u, w⁆ = pair R L ![projLinear R L u, projLinear R L w] := by rfl

/-- `R`-Lie algebra structure on `GarlandCover R L`. -/
noncomputable instance instLieAlgebra : LieAlgebra R (GarlandCover R L) where
  lie_smul r u w := by
    rw [bracket_def, bracket_def, ← pairBilin_apply, ← pairBilin_apply, map_smul, map_smul]

/-- Bracket of two generator cosets in `GarlandCover R L`. -/
@[simp, grind =]
theorem lie_pair (v₁ v₂ : Fin 2 → L) :
    ⁅pair R L v₁, pair R L v₂⁆ = pair R L ![⁅v₁ 0, v₁ 1⁆, ⁅v₂ 0, v₂ 1⁆] := by
  rw [bracket_def, projLinear_pair, projLinear_pair]

/-- The canonical `R`-Lie algebra homomorphism `GarlandCover R L →ₗ⁅R⁆ L` sending `⟨x, y⟩` to
`⁅x, y⁆`. -/
noncomputable def proj : GarlandCover R L →ₗ⁅R⁆ L where
  toLinearMap := projLinear R L
  map_lie' {u w} := by
    change projLinear R L ⁅u, w⁆ = ⁅projLinear R L u, projLinear R L w⁆
    rw [bracket_def, projLinear_pair]; rfl

@[simp, grind =]
theorem toLinearMap_proj : (proj R L).toLinearMap = projLinear R L := by rfl

/-- Evaluation of `GarlandCover.proj` agrees with the underlying linear map
`GarlandCover.projLinear`. -/
theorem proj_apply (u : GarlandCover R L) : proj R L u = projLinear R L u := by rfl

/-- `GarlandCover.proj` evaluates on `pair R L v` as `⁅v 0, v 1⁆`. -/
@[simp, grind =]
theorem proj_pair (v : Fin 2 → L) : proj R L (pair R L v) = ⁅v 0, v 1⁆ := by
  rw [proj_apply, projLinear_pair]

/-- The image `(GarlandCover.proj R L).range` equals `(derivedSeries R L 1).toLieSubalgebra`. -/
theorem range_proj : (proj R L).range = (derivedSeries R L 1).toLieSubalgebra := by
  rw [← LieSubalgebra.toSubmodule_inj, LieHom.range_toSubmodule, toLinearMap_proj,
    coe_derivedSeries_one_eq]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨w, rfl⟩ := mkQ_surjective R L u
    have hw : w ∈ (⊤ : Submodule R (⋀[R]^2 L)) := Submodule.mem_top
    rw [← exteriorPower.ιMulti_span] at hw
    change projLinear R L (mkQ R L w) ∈ _
    rw [projLinear_mkQ]
    induction hw using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨v, rfl⟩ := hx; rw [exteriorBracket_ιMulti]
      exact Submodule.subset_span ⟨v 0, v 1, rfl⟩
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx
  · rintro _ ⟨x, y, rfl⟩; exact ⟨pair R L ![x, y], projLinear_pair R L ![x, y]⟩

/-- When `L` is perfect, `GarlandCover.proj R L` is surjective. -/
theorem proj_surjective_of_derivedSeries_eq_top (hL : derivedSeries R L 1 = ⊤) :
    Function.Surjective (proj R L) := by
  rw [← LieHom.range_eq_top, range_proj, hL, LieIdeal.top_toLieSubalgebra]

/-- The kernel of `GarlandCover.proj R L` is central in `GarlandCover R L`. -/
theorem ker_proj_le_center : (proj R L).ker ≤ center R (GarlandCover R L) := by
  intro u hu
  rw [LieModule.mem_maxTrivSubmodule]
  intro w
  have hu0 : projLinear R L u = 0 := by simpa [LieHom.mem_ker, proj_apply] using hu
  rw [← lie_skew, bracket_def, hu0, alt_two_zero_left, neg_zero]

/-- When `L` is perfect, `GarlandCover.proj R L` is a central extension of `L`. -/
theorem isCentralExtension_proj (hL : derivedSeries R L 1 = ⊤) : (proj R L).IsCentralExtension :=
  ⟨proj_surjective_of_derivedSeries_eq_top R L hL, ker_proj_le_center R L⟩

end GarlandCover

/-- Second Lie algebra homology `H₂(L; R)` with trivial coefficients, defined as the central kernel
`(GarlandCover.proj R L).ker` of Garland's exterior-square cover. -/
noncomputable abbrev SecondHomology := (GarlandCover.proj R L).ker

end GarlandConstruction

section UniversalCoefficients

open LieModule.Cohomology

private theorem alt_swap_lie_of_trivial {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    [AddCommGroup M] [Module R M] (ω : L [⋀^Fin 2]→ₗ[R] M) (x z y : L) :
    ω ![⁅z, x⁆, y] = ω ![y, ⁅x, z⁆] := by
  rw [← lie_skew z x, alt_two_neg_left, alt_two_swap ω y ⁅x, z⁆, neg_neg]

section OverCommRing

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (M : Type uM) [AddCommGroup M] [Module R M]
  [LieRingModule L M] [LieModule R L M] [LieModule.IsTrivial L M]

/-- With trivial coefficients, `twoCochainEquiv R L M ω` is a `2`-cocycle iff
`exteriorPower.alternatingMapLinearEquiv ω` vanishes on `jacobiSubmodule R L`. -/
theorem twoCochainEquiv_mem_twoCocycle_iff (ω : L [⋀^Fin 2]→ₗ[R] M) :
    TauCeti.LieModule.Cohomology.twoCochainEquiv R L M ω ∈ twoCocycle R L M ↔
      jacobiSubmodule R L ≤ LinearMap.ker (exteriorPower.alternatingMapLinearEquiv ω) := by
  rw [mem_twoCocycle_iff_of_trivial, jacobiSubmodule_le_iff]
  constructor
  · rintro h x y z
    refine LinearMap.mem_ker.mpr ?_
    simp only [jacobiRelator_def, map_add, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    have hxyz := h x y z
    simp only [TauCeti.LieModule.Cohomology.twoCochainEquiv_apply] at hxyz
    rw [alt_two_swap ω x ⁅y, z⁆, alt_swap_lie_of_trivial ω x z y, hxyz]
    abel
  · intro h x y z
    have hxyz := LinearMap.mem_ker.mp (h x y z)
    simp only [jacobiRelator_def, map_add, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      TauCeti.LieModule.Cohomology.twoCochainEquiv_apply] at hxyz ⊢
    rw [alt_two_swap ω x ⁅y, z⁆, alt_swap_lie_of_trivial ω x z y] at hxyz
    refine sub_eq_zero.mp ?_
    calc ω ![x, ⁅y, z⁆] - (ω ![⁅x, y⁆, z] + ω ![y, ⁅x, z⁆])
        = -(ω ![⁅x, y⁆, z] + -ω ![x, ⁅y, z⁆] + ω ![y, ⁅x, z⁆]) := by abel
      _ = 0 := by rw [hxyz, neg_zero]

private noncomputable def twoCocycleToGarlandFun (c : twoCocycle R L M) :
    GarlandCover R L →ₗ[R] M :=
  GarlandCover.liftQ R L
    (exteriorPower.alternatingMapLinearEquiv
      ((TauCeti.LieModule.Cohomology.twoCochainEquiv R L M).symm c.val))
    ((twoCochainEquiv_mem_twoCocycle_iff R L M _).mp (by simp))

private theorem twoCocycleToGarlandFun_pair (c : twoCocycle R L M) (x y : L) :
    twoCocycleToGarlandFun R L M c (GarlandCover.pair R L ![x, y]) = c.val x y := by
  rw [twoCocycleToGarlandFun, ← GarlandCover.mkQ_ιMulti, GarlandCover.liftQ_mkQ,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    TauCeti.LieModule.Cohomology.twoCochainEquiv_symm_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Canonical `R`-linear equivalence between `twoCocycle R L M` (with trivial `L`-action) and
`GarlandCover R L →ₗ[R] M`. -/
noncomputable def twoCocycleEquivGarlandHom :
    twoCocycle R L M ≃ₗ[R] (GarlandCover R L →ₗ[R] M) where
  toFun := twoCocycleToGarlandFun R L M
  map_add' _ _ := GarlandCover.linearMap_ext fun x y ↦ by
    rw [LinearMap.add_apply, twoCocycleToGarlandFun_pair, twoCocycleToGarlandFun_pair,
      twoCocycleToGarlandFun_pair]; rfl
  map_smul' _ _ := GarlandCover.linearMap_ext fun x y ↦ by
    rw [RingHom.id_apply, LinearMap.smul_apply, twoCocycleToGarlandFun_pair,
      twoCocycleToGarlandFun_pair]; rfl
  invFun g :=
    ⟨TauCeti.LieModule.Cohomology.twoCochainEquiv R L M
      (g.compAlternatingMap (GarlandCover.pair R L)),
     (twoCochainEquiv_mem_twoCocycle_iff R L M _).mpr <| by
       have heq : exteriorPower.alternatingMapLinearEquiv
           (g.compAlternatingMap (GarlandCover.pair R L)) = g.comp (GarlandCover.mkQ R L) :=
         exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ by
           rw [LinearMap.compAlternatingMap_apply, LinearMap.compAlternatingMap_apply,
             exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
             LinearMap.compAlternatingMap_apply, LinearMap.comp_apply, GarlandCover.mkQ_ιMulti]
       rw [heq, ← GarlandCover.ker_mkQ R L]
       exact fun w hw ↦ LinearMap.mem_ker.mpr (by rw [LinearMap.comp_apply, hw, map_zero])⟩
  left_inv c := Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by
    change TauCeti.LieModule.Cohomology.twoCochainEquiv R L M
      ((twoCocycleToGarlandFun R L M c).compAlternatingMap (GarlandCover.pair R L)) x y = c.val x y
    rw [TauCeti.LieModule.Cohomology.twoCochainEquiv_apply, LinearMap.compAlternatingMap_apply,
      twoCocycleToGarlandFun_pair]
  right_inv g := GarlandCover.linearMap_ext fun x y ↦ by
    rw [twoCocycleToGarlandFun_pair, TauCeti.LieModule.Cohomology.twoCochainEquiv_apply,
      LinearMap.compAlternatingMap_apply]

@[simp, grind =]
theorem twoCocycleEquivGarlandHom_apply_pair (c : twoCocycle R L M) (x y : L) :
    twoCocycleEquivGarlandHom R L M c (GarlandCover.pair R L ![x, y]) = c.val x y :=
  twoCocycleToGarlandFun_pair R L M c x y

@[simp]
theorem twoCocycleEquivGarlandHom_d₁₂Cocycle (f : oneCochain R L M) :
    twoCocycleEquivGarlandHom R L M (d₁₂Cocycle R L M f) =
      -(f.comp (GarlandCover.projLinear R L)) := by
  refine GarlandCover.linearMap_ext fun x y ↦ ?_
  rw [twoCocycleEquivGarlandHom_apply_pair, coe_d₁₂Cocycle, LinearMap.neg_apply,
    LinearMap.comp_apply, d₁₂_apply_apply_ofTrivial, GarlandCover.projLinear_pair,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]

/-- Canonical universal-coefficient pairing `secondCohomology R L M →ₗ[R] (SecondHomology R L →ₗ[R]
M)` for any trivial `L`-module `M`. -/
noncomputable def cohomologyToHomSecondHomology :
    secondCohomology R L M →ₗ[R] (SecondHomology R L →ₗ[R] M) :=
  secondCohomologyLift R L M
    ((LinearMap.lcomp R M (LieSubmodule.incl (SecondHomology R L)).toLinearMap).comp
      (twoCocycleEquivGarlandHom R L M).toLinearMap)
    fun f ↦ by
      ext ⟨u, hu⟩
      have hu0 : GarlandCover.projLinear R L u = 0 := by
        simpa [LieHom.mem_ker, GarlandCover.proj_apply] using hu
      change (twoCocycleEquivGarlandHom R L M (d₁₂Cocycle R L M f)) u = 0
      rw [twoCocycleEquivGarlandHom_d₁₂Cocycle]
      simp [hu0]

@[simp, grind =]
theorem cohomologyToHomSecondHomology_mk_apply (c : twoCocycle R L M) (z : SecondHomology R L) :
    cohomologyToHomSecondHomology R L M (secondCohomologyMk R L M c) z =
      twoCocycleEquivGarlandHom R L M c z.val := by
  rw [cohomologyToHomSecondHomology, secondCohomologyLift_mk]
  rfl

variable {R L M} in
/-- When `L` is perfect, `cohomologyToHomSecondHomology R L M` is injective. -/
theorem cohomologyToHomSecondHomology_injective (hL : derivedSeries R L 1 = ⊤) :
    Function.Injective (cohomologyToHomSecondHomology R L M) := by
  have hproj_surj : Function.Surjective (GarlandCover.projLinear R L) := by
    simpa [← GarlandCover.toLinearMap_proj] using
      GarlandCover.proj_surjective_of_derivedSeries_eq_top R L hL
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective R L M q
  rw [LinearMap.mem_ker] at hq
  let g := twoCocycleEquivGarlandHom R L M c
  have hg_ker : LinearMap.ker (GarlandCover.projLinear R L) ≤ LinearMap.ker g := fun u hu ↦ by
    rw [LinearMap.mem_ker]
    have h0 := LinearMap.congr_fun hq
      ⟨u, by simpa [LieHom.mem_ker, GarlandCover.proj_apply] using hu⟩
    simpa [cohomologyToHomSecondHomology_mk_apply, g] using h0
  let eProj := (GarlandCover.projLinear R L).quotKerEquivOfSurjective hproj_surj
  let f : oneCochain R L M :=
    -((LinearMap.ker (GarlandCover.projLinear R L)).liftQ g hg_ker).comp eProj.symm.toLinearMap
  refine (Submodule.mem_bot _).mpr (secondCohomologyMk_eq_zero_iff.mpr ⟨f, ?_⟩)
  apply (twoCocycleEquivGarlandHom R L M).injective
  rw [twoCocycleEquivGarlandHom_d₁₂Cocycle]
  refine LinearMap.ext fun u ↦ ?_
  have he : eProj.symm (GarlandCover.projLinear R L u) = Submodule.Quotient.mk u :=
    eProj.injective (by simp [eProj])
  change -((-((LinearMap.ker (GarlandCover.projLinear R L)).liftQ g hg_ker)
    (eProj.symm (GarlandCover.projLinear R L u)))) = g u
  rw [neg_neg, he, Submodule.liftQ_apply]

variable {R L M} in
/-- When `Module.Baer R M` holds, `cohomologyToHomSecondHomology R L M` is surjective. -/
theorem cohomologyToHomSecondHomology_surjective_of_baer (hM : Module.Baer R M) :
    Function.Surjective (cohomologyToHomSecondHomology R L M) := by
  intro α
  obtain ⟨g, hg⟩ := hM.extension_property (LieSubmodule.incl (SecondHomology R L)).toLinearMap
    Subtype.val_injective α
  refine ⟨secondCohomologyMk R L M ((twoCocycleEquivGarlandHom R L M).symm g), LinearMap.ext ?_⟩
  intro z
  rw [cohomologyToHomSecondHomology_mk_apply, LinearEquiv.apply_symm_apply]
  exact LinearMap.congr_fun hg z

variable {R L M} in
/-- When `L` is perfect and `Module.Baer R M` holds, `cohomologyToHomSecondHomology R L M` is
bijective. -/
theorem cohomologyToHomSecondHomology_bijective_of_baer (hL : derivedSeries R L 1 = ⊤)
    (hM : Module.Baer R M) : Function.Bijective (cohomologyToHomSecondHomology R L M) :=
  ⟨cohomologyToHomSecondHomology_injective hL, cohomologyToHomSecondHomology_surjective_of_baer hM⟩

variable {R L M} in
/-- Universal-coefficient `R`-linear isomorphism `H²(L, M) ≃ₗ[R] Hom_R(H₂(L; R), M)` for perfect
`L` and trivial `L`-module `M` satisfying `Module.Baer R M`. -/
noncomputable def cohomologyToHomSecondHomologyEquivOfBaer (hL : derivedSeries R L 1 = ⊤)
    (hM : Module.Baer R M) : secondCohomology R L M ≃ₗ[R] (SecondHomology R L →ₗ[R] M) :=
  LinearEquiv.ofBijective (cohomologyToHomSecondHomology R L M)
    (cohomologyToHomSecondHomology_bijective_of_baer hL hM)

variable {R L M} in
/-- Universal-coefficient `R`-linear isomorphism `H²(L, M) ≃ₗ[R] Hom_R(H₂(L; R), M)` for perfect
`L` and injective trivial `L`-module `M` (`[Small.{uM} R] [Module.Injective R M]`). -/
noncomputable def cohomologyToHomSecondHomologyEquivOfInjective [Small.{uM} R]
    [inj : Module.Injective R M] (hL : derivedSeries R L 1 = ⊤) :
    secondCohomology R L M ≃ₗ[R] (SecondHomology R L →ₗ[R] M) :=
  cohomologyToHomSecondHomologyEquivOfBaer hL (Module.Baer.of_injective inj)

end OverCommRing

private theorem baer_of_field {K V : Type*} [Field K] [AddCommGroup V] [Module K V] :
    Module.Baer K V := fun I g ↦ by
  rcases eq_bot_or_eq_top I with rfl | rfl
  · refine ⟨0, fun x hx ↦ ?_⟩
    rw [Subsingleton.elim (⟨x, hx⟩ : (⊥ : Ideal K)) 0, map_zero, LinearMap.zero_apply]
  · exact ⟨g.comp (LinearEquiv.ofTop ⊤ rfl).symm.toLinearMap, fun _ _ ↦ rfl⟩

/-- Over a field `K`, every trivial `L`-module `V` over a perfect `K`-Lie algebra `L` satisfies
`secondCohomology K L V ≃ₗ[K] (SecondHomology K L →ₗ[K] V)` across arbitrary universes. -/
noncomputable def cohomologyToHomSecondHomologyEquivOfField {K L V : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [LieModule.IsTrivial L V] (hL : derivedSeries K L 1 = ⊤) :
    secondCohomology K L V ≃ₗ[K] (SecondHomology K L →ₗ[K] V) :=
  cohomologyToHomSecondHomologyEquivOfBaer hL baer_of_field

end UniversalCoefficients

end LieAlgebra
