module

public import PaperLib.Algebra.Lie.Homology.PairComplex

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Relative Triple Chain Complex and Low-Degree Triple Homology

This module constructs the relative Chevalley--Eilenberg triple chain complex
`K_•(L, I, J) = K_•(L, I) ∩ K_•(L, J)` of a Lie algebra `L` with two Lie ideals
`I, J : LieIdeal R L` over an arbitrary commutative ring `R`. It develops its low-degree
structure (`K₀ = 0`, `K₁ = I ∩ J`, `K₂` span and `H₁ ≃ (I ∩ J) ⧸ ([L, I ∩ J] + [I, J])` under
compatible splittings and over any field), defines triple homology `LieAlgebra.tripleHomology`
and the triple Schur multiplier `LieAlgebra.TripleMultiplier`, and provides the explicit
cycle-modulo-boundary quotient interface `LieAlgebra.tripleMultiplierQuotEquiv` and
`LieAlgebra.tripleMultiplierMk`.

## Main declarations

* `LieAlgebra.tripleChainSubmodule`, `LieAlgebra.tripleChainDiff`,
  `LieAlgebra.tripleChainComplex`, `LieAlgebra.tripleChainComplexIncl`,
  `LieAlgebra.tripleHomology`, `LieAlgebra.TripleMultiplier`: relative triple chain complex,
  homology, and triple Schur multiplier `M(L, I, J) = H₂(K_•(L, I, J))`.
* `LieAlgebra.tripleChainSubmodule_two_eq_span`, `LieAlgebra.tripleHomologyOneEquiv`,
  `LieAlgebra.tripleHomologyOneEquivOfField`: degree-`2` span and degree-`1` homology
  identification `H₁(K_•(L, I, J)) ≃ₗ[R] (I ∩ J) ⧸ ([L, I ∩ J] + [I, J])`.
* `LieAlgebra.tripleMultiplierQuotEquiv`, `LieAlgebra.tripleMultiplierMk`,
  `LieAlgebra.tripleMultiplierMk_eq_homologyπ`: explicit `2`-cycle-modulo-`2`-boundary quotient
  interface for `TripleMultiplier R L I J`.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL

open CategoryTheory Limits

namespace LieAlgebra

section TripleChainComplex

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (I J : LieIdeal R L)

/-- The degree-`n` submodule `Kₙ(L, I, J) = Kₙ(L, I) ∩ Kₙ(L, J)` forming the relative triple
chain complex of `(L, I, J)`. -/
@[expose] noncomputable def tripleChainSubmodule (n : ℕ) : Submodule R (⋀[R]^n L) :=
  pairChainSubmodule R L I n ⊓ pairChainSubmodule R L J n

/-- Definitional intersection formula for `LieAlgebra.tripleChainSubmodule`. -/
theorem tripleChainSubmodule_def (n : ℕ) :
    tripleChainSubmodule R L I J n = pairChainSubmodule R L I n ⊓ pairChainSubmodule R L J n := by
  rfl

variable {R L I J}

/-- An element `w : ⋀[R]^n L` lies in `tripleChainSubmodule R L I J n` iff both
`exteriorPower.map n I.mkQ` and `exteriorPower.map n J.mkQ` vanish on it. -/
@[simp, grind =]
theorem mem_tripleChainSubmodule_iff {n : ℕ} {w : ⋀[R]^n L} :
    w ∈ tripleChainSubmodule R L I J n ↔
      exteriorPower.map n I.mkQ.toLinearMap w = 0 ∧
        exteriorPower.map n J.mkQ.toLinearMap w = 0 := by
  rw [tripleChainSubmodule_def, Submodule.mem_inf, mem_pairChainSubmodule_iff,
    mem_pairChainSubmodule_iff]

variable (R L I J)

/-- In degree `0`, `tripleChainSubmodule R L I J 0` vanishes. -/
@[simp]
theorem tripleChainSubmodule_zero_eq_bot : tripleChainSubmodule R L I J 0 = ⊥ := by
  rw [tripleChainSubmodule_def, pairChainSubmodule_zero_eq_bot, bot_inf_eq]

/-- In degree `1`, `tripleChainSubmodule R L I J 1` is the pullback of `(I ⊓ J)` along
`exteriorPower.oneEquiv R L`. -/
theorem tripleChainSubmodule_one_eq_comap :
    tripleChainSubmodule R L I J 1 =
      (I ⊓ J).toSubmodule.comap (exteriorPower.oneEquiv R L).toLinearMap := by
  rw [tripleChainSubmodule_def, pairChainSubmodule_one_eq_comap, pairChainSubmodule_one_eq_comap,
    ← Submodule.comap_inf]
  rfl

/-- The restricted Chevalley--Eilenberg differential
`tripleChainSubmodule R L I J (n + 1) →ₗ[R] tripleChainSubmodule R L I J n`. -/
@[expose] noncomputable def tripleChainDiff (n : ℕ) :
    tripleChainSubmodule R L I J (n + 1) →ₗ[R] tripleChainSubmodule R L I J n :=
  (ceChainDiff R L n).restrict fun w hw ↦ by
    rw [mem_tripleChainSubmodule_iff] at hw ⊢
    exact ⟨by rw [← ceChainDiff_map I.mkQ n w, hw.1, map_zero],
      by rw [← ceChainDiff_map J.mkQ n w, hw.2, map_zero]⟩

variable {R L I J}

/-- Coercion of `tripleChainDiff R L I J n w` to `⋀[R]^n L` agrees with
`ceChainDiff R L n w.1`. -/
@[simp, grind =]
theorem coe_tripleChainDiff (n : ℕ) (w : tripleChainSubmodule R L I J (n + 1)) :
    (tripleChainDiff R L I J n w : ⋀[R]^n L) = ceChainDiff R L n w.val := by
  rfl

/-- In degree zero, `tripleChainDiff R L I J 0` vanishes identically. -/
@[simp]
theorem tripleChainDiff_zero : tripleChainDiff R L I J 0 = 0 :=
  LinearMap.ext fun _ ↦ Subtype.ext <| by simp

/-- Consecutive triple differentials compose to zero. -/
theorem tripleChainDiff_comp_tripleChainDiff (n : ℕ) :
    (tripleChainDiff R L I J n).comp (tripleChainDiff R L I J (n + 1)) = 0 :=
  LinearMap.ext fun _ ↦ Subtype.ext <| by simp [ceChainDiff_ceChainDiff]

variable (R L I J)

/-- The relative triple chain complex `K_•(L, I, J) = K_•(L, I) ∩ K_•(L, J)` in
`ChainComplex (ModuleCat.{max uR uL} R) ℕ`. -/
@[expose] noncomputable def tripleChainComplex : ChainComplex (ModuleCat.{max uR uL} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (tripleChainSubmodule R L I J n))
    (fun n ↦ ModuleCat.ofHom (tripleChainDiff R L I J n))
    fun n ↦ ModuleCat.hom_ext (tripleChainDiff_comp_tripleChainDiff n)

/-- The degree-`n` object of `tripleChainComplex R L I J`. -/
@[simp]
theorem tripleChainComplex_X (n : ℕ) :
    (tripleChainComplex R L I J).X n = ModuleCat.of R (tripleChainSubmodule R L I J n) := by
  rfl

/-- The differential `(n + 1) → n` of `tripleChainComplex R L I J`. -/
theorem tripleChainComplex_d (n : ℕ) :
    (tripleChainComplex R L I J).d (n + 1) n = ModuleCat.ofHom (tripleChainDiff R L I J n) := by
  simp [tripleChainComplex]

/-- The degree `1 → 0` differential of `tripleChainComplex R L I J` is zero. -/
theorem tripleChainComplex_d_one_zero : (tripleChainComplex R L I J).d 1 0 = 0 := by
  rw [tripleChainComplex_d, tripleChainDiff_zero]
  exact ModuleCat.ofHom_zero

/-- The canonical inclusion chain map `tripleChainComplex R L I J ⟶ pairChainComplex R L J`. -/
@[expose] noncomputable def tripleChainComplexIncl :
    tripleChainComplex R L I J ⟶ pairChainComplex R L J :=
  ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (Submodule.inclusion (inf_le_right :
      tripleChainSubmodule R L I J n ≤ pairChainSubmodule R L J n)))
    fun n ↦ by
      rw [pairChainComplex_d, tripleChainComplex_d]
      exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- In degree `n`, `tripleChainComplexIncl R L I J` is the submodule inclusion into
`pairChainSubmodule R L J n`. -/
@[simp]
theorem tripleChainComplexIncl_f (n : ℕ) :
    (tripleChainComplexIncl R L I J).f n =
      ModuleCat.ofHom (Submodule.inclusion (inf_le_right :
        tripleChainSubmodule R L I J n ≤ pairChainSubmodule R L J n)) := by
  rfl

/-- The `n`-th homology `Hₙ(K_•(L, I, J))` of the relative triple chain complex. -/
noncomputable abbrev tripleHomology (n : ℕ) : ModuleCat.{max uR uL} R :=
  (tripleChainComplex R L I J).homology n

/-- The Schur multiplier `M(L, I, J) = H₂(K_•(L, I, J))` of a Lie algebra triple `(L, I, J)`. -/
noncomputable abbrev TripleMultiplier : ModuleCat.{max uR uL} R :=
  tripleHomology R L I J 2

/-- Zeroth triple homology `H₀(K_•(L, I, J))` is subsingleton (`0`). -/
theorem subsingleton_tripleHomology_zero : Subsingleton (tripleHomology R L I J 0) := by
  have hsubX : Subsingleton (tripleChainSubmodule R L I J 0) := by
    rw [tripleChainSubmodule_zero_eq_bot]; infer_instance
  have hsubC : Subsingleton ((tripleChainComplex R L I J).cycles 0) :=
    ⟨fun a b ↦ ((ModuleCat.mono_iff_injective ((tripleChainComplex R L I J).iCycles 0)).mp
      inferInstance) (hsubX.elim _ _)⟩
  exact ((ModuleCat.epi_iff_surjective ((tripleChainComplex R L I J).homologyπ 0)).mp
    inferInstance).subsingleton

/-- Zeroth triple homology `H₀(K_•(L, I, J))` is a zero object in `ModuleCat R`. -/
theorem isZero_tripleHomology_zero : IsZero (tripleHomology R L I J 0) := by
  have hsub := subsingleton_tripleHomology_zero R L I J
  rw [IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _

end TripleChainComplex

section TripleDegreeTwoAndOne

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (I J : LieIdeal R L)

private noncomputable def tripleTwoSpan : Submodule R (⋀[R]^2 L) :=
  Submodule.span R {w | ∃ (z : ↥(I ⊓ J)) (x : L), w = exteriorPower.ιMulti R 2 ![z.val, x]} ⊔
    Submodule.span R {w | ∃ (a : I) (b : J), w = exteriorPower.ιMulti R 2 ![a.val, b.val]}

private lemma tripleTwoSpan_le : tripleTwoSpan R L I J ≤ tripleChainSubmodule R L I J 2 := by
  refine sup_le ?_ ?_ <;> rw [Submodule.span_le]
  · rintro _ ⟨z, x, rfl⟩
    rw [SetLike.mem_coe, mem_tripleChainSubmodule_iff, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti]
    have hzI : I.mkQ z.val = 0 := I.mkQ_eq_zero.mpr z.property.1
    have hzJ : J.mkQ z.val = 0 := J.mkQ_eq_zero.mpr z.property.2
    have hI : I.mkQ.toLinearMap ∘ ![z.val, x] = ![0, I.mkQ x] := by
      ext i; fin_cases i <;> simp [hzI]
    have hJ : J.mkQ.toLinearMap ∘ ![z.val, x] = ![0, J.mkQ x] := by
      ext i; fin_cases i <;> simp [hzJ]
    rw [hI, hJ]
    exact ⟨(exteriorPower.ιMulti R 2).map_coord_zero 0 rfl,
      (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl⟩
  · rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, mem_tripleChainSubmodule_iff, exteriorPower.map_apply_ιMulti,
      exteriorPower.map_apply_ιMulti]
    have ha : I.mkQ a.val = 0 := I.mkQ_eq_zero.mpr a.property
    have hb : J.mkQ b.val = 0 := J.mkQ_eq_zero.mpr b.property
    have hI : I.mkQ.toLinearMap ∘ ![a.val, b.val] = ![0, I.mkQ b.val] := by
      ext i; fin_cases i <;> simp [ha]
    have hJ : J.mkQ.toLinearMap ∘ ![a.val, b.val] = ![J.mkQ a.val, 0] := by
      ext i; fin_cases i <;> simp [hb]
    rw [hI, hJ]
    exact ⟨(exteriorPower.ιMulti R 2).map_coord_zero 0 rfl,
      (exteriorPower.ιMulti R 2).map_coord_zero 1 rfl⟩

private lemma ιMulti_two_add_left' {A : Type*} [AddCommGroup A] [Module R A] (a b c : A) :
    exteriorPower.ιMulti R 2 ![a + b, c] =
      exteriorPower.ιMulti R 2 ![a, c] + exteriorPower.ιMulti R 2 ![b, c] := by
  have hu0 : ![a + b, c] = Function.update ![a, c] 0 (a + b) := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![a, c] 0 a = ![a, c] := by ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![a, c] 0 b = ![b, c] := by ext i; fin_cases i <;> rfl
  rw [hu0, AlternatingMap.map_update_add, hu1, hu2]

private lemma ιMulti_two_swap' {A : Type*} [AddCommGroup A] [Module R A] (x y : A) :
    exteriorPower.ιMulti R 2 ![y, x] = -exteriorPower.ιMulti R 2 ![x, y] := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [h, AlternatingMap.map_swap _ _ (by decide)]

/-- Over any commutative ring `R`, if `(I, J)` admits a compatible `R`-module splitting
`I = (I ∩ J) ⊕ V₁`, `J = (I ∩ J) ⊕ V₂`, and `L = (I + J) ⊕ V₃`, then `K₂(L, I, J)` is spanned by
`z ∧ x` (`z ∈ I ∩ J`, `x ∈ L`) and `a ∧ b` (`a ∈ I`, `b ∈ J`). -/
theorem tripleChainSubmodule_two_eq_span {V₁ V₂ V₃ : Submodule R L}
    (hI_sup : (I ⊓ J).toSubmodule ⊔ V₁ = I.toSubmodule)
    (hI_disj : Disjoint (I ⊓ J).toSubmodule V₁)
    (hJ_sup : (I ⊓ J).toSubmodule ⊔ V₂ = J.toSubmodule)
    (hJ_disj : Disjoint (I ⊓ J).toSubmodule V₂)
    (hL_compl : IsCompl (I.toSubmodule ⊔ J.toSubmodule) V₃) :
    tripleChainSubmodule R L I J 2 =
      Submodule.span R
          {w | ∃ (z : ↥(I ⊓ J)) (x : L), w = exteriorPower.ιMulti R 2 ![z.val, x]} ⊔
        Submodule.span R
          {w | ∃ (a : I) (b : J), w = exteriorPower.ιMulti R 2 ![a.val, b.val]} := by
  refine le_antisymm ?_ (tripleTwoSpan_le R L I J)
  have hV₁_le : V₁ ≤ I.toSubmodule := hI_sup ▸ le_sup_right
  have hV₂_le : V₂ ≤ J.toSubmodule := hJ_sup ▸ le_sup_right
  have hI_disj_V₂ : Disjoint I.toSubmodule V₂ := by
    rw [disjoint_iff] at hJ_disj ⊢
    refine le_antisymm ?_ bot_le
    intro x ⟨hxI, hxV₂⟩
    have hxJ : x ∈ J.toSubmodule := hV₂_le hxV₂
    exact hJ_disj ▸ Submodule.mem_inf.mpr ⟨⟨hxI, hxJ⟩, hxV₂⟩
  have hJ_disj_V₁ : Disjoint J.toSubmodule V₁ := by
    rw [disjoint_iff] at hI_disj ⊢
    refine le_antisymm ?_ bot_le
    intro x ⟨hxJ, hxV₁⟩
    have hxI : x ∈ I.toSubmodule := hV₁_le hxV₁
    exact hI_disj ▸ Submodule.mem_inf.mpr ⟨⟨hxI, hxJ⟩, hxV₁⟩
  have hIJ_sup_V₂ : I.toSubmodule ⊔ V₂ = I.toSubmodule ⊔ J.toSubmodule := by
    refine le_antisymm (sup_le le_sup_left (hV₂_le.trans le_sup_right)) ?_
    refine sup_le le_sup_left ?_
    rw [← hJ_sup]
    exact sup_le (show (I ⊓ J).toSubmodule ≤ I.toSubmodule ⊔ V₂ from
      (show (I ⊓ J).toSubmodule ≤ I.toSubmodule from inf_le_left).trans le_sup_left) le_sup_right
  have hJI_sup_V₁ : J.toSubmodule ⊔ V₁ = I.toSubmodule ⊔ J.toSubmodule := by
    refine le_antisymm (sup_le le_sup_right (hV₁_le.trans le_sup_left)) ?_
    refine sup_le ?_ le_sup_left
    rw [← hI_sup]
    exact sup_le (show (I ⊓ J).toSubmodule ≤ J.toSubmodule ⊔ V₁ from
      (show (I ⊓ J).toSubmodule ≤ J.toSubmodule from inf_le_right).trans le_sup_left) le_sup_right
  have hCompl_I : IsCompl I.toSubmodule (V₂ ⊔ V₃) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      refine le_antisymm ?_ bot_le
      intro x ⟨hxI, hx₂₃⟩
      obtain ⟨v₂, hv₂, v₃, hv₃, rfl⟩ := Submodule.mem_sup.mp hx₂₃
      have hv₃_mem : v₃ ∈ (I.toSubmodule ⊔ J.toSubmodule) ⊓ V₃ := by
        refine ⟨?_, hv₃⟩
        have hsub : v₂ + v₃ - v₂ ∈ I.toSubmodule ⊔ J.toSubmodule :=
          sub_mem (Submodule.mem_sup_left hxI) (Submodule.mem_sup_right (hV₂_le hv₂))
        simpa using hsub
      have hv₃0 : v₃ = 0 := hL_compl.disjoint.le_bot hv₃_mem
      subst hv₃0
      rw [add_zero] at hxI ⊢
      exact hI_disj_V₂.le_bot ⟨hxI, hv₂⟩
    · rw [codisjoint_iff]
      calc I.toSubmodule ⊔ (V₂ ⊔ V₃)
          = (I.toSubmodule ⊔ V₂) ⊔ V₃ := (sup_assoc _ _ _).symm
        _ = (I.toSubmodule ⊔ J.toSubmodule) ⊔ V₃ := by rw [hIJ_sup_V₂]
        _ = ⊤ := hL_compl.codisjoint.eq_top
  have hCompl_J : IsCompl J.toSubmodule (V₁ ⊔ V₃) := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff]
      refine le_antisymm ?_ bot_le
      intro x ⟨hxJ, hx₁₃⟩
      obtain ⟨v₁, hv₁, v₃, hv₃, rfl⟩ := Submodule.mem_sup.mp hx₁₃
      have hv₃_mem : v₃ ∈ (I.toSubmodule ⊔ J.toSubmodule) ⊓ V₃ := by
        refine ⟨?_, hv₃⟩
        have hsub : v₁ + v₃ - v₁ ∈ I.toSubmodule ⊔ J.toSubmodule :=
          sub_mem (Submodule.mem_sup_right hxJ) (Submodule.mem_sup_left (hV₁_le hv₁))
        simpa using hsub
      have hv₃0 : v₃ = 0 := hL_compl.disjoint.le_bot hv₃_mem
      subst hv₃0
      rw [add_zero] at hxJ ⊢
      exact hJ_disj_V₁.le_bot ⟨hxJ, hv₁⟩
    · rw [codisjoint_iff]
      calc J.toSubmodule ⊔ (V₁ ⊔ V₃)
          = (J.toSubmodule ⊔ V₁) ⊔ V₃ := (sup_assoc _ _ _).symm
        _ = (I.toSubmodule ⊔ J.toSubmodule) ⊔ V₃ := by rw [hJI_sup_V₁]
        _ = ⊤ := hL_compl.codisjoint.eq_top
  let p₃ : L →ₗ[R] L := V₃.projection (I.toSubmodule ⊔ J.toSubmodule) hL_compl.symm
  let p₂₃ : L →ₗ[R] L := (V₂ ⊔ V₃).projection I.toSubmodule hCompl_I.symm
  let p₁₃ : L →ₗ[R] L := (V₁ ⊔ V₃).projection J.toSubmodule hCompl_J.symm
  let p₁ : L →ₗ[R] L := p₁₃ - p₃
  let p₂ : L →ₗ[R] L := p₂₃ - p₃
  let p₀ : L →ₗ[R] L := LinearMap.id - p₂₃ - p₁₃ + p₃
  have hp₃_I : I.toSubmodule ≤ LinearMap.ker p₃ := by
    rw [Submodule.ker_projection]
    exact le_sup_left
  have hp₂₃_I : I.toSubmodule ≤ LinearMap.ker p₂₃ := by
    rw [Submodule.ker_projection]
  have hp₁₃_J : J.toSubmodule ≤ LinearMap.ker p₁₃ := by
    rw [Submodule.ker_projection]
  have hp₃_mem : ∀ x : L, p₃ x ∈ V₃ := fun x ↦ Submodule.projection_apply_mem _ x
  have hp₂₃_mem : ∀ x : L, p₂₃ x ∈ V₂ ⊔ V₃ := fun x ↦ Submodule.projection_apply_mem _ x
  have hp₁₃_mem : ∀ x : L, p₁₃ x ∈ V₁ ⊔ V₃ := fun x ↦ Submodule.projection_apply_mem _ x
  have hp₃_idem : ∀ x : L, x - p₃ x ∈ I.toSubmodule ⊔ J.toSubmodule := fun x ↦ by
    have h := Submodule.projection_add_projection_eq_self hL_compl x
    rw [← eq_sub_of_add_eq h]
    exact Submodule.projection_apply_mem hL_compl x
  have hp₂₃_sub : ∀ x : L, x - p₂₃ x ∈ I.toSubmodule := fun x ↦ by
    have h := Submodule.projection_add_projection_eq_self hCompl_I x
    rw [← eq_sub_of_add_eq h]
    exact Submodule.projection_apply_mem hCompl_I x
  have hp₁₃_sub : ∀ x : L, x - p₁₃ x ∈ J.toSubmodule := fun x ↦ by
    have h := Submodule.projection_add_projection_eq_self hCompl_J x
    rw [← eq_sub_of_add_eq h]
    exact Submodule.projection_apply_mem hCompl_J x
  have hp₂_mem : ∀ x : L, p₂ x ∈ V₂ := fun x ↦ by
    obtain ⟨v₂, hv₂, v₃, hv₃, h23⟩ := Submodule.mem_sup.mp (hp₂₃_mem x)
    have hdiff : v₃ - p₃ x ∈ (I.toSubmodule ⊔ J.toSubmodule) ⊓ V₃ := by
      refine ⟨?_, sub_mem hv₃ (hp₃_mem x)⟩
      have h1 : x - p₂₃ x ∈ I.toSubmodule ⊔ J.toSubmodule :=
        Submodule.mem_sup_left (hp₂₃_sub x)
      have h2 : x - p₃ x ∈ I.toSubmodule ⊔ J.toSubmodule := hp₃_idem x
      have h3 : p₂₃ x - p₃ x ∈ I.toSubmodule ⊔ J.toSubmodule := by
        simpa using sub_mem h2 h1
      have h4 : (p₂₃ x - p₃ x) - v₂ = v₃ - p₃ x := by rw [← h23]; abel
      rw [← h4]
      exact sub_mem h3 (Submodule.mem_sup_right (hV₂_le hv₂))
    have hv₃_eq : v₃ = p₃ x := sub_eq_zero.mp (hL_compl.disjoint.le_bot hdiff)
    change p₂₃ x - p₃ x ∈ V₂
    rw [← h23, hv₃_eq, add_sub_cancel_right]
    exact hv₂
  have hp₁_mem : ∀ x : L, p₁ x ∈ V₁ := fun x ↦ by
    obtain ⟨v₁, hv₁, v₃, hv₃, h13⟩ := Submodule.mem_sup.mp (hp₁₃_mem x)
    have hdiff : v₃ - p₃ x ∈ (I.toSubmodule ⊔ J.toSubmodule) ⊓ V₃ := by
      refine ⟨?_, sub_mem hv₃ (hp₃_mem x)⟩
      have h1 : x - p₁₃ x ∈ I.toSubmodule ⊔ J.toSubmodule :=
        Submodule.mem_sup_right (hp₁₃_sub x)
      have h2 : x - p₃ x ∈ I.toSubmodule ⊔ J.toSubmodule := hp₃_idem x
      have h3 : p₁₃ x - p₃ x ∈ I.toSubmodule ⊔ J.toSubmodule := by
        simpa using sub_mem h2 h1
      have h4 : (p₁₃ x - p₃ x) - v₁ = v₃ - p₃ x := by rw [← h13]; abel
      rw [← h4]
      exact sub_mem h3 (Submodule.mem_sup_left (hV₁_le hv₁))
    have hv₃_eq : v₃ = p₃ x := sub_eq_zero.mp (hL_compl.disjoint.le_bot hdiff)
    change p₁₃ x - p₃ x ∈ V₁
    rw [← h13, hv₃_eq, add_sub_cancel_right]
    exact hv₁
  have hp₀_mem : ∀ x : L, p₀ x ∈ (I ⊓ J).toSubmodule := fun x ↦ by
    change x - p₂₃ x - p₁₃ x + p₃ x ∈ (I ⊓ J).toSubmodule
    have hI : x - p₂₃ x - p₁₃ x + p₃ x ∈ I.toSubmodule := by
      have hsub : x - p₂₃ x - (p₁₃ x - p₃ x) = x - p₂₃ x - p₁₃ x + p₃ x := by abel
      rw [← hsub]
      exact sub_mem (hp₂₃_sub x) (hV₁_le (hp₁_mem x))
    have hJ : x - p₂₃ x - p₁₃ x + p₃ x ∈ J.toSubmodule := by
      have hsub : x - p₁₃ x - (p₂₃ x - p₃ x) = x - p₂₃ x - p₁₃ x + p₃ x := by abel
      rw [← hsub]
      exact sub_mem (hp₁₃_sub x) (hV₂_le (hp₂_mem x))
    exact ⟨hI, hJ⟩
  let S := tripleTwoSpan R L I J
  have hmem_z : ∀ (z : L), z ∈ I ⊓ J → ∀ y : L, exteriorPower.ιMulti R 2 ![z, y] ∈ S :=
    fun z hz y ↦ Submodule.mem_sup_left (Submodule.subset_span ⟨⟨z, hz⟩, y, rfl⟩)
  have hmem_z' : ∀ (x : L) (z : L), z ∈ I ⊓ J → exteriorPower.ιMulti R 2 ![x, z] ∈ S :=
    fun x z hz ↦ by
      rw [ιMulti_two_swap']
      exact Submodule.neg_mem _ (hmem_z z hz x)
  have hmem_IJ : ∀ a ∈ I, ∀ b ∈ J, exteriorPower.ιMulti R 2 ![a, b] ∈ S :=
    fun a ha b hb ↦ Submodule.mem_sup_right (Submodule.subset_span ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩)
  have hmem_JI : ∀ b ∈ J, ∀ a ∈ I, exteriorPower.ιMulti R 2 ![b, a] ∈ S :=
    fun b hb a ha ↦ by
      rw [ιMulti_two_swap']
      exact Submodule.neg_mem _ (hmem_IJ a ha b hb)
  have h_elim : ∀ w : ⋀[R]^2 L,
      w - exteriorPower.map 2 p₂₃ w - exteriorPower.map 2 p₁₃ w +
        exteriorPower.map 2 p₃ w ∈ S := by
    have hle : Submodule.map
        (LinearMap.id - exteriorPower.map 2 p₂₃ - exteriorPower.map 2 p₁₃ +
          exteriorPower.map 2 p₃) ⊤ ≤ S := by
      rw [← exteriorPower.ιMulti_span, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sub_apply,
        LinearMap.id_apply, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti,
        exteriorPower.map_apply_ιMulti]
      have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
      rw [hv]
      set x := v 0
      set y := v 1
      have hsplit_x : x = p₀ x + (p₁ x + p₂ x + p₃ x) := by
        dsimp [p₀, p₁, p₂]; abel
      have hsplit_y : y = p₀ y + (p₁ y + p₂ y + p₃ y) := by
        dsimp [p₀, p₁, p₂]; abel
      have hp₂₃_x : p₂₃ x = p₂ x + p₃ x := by dsimp [p₂]; abel
      have hp₂₃_y : p₂₃ y = p₂ y + p₃ y := by dsimp [p₂]; abel
      have hp₁₃_x : p₁₃ x = p₁ x + p₃ x := by dsimp [p₁]; abel
      have hp₁₃_y : p₁₃ y = p₁ y + p₃ y := by dsimp [p₁]; abel
      change exteriorPower.ιMulti R 2 ![x, y] -
          exteriorPower.ιMulti R 2 ![p₂₃ x, p₂₃ y] -
          exteriorPower.ιMulti R 2 ![p₁₃ x, p₁₃ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₃ y] ∈ S
      have hy_exp : ∀ u : L, exteriorPower.ιMulti R 2 ![u, y] =
          exteriorPower.ιMulti R 2 ![u, p₀ y] + exteriorPower.ιMulti R 2 ![u, p₁ y] +
          exteriorPower.ιMulti R 2 ![u, p₂ y] + exteriorPower.ιMulti R 2 ![u, p₃ y] := fun u ↦ by
        conv_lhs => rw [hsplit_y]
        simp only [exteriorPower.ιMulti_two_add_right]
        abel
      have hx0 : exteriorPower.ιMulti R 2 ![x, y] =
          exteriorPower.ιMulti R 2 ![p₀ x, y] +
          exteriorPower.ιMulti R 2 ![p₁ x, p₀ y] +
          exteriorPower.ιMulti R 2 ![p₁ x, p₁ y] +
          exteriorPower.ιMulti R 2 ![p₁ x, p₂ y] +
          exteriorPower.ιMulti R 2 ![p₁ x, p₃ y] +
          exteriorPower.ιMulti R 2 ![p₂ x, p₀ y] +
          exteriorPower.ιMulti R 2 ![p₂ x, p₁ y] +
          exteriorPower.ιMulti R 2 ![p₂ x, p₂ y] +
          exteriorPower.ιMulti R 2 ![p₂ x, p₃ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₀ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₁ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₂ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₃ y] := by
        conv_lhs =>
          rw [hsplit_x, ιMulti_two_add_left', ιMulti_two_add_left', ιMulti_two_add_left']
        rw [hy_exp (p₁ x), hy_exp (p₂ x), hy_exp (p₃ x)]
        abel_nf
      have h23 : exteriorPower.ιMulti R 2 ![p₂₃ x, p₂₃ y] =
          exteriorPower.ιMulti R 2 ![p₂ x, p₂ y] + exteriorPower.ιMulti R 2 ![p₂ x, p₃ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₂ y] + exteriorPower.ιMulti R 2 ![p₃ x, p₃ y] := by
        rw [hp₂₃_x, hp₂₃_y, ιMulti_two_add_left']
        simp only [exteriorPower.ιMulti_two_add_right]
        abel_nf
      have h13 : exteriorPower.ιMulti R 2 ![p₁₃ x, p₁₃ y] =
          exteriorPower.ιMulti R 2 ![p₁ x, p₁ y] + exteriorPower.ιMulti R 2 ![p₁ x, p₃ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₁ y] + exteriorPower.ιMulti R 2 ![p₃ x, p₃ y] := by
        rw [hp₁₃_x, hp₁₃_y, ιMulti_two_add_left']
        simp only [exteriorPower.ιMulti_two_add_right]
        abel_nf
      have hsum : exteriorPower.ιMulti R 2 ![x, y] -
            exteriorPower.ιMulti R 2 ![p₂₃ x, p₂₃ y] -
            exteriorPower.ιMulti R 2 ![p₁₃ x, p₁₃ y] +
            exteriorPower.ιMulti R 2 ![p₃ x, p₃ y] =
          exteriorPower.ιMulti R 2 ![p₀ x, y] +
          exteriorPower.ιMulti R 2 ![p₁ x, p₀ y] +
          exteriorPower.ιMulti R 2 ![p₂ x, p₀ y] +
          exteriorPower.ιMulti R 2 ![p₃ x, p₀ y] +
          exteriorPower.ιMulti R 2 ![p₁ x, p₂ y] +
          exteriorPower.ιMulti R 2 ![p₂ x, p₁ y] := by
        rw [hx0, h23, h13]; abel
      rw [hsum]
      refine add_mem (add_mem (add_mem (add_mem (add_mem
        (hmem_z _ (hp₀_mem x) y) (hmem_z' _ _ (hp₀_mem y)))
        (hmem_z' _ _ (hp₀_mem y))) (hmem_z' _ _ (hp₀_mem y)))
        (hmem_IJ _ (hV₁_le (hp₁_mem x)) _ (hV₂_le (hp₂_mem y))))
        (hmem_JI _ (hV₂_le (hp₂_mem x)) _ (hV₁_le (hp₁_mem y)))
    intro w
    exact hle (Submodule.mem_map_of_mem Submodule.mem_top)
  intro w hw
  rw [mem_tripleChainSubmodule_iff] at hw
  let p₂₃Bar : (L ⧸ I) →ₗ[R] L := I.toSubmodule.liftQ p₂₃ hp₂₃_I
  let p₁₃Bar : (L ⧸ J) →ₗ[R] L := J.toSubmodule.liftQ p₁₃ hp₁₃_J
  let p₃Bar : (L ⧸ I) →ₗ[R] L := I.toSubmodule.liftQ p₃ hp₃_I
  have h1 : exteriorPower.map 2 p₂₃ w = 0 := by
    have hc : exteriorPower.map 2 p₂₃ =
        (exteriorPower.map 2 p₂₃Bar).comp (exteriorPower.map 2 I.mkQ.toLinearMap) := by
      rw [← exteriorPower.map_comp]; congr 1
    rw [hc, LinearMap.comp_apply, hw.1, map_zero]
  have h2 : exteriorPower.map 2 p₁₃ w = 0 := by
    have hc : exteriorPower.map 2 p₁₃ =
        (exteriorPower.map 2 p₁₃Bar).comp (exteriorPower.map 2 J.mkQ.toLinearMap) := by
      rw [← exteriorPower.map_comp]; congr 1
    rw [hc, LinearMap.comp_apply, hw.2, map_zero]
  have h3 : exteriorPower.map 2 p₃ w = 0 := by
    have hc : exteriorPower.map 2 p₃ =
        (exteriorPower.map 2 p₃Bar).comp (exteriorPower.map 2 I.mkQ.toLinearMap) := by
      rw [← exteriorPower.map_comp]; congr 1
    rw [hc, LinearMap.comp_apply, hw.1, map_zero]
  have h := h_elim w
  rw [h1, h2, h3, sub_zero, sub_zero, add_zero] at h
  exact h

private noncomputable abbrev tripleScConcrete (n : ℕ) : ShortComplex (ModuleCat.{max uR uL} R) :=
  ShortComplex.moduleCatMk (tripleChainDiff R L I J (n + 1)) (tripleChainDiff R L I J n)
    (tripleChainDiff_comp_tripleChainDiff n)

private noncomputable def tripleShortComplexIso (n : ℕ) :
    (tripleChainComplex R L I J).sc' (n + 2) (n + 1) n ≅ tripleScConcrete R L I J n :=
  ShortComplex.isoMk
    (eqToIso (rfl : (tripleChainComplex R L I J).X (n + 2) =
      ModuleCat.of R (tripleChainSubmodule R L I J (n + 2))))
    (eqToIso (rfl : (tripleChainComplex R L I J).X (n + 1) =
      ModuleCat.of R (tripleChainSubmodule R L I J (n + 1))))
    (eqToIso (rfl : (tripleChainComplex R L I J).X n =
      ModuleCat.of R (tripleChainSubmodule R L I J n)))
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change tripleChainDiff R L I J (n + 1) x =
        ((tripleChainComplex R L I J).d (n + 2) (n + 1)).hom x
      rw [tripleChainComplex_d R L I J (n + 1)]; rfl)
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change tripleChainDiff R L I J n x =
        ((tripleChainComplex R L I J).d (n + 1) n).hom x
      rw [tripleChainComplex_d R L I J n]; rfl)

private noncomputable def tripleChainSubmoduleOneEquiv :
    tripleChainSubmodule R L I J 1 ≃ₗ[R] (I ⊓ J).toSubmodule :=
  ((exteriorPower.oneEquiv R L).submoduleMap (tripleChainSubmodule R L I J 1)).trans
    (LinearEquiv.ofEq _ _ <| by
      rw [tripleChainSubmodule_one_eq_comap]
      exact Submodule.map_comap_eq_of_surjective (exteriorPower.oneEquiv R L).surjective _)

private theorem coe_tripleChainSubmoduleOneEquiv (w : tripleChainSubmodule R L I J 1) :
    ((tripleChainSubmoduleOneEquiv R L I J w : (I ⊓ J).toSubmodule) : L) =
      exteriorPower.oneEquiv R L w.val := by
  rfl

private theorem map_tripleChainSubmoduleOneEquiv_range
    (hspan2 : tripleChainSubmodule R L I J 2 = tripleTwoSpan R L I J) :
    Submodule.map (tripleChainSubmoduleOneEquiv R L I J).toLinearMap
        (LinearMap.range (tripleChainDiff R L I J 1)) =
      (⁅(⊤ : LieIdeal R L), I ⊓ J⁆ ⊔ ⁅I, J⁆).toSubmodule.comap
        (I ⊓ J).toSubmodule.subtype := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      coe_tripleChainSubmoduleOneEquiv, coe_tripleChainDiff]
    have hw : w.val ∈ tripleTwoSpan R L I J := hspan2 ▸ w.property
    obtain ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩ := Submodule.mem_sup.mp hw
    rw [← hu_eq, map_add, map_add]
    have hspan1 : ∀ u ∈ Submodule.span R
        {t | ∃ (z : ↥(I ⊓ J)) (x : L), t = exteriorPower.ιMulti R 2 ![z.val, x]},
        exteriorPower.oneEquiv R L (ceChainDiff R L 1 u) ∈ ⁅(⊤ : LieIdeal R L), I ⊓ J⁆ := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨z, x, rfl⟩
        rw [ceChainDiff_one_ιMulti, exteriorPower.oneEquiv_ιMulti]
        change ⁅z.val, x⁆ ∈ ⁅(⊤ : LieIdeal R L), I ⊓ J⁆
        rw [← lie_skew]
        exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) z.property)
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
    have hspan2' : ∀ u ∈ Submodule.span R
        {t | ∃ (a : I) (b : J), t = exteriorPower.ιMulti R 2 ![a.val, b.val]},
        exteriorPower.oneEquiv R L (ceChainDiff R L 1 u) ∈ ⁅I, J⁆ := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨a, b, rfl⟩
        rw [ceChainDiff_one_ιMulti, exteriorPower.oneEquiv_ιMulti]
        exact LieSubmodule.lie_mem_lie a.property b.property
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add, map_add]; exact Submodule.add_mem _ ha hb
      | smul r _ _ ha => rw [map_smul, map_smul]; exact Submodule.smul_mem _ r ha
    exact Submodule.add_mem _
      (LieSubmodule.mem_sup_left (hspan1 u₁ hu₁)) (LieSubmodule.mem_sup_right (hspan2' u₂ hu₂))
  · intro y hy
    rw [Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule,
      LieSubmodule.mem_sup] at hy
    obtain ⟨y₁, hy₁, y₂, hy₂, hy_eq⟩ := hy
    have hy₁_span :
        ∃ w₁ : tripleChainSubmodule R L I J 2,
          exteriorPower.oneEquiv R L (ceChainDiff R L 1 w₁.val) = y₁ := by
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy₁
      have hgen : ∀ t ∈ ({⁅x, z⁆ | (x ∈ (⊤ : LieIdeal R L)) (z ∈ I ⊓ J)} : Set L),
          t ∈ Submodule.map ((exteriorPower.oneEquiv R L).toLinearMap.comp
            ((tripleChainSubmodule R L I J 1).subtype.comp
              (tripleChainDiff R L I J 1))) ⊤ := by
        rintro _ ⟨x, -, z, hz, rfl⟩
        have hmem : exteriorPower.ιMulti R 2 ![x, z] ∈ tripleChainSubmodule R L I J 2 := by
          apply tripleTwoSpan_le
          rw [ιMulti_two_swap' R z x]
          exact Submodule.neg_mem _ (Submodule.mem_sup_left
            (Submodule.subset_span ⟨⟨z, hz⟩, x, rfl⟩))
        refine ⟨⟨exteriorPower.ιMulti R 2 ![x, z], hmem⟩, Submodule.mem_top, ?_⟩
        simp [ceChainDiff_one_ιMulti]
      obtain ⟨w₁, -, hw₁⟩ := (Submodule.span_le.mpr hgen) hy₁
      exact ⟨w₁, hw₁⟩
    have hy₂_span :
        ∃ w₂ : tripleChainSubmodule R L I J 2,
          exteriorPower.oneEquiv R L (ceChainDiff R L 1 w₂.val) = y₂ := by
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy₂
      have hgen : ∀ t ∈ ({⁅a, b⁆ | (a ∈ I) (b ∈ J)} : Set L),
          t ∈ Submodule.map ((exteriorPower.oneEquiv R L).toLinearMap.comp
            ((tripleChainSubmodule R L I J 1).subtype.comp
              (tripleChainDiff R L I J 1))) ⊤ := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have hmem : exteriorPower.ιMulti R 2 ![a, b] ∈ tripleChainSubmodule R L I J 2 :=
          tripleTwoSpan_le R L I J (Submodule.mem_sup_right
            (Submodule.subset_span ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩))
        refine ⟨⟨exteriorPower.ιMulti R 2 ![a, b], hmem⟩, Submodule.mem_top, ?_⟩
        simp [ceChainDiff_one_ιMulti]
      obtain ⟨w₂, -, hw₂⟩ := (Submodule.span_le.mpr hgen) hy₂
      exact ⟨w₂, hw₂⟩
    obtain ⟨w₁, hw₁⟩ := hy₁_span
    obtain ⟨w₂, hw₂⟩ := hy₂_span
    refine ⟨tripleChainDiff R L I J 1 (w₁ + w₂), LinearMap.mem_range_self _ (w₁ + w₂),
      Subtype.ext ?_⟩
    change exteriorPower.oneEquiv R L (ceChainDiff R L 1 (w₁ + w₂).val) = y.val
    rw [Submodule.coe_add, map_add, map_add, hw₁, hw₂, hy_eq]

/-- Under a compatible `R`-module splitting, first triple homology `H₁(K_•(L, I, J))` is
canonically `R`-linearly isomorphic to `(I ∩ J) ⧸ ([L, I ∩ J] + [I, J])`. -/
noncomputable def tripleHomologyOneEquiv {V₁ V₂ V₃ : Submodule R L}
    (hI_sup : (I ⊓ J).toSubmodule ⊔ V₁ = I.toSubmodule)
    (hI_disj : Disjoint (I ⊓ J).toSubmodule V₁)
    (hJ_sup : (I ⊓ J).toSubmodule ⊔ V₂ = J.toSubmodule)
    (hJ_disj : Disjoint (I ⊓ J).toSubmodule V₂)
    (hL_compl : IsCompl (I.toSubmodule ⊔ J.toSubmodule) V₃) :
    tripleHomology R L I J 1 ≃ₗ[R]
      ↥(I ⊓ J) ⧸ ((⁅(⊤ : LieIdeal R L), I ⊓ J⁆ ⊔ ⁅I, J⁆).toSubmodule.comap
        (I ⊓ J).toSubmodule.subtype) :=
  ((tripleChainComplex R L I J).isoHomologyι 1 0 (by simp)
      (tripleChainComplex_d_one_zero R L I J) ≪≫
    (tripleChainComplex R L I J).opcyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.opcyclesMapIso (tripleShortComplexIso R L I J 0) ≪≫
    (tripleScConcrete R L I J 0).moduleCatOpcyclesIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (tripleChainSubmoduleOneEquiv R L I J)
      (map_tripleChainSubmoduleOneEquiv_range R L I J
        (tripleChainSubmodule_two_eq_span R L I J hI_sup hI_disj hJ_sup hJ_disj hL_compl)))

private noncomputable def tripleKerEquiv :
    LinearMap.ker (tripleChainDiff R L I J 1) ≃ₗ[R]
      LinearMap.ker (tripleScConcrete R L I J 1).g.hom :=
  LinearEquiv.ofEq _ _ rfl

private theorem map_tripleKerEquiv_range :
    Submodule.map (tripleKerEquiv R L I J).toLinearMap
        ((LinearMap.range (tripleChainDiff R L I J 2)).comap
          (LinearMap.ker (tripleChainDiff R L I J 1)).subtype) =
      LinearMap.range (tripleScConcrete R L I J 1).moduleCatToCycles := by
  ext ⟨w, hw⟩
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨z, hz⟩, h⟩
    refine ⟨z, Subtype.ext ?_⟩
    have hu_eq : u = w := congrArg Subtype.val h
    exact hz.trans hu_eq
  · rintro ⟨z, hz⟩
    refine ⟨⟨w, hw⟩, ⟨z, ?_⟩, rfl⟩
    exact congrArg Subtype.val hz

/-- Canonical `R`-linear isomorphism identifying the explicit cycle-modulo-boundary quotient
`ker(∂₁) ⧸ im(∂₂)` with the triple Schur multiplier `TripleMultiplier R L I J`. -/
noncomputable def tripleMultiplierQuotEquiv :
    (LinearMap.ker (tripleChainDiff R L I J 1) ⧸
        (LinearMap.range (tripleChainDiff R L I J 2)).comap
          (LinearMap.ker (tripleChainDiff R L I J 1)).subtype) ≃ₗ[R]
      TripleMultiplier R L I J :=
  (Submodule.Quotient.equiv _ _ (tripleKerEquiv R L I J)
      (map_tripleKerEquiv_range R L I J)).trans
    ((tripleChainComplex R L I J).homologyIsoSc' 3 2 1 (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso (tripleShortComplexIso R L I J 1) ≪≫
      (tripleScConcrete R L I J 1).moduleCatHomologyIso).toLinearEquiv.symm

/-- Constructs a homology class in `TripleMultiplier R L I J` from a degree-`2` triple cycle
`w` satisfying `tripleChainDiff R L I J 1 w = 0`. -/
noncomputable def tripleMultiplierMk (w : tripleChainSubmodule R L I J 2)
    (hw : tripleChainDiff R L I J 1 w = 0) : TripleMultiplier R L I J :=
  tripleMultiplierQuotEquiv R L I J (Submodule.Quotient.mk ⟨w, LinearMap.mem_ker.mpr hw⟩)

variable {R L I J}

/-- `tripleMultiplierQuotEquiv` sends the quotient class of a `2`-cycle `w` to
`tripleMultiplierMk`. -/
theorem tripleMultiplierQuotEquiv_mk (w : LinearMap.ker (tripleChainDiff R L I J 1)) :
    tripleMultiplierQuotEquiv R L I J (Submodule.Quotient.mk w) =
      tripleMultiplierMk R L I J w.val (LinearMap.mem_ker.mp w.property) := by
  rfl

/-- Applying `(tripleMultiplierQuotEquiv R L I J).symm` to `tripleMultiplierMk R L I J w hw`
recovers the quotient class of `⟨w, _⟩`. -/
@[simp]
theorem tripleMultiplierQuotEquiv_symm_mk (w : tripleChainSubmodule R L I J 2)
    (hw : tripleChainDiff R L I J 1 w = 0) :
    (tripleMultiplierQuotEquiv R L I J).symm (tripleMultiplierMk R L I J w hw) =
      Submodule.Quotient.mk ⟨w, LinearMap.mem_ker.mpr hw⟩ := by
  rw [tripleMultiplierMk]
  exact (tripleMultiplierQuotEquiv R L I J).symm_apply_apply _

/-- The zero `2`-cycle represents `0` in `TripleMultiplier R L I J`. -/
theorem tripleMultiplierMk_zero :
    tripleMultiplierMk R L I J 0 (map_zero _) = 0 := by
  rw [tripleMultiplierMk]
  change tripleMultiplierQuotEquiv R L I J (Submodule.Quotient.mk 0) = 0
  rw [Submodule.Quotient.mk_zero, map_zero]

/-- Additivity of `tripleMultiplierMk` on triple `2`-cycles. -/
@[simp]
theorem tripleMultiplierMk_add (w₁ w₂ : tripleChainSubmodule R L I J 2)
    (hw₁ : tripleChainDiff R L I J 1 w₁ = 0)
    (hw₂ : tripleChainDiff R L I J 1 w₂ = 0) :
    tripleMultiplierMk R L I J w₁ hw₁ + tripleMultiplierMk R L I J w₂ hw₂ =
      tripleMultiplierMk R L I J (w₁ + w₂) (by rw [map_add, hw₁, hw₂, add_zero]) := by
  rw [tripleMultiplierMk, tripleMultiplierMk, tripleMultiplierMk, ← map_add]
  congr 1

/-- `R`-scalar compatibility of `tripleMultiplierMk` on triple `2`-cycles. -/
@[simp]
theorem tripleMultiplierMk_smul (r : R) (w : tripleChainSubmodule R L I J 2)
    (hw : tripleChainDiff R L I J 1 w = 0) :
    r • tripleMultiplierMk R L I J w hw =
      tripleMultiplierMk R L I J (r • w) (by rw [map_smul, hw, smul_zero]) := by
  rw [tripleMultiplierMk, tripleMultiplierMk, ← map_smul]
  congr 1

/-- A triple `2`-cycle lying in the boundary submodule `range (tripleChainDiff R L I J 2)` maps
to `0` in `TripleMultiplier R L I J`. -/
@[simp]
theorem tripleMultiplierMk_eq_zero_of_mem_range {w : tripleChainSubmodule R L I J 2}
    {hw : tripleChainDiff R L I J 1 w = 0}
    (hmem : w ∈ LinearMap.range (tripleChainDiff R L I J 2)) :
    tripleMultiplierMk R L I J w hw = 0 := by
  rw [tripleMultiplierMk, (tripleMultiplierQuotEquiv R L I J).map_eq_zero_iff,
    Submodule.Quotient.mk_eq_zero]
  exact hmem

/-- Identification of `tripleMultiplierMk R L I J w hw` with the canonical homology projection
`(tripleChainComplex R L I J).homologyπ 2` applied to the lifted cycle of `w`. -/
theorem tripleMultiplierMk_eq_homologyπ (w : tripleChainSubmodule R L I J 2)
    (hw : tripleChainDiff R L I J 1 w = 0) :
    tripleMultiplierMk R L I J w hw =
      (tripleChainComplex R L I J).homologyπ 2
        ((tripleChainComplex R L I J).liftCycles
          (ModuleCat.ofHom
            { toFun := fun r : ULift.{uL} R ↦ r.down • w
              map_add' := fun r s ↦ add_smul r.down s.down w
              map_smul' := fun r s ↦ mul_smul r s.down w } :
            ModuleCat.of R (ULift.{uL} R) ⟶ (tripleChainComplex R L I J).X 2)
          1 (by simp)
          (ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
            change tripleChainDiff R L I J 1 (r.down • w) = 0
            rw [map_smul, hw, smul_zero]) ⟨1⟩) := by
  set S := tripleScConcrete R L I J 1
  set iso1 := (tripleChainComplex R L I J).homologyIsoSc' 3 2 1 (by simp) (by simp)
  set iso2 := ShortComplex.homologyMapIso (tripleShortComplexIso R L I J 1)
  set iso3 := S.moduleCatHomologyIso
  apply ((ModuleCat.mono_iff_injective (iso1 ≪≫ iso2 ≪≫ iso3).hom).mp inferInstance)
  have hmk : (iso1 ≪≫ iso2 ≪≫ iso3).hom (tripleMultiplierMk R L I J w hw) =
      (Submodule.Quotient.mk (tripleKerEquiv R L I J ⟨w, LinearMap.mem_ker.mpr hw⟩) :
        S.moduleCatLeftHomologyData.H) :=
    (iso1 ≪≫ iso2 ≪≫ iso3).toLinearEquiv.apply_symm_apply _
  rw [hmk]
  let f : ModuleCat.of R (ULift.{uL} R) ⟶ (tripleChainComplex R L I J).X 2 :=
    ModuleCat.ofHom
      { toFun := fun r : ULift.{uL} R ↦ r.down • w
        map_add' := fun r s ↦ add_smul r.down s.down w
        map_smul' := fun r s ↦ mul_smul r s.down w }
  let hf : f ≫ (tripleChainComplex R L I J).d 2 1 = 0 :=
    ModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      change tripleChainDiff R L I J 1 (r.down • w) = 0
      rw [map_smul, hw, smul_zero]
  let c : (tripleChainComplex R L I J).cycles 2 :=
    (tripleChainComplex R L I J).liftCycles f 1 (by simp) hf ⟨1⟩
  let cyc := ((tripleChainComplex R L I J).cyclesIsoSc' 3 2 1 (by simp) (by simp)).hom c
  have hc : ((tripleChainComplex R L I J).iCycles 2).hom c = w := by
    have hc' := congrArg (fun φ ↦ φ.hom (⟨1⟩ : ULift.{uL} R))
      ((tripleChainComplex R L I J).liftCycles_i f 1 (by simp) hf)
    exact hc'.trans (one_smul R w)
  have h1 : iso1.hom ((tripleChainComplex R L I J).homologyπ 2 c) =
      ((tripleChainComplex R L I J).sc' 3 2 1).homologyπ cyc :=
    congrArg (· c) (ModuleCat.hom_ext_iff.mp
      ((tripleChainComplex R L I J).π_homologyIsoSc'_hom 3 2 1 (by simp) (by simp)))
  have h2 : iso2.hom (((tripleChainComplex R L I J).sc' 3 2 1).homologyπ cyc) =
      S.homologyπ (ShortComplex.cyclesMap (tripleShortComplexIso R L I J 1).hom cyc) :=
    congrArg (· cyc)
      (ModuleCat.hom_ext_iff.mp
        (ShortComplex.homologyπ_naturality (tripleShortComplexIso R L I J 1).hom))
  have h3 : iso3.hom
        (S.homologyπ (ShortComplex.cyclesMap (tripleShortComplexIso R L I J 1).hom cyc)) =
      S.moduleCatLeftHomologyData.π
        (S.moduleCatCyclesIso.hom
          (ShortComplex.cyclesMap (tripleShortComplexIso R L I J 1).hom cyc)) :=
    congrArg (· (ShortComplex.cyclesMap (tripleShortComplexIso R L I J 1).hom cyc))
      (ModuleCat.hom_ext_iff.mp S.π_moduleCatCyclesIso_hom)
  have h4 : (S.moduleCatCyclesIso.hom
        (ShortComplex.cyclesMap (tripleShortComplexIso R L I J 1).hom cyc)).val = w := by
    have h4' := (congrArg (· (ShortComplex.cyclesMap (tripleShortComplexIso R L I J 1).hom cyc))
      (ModuleCat.hom_ext_iff.mp S.moduleCatCyclesIso_hom_i)).trans
      ((congrArg (· cyc) (ModuleCat.hom_ext_iff.mp
        (ShortComplex.cyclesMap_i (tripleShortComplexIso R L I J 1).hom))).trans
        (congrArg (· c) (ModuleCat.hom_ext_iff.mp
          ((tripleChainComplex R L I J).cyclesIsoSc'_hom_iCycles 3 2 1 (by simp) (by simp)))))
    exact h4'.trans hc
  change _ = iso3.hom (iso2.hom (iso1.hom ((tripleChainComplex R L I J).homologyπ 2 c)))
  rw [h1, h2, h3]
  exact congrArg Submodule.Quotient.mk (Subtype.ext h4.symm)

end TripleDegreeTwoAndOne

section TripleDegreeTwoAndOneField

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]
  (I J : LieIdeal k L)

/-- Over any field `k`, `K₂(L, I, J)` is spanned by `z ∧ x` (`z ∈ I ∩ J`, `x ∈ L`) and `a ∧ b`
(`a ∈ I`, `b ∈ J`). -/
theorem tripleChainSubmodule_two_eq_span_of_field :
    tripleChainSubmodule k L I J 2 =
      Submodule.span k
          {w | ∃ (z : ↥(I ⊓ J)) (x : L), w = exteriorPower.ιMulti k 2 ![z.val, x]} ⊔
        Submodule.span k
          {w | ∃ (a : I) (b : J), w = exteriorPower.ιMulti k 2 ![a.val, b.val]} := by
  let S₁ : Submodule k I := (I ⊓ J).toSubmodule.comap I.toSubmodule.subtype
  obtain ⟨W₁, hW₁⟩ := Submodule.exists_isCompl S₁
  let V₁ : Submodule k L := W₁.map I.toSubmodule.subtype
  have hI_sup : (I ⊓ J).toSubmodule ⊔ V₁ = I.toSubmodule := by
    have hmap : S₁.map I.toSubmodule.subtype = (I ⊓ J).toSubmodule :=
      Submodule.map_comap_eq_of_le (by simp [inf_le_left])
    rw [← hmap, ← Submodule.map_sup, hW₁.codisjoint.eq_top, Submodule.map_top,
      Submodule.range_subtype]
  have hI_disj : Disjoint (I ⊓ J).toSubmodule V₁ := by
    have hmap : S₁.map I.toSubmodule.subtype = (I ⊓ J).toSubmodule :=
      Submodule.map_comap_eq_of_le (by simp [inf_le_left])
    rw [← hmap]
    exact Submodule.disjoint_map I.toSubmodule.injective_subtype hW₁.disjoint
  let S₂ : Submodule k J := (I ⊓ J).toSubmodule.comap J.toSubmodule.subtype
  obtain ⟨W₂, hW₂⟩ := Submodule.exists_isCompl S₂
  let V₂ : Submodule k L := W₂.map J.toSubmodule.subtype
  have hJ_sup : (I ⊓ J).toSubmodule ⊔ V₂ = J.toSubmodule := by
    have hmap : S₂.map J.toSubmodule.subtype = (I ⊓ J).toSubmodule :=
      Submodule.map_comap_eq_of_le (by simp [inf_le_right])
    rw [← hmap, ← Submodule.map_sup, hW₂.codisjoint.eq_top, Submodule.map_top,
      Submodule.range_subtype]
  have hJ_disj : Disjoint (I ⊓ J).toSubmodule V₂ := by
    have hmap : S₂.map J.toSubmodule.subtype = (I ⊓ J).toSubmodule :=
      Submodule.map_comap_eq_of_le (by simp [inf_le_right])
    rw [← hmap]
    exact Submodule.disjoint_map J.toSubmodule.injective_subtype hW₂.disjoint
  obtain ⟨V₃, hL_compl⟩ := Submodule.exists_isCompl (I.toSubmodule ⊔ J.toSubmodule)
  exact tripleChainSubmodule_two_eq_span k L I J hI_sup hI_disj hJ_sup hJ_disj hL_compl

/-- Over any field `k`, first triple homology `H₁(K_•(L, I, J))` is canonically `k`-linearly
isomorphic to `(I ∩ J) ⧸ ([L, I ∩ J] + [I, J])`. -/
noncomputable def tripleHomologyOneEquivOfField :
    tripleHomology k L I J 1 ≃ₗ[k]
      ↥(I ⊓ J) ⧸ ((⁅(⊤ : LieIdeal k L), I ⊓ J⁆ ⊔ ⁅I, J⁆).toSubmodule.comap
        (I ⊓ J).toSubmodule.subtype) :=
  ((tripleChainComplex k L I J).isoHomologyι 1 0 (by simp)
      (tripleChainComplex_d_one_zero k L I J) ≪≫
    (tripleChainComplex k L I J).opcyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.opcyclesMapIso (tripleShortComplexIso k L I J 0) ≪≫
    (tripleScConcrete k L I J 0).moduleCatOpcyclesIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (tripleChainSubmoduleOneEquiv k L I J)
      (map_tripleChainSubmoduleOneEquiv_range k L I J
        (tripleChainSubmodule_two_eq_span_of_field k L I J)))

/-- Image of a `1`-cycle homology class under `tripleHomologyOneEquivOfField`. -/
theorem tripleHomologyOneEquivOfField_homologyπ
    (c : (tripleChainComplex k L I J).cycles 1) :
    tripleHomologyOneEquivOfField k L I J ((tripleChainComplex k L I J).homologyπ 1 c) =
      Submodule.Quotient.mk
        ⟨exteriorPower.oneEquiv k L ((tripleChainComplex k L I J).iCycles 1 c).val,
          (tripleChainSubmodule_one_eq_comap k L I J).le
            ((tripleChainComplex k L I J).iCycles 1 c).property⟩ := by
  let S := tripleScConcrete k L I J 0
  have h1 : ((tripleChainComplex k L I J).isoHomologyι 1 0 (by simp)
        (tripleChainComplex_d_one_zero k L I J)).hom
        ((tripleChainComplex k L I J).homologyπ 1 c) =
      (tripleChainComplex k L I J).pOpcycles 1 ((tripleChainComplex k L I J).iCycles 1 c) :=
    congrArg (· c) (ModuleCat.hom_ext_iff.mp ((tripleChainComplex k L I J).homology_π_ι 1))
  have h2 : ((tripleChainComplex k L I J).opcyclesIsoSc' 2 1 0 (by simp) (by simp)).hom
        ((tripleChainComplex k L I J).pOpcycles 1 ((tripleChainComplex k L I J).iCycles 1 c)) =
      ((tripleChainComplex k L I J).sc' 2 1 0).pOpcycles
        ((tripleChainComplex k L I J).iCycles 1 c) :=
    congrArg (· ((tripleChainComplex k L I J).iCycles 1 c))
      (ModuleCat.hom_ext_iff.mp
        ((tripleChainComplex k L I J).pOpcycles_opcyclesIsoSc'_hom 2 1 0 (by simp) (by simp)))
  have h3 : (ShortComplex.opcyclesMapIso (tripleShortComplexIso k L I J 0)).hom
        (((tripleChainComplex k L I J).sc' 2 1 0).pOpcycles
          ((tripleChainComplex k L I J).iCycles 1 c)) =
      S.pOpcycles ((tripleChainComplex k L I J).iCycles 1 c) :=
    congrArg (· ((tripleChainComplex k L I J).iCycles 1 c)) (ModuleCat.hom_ext_iff.mp
      (ShortComplex.p_opcyclesMap (tripleShortComplexIso k L I J 0).hom))
  have h4 : S.moduleCatOpcyclesIso.hom (S.pOpcycles ((tripleChainComplex k L I J).iCycles 1 c)) =
      Submodule.Quotient.mk ((tripleChainComplex k L I J).iCycles 1 c) :=
    congrArg (· ((tripleChainComplex k L I J).iCycles 1 c))
      (ModuleCat.hom_ext_iff.mp S.pOpcycles_comp_moduleCatOpcyclesIso_hom)
  change (Submodule.Quotient.equiv _ _ (tripleChainSubmoduleOneEquiv k L I J)
      (map_tripleChainSubmoduleOneEquiv_range k L I J
        (tripleChainSubmodule_two_eq_span_of_field k L I J)))
    (S.moduleCatOpcyclesIso.hom
      ((ShortComplex.opcyclesMapIso (tripleShortComplexIso k L I J 0)).hom
        (((tripleChainComplex k L I J).opcyclesIsoSc' 2 1 0 (by simp) (by simp)).hom
          (((tripleChainComplex k L I J).isoHomologyι 1 0 (by simp)
            (tripleChainComplex_d_one_zero k L I J)).hom
              ((tripleChainComplex k L I J).homologyπ 1 c))))) = _
  rw [h1, h2, h3, h4]
  rfl

end TripleDegreeTwoAndOneField

end LieAlgebra
