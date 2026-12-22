module

public import PaperLib.Algebra.Lie.Homology.ChainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence

import TauCeti.LinearAlgebra.ExteriorPower.Square

/-!
# Relative Pair Chain Complex, Pair Homology, and Exterior Quotient

This module constructs the relative Chevalley--Eilenberg pair chain complex `K_•(L, N)` of a Lie
algebra `L` and a Lie ideal `N : LieIdeal R L` over an arbitrary commutative ring `R`, defined as
the kernel `ker(C_•(L) ↠ C_•(L ⧸ N))`. It establishes the degree-`0`, degree-`1`, and degree-`2`
structure of `K_•(L, N)`, proves short exactness of `0 ⟶ K_•(L, N) ⟶ C_•(L) ⟶ C_•(L ⧸ N) ⟶ 0`,
defines pair homology `LieAlgebra.pairHomology R L N n` and the pair Schur multiplier
`LieAlgebra.PairMultiplier R L N`, identifies `H₀(K_•) = 0` and `H₁(K_•) ≃ N ⧸ [L, N]`, constructs
`pairExterior R L N = K₂ / ∂₃(K₃)` with surjection onto `⁅⊤, N⁆` and kernel `PairMultiplier R L N`,
and proves the rank-nullity identity `finrank_pairExterior_eq` for finite-dimensional Lie algebras
over a field.

## Main declarations

* `LieAlgebra.pairChainSubmodule`, `LieAlgebra.pairChainDiff`, `LieAlgebra.pairChainComplex`,
  `LieAlgebra.pairChainComplexIncl`, `LieAlgebra.pairShortComplex`,
  `LieAlgebra.pairShortComplex_shortExact`: the relative pair chain complex `K_•(L, N)` and the
  short exact sequence `0 ⟶ K_•(L, N) ⟶ C_•(L) ⟶ C_•(L ⧸ N) ⟶ 0`.
* `LieAlgebra.pairHomology`, `LieAlgebra.PairMultiplier`,
  `LieAlgebra.subsingleton_pairHomology_zero`, `LieAlgebra.isZero_pairHomology_zero`,
  `LieAlgebra.pairHomologyOneEquiv`: pair homology, vanishing in degree `0`, and identification
  `H₁(K_•(L, N)) ≃ₗ[R] N ⧸ [L, N]`.
* `LieAlgebra.pairExterior`, `LieAlgebra.pairExteriorToBracket`,
  `LieAlgebra.pairExteriorToBracket_surjective`, `LieAlgebra.pairExteriorKerEquivPairMultiplier`,
  `LieAlgebra.finrank_pairExterior_eq`: the relative exterior product `L ∧ N = K₂ / ∂₃(K₃)`, its
  surjection onto `⁅⊤, N⁆` with kernel `PairMultiplier R L N`, and the rank-nullity identity.

## References

* Peyman Niroomand, Francesco G. Russo, *Estimations of the low dimensional homology of Lie
  algebras with large abelian ideals*, arXiv:1302.6728 (2013) (source licensed under CC BY 3.0).
-/

public section

universe uR uL

open CategoryTheory Limits

namespace LieAlgebra

section PairChainComplex

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (N : LieIdeal R L)

/-- The degree-`n` submodule `Kₙ(L, N) = ker(⋀[R]^n L ↠ ⋀[R]^n (L ⧸ N))` forming the relative
pair chain complex of `(L, N)`. -/
@[expose] noncomputable def pairChainSubmodule (n : ℕ) : Submodule R (⋀[R]^n L) :=
  LinearMap.ker (exteriorPower.map n N.mkQ.toLinearMap)

/-- Definitional kernel formula for `LieAlgebra.pairChainSubmodule`. -/
theorem pairChainSubmodule_def (n : ℕ) :
    pairChainSubmodule R L N n = LinearMap.ker (exteriorPower.map n N.mkQ.toLinearMap) := by
  rfl

variable {R L N}

/-- An element `w : ⋀[R]^n L` lies in `pairChainSubmodule R L N n` iff `exteriorPower.map n N.mkQ`
maps it to zero. -/
@[simp, grind =]
theorem mem_pairChainSubmodule_iff {n : ℕ} {w : ⋀[R]^n L} :
    w ∈ pairChainSubmodule R L N n ↔ exteriorPower.map n N.mkQ.toLinearMap w = 0 :=
  LinearMap.mem_ker

variable (R L N)

/-- In degree `0`, the relative pair chain submodule `pairChainSubmodule R L N 0` vanishes. -/
@[simp]
theorem pairChainSubmodule_zero_eq_bot : pairChainSubmodule R L N 0 = ⊥ := by
  rw [pairChainSubmodule_def, LinearMap.ker_eq_bot]
  intro x y hxy
  have h := congrArg (exteriorPower.zeroEquiv R (L ⧸ N)) hxy
  have hnat :
      (exteriorPower.zeroEquiv R (L ⧸ N)).comp (exteriorPower.map 0 N.mkQ.toLinearMap) =
        (exteriorPower.zeroEquiv R L).toLinearMap :=
    exteriorPower.zeroEquiv_naturality N.mkQ.toLinearMap
  have hx : exteriorPower.zeroEquiv R L x = exteriorPower.zeroEquiv R L y := by
    simpa [LinearMap.comp_apply] using
      (LinearMap.congr_fun hnat x).symm.trans (h.trans (LinearMap.congr_fun hnat y))
  exact (exteriorPower.zeroEquiv R L).injective hx

/-- In degree `1`, `pairChainSubmodule R L N 1` is the pullback of `N` along
`exteriorPower.oneEquiv R L`. -/
theorem pairChainSubmodule_one_eq_comap :
    pairChainSubmodule R L N 1 = N.toSubmodule.comap (exteriorPower.oneEquiv R L).toLinearMap := by
  ext w
  rw [mem_pairChainSubmodule_iff, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
    ← (exteriorPower.oneEquiv R (L ⧸ N)).map_eq_zero_iff]
  have hnat :
      (exteriorPower.oneEquiv R (L ⧸ N)).comp (exteriorPower.map 1 N.mkQ.toLinearMap) =
        N.mkQ.toLinearMap.comp (exteriorPower.oneEquiv R L).toLinearMap :=
    exteriorPower.oneEquiv_naturality N.mkQ.toLinearMap
  have h0 := LinearMap.congr_fun hnat w
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap] at h0
  rw [h0]
  exact N.mkQ_eq_zero

private theorem ιMulti_two_swap {A : Type*} [AddCommGroup A] [Module R A] (x y : A) :
    exteriorPower.ιMulti R 2 ![y, x] = -exteriorPower.ιMulti R 2 ![x, y] := by
  have h : ![y, x] = ![x, y] ∘ Equiv.swap 0 1 := by ext i; fin_cases i <;> rfl
  rw [h, AlternatingMap.map_swap _ _ (by decide)]

private theorem ιMulti_two_add_left {A : Type*} [AddCommGroup A] [Module R A] (a b c : A) :
    exteriorPower.ιMulti R 2 ![a + b, c] =
      exteriorPower.ιMulti R 2 ![a, c] + exteriorPower.ιMulti R 2 ![b, c] := by
  have hu0 : ![a + b, c] = Function.update ![a, c] 0 (a + b) := by
    ext i; fin_cases i <;> rfl
  have hu1 : Function.update ![a, c] 0 a = ![a, c] := by ext i; fin_cases i <;> rfl
  have hu2 : Function.update ![a, c] 0 b = ![b, c] := by ext i; fin_cases i <;> rfl
  rw [hu0, AlternatingMap.map_update_add, hu1, hu2]

/-- Over any commutative ring `R`, `pairChainSubmodule R L N 2` is spanned by wedges `n ∧ x`
with `n ∈ N` and `x ∈ L`. -/
theorem pairChainSubmodule_two_eq_span :
    pairChainSubmodule R L N 2 =
      Submodule.span R {w | ∃ (n : N) (x : L), w = exteriorPower.ιMulti R 2 ![n.val, x]} := by
  set S : Submodule R (⋀[R]^2 L) :=
    Submodule.span R {w | ∃ (n : N) (x : L), w = exteriorPower.ιMulti R 2 ![n.val, x]}
  refine le_antisymm ?_ ?_
  · set Q := (⋀[R]^2 L) ⧸ S
    let B : L →ₗ[R] L →ₗ[R] Q :=
      LinearMap.mk₂ R (fun x y ↦ S.mkQ (exteriorPower.ιMulti R 2 ![x, y]))
        (fun a b c ↦ by simp only [ιMulti_two_add_left, map_add])
        (fun r a b ↦ by simp only [exteriorPower.ιMulti_two_smul_left, map_smul])
        (fun a b c ↦ by simp only [exteriorPower.ιMulti_two_add_right, map_add])
        (fun r a b ↦ by simp only [exteriorPower.ιMulti_two_smul_right, map_smul])
    have hB_left : ∀ {n : L}, n ∈ N → ∀ y : L, B n y = 0 := by
      intro n hn y
      change S.mkQ (exteriorPower.ιMulti R 2 ![n, y]) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨⟨n, hn⟩, y, rfl⟩
    have hB_right : ∀ x : L, ∀ {n : L}, n ∈ N → B x n = 0 := by
      intro x n hn
      change S.mkQ (exteriorPower.ιMulti R 2 ![x, n]) = 0
      rw [ιMulti_two_swap R n x, map_neg, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨⟨n, hn⟩, x, rfl⟩),
        neg_zero]
    let B₁ : L →ₗ[R] (L ⧸ N) →ₗ[R] Q :=
      { toFun := fun x ↦
          N.toSubmodule.liftQ (B x) fun y hy ↦ LinearMap.mem_ker.mpr (hB_right x hy)
        map_add' := fun x₁ x₂ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
          change B (x₁ + x₂) y = B x₁ y + B x₂ y
          rw [map_add, LinearMap.add_apply]
        map_smul' := fun r x ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ by
          change B (r • x) y = r • B x y
          rw [map_smul, LinearMap.smul_apply] }
    let Bbar : (L ⧸ N) →ₗ[R] (L ⧸ N) →ₗ[R] Q :=
      N.toSubmodule.liftQ B₁ fun n hn ↦ LinearMap.mem_ker.mpr <|
        Submodule.linearMap_qext _ <| LinearMap.ext fun y ↦ hB_left hn y
    have hBbar_self : ∀ q : L ⧸ N, Bbar q q = 0 := fun q ↦ by
      obtain ⟨x, rfl⟩ := N.surjective_mkQ q
      change S.mkQ (exteriorPower.ιMulti R 2 ![x, x]) = 0
      rw [(exteriorPower.ιMulti R 2).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide),
        map_zero]
    let altBar : (L ⧸ N) [⋀^Fin 2]→ₗ[R] Q :=
      { toFun := fun v ↦ Bbar (v 0) (v 1)
        map_update_add' := fun v i a b ↦ by fin_cases i <;> simp [map_add]
        map_update_smul' := fun v i r a ↦ by fin_cases i <;> simp [map_smul]
        map_eq_zero_of_eq' := fun v i j hv hij ↦ by
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · dsimp at hv; rw [hv, hBbar_self]
          · dsimp at hv; rw [hv, hBbar_self]
          · exact absurd rfl hij }
    let ψ : ⋀[R]^2 (L ⧸ N) →ₗ[R] Q := exteriorPower.alternatingMapLinearEquiv altBar
    have hcomp : ψ.comp (exteriorPower.map 2 N.mkQ.toLinearMap) = S.mkQ := by
      refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
      simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
        exteriorPower.map_apply_ιMulti, ψ,
        exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, altBar, AlternatingMap.coe_mk,
        LieHom.coe_toLinearMap]
      have hv : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
      change S.mkQ (exteriorPower.ιMulti R 2 ![v 0, v 1]) = S.mkQ (exteriorPower.ιMulti R 2 v)
      rw [hv]
    intro w hw
    rw [mem_pairChainSubmodule_iff] at hw
    exact (Submodule.Quotient.mk_eq_zero S).mp <| by
      change S.mkQ w = 0
      rw [← hcomp, LinearMap.comp_apply, hw, map_zero]
  · rw [Submodule.span_le]
    rintro _ ⟨n, x, rfl⟩
    rw [SetLike.mem_coe, mem_pairChainSubmodule_iff, exteriorPower.map_apply_ιMulti]
    have hmk : N.mkQ.toLinearMap ∘ ![n.val, x] = ![0, N.mkQ x] := by
      ext i
      fin_cases i
      · exact N.mkQ_eq_zero.mpr n.property
      · rfl
    rw [hmk]
    exact (exteriorPower.ιMulti R 2).map_coord_zero 0 rfl

/-- In positive degree `n + 1`, `pairChainSubmodule R L ⊤ (n + 1) = ⊤`. -/
@[simp]
theorem pairChainSubmodule_top_succ (n : ℕ) :
    pairChainSubmodule R L (⊤ : LieIdeal R L) (n + 1) = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [mem_pairChainSubmodule_iff]
  have hzero : ((⊤ : LieIdeal R L).mkQ : L →ₗ[R] L ⧸ (⊤ : LieIdeal R L)) = 0 :=
    LinearMap.ext fun x ↦ (LieIdeal.mkQ_eq_zero _).mpr trivial
  have hmap : exteriorPower.map (n + 1) (⊤ : LieIdeal R L).mkQ.toLinearMap = 0 := by
    refine exteriorPower.linearMap_ext <| AlternatingMap.ext fun v ↦ ?_
    simp only [LinearMap.compAlternatingMap_apply, exteriorPower.map_apply_ιMulti,
      LinearMap.zero_compAlternatingMap, zero_apply]
    have hv0 : (⊤ : LieIdeal R L).mkQ.toLinearMap (v 0) = 0 := by
      rw [hzero, LinearMap.zero_apply]
    exact (exteriorPower.ιMulti R (n + 1)).map_coord_zero 0 hv0
  rw [hmap, LinearMap.zero_apply]

/-- In any nonzero degree `n ≠ 0`, `pairChainSubmodule R L ⊤ n = ⊤`. -/
theorem pairChainSubmodule_top {n : ℕ} (hn : n ≠ 0) :
    pairChainSubmodule R L (⊤ : LieIdeal R L) n = ⊤ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact pairChainSubmodule_top_succ R L m

/-- For the zero ideal `⊥`, `pairChainSubmodule R L ⊥ n = ⊥` in every degree `n`. -/
@[simp]
theorem pairChainSubmodule_bot (n : ℕ) :
    pairChainSubmodule R L (⊥ : LieIdeal R L) n = ⊥ := by
  rw [pairChainSubmodule_def, LinearMap.ker_eq_bot]
  have hbij : Function.Bijective (⊥ : LieIdeal R L).mkQ.toLinearMap := by
    refine ⟨LinearMap.ker_eq_bot.mp ?_, (⊥ : LieIdeal R L).surjective_mkQ⟩
    rw [← LieHom.ker_toSubmodule, (⊥ : LieIdeal R L).mkQ_ker, LieSubmodule.bot_toSubmodule]
  exact (exteriorPower.map_bijective hbij).1

/-- The restricted Chevalley--Eilenberg differential
`pairChainSubmodule R L N (n + 1) →ₗ[R] pairChainSubmodule R L N n`. -/
@[expose] noncomputable def pairChainDiff (n : ℕ) :
    pairChainSubmodule R L N (n + 1) →ₗ[R] pairChainSubmodule R L N n :=
  (ceChainDiff R L n).restrict fun w hw ↦ by
    rw [mem_pairChainSubmodule_iff] at hw ⊢
    rw [← ceChainDiff_map N.mkQ n w, hw, map_zero]

variable {R L N}

/-- Coercion of `pairChainDiff R L N n w` to `⋀[R]^n L` agrees with `ceChainDiff R L n w.1`. -/
@[simp, grind =]
theorem coe_pairChainDiff (n : ℕ) (w : pairChainSubmodule R L N (n + 1)) :
    (pairChainDiff R L N n w : ⋀[R]^n L) = ceChainDiff R L n w.val := by
  rfl

/-- In degree zero, `pairChainDiff R L N 0` vanishes identically. -/
@[simp]
theorem pairChainDiff_zero : pairChainDiff R L N 0 = 0 :=
  LinearMap.ext fun w ↦ Subtype.ext <| by simp

/-- Consecutive pair differentials compose to zero. -/
theorem pairChainDiff_comp_pairChainDiff (n : ℕ) :
    (pairChainDiff R L N n).comp (pairChainDiff R L N (n + 1)) = 0 :=
  LinearMap.ext fun w ↦ Subtype.ext <| by simp [ceChainDiff_ceChainDiff]

variable (R L N)

/-- The relative pair chain complex `K_•(L, N) = ker(C_•(L) ↠ C_•(L ⧸ N))` in
`ChainComplex (ModuleCat.{max uR uL} R) ℕ`. -/
@[expose] noncomputable def pairChainComplex : ChainComplex (ModuleCat.{max uR uL} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (pairChainSubmodule R L N n))
    (fun n ↦ ModuleCat.ofHom (pairChainDiff R L N n))
    fun n ↦ ModuleCat.hom_ext (pairChainDiff_comp_pairChainDiff n)

/-- The degree-`n` object of `pairChainComplex R L N` is
`ModuleCat.of R (pairChainSubmodule R L N n)`. -/
@[simp]
theorem pairChainComplex_X (n : ℕ) :
    (pairChainComplex R L N).X n = ModuleCat.of R (pairChainSubmodule R L N n) := by
  rfl

/-- The differential `(n + 1) → n` of `pairChainComplex R L N` is `pairChainDiff R L N n`. -/
theorem pairChainComplex_d (n : ℕ) :
    (pairChainComplex R L N).d (n + 1) n = ModuleCat.ofHom (pairChainDiff R L N n) := by
  simp [pairChainComplex]

/-- The degree `1 → 0` differential of `pairChainComplex R L N` is zero. -/
theorem pairChainComplex_d_one_zero : (pairChainComplex R L N).d 1 0 = 0 := by
  rw [pairChainComplex_d, pairChainDiff_zero]
  exact ModuleCat.ofHom_zero

/-- The canonical inclusion chain map `pairChainComplex R L N ⟶ ceChainComplex R L`. -/
@[expose] noncomputable def pairChainComplexIncl :
    pairChainComplex R L N ⟶ ceChainComplex R L :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (pairChainSubmodule R L N n).subtype) fun n ↦ by
    rw [ceChainComplex_d R L n, pairChainComplex_d R L N n]
    exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ rfl

/-- In degree `n`, `pairChainComplexIncl R L N` is the submodule inclusion
`(pairChainSubmodule R L N n).subtype`. -/
@[simp]
theorem pairChainComplexIncl_f (n : ℕ) :
    (pairChainComplexIncl R L N).f n = ModuleCat.ofHom (pairChainSubmodule R L N n).subtype := by
  rfl

/-- The short complex of chain complexes `K_•(L, N) ⟶ C_•(L) ⟶ C_•(L ⧸ N)`. -/
@[expose] noncomputable def pairShortComplex :
    ShortComplex (ChainComplex (ModuleCat.{max uR uL} R) ℕ) :=
  ShortComplex.mk (pairChainComplexIncl R L N) (ceChainComplexMap N.mkQ) <| by
    ext n : 1
    rw [HomologicalComplex.comp_f, pairChainComplexIncl_f, ceChainComplexMap_f,
      HomologicalComplex.zero_f]
    refine ModuleCat.hom_ext <| LinearMap.ext fun w ↦ ?_
    change exteriorPower.map n N.mkQ.toLinearMap w.val = 0
    exact mem_pairChainSubmodule_iff.mp w.property

/-- The first object of `pairShortComplex R L N` is `pairChainComplex R L N`. -/
@[simp]
theorem pairShortComplex_X₁ : (pairShortComplex R L N).X₁ = pairChainComplex R L N := by rfl

/-- The middle object of `pairShortComplex R L N` is `ceChainComplex R L`. -/
@[simp]
theorem pairShortComplex_X₂ : (pairShortComplex R L N).X₂ = ceChainComplex R L := by rfl

/-- The third object of `pairShortComplex R L N` is `ceChainComplex R (L ⧸ N)`. -/
@[simp]
theorem pairShortComplex_X₃ : (pairShortComplex R L N).X₃ = ceChainComplex R (L ⧸ N) := by rfl

/-- The first map of `pairShortComplex R L N` is `pairChainComplexIncl R L N`. -/
@[simp]
theorem pairShortComplex_f : (pairShortComplex R L N).f = pairChainComplexIncl R L N := by rfl

/-- The second map of `pairShortComplex R L N` is `ceChainComplexMap N.mkQ`. -/
@[simp]
theorem pairShortComplex_g : (pairShortComplex R L N).g = ceChainComplexMap N.mkQ := by rfl

/-- The short complex `0 ⟶ K_•(L, N) ⟶ C_•(L) ⟶ C_•(L ⧸ N) ⟶ 0` is short exact. -/
theorem pairShortComplex_shortExact : (pairShortComplex R L N).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · rw [LinearMap.exact_iff]
    dsimp [pairShortComplex]
    rw [pairChainComplexIncl_f, ceChainComplexMap_f]
    change LinearMap.ker (exteriorPower.map n N.mkQ.toLinearMap) =
      LinearMap.range (pairChainSubmodule R L N n).subtype
    rw [Submodule.range_subtype, pairChainSubmodule_def]
  · dsimp [pairShortComplex]
    rw [pairChainComplexIncl_f]
    exact Submodule.injective_subtype _
  · dsimp [pairShortComplex]
    rw [ceChainComplexMap_f]
    exact exteriorPower.map_surjective N.surjective_mkQ

end PairChainComplex

section PairHomologyAndMultiplier

variable (R : Type uR) [CommRing R] (L : Type uL) [LieRing L] [LieAlgebra R L]
  (N : LieIdeal R L)

/-- The `n`-th homology `Hₙ(K_•(L, N))` of the relative pair chain complex. -/
noncomputable abbrev pairHomology (n : ℕ) : ModuleCat.{max uR uL} R :=
  (pairChainComplex R L N).homology n

/-- The Schur multiplier `M(L, N) = H₂(K_•(L, N))` of a Lie algebra pair `(L, N)`. -/
noncomputable abbrev PairMultiplier : ModuleCat.{max uR uL} R :=
  pairHomology R L N 2

/-- Zeroth pair homology `H₀(K_•(L, N))` is subsingleton (`0`). -/
theorem subsingleton_pairHomology_zero : Subsingleton (pairHomology R L N 0) := by
  have hsubX : Subsingleton (pairChainSubmodule R L N 0) := by
    rw [pairChainSubmodule_zero_eq_bot]; infer_instance
  have hsubC : Subsingleton ((pairChainComplex R L N).cycles 0) :=
    ⟨fun a b ↦ ((ModuleCat.mono_iff_injective ((pairChainComplex R L N).iCycles 0)).mp
      inferInstance) (hsubX.elim _ _)⟩
  exact ((ModuleCat.epi_iff_surjective ((pairChainComplex R L N).homologyπ 0)).mp
    inferInstance).subsingleton

/-- Zeroth pair homology `H₀(K_•(L, N))` is a zero object in `ModuleCat R`. -/
theorem isZero_pairHomology_zero : Limits.IsZero (pairHomology R L N 0) := by
  have hsub := subsingleton_pairHomology_zero R L N
  rw [Limits.IsZero.iff_id_eq_zero]
  exact ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subsingleton.elim _ _

private noncomputable abbrev pairScConcrete (n : ℕ) : ShortComplex (ModuleCat.{max uR uL} R) :=
  ShortComplex.moduleCatMk (pairChainDiff R L N (n + 1)) (pairChainDiff R L N n)
    (pairChainDiff_comp_pairChainDiff n)

private noncomputable def pairShortComplexIso (n : ℕ) :
    (pairChainComplex R L N).sc' (n + 2) (n + 1) n ≅ pairScConcrete R L N n :=
  ShortComplex.isoMk
    (eqToIso (rfl : (pairChainComplex R L N).X (n + 2) =
      ModuleCat.of R (pairChainSubmodule R L N (n + 2))))
    (eqToIso (rfl : (pairChainComplex R L N).X (n + 1) =
      ModuleCat.of R (pairChainSubmodule R L N (n + 1))))
    (eqToIso (rfl : (pairChainComplex R L N).X n =
      ModuleCat.of R (pairChainSubmodule R L N n)))
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change pairChainDiff R L N (n + 1) x = ((pairChainComplex R L N).d (n + 2) (n + 1)).hom x
      rw [pairChainComplex_d R L N (n + 1)]; rfl)
    (ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      change pairChainDiff R L N n x = ((pairChainComplex R L N).d (n + 1) n).hom x
      rw [pairChainComplex_d R L N n]; rfl)

private noncomputable def pairChainSubmoduleOneEquiv :
    pairChainSubmodule R L N 1 ≃ₗ[R] N.toSubmodule :=
  ((exteriorPower.oneEquiv R L).submoduleMap (pairChainSubmodule R L N 1)).trans
    (LinearEquiv.ofEq _ _ <| by
      rw [pairChainSubmodule_one_eq_comap]
      exact Submodule.map_comap_eq_of_surjective (exteriorPower.oneEquiv R L).surjective _)

@[simp]
private theorem coe_pairChainSubmoduleOneEquiv (w : pairChainSubmodule R L N 1) :
    ((pairChainSubmoduleOneEquiv R L N w : N.toSubmodule) : L) =
      exteriorPower.oneEquiv R L w.val := by
  rfl

private theorem map_pairChainSubmoduleOneEquiv_range :
    Submodule.map (pairChainSubmoduleOneEquiv R L N).toLinearMap
        (LinearMap.range (pairChainDiff R L N 1)) =
      ⁅(⊤ : LieIdeal R L), N⁆.toSubmodule.comap N.toSubmodule.subtype := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      coe_pairChainSubmoduleOneEquiv, coe_pairChainDiff]
    have hspan : ∀ u ∈
        Submodule.span R {t | ∃ (n : N) (x : L), t = exteriorPower.ιMulti R 2 ![n.val, x]},
        exteriorPower.oneEquiv R L (ceChainDiff R L 1 u) ∈ ⁅(⊤ : LieIdeal R L), N⁆ := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hx =>
        rcases hx with ⟨n, x, rfl⟩
        rw [ceChainDiff_one_ιMulti, exteriorPower.oneEquiv_ιMulti]
        change ⁅n.val, x⁆ ∈ ⁅(⊤ : LieIdeal R L), N⁆
        rw [← lie_skew]
        exact neg_mem (LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) n.property)
      | zero => simp
      | add _ _ _ _ hx hy =>
        rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
      | smul r _ _ hx =>
        rw [map_smul, map_smul]; exact Submodule.smul_mem _ r hx
    exact hspan w.val ((pairChainSubmodule_two_eq_span R L N).le w.property)
  · intro y hy
    rw [Submodule.mem_comap, Submodule.coe_subtype, LieSubmodule.mem_toSubmodule,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
    have hgen : ∀ z ∈ ({⁅x, n⁆ | (x ∈ (⊤ : LieIdeal R L)) (n ∈ N)} : Set L),
        z ∈ Submodule.map ((exteriorPower.oneEquiv R L).toLinearMap.comp
          ((pairChainSubmodule R L N 1).subtype.comp (pairChainDiff R L N 1))) ⊤ := by
      rintro _ ⟨x, -, n, hn, rfl⟩
      have hmem : exteriorPower.ιMulti R 2 ![x, n] ∈ pairChainSubmodule R L N 2 := by
        rw [pairChainSubmodule_two_eq_span, ιMulti_two_swap R n x]
        exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨n, hn⟩, x, rfl⟩)
      refine ⟨⟨exteriorPower.ιMulti R 2 ![x, n], hmem⟩, Submodule.mem_top, ?_⟩
      simp [ceChainDiff_one_ιMulti]
    obtain ⟨w, -, hw⟩ := (Submodule.span_le.mpr hgen) hy
    refine ⟨pairChainDiff R L N 1 w, LinearMap.mem_range_self _ w, Subtype.ext ?_⟩
    simpa [coe_pairChainSubmoduleOneEquiv] using hw

/-- First pair homology `H₁(K_•(L, N))` is canonically `R`-linearly isomorphic to `N ⧸ [L, N]`. -/
noncomputable def pairHomologyOneEquiv :
    pairHomology R L N 1 ≃ₗ[R]
      ↥N ⧸ (⁅(⊤ : LieIdeal R L), N⁆.toSubmodule.comap N.toSubmodule.subtype) :=
  ((pairChainComplex R L N).isoHomologyι 1 0 (by simp)
      (pairChainComplex_d_one_zero R L N) ≪≫
    (pairChainComplex R L N).opcyclesIsoSc' 2 1 0 (by simp) (by simp) ≪≫
    ShortComplex.opcyclesMapIso (pairShortComplexIso R L N 0) ≪≫
    (pairScConcrete R L N 0).moduleCatOpcyclesIso).toLinearEquiv.trans
    (Submodule.Quotient.equiv _ _ (pairChainSubmoduleOneEquiv R L N)
      (map_pairChainSubmoduleOneEquiv_range R L N))

@[simp]
theorem pairHomologyOneEquiv_homologyπ (c : (pairChainComplex R L N).cycles 1) :
    pairHomologyOneEquiv R L N ((pairChainComplex R L N).homologyπ 1 c) =
      Submodule.Quotient.mk
        ⟨exteriorPower.oneEquiv R L ((pairChainComplex R L N).iCycles 1 c).val,
          (pairChainSubmodule_one_eq_comap R L N).le
            ((pairChainComplex R L N).iCycles 1 c).property⟩ := by
  let S := pairScConcrete R L N 0
  have h1 : ((pairChainComplex R L N).isoHomologyι 1 0 (by simp)
        (pairChainComplex_d_one_zero R L N)).hom ((pairChainComplex R L N).homologyπ 1 c) =
      (pairChainComplex R L N).pOpcycles 1 ((pairChainComplex R L N).iCycles 1 c) :=
    congrArg (· c) (ModuleCat.hom_ext_iff.mp ((pairChainComplex R L N).homology_π_ι 1))
  have h2 : ((pairChainComplex R L N).opcyclesIsoSc' 2 1 0 (by simp) (by simp)).hom
        ((pairChainComplex R L N).pOpcycles 1 ((pairChainComplex R L N).iCycles 1 c)) =
      ((pairChainComplex R L N).sc' 2 1 0).pOpcycles ((pairChainComplex R L N).iCycles 1 c) :=
    congrArg (· ((pairChainComplex R L N).iCycles 1 c))
      (ModuleCat.hom_ext_iff.mp
        ((pairChainComplex R L N).pOpcycles_opcyclesIsoSc'_hom 2 1 0 (by simp) (by simp)))
  have h3 : (ShortComplex.opcyclesMapIso (pairShortComplexIso R L N 0)).hom
        (((pairChainComplex R L N).sc' 2 1 0).pOpcycles
          ((pairChainComplex R L N).iCycles 1 c)) =
      S.pOpcycles ((pairChainComplex R L N).iCycles 1 c) :=
    congrArg (· ((pairChainComplex R L N).iCycles 1 c)) (ModuleCat.hom_ext_iff.mp
      (ShortComplex.p_opcyclesMap (pairShortComplexIso R L N 0).hom))
  have h4 : S.moduleCatOpcyclesIso.hom (S.pOpcycles ((pairChainComplex R L N).iCycles 1 c)) =
      Submodule.Quotient.mk ((pairChainComplex R L N).iCycles 1 c) :=
    congrArg (· ((pairChainComplex R L N).iCycles 1 c))
      (ModuleCat.hom_ext_iff.mp S.pOpcycles_comp_moduleCatOpcyclesIso_hom)
  change (Submodule.Quotient.equiv _ _ (pairChainSubmoduleOneEquiv R L N)
      (map_pairChainSubmoduleOneEquiv_range R L N))
    (S.moduleCatOpcyclesIso.hom
      ((ShortComplex.opcyclesMapIso (pairShortComplexIso R L N 0)).hom
        (((pairChainComplex R L N).opcyclesIsoSc' 2 1 0 (by simp) (by simp)).hom
          (((pairChainComplex R L N).isoHomologyι 1 0 (by simp)
            (pairChainComplex_d_one_zero R L N)).hom
              ((pairChainComplex R L N).homologyπ 1 c))))) = _
  rw [h1, h2, h3, h4]
  rfl

/-- The exterior quotient `K₂(L, N) ⧸ ∂₃(K₃(L, N))`, modeling the relative exterior product
`L ∧ N`. -/
abbrev pairExterior : Type (max uR uL) :=
  pairChainSubmodule R L N 2 ⧸ LinearMap.range (pairChainDiff R L N 2)

private theorem oneEquiv_pairChainDiff_one_mem (w : pairChainSubmodule R L N 2) :
    exteriorPower.oneEquiv R L (ceChainDiff R L 1 w.val) ∈ ⁅(⊤ : LieIdeal R L), N⁆ := by
  have hw := map_pairChainSubmoduleOneEquiv_range R L N ▸
    Submodule.mem_map_of_mem (LinearMap.mem_range_self (pairChainDiff R L N 1) w)
  rw [Submodule.mem_comap, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
    coe_pairChainSubmoduleOneEquiv, coe_pairChainDiff] at hw
  exact hw

private noncomputable def pairChainDiffOneToBracket :
    pairChainSubmodule R L N 2 →ₗ[R] ↥⁅(⊤ : LieIdeal R L), N⁆ where
  toFun w :=
    ⟨exteriorPower.oneEquiv R L (ceChainDiff R L 1 w.val), oneEquiv_pairChainDiff_one_mem R L N w⟩
  map_add' _ _ := Subtype.ext <| by simp
  map_smul' _ _ := Subtype.ext <| by simp

/-- The canonical commutator map `pairExterior R L N →ₗ[R] ⁅(⊤ : LieIdeal R L), N⁆` sending
`n ∧ x` to `⁅n, x⁆`. -/
noncomputable def pairExteriorToBracket :
    pairExterior R L N →ₗ[R] ↥⁅(⊤ : LieIdeal R L), N⁆ :=
  (LinearMap.range (pairChainDiff R L N 2)).liftQ (pairChainDiffOneToBracket R L N) <| by
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    change exteriorPower.oneEquiv R L (ceChainDiff R L 1 (pairChainDiff R L N 2 z).val) = 0
    simp

/-- Evaluation of `pairExteriorToBracket` on the quotient class of
`w : pairChainSubmodule R L N 2`. -/
@[simp, grind =]
theorem pairExteriorToBracket_mk (w : pairChainSubmodule R L N 2) :
    (pairExteriorToBracket R L N (Submodule.Quotient.mk w) : L) =
      exteriorPower.oneEquiv R L (ceChainDiff R L 1 w.val) := by
  rfl

/-- `LieAlgebra.pairExteriorToBracket` is surjective onto `⁅(⊤ : LieIdeal R L), N⁆`. -/
theorem pairExteriorToBracket_surjective :
    Function.Surjective (pairExteriorToBracket R L N) := by
  rw [← LinearMap.range_eq_top, eq_top_iff]
  rintro ⟨y, hy⟩ _
  change y ∈ ⁅(⊤ : LieIdeal R L), N⁆ at hy
  rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span'] at hy
  have hgen : ∀ z ∈ ({⁅x, n⁆ | (x ∈ (⊤ : LieIdeal R L)) (n ∈ N)} : Set L),
      z ∈ Submodule.map ⁅(⊤ : LieIdeal R L), N⁆.toSubmodule.subtype
        (LinearMap.range (pairExteriorToBracket R L N)) := by
    rintro _ ⟨x, -, n, hn, rfl⟩
    have hmem : exteriorPower.ιMulti R 2 ![x, n] ∈ pairChainSubmodule R L N 2 := by
      rw [pairChainSubmodule_two_eq_span, ιMulti_two_swap R n x]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨⟨n, hn⟩, x, rfl⟩)
    refine ⟨pairExteriorToBracket R L N
        (Submodule.Quotient.mk ⟨exteriorPower.ιMulti R 2 ![x, n], hmem⟩),
      LinearMap.mem_range_self _ _, ?_⟩
    simp [ceChainDiff_one_ιMulti]
  obtain ⟨u, hu, hu_eq⟩ := (Submodule.span_le.mpr hgen) hy
  obtain ⟨q, rfl⟩ := hu
  exact ⟨q, Subtype.ext hu_eq⟩

private theorem ker_pairExteriorToBracket_eq_map :
    LinearMap.ker (pairExteriorToBracket R L N) =
      Submodule.map (LinearMap.range (pairChainDiff R L N 2)).mkQ
        (LinearMap.ker (pairChainDiff R L N 1)) := by
  ext q
  obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
  rw [LinearMap.mem_ker, Submodule.mem_map]
  constructor
  · intro hw
    have hw0 : exteriorPower.oneEquiv R L (ceChainDiff R L 1 w.val) = 0 :=
      congrArg Subtype.val hw
    have hw1 : pairChainDiff R L N 1 w = 0 := Subtype.ext <| by
      rw [coe_pairChainDiff, ZeroMemClass.coe_zero]
      exact (exteriorPower.oneEquiv R L).injective (by simpa using hw0)
    exact ⟨w, LinearMap.mem_ker.mpr hw1, rfl⟩
  · rintro ⟨w', hw', hww'⟩
    change Submodule.Quotient.mk w' = Submodule.Quotient.mk w at hww'
    rw [Submodule.Quotient.eq] at hww'
    obtain ⟨z, hz⟩ := hww'
    apply Subtype.ext
    change exteriorPower.oneEquiv R L (ceChainDiff R L 1 w.val) = 0
    have hdiff : ceChainDiff R L 1 w.val = ceChainDiff R L 1 w'.val := by
      rw [← sub_eq_zero, ← map_sub, ← Submodule.coe_sub, ← neg_sub w' w, Submodule.coe_neg,
        map_neg, ← hz, coe_pairChainDiff, ceChainDiff_ceChainDiff, neg_zero]
    rw [hdiff, show ceChainDiff R L 1 w'.val = (pairChainDiff R L N 1 w').val from rfl,
      LinearMap.mem_ker.mp hw', ZeroMemClass.coe_zero, map_zero]

private noncomputable def pairSc321ToKer :
    (pairScConcrete R L N 1).moduleCatLeftHomologyData.H →ₗ[R]
      LinearMap.ker (pairExteriorToBracket R L N) :=
  Submodule.liftQ _
    { toFun := fun w ↦
        ⟨Submodule.Quotient.mk w.val, by
          rw [ker_pairExteriorToBracket_eq_map]
          exact Submodule.mem_map_of_mem w.property⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    (by
      rintro ⟨w, hw⟩ ⟨z, hz⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      let w' : pairChainSubmodule R L N 2 := w
      change Submodule.Quotient.mk w' = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨z, congrArg Subtype.val hz⟩)

private theorem pairSc321ToKer_bijective :
    Function.Bijective (pairSc321ToKer R L N) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro q hq
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective _ q
    have hmk : (Submodule.Quotient.mk w.val : pairExterior R L N) = 0 := congrArg Subtype.val hq
    obtain ⟨z, hz⟩ := (Submodule.Quotient.mk_eq_zero _).mp hmk
    exact (Submodule.mem_bot R).mpr
      ((Submodule.mkQ_apply _ _).trans
        ((Submodule.Quotient.mk_eq_zero _).mpr ⟨z, Subtype.ext hz⟩))
  · rintro ⟨q, hq⟩
    rw [ker_pairExteriorToBracket_eq_map, Submodule.mem_map] at hq
    obtain ⟨w, hw, rfl⟩ := hq
    exact ⟨Submodule.Quotient.mk ⟨w, hw⟩, rfl⟩

/-- The kernel of `pairExteriorToBracket R L N` is canonically `R`-linearly equivalent to
`PairMultiplier R L N`. -/
noncomputable def pairExteriorKerEquivPairMultiplier :
    LinearMap.ker (pairExteriorToBracket R L N) ≃ₗ[R] PairMultiplier R L N :=
  (LinearEquiv.ofBijective (pairSc321ToKer R L N) (pairSc321ToKer_bijective R L N)).symm.trans
    ((pairChainComplex R L N).homologyIsoSc' 3 2 1 (by simp) (by simp) ≪≫
      ShortComplex.homologyMapIso (pairShortComplexIso R L N 1) ≪≫
      (pairScConcrete R L N 1).moduleCatHomologyIso).toLinearEquiv.symm

end PairHomologyAndMultiplier

section OverField

variable (k : Type uR) [Field k] (L : Type uL) [LieRing L] [LieAlgebra k L]
  [FiniteDimensional k L] (N : LieIdeal k L)

/-- Over a finite-dimensional Lie algebra over a field,
`finrank k (pairExterior k L N) = finrank k (PairMultiplier k L N) + finrank k ⁅⊤, N⁆`. -/
theorem finrank_pairExterior_eq :
    Module.finrank k (pairExterior k L N) =
      Module.finrank k (PairMultiplier k L N) + Module.finrank k ↥⁅(⊤ : LieIdeal k L), N⁆ := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (pairExteriorToBracket k L N)
  have hrange : LinearMap.range (pairExteriorToBracket k L N) = ⊤ :=
    LinearMap.range_eq_top.mpr (pairExteriorToBracket_surjective k L N)
  rw [hrange, finrank_top, (pairExteriorKerEquivPairMultiplier k L N).finrank_eq, add_comm] at hrn
  exact hrn.symm

end OverField

end LieAlgebra
