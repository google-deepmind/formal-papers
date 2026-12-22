/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.SchmidtArchimedean
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Normal.Closure
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproxProd
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Classes
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Span
public import TauCeti.NumberTheory.Height.Northcott
public import TauCeti.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Mult
public import TauCeti.NumberTheory.NumberField.PlacesOver.Extension
public import TauCeti.NumberTheory.NumberField.PlacesOver.Galois
public import TauCeti.NumberTheory.NumberField.PlacesOver.Ramification
public import TauCeti.NumberTheory.NumberField.PlacesOver.Relative
public import TauCeti.RingTheory.DedekindDomain.SInteger.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.SInteger.Primitive

/-!
# Reduction of Schmidt's Subspace Theorem to the Parametric Form

This module proves `NumberField.SchmidtReduction.schmidt_subspace_of_parametric`, reducing the
general $S$-adic number-field form of Schmidt's Subspace Theorem to the parametric subspace
theorem for approximation domains on `Fin n` (`2 ≤ n`).
-/

public section

open AbsoluteValue Filter Finset Height IsDedekindDomain Module NumberField Real

namespace NumberField.SchmidtReduction

/-! ### Part 2: Linear-Form Transport and Galois Conjugation -/

section LinearFormTransport

/-- Conjugate a linear form `l` on `Fin n → E` by a `K`-automorphism `τ : E ≃ₐ[K] E`:
`z ↦ τ.symm (l (fun j ↦ τ (z j)))`. -/
private def conjForm {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (τ : E ≃ₐ[K] E) (l : Dual E (Fin n → E)) : Dual E (Fin n → E) where
  toFun z := τ.symm (l fun j ↦ τ (z j))
  map_add' x y := by
    have h : (fun j ↦ τ ((x + y) j)) = (fun j ↦ τ (x j)) + (fun j ↦ τ (y j)) := by
      ext j; simp
    rw [h, map_add, map_add]
  map_smul' a x := by
    have h : (fun j ↦ τ ((a • x) j)) = τ a • (fun j ↦ τ (x j)) := by
      ext j; simp
    rw [h, map_smul, smul_eq_mul, map_mul, AlgEquiv.symm_apply_apply]
    simp

private lemma conjForm_apply_algebraMap {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (τ : E ≃ₐ[K] E) (l : Dual E (Fin n → E)) (x : Fin n → K) :
    conjForm τ l (fun j ↦ algebraMap K E (x j)) = τ.symm (l (fun j ↦ algebraMap K E (x j))) := by
  simp [conjForm]

private lemma linearIndependent_conjForm {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (τ : E ≃ₐ[K] E) {l : Fin n → Dual E (Fin n → E)} (hl : LinearIndependent E l) :
    LinearIndependent E (fun i ↦ conjForm τ (l i)) := by
  rw [Fintype.linearIndependent_iff] at hl ⊢
  intro c hc i
  have hc' : ∑ j, τ (c j) • l j = 0 := by
    refine LinearMap.ext fun z ↦ ?_
    have h := LinearMap.congr_fun hc (fun k ↦ τ.symm (z k))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
      conjForm, LinearMap.coe_mk, AddHom.coe_mk, AlgEquiv.apply_symm_apply] at h ⊢
    have hτ := congrArg τ h
    rw [map_sum, map_zero] at hτ
    simpa [map_mul] using hτ
  exact τ.injective (by rw [map_zero]; exact hl (fun j ↦ τ (c j)) hc' i)

/-- Base-change a linear form on `Fin n → M` along a ring hom `f : M →+* E`. -/
private def mapForm {M E : Type*} [Field M] [Field E] {n : ℕ}
    (f : M →+* E) (l : Dual M (Fin n → M)) : Dual E (Fin n → E) where
  toFun z := ∑ j, f (l (Pi.single j 1)) * z j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

private lemma mapForm_apply_comp {M E : Type*} [Field M] [Field E] {n : ℕ}
    (f : M →+* E) (l : Dual M (Fin n → M)) (x : Fin n → M) :
    mapForm f l (fun j ↦ f (x j)) = f (l x) := by
  have hx : x = ∑ j, x j • Pi.single j (1 : M) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp only [mapForm, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, map_sum, map_mul]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma linearIndependent_iff_det_ne_zero {M : Type*} [Field M] {n : ℕ}
    (l : Fin n → Dual M (Fin n → M)) :
    LinearIndependent M l ↔ (Matrix.of fun i j ↦ l i (Pi.single j 1)).det ≠ 0 := by
  let A : Matrix (Fin n) (Fin n) M := Matrix.of fun i j ↦ l i (Pi.single j 1)
  have hiff : (∀ c : Fin n → M, A.transpose.mulVec c = 0 → c = 0) ↔ A.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_transpose,
      ← Matrix.mulVec_injective_iff_isUnit]
    constructor
    · intro h x y hxy
      have hsub : A.transpose.mulVec (x - y) = 0 := by
        rw [Matrix.mulVec_sub, hxy, sub_self]
      exact sub_eq_zero.mp (h (x - y) hsub)
    · intro h c hc
      exact h (by simpa using hc)
  rw [← hiff, Fintype.linearIndependent_iff]
  constructor
  · intro hl c hc
    ext i
    refine hl c ?_ i
    refine LinearMap.ext fun z ↦ ?_
    rw [LinearMap.zero_apply]
    have hz : z = ∑ j, z j • Pi.single j (1 : M) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    rw [hz, LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, map_sum, map_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hj : (A.transpose.mulVec c) j = 0 := congrFun hc j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, A] at hj
    calc _ = z j * ∑ x : Fin n, l x (Pi.single j 1) * c x := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = z j * 0 := by rw [hj]
      _ = 0 := mul_zero _
  · intro hA c hc i
    have hc' : A.transpose.mulVec c = 0 := by
      ext j
      have h := LinearMap.congr_fun hc (Pi.single j 1)
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, A,
        LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h ⊢
      simpa [mul_comm] using h
    exact congrFun (hA c hc') i

private lemma linearIndependent_mapForm {M E : Type*} [Field M] [Field E] {n : ℕ}
    (f : M →+* E) {l : Fin n → Dual M (Fin n → M)} (hl : LinearIndependent M l) :
    LinearIndependent E (fun i ↦ mapForm f (l i)) := by
  rw [linearIndependent_iff_det_ne_zero] at hl ⊢
  have hmat : (Matrix.of fun i j ↦ mapForm f (l i) (Pi.single j 1)) =
      f.mapMatrix (Matrix.of fun i j ↦ l i (Pi.single j 1)) := by
    ext i j
    simp [mapForm, Pi.single_apply]
  rw [hmat, ← RingHom.map_det]
  exact (map_ne_zero f).mpr hl

private lemma linearIndependent_proj {E : Type*} [Field E] {n : ℕ} :
    LinearIndependent E (fun i : Fin n ↦ LinearMap.proj (R := E) (φ := fun _ : Fin n ↦ E) i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := LinearMap.congr_fun hc (Pi.single i 1)
  simpa [Pi.single_apply] using h

end LinearFormTransport

/-! ### Part 3: Reduction on a Single Number Field to the Parametric Subspace Theorem -/

section SameFieldReduction

/-- On a single number field `E` (where both points and linear forms have coefficients in `E`),
the Parametric Subspace Theorem implies Schmidt's Subspace Theorem for `Sinf = univ`. -/
private theorem schmidt_same_field_of_parametric {E : Type*} [Field E] [NumberField E]
    {n : ℕ} (hn : 2 ≤ n)
    (Sfin : Finset (FinitePlace E))
    (L : AbsoluteValue E ℝ → Fin n → Dual E (Fin n → E))
    (hLInf : ∀ v : InfinitePlace E, LinearIndependent E (L v.val))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent E (L v.val))
    {ε : ℝ} (hε : 0 < ε)
    (hparam : ∀ (S₀ : Finset (FinitePlace E))
      (L₀ : AbsoluteValue E ℝ → Fin n → Dual E (Fin n → E)),
      (∀ v : InfinitePlace E, LinearIndependent E (L₀ v.val)) →
      (∀ v ∈ S₀, LinearIndependent E (L₀ v.val)) →
      ∀ (c : AbsoluteValue E ℝ → Fin n → ℝ),
      TauCeti.NumberField.approxWeight S₀ c < 0 →
      ∃ (Q₁ : ℝ) (T : Finset (Submodule E (Fin n → E))),
        (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ Q : ℝ, Q₁ ≤ Q → ∃ W ∈ T, TauCeti.NumberField.approxSpan S₀ L₀ c Q ≤ W) :
    ∃ T : Finset (Submodule E (Fin n → E)),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin n → E, x ≠ 0 →
        approxProd Finset.univ Sfin id L x ≤ Height.mulHeight x ^ (-(n : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  -- Enlarge `Sfin` to `S₀` so `𝒪_{S₀}` is a PID.
  obtain ⟨S_primes, hS_sub, hPID⟩ :=
    IsDedekindDomain.exists_finset_superset_isPrincipalIdealRing_integer (R := 𝓞 E) E
      (Sfin.image FinitePlace.maximalIdeal)
  let S₀ : Finset (FinitePlace E) := S_primes.image FinitePlace.mk
  have hSfin_sub : Sfin ⊆ S₀ := fun v hv ↦ by
    refine Finset.mem_image.mpr ⟨v.maximalIdeal, hS_sub (Finset.mem_image_of_mem _ hv),
      v.mk_maximalIdeal⟩
  have hS₀_img : FinitePlace.maximalIdeal '' (S₀ : Set (FinitePlace E)) =
      (S_primes : Set (HeightOneSpectrum (𝓞 E))) := by
    ext 𝔭
    simp only [Set.mem_image, Finset.mem_coe, S₀, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨𝔮, h𝔮, rfl⟩, rfl⟩
      simpa [FinitePlace.maximalIdeal_mk] using h𝔮
    · intro h𝔭
      exact ⟨FinitePlace.mk 𝔭, ⟨𝔭, h𝔭, rfl⟩, FinitePlace.maximalIdeal_mk 𝔭⟩
  have _ : IsPrincipalIdealRing
      ((FinitePlace.maximalIdeal '' (S₀ : Set (FinitePlace E))).integer E) := by
    rw [hS₀_img]; exact hPID
  -- Replace `L` by coordinate forms on `S₀ \ Sfin`.
  let L₀ : AbsoluteValue E ℝ → Fin n → Dual E (Fin n → E) := fun v ↦
    if v ∈ (S₀ \ Sfin).image (fun w : FinitePlace E ↦ w.val) then fun i ↦ LinearMap.proj i else L v
  have hL₀_inf (v : InfinitePlace E) : L₀ v.val = L v.val := by
    have hnot : v.val ∉ (S₀ \ Sfin).image (fun w : FinitePlace E ↦ w.val) := by
      simp only [Finset.mem_image, not_exists, not_and]
      intro w _ hw
      exact InfinitePlace.not_isNonarchimedean v (hw ▸ w.add_le)
    dsimp only [L₀]; simp only [hnot, ↓reduceIte]
  have hL₀_fin_mem {v : FinitePlace E} (hv : v ∈ Sfin) : L₀ v.val = L v.val := by
    have hnot : v.val ∉ (S₀ \ Sfin).image (fun w : FinitePlace E ↦ w.val) := by
      simp only [Finset.mem_image, Finset.mem_sdiff, not_exists, not_and]
      intro w hw hvw
      have heq : w = v := Subtype.ext hvw
      exact hw.2 (heq ▸ hv)
    dsimp only [L₀]; simp only [hnot, ↓reduceIte]
  have hL₀_fin_sdiff {v : FinitePlace E} (hv : v ∈ S₀) (hv' : v ∉ Sfin) :
      L₀ v.val = fun i ↦ LinearMap.proj i := by
    have hmem : v.val ∈ (S₀ \ Sfin).image (fun w : FinitePlace E ↦ w.val) :=
      Finset.mem_image.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hv, hv'⟩, rfl⟩
    dsimp only [L₀]; simp only [hmem, ↓reduceIte]
  have hL₀Inf : ∀ v : InfinitePlace E, LinearIndependent E (L₀ v.val) := fun v ↦ by
    rw [hL₀_inf]; exact hLInf v
  have hL₀Fin : ∀ v ∈ S₀, LinearIndependent E (L₀ v.val) := fun v hv ↦ by
    by_cases hv' : v ∈ Sfin
    · rw [hL₀_fin_mem hv']; exact hLFin v hv'
    · rw [hL₀_fin_sdiff hv hv']; exact linearIndependent_proj
  have happrox_le (x : Fin n → E) :
      approxProd Finset.univ S₀ id L₀ x ≤ approxProd Finset.univ Sfin id L x := by
    have h1 : approxProd Finset.univ S₀ id L₀ x ≤ approxProd Finset.univ Sfin id L₀ x :=
      approxProd_le_approxProd_of_subset Subset.rfl hSfin_sub
        (fun _ _ h ↦ (h (Finset.mem_univ _)).elim)
        (fun _ _ _ ↦ ⟨by ext; simp⟩)
        (fun _ _ h ↦ (h (Finset.mem_univ _)).elim)
        (fun v hv hv' i ↦ by rw [hL₀_fin_sdiff hv hv']) x
    refine h1.trans_eq ?_
    simp only [approxProd_def]
    congr 1
    · refine Finset.prod_congr rfl fun v _ ↦ by rw [hL₀_inf v]
    · refine Finset.prod_congr rfl fun v hv ↦ by rw [hL₀_fin_mem hv]
  -- Apply `exists_finset_forall_exists_smul_mem_approxDomain`.
  obtain ⟨Cgrid, Q₀, hCgrid_wt, hCgrid_cov⟩ :=
    TauCeti.NumberField.exists_finset_forall_exists_smul_mem_approxDomain S₀ L₀ hε
  -- For each `c ∈ Cgrid`, apply `hparam`.
  have hparam_c (c : {c // c ∈ Cgrid}) :
      ∃ (Q₁ : ℝ) (T : Finset (Submodule E (Fin n → E))),
        (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ Q : ℝ, Q₁ ≤ Q → ∃ W ∈ T, TauCeti.NumberField.approxSpan S₀ L₀ c.val Q ≤ W :=
    hparam S₀ L₀ hL₀Inf hL₀Fin c.val ((hCgrid_wt c.val c.property).trans_lt (by linarith))
  choose Q₁ Tc hTc_prop hTc_cov using hparam_c
  set Qmax : ℝ := max Q₀ 1 + ∑ c ∈ Cgrid.attach, max (Q₁ c) 0
  have hsum_nn : 0 ≤ ∑ c ∈ Cgrid.attach, max (Q₁ c) 0 :=
    Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hQ₀_le : Q₀ ≤ Qmax := (le_max_left Q₀ 1).trans (by linarith)
  have hQ₁_le (c : {c // c ∈ Cgrid}) : Q₁ c ≤ Qmax := by
    have h1 : Q₁ c ≤ max (Q₁ c) 0 := le_max_left _ _
    have h2 : max (Q₁ c) 0 ≤ ∑ d ∈ Cgrid.attach, max (Q₁ d) 0 :=
      Finset.single_le_sum (fun _ _ ↦ le_max_right _ _) (Finset.mem_attach _ c)
    have h3 : (0 : ℝ) ≤ max Q₀ 1 := le_trans zero_le_one (le_max_right _ _)
    linarith
  -- Collect the 4 finite families of proper subspaces:
  -- (1) Kernels `ker (L₀ v.1 i)` at infinite places and `S₀`.
  let TkerInf : Finset (Submodule E (Fin n → E)) :=
    (Finset.univ.product Finset.univ).image fun p : InfinitePlace E × Fin n ↦
      LinearMap.ker (L₀ p.1.val p.2)
  let TkerFin : Finset (Submodule E (Fin n → E)) :=
    (S₀.product Finset.univ).image fun p : FinitePlace E × Fin n ↦
      LinearMap.ker (L₀ p.1.val p.2)
  -- (2) Lines spanned by projective points of height `≤ Qmax` (finite by Northcott).
  have hfin_low : {p : Projectivization E (Fin n → E) | p.mulHeight ≤ Qmax}.Finite :=
    Northcott.finite_le Qmax
  let Tlow : Finset (Submodule E (Fin n → E)) :=
    hfin_low.toFinset.image fun p : Projectivization E (Fin n → E) ↦ p.submodule
  -- (3) Parametric subspaces `Tc c` for `c ∈ Cgrid`.
  let Tparam : Finset (Submodule E (Fin n → E)) :=
    Cgrid.attach.biUnion Tc
  refine ⟨TkerInf ∪ TkerFin ∪ Tlow ∪ Tparam, ?_, ?_⟩
  · -- Every subspace in the union is proper (`≠ ⊤`).
    intro W hW
    simp only [Finset.mem_union] at hW
    rcases hW with ((hW | hW) | hW) | hW
    · obtain ⟨⟨v, i⟩, -, rfl⟩ := Finset.mem_image.mp hW
      intro htop
      have h0 : L₀ v.val i = 0 := LinearMap.ker_eq_top.mp htop
      exact (hL₀Inf v).ne_zero i h0
    · obtain ⟨⟨v, i⟩, hvi, rfl⟩ := Finset.mem_image.mp hW
      intro htop
      have h0 : L₀ v.val i = 0 := LinearMap.ker_eq_top.mp htop
      exact (hL₀Fin v (Finset.mem_product.mp hvi).1).ne_zero i h0
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hW
      intro htop
      have h1 : Module.finrank E p.submodule = 1 := p.finrank_submodule
      rw [htop, finrank_top, Module.finrank_fin_fun] at h1
      omega
    · obtain ⟨c, -, hWc⟩ := Finset.mem_biUnion.mp hW
      exact hTc_prop c W hWc
  · -- Every nonzero solution lies in one of the proper subspaces.
    intro x hx happrox
    by_cases hkerInf : ∃ (v : InfinitePlace E) (i : Fin n), L₀ v.val i x = 0
    · obtain ⟨v, i, hvi⟩ := hkerInf
      refine ⟨LinearMap.ker (L₀ v.val i), ?_, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(v, i), Finset.mem_univ _, rfl⟩)))
    by_cases hkerFin : ∃ v ∈ S₀, ∃ i : Fin n, L₀ v.val i x = 0
    · obtain ⟨v, hv, i, hvi⟩ := hkerFin
      refine ⟨LinearMap.ker (L₀ v.val i), ?_, hvi⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(v, i), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩)))
    by_cases hH : Height.mulHeight x ≤ Qmax
    · let p := Projectivization.mk E x hx
      have hp_mem : p ∈ hfin_low.toFinset := by
        rw [Set.Finite.mem_toFinset]
        change p.mulHeight ≤ Qmax
        rwa [Projectivization.mulHeight_mk]
      refine ⟨p.submodule, ?_, by
        rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self x⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨p, hp_mem, rfl⟩))
    -- High-height solution with all linear forms nonzero: scale to `S₀`-primitive.
    push Not at hkerInf hkerFin hH
    obtain ⟨a, ha0, ha_prim⟩ := Set.exists_isPrimitive_smul
      (S := FinitePlace.maximalIdeal '' (S₀ : Set (FinitePlace E))) hx
    set y : Fin n → E := a • x
    have hHy : Height.mulHeight y = Height.mulHeight x :=
      Height.mulHeight_smul_eq_mulHeight x ha0
    have hL₀y_inf (v : InfinitePlace E) (i : Fin n) : L₀ v.val i y ≠ 0 := by
      simp only [y, map_smul, smul_eq_mul, ne_eq, mul_eq_zero, ha0, false_or]
      exact hkerInf v i
    have hL₀y_fin (v : FinitePlace E) (hv : v ∈ S₀) (i : Fin n) : L₀ v.val i y ≠ 0 := by
      simp only [y, map_smul, smul_eq_mul, ne_eq, mul_eq_zero, ha0, false_or]
      exact hkerFin v hv i
    have happrox_y : approxProd Finset.univ S₀ id L₀ y ≤ Height.mulHeight y ^ (-(n : ℝ) - ε) := by
      rw [hHy, approxProd_smul (fun _ _ ↦ ⟨by ext; simp⟩) (fun _ _ ↦ ⟨by ext; simp⟩) ha0 x]
      exact (happrox_le x).trans happrox
    obtain ⟨u, c, hc_mem, huy⟩ := hCgrid_cov y ha_prim (hQ₀_le.trans (hHy.symm ▸ hH.le))
      hL₀y_inf hL₀y_fin (by simpa using happrox_y)
    obtain ⟨W, hWc, hspanW⟩ := hTc_cov ⟨c, hc_mem⟩ (Height.mulHeight y)
      ((hQ₁_le ⟨c, hc_mem⟩).trans (hHy.symm ▸ hH.le))
    have huyW : (((u : Eˣ) : E) • y) ∈ W :=
      hspanW (TauCeti.NumberField.mem_approxSpan_of_mem huy)
    have hxW : x ∈ W := by
      have hu0 : ((u : Eˣ) : E) ≠ 0 := Units.ne_zero _
      have hscale : (a⁻¹ * ((u : Eˣ) : E)⁻¹) • (((u : Eˣ) : E) • y) = x := by
        simp only [y, smul_smul]
        rw [show a⁻¹ * ((u : Eˣ) : E)⁻¹ * (((u : Eˣ) : E) * a) = 1 by field_simp [ha0, hu0],
          one_smul]
      rw [← hscale]
      exact W.smul_mem _ huyW
    exact ⟨W, Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨c, hc_mem⟩, Finset.mem_attach _ _, hWc⟩), hxW⟩

end SameFieldReduction

/-! ### Part 4: Galois Extension Reduction and General Index Transport -/

section GeneralReduction

/-- Helper: for any finite extension of number fields `E / K` and `x : Fin n → K`, the sup norm at
a finite place `u` of `E` lying over `v : FinitePlace K` is `(⨆ j, v (x j)) ^ u.localDegree K`. -/
private lemma ciSup_finitePlace_algebraMap {K E : Type*} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] {n : ℕ} (hn : 0 < n)
    (v : FinitePlace K) (u : FinitePlace E) [u.LiesOver v] (x : Fin n → K) :
    (⨆ j : Fin n, u (algebraMap K E (x j))) = (⨆ j : Fin n, v (x j)) ^ u.localDegree K := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpoint (j : Fin n) : u (algebraMap K E (x j)) = v (x j) ^ u.localDegree K :=
    FinitePlace.apply_algebraMap u v (x j)
  simp_rw [hpoint]
  apply le_antisymm
  · refine ciSup_le fun j ↦ pow_le_pow_left₀ (apply_nonneg _ _) ?_ _
    exact Finite.le_ciSup (fun j : Fin n ↦ v (x j)) j
  · obtain ⟨j₀, hj₀⟩ := Finite.exists_max (fun j : Fin n ↦ v (x j))
    have hsup : (⨆ j : Fin n, v (x j)) = v (x j₀) :=
      le_antisymm (ciSup_le hj₀) (Finite.le_ciSup (fun j : Fin n ↦ v (x j)) j₀)
    rw [hsup]
    exact Finite.le_ciSup (fun j : Fin n ↦ v (x j) ^ u.localDegree K) j₀

/-- Pull back a proper `E`-subspace of `Fin n → E` along `algebraMap K E` to a proper `K`-subspace
of `Fin n → K`. -/
private def comapSubspace {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    (W : Submodule E (Fin n → E)) : Submodule K (Fin n → K) :=
  (W.restrictScalars K).comap
    ({ toFun := fun x j ↦ algebraMap K E (x j)
       map_add' := fun x y ↦ by ext j; simp
       map_smul' := fun a x ↦ by ext j; simp [Algebra.smul_def] } :
      (Fin n → K) →ₗ[K] (Fin n → E))

private lemma comapSubspace_ne_top {K E : Type*} [Field K] [Field E] [Algebra K E] {n : ℕ}
    {W : Submodule E (Fin n → E)} (hW : W ≠ ⊤) : comapSubspace (K := K) W ≠ ⊤ := by
  intro htop
  apply hW
  rw [eq_top_iff]
  intro z _
  have hz : z = ∑ j : Fin n, z j • Pi.single j (1 : E) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hz]
  refine Submodule.sum_mem W fun j _ ↦ W.smul_mem (z j) ?_
  have hmem : Pi.single j (1 : K) ∈ comapSubspace (K := K) W := by
    rw [htop]; trivial
  have heq : (fun k ↦ algebraMap K E (Pi.single (M := fun _ : Fin n ↦ K) j 1 k)) =
      Pi.single j (1 : E) := by
    ext k
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  simpa [comapSubspace, heq] using hmem

/-- Given a finite subextension `M` of `F / K` containing the coefficients of `L` and a finite
Galois extension `E / K` containing `M`, the Parametric Subspace Theorem on `E` implies Schmidt's
Subspace Theorem on `K`. -/
private theorem schmidt_fin_of_galois {K M E : Type*} [Field K] [NumberField K]
    [Field M] [NumberField M] [Algebra K M]
    [Field E] [NumberField E] [Algebra K E] [Algebra M E] [IsScalarTower K M E] [IsGalois K E]
    {n : ℕ} (hn : 2 ≤ n)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (wM : AbsoluteValue K ℝ → AbsoluteValue M ℝ)
    (hwM_inf : ∀ v ∈ Sinf, (wM v.val).LiesOver v.val)
    (hwM_fin : ∀ v ∈ Sfin, (wM v.val).LiesOver v.val)
    (LM : AbsoluteValue K ℝ → Fin n → Dual M (Fin n → M))
    (hLM_inf_li : ∀ v ∈ Sinf, LinearIndependent M (LM v.val))
    (hLM_fin_li : ∀ v ∈ Sfin, LinearIndependent M (LM v.val))
    {ε : ℝ} (hε : 0 < ε)
    (hparamE : ∀ (S₀ : Finset (FinitePlace E))
      (L₀ : AbsoluteValue E ℝ → Fin n → Dual E (Fin n → E)),
      (∀ v : InfinitePlace E, LinearIndependent E (L₀ v.val)) →
      (∀ v ∈ S₀, LinearIndependent E (L₀ v.val)) →
      ∀ (c : AbsoluteValue E ℝ → Fin n → ℝ),
      TauCeti.NumberField.approxWeight S₀ c < 0 →
      ∃ (Q₁ : ℝ) (T : Finset (Submodule E (Fin n → E))),
        (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ Q : ℝ, Q₁ ≤ Q → ∃ W ∈ T, TauCeti.NumberField.approxSpan S₀ L₀ c Q ≤ W) :
    ∃ T : Finset (Submodule K (Fin n → K)),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        approxProd Sinf Sfin wM LM x ≤ Height.mulHeight x ^ (-(n : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  -- Extend `wM v.1` to `E` for `v ∈ Sinf` and `v ∈ Sfin`.
  have hex_inf (v : {v : InfinitePlace K // v ∈ Sinf}) :
      ∃ uE : InfinitePlace E, uE.LiesOver v.val ∧
          ∀ y : M, uE (algebraMap M E y) = wM v.val.val y := by
    have _ := hwM_inf v.val v.property
    obtain ⟨uM, huM_eq, huM_over⟩ := exists_infinitePlace_eq_of_liesOver v.val (wM v.val.val)
    obtain ⟨uE, huE_over⟩ := exists_infinitePlace_liesOver (E := E) uM
    refine ⟨uE, AbsoluteValue.LiesOver.trans v.val.val uM.val uE.val, fun y ↦ ?_⟩
    have h1 : uE (algebraMap M E y) = uM y := by
      have hcomap := InfinitePlace.LiesOver.comap_eq uE uM
      simpa [InfinitePlace.comap_apply] using congrArg (fun p : InfinitePlace M ↦ p y) hcomap
    rw [h1]
    exact congrFun (congrArg DFunLike.coe huM_eq) y
  choose uInf huInf_over huInf_val using hex_inf
  have hex_fin (v : {v : FinitePlace K // v ∈ Sfin}) :
      ∃ wE : AbsoluteValue E ℝ, wE.LiesOver (wM v.val.val) ∧ wE.LiesOver v.val.val := by
    have _ := hwM_fin v.val v.property
    obtain ⟨wE, hwE⟩ := FinitePlace.exists_liesOver_of_liesOver (E := E) v.val (wM v.val.val)
    refine ⟨wE, hwE, ⟨AbsoluteValue.ext fun x ↦ ?_⟩⟩
    change wE (algebraMap K E x) = v.val.val x
    rw [IsScalarTower.algebraMap_apply K M E, LiesOver.apply_algebraMap (wM v.val.val),
      LiesOver.apply_algebraMap v.val.val]
  choose wFin hwFin_M hwFin_K using hex_fin
  -- For each place `u` of `E` over `Sinf` or `Sfin`, pick a Galois conjugate and define `LE`.
  let SfinE : Finset (FinitePlace E) :=
    Sfin.biUnion fun v ↦ (FinitePlace.finite_placesOver (F := E) v).toFinset
  have hmem_SfinE (u : FinitePlace E) : u ∈ SfinE ↔ ∃ v ∈ Sfin, u.LiesOver v := by
    simp [SfinE, FinitePlace.mem_placesOver]
  have hex_gal_inf (u : InfinitePlace E) (hu : u.comap (algebraMap K E) ∈ Sinf) :
      ∃ σ : E ≃ₐ[K] E, σ • uInf ⟨u.comap (algebraMap K E), hu⟩ = u := by
    set v : InfinitePlace K := u.comap (algebraMap K E)
    have hcomap : (uInf ⟨v, hu⟩).comap (algebraMap K E) = u.comap (algebraMap K E) :=
      InfinitePlace.LiesOver.comap_eq (uInf ⟨v, hu⟩) v
    exact InfinitePlace.exists_smul_eq_of_comap_eq hcomap
  have hex_gal_fin (u : FinitePlace E) (hu : u ∈ SfinE) :
      ∃ (v : FinitePlace K) (hv : v ∈ Sfin) (σ : E ≃ₐ[K] E),
        u.LiesOver v ∧ σ • wFin ⟨v, hv⟩ = u.relativeAbsValue K := by
    obtain ⟨v, hv, huv⟩ := (hmem_SfinE u).mp hu
    have _ := hwFin_K ⟨v, hv⟩
    have _ : (u.relativeAbsValue K).LiesOver v.val := by
      refine ⟨AbsoluteValue.ext fun x ↦ ?_⟩
      exact FinitePlace.relativeAbsValue_algebraMap u v x
    obtain ⟨σ, hσ⟩ := exists_smul_eq_of_liesOver_finitePlace v (wFin ⟨v, hv⟩) (u.relativeAbsValue K)
    exact ⟨v, hv, σ, huv, hσ⟩
  let LE : AbsoluteValue E ℝ → Fin n → Dual E (Fin n → E) := fun abv i ↦
    if h : ∃ u : InfinitePlace E, u.val = abv ∧ u.comap (algebraMap K E) ∈ Sinf then
      let u := h.choose
      let hu := h.choose_spec.2
      let σ := (hex_gal_inf u hu).choose
      conjForm σ.symm (mapForm (algebraMap M E) (LM (u.comap (algebraMap K E)).val i))
    else if h' : ∃ u : FinitePlace E, u.val = abv ∧ u ∈ SfinE then
      let u := h'.choose
      let hu := h'.choose_spec.2
      let v := (hex_gal_fin u hu).choose
      let σ := (hex_gal_fin u hu).choose_spec.choose_spec.choose
      conjForm σ.symm (mapForm (algebraMap M E) (LM v.val i))
    else LinearMap.proj i
  have hLE_inf_li (u : InfinitePlace E) : LinearIndependent E (LE u.val) := by
    by_cases h : ∃ u' : InfinitePlace E, u'.val = u.val ∧ u'.comap (algebraMap K E) ∈ Sinf
    · have heq : LE u.val = fun i ↦ conjForm (hex_gal_inf h.choose h.choose_spec.2).choose.symm
          (mapForm (algebraMap M E) (LM (h.choose.comap (algebraMap K E)).val i)) := by
        ext i z; simp [LE, h]
      rw [heq]
      exact linearIndependent_conjForm _ (linearIndependent_mapForm _
        (hLM_inf_li _ h.choose_spec.2))
    · have hnot : ¬ ∃ u' : FinitePlace E, u'.val = u.val ∧ u' ∈ SfinE := by
        rintro ⟨u', hu', _⟩
        exact InfinitePlace.not_isNonarchimedean u (hu' ▸ u'.add_le)
      have heq : LE u.val = fun i ↦ LinearMap.proj i := by
        ext i z; simp [LE, h]
      rw [heq]
      exact linearIndependent_proj
  have hLE_fin_li (u : FinitePlace E) (hu : u ∈ SfinE) : LinearIndependent E (LE u.val) := by
    have hnot : ¬ ∃ u' : InfinitePlace E, u'.val = u.val ∧ u'.comap (algebraMap K E) ∈ Sinf := by
      rintro ⟨u', hu', _⟩
      exact InfinitePlace.not_isNonarchimedean u' (hu' ▸ u.add_le)
    have h' : ∃ u' : FinitePlace E, u'.val = u.val ∧ u' ∈ SfinE := ⟨u, rfl, hu⟩
    have heq : LE u.val = fun i ↦
        conjForm (hex_gal_fin h'.choose h'.choose_spec.2).choose_spec.choose_spec.choose.symm
          (mapForm (algebraMap M E) (LM
              (hex_gal_fin h'.choose h'.choose_spec.2).choose.val i)) := by
      ext i z; simp [LE, h']
    rw [heq]
    exact linearIndependent_conjForm _ (linearIndependent_mapForm _
      (hLM_fin_li _ (hex_gal_fin h'.choose h'.choose_spec.2).choose_spec.choose))
  -- Prove `approxProd univ SfinE id LE (x_E) ≤ approxProd ... ^ [E:K]`.
  have happrox_ext (x : Fin n → K) :
      approxProd Finset.univ SfinE id LE (algebraMap K E ∘ x) ≤
        approxProd Sinf Sfin wM LM x ^ Module.finrank K E := by
    let xE : Fin n → E := algebraMap K E ∘ x
    have hinf_prod :
        ∏ u : InfinitePlace E,
          (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) ^ u.mult ≤
        (∏ v ∈ Sinf,
          (∏ i : Fin n, wM v.val (LM v.val i fun j ↦ algebraMap K M (x j)) / ⨆ j, v
              (x j)) ^ v.mult) ^
            Module.finrank K E := by
      let SinfE : Finset (InfinitePlace E) :=
        Finset.univ.filter fun u : InfinitePlace E ↦ u.comap (algebraMap K E) ∈ Sinf
      have hcompl_le : ∏ u ∈ SinfEᶜ,
          (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) ^ u.mult ≤ 1 := by
        refine Finset.prod_le_one₀
          (fun u _ ↦ pow_nonneg (prod_div_iSup_nonneg u.val u.val (LE u.val) xE) _) fun u hu ↦ ?_
        have hu_not : u.comap (algebraMap K E) ∉ Sinf := by simpa [SinfE] using hu
        have hnot1 : ¬ ∃ u' : InfinitePlace E, u'.val = u.val ∧
            u'.comap (algebraMap K E) ∈ Sinf := by
          rintro ⟨u', hu', hmem⟩
          have heq : u' = u := Subtype.ext hu'
          exact hu_not (heq ▸ hmem)
        have hnot2 : ¬ ∃ u' : FinitePlace E, u'.val = u.val ∧ u' ∈ SfinE := by
          rintro ⟨u', hu', _⟩
          exact InfinitePlace.not_isNonarchimedean u (hu' ▸ u'.add_le)
        have hproj : ∀ i, LE u.val i = LinearMap.proj i := fun i ↦ by simp [LE, hnot1]
        refine pow_le_one₀ (prod_div_iSup_nonneg u.val u.val (LE u.val) xE) ?_
        simp_rw [hproj]
        have _ : u.val.LiesOver u.val := ⟨rfl⟩
        exact prod_proj_div_iSup_le_one (v := u.val) (w := u.val) xE
      have hsplit :
          ∏ u : InfinitePlace E, (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) ^ u.mult =
          (∏ u ∈ SinfE, (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) ^ u.mult) *
          (∏ u ∈ SinfEᶜ, (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) ^ u.mult) :=
        (Finset.prod_mul_prod_compl SinfE _).symm
      rw [hsplit]
      refine (mul_le_of_le_one_right
        (Finset.prod_nonneg fun u _ ↦ pow_nonneg (prod_div_iSup_nonneg u.val u.val (LE u.val) xE) _)
        hcompl_le).trans_eq ?_
      have hlocal (u : InfinitePlace E) (hu : u ∈ SinfE) :
          (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) =
          ∏ i : Fin n,
            wM (u.comap (algebraMap K E)).val
              (LM (u.comap (algebraMap K E)).val i fun j ↦ algebraMap K M (x j)) /
              ⨆ j, (u.comap (algebraMap K E)) (x j) := by
        have hv : u.comap (algebraMap K E) ∈ Sinf := (Finset.mem_filter.mp hu).2
        have hex : ∃ u' : InfinitePlace E, u'.val = u.val ∧ u'.comap (algebraMap K E) ∈ Sinf :=
          ⟨u, rfl, hv⟩
        have hu_eq : hex.choose = u := Subtype.ext hex.choose_spec.1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 1
        · set σ := (hex_gal_inf hex.choose hex.choose_spec.2).choose
          have hσ : σ • uInf ⟨hex.choose.comap (algebraMap K E), hex.choose_spec.2⟩ = hex.choose :=
            (hex_gal_inf hex.choose hex.choose_spec.2).choose_spec
          have hLE_eq : LE u.val i =
              conjForm σ.symm
                (mapForm (algebraMap M E) (LM (hex.choose.comap (algebraMap K E)).val i)) := by
            simp only [LE, hex, ↓reduceDIte]; rfl
          rw [hLE_eq]
          have hσ_val : ∀ z : E, hex.choose z =
              uInf ⟨hex.choose.comap (algebraMap K E), hex.choose_spec.2⟩ (σ⁻¹ z) := fun z ↦ by
            conv_lhs => rw [← hσ]
            exact InfinitePlace.smul_apply _ _ _
          have hu_val : ∀ z : E, u.val z = hex.choose z := fun z ↦ congrArg (fun p ↦ p z) hu_eq.symm
          rw [hu_val, hσ_val]
          change uInf ⟨hex.choose.comap (algebraMap K E), hex.choose_spec.2⟩
            (σ⁻¹ (conjForm σ.symm
              (mapForm (algebraMap M E) (LM (hex.choose.comap (algebraMap K E)).val i))
              (fun j ↦ algebraMap K E (x j)))) = _
          rw [conjForm_apply_algebraMap, AlgEquiv.symm_symm, AlgEquiv.aut_inv,
            AlgEquiv.symm_apply_apply]
          have hmap : mapForm (algebraMap M E) (LM (hex.choose.comap (algebraMap K E)).val i)
              (fun j ↦ algebraMap K E (x j)) =
              algebraMap M E (LM (hex.choose.comap (algebraMap K E)).val i
                (fun j ↦ algebraMap K M (x j))) := by
            have hxM : (fun j ↦ algebraMap K E (x j)) =
                fun j ↦ algebraMap M E (algebraMap K M (x j)) := by
              ext j; exact IsScalarTower.algebraMap_apply K M E (x j)
            rw [hxM, mapForm_apply_comp]
          rw [hmap, huInf_val ⟨hex.choose.comap (algebraMap K E), hex.choose_spec.2⟩]
          dsimp only
          rw [hu_eq]
      rw [← Finset.prod_pow, ← Finset.prod_fiberwise_of_maps_to
        (g := fun u : InfinitePlace E ↦ u.comap (algebraMap K E))
        (fun u hu ↦ (Finset.mem_filter.mp hu).2)]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      rw [← pow_mul, ← InfinitePlace.sum_mult_eq_mult_mul_finrank E v,
        ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr ?_ fun u hu ↦ ?_
      · ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
          InfinitePlace.mem_placesOver, InfinitePlace.liesOver_iff_comap_eq]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hv, h⟩⟩
      · have hv' : u.comap (algebraMap K E) = v :=
          InfinitePlace.liesOver_iff_comap_eq.mp
            (InfinitePlace.mem_placesOver.mp (Set.mem_toFinset.mp hu))
        have hu_mem : u ∈ SinfE := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv' ▸ hv⟩
        rw [hlocal u hu_mem, hv']
    have hfin_prod :
        ∏ u ∈ SfinE, (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) =
        (∏ v ∈ Sfin,
          ∏ i : Fin n, wM v.val (LM v.val i fun j ↦ algebraMap K M (x j)) / ⨆ j, v (x j)) ^
            Module.finrank K E := by
      have huniq {u : FinitePlace E} {v₁ v₂ : FinitePlace K}
          [u.LiesOver v₁] [u.LiesOver v₂] : v₁ = v₂ := by
        apply DFunLike.coe_injective
        funext y
        have h1 := FinitePlace.apply_algebraMap u v₁ y
        have h2 := FinitePlace.apply_algebraMap u v₂ y
        have hd : 0 < u.localDegree K := u.localDegree_pos
        have heq : v₁ y ^ u.localDegree K = v₂ y ^ u.localDegree K := h1.symm.trans h2
        exact (pow_left_inj₀ (apply_nonneg _ _) (apply_nonneg _ _) hd.ne').mp heq
      have hlocal (u : FinitePlace E) (v : FinitePlace K) (hv : v ∈ Sfin) [u.LiesOver v] :
          (∏ i : Fin n, u.val (LE u.val i xE) / ⨆ j, u (xE j)) =
          (∏ i : Fin n, wM v.val (LM v.val i fun j ↦ algebraMap K M (x j)) / ⨆ j, v (x j)) ^
            u.localDegree K := by
        have huS : u ∈ SfinE := (hmem_SfinE u).mpr ⟨v, hv, inferInstance⟩
        have hnot : ¬ ∃ u' : InfinitePlace E, u'.val = u.val ∧
            u'.comap (algebraMap K E) ∈ Sinf := by
          rintro ⟨u', hu', _⟩
          exact InfinitePlace.not_isNonarchimedean u' (hu' ▸ u.add_le)
        have h' : ∃ u' : FinitePlace E, u'.val = u.val ∧ u' ∈ SfinE := ⟨u, rfl, huS⟩
        have hu_eq : h'.choose = u := Subtype.ext h'.choose_spec.1
        set v0 := (hex_gal_fin h'.choose h'.choose_spec.2).choose
        have hv0 : v0 ∈ Sfin := (hex_gal_fin h'.choose h'.choose_spec.2).choose_spec.choose
        set σ := (hex_gal_fin h'.choose h'.choose_spec.2).choose_spec.choose_spec.choose
        have hspec := (hex_gal_fin h'.choose h'.choose_spec.2).choose_spec.choose_spec.choose_spec
        have _ : u.LiesOver v0 := hu_eq ▸ hspec.1
        have hv0_eq : v0 = v := huniq (u := u)
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hden : ⨆ j, u (xE j) = (⨆ j, v (x j)) ^ u.localDegree K :=
          ciSup_finitePlace_algebraMap (by omega : 0 < n) v u x
        rw [div_pow, hden]
        congr 1
        have hLE_eq : LE u.val i = conjForm σ.symm (mapForm (algebraMap M E) (LM v0.val i)) := by
          simp [LE, h', v0, σ]
        rw [hLE_eq]
        change u (conjForm σ.symm (mapForm (algebraMap M E) (LM v0.val i))
          (fun j ↦ algebraMap K E (x j))) = _
        rw [← FinitePlace.relativeAbsValue_pow_localDegree (K := K) u]
        congr 1
        rw [conjForm_apply_algebraMap, AlgEquiv.symm_symm, ← hu_eq, ← hspec.2,
          AbsoluteValue.smul_apply, ← AlgEquiv.smul_def, inv_smul_smul]
        have hmap : mapForm (algebraMap M E) (LM v0.val i) (fun j ↦ algebraMap K E (x j)) =
            algebraMap M E (LM v0.val i (fun j ↦ algebraMap K M (x j))) := by
          have hxM : (fun j ↦ algebraMap K E (x j)) =
              fun j ↦ algebraMap M E (algebraMap K M (x j)) := by
            ext j; exact IsScalarTower.algebraMap_apply K M E (x j)
          rw [hxM, mapForm_apply_comp]
        rw [hmap]
        have _ := hwFin_M ⟨v0, hv0⟩
        rw [LiesOver.apply_algebraMap (wM v0.val), hv0_eq]
      have hdisj : (Sfin : Set (FinitePlace K)).PairwiseDisjoint
          fun v ↦ (FinitePlace.finite_placesOver (F := E) v).toFinset := by
        intro v₁ _ v₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro u hu1 hu2
        have _ : u.LiesOver v₁ := by simpa [FinitePlace.mem_placesOver] using hu1
        have _ : u.LiesOver v₂ := by simpa [FinitePlace.mem_placesOver] using hu2
        exact hne (huniq (u := u))
      rw [Finset.prod_biUnion hdisj, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hsum_deg : ∑ u ∈ (FinitePlace.finite_placesOver (F := E) v).toFinset,
          u.localDegree K = Module.finrank K E := by
        let _ : Fintype (v.placesOver E) := Fintype.ofFinite _
        have hfin_eq : (FinitePlace.finite_placesOver (F := E) v).toFinset =
            (v.placesOver E).toFinset := by
          ext u; simp only [Set.Finite.mem_toFinset, Set.mem_toFinset]
        rw [hfin_eq]
        exact FinitePlace.sum_localDegree (F := E) v
      rw [← hsum_deg, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have _ : u.LiesOver v := by simpa [FinitePlace.mem_placesOver] using hu
      exact hlocal u v hv
    simp only [approxProd_def, id_eq, Algebra.algebraMap_self, RingHom.id_apply, mul_pow]
    rw [hfin_prod]
    exact mul_le_mul_of_nonneg_right hinf_prod
      (pow_nonneg (Finset.prod_nonneg fun v _ ↦ prod_div_iSup_nonneg v.val (wM v.val)
          (LM v.val) x) _)
  -- Invoke `schmidt_same_field_of_parametric` on `E` and pull back subspaces to `K`.
  obtain ⟨TE, hTE_prop, hTE_cov⟩ :=
    schmidt_same_field_of_parametric hn SfinE LE hLE_inf_li hLE_fin_li hε hparamE
  refine ⟨TE.image (comapSubspace (K := K)), ?_, ?_⟩
  · intro W hW
    obtain ⟨WE, hWE, rfl⟩ := Finset.mem_image.mp hW
    exact comapSubspace_ne_top (hTE_prop WE hWE)
  · intro x hx happrox
    have hxE : (algebraMap K E ∘ x) ≠ 0 := by
      intro h0
      apply hx
      ext j
      exact (algebraMap K E).injective (by simpa using congrFun h0 j)
    have happroxE : approxProd Finset.univ SfinE id LE (algebraMap K E ∘ x) ≤
        Height.mulHeight (algebraMap K E ∘ x) ^ (-(n : ℝ) - ε) := by
      calc approxProd Finset.univ SfinE id LE (algebraMap K E ∘ x)
          ≤ approxProd Sinf Sfin wM LM x ^ Module.finrank K E := happrox_ext x
        _ ≤ (Height.mulHeight x ^ (-(n : ℝ) - ε)) ^ Module.finrank K E :=
            pow_le_pow_left₀ (approxProd_nonneg x) happrox _
        _ = (Height.mulHeight x ^ Module.finrank K E) ^ (-(n : ℝ) - ε) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (Height.mulHeight_pos x).le, mul_comm,
              Real.rpow_mul (Height.mulHeight_pos x).le, Real.rpow_natCast]
        _ = Height.mulHeight (algebraMap K E ∘ x) ^ (-(n : ℝ) - ε) := by
            rw [NumberField.mulHeight_algebraMap]
    obtain ⟨WE, hWE, hxWE⟩ := hTE_cov (algebraMap K E ∘ x) hxE happroxE
    exact ⟨comapSubspace (K := K) WE, Finset.mem_image_of_mem _ hWE, hxWE⟩

/-- Reduction from `NumberField.schmidt_subspace_theorem` on `Fin n` (with arbitrary algebraic
extension `F / K`) to the Parametric Subspace Theorem on finite extensions `E` of `K` living in
the universe of `F`. -/
private theorem schmidt_fin_of_parametric.{uK, uF} {K : Type uK} {F : Type uF}
    [Field K] [NumberField K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F]
    {n : ℕ} (hn : 2 ≤ n)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val)
    (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (L : AbsoluteValue K ℝ → Fin n → Dual F (Fin n → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.val))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.val))
    {ε : ℝ} (hε : 0 < ε)
    (hparam : ∀ (E : Type uF) [Field E] [NumberField E]
      (S₀ : Finset (FinitePlace E))
      (L₀ : AbsoluteValue E ℝ → Fin n → Dual E (Fin n → E)),
      (∀ v : InfinitePlace E, LinearIndependent E (L₀ v.val)) →
      (∀ v ∈ S₀, LinearIndependent E (L₀ v.val)) →
      ∀ (c : AbsoluteValue E ℝ → Fin n → ℝ),
      TauCeti.NumberField.approxWeight S₀ c < 0 →
      ∃ (Q₁ : ℝ) (T : Finset (Submodule E (Fin n → E))),
        (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ Q : ℝ, Q₁ ≤ Q → ∃ W ∈ T, TauCeti.NumberField.approxSpan S₀ L₀ c Q ≤ W) :
    ∃ T : Finset (Submodule K (Fin n → K)),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ Height.mulHeight x ^ (-(n : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  -- Step 1: Adjoin all matrix entries of `L v.1` (`v ∈ Sinf ∪ Sfin`) to `K` inside `F`.
  let coeffInf : Finset F :=
    (Sinf.product (Finset.univ.product Finset.univ)).image
      fun p : InfinitePlace K × Fin n × Fin n ↦ L p.1.val p.2.1 (Pi.single p.2.2 1)
  let coeffFin : Finset F :=
    (Sfin.product (Finset.univ.product Finset.univ)).image
      fun p : FinitePlace K × Fin n × Fin n ↦ L p.1.val p.2.1 (Pi.single p.2.2 1)
  let coeffs : Finset F := coeffInf ∪ coeffFin
  let M : IntermediateField K F := IntermediateField.adjoin K (coeffs : Set F)
  have _ : Algebra.IsIntegral K F := Algebra.IsAlgebraic.isIntegral
  have _ : FiniteDimensional K M :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have _ : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have _ : FiniteDimensional ℚ M := Module.Finite.trans K M
  let _ : NumberField M := ⟨⟩
  -- Restrict `w` and `L` to `M`.
  let wM : AbsoluteValue K ℝ → AbsoluteValue M ℝ := fun v ↦
    (w v).comp (f := M.val.toRingHom) M.val.injective
  have hwM_inf : ∀ v ∈ Sinf, (wM v.val).LiesOver v.val := fun v hv ↦ by
    have _ := hwInf v hv
    refine ⟨AbsoluteValue.ext fun x ↦ ?_⟩
    change w v.val (M.val (algebraMap K M x)) = v.val x
    rw [M.val.commutes, LiesOver.apply_algebraMap v.val]
  have hwM_fin : ∀ v ∈ Sfin, (wM v.val).LiesOver v.val := fun v hv ↦ by
    have _ := hwFin v hv
    refine ⟨AbsoluteValue.ext fun x ↦ ?_⟩
    change w v.val (M.val (algebraMap K M x)) = v.val x
    rw [M.val.commutes, LiesOver.apply_algebraMap v.val]
  have hmemM_inf {v : InfinitePlace K} (hv : v ∈ Sinf) (i j : Fin n) :
      L v.val i (Pi.single j 1) ∈ M :=
    IntermediateField.subset_adjoin K (coeffs : Set F)
      (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(v, i, j), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩)))
  have hmemM_fin {v : FinitePlace K} (hv : v ∈ Sfin) (i j : Fin n) :
      L v.val i (Pi.single j 1) ∈ M :=
    IntermediateField.subset_adjoin K (coeffs : Set F)
      (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(v, i, j), Finset.mem_product.mpr ⟨hv, Finset.mem_univ _⟩, rfl⟩)))
  let restrictForm (l : Dual F (Fin n → F)) (hl : ∀ j, l (Pi.single j 1) ∈ M) :
      Dual M (Fin n → M) :=
    { toFun := fun z ↦ ∑ j, ⟨l (Pi.single j 1), hl j⟩ * z j
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun a x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring }
  have hrestrict_val (l : Dual F (Fin n → F)) (hl : ∀ j, l (Pi.single j 1) ∈ M) (x : Fin n → K) :
      M.val (restrictForm l hl (fun j ↦ algebraMap K M (x j))) =
        l (fun j ↦ algebraMap K F (x j)) := by
    have hx : (fun j ↦ algebraMap K F (x j)) = ∑ j, algebraMap K F (x j) • Pi.single j (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply, Algebra.smul_def]
    conv_rhs => rw [hx, map_sum]
    simp only [restrictForm, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_mul, map_smul,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change l (Pi.single j 1) * M.val (algebraMap K M (x j)) = _
    rw [M.val.commutes, mul_comm]
  have hrestrict_linInd (l : Fin n → Dual F (Fin n → F)) (hl : ∀ i j, l i (Pi.single j 1) ∈ M)
      (hli : LinearIndependent F l) :
      LinearIndependent M (fun i ↦ restrictForm (l i) (hl i)) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc i
    have hcF : ∑ k, (c k : F) • l k = 0 := by
      refine LinearMap.ext fun z ↦ ?_
      rw [LinearMap.zero_apply]
      have hz : z = ∑ j, z j • Pi.single j (1 : F) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      rw [hz, LinearMap.sum_apply]
      simp only [LinearMap.smul_apply, smul_eq_mul, map_sum, map_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj := LinearMap.congr_fun hc (Pi.single j 1)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
        restrictForm, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hj
      have hjF : (∑ k, (c k : F) * l k (Pi.single j 1)) = 0 := by
        have := congrArg M.val hj
        simpa [map_sum, map_mul] using this
      calc _ = z j * ∑ k : Fin n, (c k : F) * l k (Pi.single j 1) := by
              rw [Finset.mul_sum]
        _ = 0 := by rw [hjF, mul_zero]
    exact Subtype.ext (hli (fun k ↦ (c k : F)) hcF i)
  let LM : AbsoluteValue K ℝ → Fin n → Dual M (Fin n → M) := fun abv i ↦
    if h : ∃ v ∈ Sinf, v.val = abv then
      restrictForm (L abv i) (fun j ↦ h.choose_spec.2 ▸ hmemM_inf h.choose_spec.1 i j)
    else if h' : ∃ v ∈ Sfin, v.val = abv then
      restrictForm (L abv i) (fun j ↦ h'.choose_spec.2 ▸ hmemM_fin h'.choose_spec.1 i j)
    else LinearMap.proj i
  have hLM_inf_w {v : InfinitePlace K} (hv : v ∈ Sinf) (i : Fin n) (x : Fin n → K) :
      wM v.val (LM v.val i (fun j ↦ algebraMap K M (x j))) =
        w v.val (L v.val i (fun j ↦ algebraMap K F (x j))) := by
    have h : ∃ v' ∈ Sinf, v'.val = v.val := ⟨v, hv, rfl⟩
    change w v.val (M.val (LM v.val i (fun j ↦ algebraMap K M (x j)))) = _
    simp only [LM, h, ↓reduceDIte]
    rw [hrestrict_val]
  have hLM_fin_w {v : FinitePlace K} (hv : v ∈ Sfin) (i : Fin n) (x : Fin n → K) :
      wM v.val (LM v.val i (fun j ↦ algebraMap K M (x j))) =
        w v.val (L v.val i (fun j ↦ algebraMap K F (x j))) := by
    have hnot : ¬ ∃ v' ∈ Sinf, v'.val = v.val := by
      rintro ⟨v', _, hv'⟩
      exact InfinitePlace.not_isNonarchimedean v' (hv' ▸ v.add_le)
    have h' : ∃ v' ∈ Sfin, v'.val = v.val := ⟨v, hv, rfl⟩
    change w v.val (M.val (LM v.val i (fun j ↦ algebraMap K M (x j)))) = _
    simp only [LM, hnot, ↓reduceDIte, h']
    rw [hrestrict_val]
  have hLM_inf_li {v : InfinitePlace K} (hv : v ∈ Sinf) : LinearIndependent M (LM v.val) := by
    have h : ∃ v' ∈ Sinf, v'.val = v.val := ⟨v, hv, rfl⟩
    have heq : LM v.val = fun i ↦
        restrictForm (L v.val i) (fun j ↦ h.choose_spec.2 ▸ hmemM_inf h.choose_spec.1 i j) := by
      ext i z; simp [LM, h]
    rw [heq]
    exact hrestrict_linInd _ _ (hLInf v hv)
  have hLM_fin_li {v : FinitePlace K} (hv : v ∈ Sfin) : LinearIndependent M (LM v.val) := by
    have hnot : ¬ ∃ v' ∈ Sinf, v'.val = v.val := by
      rintro ⟨v', _, hv'⟩
      exact InfinitePlace.not_isNonarchimedean v' (hv' ▸ v.add_le)
    have h' : ∃ v' ∈ Sfin, v'.val = v.val := ⟨v, hv, rfl⟩
    have heq : LM v.val = fun i ↦
        restrictForm (L v.val i) (fun j ↦ h'.choose_spec.2 ▸ hmemM_fin h'.choose_spec.1 i j) := by
      ext i z; simp [LM, h']
    rw [heq]
    exact hrestrict_linInd _ _ (hLFin v hv)
  -- Step 2: Construct finite Galois closure `E` of `M / K` inside `AlgebraicClosure M`.
  let E : IntermediateField K (AlgebraicClosure M) :=
    IntermediateField.normalClosure K M (AlgebraicClosure M)
  have _ : Normal K E := normalClosure.normal K M (AlgebraicClosure M)
  have _ : FiniteDimensional K E := normalClosure.is_finiteDimensional K M (AlgebraicClosure M)
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have _ : FiniteDimensional ℚ E := Module.Finite.trans K E
  let _ : NumberField E := ⟨⟩
  have _ : IsGalois K E := IsGalois.mk
  -- Embed `M →ₐ[K] E`.
  let ιME : M →ₐ[K] E :=
    (IsScalarTower.toAlgHom K M (AlgebraicClosure M)).codRestrict E.toSubalgebra fun x ↦
      (IsScalarTower.toAlgHom K M (AlgebraicClosure M)).fieldRange_le_normalClosure ⟨x, rfl⟩
  let _ : Algebra M E := ιME.toRingHom.toAlgebra
  have _ : IsScalarTower K M E := IsScalarTower.of_algebraMap_eq fun x ↦ (ιME.commutes x).symm
  have happrox_eq (x : Fin n → K) : approxProd Sinf Sfin wM LM x = approxProd Sinf Sfin w L x := by
    simp only [approxProd_def]
    congr 1
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hLM_inf_w hv i x]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hLM_fin_w hv i x]
  obtain ⟨T, hT_prop, hT_cov⟩ := schmidt_fin_of_galois (E := E) hn Sinf Sfin wM hwM_inf hwM_fin LM
    (fun _ hv ↦ hLM_inf_li hv) (fun _ hv ↦ hLM_fin_li hv) hε (hparam E)
  exact ⟨T, hT_prop, fun x hx hle ↦ hT_cov x hx ((happrox_eq x).trans_le hle)⟩

/-- **Main Reduction Theorem**: The Parametric Subspace Theorem on `Fin n` (`2 ≤ n`) over number
fields implies the full general `NumberField.schmidt_subspace_theorem`. -/
theorem schmidt_subspace_of_parametric.{uK, uF, uι} {K : Type uK} {F : Type uF} {ι : Type uι}
    [Field K] [NumberField K]
    [Field F] [Algebra K F] [Algebra.IsAlgebraic K F] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι)
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.val).LiesOver v.val)
    (hwFin : ∀ v ∈ Sfin, (w v.val).LiesOver v.val)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v ∈ Sinf, LinearIndependent F (L v.val))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent F (L v.val))
    {ε : ℝ} (hε : 0 < ε)
    (hparam : ∀ (E : Type uF) [Field E] [NumberField E]
      (S₀ : Finset (FinitePlace E))
      (L₀ : AbsoluteValue E ℝ → Fin (Fintype.card ι) → Dual E (Fin (Fintype.card ι) → E)),
      (∀ v : InfinitePlace E, LinearIndependent E (L₀ v.val)) →
      (∀ v ∈ S₀, LinearIndependent E (L₀ v.val)) →
      ∀ (c : AbsoluteValue E ℝ → Fin (Fintype.card ι) → ℝ),
      TauCeti.NumberField.approxWeight S₀ c < 0 →
      ∃ (Q₁ : ℝ) (T : Finset (Submodule E (Fin (Fintype.card ι) → E))),
        (∀ W ∈ T, W ≠ ⊤) ∧
        ∀ Q : ℝ, Q₁ ≤ Q → ∃ W ∈ T, TauCeti.NumberField.approxSpan S₀ L₀ c Q ≤ W) :
    ∃ T : Finset (Submodule K (ι → K)),
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ Height.mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  classical
  set n := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let eLinK : (ι → K) ≃ₗ[K] (Fin n → K) := LinearEquiv.funCongrLeft K K e.symm
  let eLinF : (ι → F) ≃ₗ[F] (Fin n → F) := LinearEquiv.funCongrLeft F F e.symm
  let L' : AbsoluteValue K ℝ → Fin n → Dual F (Fin n → F) := fun abv i ↦
    (L abv (e.symm i)).comp eLinF.symm.toLinearMap
  have hL'_li (abv : AbsoluteValue K ℝ) (hli : LinearIndependent F (L abv)) :
      LinearIndependent F (L' abv) := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc i
    have hc' : ∑ j : ι, c (e j) • L abv j = 0 := by
      refine LinearMap.ext fun z ↦ ?_
      have h := LinearMap.congr_fun hc (eLinF z)
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply,
        L', LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply] at h ⊢
      rw [← Equiv.sum_comp e (fun j : Fin n ↦ c j * L abv (e.symm j) z)] at h
      simpa using h
    simpa using hli (fun j ↦ c (e j)) hc' (e.symm i)
  obtain ⟨T', hT'_prop, hT'_cov⟩ := schmidt_fin_of_parametric (n := n) hι Sinf Sfin w hwInf hwFin
    L' (fun v hv ↦ hL'_li v.val (hLInf v hv)) (fun v hv ↦ hL'_li v.val (hLFin v hv)) hε hparam
  refine ⟨T'.image (Submodule.comap eLinK.toLinearMap), ?_, ?_⟩
  · intro W hW
    obtain ⟨W', hW', rfl⟩ := Finset.mem_image.mp hW
    intro htop
    apply hT'_prop W' hW'
    rw [eq_top_iff]
    intro y _
    have hmem : eLinK.symm y ∈ W'.comap eLinK.toLinearMap := by rw [htop]; trivial
    simpa using hmem
  · intro x hx happrox
    have hx' : eLinK x ≠ 0 := fun h0 ↦ hx (eLinK.injective (by simpa using h0))
    have hH : Height.mulHeight (eLinK x) = Height.mulHeight x :=
      Height.mulHeight_comp_equiv e.symm x
    have hprod_eq : approxProd Sinf Sfin w L' (eLinK x) = approxProd Sinf Sfin w L x := by
      have hloc (v : AbsoluteValue K ℝ) :
          (∏ i : Fin n, w v (L' v i fun j ↦ algebraMap K F (eLinK x j)) / ⨆ j, v (eLinK x j)) =
          (∏ i : ι, w v (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) := by
        have hsup : (⨆ j : Fin n, v (eLinK x j)) = ⨆ j : ι, v (x j) :=
          e.symm.iSup_congr fun j ↦ rfl
        rw [← Equiv.prod_comp e.symm (fun i : ι ↦
          w v (L v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j))]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hsup]
        congr 2
        have harg : eLinF.symm (fun j ↦ algebraMap K F (eLinK x j)) =
            fun j ↦ algebraMap K F (x j) := by
          ext j; simp [eLinK, eLinF]
        simp [L', harg]
      simp only [approxProd_def, InfinitePlace.coe_apply, FinitePlace.coe_apply]
      congr 1
      · exact Finset.prod_congr rfl fun v _ ↦ congrArg (· ^ v.mult) (hloc v.val)
      · exact Finset.prod_congr rfl fun v _ ↦ hloc v.val
    obtain ⟨W', hW', hxW'⟩ := hT'_cov (eLinK x) hx' (by rwa [hprod_eq, hH])
    exact ⟨W'.comap eLinK.toLinearMap, Finset.mem_image_of_mem _ hW', hxW'⟩

end GeneralReduction

end NumberField.SchmidtReduction

