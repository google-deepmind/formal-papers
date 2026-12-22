/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.RetractRational.RegularMap

/-!
# Zero-Section Polynomial Scaling and Gluing Along Irreducible Varieties

This module develops the zero-section polynomial scaling and gluing principle on product coordinate
spaces `Y × ℝ^n` (modeled canonically via `MvPolynomial.zariskiProd Y Set.univ` and
`MvPolynomial.zeroSection Y n` inside `σ ⊕ Fin n → ℝ`) under standard Lean axioms:

1. **Zero section of a product space** (`MvPolynomial.zeroSection`,
   `MvPolynomial.zeroSectionHomeomorph`, `MvPolynomial.IsAlgebraicSet.zeroSection`,
   `MvPolynomial.isZariskiClosedIn_zeroSection`): coordinate-space model of `Y × {0}` inside
   `σ ⊕ Fin n → K`, subspace homeomorphism to `Y`, algebraic-set and relative Zariski-closedness
   properties, regular projections/inclusions, and `[Nontrivial]` separation witnesses.
2. **Polynomial scaling and gluing along a zero section**:
   - Scalar zero-section scaling
     (`MvPolynomial.exists_regular_extension_zeroSection_scaled_function`).
   - Vector-valued germ corollary (`MvPolynomial.exists_regular_extension_zeroSection_scaled_map`).
   - Sharpness counterexample
     (`MvPolynomial.not_exists_zeroSection_scaled_extension_inv_one_sub_add`) via
     `F(y, v) = (1 - y + v)⁻¹` on `ℝ × ℝ` near `(0, 0)`.

## Main declarations

- `MvPolynomial.zeroSection`, `MvPolynomial.zeroSectionHomeomorph`,
  `MvPolynomial.IsAlgebraicSet.zeroSection`, `MvPolynomial.isZariskiClosedIn_zeroSection`
- `MvPolynomial.exists_regular_extension_zeroSection_scaled_function`
- `MvPolynomial.exists_regular_extension_zeroSection_scaled_map`
- `MvPolynomial.not_exists_zeroSection_scaled_extension_inv_one_sub_add`

## References

* Juliusz Banecki, *Homotopy properties of regular mappings into real retract rational
  varieties*, arXiv:2505.11203 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set Topology

namespace MvPolynomial

/-! ### 1. Zero section of a product coordinate space -/

section ZeroSection

/-- The zero section `Y × {0}` inside `σ ⊕ Fin n → K`, modeled via `MvPolynomial.zariskiProd`. -/
def zeroSection {K σ : Type*} [Zero K] (Y : Set (σ → K)) (n : ℕ) : Set (σ ⊕ Fin n → K) :=
  zariskiProd Y {(0 : Fin n → K)}

/-- Explicit `zariskiProd` formula for `MvPolynomial.zeroSection`. -/
theorem zeroSection_def {K σ : Type*} [Zero K] (Y : Set (σ → K)) (n : ℕ) :
    zeroSection Y n = zariskiProd Y {(0 : Fin n → K)} := rfl

/-- Membership characterization for `MvPolynomial.zeroSection`. -/
@[simp, grind =]
theorem mem_zeroSection_iff {K σ : Type*} [Zero K] {Y : Set (σ → K)} {n : ℕ}
    {z : σ ⊕ Fin n → K} :
    z ∈ zeroSection Y n ↔ (z ∘ Sum.inl) ∈ Y ∧ (z ∘ Sum.inr) = 0 := by
  rw [zeroSection_def, mem_zariskiProd_iff, mem_singleton_iff]

/-- Membership characterization for `Sum.elim y v` in `MvPolynomial.zeroSection`. -/
@[grind =]
theorem sumElim_mem_zeroSection_iff {K σ : Type*} [Zero K] {Y : Set (σ → K)} {n : ℕ}
    {y : σ → K} {v : Fin n → K} :
    Sum.elim y v ∈ zeroSection Y n ↔ y ∈ Y ∧ v = 0 := by
  rw [zeroSection_def, sumElim_mem_zariskiProd_iff, mem_singleton_iff]

/-- Membership characterization for `Sum.elim y 0` in `MvPolynomial.zeroSection`. -/
@[grind =]
theorem sumElim_zero_mem_zeroSection_iff {K σ : Type*} [Zero K] {Y : Set (σ → K)} {n : ℕ}
    {y : σ → K} :
    Sum.elim y (0 : Fin n → K) ∈ zeroSection Y n ↔ y ∈ Y := by
  simp

/-- The zero section over the empty set is empty. -/
@[simp]
theorem zeroSection_empty {K σ : Type*} [Zero K] (n : ℕ) :
    zeroSection (∅ : Set (σ → K)) n = ∅ := by
  rw [zeroSection_def, zariskiProd_empty_left]

/-- Nonemptiness characterization for `MvPolynomial.zeroSection`. -/
@[simp]
theorem zeroSection_nonempty_iff {K σ : Type*} [Zero K] {Y : Set (σ → K)} {n : ℕ} :
    (zeroSection Y n).Nonempty ↔ Y.Nonempty := by
  rw [zeroSection_def, zariskiProd_nonempty_iff]
  simp

/-- Every zero section `zeroSection Y n` is contained in `zariskiProd Y univ`. -/
theorem zeroSection_subset_zariskiProd_univ {K σ : Type*} [Zero K] (Y : Set (σ → K)) (n : ℕ) :
    zeroSection Y n ⊆ zariskiProd Y (univ : Set (Fin n → K)) :=
  fun _ hz ↦ mem_zariskiProd_iff.mpr ⟨(mem_zeroSection_iff.mp hz).1, mem_univ _⟩

/-- For any algebraic set `Y ⊆ σ → K` over `k`, `zeroSection Y n` is an algebraic set over `k`. -/
theorem IsAlgebraicSet.zeroSection {k K σ : Type*} [Field k] [Field K] [Algebra k K]
    {Y : Set (σ → K)} (hY : IsAlgebraicSet k Y) (n : ℕ) :
    IsAlgebraicSet k (MvPolynomial.zeroSection Y n) := by
  have h0 : IsAlgebraicSet k ({(0 : Fin n → K)} : Set (Fin n → K)) := by
    refine isAlgebraicSet_iff_exists_set.mpr ⟨range (X : Fin n → MvPolynomial (Fin n) k), ?_⟩
    ext v; simp [funext_iff]
  rw [zeroSection_def]
  exact hY.zariskiProd h0

/-- For any subset `Y ⊆ σ → K`, `zeroSection Y n` is Zariski-closed in `zariskiProd Y univ`. -/
theorem isZariskiClosedIn_zeroSection {K σ : Type*} [Field K] (Y : Set (σ → K)) (n : ℕ) :
    IsZariskiClosedIn (zeroSection Y n) (zariskiProd Y (univ : Set (Fin n → K))) := by
  refine isZariskiClosedIn_iff_exists_isAlgebraicSet.mpr
    ⟨zeroSection (univ : Set (σ → K)) n, isAlgebraicSet_univ.zeroSection n, ?_⟩
  ext z; simp

/-- Canonical subspace homeomorphism between `zeroSection Y n` and `Y`. -/
def zeroSectionHomeomorph {K σ : Type*} [Zero K] [TopologicalSpace K]
    (Y : Set (σ → K)) (n : ℕ) : zeroSection Y n ≃ₜ Y where
  toFun z := ⟨z.val ∘ Sum.inl, (mem_zeroSection_iff.mp z.property).1⟩
  invFun y := ⟨Sum.elim y.val 0, sumElim_zero_mem_zeroSection_iff.mpr y.property⟩
  left_inv z := Subtype.ext <| funext fun i ↦ by
    cases i with
    | inl _ => rfl
    | inr b => exact (congrFun (mem_zeroSection_iff.mp z.property).2 b).symm
  right_inv _ := Subtype.ext rfl
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i ↦ ?_) _
    exact (continuous_apply (Sum.inl i : σ ⊕ Fin n)).comp continuous_subtypeVal
  continuous_invFun := by
    refine (continuous_pi fun i ↦ ?_).subtype_mk _
    cases i with
    | inl a => exact (continuous_apply a).comp continuous_subtypeVal
    | inr _ => exact continuous_const

@[simp]
theorem zeroSectionHomeomorph_apply {K σ : Type*} [Zero K] [TopologicalSpace K]
    (Y : Set (σ → K)) (n : ℕ) (z : zeroSection Y n) :
    zeroSectionHomeomorph Y n z = ⟨z.val ∘ Sum.inl, (mem_zeroSection_iff.mp z.property).1⟩ := rfl

@[simp]
theorem zeroSectionHomeomorph_symm_apply {K σ : Type*} [Zero K] [TopologicalSpace K]
    (Y : Set (σ → K)) (n : ℕ) (y : Y) :
    (zeroSectionHomeomorph Y n).symm y =
      ⟨Sum.elim y.val 0, sumElim_zero_mem_zeroSection_iff.mpr y.property⟩ := rfl

/-- The projection `zeroSection Y n → Y` onto the base coordinates is a regular map. -/
theorem IsRegularMap.fst_zeroSection {K σ : Type*} [Field K] (Y : Set (σ → K)) (n : ℕ) :
    IsRegularMap (fun z : zeroSection Y n ↦
      (⟨z.val ∘ Sum.inl, (mem_zeroSection_iff.mp z.property).1⟩ : Y)) :=
  fun j ↦ IsRegularFunction.coord (Sum.inl j)

/-- The zero-section embedding `Y → zeroSection Y n`, `y ↦ (y, 0)`, is a regular map. -/
theorem IsRegularMap.inl_zeroSection {K σ : Type*} [Field K] (Y : Set (σ → K)) (n : ℕ) :
    IsRegularMap (fun y : Y ↦
      (⟨Sum.elim y.val 0, sumElim_zero_mem_zeroSection_iff.mpr y.property⟩ : zeroSection Y n)) := by
  refine isRegularMap_iff.mpr fun idx ↦ ?_
  cases idx with
  | inl i => exact IsRegularFunction.coord i
  | inr _ => exact IsRegularFunction.const 0

/-- Positive `[Nontrivial]` witness for `zeroSection`: `0` lies in `zeroSection univ 1` over `ℝ`. -/
theorem zero_mem_zeroSection_univ_one :
    (0 : Fin 1 ⊕ Fin 1 → ℝ) ∈ zeroSection (univ : Set (Fin 1 → ℝ)) 1 := by
  simp

/-- Negative `[Nontrivial]` witness for `zeroSection`: `Sum.elim 0 1` does not lie in
`zeroSection univ 1` over `ℝ`. -/
theorem sumElim_zero_one_notMem_zeroSection_univ_one :
    Sum.elim (0 : Fin 1 → ℝ) (1 : Fin 1 → ℝ) ∉ zeroSection (univ : Set (Fin 1 → ℝ)) 1 := by
  rw [sumElim_mem_zeroSection_iff]
  rintro ⟨_, h01⟩
  exact one_ne_zero (congrFun h01 0)

end ZeroSection

/-! ### 2. Polynomial scaling and gluing along a zero section -/

section PolynomialScaling

private lemma isZariskiIrreducible_zariskiProd_univ {K σ τ : Type*} [Field K] [Infinite K]
    {Y : Set (σ → K)} (hY : IsZariskiIrreducible Y) :
    IsZariskiIrreducible (zariskiProd Y (univ : Set (τ → K))) := by
  rw [isZariskiIrreducible_def] at hY ⊢
  refine ⟨zariskiProd_nonempty_iff.mpr ⟨hY.1, ⟨0, mem_univ 0⟩⟩, fun W₁ W₂ hW₁ hW₂ hcov ↦ ?_⟩
  have hslice : ∀ y ∈ Y,
      (∀ v : τ → K, Sum.elim y v ∈ W₁) ∨ (∀ v : τ → K, Sum.elim y v ∈ W₂) := by
    intro y hy
    let qy : σ ⊕ τ → MvPolynomial τ K := Sum.elim (fun s ↦ C (y s)) X
    have hq_eq : (fun (v : τ → K) j ↦ eval v (qy j)) = Sum.elim y := by
      ext v (s | t) <;> simp [qy]
    have h₁ : IsAlgebraicSet K ((Sum.elim y) ⁻¹' W₁) := hq_eq ▸ hW₁.preimage_eval qy
    have h₂ : IsAlgebraicSet K ((Sum.elim y) ⁻¹' W₂) := hq_eq ▸ hW₂.preimage_eval qy
    have huniv := (isZariskiIrreducible_def (univ : Set (τ → K))).mp isZariskiIrreducible_univ
    have hsub : (univ : Set (τ → K)) ⊆ (Sum.elim y) ⁻¹' W₁ ∪ (Sum.elim y) ⁻¹' W₂ :=
      fun v _ ↦ hcov (sumElim_mem_zariskiProd_iff.mpr ⟨hy, mem_univ v⟩)
    exact (huniv.2 _ _ h₁ h₂ hsub).imp (fun h v ↦ h (mem_univ v)) (fun h v ↦ h (mem_univ v))
  have halg_inter : ∀ {W : Set (σ ⊕ τ → K)}, IsAlgebraicSet K W →
      IsAlgebraicSet K {y : σ → K | ∀ v : τ → K, Sum.elim y v ∈ W} := by
    intro W hW
    have heq : {y : σ → K | ∀ v : τ → K, Sum.elim y v ∈ W} =
        ⋂ v : τ → K, (fun y : σ → K ↦ Sum.elim y v) ⁻¹' W := by ext y; simp
    rw [heq]
    refine IsAlgebraicSet.iInter fun v ↦ ?_
    let qv : σ ⊕ τ → MvPolynomial σ K := Sum.elim X (fun t ↦ C (v t))
    have hqv_eq : (fun (y : σ → K) j ↦ eval y (qv j)) = fun y ↦ Sum.elim y v := by
      ext y (s | t) <;> simp [qv]
    exact hqv_eq ▸ hW.preimage_eval qv
  rcases hY.2 _ _ (halg_inter hW₁) (halg_inter hW₂) (fun y hy ↦ hslice y hy) with h₁ | h₂
  · refine Or.inl fun z hz ↦ ?_
    have hsum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext (s | t) <;> rfl
    exact hsum ▸ h₁ (mem_zariskiProd_iff.mp hz).1 (z ∘ Sum.inr)
  · refine Or.inr fun z hz ↦ ?_
    have hsum : Sum.elim (z ∘ Sum.inl) (z ∘ Sum.inr) = z := by ext (s | t) <;> rfl
    exact hsum ▸ h₂ (mem_zariskiProd_iff.mp hz).1 (z ∘ Sum.inr)

private lemma isZariskiOpenIn_setOf_ne_zero {K σ : Type*} [Field K] {U : Set (σ → K)}
    {f : U → K} (hf : IsRegularFunction f) :
    IsZariskiOpenIn {x : σ → K | ∃ hx : x ∈ U, f ⟨x, hx⟩ ≠ 0} U := by
  let F : U → (univ : Set (Fin 1 → K)) := fun x ↦ ⟨fun _ ↦ f x, mem_univ _⟩
  have hF : IsRegularMap F := isRegularMap_iff.mpr fun _ ↦ hf
  have hopen : IsZariskiOpenIn ((univ : Set (Fin 1 → K)) \ {0}) univ :=
    isZariskiOpenIn_iff.mpr ⟨{0}, isAlgebraicSet_singleton 0, rfl⟩
  have hpre := hF.preimage_isZariskiOpenIn hopen
  have heq : Subtype.val '' (F ⁻¹' (Subtype.val ⁻¹' ((univ : Set (Fin 1 → K)) \ {0}))) =
      {x : σ → K | ∃ hx : x ∈ U, f ⟨x, hx⟩ ≠ 0} := by
    ext x
    simp only [mem_image, mem_preimage, Set.mem_sdiff, mem_univ, mem_singleton_iff, true_and,
      mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, hx, hne, rfl⟩ ↦ ⟨hx, fun h0 ↦ hne (funext fun _ ↦ h0)⟩,
      fun ⟨hx, hne⟩ ↦ ⟨x, hx, fun h0 ↦ hne (congrFun h0 0), rfl⟩⟩
  rwa [heq] at hpre

private lemma isRegularMap_scaleZeroSection {K σ : Type*} [Field K] {Y : Set (σ → K)}
    {q : Y → K} (hq : IsRegularFunction q) (n : ℕ) :
    IsRegularMap (fun z : zariskiProd Y (univ : Set (Fin n → K)) ↦
      (⟨Sum.elim (z.val ∘ Sum.inl)
          (q ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩ • (z.val ∘ Sum.inr)),
        sumElim_mem_zariskiProd_iff.mpr ⟨(mem_zariskiProd_iff.mp z.property).1, mem_univ _⟩⟩ :
        zariskiProd Y (univ : Set (Fin n → K)))) := by
  refine isRegularMap_iff.mpr fun idx ↦ ?_
  cases idx with
  | inl i => exact IsRegularFunction.coord (Sum.inl i)
  | inr k =>
    exact (hq.comp_isRegularMap (IsRegularMap.fst_zariskiProd Y univ)).mul
      (IsRegularFunction.coord (Sum.inr k))

private lemma isZariskiOpenIn_preimage_scaleZeroSection {K σ : Type*} [Field K]
    {Y : Set (σ → K)} {q : Y → K} (hq : IsRegularFunction q) {n : ℕ}
    {V : Set (σ ⊕ Fin n → K)} (hV : IsZariskiOpenIn V (zariskiProd Y univ)) :
    IsZariskiOpenIn
      {z : σ ⊕ Fin n → K | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin n → K)),
        Sum.elim (z ∘ Sum.inl) (q ⟨z ∘ Sum.inl, (mem_zariskiProd_iff.mp hz).1⟩ • (z ∘ Sum.inr)) ∈ V}
      (zariskiProd Y univ) := by
  have hpre := (isRegularMap_scaleZeroSection hq n).preimage_isZariskiOpenIn hV
  have heq : Subtype.val '' ((fun z : zariskiProd Y (univ : Set (Fin n → K)) ↦
        (⟨Sum.elim (z.val ∘ Sum.inl)
            (q ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩ • (z.val ∘ Sum.inr)),
          sumElim_mem_zariskiProd_iff.mpr ⟨(mem_zariskiProd_iff.mp z.property).1, mem_univ _⟩⟩ :
          zariskiProd Y (univ : Set (Fin n → K)))) ⁻¹' (Subtype.val ⁻¹' V)) =
      {z : σ ⊕ Fin n → K | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin n → K)),
        Sum.elim (z ∘ Sum.inl)
          (q ⟨z ∘ Sum.inl, (mem_zariskiProd_iff.mp hz).1⟩ • (z ∘ Sum.inr)) ∈ V} := by
    ext z
    simp only [mem_image, mem_preimage, mem_ofPred_eq, Subtype.exists]
    exact ⟨fun ⟨_, hz, hV', rfl⟩ ↦ ⟨hz, hV'⟩, fun ⟨hz, hV'⟩ ↦ ⟨z, hz, hV', rfl⟩⟩
  rwa [heq] at hpre

private noncomputable def zeroSectionSubst (R σ : Type*) [CommSemiring R] (n : ℕ) :
    σ ⊕ Fin n → MvPolynomial (σ ⊕ Fin n) R :=
  Sum.elim (fun i ↦ X (Sum.inl i)) 0

private lemma mvPoly_expand_zeroSection {R σ : Type*} [CommRing R] {n : ℕ}
    (M : MvPolynomial (σ ⊕ Fin n) R) :
    ∃ M_rem : Fin n → MvPolynomial (σ ⊕ Fin n) R,
      M = aeval (zeroSectionSubst R σ n) M + ∑ k : Fin n, X (Sum.inr k) * M_rem k := by
  induction M using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp [zeroSectionSubst]⟩
  | add p q hp hq =>
    obtain ⟨rp, hp_eq⟩ := hp
    obtain ⟨rq, hq_eq⟩ := hq
    refine ⟨fun k ↦ rp k + rq k, ?_⟩
    rw [map_add]
    conv_lhs => rw [hp_eq, hq_eq]
    simp only [mul_add, Finset.sum_add_distrib]
    abel_nf
  | mul_X p idx hp =>
    obtain ⟨rp, hp_eq⟩ := hp
    cases idx with
    | inl i =>
      refine ⟨fun k ↦ rp k * X (Sum.inl i), ?_⟩
      rw [map_mul, aeval_X, show zeroSectionSubst R σ n (Sum.inl i) = X (Sum.inl i) from rfl]
      conv_lhs => rw [hp_eq]
      rw [add_mul, Finset.sum_mul]
      simp only [mul_assoc]
    | inr k₀ =>
      refine ⟨fun k ↦ if k = k₀ then p else 0, ?_⟩
      rw [map_mul, aeval_X]
      dsimp only [zeroSectionSubst, Sum.elim_inr, Pi.zero_apply]
      rw [mul_zero, zero_add]
      simp [mul_comm]

private lemma eval_aeval_zeroSectionSubst {R σ : Type*} [CommRing R] {n : ℕ}
    (M : MvPolynomial (σ ⊕ Fin n) R) (z : σ ⊕ Fin n → R) :
    eval z (aeval (zeroSectionSubst R σ n) M) = eval (Sum.elim (z ∘ Sum.inl) 0) M := by
  induction M using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [hp, hq]
  | mul_X _ idx hp =>
    rw [map_mul, map_mul, hp, aeval_X]
    cases idx <;> simp [zeroSectionSubst]

private lemma isRegularFunction_finset_sum {K σ ι : Type*} [Field K] {U : Set (σ → K)}
    (s : Finset ι) {f : ι → U → K} (hf : ∀ i ∈ s, IsRegularFunction (f i)) :
    IsRegularFunction (fun x : U ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsRegularFunction.const (0 : K)
  | insert a s ha ih =>
    have heq : (fun x : U ↦ ∑ i ∈ insert a s, f i x) = f a + fun x ↦ ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_regular_zeroSection_remainder {σ : Type*} [Finite σ]
    {Y : Set (σ → ℝ)} {n : ℕ} {W : Set (σ ⊕ Fin n → ℝ)}
    (hW : IsZariskiOpenIn W (zariskiProd Y univ)) (hW0 : zeroSection Y n ⊆ W)
    {F : W → ℝ} (hF : IsRegularFunction F) :
    ∃ R_k : Fin n → W → ℝ,
      (∀ k, IsRegularFunction (R_k k)) ∧
      ∀ z : W,
        F z = F ⟨Sum.elim (z.val ∘ Sum.inl) 0,
            hW0 (sumElim_zero_mem_zeroSection_iff.mpr
              (mem_zariskiProd_iff.mp (hW.subset z.property)).1)⟩ +
          ∑ k : Fin n, z.val (Sum.inr k) * R_k k z := by
  obtain ⟨A, D, _, hD_ne, hF_div⟩ := hF.exists_eval_div_isSumSq
  let A₀ : MvPolynomial (σ ⊕ Fin n) ℝ := aeval (zeroSectionSubst ℝ σ n) A
  let D₀ : MvPolynomial (σ ⊕ Fin n) ℝ := aeval (zeroSectionSubst ℝ σ n) D
  obtain ⟨A_rem, hA_exp⟩ := mvPoly_expand_zeroSection A
  obtain ⟨D_rem, hD_exp⟩ := mvPoly_expand_zeroSection D
  have hD₀_ne : ∀ z : W, eval z.val D₀ ≠ 0 := fun z ↦ by
    dsimp only [D₀]
    rw [eval_aeval_zeroSectionSubst]
    exact hD_ne ⟨Sum.elim (z.val ∘ Sum.inl) 0,
      hW0 (sumElim_zero_mem_zeroSection_iff.mpr (mem_zariskiProd_iff.mp (hW.subset z.property)).1)⟩
  have hDD₀_ne : ∀ z : W, eval z.val (D₀ * D) ≠ 0 := fun z ↦ by
    rw [map_mul]
    exact mul_ne_zero (hD₀_ne z) (hD_ne z)
  let R_k : Fin n → W → ℝ := fun k z ↦
    eval z.val (A_rem k * D₀ - A₀ * D_rem k) / eval z.val (D₀ * D)
  refine ⟨R_k, fun _ ↦ IsRegularFunction.div_mvPolynomial hDD₀_ne, fun z ↦ ?_⟩
  let z₀ : W := ⟨Sum.elim (z.val ∘ Sum.inl) 0,
    hW0 (sumElim_zero_mem_zeroSection_iff.mpr (mem_zariskiProd_iff.mp (hW.subset z.property)).1)⟩
  have hF_z₀ : F z₀ = eval z.val A₀ / eval z.val D₀ := by
    rw [hF_div z₀]
    dsimp only [A₀, D₀, z₀]
    rw [eval_aeval_zeroSectionSubst, eval_aeval_zeroSectionSubst]
  rw [hF_div z, hF_z₀]
  have hd0 := hD₀_ne z
  have hd := hD_ne z
  have hnum : eval z.val A * eval z.val D₀ - eval z.val A₀ * eval z.val D =
      ∑ k : Fin n, z.val (Sum.inr k) * eval z.val (A_rem k * D₀ - A₀ * D_rem k) := by
    conv_lhs => rw [hA_exp, hD_exp]
    simp only [A₀, D₀, map_add, map_sum, map_mul, map_sub, eval_X]
    rw [add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, ← sub_sub, add_sub_cancel_left,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hdiff : eval z.val A / eval z.val D - eval z.val A₀ / eval z.val D₀ =
      ∑ k : Fin n, z.val (Sum.inr k) * R_k k z := by
    rw [div_sub_div _ _ hd hd0, mul_comm (eval z.val D) (eval z.val A₀),
      show eval z.val D * eval z.val D₀ = eval z.val (D₀ * D) by rw [map_mul, mul_comm], hnum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun k _ ↦ mul_div_assoc _ _ _
  linarith

/-- **Scalar zero-section polynomial scaling and gluing.** Let `Y ⊆ σ → ℝ` (`[Finite σ]`) be
Zariski-irreducible, let `U ⊆ Y × ℝ^n` be a Zariski-open subset meeting `Y × {0}`, let `f : U → ℝ`
be regular, and let `P, Q : W → ℝ` be regular on a Zariski-open neighborhood `W` of `Y × {0}` in
`Y × ℝ^n` such that `Q * f = P` on a Zariski-open neighborhood `V₀` of `U ∩ (Y × {0})` in `U ∩ W`.
If `f` along `U ∩ (Y × {0})` extends to a regular function `h : Y → ℝ`, then `(y, v) ↦
f(y, Q(y, 0) • v)` extends to a regular function `g_ext : U_ext → ℝ` on a Zariski-open neighborhood
`U_ext` of `Y × {0}` in `Y × ℝ^n` agreeing with `h` along `Y × {0}` and with `f(y, Q(y, 0) • v)`
wherever the scaled point lies in `U`. -/
theorem exists_regular_extension_zeroSection_scaled_function {σ : Type*} [Finite σ]
    {Y : Set (σ → ℝ)} (hY : IsZariskiIrreducible Y) {n : ℕ}
    {U W V₀ : Set (σ ⊕ Fin n → ℝ)}
    (hU : IsZariskiOpenIn U (zariskiProd Y univ))
    (hU0 : (U ∩ zeroSection Y n).Nonempty)
    (hW : IsZariskiOpenIn W (zariskiProd Y univ))
    (hW0 : zeroSection Y n ⊆ W)
    (hV₀ : IsZariskiOpenIn V₀ (U ∩ W))
    (hUV₀ : U ∩ zeroSection Y n ⊆ V₀)
    {f : U → ℝ} (hf : IsRegularFunction f)
    {P Q : W → ℝ} (hP : IsRegularFunction P) (hQ : IsRegularFunction Q)
    (hQfP : ∀ z : V₀,
      Q ⟨z.val, (hV₀.subset z.property).2⟩ * f ⟨z.val, (hV₀.subset z.property).1⟩ =
        P ⟨z.val, (hV₀.subset z.property).2⟩)
    {h : Y → ℝ} (hh : IsRegularFunction h)
    (hf_zero : ∀ (y : Y) (hyU : Sum.elim y.val 0 ∈ U), f ⟨Sum.elim y.val 0, hyU⟩ = h y) :
    ∃ (U_ext : Set (σ ⊕ Fin n → ℝ)) (g_ext : U_ext → ℝ),
      IsZariskiOpenIn U_ext (zariskiProd Y univ) ∧
      zeroSection Y n ⊆ U_ext ∧
      IsRegularFunction g_ext ∧
      (∀ (y : Y) (hy0 : Sum.elim y.val 0 ∈ U_ext), g_ext ⟨Sum.elim y.val 0, hy0⟩ = h y) ∧
      IsZariskiOpenIn
        (U_ext ∩ {z : σ ⊕ Fin n → ℝ | ∃ hy : (z ∘ Sum.inl) ∈ Y,
          Sum.elim (z ∘ Sum.inl)
            (Q ⟨Sum.elim (z ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
              (z ∘ Sum.inr)) ∈ U})
        (zariskiProd Y univ) ∧
      U ∩ zeroSection Y n ⊆
        U_ext ∩ {z : σ ⊕ Fin n → ℝ | ∃ hy : (z ∘ Sum.inl) ∈ Y,
          Sum.elim (z ∘ Sum.inl)
            (Q ⟨Sum.elim (z ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
              (z ∘ Sum.inr)) ∈ U} ∧
      ∀ (z : U_ext) (hy : (z.val ∘ Sum.inl) ∈ Y)
        (hzU : Sum.elim (z.val ∘ Sum.inl)
          (Q ⟨Sum.elim (z.val ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
            (z.val ∘ Sum.inr)) ∈ U),
        g_ext z = f ⟨_, hzU⟩ := by
  have hY_prod_irr : IsZariskiIrreducible (zariskiProd Y (univ : Set (Fin n → ℝ))) :=
    isZariskiIrreducible_zariskiProd_univ hY
  have hV₀_open : IsZariskiOpenIn V₀ (zariskiProd Y univ) := hV₀.trans (hU.inter hW)
  let ιW : Y → W :=
      fun y ↦ ⟨Sum.elim y.val 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr y.property)⟩
  have hιW_reg : IsRegularMap ιW :=
    (IsRegularMap.inl_zeroSection Y n).comp_inclusion hW0
  let q₀ : Y → ℝ := Q ∘ ιW
  have hq₀ : IsRegularFunction q₀ := hQ.comp_isRegularMap hιW_reg
  let p₀ : Y → ℝ := P ∘ ιW
  have hp₀ : IsRegularFunction p₀ := hP.comp_isRegularMap hιW_reg
  have hopen_scaled_inter : ∀ {V : Set (σ ⊕ Fin n → ℝ)},
      IsZariskiOpenIn V (zariskiProd Y univ) →
      IsZariskiOpenIn
        (V ∩ {z : σ ⊕ Fin n → ℝ | ∃ hy : (z ∘ Sum.inl) ∈ Y,
          Sum.elim (z ∘ Sum.inl)
            (Q ⟨Sum.elim (z ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
              (z ∘ Sum.inr)) ∈ U})
        (zariskiProd Y univ) := by
    intro V hV_open
    have heq : V ∩ {z : σ ⊕ Fin n → ℝ | ∃ hy : (z ∘ Sum.inl) ∈ Y,
          Sum.elim (z ∘ Sum.inl)
            (Q ⟨Sum.elim (z ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
              (z ∘ Sum.inr)) ∈ U} =
        V ∩ {z : σ ⊕ Fin n → ℝ | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin n → ℝ)),
          Sum.elim (z ∘ Sum.inl)
            (q₀ ⟨z ∘ Sum.inl, (mem_zariskiProd_iff.mp hz).1⟩ • (z ∘ Sum.inr)) ∈ U} := by
      ext z
      exact ⟨fun ⟨hzV, hy, hzU⟩ ↦ ⟨hzV, hV_open.subset hzV, hzU⟩,
        fun ⟨hzV, hzP, hzU⟩ ↦ ⟨hzV, (mem_zariskiProd_iff.mp hzP).1, hzU⟩⟩
    rw [heq]
    exact hV_open.inter (isZariskiOpenIn_preimage_scaleZeroSection hq₀ hU)
  by_cases hq_all_zero : ∀ y : Y, q₀ y = 0
  · let U_ext : Set (σ ⊕ Fin n → ℝ) := zariskiProd Y univ
    let g_ext : U_ext → ℝ := fun z ↦ h ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩
    have hU_ext : IsZariskiOpenIn U_ext (zariskiProd Y univ) := isZariskiOpenIn_self _
    have hzero_ext : zeroSection Y n ⊆ U_ext := zeroSection_subset_zariskiProd_univ Y n
    have hg_reg : IsRegularFunction g_ext :=
      hh.comp_isRegularMap (IsRegularMap.fst_zariskiProd Y univ)
    refine ⟨U_ext, g_ext, hU_ext, hzero_ext, hg_reg, fun _ _ ↦ rfl,
      hopen_scaled_inter hU_ext, fun z hz ↦ ?_, fun z hy hzU ↦ ?_⟩
    · refine ⟨hzero_ext hz.2, (mem_zeroSection_iff.mp hz.2).1, ?_⟩
      have hz0 : z ∘ Sum.inr = 0 := (mem_zeroSection_iff.mp hz.2).2
      have hsum : Sum.elim (z ∘ Sum.inl) 0 = z := by
        ext (i | k)
        · rfl
        · exact (congrFun hz0 k).symm
      simpa [hz0, hsum] using hz.1
    · have hqz : Q ⟨Sum.elim (z.val ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ =
          0 := hq_all_zero ⟨z.val ∘ Sum.inl, hy⟩
      have hvec : Sum.elim (z.val ∘ Sum.inl)
          (Q ⟨Sum.elim (z.val ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
            (z.val ∘ Sum.inr)) = Sum.elim (z.val ∘ Sum.inl) 0 := by
        rw [hqz, zero_smul]
      have hzU0 : Sum.elim (z.val ∘ Sum.inl) (0 : Fin n → ℝ) ∈ U := hvec ▸ hzU
      have heq_f : f ⟨_, hzU⟩ = f ⟨Sum.elim (z.val ∘ Sum.inl) 0, hzU0⟩ :=
        congrArg f (Subtype.ext hvec)
      rw [heq_f, hf_zero ⟨z.val ∘ Sum.inl, hy⟩ hzU0]
  · push Not at hq_all_zero
    obtain ⟨y₁, hy₁_ne⟩ := hq_all_zero
    obtain ⟨R_k, hR_reg, hQ_rem⟩ := exists_regular_zeroSection_remainder hW hW0 hQ
    obtain ⟨S_k, hS_reg, hP_rem⟩ := exists_regular_zeroSection_remainder hW hW0 hP
    let ιY : Y → zariskiProd Y (univ : Set (Fin n → ℝ)) := fun y ↦
      ⟨Sum.elim y.val 0, (zeroSection_subset_zariskiProd_univ Y n)
        (sumElim_zero_mem_zeroSection_iff.mpr y.property)⟩
    have hιY_reg : IsRegularMap ιY :=
      (IsRegularMap.inl_zeroSection Y n).comp_inclusion (zeroSection_subset_zariskiProd_univ Y n)
    let U₀ : Set (σ → ℝ) := Subtype.val '' (ιY ⁻¹' (Subtype.val ⁻¹' U))
    have hU₀_open : IsZariskiOpenIn U₀ Y := hιY_reg.preimage_isZariskiOpenIn hU
    have ⟨z₀_wit, hz₀U, hz₀Z⟩ := hU0
    have hU₀_ne : U₀.Nonempty := by
      refine ⟨z₀_wit ∘ Sum.inl, ⟨z₀_wit ∘ Sum.inl, (mem_zeroSection_iff.mp hz₀Z).1⟩, ?_, rfl⟩
      have hsum : Sum.elim (z₀_wit ∘ Sum.inl) 0 = z₀_wit := by
        ext (i | k)
        · rfl
        · exact (congrFun (mem_zeroSection_iff.mp hz₀Z).2 k).symm
      simpa [ιY, hsum] using hz₀U
    have hqh_eq_p₀ : q₀ * h = p₀ := by
      refine (hq₀.mul hh).eq_of_eqOn_isZariskiDenseIn hp₀
        (hY.isZariskiDenseIn_of_isZariskiOpenIn hU₀_open hU₀_ne) fun y hy ↦ ?_
      obtain ⟨y', hy'U, hy_eq⟩ := hy
      have hy'_eq : y' = y := Subtype.ext hy_eq
      subst hy'_eq
      have hyU : Sum.elim y'.val (0 : Fin n → ℝ) ∈ U := hy'U
      have hyV₀ : Sum.elim y'.val 0 ∈ V₀ :=
        hUV₀ ⟨hyU, sumElim_zero_mem_zeroSection_iff.mpr y'.property⟩
      have hrel := hQfP ⟨Sum.elim y'.val 0, hyV₀⟩
      rw [hf_zero y' hyU] at hrel
      exact hrel
    let Ψ := fun z : zariskiProd Y (univ : Set (Fin n → ℝ)) ↦
      (⟨Sum.elim (z.val ∘ Sum.inl)
          (q₀ ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property).1⟩ • (z.val ∘ Sum.inr)),
        sumElim_mem_zariskiProd_iff.mpr ⟨(mem_zariskiProd_iff.mp z.property).1, mem_univ _⟩⟩ :
        zariskiProd Y (univ : Set (Fin n → ℝ)))
    let W' : Set (σ ⊕ Fin n → ℝ) :=
      {z : σ ⊕ Fin n → ℝ | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin n → ℝ)),
        (Ψ ⟨z, hz⟩).val ∈ W}
    have hW'_open : IsZariskiOpenIn W' (zariskiProd Y univ) :=
      isZariskiOpenIn_preimage_scaleZeroSection hq₀ hW
    have hzero_W' : zeroSection Y n ⊆ W' := fun z hz ↦ by
      refine ⟨zeroSection_subset_zariskiProd_univ Y n hz, ?_⟩
      have hz0 : z ∘ Sum.inr = 0 := (mem_zeroSection_iff.mp hz).2
      simpa [Ψ, hz0] using hW0 (sumElim_zero_mem_zeroSection_iff.mpr (mem_zeroSection_iff.mp hz).1)
    let ΨW : W' → W := fun z ↦ ⟨(Ψ ⟨z.val, z.property.1⟩).val, z.property.2⟩
    have hΨW_reg : IsRegularMap ΨW :=
      ((isRegularMap_scaleZeroSection hq₀ n).restrict hW'_open.subset).codRestrict fun z ↦
          z.property.2
    let den : W' → ℝ := fun z ↦ 1 + ∑ k : Fin n, z.val (Sum.inr k) * R_k k (ΨW z)
    let num : W' → ℝ := fun z ↦
      h ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp z.property.1).1⟩ +
        ∑ k : Fin n, z.val (Sum.inr k) * S_k k (ΨW z)
    have hden_reg : IsRegularFunction den :=
      (IsRegularFunction.const 1).add <| isRegularFunction_finset_sum Finset.univ fun k _ ↦
        (IsRegularFunction.coord (Sum.inr k)).mul ((hR_reg k).comp_isRegularMap hΨW_reg)
    have hnum_reg : IsRegularFunction num :=
      (hh.comp_isRegularMap
        ((IsRegularMap.fst_zariskiProd Y univ).restrict hW'_open.subset)).add <|
        isRegularFunction_finset_sum Finset.univ fun k _ ↦
          (IsRegularFunction.coord (Sum.inr k)).mul ((hS_reg k).comp_isRegularMap hΨW_reg)
    let U_ext : Set (σ ⊕ Fin n → ℝ) := {z : σ ⊕ Fin n → ℝ | ∃ hz : z ∈ W', den ⟨z, hz⟩ ≠ 0}
    have hU_ext_W' : IsZariskiOpenIn U_ext W' := isZariskiOpenIn_setOf_ne_zero hden_reg
    have hU_ext : IsZariskiOpenIn U_ext (zariskiProd Y univ) := hU_ext_W'.trans hW'_open
    have hzero_ext : zeroSection Y n ⊆ U_ext := fun z hz ↦ by
      refine ⟨hzero_W' hz, ?_⟩
      have hzk : ∀ k : Fin n, z (Sum.inr k) = 0 := congrFun (mem_zeroSection_iff.mp hz).2
      simp [den, hzk]
    let g_ext : U_ext → ℝ :=
      (num ∘ Set.inclusion hU_ext_W'.subset) / (den ∘ Set.inclusion hU_ext_W'.subset)
    have hg_reg : IsRegularFunction g_ext :=
      (hnum_reg.restrict hU_ext_W'.subset).div
          (hden_reg.restrict hU_ext_W'.subset) fun z ↦ z.property.2
    have hg_zero : ∀ (y : Y) (hy0 : Sum.elim y.val 0 ∈ U_ext),
        g_ext ⟨Sum.elim y.val 0, hy0⟩ = h y := by
      intro y hy0
      change num _ / den _ = h y
      simp [num, den]
    let U_dom : Set (σ ⊕ Fin n → ℝ) :=
      U_ext ∩ {z : σ ⊕ Fin n → ℝ | ∃ hy : (z ∘ Sum.inl) ∈ Y,
        Sum.elim (z ∘ Sum.inl)
          (Q ⟨Sum.elim (z ∘ Sum.inl) 0, hW0 (sumElim_zero_mem_zeroSection_iff.mpr hy)⟩ •
            (z ∘ Sum.inr)) ∈ U}
    have hU_dom_open : IsZariskiOpenIn U_dom (zariskiProd Y univ) := hopen_scaled_inter hU_ext
    have hUZ_sub_dom : U ∩ zeroSection Y n ⊆ U_dom := fun z hz ↦ by
      refine ⟨hzero_ext hz.2, (mem_zeroSection_iff.mp hz.2).1, ?_⟩
      have hz0 : z ∘ Sum.inr = 0 := (mem_zeroSection_iff.mp hz.2).2
      have hsum : Sum.elim (z ∘ Sum.inl) 0 = z := by
        ext (i | k)
        · rfl
        · exact (congrFun hz0 k).symm
      simpa [hz0, hsum] using hz.1
    have hU_dom_irr : IsZariskiIrreducible U_dom :=
      hY_prod_irr.isZariskiIrreducible_of_isZariskiOpenIn hU_dom_open (hU0.mono hUZ_sub_dom)
    let U_V₀ : Set (σ ⊕ Fin n → ℝ) :=
      U_dom ∩ {z : σ ⊕ Fin n → ℝ | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin n → ℝ)),
        (Ψ ⟨z, hz⟩).val ∈ V₀}
    have hU_V₀_open : IsZariskiOpenIn U_V₀ (zariskiProd Y univ) :=
      hU_dom_open.inter (isZariskiOpenIn_preimage_scaleZeroSection hq₀ hV₀_open)
    have hU_V₀_ne : U_V₀.Nonempty := by
      refine hU0.mono fun z hz ↦ ⟨hUZ_sub_dom hz, (hzero_ext hz.2).1.1, ?_⟩
      have hz0 : z ∘ Sum.inr = 0 := (mem_zeroSection_iff.mp hz.2).2
      have hsum : Sum.elim (z ∘ Sum.inl) 0 = z := by
        ext (i | k)
        · rfl
        · exact (congrFun hz0 k).symm
      simpa [Ψ, hz0, hsum] using hUV₀ hz
    let Y₁_cyl : Set (σ ⊕ Fin n → ℝ) :=
      {z : σ ⊕ Fin n → ℝ | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin n → ℝ)),
        q₀ ⟨z ∘ Sum.inl, (mem_zariskiProd_iff.mp hz).1⟩ ≠ 0}
    have hY₁_open : IsZariskiOpenIn Y₁_cyl (zariskiProd Y univ) :=
      isZariskiOpenIn_setOf_ne_zero (hq₀.comp_isRegularMap (IsRegularMap.fst_zariskiProd Y univ))
    have hY₁_ne : Y₁_cyl.Nonempty :=
      ⟨Sum.elim y₁.val 0, sumElim_mem_zariskiProd_iff.mpr ⟨y₁.property, mem_univ 0⟩, hy₁_ne⟩
    let U_dense : Set (σ ⊕ Fin n → ℝ) := U_dom ∩ (U_V₀ ∩ Y₁_cyl)
    have hU_dense_in_dom : IsZariskiOpenIn U_dense U_dom :=
      (hU_V₀_open.inter hY₁_open).mono_inter hU_dom_open.subset
    have hU_dense_ne : U_dense.Nonempty := by
      have heq : U_dense = U_V₀ ∩ Y₁_cyl :=
        inter_eq_right.mpr (inter_subset_left.trans inter_subset_left)
      rw [heq]
      exact hY_prod_irr.inter_nonempty hU_V₀_open hY₁_open hU_V₀_ne hY₁_ne
    let g_dom : U_dom → ℝ := g_ext ∘ Set.inclusion inter_subset_left
    let f_dom : U_dom → ℝ := fun z ↦
      f ⟨(Ψ ⟨z.val, hU_dom_open.subset z.property⟩).val, z.property.2.choose_spec⟩
    have hf_dom_reg : IsRegularFunction f_dom :=
      hf.comp_isRegularMap
        (((isRegularMap_scaleZeroSection hq₀ n).restrict hU_dom_open.subset).codRestrict
          fun z ↦ z.property.2.choose_spec)
    have hg_eq_f_dom : g_dom = f_dom := by
      refine (hg_reg.restrict inter_subset_left).eq_of_eqOn_isZariskiDenseIn hf_dom_reg
        (hU_dom_irr.isZariskiDenseIn_of_isZariskiOpenIn hU_dense_in_dom hU_dense_ne) ?_
      intro z hz
      obtain ⟨_, ⟨_, _, hzV₀⟩, _, hqz_ne⟩ := hz
      let yz : Y := ⟨z.val ∘ Sum.inl, (mem_zariskiProd_iff.mp (hU_dom_open.subset z.property)).1⟩
      let w_sc : W := ⟨(Ψ ⟨z.val, hU_dom_open.subset z.property⟩).val, (hV₀.subset hzV₀).2⟩
      have hw_zero : (⟨Sum.elim (w_sc.val ∘ Sum.inl) 0,
          hW0 (sumElim_zero_mem_zeroSection_iff.mpr
            (mem_zariskiProd_iff.mp (hW.subset w_sc.property)).1)⟩ : W) = ιW yz := rfl
      have hw_inr : ∀ k : Fin n, w_sc.val (Sum.inr k) = q₀ yz * z.val (Sum.inr k) := fun _ ↦ rfl
      have hψW : ΨW ⟨z.val, z.property.1.1⟩ = w_sc := rfl
      have hQ_val : Q w_sc = q₀ yz * den ⟨z.val, z.property.1.1⟩ := by
        rw [hQ_rem w_sc, hw_zero]
        change q₀ yz + ∑ k : Fin n, w_sc.val (Sum.inr k) * R_k k w_sc =
          q₀ yz * (1 + ∑ k : Fin n, z.val (Sum.inr k) * R_k k (ΨW ⟨z.val, z.property.1.1⟩))
        simp only [hw_inr, hψW, mul_add, mul_one, Finset.mul_sum, mul_assoc]
      have hP_val : P w_sc = q₀ yz * num ⟨z.val, z.property.1.1⟩ := by
        have hp₀_yz : p₀ yz = q₀ yz * h yz := congrFun hqh_eq_p₀.symm yz
        rw [hP_rem w_sc, hw_zero]
        change p₀ yz + ∑ k : Fin n, w_sc.val (Sum.inr k) * S_k k w_sc =
          q₀ yz * (h yz + ∑ k : Fin n, z.val (Sum.inr k) * S_k k (ΨW ⟨z.val, z.property.1.1⟩))
        rw [hp₀_yz]
        simp only [hw_inr, hψW, mul_add, Finset.mul_sum, mul_assoc]
      have hrel := hQfP ⟨(Ψ ⟨z.val, hU_dom_open.subset z.property⟩).val, hzV₀⟩
      change Q w_sc * f_dom z = P w_sc at hrel
      rw [hQ_val, hP_val, mul_assoc] at hrel
      have hden_f : den ⟨z.val, z.property.1.1⟩ * f_dom z = num ⟨z.val, z.property.1.1⟩ :=
        mul_left_cancel₀ hqz_ne hrel
      have hden_ne : den ⟨z.val, z.property.1.1⟩ ≠ 0 := z.property.1.2
      have hsym : num ⟨z.val, z.property.1.1⟩ = f_dom z * den ⟨z.val, z.property.1.1⟩ := by linarith
      change num ⟨z.val, z.property.1.1⟩ / den ⟨z.val, z.property.1.1⟩ = f_dom z
      exact (div_eq_iff hden_ne).mpr hsym
    refine ⟨U_ext, g_ext, hU_ext, hzero_ext, hg_reg, hg_zero, hU_dom_open, hUZ_sub_dom,
      fun z hy hzU ↦ ?_⟩
    exact congrFun hg_eq_f_dom ⟨z.val, z.property, hy, hzU⟩

private lemma isZariskiOpenIn_finset_biInter {K σ ι : Type*} [Field K]
    (Y : Set (σ → K)) (s : Finset ι) {U : ι → Set (σ → K)}
    (hU : ∀ i ∈ s, IsZariskiOpenIn (U i) Y) :
    IsZariskiOpenIn (Y ∩ ⋂ i ∈ s, U i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (Y ∩ ⋂ i ∈ insert a s, U i) = U a ∩ (Y ∩ ⋂ i ∈ s, U i) := by
      ext x
      simp only [Finset.mem_insert, iInter_iInter_eq_or_left, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨hxY, hUa, hs⟩ ↦ ⟨hUa, hxY, hs⟩,
        fun ⟨hUa, hxY, hs⟩ ↦ ⟨hxY, hUa, hs⟩⟩
    rw [heq]
    exact (hU a (Finset.mem_insert_self a s)).inter
      (ih fun i hi ↦ hU i (Finset.mem_insert_of_mem hi))

/-- **Vector-valued zero-section polynomial scaling corollary.** Let `Y ⊆ σ → ℝ` (`[Finite σ]`) be
Zariski-irreducible with basepoint `y₀ : Y`, let `Z ⊆ τ → ℝ` (`[Finite τ]`) be an algebraic set,
and let `F : U → Z` be a regular map on a Zariski-open neighborhood `U` of `(y₀, 0)` in `Y × ℝ^n`
whose restriction along `U ∩ (Y × {0})` extends to a regular map `H : Y → Z`. Then there exist a
regular function `q : Y → ℝ` with `q y₀ = 1`, Zariski-open subsets `U_ext, U_agree ⊆ Y × ℝ^n` with
`Y × {0} ⊆ U_ext`, `U_agree ⊆ U_ext`, and `(y₀, 0) ∈ U_agree`, and a regular map `G : U_ext → Z`
such that `G(y, 0) = H(y)` for all `y : Y`, every point of `U_agree` maps into `U` under `(y, v) ↦
(y, q(y) • v)`, and `G(y, v) = F(y, q(y) • v)` for every `(y, v) ∈ U_ext` with `(y, q(y) • v) ∈
U`. -/
theorem exists_regular_extension_zeroSection_scaled_map {σ τ : Type*} [Finite σ] [Finite τ]
    {Y : Set (σ → ℝ)} (hY : IsZariskiIrreducible Y) (y₀ : Y) (n : ℕ)
    {Z : Set (τ → ℝ)} (hZ : IsAlgebraicSet ℝ Z)
    {U : Set (σ ⊕ Fin n → ℝ)} (hU : IsZariskiOpenIn U (zariskiProd Y univ))
    (hy₀U : Sum.elim y₀.val 0 ∈ U)
    {F : U → Z} (hF : IsRegularMap F)
    {H : Y → Z} (hH : IsRegularMap H)
    (hF_zero : ∀ (y : Y) (hyU : Sum.elim y.val 0 ∈ U), F ⟨Sum.elim y.val 0, hyU⟩ = H y) :
    ∃ (q : Y → ℝ) (U_ext U_agree : Set (σ ⊕ Fin n → ℝ)) (G : U_ext → Z),
      IsZariskiOpenIn U_ext (zariskiProd Y univ) ∧
      zeroSection Y n ⊆ U_ext ∧
      IsRegularFunction q ∧ q y₀ = 1 ∧
      IsRegularMap G ∧
      (∀ (y : Y) (hy0 : Sum.elim y.val 0 ∈ U_ext), G ⟨Sum.elim y.val 0, hy0⟩ = H y) ∧
      IsZariskiOpenIn U_agree (zariskiProd Y univ) ∧
      U_agree ⊆ U_ext ∧
      Sum.elim y₀.val 0 ∈ U_agree ∧
      (∀ z ∈ U_agree, ∃ hy : (z ∘ Sum.inl) ∈ Y,
        Sum.elim (z ∘ Sum.inl) (q ⟨z ∘ Sum.inl, hy⟩ • (z ∘ Sum.inr)) ∈ U) ∧
      ∀ (z : U_ext) (hy : (z.val ∘ Sum.inl) ∈ Y)
        (hzU : Sum.elim (z.val ∘ Sum.inl) (q ⟨z.val ∘ Sum.inl, hy⟩ • (z.val ∘ Sum.inr)) ∈ U),
        G z = F ⟨_, hzU⟩ := by
  classical
  cases nonempty_fintype τ
  obtain ⟨P_raw, Q_raw, hQ_raw_ne, hF_div⟩ := hF.exists_common_denominator
  let c₀ : ℝ := eval (Sum.elim y₀.val 0) Q_raw
  have hc₀_ne : c₀ ≠ 0 := hQ_raw_ne ⟨Sum.elim y₀.val 0, hy₀U⟩
  let Q_poly : MvPolynomial (σ ⊕ Fin n) ℝ := C c₀⁻¹ * Q_raw
  let P_poly : τ → MvPolynomial (σ ⊕ Fin n) ℝ := fun j ↦ C c₀⁻¹ * P_raw j
  let W : Set (σ ⊕ Fin n → ℝ) := zariskiProd Y univ
  let Q_fun : W → ℝ := fun z ↦ eval z.val Q_poly
  let P_fun : τ → W → ℝ := fun j z ↦ eval z.val (P_poly j)
  have hQ_reg : IsRegularFunction Q_fun := IsRegularFunction.eval_mvPolynomial Q_poly
  have hP_reg : ∀ j, IsRegularFunction (P_fun j) := fun j ↦
    IsRegularFunction.eval_mvPolynomial (P_poly j)
  let q : Y → ℝ := fun y ↦ Q_fun ⟨Sum.elim y.val 0,
    zeroSection_subset_zariskiProd_univ Y n (sumElim_zero_mem_zeroSection_iff.mpr y.property)⟩
  have hq_reg : IsRegularFunction q :=
    hQ_reg.comp_isRegularMap
      ((IsRegularMap.inl_zeroSection Y n).comp_inclusion (zeroSection_subset_zariskiProd_univ Y n))
  have hq_y₀ : q y₀ = 1 := by
    change eval (Sum.elim y₀.val 0) Q_poly = 1
    dsimp only [Q_poly]
    rw [map_mul, eval_C]
    exact inv_mul_cancel₀ hc₀_ne
  have hU0_ne : (U ∩ zeroSection Y n).Nonempty :=
    ⟨Sum.elim y₀.val 0, hy₀U, sumElim_zero_mem_zeroSection_iff.mpr y₀.property⟩
  have hV₀ : IsZariskiOpenIn U (U ∩ W) :=
    isZariskiOpenIn_iff.mpr ⟨∅, isAlgebraicSet_empty,
      Set.ext fun z ↦ ⟨fun hz ↦ ⟨⟨hz, hU.subset hz⟩, notMem_empty z⟩, fun hz ↦ hz.1.1⟩⟩
  have hQfP : ∀ (j : τ) (z : U),
      Q_fun ⟨z.val, (hV₀.subset z.property).2⟩ * (F z : τ → ℝ) j =
        P_fun j ⟨z.val, (hV₀.subset z.property).2⟩ := by
    intro j z
    dsimp only [Q_fun, P_fun, Q_poly, P_poly]
    rw [hF_div z j, map_mul, map_mul, eval_C]
    have hzne : eval z.val Q_raw ≠ 0 := hQ_raw_ne z
    field_simp [hzne]
  have hcoord := fun j : τ ↦
    exists_regular_extension_zeroSection_scaled_function hY hU hU0_ne (isZariskiOpenIn_self W)
      (zeroSection_subset_zariskiProd_univ Y n) hV₀ inter_subset_left (hF j) (hP_reg j) hQ_reg
      (hQfP j) (hH j) fun y hyU ↦ congrFun (congrArg Subtype.val (hF_zero y hyU)) j
  choose U_j g_j hspec_j using hcoord
  let U_ext : Set (σ ⊕ Fin n → ℝ) := W ∩ ⋂ j ∈ (Finset.univ : Finset τ), U_j j
  have hU_ext : IsZariskiOpenIn U_ext (zariskiProd Y univ) :=
    isZariskiOpenIn_finset_biInter W Finset.univ fun j _ ↦ (hspec_j j).1
  have hsub_j : ∀ j : τ, U_ext ⊆ U_j j := fun j _ hz ↦
    (mem_iInter₂.mp hz.2) j (Finset.mem_univ j)
  have hzero_ext : zeroSection Y n ⊆ U_ext := fun z hz ↦
    ⟨zeroSection_subset_zariskiProd_univ Y n hz,
      mem_iInter₂.mpr fun j _ ↦ (hspec_j j).2.1 hz⟩
  let G_amb : U_ext → (univ : Set (τ → ℝ)) := fun z ↦
    ⟨fun j ↦ g_j j ⟨z.val, hsub_j j z.property⟩, mem_univ _⟩
  have hG_amb_reg : IsRegularMap G_amb :=
    isRegularMap_iff.mpr fun j ↦ (hspec_j j).2.2.1.restrict (hsub_j j)
  let U_agree : Set (σ ⊕ Fin n → ℝ) :=
    U_ext ∩ {z : σ ⊕ Fin n → ℝ | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin n → ℝ)),
      Sum.elim (z ∘ Sum.inl)
        (q ⟨z ∘ Sum.inl, (mem_zariskiProd_iff.mp hz).1⟩ • (z ∘ Sum.inr)) ∈ U}
  have hU_agree_open : IsZariskiOpenIn U_agree (zariskiProd Y univ) :=
    hU_ext.inter (isZariskiOpenIn_preimage_scaleZeroSection hq_reg hU)
  have hU_agree_sub : U_agree ⊆ U_ext := inter_subset_left
  have hy₀_agree : Sum.elim y₀.val 0 ∈ U_agree := by
    refine ⟨hzero_ext (sumElim_zero_mem_zeroSection_iff.mpr y₀.property),
      sumElim_mem_zariskiProd_iff.mpr ⟨y₀.property, mem_univ 0⟩, ?_⟩
    simpa using hy₀U
  have hG_amb_eq_F : ∀ (z : U_ext) (hy : (z.val ∘ Sum.inl) ∈ Y)
      (hzU : Sum.elim (z.val ∘ Sum.inl) (q ⟨z.val ∘ Sum.inl, hy⟩ • (z.val ∘ Sum.inr)) ∈ U),
      (G_amb z : τ → ℝ) = (F ⟨_, hzU⟩ : τ → ℝ) := by
    intro z hy hzU
    ext j
    exact (hspec_j j).2.2.2.2.2.2 ⟨z.val, hsub_j j z.property⟩ hy hzU
  have hY_prod_irr : IsZariskiIrreducible (zariskiProd Y (univ : Set (Fin n → ℝ))) :=
    isZariskiIrreducible_zariskiProd_univ hY
  have hU_ext_irr : IsZariskiIrreducible U_ext :=
    hY_prod_irr.isZariskiIrreducible_of_isZariskiOpenIn hU_ext ⟨Sum.elim y₀.val 0, hy₀_agree.1⟩
  have hU_agree_in_ext : IsZariskiOpenIn U_agree U_ext := by
    have heq : U_agree = U_ext ∩ U_agree := (inter_eq_right.mpr hU_agree_sub).symm
    rw [heq]
    exact hU_agree_open.mono_inter hU_ext.subset
  have hU_agree_dense : IsZariskiDenseIn U_agree U_ext :=
    hU_ext_irr.isZariskiDenseIn_of_isZariskiOpenIn hU_agree_in_ext ⟨Sum.elim y₀.val 0, hy₀_agree⟩
  obtain ⟨I_Z, hZ_eq⟩ := isAlgebraicSet_iff.mp hZ
  have hG_mem_Z : ∀ z : U_ext, (G_amb z : τ → ℝ) ∈ Z := by
    intro z
    rw [hZ_eq, mem_zeroLocus_iff]
    intro p hp
    rw [aeval_eq_eval]
    have hcomp_zero : (fun w : U_ext ↦ eval (G_amb w : τ → ℝ) p) = fun _ ↦ 0 := by
      refine (hG_amb_reg.comp_mvPolynomial p).eq_of_eqOn_isZariskiDenseIn
        (IsRegularFunction.const 0) hU_agree_dense fun w hw ↦ ?_
      dsimp only
      obtain ⟨_, hwP, hwU⟩ := hw
      rw [hG_amb_eq_F w (mem_zariskiProd_iff.mp hwP).1 hwU]
      have hFw : (F ⟨_, hwU⟩ : τ → ℝ) ∈ zeroLocus ℝ I_Z := hZ_eq ▸ (F ⟨_, hwU⟩).property
      simpa using mem_zeroLocus_iff.mp hFw p hp
    exact congrFun hcomp_zero z
  let G : U_ext → Z := fun z ↦ ⟨(G_amb z : τ → ℝ), hG_mem_Z z⟩
  have hG_reg : IsRegularMap G := hG_amb_reg.codRestrict hG_mem_Z
  refine ⟨q, U_ext, U_agree, G, hU_ext, hzero_ext, hq_reg, hq_y₀, hG_reg, fun y hy0 ↦ ?_,
    hU_agree_open, hU_agree_sub, hy₀_agree, fun z hz ↦ ?_, fun z hy hzU ↦ ?_⟩
  · apply Subtype.ext
    ext j
    exact (hspec_j j).2.2.2.1 y (hsub_j j hy0)
  · exact ⟨(mem_zariskiProd_iff.mp hz.2.1).1, hz.2.2⟩
  · exact Subtype.ext (hG_amb_eq_F z hy hzU)

/-- **Sharpness of the zero-section extension hypothesis.** On `Y = ℝ¹`, `Z = ℝ¹`, `n = 1`, and
`U = {(y, v) ∈ ℝ¹ × ℝ¹ | 1 - y₀ + v₀ ≠ 0}`, the map `F(y, v) = (1 - y₀ + v₀)⁻¹` is regular on the
Zariski-open neighborhood `U` of `(0, 0)`, yet:
1. for every arbitrary function `q : ℝ¹ → ℝ`, there do not exist any subset `U_ext` containing
   `zeroSection univ 1` and continuous map `G : U_ext → ℝ¹` agreeing with `F(y, q(y) • v)` wherever
   `(y, q(y) • v) ∈ U`; and
2. for every regular function `q : ℝ¹ → ℝ`, there do not exist any Zariski-open neighborhood
   `U_ext` of `zeroSection univ 1`, nonempty Zariski-open subset `U_agree ⊆ U_ext`, and regular map
   `G : U_ext → ℝ¹` agreeing with `F(y, q(y) • v)` on `U_agree`. -/
theorem not_exists_zeroSection_scaled_extension_inv_one_sub_add :
    let Y : Set (Fin 1 → ℝ) := univ
    let Z : Set (Fin 1 → ℝ) := univ
    let U : Set (Fin 1 ⊕ Fin 1 → ℝ) :=
      {z : Fin 1 ⊕ Fin 1 → ℝ | 1 - z (Sum.inl 0) + z (Sum.inr 0) ≠ 0}
    let F : U → Z := fun z ↦ ⟨fun _ ↦ (1 - z.val (Sum.inl 0) + z.val (Sum.inr 0))⁻¹, mem_univ _⟩
    IsZariskiOpenIn U (zariskiProd Y univ) ∧
      Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) ∈ U ∧
      IsRegularMap F ∧
      (∀ (q : Y → ℝ) (U_ext : Set (Fin 1 ⊕ Fin 1 → ℝ)) (G : U_ext → Z),
        zeroSection Y 1 ⊆ U_ext → Continuous G →
          ¬ ∀ (z : U_ext)
            (hzU : Sum.elim (z.val ∘ Sum.inl)
              (q ⟨z.val ∘ Sum.inl, mem_univ _⟩ • (z.val ∘ Sum.inr)) ∈ U),
            G z = F ⟨_, hzU⟩) ∧
      (∀ (q : Y → ℝ), IsRegularFunction q →
        ∀ (U_ext U_agree : Set (Fin 1 ⊕ Fin 1 → ℝ)) (G : U_ext → Z),
          IsZariskiOpenIn U_ext (zariskiProd Y univ) →
          zeroSection Y 1 ⊆ U_ext →
          IsRegularMap G →
          IsZariskiOpenIn U_agree (zariskiProd Y univ) →
          U_agree.Nonempty →
          ∀ hsub : U_agree ⊆ U_ext,
          ¬ ∀ z : U_agree,
            ∃ hzU : Sum.elim (z.val ∘ Sum.inl)
              (q ⟨z.val ∘ Sum.inl, mem_univ _⟩ • (z.val ∘ Sum.inr)) ∈ U,
              G ⟨z.val, hsub z.property⟩ = F ⟨_, hzU⟩) := by
  intro Y Z U F
  have hprod_univ : zariskiProd Y (univ : Set (Fin 1 → ℝ)) = univ := by ext z; simp [Y]
  have hU_open : IsZariskiOpenIn U (zariskiProd Y univ) := by
    rw [hprod_univ]
    refine isZariskiOpenIn_iff_exists_eval_ne_zero.mpr
      ⟨1 - X (Sum.inl 0) + X (Sum.inr 0), ?_⟩
    ext z; simp [U]
  have h00_mem : Sum.elim (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ) ∈ U := by
    change (1 : ℝ) - 0 + 0 ≠ 0
    norm_num
  have hF_reg : IsRegularMap F := by
    refine isRegularMap_iff.mpr fun _ ↦ ?_
    have hlin : IsRegularFunction (fun z : U ↦ 1 - z.val (Sum.inl 0) + z.val (Sum.inr 0)) :=
      ((IsRegularFunction.const 1).sub (IsRegularFunction.coord (Sum.inl 0))).add
        (IsRegularFunction.coord (Sum.inr 0))
    exact hlin.inv fun z ↦ z.property
  have hno_cont : ∀ (q : Y → ℝ) (U_ext : Set (Fin 1 ⊕ Fin 1 → ℝ)) (G : U_ext → Z),
      zeroSection Y 1 ⊆ U_ext → Continuous G →
        ¬ ∀ (z : U_ext)
          (hzU : Sum.elim (z.val ∘ Sum.inl)
            (q ⟨z.val ∘ Sum.inl, mem_univ _⟩ • (z.val ∘ Sum.inr)) ∈ U),
          G z = F ⟨_, hzU⟩ := by
    intro q U_ext G hzero hG_cont hagree
    let γ : ℝ → U_ext := fun t ↦
      ⟨Sum.elim (fun _ ↦ t) 0, hzero (sumElim_zero_mem_zeroSection_iff.mpr (mem_univ _))⟩
    have hγ_cont : Continuous γ := by
      refine (continuous_pi fun idx ↦ ?_).subtype_mk _
      cases idx with
      | inl _ => exact continuous_id
      | inr _ => exact continuous_const
    let φ : ℝ → ℝ := fun t ↦ (G (γ t) : Fin 1 → ℝ) 0
    have hφ_cont : Continuous φ :=
      ((continuous_apply 0).comp continuous_subtypeVal).comp (hG_cont.comp hγ_cont)
    have hφ_eq : ∀ t : ℝ, t ≠ 1 → φ t = (1 - t)⁻¹ := by
      intro t ht1
      have h1t : (1 : ℝ) - t ≠ 0 := sub_ne_zero.mpr ht1.symm
      have hzU : Sum.elim ((γ t).val ∘ Sum.inl)
          (q ⟨(γ t).val ∘ Sum.inl, mem_univ _⟩ • ((γ t).val ∘ Sum.inr)) ∈ U := by
        simpa [U, γ] using h1t
      have heq := congrFun (congrArg Subtype.val (hagree (γ t) hzU)) 0
      simpa [φ, F, γ] using heq
    let seq : ℕ → ℝ := fun m ↦ 1 - 1 / ((m : ℝ) + 1)
    have hseq_lim : Tendsto seq atTop (𝓝 1) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hφ_seq_lim : Tendsto (φ ∘ seq) atTop (𝓝 (φ 1)) :=
      (hφ_cont.tendsto 1).comp hseq_lim
    have hφ_seq_eq : (φ ∘ seq) = fun m : ℕ ↦ (m : ℝ) + 1 := by
      ext m
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hne1 : seq m ≠ 1 := by
        dsimp only [seq]
        linarith [one_div_pos.mpr hm_pos]
      change φ (seq m) = (m : ℝ) + 1
      rw [hφ_eq (seq m) hne1]
      dsimp only [seq]
      simp
    rw [hφ_seq_eq] at hφ_seq_lim
    have hatTop : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact not_tendsto_nhds_of_tendsto_atTop hatTop _ hφ_seq_lim
  refine ⟨hU_open, h00_mem, hF_reg, hno_cont, ?_⟩
  intro q hq U_ext U_agree G hU_ext hzero hG hU_agree hU_agree_ne hsub hagree_on
  let U_dom : Set (Fin 1 ⊕ Fin 1 → ℝ) :=
    U_ext ∩ {z : Fin 1 ⊕ Fin 1 → ℝ | ∃ hz : z ∈ zariskiProd Y (univ : Set (Fin 1 → ℝ)),
      Sum.elim (z ∘ Sum.inl) (q ⟨z ∘ Sum.inl, mem_univ _⟩ • (z ∘ Sum.inr)) ∈ U}
  have hU_dom_open : IsZariskiOpenIn U_dom (zariskiProd Y univ) :=
    hU_ext.inter (isZariskiOpenIn_preimage_scaleZeroSection hq hU_open)
  have hagree_sub_dom : U_agree ⊆ U_dom := fun z hz ↦
    ⟨hsub hz, hU_agree.subset hz, (hagree_on ⟨z, hz⟩).1⟩
  have hprod_irr : IsZariskiIrreducible (zariskiProd Y (univ : Set (Fin 1 → ℝ))) := by
    rw [hprod_univ]
    exact isZariskiIrreducible_univ
  have hU_dom_irr : IsZariskiIrreducible U_dom :=
    hprod_irr.isZariskiIrreducible_of_isZariskiOpenIn hU_dom_open
      (hU_agree_ne.mono hagree_sub_dom)
  have hagree_open_dom : IsZariskiOpenIn U_agree U_dom := by
    have heq : U_agree = U_dom ∩ U_agree := (inter_eq_right.mpr hagree_sub_dom).symm
    rw [heq]
    exact hU_agree.mono_inter hU_dom_open.subset
  have hG_dom_eq : (G ∘ Set.inclusion inter_subset_left : U_dom → Z) =
      fun z : U_dom ↦ F ⟨_, z.property.2.2⟩ := by
    refine (hG.restrict inter_subset_left).eq_of_eqOn_isZariskiDenseIn
      (hF_reg.comp
        (((isRegularMap_scaleZeroSection hq 1).restrict hU_dom_open.subset).codRestrict
          fun z ↦ z.property.2.2))
      (hU_dom_irr.isZariskiDenseIn_of_isZariskiOpenIn hagree_open_dom hU_agree_ne)
      fun z hz ↦ (hagree_on ⟨z.val, hz⟩).2
  exact hno_cont q U_ext G hzero hG.continuous fun z hzU ↦
    congrFun hG_dom_eq ⟨z.val, z.property, hU_ext.subset z.property, hzU⟩

end PolynomialScaling

end MvPolynomial
