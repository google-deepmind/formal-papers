module

public import PaperLib.LinearAlgebra.PiTensorProduct.SegreCone
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.LinearAlgebra.Projectivization.Veronese
public import TauCeti.LinearAlgebra.TensorProduct.Separation

/-!
# Field-Polymorphic Projective Zero Loci, Veronese Quadrics, and Segre Embeddings

This module combines the field-polymorphic projective zero locus API re-exported from
`PaperLib.LinearAlgebra.Projectivization.ZeroLocus` with the field-polymorphic Veronese
embedding and the binary, coordinate, multi-factor, and matrix projective Segre embeddings:

1. **Field-polymorphic projective zero locus (`Projectivization.zeroLocus`)**: re-exported from
   `PaperLib.LinearAlgebra.Projectivization.ZeroLocus` (`zeroLocus`, `zeroLocus_def`,
   `mem_zeroLocus_iff`, `zeroLocus_eq_complexProjectiveZeroLocus`,
   `mk_mem_zeroLocus_iff_forall_smul`, `mk_mem_zeroLocus_iff`, `mem_zeroLocus_iff_eval_rep`,
   `mk_mem_zeroLocus_iff_dehomogenize`, `mk_insertNth_mem_zeroLocus_iff`,
   `mem_zeroLocus_iff_eval_affineChart`, and the ideal, radical, family-calculus, and injective
   linear pullback laws).
2. **Field-polymorphic Veronese image and hyperplane-section pullback**: over any field `K` and
   positive degree `d ≠ 0`, `Set.range (Projectivization.veronese K d)` coincides with the
   projective zero locus of `TauCeti.veroneseRelation K N d`, and pulling back the linear sections
   `TauCeti.veroneseLinearForm d (p i)` recovers `Projectivization.zeroLocus p` for any
   degree-`d` homogeneous family `p`.
3. **Binary, coordinate, multi-factor, and matrix projective Segre embeddings**:
   - `Projectivization.segreTensor`: sending `([v], [w]) ↦ [v ⊗ₜ[K] w]` in `ℙ K (V ⊗[K] W)`, with
     functorial naturality under `TensorProduct.map`, injectivity, and pure-tensor range
     characterization;
   - `Projectivization.segre`: sending `([v], [w]) ↦ [(v_i * w_j)_{(i, j)}]` in
     `ℙ K (σ × τ → K)`, with affine-open column and row slice left inverses and injectivity;
   - `Projectivization.piSegre`: sending `(fun i ↦ [v i]) ↦ [⨂ₜ[K] i, v i]` in
     `ℙ K (⨂[K] i, V i)`, with `Fin 2` specialization to `Projectivization.segreTensor` via
     `PiTensorProduct.finTwoEquiv`, injectivity, and exact range bridges to pure tensors and
     `PiTensorProduct.puncturedSegreCone`;
   - `Projectivization.matrixSegre`, `Projectivization.matrixFlattenLinearEquiv`, and
     `Projectivization.segreMinorQuadric`: sending `([u], [v]) ↦ [Matrix.vecMulVec u v]` in
     `ℙ K (Matrix M₁ M₂ K)`, with injectivity, exact characterization of the image by vanishing
     of all $2 \times 2$ minors, identification of the flattened Segre image in
     `ℙ K (Fin (m * n) → K)` with `zeroLocus (segreMinorQuadric K m n)`, the rank-two separation
     witness `E_{0,0} + E_{1,1}` for `2 ≤ m` and `2 ≤ n`, and concrete `ℚ` witnesses.

## Main declarations

* Re-exported from `PaperLib.LinearAlgebra.Projectivization.ZeroLocus`:
  `Projectivization.zeroLocus`, `Projectivization.zeroLocus_def`,
  `Projectivization.mem_zeroLocus_iff`, `Projectivization.zeroLocus_eq_complexProjectiveZeroLocus`,
  `Projectivization.mk_mem_zeroLocus_iff_forall_smul`, `Projectivization.mk_mem_zeroLocus_iff`,
  `Projectivization.mem_zeroLocus_iff_eval_rep`,
  `Projectivization.mk_mem_zeroLocus_iff_dehomogenize`,
  `Projectivization.mk_insertNth_mem_zeroLocus_iff`,
  `Projectivization.mem_zeroLocus_iff_eval_affineChart`, and the ideal, radical, and linear
  pullback laws (`zeroLocus_subset_of_forall_mem_span`, `zeroLocus_eq_of_span_eq`,
  `zeroLocus_pow`, `zeroLocus_sumElim`, `zeroLocus_sigma`, `preimage_map_zeroLocus`).
* `Projectivization.range_veronese_eq_zeroLocus`,
  `Projectivization.preimage_veronese_zeroLocus_veroneseLinearForm`: field-polymorphic quadratic
  binomial characterization of the Veronese image and hyperplane-section pullback.
* `Projectivization.segreTensor`, `Projectivization.map_tensorProduct_map_segreTensor`,
  `Projectivization.segreTensor_injective`, `Projectivization.mem_range_segreTensor_iff`,
  `Projectivization.range_segreTensor`, `Projectivization.segre`,
  `Projectivization.segre_injective`: binary tensor and coordinate projective Segre maps,
  naturality, injectivity, and image.
* `Projectivization.piSegre`, `Projectivization.map_finTwoEquiv_piSegre`,
  `Projectivization.piSegre_injective`, `Projectivization.mem_range_piSegre_iff`,
  `Projectivization.range_piSegre`, `Projectivization.range_piSegre_eq_image_puncturedSegreCone`,
  `Projectivization.mem_range_piSegre_iff_puncturedSegreCone`: multi-factor projective Segre map,
  `Fin 2` specialization, injectivity, and pure-tensor cone image.
* `Projectivization.matrixSegre`, `Projectivization.matrixSegre_injective`,
  `Projectivization.mk_mem_range_matrixSegre_iff`, `Projectivization.matrixFlattenLinearEquiv`,
  `Projectivization.segreMinorQuadric`, `Projectivization.isHomogeneous_segreMinorQuadric`,
  `Projectivization.eval_segreMinorQuadric`,
  `Projectivization.image_map_matrixFlatten_range_matrixSegre`,
  `Projectivization.rankTwoMatrixWitness`,
  `Projectivization.mk_rankTwoMatrixWitness_notMem_range_matrixSegre`,
  `Projectivization.exists_nontrivial_mem_zeroLocus_segreMinorQuadric`,
  `Projectivization.exists_nontrivial_notMem_zeroLocus_segreMinorQuadric`,
  `Projectivization.exists_nontrivial_mem_range_matrixSegre`,
  `Projectivization.exists_nontrivial_notMem_range_matrixSegre`: matrix Segre embedding,
  $2 \times 2$ minor quadric locus, rank-two separation, and concrete `ℚ` witnesses.
-/

@[expose] public section

open MvPolynomial Finset
open scoped LinearAlgebra.Projectivization TensorProduct

namespace Projectivization

/-! ### Field-polymorphic Veronese image and hyperplane-section pullback -/

section VeroneseField

variable {K : Type*} [Field K] {N : ℕ}

private theorem veronese_apply_single_ne_zero {d : ℕ} {Y : (Fin N → ℕ) → K}
    (hY : ∀ α β γ δ : Fin N → ℕ, ∑ j, α j = d → ∑ j, β j = d → ∑ j, γ j = d →
      ∑ j, δ j = d → α + β = γ + δ → Y α * Y β = Y γ * Y δ)
    {α : Fin N → ℕ} (hα : ∑ j, α j = d) (hYα : Y α ≠ 0) {i : Fin N} (hi : 0 < α i) :
    Y (Pi.single i d) ≠ 0 := by
  revert hYα hi
  refine Pi.induction_on_single_of_sum_eq
    (P := fun α ↦ Y α ≠ 0 → 0 < α i → Y (Pi.single i d) ≠ 0) i
    (fun h _ ↦ h) (fun β j hji hβ ih hYβ hi ↦ ?_) hα
  have hβi : 0 < β i := by simpa [hji.symm] using hi
  obtain ⟨γ, rfl⟩ := Pi.exists_eq_add_single_one hβi
  simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single'] at hβ
  have hrel := hY (γ + Pi.single i 1 + Pi.single j 1) (γ + Pi.single i 1 + Pi.single j 1)
    (γ + Pi.single i 1 + Pi.single i 1) (γ + Pi.single j 1 + Pi.single j 1)
    (by simp [sum_add_distrib]; omega) (by simp [sum_add_distrib]; omega)
    (by simp [sum_add_distrib]; omega) (by simp [sum_add_distrib]; omega) (by abel)
  refine ih (fun h ↦ hYβ ?_) (by simp)
  rw [← mul_self_eq_zero, hrel, h, zero_mul]

private theorem veronese_pow_mul_apply_eq_prod {d : ℕ} (hd : d ≠ 0) {Y : (Fin N → ℕ) → K}
    (hY : ∀ α β γ δ : Fin N → ℕ, ∑ j, α j = d → ∑ j, β j = d → ∑ j, γ j = d →
      ∑ j, δ j = d → α + β = γ + δ → Y α * Y β = Y γ * Y δ)
    {i : Fin N} (hYi : Y (Pi.single i d) ≠ 0) {α : Fin N → ℕ} (hα : ∑ j, α j = d) :
    Y (Pi.single i d) ^ (d - 1) * Y α =
      ∏ j, Y (Pi.single i (d - 1) + Pi.single j 1) ^ α j := by
  have hsingle : Pi.single i (d - 1) + Pi.single i 1 = Pi.single (M := fun _ ↦ ℕ) i d := by
    rw [← Pi.single_add, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)]
  refine Pi.induction_on_single_of_sum_eq
    (P := fun α ↦ Y (Pi.single i d) ^ (d - 1) * Y α =
      ∏ j, Y (Pi.single i (d - 1) + Pi.single j 1) ^ α j) i ?_ (fun β j _ hβ ih ↦ ?_) hα
  · rw [Fintype.prod_pow_pi_single, hsingle, ← pow_succ,
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)]
  have hrel := hY (β + Pi.single j 1) (Pi.single i d) (β + Pi.single i 1)
    (Pi.single i (d - 1) + Pi.single j 1) (by simp [sum_add_distrib, hβ])
    (Fintype.sum_pi_single' i d) (by simp [sum_add_distrib, hβ])
    (by simp [sum_add_distrib]; omega) (by rw [← hsingle]; abel)
  refine mul_right_cancel₀ hYi ?_
  calc Y (Pi.single i d) ^ (d - 1) * Y (β + Pi.single j 1) * Y (Pi.single i d)
      = Y (Pi.single i d) ^ (d - 1) * Y (β + Pi.single i 1) *
          Y (Pi.single i (d - 1) + Pi.single j 1) := by rw [mul_assoc, hrel, mul_assoc]
    _ = _ := by
      simp only [Pi.add_apply, pow_add, prod_mul_distrib] at ih ⊢
      rw [ih, Fintype.prod_pow_pi_single, Fintype.prod_pow_pi_single, hsingle]
      ring

/-- Over an arbitrary field `K`, the image of the degree-`d` Veronese map
`Projectivization.veronese K d` for `d ≠ 0` equals the projective zero locus of the quadratic
Veronese binomials `TauCeti.veroneseRelation K N d`. -/
theorem range_veronese_eq_zeroLocus {d : ℕ} (hd : d ≠ 0) :
    Set.range (veronese (N := N) K d) = zeroLocus (TauCeti.veroneseRelation K N d) := by
  refine (Set.range_subset_iff.mpr fun x ↦ ?_).antisymm fun y hy ↦ ?_
  · induction x using Projectivization.ind with | h v hv => ?_
    rw [veronese_mk, mk_mem_zeroLocus_iff (TauCeti.isHomogeneous_veroneseRelation K N d)]
    simp
  induction y using Projectivization.ind with | h y hy0 => ?_
  rw [mk_mem_zeroLocus_iff (TauCeti.isHomogeneous_veroneseRelation K N d)] at hy
  set Y : (Fin N → ℕ) → K := fun α ↦
    if h : ∑ i, α i = d then y ((TauCeti.veroneseExponentEquiv N d).symm ⟨α, h⟩) else 0 with hYdef
  have hYk (k : Fin (TauCeti.veroneseDim N d)) : Y (TauCeti.veroneseExponent N d k) = y k := by
    simp only [hYdef, TauCeti.sum_veroneseExponent, ↓reduceDIte]
    congr 1
    exact (TauCeti.veroneseExponentEquiv N d).symm_apply_eq.mpr
      (Subtype.ext (TauCeti.veroneseExponentEquiv_apply k).symm)
  have hY : ∀ α β γ δ : Fin N → ℕ, ∑ j, α j = d → ∑ j, β j = d → ∑ j, γ j = d →
      ∑ j, δ j = d → α + β = γ + δ → Y α * Y β = Y γ * Y δ := by
    intro α β γ δ hα hβ hγ hδ h
    have hq := hy ⟨(((TauCeti.veroneseExponentEquiv N d).symm ⟨α, hα⟩,
      (TauCeti.veroneseExponentEquiv N d).symm ⟨β, hβ⟩),
      ((TauCeti.veroneseExponentEquiv N d).symm ⟨γ, hγ⟩,
      (TauCeti.veroneseExponentEquiv N d).symm ⟨δ, hδ⟩)), by simpa using h⟩
    simpa [hYdef, hα, hβ, hγ, hδ, sub_eq_zero] using hq
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy0
  obtain ⟨i, hi⟩ : ∃ i, 0 < TauCeti.veroneseExponent N d k i := by
    by_contra! h
    exact hd (by simpa [Nat.le_zero.mp (h _)] using (TauCeti.sum_veroneseExponent d k).symm)
  have hYi := veronese_apply_single_ne_zero hY (TauCeti.sum_veroneseExponent d k) (by rwa [hYk]) hi
  set m : Fin N → K := fun j ↦ Y (Pi.single i (d - 1) + Pi.single j 1)
  have hm : m ≠ 0 := Function.ne_iff.mpr ⟨i, by
    simpa [m, ← Pi.single_add, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd)] using hYi⟩
  refine ⟨mk K m hm, ?_⟩
  rw [veronese_mk, mk_eq_mk_iff']
  refine ⟨Y (Pi.single i d) ^ (d - 1), funext fun k ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, ← hYk, TauCeti.veroneseMonomials_apply,
    veronese_pow_mul_apply_eq_prod hd hY hYi (TauCeti.sum_veroneseExponent d k)]

/-- Over any field `K`, pulling back the linear sections `TauCeti.veroneseLinearForm d (p i)` along
`Projectivization.veronese K d` yields `Projectivization.zeroLocus p` for every family `p` of
homogeneous polynomials of degree `d`. -/
theorem preimage_veronese_zeroLocus_veroneseLinearForm {ι : Type*} {d : ℕ}
    {p : ι → MvPolynomial (Fin N) K} (hp : ∀ i, (p i).IsHomogeneous d) :
    veronese K d ⁻¹' zeroLocus (fun i ↦ TauCeti.veroneseLinearForm d (p i)) = zeroLocus p := by
  ext x
  induction x using Projectivization.ind with | h v hv => ?_
  rw [Set.mem_preimage, veronese_mk,
    mk_mem_zeroLocus_iff fun i ↦ TauCeti.isHomogeneous_veroneseLinearForm d (p i),
    mk_mem_zeroLocus_iff hp]
  simp only [TauCeti.eval_veroneseMonomials_veroneseLinearForm (hp _)]

end VeroneseField

/-! ### Binary tensor and coordinate projective Segre embeddings -/

section BinarySegre

variable {K : Type*} [Field K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

variable (K) in
/-- The binary projective Segre map
$\sigma_{K, V, W} : \mathbb{P}_K(V) \times \mathbb{P}_K(W) \to \mathbb{P}_K(V \otimes_K W)$
sending `([v], [w])` to `[v ⊗ₜ[K] w]`. -/
def segreTensor (x : ℙ K V × ℙ K W) : ℙ K (V ⊗[K] W) :=
  Projectivization.lift
    (fun v ↦ Projectivization.lift
      (fun w ↦ mk K (v.val ⊗ₜ[K] w.val) (TauCeti.tmul_ne_zero v.property w.property))
      (by
        rintro ⟨-, hw₁⟩ ⟨w, hw⟩ t rfl
        exact (mk_eq_mk_iff' K _ _ _ _).mpr
          ⟨t, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩)
      x.2)
    (by
      rintro ⟨-, hv₁⟩ ⟨v, hv⟩ s rfl
      induction x.2 using Projectivization.ind with | h w hw => ?_
      exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨s, (TensorProduct.smul_tmul' s v w).symm⟩)
    x.1

/-- Definitional unfolding of `Projectivization.segreTensor`. -/
theorem segreTensor_def (x : ℙ K V × ℙ K W) :
    segreTensor K x =
      Projectivization.lift
        (fun v ↦ Projectivization.lift
          (fun w ↦ mk K (v.val ⊗ₜ[K] w.val) (TauCeti.tmul_ne_zero v.property w.property))
          (by
            rintro ⟨-, hw₁⟩ ⟨w, hw⟩ t rfl
            exact (mk_eq_mk_iff' K _ _ _ _).mpr
              ⟨t, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩)
          x.2)
        (by
          rintro ⟨-, hv₁⟩ ⟨v, hv⟩ s rfl
          induction x.2 using Projectivization.ind with | h w hw => ?_
          exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨s, (TensorProduct.smul_tmul' s v w).symm⟩)
        x.1 :=
  rfl

/-- On homogeneous representatives `(v, w)`, `segreTensor K ([v], [w])` equals `[v ⊗ₜ[K] w]`. -/
@[simp, grind =]
theorem segreTensor_mk (v : V) (hv : v ≠ 0) (w : W) (hw : w ≠ 0) :
    segreTensor K (mk K v hv, mk K w hw) = mk K (v ⊗ₜ[K] w) (TauCeti.tmul_ne_zero hv hw) := rfl

/-- Naturality of `Projectivization.segreTensor` with respect to injective `K`-linear maps
`f : V →ₗ[K] V'` and `g : W →ₗ[K] W'`. -/
theorem map_tensorProduct_map_segreTensor {V' W' : Type*}
    [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    (f : V →ₗ[K] V') (hf : Function.Injective f)
    (g : W →ₗ[K] W') (hg : Function.Injective g)
    (hfg : Function.Injective (TensorProduct.map f g) :=
      TensorProduct.map_injective_of_flat_flat f g hf hg)
    (x : ℙ K V × ℙ K W) :
    map (TensorProduct.map f g) hfg (segreTensor K x) =
      segreTensor K (map f hf x.1, map g hg x.2) := by
  rcases x with ⟨x₁, x₂⟩
  induction x₁ using Projectivization.ind with | h v hv => ?_
  induction x₂ using Projectivization.ind with | h w hw => ?_
  simp only [segreTensor_mk, map_mk, mk_eq_mk_iff']
  exact ⟨1, by simp⟩

/-- The binary projective Segre map `Projectivization.segreTensor K` is injective over any field
`K`. -/
theorem segreTensor_injective : Function.Injective (segreTensor K (V := V) (W := W)) := by
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
  induction x₁ using Projectivization.ind with | h v hv => ?_
  induction x₂ using Projectivization.ind with | h w hw => ?_
  induction y₁ using Projectivization.ind with | h v' hv' => ?_
  induction y₂ using Projectivization.ind with | h w' hw' => ?_
  rw [segreTensor_mk, segreTensor_mk, mk_eq_mk_iff'] at hxy
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one K hv
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one K hw
  have hv_eq : (c * ψ w') • v' = v := by
    have hcon := congrArg (TensorProduct.rid K V ∘ TensorProduct.map LinearMap.id ψ) hc
    simpa [hψ, mul_smul] using hcon
  have hw_eq : (c * φ v') • w' = w := by
    have hcon := congrArg (TensorProduct.lid K W ∘ TensorProduct.map φ LinearMap.id) hc
    simpa [hφ, mul_smul] using hcon
  exact Prod.ext ((mk_eq_mk_iff' K v v' hv hv').mpr ⟨c * ψ w', hv_eq⟩)
    ((mk_eq_mk_iff' K w w' hw hw').mpr ⟨c * φ v', hw_eq⟩)

/-- A point `z : ℙ K (V ⊗[K] W)` belongs to `Set.range (segreTensor K)` if and only if it is the
projective class of `v ⊗ₜ[K] w` for nonzero vectors `v ≠ 0` and `w ≠ 0`. -/
theorem mem_range_segreTensor_iff {z : ℙ K (V ⊗[K] W)} :
    z ∈ Set.range (segreTensor K (V := V) (W := W)) ↔
      ∃ (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0),
        mk K (v ⊗ₜ[K] w) (TauCeti.tmul_ne_zero hv hw) = z := by
  constructor
  · rintro ⟨⟨x₁, x₂⟩, rfl⟩
    induction x₁ using Projectivization.ind with | h v hv => ?_
    induction x₂ using Projectivization.ind with | h w hw => ?_
    exact ⟨v, w, hv, hw, rfl⟩
  · rintro ⟨v, w, hv, hw, rfl⟩
    exact ⟨(mk K v hv, mk K w hw), rfl⟩

/-- Explicit pure-tensor description of `Set.range (Projectivization.segreTensor K)`. -/
theorem range_segreTensor :
    Set.range (segreTensor K (V := V) (W := W)) =
      {z | ∃ (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0),
        mk K (v ⊗ₜ[K] w) (TauCeti.tmul_ne_zero hv hw) = z} :=
  Set.ext fun _ ↦ mem_range_segreTensor_iff

end BinarySegre

section CoordSegre

variable (K : Type*) [Field K] {σ τ : Type*}

/-- Outer-product coordinate vector `(v_i * w_j)_{(i, j) ∈ σ × τ}` for the coordinate Segre map. -/
def segreVec (v : σ → K) (w : τ → K) : σ × τ → K := fun p ↦ v p.1 * w p.2

/-- Unfolding equation for `Projectivization.segreVec`. -/
theorem segreVec_def (v : σ → K) (w : τ → K) : segreVec K v w = fun p ↦ v p.1 * w p.2 := by rfl

/-- Entrywise evaluation of `Projectivization.segreVec K v w`. -/
@[simp, grind =]
theorem segreVec_apply (v : σ → K) (w : τ → K) (p : σ × τ) : segreVec K v w p = v p.1 * w p.2 := by
  rfl

variable {K}

/-- The outer-product vector `segreVec K v w` of two nonzero vectors `v` and `w` over a field `K`
is nonzero. -/
theorem segreVec_ne_zero {v : σ → K} {w : τ → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    segreVec K v w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  exact Function.ne_iff.mpr ⟨(i, j), mul_ne_zero hi hj⟩

/-- Scaling the left factor of `segreVec` scales the outer product. -/
@[simp]
theorem segreVec_smul_left (c : K) (v : σ → K) (w : τ → K) :
    segreVec K (c • v) w = c • segreVec K v w :=
  funext fun p ↦ mul_assoc c (v p.1) (w p.2)

/-- Scaling the right factor of `segreVec` scales the outer product. -/
@[simp]
theorem segreVec_smul_right (c : K) (v : σ → K) (w : τ → K) :
    segreVec K v (c • w) = c • segreVec K v w :=
  funext fun p ↦ mul_left_comm (v p.1) c (w p.2)

variable (K)

/-- The coordinate Segre map `ℙ K (σ → K) × ℙ K (τ → K) → ℙ K (σ × τ → K)` over a field `K` and
arbitrary index types `σ, τ`, sending `([v], [w])` to `[(v_i * w_j)_{(i, j)}]`. -/
noncomputable def segre : ℙ K (σ → K) × ℙ K (τ → K) → ℙ K (σ × τ → K) :=
  fun p ↦ mk K (segreVec K p.1.rep p.2.rep) (segreVec_ne_zero p.1.rep_ne_zero p.2.rep_ne_zero)

/-- Unfolding equation for `Projectivization.segre`. -/
theorem segre_def (p : ℙ K (σ → K) × ℙ K (τ → K)) : segre K p =
    mk K (segreVec K p.1.rep p.2.rep) (segreVec_ne_zero p.1.rep_ne_zero p.2.rep_ne_zero) := by rfl

/-- `Projectivization.segre` sends `([v], [w])` to `[segreVec K v w]` in homogeneous coordinates. -/
@[simp, grind =]
theorem segre_mk {v : σ → K} {w : τ → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    segre K (mk K v hv, mk K w hw) = mk K (segreVec K v w) (segreVec_ne_zero hv hw) := by
  obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K v hv
  obtain ⟨b, hb⟩ := exists_smul_eq_mk_rep K w hw
  rw [segre_def, mk_eq_mk_iff]
  refine ⟨a * b, ?_⟩
  rw [← ha, ← hb, Units.smul_def, Units.smul_def, Units.smul_def, Units.val_mul,
    segreVec_smul_left, segreVec_smul_right, smul_smul]

/-- `segre K (p, q)` belongs to the standard affine open `affineOpen (i₀, j₀)` if and only if
`p ∈ affineOpen i₀` and `q ∈ affineOpen j₀`. -/
@[simp, grind =]
theorem segre_mem_affineOpen_iff (p : ℙ K (σ → K)) (q : ℙ K (τ → K)) (i₀ : σ) (j₀ : τ) :
    segre K (p, q) ∈ affineOpen (i₀, j₀) ↔ p ∈ affineOpen i₀ ∧ q ∈ affineOpen j₀ := by
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  rw [segre_mk, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff,
    segreVec_apply, mul_ne_zero_iff]

variable {K}

/-- Extracting the `j₀`-th column `[(M_{i, j₀})_{i : σ}]` on `affineOpen (i₀, j₀)`. -/
noncomputable def segreColSlice (i₀ : σ) (j₀ : τ)
    (z : {z : ℙ K (σ × τ → K) // z ∈ affineOpen (i₀, j₀)}) : ℙ K (σ → K) :=
  mk K (fun i ↦ z.val.rep (i, j₀))
    (Function.ne_iff.mpr ⟨i₀, (mem_affineOpen_iff (i₀, j₀) z.val).mp z.property⟩)

/-- Extracting the `i₀`-th row `[(M_{i₀, j})_{j : τ}]` on `affineOpen (i₀, j₀)`. -/
noncomputable def segreRowSlice (i₀ : σ) (j₀ : τ)
    (z : {z : ℙ K (σ × τ → K) // z ∈ affineOpen (i₀, j₀)}) : ℙ K (τ → K) :=
  mk K (fun j ↦ z.val.rep (i₀, j))
    (Function.ne_iff.mpr ⟨j₀, (mem_affineOpen_iff (i₀, j₀) z.val).mp z.property⟩)

/-- Unfolding equation for `Projectivization.segreColSlice`. -/
theorem segreColSlice_def (i₀ : σ) (j₀ : τ) (z : {z : ℙ K (σ × τ → K) // z ∈ affineOpen (i₀, j₀)}) :
    segreColSlice i₀ j₀ z = mk K (fun i ↦ z.val.rep (i, j₀))
      (Function.ne_iff.mpr ⟨i₀, (mem_affineOpen_iff (i₀, j₀) z.val).mp z.property⟩) := by rfl

/-- Unfolding equation for `Projectivization.segreRowSlice`. -/
theorem segreRowSlice_def (i₀ : σ) (j₀ : τ) (z : {z : ℙ K (σ × τ → K) // z ∈ affineOpen (i₀, j₀)}) :
    segreRowSlice i₀ j₀ z = mk K (fun j ↦ z.val.rep (i₀, j))
      (Function.ne_iff.mpr ⟨j₀, (mem_affineOpen_iff (i₀, j₀) z.val).mp z.property⟩) := by rfl

/-- On homogeneous coordinates `M` with `M (i₀, j₀) ≠ 0`, `segreColSlice` extracts `[M (·, j₀)]`. -/
@[simp, grind =]
theorem segreColSlice_mk (i₀ : σ) (j₀ : τ) {M : σ × τ → K} (hM : M ≠ 0) (hM₀ : M (i₀, j₀) ≠ 0) :
    segreColSlice i₀ j₀ ⟨mk K M hM, (mk_mem_affineOpen_iff (i₀, j₀) M hM).mpr hM₀⟩ =
      mk K (fun i ↦ M (i, j₀)) (Function.ne_iff.mpr ⟨i₀, hM₀⟩) := by
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K M hM
  exact (segreColSlice_def i₀ j₀ _).trans
    ((mk_eq_mk_iff K _ _ _ _).mpr ⟨u, funext fun i ↦ congrFun hu (i, j₀)⟩)

/-- On homogeneous coordinates `M` with `M (i₀, j₀) ≠ 0`, `segreRowSlice` extracts `[M (i₀, ·)]`. -/
@[simp, grind =]
theorem segreRowSlice_mk (i₀ : σ) (j₀ : τ) {M : σ × τ → K} (hM : M ≠ 0) (hM₀ : M (i₀, j₀) ≠ 0) :
    segreRowSlice i₀ j₀ ⟨mk K M hM, (mk_mem_affineOpen_iff (i₀, j₀) M hM).mpr hM₀⟩ =
      mk K (fun j ↦ M (i₀, j)) (Function.ne_iff.mpr ⟨j₀, hM₀⟩) := by
  obtain ⟨u, hu⟩ := exists_smul_eq_mk_rep K M hM
  exact (segreRowSlice_def i₀ j₀ _).trans
    ((mk_eq_mk_iff K _ _ _ _).mpr ⟨u, funext fun j ↦ congrFun hu (i₀, j)⟩)

/-- On `affineOpen i₀ × affineOpen j₀`, `segreColSlice i₀ j₀` recovers the first factor `p`. -/
@[simp, grind =]
theorem segreColSlice_segre {i₀ : σ} {j₀ : τ} {p : ℙ K (σ → K)} {q : ℙ K (τ → K)}
    (hp : p ∈ affineOpen i₀) (hq : q ∈ affineOpen j₀) :
    segreColSlice i₀ j₀ ⟨segre K (p, q), (segre_mem_affineOpen_iff K p q i₀ j₀).mpr ⟨hp, hq⟩⟩ =
      p := by
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  have hvw : segreVec K v w (i₀, j₀) ≠ 0 :=
    mul_ne_zero ((mk_mem_affineOpen_iff i₀ v hv).mp hp) ((mk_mem_affineOpen_iff j₀ w hw).mp hq)
  refine (congrArg (segreColSlice i₀ j₀) (Subtype.ext (segre_mk K hv hw) :
    _ = ⟨mk K (segreVec K v w) (segreVec_ne_zero hv hw),
      (mk_mem_affineOpen_iff (i₀, j₀) _ _).mpr hvw⟩)).trans ?_
  rw [segreColSlice_mk i₀ j₀ (segreVec_ne_zero hv hw) hvw, mk_eq_mk_iff']
  exact ⟨w j₀, funext fun i ↦ mul_comm (w j₀) (v i)⟩

/-- On `affineOpen i₀ × affineOpen j₀`, `segreRowSlice i₀ j₀` recovers the second factor `q`. -/
@[simp, grind =]
theorem segreRowSlice_segre {i₀ : σ} {j₀ : τ} {p : ℙ K (σ → K)} {q : ℙ K (τ → K)}
    (hp : p ∈ affineOpen i₀) (hq : q ∈ affineOpen j₀) :
    segreRowSlice i₀ j₀ ⟨segre K (p, q), (segre_mem_affineOpen_iff K p q i₀ j₀).mpr ⟨hp, hq⟩⟩ =
      q := by
  induction p using ind with | h v hv =>
  induction q using ind with | h w hw =>
  have hvw : segreVec K v w (i₀, j₀) ≠ 0 :=
    mul_ne_zero ((mk_mem_affineOpen_iff i₀ v hv).mp hp) ((mk_mem_affineOpen_iff j₀ w hw).mp hq)
  refine (congrArg (segreRowSlice i₀ j₀) (Subtype.ext (segre_mk K hv hw) :
    _ = ⟨mk K (segreVec K v w) (segreVec_ne_zero hv hw),
      (mk_mem_affineOpen_iff (i₀, j₀) _ _).mpr hvw⟩)).trans ?_
  rw [segreRowSlice_mk i₀ j₀ (segreVec_ne_zero hv hw) hvw, mk_eq_mk_iff']
  exact ⟨v i₀, rfl⟩

/-- Combined coordinate-slice left inverse on `affineOpen i₀ × affineOpen j₀`, recovering `(p, q)`
from `segre K (p, q) ∈ affineOpen (i₀, j₀)`. -/
theorem segreSlice_segre {i₀ : σ} {j₀ : τ} {p : ℙ K (σ → K)} {q : ℙ K (τ → K)}
    (hp : p ∈ affineOpen i₀) (hq : q ∈ affineOpen j₀) :
    (segreColSlice i₀ j₀ ⟨segre K (p, q), (segre_mem_affineOpen_iff K p q i₀ j₀).mpr ⟨hp, hq⟩⟩,
      segreRowSlice i₀ j₀ ⟨segre K (p, q), (segre_mem_affineOpen_iff K p q i₀ j₀).mpr ⟨hp, hq⟩⟩) =
      (p, q) :=
  Prod.ext (segreColSlice_segre hp hq) (segreRowSlice_segre hp hq)

variable (K) in
/-- For any field `K` and arbitrary index types `σ, τ`, the coordinate Segre map
`segre K : ℙ K (σ → K) × ℙ K (τ → K) → ℙ K (σ × τ → K)` is injective. -/
theorem segre_injective : Function.Injective (segre K (σ := σ) (τ := τ)) := by
  rintro ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
  obtain ⟨i₀, hp₁⟩ := exists_mem_affineOpen p₁
  obtain ⟨j₀, hq₁⟩ := exists_mem_affineOpen q₁
  have hmem₁ : segre K (p₁, q₁) ∈ affineOpen (i₀, j₀) :=
    (segre_mem_affineOpen_iff K p₁ q₁ i₀ j₀).mpr ⟨hp₁, hq₁⟩
  have hmem₂ : segre K (p₂, q₂) ∈ affineOpen (i₀, j₀) := h ▸ hmem₁
  obtain ⟨hp₂, hq₂⟩ := (segre_mem_affineOpen_iff K p₂ q₂ i₀ j₀).mp hmem₂
  have hsub : (⟨segre K (p₁, q₁), hmem₁⟩ : {z : ℙ K (σ × τ → K) // z ∈ affineOpen (i₀, j₀)}) =
      ⟨segre K (p₂, q₂), hmem₂⟩ := Subtype.ext h
  have hslice := congrArg (fun z ↦ (segreColSlice i₀ j₀ z, segreRowSlice i₀ j₀ z)) hsub
  exact (segreSlice_segre hp₁ hq₁).symm.trans (hslice.trans (segreSlice_segre hp₂ hq₂))

end CoordSegre

/-! ### Multi-factor projective Segre embedding -/

section PiSegre

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι]
variable {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

variable (K) in
/-- The multi-factor projective Segre map
$\Sigma_{K, \iota} : \bigl(\prod_{i \in \iota} \mathbb{P}_K(V_i)\bigr) \to
\mathbb{P}_K\bigl(\bigotimes_{i \in \iota} V_i\bigr)$
sending `(fun i ↦ [v i])` to `[⨂ₜ[K] i, v i]`. -/
noncomputable def piSegre (x : ∀ i, ℙ K (V i)) : ℙ K (⨂[K] i, V i) :=
  mk K (⨂ₜ[K] i, (x i).rep)
    (PiTensorProduct.tprod_ne_zero_pi_tensor_product fun i ↦ (x i).rep_ne_zero)

/-- Definitional unfolding of `Projectivization.piSegre`. -/
theorem piSegre_def (x : ∀ i, ℙ K (V i)) :
    piSegre K x =
      mk K (⨂ₜ[K] i, (x i).rep)
        (PiTensorProduct.tprod_ne_zero_pi_tensor_product fun i ↦ (x i).rep_ne_zero) := rfl

/-- Evaluating `piSegre K` on homogeneous representatives `fun i ↦ [v i]` gives `[⨂ₜ[K] i, v i]`. -/
@[simp]
theorem piSegre_mk (v : ∀ i, V i) (hv : ∀ i, v i ≠ 0) :
    piSegre K (fun i ↦ mk K (v i) (hv i)) =
      mk K (⨂ₜ[K] i, v i) (PiTensorProduct.tprod_ne_zero_pi_tensor_product hv) := by
  rw [piSegre_def]
  choose a ha using fun i ↦ exists_smul_eq_mk_rep K (v i) (hv i)
  refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨∏ i, (a i : K), ?_⟩
  have hfun : (fun i ↦ (mk K (v i) (hv i)).rep) = fun i ↦ (a i : K) • v i :=
    funext fun i ↦ (ha i).symm
  rw [hfun, (PiTensorProduct.tprod K).map_smul_univ]; rfl

/-- Compatibility of `Projectivization.piSegre` on `Fin 2` with `Projectivization.segreTensor` via
`PiTensorProduct.finTwoEquiv`. -/
theorem map_finTwoEquiv_piSegre {W : Fin 2 → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)] (x : ∀ i : Fin 2, ℙ K (W i)) :
    map (PiTensorProduct.finTwoEquiv K W).toLinearMap
        (PiTensorProduct.finTwoEquiv K W).injective (piSegre K x) =
      segreTensor K (x 0, x 1) := by
  conv_rhs => rw [← (x 0).mk_rep, ← (x 1).mk_rep]
  rw [piSegre_def, map_mk, segreTensor_mk]
  exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [PiTensorProduct.finTwoEquiv_tprod]⟩

/-- The multi-factor projective Segre map `Projectivization.piSegre K` is injective over any field
`K` and finite index type `ι`. -/
theorem piSegre_injective : Function.Injective (piSegre K (V := V)) := by
  intro x y hxy
  rw [piSegre_def, piSegre_def, mk_eq_mk_iff'] at hxy
  obtain ⟨c, hc⟩ := hxy
  classical
  ext i₀
  have hupd :
      c • (⨂ₜ[K] i, (y i).rep) =
        ⨂ₜ[K] i, Function.update (fun j ↦ (y j).rep) i₀ (c • (y i₀).rep) i := by
    rw [(PiTensorProduct.tprod K).map_update_smul, Function.update_eq_self]; rfl
  rw [hupd] at hc
  have hscale :
      PiTensorProduct.SegreScaleEquiv K (fun i ↦ (x i).rep)
        (Function.update (fun j ↦ (y j).rep) i₀ (c • (y i₀).rep)) :=
    (PiTensorProduct.tprod_eq_tprod_iff_segreScaleEquiv
      (PiTensorProduct.mem_nonzeroFactors_iff.mpr fun i ↦ (x i).rep_ne_zero)).mp hc.symm
  obtain ⟨μ, -, hμ⟩ := hscale
  have hxi₀ := hμ i₀
  rw [Function.update_self, smul_smul] at hxi₀
  rw [← (x i₀).mk_rep, ← (y i₀).mk_rep]
  exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨μ i₀ * c, hxi₀.symm⟩

/-- A point `z : ℙ K (⨂[K] i, V i)` lies in `Set.range (piSegre K)` if and only if `z` is the
projective class of a pure tensor `⨂ₜ[K] i, v i` with all factors `v i ≠ 0`. -/
theorem mem_range_piSegre_iff {z : ℙ K (⨂[K] i, V i)} :
    z ∈ Set.range (piSegre K (V := V)) ↔
      ∃ (v : ∀ i, V i) (hv : ∀ i, v i ≠ 0),
        mk K (⨂ₜ[K] i, v i) (PiTensorProduct.tprod_ne_zero_pi_tensor_product hv) = z := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun i ↦ (x i).rep, fun i ↦ (x i).rep_ne_zero, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨fun i ↦ mk K (v i) (hv i), piSegre_mk v hv⟩

/-- Explicit pure-tensor description of `Set.range (Projectivization.piSegre K)`. -/
theorem range_piSegre :
    Set.range (piSegre K (V := V)) =
      {z | ∃ (v : ∀ i, V i) (hv : ∀ i, v i ≠ 0),
        mk K (⨂ₜ[K] i, v i) (PiTensorProduct.tprod_ne_zero_pi_tensor_product hv) = z} :=
  Set.ext fun _ ↦ mem_range_piSegre_iff

/-- Projectivization of the affine punctured pure-tensor cone: `Set.range (piSegre K)` is the exact
image under `mk' K` of the subtype `{T // T ≠ 0}` restricted to
`PiTensorProduct.puncturedSegreCone K V`. -/
theorem range_piSegre_eq_image_puncturedSegreCone :
    Set.range (piSegre K (V := V)) =
      mk' K '' {T : {T : ⨂[K] i, V i // T ≠ 0} |
        T.val ∈ PiTensorProduct.puncturedSegreCone K V} := by
  ext z
  rw [mem_range_piSegre_iff]
  simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists,
    PiTensorProduct.mem_puncturedSegreCone_iff, PiTensorProduct.mem_nonzeroFactors_iff, mk'_eq_mk]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨⨂ₜ[K] i, v i, PiTensorProduct.tprod_ne_zero_pi_tensor_product hv, ⟨v, hv, rfl⟩, rfl⟩
  · rintro ⟨T, hT, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v, hv, rfl⟩

/-- Over a nonempty finite index type `ι`, a point `z : ℙ K (⨂[K] i, V i)` lies in
`Set.range (piSegre K)` if and only if its representative `z.rep` belongs to
`PiTensorProduct.puncturedSegreCone K V`. -/
theorem mem_range_piSegre_iff_puncturedSegreCone [Nonempty ι] {z : ℙ K (⨂[K] i, V i)} :
    z ∈ Set.range (piSegre K (V := V)) ↔ z.rep ∈ PiTensorProduct.puncturedSegreCone K V := by
  rw [mem_range_piSegre_iff, PiTensorProduct.mem_puncturedSegreCone_iff]
  constructor
  · rintro ⟨v, hv, hmk⟩
    have hrep : mk K (⨂ₜ[K] i, v i) (PiTensorProduct.tprod_ne_zero_pi_tensor_product hv) =
        mk K z.rep z.rep_ne_zero := by simpa using hmk
    obtain ⟨c, hc⟩ := (mk_eq_mk_iff K _ _ _ _).mp hrep.symm
    classical
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    let w : ∀ i, V i := Function.update v i₀ ((c : K) • v i₀)
    have hw : w ∈ PiTensorProduct.NonzeroFactors V := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simpa [w] using smul_ne_zero c.ne_zero (hv i)
      · simpa [w, hi] using hv i
    refine ⟨w, hw, ?_⟩
    simpa [w, Units.smul_def] using hc
  · rintro ⟨v, hv, hrep⟩
    refine ⟨v, hv, ?_⟩
    conv_rhs => rw [← z.mk_rep]
    exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simpa using hrep.symm⟩

end PiSegre

/-! ### Matrix projective Segre embedding and $2 \times 2$ minor quadric locus -/

section MatrixSegre

/-- Over a semiring without zero divisors, the outer product `Matrix.vecMulVec u v` of two nonzero
vectors `u ≠ 0` and `v ≠ 0` is nonzero. -/
theorem vecMulVec_ne_zero {K M₁ M₂ : Type*} [Semiring K] [NoZeroDivisors K]
    {u : M₁ → K} {v : M₂ → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    Matrix.vecMulVec u v ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  intro h0
  exact mul_ne_zero hi hj (by simpa [Matrix.vecMulVec_apply] using congrFun (congrFun h0 i) j)

section ArbitraryIndex

variable {K : Type*} [Field K] {M₁ M₂ : Type*}

variable (K) in
/-- The matrix projective Segre map
$\sigma^{\mathrm{mat}}_K : \mathbb{P}_K(K^{M_1}) \times \mathbb{P}_K(K^{M_2}) \to
\mathbb{P}_K(\mathrm{Mat}_{M_1 \times M_2}(K))$
sending `([u], [v])` to the projective class `[Matrix.vecMulVec u v]` of the rank-one outer-product
matrix `(u i * v j)`. -/
def matrixSegre (x : ℙ K (M₁ → K) × ℙ K (M₂ → K)) : ℙ K (Matrix M₁ M₂ K) :=
  Projectivization.lift
    (fun u ↦ Projectivization.lift
      (fun v ↦ mk K (Matrix.vecMulVec u.val v.val) (vecMulVec_ne_zero u.property v.property))
      (by
        rintro ⟨-, hv₁⟩ ⟨v, hv⟩ t rfl
        refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨t, ?_⟩
        ext i j
        simp [Matrix.vecMulVec_apply, mul_left_comm])
      x.2)
    (by
      rintro ⟨-, hu₁⟩ ⟨u, hu⟩ s rfl
      induction x.2 using Projectivization.ind with | h v hv => ?_
      refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨s, ?_⟩
      ext i j
      simp [Matrix.vecMulVec_apply, mul_assoc])
    x.1

/-- Definitional unfolding of `Projectivization.matrixSegre`. -/
theorem matrixSegre_def (x : ℙ K (M₁ → K) × ℙ K (M₂ → K)) :
    matrixSegre K x =
      Projectivization.lift
        (fun u ↦ Projectivization.lift
          (fun v ↦ mk K (Matrix.vecMulVec u.val v.val) (vecMulVec_ne_zero u.property v.property))
          (by
            rintro ⟨-, hv₁⟩ ⟨v, hv⟩ t rfl
            refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨t, ?_⟩
            ext i j
            simp [Matrix.vecMulVec_apply, mul_left_comm])
          x.2)
        (by
          rintro ⟨-, hu₁⟩ ⟨u, hu⟩ s rfl
          induction x.2 using Projectivization.ind with | h v hv => ?_
          refine (mk_eq_mk_iff' K _ _ _ _).mpr ⟨s, ?_⟩
          ext i j
          simp [Matrix.vecMulVec_apply, mul_assoc])
        x.1 :=
  rfl

/-- On homogeneous representatives `(u, v)`, `matrixSegre K ([u], [v])` equals
`[Matrix.vecMulVec u v]`. -/
@[simp, grind =]
theorem matrixSegre_mk (u : M₁ → K) (hu : u ≠ 0) (v : M₂ → K) (hv : v ≠ 0) :
    matrixSegre K (mk K u hu, mk K v hv) =
      mk K (Matrix.vecMulVec u v) (vecMulVec_ne_zero hu hv) := rfl

/-- The matrix projective Segre map `Projectivization.matrixSegre K` is injective over any field `K`
and index types `M₁` and `M₂`. -/
theorem matrixSegre_injective :
    Function.Injective (matrixSegre K (M₁ := M₁) (M₂ := M₂)) := by
  rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ hxy
  induction x₁ using Projectivization.ind with | h u hu => ?_
  induction x₂ using Projectivization.ind with | h v hv => ?_
  induction y₁ using Projectivization.ind with | h u' hu' => ?_
  induction y₂ using Projectivization.ind with | h v' hv' => ?_
  rw [matrixSegre_mk, matrixSegre_mk, mk_eq_mk_iff'] at hxy
  obtain ⟨c, hc⟩ := hxy
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
  have hentry (i : M₁) (j : M₂) : c * (u' i * v' j) = u i * v j := by
    simpa [Matrix.vecMulVec_apply] using congrFun (congrFun hc i) j
  have hu_eq : (c * v' j₀ * (v j₀)⁻¹) • u' = u := by
    ext i
    calc (c * v' j₀ * (v j₀)⁻¹) * u' i
        = (c * (u' i * v' j₀)) * (v j₀)⁻¹ := by ring
      _ = (u i * v j₀) * (v j₀)⁻¹ := by rw [hentry i j₀]
      _ = u i := mul_inv_cancel_right₀ hj₀ (u i)
  have hv_eq : (c * u' i₀ * (u i₀)⁻¹) • v' = v := by
    ext j
    calc (c * u' i₀ * (u i₀)⁻¹) * v' j
        = (c * (u' i₀ * v' j)) * (u i₀)⁻¹ := by ring
      _ = (u i₀ * v j) * (u i₀)⁻¹ := by rw [hentry i₀ j]
      _ = v j := by rw [mul_comm (u i₀) (v j), mul_inv_cancel_right₀ hi₀]
  exact Prod.ext ((mk_eq_mk_iff' K u u' hu hu').mpr ⟨_, hu_eq⟩)
    ((mk_eq_mk_iff' K v v' hv hv').mpr ⟨_, hv_eq⟩)

/-- Determinantal $2 \times 2$ minor characterization of the matrix Segre image: for any nonzero
matrix `A : Matrix M₁ M₂ K`, `[A] ∈ Set.range (matrixSegre K)` if and only if
`A i₁ j₁ * A i₂ j₂ = A i₁ j₂ * A i₂ j₁` for all `i₁, i₂ : M₁` and `j₁, j₂ : M₂`. -/
theorem mk_mem_range_matrixSegre_iff {A : Matrix M₁ M₂ K} (hA : A ≠ 0) :
    mk K A hA ∈ Set.range (matrixSegre K) ↔
      ∀ i₁ i₂ : M₁, ∀ j₁ j₂ : M₂, A i₁ j₁ * A i₂ j₂ = A i₁ j₂ * A i₂ j₁ := by
  constructor
  · rintro ⟨⟨x₁, x₂⟩, hx⟩ i₁ i₂ j₁ j₂
    induction x₁ using Projectivization.ind with | h u hu => ?_
    induction x₂ using Projectivization.ind with | h v hv => ?_
    rw [matrixSegre_mk, mk_eq_mk_iff] at hx
    obtain ⟨c, hc⟩ := hx
    have hA_eq : A = (c : K)⁻¹ • Matrix.vecMulVec u v := by
      rw [← hc, Units.smul_def, inv_smul_smul₀ c.ne_zero]
    rw [hA_eq]
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    ring
  · intro hminor
    have hA' : ∃ i j, A i j ≠ 0 := by
      by_contra! h0
      exact hA (Matrix.ext h0)
    obtain ⟨i₀, j₀, hij₀⟩ := hA'
    let u : M₁ → K := fun i ↦ A i j₀
    let v : M₂ → K := fun j ↦ A i₀ j
    have hu : u ≠ 0 := Function.ne_iff.mpr ⟨i₀, hij₀⟩
    have hv : v ≠ 0 := Function.ne_iff.mpr ⟨j₀, hij₀⟩
    refine ⟨(mk K u hu, mk K v hv), ?_⟩
    rw [matrixSegre_mk, mk_eq_mk_iff']
    refine ⟨A i₀ j₀, ?_⟩
    ext i j
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, u, v]
    rw [hminor i₀ i j₀ j, mul_comm]

end ArbitraryIndex

section FlattenedQuadrics

/-- The canonical flattening `R`-linear equivalence
`Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (m * n) → R)` induced by `finProdFinEquiv` sending `(i, j)` to
`n * i + j`. -/
def matrixFlattenLinearEquiv (R : Type*) [Semiring R] (m n : ℕ) :
    Matrix (Fin m) (Fin n) R ≃ₗ[R] (Fin (m * n) → R) where
  toFun A k := A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  invFun z := Matrix.of fun i j ↦ z (finProdFinEquiv (i, j))
  left_inv A := Matrix.ext fun i j ↦
    congrArg (fun p : Fin m × Fin n ↦ A p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))
  right_inv z := funext fun k ↦ congrArg z (finProdFinEquiv.apply_symm_apply k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional evaluation formula for `Projectivization.matrixFlattenLinearEquiv`. -/
theorem matrixFlattenLinearEquiv_def (R : Type*) [Semiring R] (m n : ℕ)
    (A : Matrix (Fin m) (Fin n) R) :
    matrixFlattenLinearEquiv R m n A =
      fun k ↦ A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := rfl

/-- Evaluating `matrixFlattenLinearEquiv R m n A` at `finProdFinEquiv p` returns `A p.1 p.2`. -/
@[simp, grind =]
theorem matrixFlattenLinearEquiv_apply_finProdFinEquiv {R : Type*} [Semiring R] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (p : Fin m × Fin n) :
    matrixFlattenLinearEquiv R m n A (finProdFinEquiv p) = A p.1 p.2 :=
  congrArg (fun q : Fin m × Fin n ↦ A q.1 q.2) (finProdFinEquiv.symm_apply_apply p)

/-- Evaluating the inverse `(matrixFlattenLinearEquiv R m n).symm z` at `(i, j)` returns
`z (finProdFinEquiv (i, j))`. -/
@[simp, grind =]
theorem matrixFlattenLinearEquiv_symm_apply {R : Type*} [Semiring R] {m n : ℕ}
    (z : Fin (m * n) → R) (i : Fin m) (j : Fin n) :
    (matrixFlattenLinearEquiv R m n).symm z i j = z (finProdFinEquiv (i, j)) := rfl

/-- The homogeneous Segre $2 \times 2$ minor quadric
$Q_{i_1, i_2, j_1, j_2}(Z) = Z_{\langle i_1, j_1 \rangle} Z_{\langle i_2, j_2 \rangle}
- Z_{\langle i_1, j_2 \rangle} Z_{\langle i_2, j_1 \rangle}$ in `MvPolynomial (Fin (m * n)) K`
under the flattening bijection `finProdFinEquiv`. -/
noncomputable def segreMinorQuadric (K : Type*) [CommRing K] (m n : ℕ)
    (q : (Fin m × Fin m) × (Fin n × Fin n)) : MvPolynomial (Fin (m * n)) K :=
  MvPolynomial.X (finProdFinEquiv (q.1.1, q.2.1)) *
      MvPolynomial.X (finProdFinEquiv (q.1.2, q.2.2)) -
    MvPolynomial.X (finProdFinEquiv (q.1.1, q.2.2)) *
      MvPolynomial.X (finProdFinEquiv (q.1.2, q.2.1))

/-- Definitional unfolding of `Projectivization.segreMinorQuadric`. -/
theorem segreMinorQuadric_def (K : Type*) [CommRing K] (m n : ℕ)
    (q : (Fin m × Fin m) × (Fin n × Fin n)) :
    segreMinorQuadric K m n q =
      MvPolynomial.X (finProdFinEquiv (q.1.1, q.2.1)) *
          MvPolynomial.X (finProdFinEquiv (q.1.2, q.2.2)) -
        MvPolynomial.X (finProdFinEquiv (q.1.1, q.2.2)) *
          MvPolynomial.X (finProdFinEquiv (q.1.2, q.2.1)) := rfl

/-- Every `segreMinorQuadric K m n q` is a homogeneous polynomial of degree `2`. -/
theorem isHomogeneous_segreMinorQuadric (K : Type*) [CommRing K] (m n : ℕ)
    (q : (Fin m × Fin m) × (Fin n × Fin n)) :
    (segreMinorQuadric K m n q).IsHomogeneous 2 :=
  ((isHomogeneous_X K _).mul (isHomogeneous_X K _)).sub
    ((isHomogeneous_X K _).mul (isHomogeneous_X K _))

/-- Evaluating `segreMinorQuadric K m n q` at `z` yields the corresponding `2 × 2` determinant. -/
@[simp, grind =]
theorem eval_segreMinorQuadric {K : Type*} [CommRing K] {m n : ℕ}
    (q : (Fin m × Fin m) × (Fin n × Fin n)) (z : Fin (m * n) → K) :
    eval z (segreMinorQuadric K m n q) =
      z (finProdFinEquiv (q.1.1, q.2.1)) * z (finProdFinEquiv (q.1.2, q.2.2)) -
        z (finProdFinEquiv (q.1.1, q.2.2)) * z (finProdFinEquiv (q.1.2, q.2.1)) := by
  simp [segreMinorQuadric]

/-- Transporting `Set.range (matrixSegre K)` along `matrixFlattenLinearEquiv K m n` identifies the
flattened matrix Segre variety in `ℙ K (Fin (m * n) → K)` with the projective zero locus of the
family `segreMinorQuadric K m n` of all $2 \times 2$ minor quadrics. -/
theorem image_map_matrixFlatten_range_matrixSegre (K : Type*) [Field K] (m n : ℕ) :
    map (matrixFlattenLinearEquiv K m n).toLinearMap
        (matrixFlattenLinearEquiv K m n).injective ''
      Set.range (matrixSegre K (M₁ := Fin m) (M₂ := Fin n)) =
    zeroLocus (segreMinorQuadric K m n) := by
  ext y
  induction y using Projectivization.ind with | h z hz => ?_
  let e := matrixFlattenLinearEquiv K m n
  have hsymm_ne : e.symm z ≠ 0 := (map_ne_zero_iff e.symm e.symm.injective).mpr hz
  have hmap_symm :
      map e.toLinearMap e.injective (mk K (e.symm z) hsymm_ne) = mk K z hz := by
    rw [map_mk]
    exact (mk_eq_mk_iff' K _ _ _ _).mpr ⟨1, by simp [e]⟩
  rw [← hmap_symm, (map_injective e.toLinearMap e.injective).mem_set_image, hmap_symm,
    mk_mem_range_matrixSegre_iff hsymm_ne,
    mk_mem_zeroLocus_iff (isHomogeneous_segreMinorQuadric K m n)]
  simp only [e, Prod.forall, eval_segreMinorQuadric, matrixFlattenLinearEquiv_symm_apply,
    sub_eq_zero]

/-- Explicit rank-two $m \times n$ matrix witness $E_{0, 0} + E_{1, 1}$ when `2 ≤ m` and `2 ≤ n`. -/
def rankTwoMatrixWitness (K : Type*) [Semiring K] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    Matrix (Fin m) (Fin n) K :=
  Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
    Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1

/-- Definitional unfolding of `Projectivization.rankTwoMatrixWitness`. -/
theorem rankTwoMatrixWitness_def (K : Type*) [Semiring K] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    rankTwoMatrixWitness K hm hn =
      Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1 +
        Matrix.single ⟨1, by omega⟩ ⟨1, by omega⟩ 1 := rfl

/-- Over any nontrivial semiring `K`, `rankTwoMatrixWitness K hm hn` is nonzero because its `(0, 0)`
entry equals `1`. -/
theorem rankTwoMatrixWitness_ne_zero {K : Type*} [Semiring K] [Nontrivial K]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    rankTwoMatrixWitness K hm hn ≠ 0 := by
  intro h0
  have h00 := congrFun (congrFun h0 ⟨0, by omega⟩) ⟨0, by omega⟩
  simp [rankTwoMatrixWitness, Fin.ext_iff] at h00

/-- Whenever `2 ≤ m` and `2 ≤ n` over a field `K`, the projective point of the rank-two matrix
$E_{0, 0} + E_{1, 1}$ lies outside `Set.range (matrixSegre K)`. -/
theorem mk_rankTwoMatrixWitness_notMem_range_matrixSegre (K : Type*) [Field K]
    {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) :
    mk K (rankTwoMatrixWitness K hm hn) (rankTwoMatrixWitness_ne_zero hm hn) ∉
      Set.range (matrixSegre K) := by
  rw [mk_mem_range_matrixSegre_iff]
  intro hminor
  have hdet := hminor ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
  simp [rankTwoMatrixWitness, Fin.ext_iff] at hdet

end FlattenedQuadrics

/-! ### Concrete `ℚ` non-vacuity and non-tautology witnesses -/

section NonVacuityWitnesses

/-- Concrete positive witness over `ℚ` on the nontrivial projective space `ℙ ℚ (Fin 4 → ℚ)` lying
in `zeroLocus (segreMinorQuadric ℚ 2 2)`. -/
theorem exists_nontrivial_mem_zeroLocus_segreMinorQuadric :
    ∃ x : ℙ ℚ (Fin (2 * 2) → ℚ),
      Nontrivial (ℙ ℚ (Fin (2 * 2) → ℚ)) ∧ x ∈ zeroLocus (segreMinorQuadric ℚ 2 2) := by
  let u : Fin 2 → ℚ := ![1, 2]
  let v : Fin 2 → ℚ := ![3, 5]
  have hu : u ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [u]⟩
  have hv : v ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [v]⟩
  let e := matrixFlattenLinearEquiv ℚ 2 2
  refine ⟨map e.toLinearMap e.injective (matrixSegre ℚ (mk ℚ u hu, mk ℚ v hv)), inferInstance, ?_⟩
  rw [← image_map_matrixFlatten_range_matrixSegre]
  exact Set.mem_image_of_mem _ (Set.mem_range_self _)

/-- Concrete negative witness over `ℚ` on the nontrivial projective space `ℙ ℚ (Fin 4 → ℚ)` outside
`zeroLocus (segreMinorQuadric ℚ 2 2)`. -/
theorem exists_nontrivial_notMem_zeroLocus_segreMinorQuadric :
    ∃ x : ℙ ℚ (Fin (2 * 2) → ℚ),
      Nontrivial (ℙ ℚ (Fin (2 * 2) → ℚ)) ∧ x ∉ zeroLocus (segreMinorQuadric ℚ 2 2) := by
  have hm : 2 ≤ 2 := le_rfl
  let e := matrixFlattenLinearEquiv ℚ 2 2
  let y := mk ℚ (rankTwoMatrixWitness ℚ hm hm) (rankTwoMatrixWitness_ne_zero hm hm)
  refine ⟨map e.toLinearMap e.injective y, inferInstance, ?_⟩
  rw [← image_map_matrixFlatten_range_matrixSegre,
    (map_injective e.toLinearMap e.injective).mem_set_image]
  exact mk_rankTwoMatrixWitness_notMem_range_matrixSegre ℚ hm hm

/-- Concrete positive witness over `ℚ` on `ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ)` belonging to
`Set.range (matrixSegre ℚ)`. -/
theorem exists_nontrivial_mem_range_matrixSegre :
    ∃ x : ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      Nontrivial (ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ∧ x ∈ Set.range (matrixSegre ℚ) := by
  let e := (matrixFlattenLinearEquiv ℚ 2 2).symm
  have hnt : Nontrivial (ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
    (map_injective e.toLinearMap e.injective).nontrivial
  let u : Fin 2 → ℚ := ![1, 2]
  let v : Fin 2 → ℚ := ![3, 5]
  have hu : u ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [u]⟩
  have hv : v ≠ 0 := Function.ne_iff.mpr ⟨0, by simp [v]⟩
  exact ⟨matrixSegre ℚ (mk ℚ u hu, mk ℚ v hv), hnt, Set.mem_range_self _⟩

/-- Concrete negative witness over `ℚ` on `ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ)` outside
`Set.range (matrixSegre ℚ)` given by `E_{0, 0} + E_{1, 1}`. -/
theorem exists_nontrivial_notMem_range_matrixSegre :
    ∃ x : ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ),
      Nontrivial (ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ)) ∧ x ∉ Set.range (matrixSegre ℚ) := by
  let e := (matrixFlattenLinearEquiv ℚ 2 2).symm
  have hnt : Nontrivial (ℙ ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
    (map_injective e.toLinearMap e.injective).nontrivial
  have hm : 2 ≤ 2 := le_rfl
  exact ⟨mk ℚ (rankTwoMatrixWitness ℚ hm hm) (rankTwoMatrixWitness_ne_zero hm hm), hnt,
    mk_rankTwoMatrixWitness_notMem_range_matrixSegre ℚ hm hm⟩

end NonVacuityWitnesses

end MatrixSegre

end Projectivization
