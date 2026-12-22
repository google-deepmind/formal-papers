module

public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Plücker Coordinates, Rational Convex Hulls, and Common Flag Bases

Linear-algebraic foundations for Kempf's optimal flag and GIT semistability:

1. **Compound matrices & Cauchy–Binet**: `compoundMatrix s A`, `pluckerVec B`, `kronMatrix A B`,
   `blockDiagMat hn M`, and `det_of_blockUpperTriangular`.
2. **Closest point in rational convex hulls**: purely algebraic existence, uniqueness, and
   variational separation of the closest point to `0` in `qConvHull S ⊆ (ι → ℚ)`, yielding
   integer separating functionals (`exists_int_sep_of_zero_not_mem_qConvHull`).
3. **Common adapted basis for two flags**: double-refinement construction
   (`exists_common_adapted_basis`) for any pair of flags in `Fin n → F`.

## Main declarations

In `TauCeti.AlgebraicGeometry.KempfFlag`:

* `PluckerIdx`, `PluckerIdx.emb`, `compoundMatrix`, `pluckerVec`,
  `compoundMatrix_mulVec_pluckerVec`, `pluckerVec_ne_zero_of_injective_mulVec`
* `kronMatrix`, `det_kronMatrix`, `blockEquiv`, `blockDiagMat`, `diagBlock`,
  `det_of_blockUpperTriangular`, `det_blockDiagMat`
* `qDot`, `qNormSq`, `qDot_sq_le`, `qDot_sq_eq_iff`, `qConvHull`, `qAffHull`,
  `exists_closest_point_qConvHull`, `exists_int_sep_of_zero_not_mem_qConvHull`
* `Flag`, `exists_common_adapted_basis`, `standardFlagRatTwo`,
  `ones_mem_qConvHull_singleton_ones`, `zero_not_mem_qConvHull_singleton_ones`
-/

@[expose] public section

open scoped BigOperators Matrix

namespace TauCeti.AlgebraicGeometry.KempfFlag

/-! ### Section 1: Plücker Coordinates, Compound Matrices, Kronecker Products, and Blocks -/

/-- Index type for `s`-element Plücker coordinates inside `Fin N`. -/
abbrev PluckerIdx (N s : ℕ) : Type := {I : Finset (Fin N) // I.card = s}

/-- Strictly increasing enumeration of the `s` elements of a Plücker index. -/
def PluckerIdx.emb {N s : ℕ} (I : PluckerIdx N s) : Fin s ↪o Fin N :=
  I.val.orderEmbOfFin I.property

/-- The range of `I.emb` is the underlying finset `I.1` coerced to `Set (Fin N)`. -/
@[simp]
lemma PluckerIdx.range_emb {N s : ℕ} (I : PluckerIdx N s) :
    Set.range I.emb = (I.val : Set (Fin N)) :=
  Finset.range_orderEmbOfFin I.val I.property

/-- Every value `I.emb k` belongs to the underlying finset `I.1`. -/
lemma PluckerIdx.emb_mem {N s : ℕ} (I : PluckerIdx N s) (k : Fin s) : I.emb k ∈ I.val := by
  have h : I.emb k ∈ Set.range I.emb := ⟨k, rfl⟩
  rwa [PluckerIdx.range_emb] at h

/-- The `s`-th compound matrix of an `N × N` matrix `A`. -/
def compoundMatrix {R : Type*} [CommRing R] {N : ℕ} (s : ℕ) (A : Matrix (Fin N) (Fin N) R) :
    Matrix (PluckerIdx N s) (PluckerIdx N s) R :=
  fun I J ↦ (A.submatrix I.emb J.emb).det

/-- The Plücker vector of an `N × s` matrix `B`, recording all `s × s` minors. -/
def pluckerVec {R : Type*} [CommRing R] {N s : ℕ} (B : Matrix (Fin N) (Fin s) R) :
    PluckerIdx N s → R :=
  fun I ↦ (B.submatrix I.emb id).det

private lemma cauchyBinet_core {R : Type*} [CommRing R] {N s : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin N) (Fin s) R) (I : PluckerIdx N s) :
    ((A * B).submatrix I.emb id).det =
      ∑ K : PluckerIdx N s, compoundMatrix s A I K * (B.submatrix K.emb id).det := by
  classical
  have h1 : ((A * B).submatrix I.emb id).det =
      ∑ f : Fin s → Fin N,
        (∏ k : Fin s, A (I.emb k) (f k)) * (B.submatrix f id).det := by
    rw [Matrix.det_apply']
    have hprod : ∀ σ : Equiv.Perm (Fin s),
        ∏ k : Fin s, (A * B) (I.emb (σ k)) k =
          ∑ f : Fin s → Fin N, ∏ k : Fin s, A (I.emb (σ k)) (f k) * B (f k) k := by
      intro σ
      simp_rw [Matrix.mul_apply, Fintype.prod_sum]
    simp_rw [Matrix.submatrix_apply, id_eq, hprod, Finset.mul_sum]
    have hreidx : ∀ σ : Equiv.Perm (Fin s),
        ∑ f : Fin s → Fin N,
          ((Equiv.Perm.sign σ : ℤ) : R) * ∏ k : Fin s, (A (I.emb (σ k)) (f k) * B (f k) k) =
        ∑ f : Fin s → Fin N,
          ((Equiv.Perm.sign σ : ℤ) : R) *
            ((∏ k : Fin s, A (I.emb k) (f k)) * (∏ k : Fin s, B (f (σ k)) k)) := by
      intro σ
      refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin N))) _ _ fun f ↦ ?_
      congr 1
      rw [Finset.prod_mul_distrib]
      congr 1
      · refine Fintype.prod_equiv σ _ _ fun k ↦ ?_
        simp
      · refine Finset.prod_congr rfl fun k _ ↦ ?_
        simp
    simp_rw [hreidx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Matrix.submatrix_apply, id_eq]
    ring
  rw [h1]
  have hzero : ∀ f : Fin s → Fin N, ¬Function.Injective f →
      (∏ k : Fin s, A (I.emb k) (f k)) * (B.submatrix f id).det = 0 := by
    intro f hf
    rw [Function.Injective] at hf
    push Not at hf
    obtain ⟨k₁, k₂, hfk, hne⟩ := hf
    have hdet : (B.submatrix f id).det = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext j; simp [hfk])
    rw [hdet, mul_zero]
  rw [← Finset.sum_filter_of_ne (p := fun f ↦ Function.Injective f)
    (fun f _ hne ↦ by by_contra hni; exact hne (hzero f hni))]
  let pairToFun : PluckerIdx N s × Equiv.Perm (Fin s) → Fin s → Fin N :=
    fun p k ↦ p.1.emb (p.2 k)
  have hpair_inj : Function.Injective pairToFun := by
    rintro ⟨K₁, τ₁⟩ ⟨K₂, τ₂⟩ h
    have hfun : ∀ k, K₁.emb (τ₁ k) = K₂.emb (τ₂ k) := congrFun h
    have himg : K₁.val = K₂.val := by
      ext x
      have h1' : x ∈ K₁.val ↔ ∃ k, K₁.emb (τ₁ k) = x := by
        constructor
        · intro hx
          have : x ∈ Set.range K₁.emb := by rw [PluckerIdx.range_emb]; exact hx
          obtain ⟨j, rfl⟩ := this
          exact ⟨τ₁.symm j, by simp⟩
        · rintro ⟨k, rfl⟩; exact K₁.emb_mem _
      have h2' : x ∈ K₂.val ↔ ∃ k, K₂.emb (τ₂ k) = x := by
        constructor
        · intro hx
          have : x ∈ Set.range K₂.emb := by rw [PluckerIdx.range_emb]; exact hx
          obtain ⟨j, rfl⟩ := this
          exact ⟨τ₂.symm j, by simp⟩
        · rintro ⟨k, rfl⟩; exact K₂.emb_mem _
      rw [h1', h2']
      simp_rw [hfun]
    have hK : K₁ = K₂ := Subtype.ext himg
    subst hK
    have hτ : τ₁ = τ₂ := by
      ext k
      exact congrArg Fin.val (K₁.emb.injective (hfun k))
    simp [hτ]
  have hmem : ∀ p : PluckerIdx N s × Equiv.Perm (Fin s),
      pairToFun p ∈ Finset.univ.filter (fun f : Fin s → Fin N ↦ Function.Injective f) := by
    intro p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact p.1.emb.injective.comp p.2.injective
  have hsurj : ∀ f ∈ Finset.univ.filter (fun f : Fin s → Fin N ↦ Function.Injective f),
      ∃ p : PluckerIdx N s × Equiv.Perm (Fin s), pairToFun p = f := by
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let K : PluckerIdx N s := ⟨Finset.univ.image f, by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
    have hmemK : ∀ k : Fin s, f k ∈ Set.range K.emb := by
      intro k
      rw [PluckerIdx.range_emb]
      exact Finset.mem_image_of_mem f (Finset.mem_univ k)
    let τfun : Fin s → Fin s := fun k ↦ Classical.choose (hmemK k)
    have hτspec : ∀ k, K.emb (τfun k) = f k := fun k ↦ Classical.choose_spec (hmemK k)
    have hτinj : Function.Injective τfun := by
      intro a b hab
      exact hf (by rw [← hτspec a, ← hτspec b, hab])
    let τ : Equiv.Perm (Fin s) :=
      Equiv.ofBijective τfun (Finite.injective_iff_bijective.mp hτinj)
    exact ⟨(K, τ), funext hτspec⟩
  have hbij := Finset.sum_bij (s := (Finset.univ : Finset (PluckerIdx N s × Equiv.Perm (Fin s))))
    (t := Finset.univ.filter (fun f : Fin s → Fin N ↦ Function.Injective f))
    (f := fun p ↦ (∏ k : Fin s, A (I.emb k) (pairToFun p k)) *
      (B.submatrix (pairToFun p) id).det)
    (g := fun f ↦ (∏ k : Fin s, A (I.emb k) (f k)) * (B.submatrix f id).det)
    (fun p _ ↦ pairToFun p) (fun p _ ↦ hmem p) (fun _ _ _ _ h ↦ hpair_inj h)
    (fun f hf ↦ by obtain ⟨p, hp⟩ := hsurj f hf; exact ⟨p, Finset.mem_univ _, hp⟩)
    (fun _ _ ↦ rfl)
  rw [← hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun K _ ↦ ?_
  simp only [compoundMatrix]
  rw [← Matrix.det_transpose (A.submatrix I.emb K.emb), Matrix.det_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hsub : B.submatrix (pairToFun (K, τ)) id = (B.submatrix K.emb id).submatrix τ id := rfl
  rw [hsub, Matrix.det_permute]
  simp only [Units.smul_def, zsmul_eq_mul, pairToFun, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  ring

/-- Cauchy–Binet formula on Plücker vectors:
`compoundMatrix s A *ᵥ pluckerVec B = pluckerVec (A * B)`. -/
theorem compoundMatrix_mulVec_pluckerVec {R : Type*} [CommRing R] {N s : ℕ}
    (A : Matrix (Fin N) (Fin N) R) (B : Matrix (Fin N) (Fin s) R) :
    (compoundMatrix s A).mulVec (pluckerVec B) = pluckerVec (A * B) := by
  funext I
  exact (cauchyBinet_core A B I).symm

/-- Right-multiplying `B` by an `s × s` matrix `U` scales its Plücker vector by `det U`. -/
theorem pluckerVec_mul {R : Type*} [CommRing R] {N s : ℕ}
    (B : Matrix (Fin N) (Fin s) R) (U : Matrix (Fin s) (Fin s) R) :
    pluckerVec (B * U) = U.det • pluckerVec B := by
  funext I
  change ((B * U).submatrix I.emb id).det = U.det * (B.submatrix I.emb id).det
  have h : (B * U).submatrix I.emb id = B.submatrix I.emb id * U := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, Matrix.det_mul, mul_comm]

/-- Multiplicativity of compound matrices (Cauchy–Binet):
`compoundMatrix s (A * B) = compoundMatrix s A * compoundMatrix s B`. -/
@[simp]
theorem compoundMatrix_mul {R : Type*} [CommRing R] {N : ℕ} (s : ℕ)
    (A B : Matrix (Fin N) (Fin N) R) :
    compoundMatrix s (A * B) = compoundMatrix s A * compoundMatrix s B := by
  ext I J
  have hAB : (A * B).submatrix I.emb J.emb = (A * B.submatrix id J.emb).submatrix I.emb id := by
    ext i j
    simp [Matrix.mul_apply]
  change ((A * B).submatrix I.emb J.emb).det =
    ∑ K : PluckerIdx N s, compoundMatrix s A I K * compoundMatrix s B K J
  rw [hAB, cauchyBinet_core]
  rfl

/-- The compound matrix of the identity matrix is the identity matrix. -/
@[simp]
theorem compoundMatrix_one {R : Type*} [CommRing R] {N : ℕ} (s : ℕ) :
    compoundMatrix s (1 : Matrix (Fin N) (Fin N) R) = 1 := by
  classical
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    simp only [compoundMatrix, Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin N) (Fin N) R).submatrix I.emb I.emb = 1 := by
      ext i j
      simp [Matrix.one_apply, I.emb.injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · simp only [compoundMatrix, Matrix.one_apply_ne hIJ]
    have hne : I.val ≠ J.val := fun h ↦ hIJ (Subtype.ext h)
    have hnot : ¬ I.val ⊆ J.val := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.property, J.property]))
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hnot
    have hxrange : x ∈ Set.range I.emb := by rw [PluckerIdx.range_emb]; exact hxI
    obtain ⟨i₀, rfl⟩ := hxrange
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    exact absurd (heq ▸ J.emb_mem j) hxJ

/-- Compound matrix of a diagonal matrix is diagonal with products over `I`. -/
@[simp]
theorem compoundMatrix_diagonal {R : Type*} [CommRing R] {N : ℕ} (s : ℕ) (d : Fin N → R) :
    compoundMatrix s (Matrix.diagonal d) =
      Matrix.diagonal (fun I : PluckerIdx N s ↦ ∏ x ∈ I.val, d x) := by
  classical
  ext I J
  by_cases hIJ : I = J
  · subst hIJ
    simp only [compoundMatrix, Matrix.diagonal_apply_eq]
    have hsub : (Matrix.diagonal d).submatrix I.emb I.emb = Matrix.diagonal (d ∘ I.emb) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, I.emb.injective.ne hij]
    rw [hsub, Matrix.det_diagonal]
    have hinj : Set.InjOn I.emb (Finset.univ : Finset (Fin s)) :=
      fun _ _ _ _ h ↦ I.emb.injective h
    have himg : Finset.univ.image I.emb = I.val := by
      ext x
      constructor
      · intro hx
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
        exact I.emb_mem k
      · intro hx
        have hmem : x ∈ Set.range I.emb := by rw [PluckerIdx.range_emb]; exact hx
        obtain ⟨k, rfl⟩ := hmem
        exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    rw [← himg, Finset.prod_image hinj]
    rfl
  · simp only [compoundMatrix, Matrix.diagonal_apply_ne _ hIJ]
    have hne : I.val ≠ J.val := fun h ↦ hIJ (Subtype.ext h)
    have hnot : ¬ I.val ⊆ J.val := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.property, J.property]))
    obtain ⟨x, hxI, hxJ⟩ := Finset.not_subset.mp hnot
    have hxrange : x ∈ Set.range I.emb := by rw [PluckerIdx.range_emb]; exact hxI
    obtain ⟨i₀, rfl⟩ := hxrange
    refine Matrix.det_eq_zero_of_row_eq_zero i₀ fun j ↦ ?_
    simp only [Matrix.submatrix_apply, Matrix.diagonal_apply]
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    exact absurd (heq ▸ J.emb_mem j) hxJ

/-- Compound matrices commute with ring homomorphisms. -/
theorem compoundMatrix_map {R S : Type*} [CommRing R] [CommRing S] {N : ℕ} (s : ℕ)
    (f : R →+* S) (A : Matrix (Fin N) (Fin N) R) :
    (compoundMatrix s A).map f = compoundMatrix s (A.map f) := by
  ext I J
  simp only [Matrix.map_apply, compoundMatrix]
  rw [RingHom.map_det]
  rfl

/-- Plücker vectors commute with ring homomorphisms. -/
theorem pluckerVec_map {R S : Type*} [CommRing R] [CommRing S] {N s : ℕ}
    (f : R →+* S) (B : Matrix (Fin N) (Fin s) R) :
    f ∘ pluckerVec B = pluckerVec (B.map f) := by
  funext I
  simp only [Function.comp_apply, pluckerVec]
  rw [RingHom.map_det]
  rfl

/-- If `B : Matrix (Fin N) (Fin s) K` has linearly independent columns (injective `mulVec`),
its Plücker vector is nonzero. -/
theorem pluckerVec_ne_zero_of_injective_mulVec {K : Type*} [Field K] {N s : ℕ}
    {B : Matrix (Fin N) (Fin s) K} (hB : Function.Injective B.mulVec) :
    pluckerVec B ≠ 0 := by
  classical
  have hspan : Submodule.span K (Set.range fun i : Fin N ↦ B i) = ⊤ := by
    by_contra htop
    have hlt : Submodule.span K (Set.range fun i : Fin N ↦ B i) < ⊤ := lt_top_iff_ne_top.mpr htop
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ hlt
    let v : Fin s → K := fun j ↦ φ (Pi.single j 1)
    have hv0 : v ≠ 0 := by
      intro hv
      have hvj : ∀ j : Fin s, φ (Pi.single j 1) = 0 := congrFun hv
      apply hφ0
      apply LinearMap.ext
      intro x
      have hx : x = ∑ j : Fin s, x j • Pi.single j (1 : K) := by
        ext k; simp [Pi.single_apply]
      rw [hx, map_sum]
      simp [hvj]
    have hBv : B.mulVec v = 0 := by
      ext i
      have hi : B i ∈ Submodule.span K (Set.range fun r : Fin N ↦ B r) :=
        Submodule.subset_span ⟨i, rfl⟩
      have hker : φ (B i) = 0 := hφ hi
      have hBi : B i = ∑ j : Fin s, B i j • Pi.single j (1 : K) := by
        ext k; simp [Pi.single_apply]
      rw [hBi, map_sum] at hker
      simpa [Matrix.mulVec, dotProduct, v] using hker
    exact hv0 (hB (hBv.trans (Matrix.mulVec_zero B).symm))
  obtain ⟨S, hS_sub, hS_span, hS_lin⟩ := exists_linearIndependent K (Set.range fun i : Fin N ↦ B i)
  have hS_top : Submodule.span K S = ⊤ := by rw [hS_span, hspan]
  have hS_fin : S.Finite := Set.Finite.subset (Set.finite_range _) hS_sub
  let Sfin : Finset (Fin s → K) := hS_fin.toFinset
  have hSfin_coe : (Sfin : Set (Fin s → K)) = S := hS_fin.coe_toFinset
  have hSfin_lin : LinearIndependent K (fun v : Sfin ↦ (v : Fin s → K)) := by
    let eS : Sfin → S := fun v ↦ ⟨v.val, hS_fin.mem_toFinset.mp v.property⟩
    have heS : Function.Injective eS := fun a b h ↦
      Subtype.ext (congrArg (fun x : S ↦ (x : Fin s → K)) h)
    exact hS_lin.comp eS heS
  have hSfin_span : ⊤ ≤ Submodule.span K (Set.range fun v : Sfin ↦ (v : Fin s → K)) := by
    rw [Subtype.range_coe_subtype, Finset.setOfPred_mem, hSfin_coe, hS_top]
  let b : Module.Basis Sfin K (Fin s → K) := Module.Basis.mk hSfin_lin hSfin_span
  have hcardS : Sfin.card = s := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun, Fintype.card_coe] at h1
    exact h1.symm
  have hex : ∀ v ∈ Sfin, ∃ i : Fin N, B i = v := fun v hv ↦ hS_sub (hS_fin.mem_toFinset.mp hv)
  let pickSub : Sfin → Fin N := fun v ↦ Classical.choose (hex v.val v.property)
  have hpick_spec : ∀ v : Sfin, B (pickSub v) = v.val :=
    fun v ↦ Classical.choose_spec (hex v.val v.property)
  have hpick_inj : Function.Injective pickSub := by
    intro u v huv
    apply Subtype.ext
    rw [← hpick_spec u, ← hpick_spec v, huv]
  let I : PluckerIdx N s := ⟨Finset.univ.image pickSub, by
    rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe, hcardS]⟩
  intro hzero
  have hdet0 : (B.submatrix I.emb id).det = 0 := congrFun hzero I
  have hrows_lin : LinearIndependent K (B.submatrix I.emb id).row := by
    have hmap : ∀ k : Fin s, ∃ v : S, B (I.emb k) = v.val := by
      intro k
      have hk : I.emb k ∈ I.val := I.emb_mem k
      simp only [I, Finset.mem_image, Finset.mem_univ, true_and] at hk
      obtain ⟨v, hv⟩ := hk
      exact ⟨⟨v.val, hS_fin.mem_toFinset.mp v.property⟩, by rw [← hv, hpick_spec]⟩
    let φ : Fin s → S := fun k ↦ Classical.choose (hmap k)
    have hφ_spec : ∀ k, B (I.emb k) = (φ k).val := fun k ↦ Classical.choose_spec (hmap k)
    have hφ_inj : Function.Injective φ := by
      intro a b hab
      have hBa : B (I.emb a) = B (I.emb b) := by rw [hφ_spec a, hφ_spec b, hab]
      have ha : I.emb a ∈ I.val := I.emb_mem a
      have hb : I.emb b ∈ I.val := I.emb_mem b
      simp only [I, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
      obtain ⟨u, hu⟩ := ha
      obtain ⟨v, hv⟩ := hb
      have huv : u = v := by
        apply Subtype.ext
        rw [← hpick_spec u, ← hpick_spec v, hu, hv, hBa]
      exact I.emb.injective (by rw [← hu, ← hv, huv])
    have heq : (B.submatrix I.emb id).row = (fun v : S ↦ (v : Fin s → K)) ∘ φ := by
      funext k; ext j; exact congrFun (hφ_spec k) j
    rw [heq]
    exact hS_lin.comp φ hφ_inj
  have hdet_ne : (B.submatrix I.emb id).det ≠ 0 := by
    rw [Matrix.linearIndependent_row_iff_isUnit] at hrows_lin
    exact isUnit_iff_ne_zero.mp (Matrix.isUnit_iff_isUnit_det _ |>.mp hrows_lin)
  exact hdet_ne hdet0

/-- Kronecker product of an `r₁ × r₁` matrix and an `r₂ × r₂` matrix, indexed by `Fin (r₁ * r₂)`. -/
def kronMatrix {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin r₁) R) (B : Matrix (Fin r₂) (Fin r₂) R) :
    Matrix (Fin (r₁ * r₂)) (Fin (r₁ * r₂)) R :=
  fun i j ↦
    A (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1 *
      B (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- The Kronecker product of two identity matrices is the identity matrix. -/
@[simp]
theorem kronMatrix_one {R : Type*} [CommRing R] {r₁ r₂ : ℕ} :
    kronMatrix (1 : Matrix (Fin r₁) (Fin r₁) R) (1 : Matrix (Fin r₂) (Fin r₂) R) = 1 := by
  ext i j
  simp only [kronMatrix, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · have hpair : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      finProdFinEquiv.symm.injective.ne h
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 ↦
        hpair (Prod.ext h1 h2)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h1), zero_mul]

/-- Mixed-product identity for Kronecker products of square matrices. -/
@[simp]
theorem kronMatrix_mul {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (A₁ A₂ : Matrix (Fin r₁) (Fin r₁) R) (B₁ B₂ : Matrix (Fin r₂) (Fin r₂) R) :
    kronMatrix (A₁ * A₂) (B₁ * B₂) = kronMatrix A₁ B₁ * kronMatrix A₂ B₂ := by
  ext i j
  simp only [kronMatrix, Matrix.mul_apply]
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv finProdFinEquiv
    (fun p : Fin r₁ × Fin r₂ ↦
      A₁ (finProdFinEquiv.symm i).1 p.1 * A₂ p.1 (finProdFinEquiv.symm j).1 *
        (B₁ (finProdFinEquiv.symm i).2 p.2 * B₂ p.2 (finProdFinEquiv.symm j).2))
    (fun k : Fin (r₁ * r₂) ↦
      A₁ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm k).1 *
        B₁ (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm k).2 *
      (A₂ (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm j).1 *
        B₂ (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm j).2))
    fun p ↦ by simp only [Equiv.symm_apply_apply]; ring

/-- The Kronecker product of two diagonal matrices is diagonal with pairwise entry products. -/
@[simp]
theorem kronMatrix_diagonal {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (d₁ : Fin r₁ → R) (d₂ : Fin r₂ → R) :
    kronMatrix (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal (fun k ↦ d₁ (finProdFinEquiv.symm k).1 * d₂ (finProdFinEquiv.symm k).2) := by
  ext i j
  simp only [kronMatrix, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp
  · have hpair : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
      finProdFinEquiv.symm.injective.ne h
    rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h)]
    by_cases h1 : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
    · have h2 : (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := fun h2 ↦
        hpair (Prod.ext h1 h2)
      rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq h1), zero_mul]

/-- Kronecker products commute with entrywise ring homomorphisms. -/
theorem kronMatrix_map {R S : Type*} [CommRing R] [CommRing S] {r₁ r₂ : ℕ}
    (f : R →+* S) (A : Matrix (Fin r₁) (Fin r₁) R) (B : Matrix (Fin r₂) (Fin r₂) R) :
    (kronMatrix A B).map f = kronMatrix (A.map f) (B.map f) := by
  ext i j; simp [kronMatrix, map_mul]

/-- Determinant of a Kronecker product: `det (A ⊗ B) = (det A) ^ r₂ * (det B) ^ r₁`. -/
theorem det_kronMatrix {R : Type*} [CommRing R] {r₁ r₂ : ℕ}
    (A : Matrix (Fin r₁) (Fin r₁) R) (B : Matrix (Fin r₂) (Fin r₂) R) :
    (kronMatrix A B).det = A.det ^ r₂ * B.det ^ r₁ := by
  have hfac : kronMatrix A B = kronMatrix A 1 * kronMatrix 1 B := by
    rw [← kronMatrix_mul, mul_one, one_mul]
  rw [hfac, Matrix.det_mul]
  congr 1
  · let e : (Fin r₁ × Fin r₂) ≃ Fin (r₁ * r₂) := finProdFinEquiv
    rw [← Matrix.det_submatrix_equiv_self e]
    have heq : (kronMatrix A (1 : Matrix (Fin r₂) (Fin r₂) R)).submatrix e e =
        Matrix.blockDiagonal (fun _ : Fin r₂ ↦ A) := by
      ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
      simp only [Matrix.submatrix_apply, kronMatrix, e, Equiv.symm_apply_apply,
        Matrix.blockDiagonal_apply, Matrix.one_apply]
      by_cases hq : q₁ = q₂ <;> simp [hq]
    rw [heq, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin]
  · let e : (Fin r₂ × Fin r₁) ≃ Fin (r₁ * r₂) := (Equiv.prodComm _ _).trans finProdFinEquiv
    rw [← Matrix.det_submatrix_equiv_self e]
    have heq : (kronMatrix (1 : Matrix (Fin r₁) (Fin r₁) R) B).submatrix e e =
        Matrix.blockDiagonal (fun _ : Fin r₁ ↦ B) := by
      ext ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
      simp only [Matrix.submatrix_apply, kronMatrix, e, Equiv.trans_apply, Equiv.prodComm_apply,
        Equiv.symm_apply_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.one_apply]
      by_cases hp : p₁ = p₂ <;> simp [hp]
    rw [heq, Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_fin]

/-- Equivalence between blocked indices `Σ i : Fin a, Fin (n i)` and `Fin r` when `∑ i, n i = r`. -/
def blockEquiv {a r : ℕ} (n : Fin a → ℕ) (hn : ∑ i, n i = r) :
    (Σ i : Fin a, Fin (n i)) ≃ Fin r :=
  finSigmaFinEquiv.trans (finCongr hn)

/-- Block-diagonal matrix in `Matrix (Fin r) (Fin r) R` assembled from diagonal blocks `M i`. -/
def blockDiagMat {R : Type*} [CommRing R] {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r)
    (M : ∀ i : Fin a, Matrix (Fin (n i)) (Fin (n i)) R) : Matrix (Fin r) (Fin r) R :=
  (Matrix.blockDiagonal' M).submatrix (blockEquiv n hn).symm (blockEquiv n hn).symm

/-- The `i`-th diagonal block of a matrix `M : Matrix (Fin r) (Fin r) R`. -/
def diagBlock {R : Type*} {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r)
    (M : Matrix (Fin r) (Fin r) R) (i : Fin a) : Matrix (Fin (n i)) (Fin (n i)) R :=
  fun x y ↦ M (blockEquiv n hn ⟨i, x⟩) (blockEquiv n hn ⟨i, y⟩)

/-- The `i`-th diagonal block of `blockDiagMat hn M` recovers `M i`. -/
@[simp]
theorem diagBlock_blockDiagMat {R : Type*} [CommRing R] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) (M : ∀ i : Fin a, Matrix (Fin (n i)) (Fin (n i)) R) (i : Fin a) :
    diagBlock hn (blockDiagMat hn M) i = M i := by
  ext x y; simp [diagBlock, blockDiagMat, Matrix.blockDiagonal'_apply]

/-- The block-diagonal matrix of identity blocks is the identity matrix. -/
@[simp]
theorem blockDiagMat_one {R : Type*} [CommRing R] {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r) :
    blockDiagMat hn (fun _ ↦ (1 : Matrix (Fin (n _)) (Fin (n _)) R)) = 1 := by
  ext p q
  have h1 : Matrix.blockDiagonal' (fun i : Fin a ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) R)) = 1 :=
    Matrix.blockDiagonal'_one
  change Matrix.blockDiagonal' (fun i : Fin a ↦ (1 : Matrix (Fin (n i)) (Fin (n i)) R))
    ((blockEquiv n hn).symm p) ((blockEquiv n hn).symm q) = (1 : Matrix (Fin r) (Fin r) R) p q
  rw [h1, Matrix.one_apply, Matrix.one_apply]
  simp [(blockEquiv n hn).symm.injective.eq_iff]

/-- Block-diagonal assembly preserves matrix multiplication blockwise. -/
@[simp]
theorem blockDiagMat_mul {R : Type*} [CommRing R] {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r)
    (M N : ∀ i : Fin a, Matrix (Fin (n i)) (Fin (n i)) R) :
    blockDiagMat hn (fun i ↦ M i * N i) = blockDiagMat hn M * blockDiagMat hn N := by
  ext p q
  have hmul : Matrix.blockDiagonal' (fun i ↦ M i * N i) =
      Matrix.blockDiagonal' M * Matrix.blockDiagonal' N := Matrix.blockDiagonal'_mul M N
  change Matrix.blockDiagonal' (fun i ↦ M i * N i) ((blockEquiv n hn).symm p)
      ((blockEquiv n hn).symm q) =
    ∑ k : Fin r, Matrix.blockDiagonal' M ((blockEquiv n hn).symm p) ((blockEquiv n hn).symm k) *
      Matrix.blockDiagonal' N ((blockEquiv n hn).symm k) ((blockEquiv n hn).symm q)
  rw [hmul, Matrix.mul_apply]
  refine (Fintype.sum_equiv (blockEquiv n hn).symm
    (fun k : Fin r ↦ Matrix.blockDiagonal' M ((blockEquiv n hn).symm p) ((blockEquiv n hn).symm k) *
      Matrix.blockDiagonal' N ((blockEquiv n hn).symm k) ((blockEquiv n hn).symm q))
    (fun s : Σ i : Fin a, Fin (n i) ↦ Matrix.blockDiagonal' M ((blockEquiv n hn).symm p) s *
      Matrix.blockDiagonal' N s ((blockEquiv n hn).symm q))
    (fun _ ↦ rfl)).symm

/-- Determinant of any block-upper-triangular matrix is the product of its diagonal block
determinants. -/
theorem det_of_blockUpperTriangular {R : Type*} [CommRing R] {a : ℕ} :
    ∀ {r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r) (M : Matrix (Fin r) (Fin r) R),
      (∀ p q, M p q ≠ 0 → ((blockEquiv n hn).symm p).1 ≤ ((blockEquiv n hn).symm q).1) →
      M.det = ∏ i : Fin a, (diagBlock hn M i).det := by
  induction a with
  | zero =>
    intro r n hn M _
    have hr : r = 0 := by simpa using hn.symm
    subst hr
    simp [Matrix.det_isEmpty]
  | succ a ih =>
    intro r n hn M htri
    let n' : Fin a → ℕ := fun i ↦ n i.castSucc
    let r' : ℕ := ∑ i : Fin a, n' i
    have hr_eq : r' + n (Fin.last a) = r := by
      simpa [r', n', Fin.sum_univ_castSucc] using hn
    let eSig : (Σ i : Fin (a + 1), Fin (n i)) ≃
        (Σ i : Fin a, Fin (n' i)) ⊕ Fin (n (Fin.last a)) :=
      { toFun := fun s ↦ Fin.lastCases (Sum.inr) (fun i x ↦ Sum.inl ⟨i, x⟩) s.1 s.2
        invFun := fun u ↦ u.elim (fun s ↦ ⟨s.1.castSucc, s.2⟩) (fun x ↦ ⟨Fin.last a, x⟩)
        left_inv := fun s ↦ by
          cases s with
          | mk i x =>
            revert x
            refine Fin.lastCases ?_ ?_ i
            · intro x; simp
            · intro i x; simp
        right_inv := fun u ↦ by
          cases u with
          | inl s => simp
          | inr x => simp }
    let eAll : Fin r' ⊕ Fin (n (Fin.last a)) ≃ Fin r :=
      (Equiv.sumCongr (blockEquiv n' rfl).symm (Equiv.refl _)).trans
        (eSig.symm.trans (blockEquiv n hn))
    have heAll_inl : ∀ (i : Fin a) (x : Fin (n' i)),
        eAll (Sum.inl (blockEquiv n' rfl ⟨i, x⟩)) = blockEquiv n hn ⟨i.castSucc, x⟩ := by
      intro i x; simp [eAll, eSig]
    have heAll_inr : ∀ x : Fin (n (Fin.last a)),
        eAll (Sum.inr x) = blockEquiv n hn ⟨Fin.last a, x⟩ := by
      intro x; simp [eAll, eSig]
    rw [← Matrix.det_submatrix_equiv_self eAll]
    let M' : Matrix (Fin r' ⊕ Fin (n (Fin.last a))) (Fin r' ⊕ Fin (n (Fin.last a))) R :=
      M.submatrix eAll eAll
    have hbl : M'.toBlocks₂₁ = 0 := by
      ext x p
      change M (eAll (Sum.inr x)) (eAll (Sum.inl p)) = 0
      by_contra hne
      have hle := htri _ _ hne
      obtain ⟨⟨i, y⟩, rfl⟩ := (blockEquiv n' rfl).surjective p
      rw [heAll_inr, heAll_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hle
      exact absurd hle (not_le_of_gt (Fin.castSucc_lt_last i))
    have hfrom : M' = Matrix.fromBlocks M'.toBlocks₁₁ M'.toBlocks₁₂ 0 M'.toBlocks₂₂ := by
      rw [← hbl, Matrix.fromBlocks_toBlocks]
    change M'.det = _
    rw [hfrom, Matrix.det_fromBlocks_zero₂₁, Fin.prod_univ_castSucc]
    congr 1
    have htri' : ∀ p q : Fin r', M'.toBlocks₁₁ p q ≠ 0 →
        ((blockEquiv n' rfl).symm p).1 ≤ ((blockEquiv n' rfl).symm q).1 := by
      intro p q hne
      have hne' : M (eAll (Sum.inl p)) (eAll (Sum.inl q)) ≠ 0 := hne
      have hle := htri _ _ hne'
      obtain ⟨⟨i, x⟩, rfl⟩ := (blockEquiv n' rfl).surjective p
      obtain ⟨⟨j, y⟩, rfl⟩ := (blockEquiv n' rfl).surjective q
      rw [heAll_inl, heAll_inl, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hle
      rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact hle
    rw [ih (rfl : ∑ i : Fin a, n' i = r') M'.toBlocks₁₁ htri']
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
    ext x y
    change M (eAll (Sum.inl (blockEquiv n' rfl ⟨i, x⟩)))
      (eAll (Sum.inl (blockEquiv n' rfl ⟨i, y⟩))) =
      M (blockEquiv n hn ⟨i.castSucc, x⟩) (blockEquiv n hn ⟨i.castSucc, y⟩)
    rw [heAll_inl, heAll_inl]

/-- The determinant of a block-diagonal matrix is the product of its block determinants. -/
theorem det_blockDiagMat {R : Type*} [CommRing R] {a r : ℕ} {n : Fin a → ℕ} (hn : ∑ i, n i = r)
    (M : ∀ i : Fin a, Matrix (Fin (n i)) (Fin (n i)) R) :
    (blockDiagMat hn M).det = ∏ i : Fin a, (M i).det := by
  rw [det_of_blockUpperTriangular hn (blockDiagMat hn M)]
  · simp_rw [diagBlock_blockDiagMat]
  · intro p q hne
    simp only [blockDiagMat, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply] at hne
    by_cases h : ((blockEquiv n hn).symm p).1 = ((blockEquiv n hn).symm q).1
    · exact le_of_eq h
    · simp only [h, ↓reduceDIte] at hne; exact absurd rfl hne

/-- A block-diagonal matrix of diagonal blocks is diagonal with the blockwise entries. -/
theorem blockDiagMat_diagonal {R : Type*} [CommRing R] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) (d : ∀ i : Fin a, Fin (n i) → R) :
    blockDiagMat hn (fun i ↦ Matrix.diagonal (d i)) =
      Matrix.diagonal (fun p ↦ d ((blockEquiv n hn).symm p).1 ((blockEquiv n hn).symm p).2) := by
  ext p q
  simp only [blockDiagMat, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply,
    Matrix.diagonal_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ↓reduceIte]
    by_cases h1 : ((blockEquiv n hn).symm p).1 = ((blockEquiv n hn).symm q).1
    · simp only [h1, ↓reduceDIte]
      refine ite_eq_right_iff.mpr fun h2 ↦ ?_
      exfalso; apply hpq; apply (blockEquiv n hn).symm.injective
      generalize (blockEquiv n hn).symm p = s at h1 h2
      generalize (blockEquiv n hn).symm q = t at h1 h2
      rcases s with ⟨i₁, x₁⟩; rcases t with ⟨i₂, x₂⟩
      dsimp only at h1 h2; subst h1; simp only [cast_eq] at h2; subst h2; rfl
    · simp only [h1, ↓reduceDIte]

/-- Block-diagonal assembly commutes with entrywise ring homomorphisms. -/
theorem blockDiagMat_map {R S : Type*} [CommRing R] [CommRing S] {a r : ℕ} {n : Fin a → ℕ}
    (hn : ∑ i, n i = r) (f : R →+* S) (M : ∀ i : Fin a, Matrix (Fin (n i)) (Fin (n i)) R) :
    (blockDiagMat hn M).map f = blockDiagMat hn (fun i ↦ (M i).map f) := by
  ext p q
  simp only [Matrix.map_apply, blockDiagMat, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · simp
  · exact map_zero f

/-! ### Section 2: Closest Point in Rational Convex Hulls -/

/-- Standard Euclidean dot product on `ι → ℚ`. -/
def qDot {ι : Type*} [Fintype ι] (x y : ι → ℚ) : ℚ := ∑ i, x i * y i

/-- Squared Euclidean norm on `ι → ℚ`. -/
def qNormSq {ι : Type*} [Fintype ι] (x : ι → ℚ) : ℚ := qDot x x

/-- The squared Euclidean norm of `0 : ι → ℚ` is `0`. -/
@[simp]
lemma qNormSq_zero {ι : Type*} [Fintype ι] : qNormSq (0 : ι → ℚ) = 0 := by
  simp [qNormSq, qDot]

/-- Symmetry of the rational dot product `qDot`. -/
lemma qDot_comm {ι : Type*} [Fintype ι] (x y : ι → ℚ) : qDot x y = qDot y x :=
  Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Left additivity of `qDot`. -/
lemma qDot_add_left {ι : Type*} [Fintype ι] (x y z : ι → ℚ) :
    qDot (x + y) z = qDot x z + qDot y z := by
  simp [qDot, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `qDot`. -/
lemma qDot_add_right {ι : Type*} [Fintype ι] (x y z : ι → ℚ) :
    qDot x (y + z) = qDot x y + qDot x z := by
  simp [qDot, mul_add, Finset.sum_add_distrib]

/-- Left subtractivity of `qDot`. -/
lemma qDot_sub_left {ι : Type*} [Fintype ι] (x y z : ι → ℚ) :
    qDot (x - y) z = qDot x z - qDot y z := by
  simp [qDot, sub_mul, Finset.sum_sub_distrib]

/-- Right subtractivity of `qDot`. -/
lemma qDot_sub_right {ι : Type*} [Fintype ι] (x y z : ι → ℚ) :
    qDot x (y - z) = qDot x y - qDot x z := by
  simp [qDot, mul_sub, Finset.sum_sub_distrib]

/-- Left scalar homogeneity of `qDot`. -/
lemma qDot_smul_left {ι : Type*} [Fintype ι] (c : ℚ) (x y : ι → ℚ) :
    qDot (c • x) y = c * qDot x y := by
  simp [qDot, Finset.mul_sum, mul_assoc]

/-- Right scalar homogeneity of `qDot`. -/
lemma qDot_smul_right {ι : Type*} [Fintype ι] (c : ℚ) (x y : ι → ℚ) :
    qDot x (c • y) = c * qDot x y := by
  rw [qDot_comm, qDot_smul_left, qDot_comm]

/-- Left finite-sum additivity of `qDot`. -/
lemma qDot_sum_left {ι κ : Type*} [Fintype ι] (s : Finset κ) (f : κ → ι → ℚ) (y : ι → ℚ) :
    qDot (∑ k ∈ s, f k) y = ∑ k ∈ s, qDot (f k) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [qDot]
  | insert a s ha ih => rw [Finset.sum_insert ha, qDot_add_left, ih, Finset.sum_insert ha]

/-- Right finite-sum additivity of `qDot`. -/
lemma qDot_sum_right {ι κ : Type*} [Fintype ι] (x : ι → ℚ) (s : Finset κ) (f : κ → ι → ℚ) :
    qDot x (∑ k ∈ s, f k) = ∑ k ∈ s, qDot x (f k) := by
  rw [qDot_comm, qDot_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ qDot_comm _ _

/-- The squared Euclidean norm `qNormSq x` is nonnegative. -/
lemma qNormSq_nonneg {ι : Type*} [Fintype ι] (x : ι → ℚ) : 0 ≤ qNormSq x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

/-- `qNormSq x = 0` if and only if `x = 0`. -/
lemma qNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (x : ι → ℚ) : qNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    ext i
    have hsum : ∑ j : ι, x j * x j = 0 := h
    have hle : x i * x i ≤ 0 := by
      have hge := Finset.single_le_sum (f := fun j ↦ x j * x j)
        (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      linarith
    exact mul_self_eq_zero.mp (le_antisymm hle (mul_self_nonneg (x i)))
  · rintro rfl; exact qNormSq_zero

/-- `0 < qNormSq x` if and only if `x ≠ 0`. -/
lemma qNormSq_pos_iff {ι : Type*} [Fintype ι] (x : ι → ℚ) : 0 < qNormSq x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  exact ⟨fun h hx ↦ h.2 ((qNormSq_eq_zero_iff x).mpr hx),
    fun hx ↦ ⟨qNormSq_nonneg x, fun h ↦ hx ((qNormSq_eq_zero_iff x).mp h)⟩⟩

/-- Expansion of `qNormSq (x + y)`. -/
lemma qNormSq_add {ι : Type*} [Fintype ι] (x y : ι → ℚ) :
    qNormSq (x + y) = qNormSq x + 2 * qDot x y + qNormSq y := by
  simp only [qNormSq, qDot_add_left, qDot_add_right, qDot_comm y x]; ring

/-- Expansion of `qNormSq (x - y)`. -/
lemma qNormSq_sub {ι : Type*} [Fintype ι] (x y : ι → ℚ) :
    qNormSq (x - y) = qNormSq x - 2 * qDot x y + qNormSq y := by
  simp only [qNormSq, qDot_sub_left, qDot_sub_right, qDot_comm y x]; ring

/-- Quadratic scaling `qNormSq (c • x) = c ^ 2 * qNormSq x`. -/
lemma qNormSq_smul {ι : Type*} [Fintype ι] (c : ℚ) (x : ι → ℚ) :
    qNormSq (c • x) = c ^ 2 * qNormSq x := by
  simp only [qNormSq, qDot_smul_left, qDot_smul_right]; ring

/-- Cauchy–Schwarz inequality on `ι → ℚ`. -/
theorem qDot_sq_le {ι : Type*} [Fintype ι] (x y : ι → ℚ) :
    (qDot x y) ^ 2 ≤ qNormSq x * qNormSq y := by
  by_cases hy : qNormSq y = 0
  · have hy0 : y = 0 := (qNormSq_eq_zero_iff y).mp hy
    subst hy0; simp [qDot]
  · have hpos : 0 < qNormSq y := lt_of_le_of_ne (qNormSq_nonneg y) (Ne.symm hy)
    have h0 := qNormSq_nonneg (qNormSq y • x - qDot x y • y)
    rw [qNormSq_sub, qNormSq_smul, qNormSq_smul, qDot_smul_left, qDot_smul_right] at h0
    nlinarith

/-- Strict equality case of Cauchy–Schwarz on `ι → ℚ`. -/
theorem qDot_sq_eq_iff {ι : Type*} [Fintype ι] {x y : ι → ℚ} (hy : y ≠ 0) :
    (qDot x y) ^ 2 = qNormSq x * qNormSq y ↔ ∃ c : ℚ, x = c • y := by
  have hpos : 0 < qNormSq y := (qNormSq_pos_iff y).mpr hy
  constructor
  · intro heq
    have h0 : qNormSq (qNormSq y • x - qDot x y • y) = 0 := by
      rw [qNormSq_sub, qNormSq_smul, qNormSq_smul, qDot_smul_left, qDot_smul_right]
      nlinarith
    have hsub : qNormSq y • x - qDot x y • y = 0 := (qNormSq_eq_zero_iff _).mp h0
    refine ⟨qDot x y / qNormSq y, ?_⟩
    ext i
    have hi := congrFun hsub i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    field_simp [hpos.ne']
    linarith
  · rintro ⟨c, rfl⟩
    rw [qDot_smul_left, qNormSq_smul]
    change (c * qNormSq y) ^ 2 = c ^ 2 * qNormSq y * qNormSq y
    ring

/-- The rational convex hull of a finite set `S : Finset (ι → ℚ)`. -/
def qConvHull {ι : Type*} (S : Finset (ι → ℚ)) : Set (ι → ℚ) :=
  {x | ∃ c : (ι → ℚ) → ℚ, (∀ s ∈ S, 0 ≤ c s) ∧ ∑ s ∈ S, c s = 1 ∧ x = ∑ s ∈ S, c s • s}

/-- The rational affine hull of a finite set `S : Finset (ι → ℚ)`. -/
def qAffHull {ι : Type*} (S : Finset (ι → ℚ)) : Set (ι → ℚ) :=
  {x | ∃ c : (ι → ℚ) → ℚ, ∑ s ∈ S, c s = 1 ∧ x = ∑ s ∈ S, c s • s}

/-- The rational convex hull of `S` is contained in its rational affine hull. -/
lemma qConvHull_subset_qAffHull {ι : Type*} (S : Finset (ι → ℚ)) :
    qConvHull S ⊆ qAffHull S :=
  fun _ ⟨c, _, h1, hx⟩ ↦ ⟨c, h1, hx⟩

/-- Monotonicity of `qConvHull` with respect to finset inclusion. -/
lemma qConvHull_mono {ι : Type*} {S T : Finset (ι → ℚ)} (hST : S ⊆ T) :
    qConvHull S ⊆ qConvHull T := by
  classical
  rintro x ⟨c, hc0, hc1, rfl⟩
  refine ⟨fun s ↦ if s ∈ S then c s else 0, fun s _ ↦ ?_, ?_, ?_⟩
  · dsimp only; split_ifs with hs
    · exact hc0 s hs
    · exact le_rfl
  · rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST, hc1]
  · simp only [ite_smul, zero_smul]; rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hST]

/-- Every element of `S` belongs to `qConvHull S`. -/
lemma mem_qConvHull_of_mem {ι : Type*} {S : Finset (ι → ℚ)} {s : ι → ℚ} (hs : s ∈ S) :
    s ∈ qConvHull S := by
  classical
  refine ⟨fun t ↦ if t = s then 1 else 0, fun t _ ↦ ?_, by simp [hs], by simp [hs]⟩
  dsimp only; split_ifs
  · norm_num
  · exact le_rfl

/-- Convexity of `qConvHull S` under rational convex combinations. -/
lemma qConvHull_convex {ι : Type*} {S : Finset (ι → ℚ)} {x y : ι → ℚ}
    (hx : x ∈ qConvHull S) (hy : y ∈ qConvHull S) {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ qConvHull S := by
  obtain ⟨cx, hcx0, hcx1, rfl⟩ := hx
  obtain ⟨cy, hcy0, hcy1, rfl⟩ := hy
  refine ⟨fun s ↦ (1 - t) * cx s + t * cy s, ?_, ?_, ?_⟩
  · intro s hs
    have h1 : 0 ≤ (1 - t) * cx s := mul_nonneg (sub_nonneg.mpr ht1) (hcx0 s hs)
    have h2 : 0 ≤ t * cy s := mul_nonneg ht0 (hcy0 s hs)
    linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcx1, hcy1]; ring
  · rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [add_smul, mul_smul, mul_smul]

/-- Orthogonal projection onto any subspace `W ≤ (ι → ℚ)` for the standard dot product. -/
private lemma exists_orth_decomp {ι : Type*} [Fintype ι] (W : Submodule ℚ (ι → ℚ))
    (v : ι → ℚ) : ∃ w ∈ W, ∀ u ∈ W, qDot (v - w) u = 0 := by
  let Wperp : Submodule ℚ (ι → ℚ) :=
    { carrier := {x | ∀ u ∈ W, qDot x u = 0}
      add_mem' := fun hx hy u hu ↦ by rw [qDot_add_left, hx u hu, hy u hu, add_zero]
      zero_mem' := fun u _ ↦ by simp [qDot]
      smul_mem' := fun c x hx u hu ↦ by rw [qDot_smul_left, hx u hu, mul_zero] }
  have hinf : W ⊓ Wperp = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxW, hxP⟩
    exact (Submodule.mem_bot ℚ).mpr ((qNormSq_eq_zero_iff x).mp (hxP x hxW))
  let Φ : (ι → ℚ) →ₗ[ℚ] (W →ₗ[ℚ] ℚ) :=
    { toFun := fun x ↦
        { toFun := fun u ↦ qDot x u.val
          map_add' := fun u₁ u₂ ↦ qDot_add_right x u₁.val u₂.val
          map_smul' := fun c u ↦ by simp [qDot_smul_right] }
      map_add' := fun x y ↦ by ext u; exact qDot_add_left x y u.val
      map_smul' := fun c x ↦ by ext u; simp [qDot_smul_left] }
  have hker : LinearMap.ker Φ = Wperp := by
    ext x
    change Φ x = 0 ↔ ∀ u ∈ W, qDot x u = 0
    constructor
    · intro hx u hu
      exact congrArg (fun f : W →ₗ[ℚ] ℚ ↦ f ⟨u, hu⟩) hx
    · intro hx
      ext ⟨u, hu⟩
      exact hx u hu
  have hdim_sum : Module.finrank ℚ W + Module.finrank ℚ Wperp ≥
      Module.finrank ℚ (ι → ℚ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [hker] at hrn
    have hle : Module.finrank ℚ (LinearMap.range Φ) ≤ Module.finrank ℚ (W →ₗ[ℚ] ℚ) :=
      Submodule.finrank_le _
    have hdual : Module.finrank ℚ (W →ₗ[ℚ] ℚ) = Module.finrank ℚ W := by
      let bW := Module.finBasis ℚ W
      let eDual : (W →ₗ[ℚ] ℚ) ≃ₗ[ℚ] (Fin (Module.finrank ℚ W) → ℚ) :=
        { toFun := fun f i ↦ f (bW i)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          invFun := fun c ↦ bW.constr ℚ c
          left_inv := fun f ↦ bW.ext fun i ↦ by simp
          right_inv := fun c ↦ funext fun i ↦ by simp }
      rw [eDual.finrank_eq, Module.finrank_fin_fun]
    omega
  have hsup : W ⊔ Wperp = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq W Wperp
    rw [hinf, finrank_bot, add_zero] at hadd
    have hle := Submodule.finrank_le (W ⊔ Wperp)
    omega
  have hv : v ∈ W ⊔ Wperp := hsup ▸ Submodule.mem_top
  obtain ⟨w, hw, p, hp, hwp⟩ := Submodule.mem_sup.mp hv
  refine ⟨w, hw, fun u hu ↦ ?_⟩
  have hvw : v - w = p := by rw [← hwp]; abel
  rw [hvw]
  exact hp u hu

/-- Orthogonal projection of `0` onto the affine hull `qAffHull S` of a nonempty finite set `S`. -/
private lemma exists_orth_proj_qAffHull {ι : Type*} [Fintype ι] {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) :
    ∃ p ∈ qAffHull S, ∀ x ∈ qAffHull S, qDot p (x - p) = 0 := by
  classical
  obtain ⟨s₀, hs₀⟩ := hS
  let W : Submodule ℚ (ι → ℚ) := Submodule.span ℚ ((fun s ↦ s - s₀) '' (S : Set (ι → ℚ)))
  obtain ⟨w, hw, horth⟩ := exists_orth_decomp W s₀
  let p := s₀ - w
  have hw_aff : ∀ u ∈ W, ∃ c : (ι → ℚ) → ℚ, ∑ s ∈ S, c s = 0 ∧ u = ∑ s ∈ S, c s • s := by
    intro u hu
    refine Submodule.span_induction (p := fun u _ ↦
      ∃ c : (ι → ℚ) → ℚ, ∑ s ∈ S, c s = 0 ∧ u = ∑ s ∈ S, c s • s) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨s, hs, rfl⟩
      have hsS : s ∈ S := hs
      refine ⟨fun t ↦ (if t = s then 1 else 0) - (if t = s₀ then 1 else 0), ?_, ?_⟩
      · rw [Finset.sum_sub_distrib]; simp [hsS, hs₀]
      · simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib]
        simp [hsS, hs₀]
    · exact ⟨0, by simp, by simp⟩
    · rintro _ _ _ _ ⟨c₁, h1, rfl⟩ ⟨c₂, h2, rfl⟩
      refine ⟨fun s ↦ c₁ s + c₂ s, ?_, ?_⟩
      · rw [Finset.sum_add_distrib, h1, h2, add_zero]
      · simp_rw [add_smul, Finset.sum_add_distrib]
    · rintro a _ _ ⟨c, h1, rfl⟩
      refine ⟨fun s ↦ a * c s, ?_, ?_⟩
      · rw [← Finset.mul_sum, h1, mul_zero]
      · rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun s _ ↦ (mul_smul _ _ _).symm
  obtain ⟨cw, hcw0, hcw⟩ := hw_aff w hw
  have hp_aff : p ∈ qAffHull S := by
    refine ⟨fun s ↦ (if s = s₀ then 1 else 0) - cw s, ?_, ?_⟩
    · rw [Finset.sum_sub_distrib, hcw0]; simp [hs₀]
    · simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, ← hcw]
      simp [p, hs₀]
  refine ⟨p, hp_aff, fun x hx ↦ ?_⟩
  obtain ⟨cx, hcx1, rfl⟩ := hx
  have hxm : (∑ s ∈ S, cx s • s) - s₀ ∈ W := by
    have heq : (∑ s ∈ S, cx s • s) - s₀ = ∑ s ∈ S, cx s • (s - s₀) := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hcx1, one_smul]
    rw [heq]
    exact Submodule.sum_mem W fun s hs ↦ Submodule.smul_mem W _ (Submodule.subset_span ⟨s, hs, rfl⟩)
  have hxp : (∑ s ∈ S, cx s • s) - p ∈ W := by
    have heq : (∑ s ∈ S, cx s • s) - p = ((∑ s ∈ S, cx s • s) - s₀) + w := by simp [p]; abel
    rw [heq]
    exact W.add_mem hxm hw
  exact horth _ hxp

/-- Existence, uniqueness, and variational characterization of the closest point to `0` in the
rational convex hull `qConvHull S` of any nonempty finite set `S : Finset (ι → ℚ)`. -/
theorem exists_closest_point_qConvHull {ι : Type*} [Fintype ι] {S : Finset (ι → ℚ)}
    (hS : S.Nonempty) :
    ∃ p ∈ qConvHull S,
      (∀ x ∈ qConvHull S, qNormSq p ≤ qNormSq x) ∧
      (∀ s ∈ S, qNormSq p ≤ qDot p s) ∧
      (∀ x ∈ qConvHull S, qNormSq x ≤ qNormSq p → x = p) := by
  classical
  have hex_min : ∀ n : ℕ, ∀ T : Finset (ι → ℚ), T.card ≤ n → T.Nonempty →
      ∃ p ∈ qConvHull T, ∀ x ∈ qConvHull T, qNormSq p ≤ qNormSq x := by
    intro n
    induction n with
    | zero =>
      intro T hTcard hTne
      exact absurd (Nat.eq_zero_of_le_zero hTcard) (Finset.card_ne_zero.mpr hTne)
    | succ n ih =>
      intro T hTcard hTne
      obtain ⟨pT, hpT_aff, hpT_orth⟩ := exists_orth_proj_qAffHull hTne
      by_cases hpT_conv : pT ∈ qConvHull T
      · refine ⟨pT, hpT_conv, fun x hx ↦ ?_⟩
        have hxa : x ∈ qAffHull T := qConvHull_subset_qAffHull T hx
        have hpyth : qNormSq x = qNormSq pT + qNormSq (x - pT) := by
          have hx_eq : x = pT + (x - pT) := by abel
          conv_lhs => rw [hx_eq]
          rw [qNormSq_add, hpT_orth x hxa, mul_zero, add_zero]
        linarith [qNormSq_nonneg (x - pT)]
      · have hcard2 : 2 ≤ T.card := by
          by_contra hlt
          have h1 : T.card = 1 := by
            have := Finset.card_pos.mpr hTne; omega
          obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp h1
          obtain ⟨c, hc1, hpTeq⟩ := hpT_aff
          simp only [Finset.sum_singleton] at hc1 hpTeq
          rw [hc1, one_smul] at hpTeq
          rw [hpTeq] at hpT_conv
          exact hpT_conv (mem_qConvHull_of_mem (Finset.mem_singleton_self s))
        have hface : ∀ s ∈ T, ∃ q ∈ qConvHull (T.erase s),
            ∀ y ∈ qConvHull (T.erase s), qNormSq q ≤ qNormSq y := by
          intro s hs
          have hcard_lt : (T.erase s).card ≤ n := by
            rw [Finset.card_erase_of_mem hs]; omega
          have hne_er : (T.erase s).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hs]; omega
          exact ih (T.erase s) hcard_lt hne_er
        let facePt : (s : ι → ℚ) → s ∈ T → (ι → ℚ) :=
          fun s hs ↦ Classical.choose (hface s hs)
        have hface_mem : ∀ (s : ι → ℚ) (hs : s ∈ T), facePt s hs ∈ qConvHull (T.erase s) :=
          fun s hs ↦ (Classical.choose_spec (hface s hs)).1
        have hface_min : ∀ (s : ι → ℚ) (hs : s ∈ T),
            ∀ y ∈ qConvHull (T.erase s), qNormSq (facePt s hs) ≤ qNormSq y :=
          fun s hs ↦ (Classical.choose_spec (hface s hs)).2
        obtain ⟨s_best, hs_best, hbest⟩ := Finset.exists_min_image T
          (fun s ↦ if hs : s ∈ T then qNormSq (facePt s hs) else 0) hTne
        let p := facePt s_best hs_best
        have hp_conv : p ∈ qConvHull T :=
          qConvHull_mono (Finset.erase_subset s_best T) (hface_mem s_best hs_best)
        refine ⟨p, hp_conv, fun x hx ↦ ?_⟩
        obtain ⟨cx, hcx0, hcx1, hx_eq⟩ := hx
        obtain ⟨ca, hca1, hpT_eq⟩ := hpT_aff
        have hex_neg : ∃ s ∈ T, ca s < 0 := by
          by_contra hnone
          push Not at hnone
          exact hpT_conv ⟨ca, hnone, hca1, hpT_eq⟩
        let Neg : Finset (ι → ℚ) := T.filter (fun s ↦ ca s < 0)
        have hNeg_ne : Neg.Nonempty := by
          obtain ⟨s, hsT, hneg⟩ := hex_neg
          exact ⟨s, Finset.mem_filter.mpr ⟨hsT, hneg⟩⟩
        obtain ⟨s₀, hs₀_neg, hs₀_min⟩ :=
          Finset.exists_min_image Neg (fun s ↦ cx s / (cx s - ca s)) hNeg_ne
        have hs₀T : s₀ ∈ T := (Finset.mem_filter.mp hs₀_neg).1
        have hca_s₀ : ca s₀ < 0 := (Finset.mem_filter.mp hs₀_neg).2
        have hcx_s₀ : 0 ≤ cx s₀ := hcx0 s₀ hs₀T
        have hden_s₀ : 0 < cx s₀ - ca s₀ := by linarith
        let t₀ : ℚ := cx s₀ / (cx s₀ - ca s₀)
        have ht₀_nonneg : 0 ≤ t₀ := div_nonneg hcx_s₀ hden_s₀.le
        have ht₀_le : t₀ ≤ 1 := (div_le_iff₀ hden_s₀).mpr (by linarith)
        let y : ι → ℚ := (1 - t₀) • x + t₀ • pT
        have hy_face : y ∈ qConvHull (T.erase s₀) := by
          let cy : (ι → ℚ) → ℚ := fun s ↦ (1 - t₀) * cx s + t₀ * ca s
          have hcy_s₀ : cy s₀ = 0 := by
            dsimp only [cy, t₀]
            field_simp [hden_s₀.ne']
            ring
          have hcy_nonneg : ∀ s ∈ T, 0 ≤ cy s := by
            intro s hs
            by_cases hcs : ca s < 0
            · have hsNeg : s ∈ Neg := Finset.mem_filter.mpr ⟨hs, hcs⟩
              have hle : t₀ ≤ cx s / (cx s - ca s) := hs₀_min s hsNeg
              have hden : 0 < cx s - ca s := by linarith [hcx0 s hs]
              have hmul : t₀ * (cx s - ca s) ≤ cx s := (le_div_iff₀ hden).mp hle
              dsimp only [cy]; linarith
            · push Not at hcs
              have h1 : 0 ≤ (1 - t₀) * cx s := mul_nonneg (sub_nonneg.mpr ht₀_le) (hcx0 s hs)
              have h2 : 0 ≤ t₀ * ca s := mul_nonneg ht₀_nonneg hcs
              dsimp only [cy]; linarith
          have hcy_sum : ∑ s ∈ T.erase s₀, cy s = 1 := by
            have htot : ∑ s ∈ T, cy s = 1 := by
              simp only [cy]
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hcx1, hca1]
              ring
            rw [← Finset.add_sum_erase T cy hs₀T, hcy_s₀, zero_add] at htot
            exact htot
          have hy_eq : y = ∑ s ∈ T.erase s₀, cy s • s := by
            have htot : y = ∑ s ∈ T, cy s • s := by
              simp only [y, hx_eq, hpT_eq, Finset.smul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp only [cy, add_smul, mul_smul]
            rw [htot, ← Finset.add_sum_erase T (fun s ↦ cy s • s) hs₀T, hcy_s₀, zero_smul,
              zero_add]
          exact ⟨cy, fun s hs ↦ hcy_nonneg s (Finset.mem_of_mem_erase hs), hcy_sum, hy_eq⟩
        have hp_le_face : qNormSq p ≤ qNormSq (facePt s₀ hs₀T) := by
          have hb := hbest s₀ hs₀T
          simp only [hs_best, hs₀T, ↓reduceDIte] at hb
          exact hb
        have hface_le_y : qNormSq (facePt s₀ hs₀T) ≤ qNormSq y := hface_min s₀ hs₀T y hy_face
        have hy_le_x : qNormSq y ≤ qNormSq x := by
          have hxa : x ∈ qAffHull T := qConvHull_subset_qAffHull T ⟨cx, hcx0, hcx1, hx_eq⟩
          have hy_decomp : y = pT + (1 - t₀) • (x - pT) := by
            simp only [y, smul_sub, sub_smul, one_smul]; abel
          have hx_decomp : x = pT + (x - pT) := by abel
          have hy_sq : qNormSq y = qNormSq pT + (1 - t₀) ^ 2 * qNormSq (x - pT) := by
            rw [hy_decomp, qNormSq_add, qDot_smul_right, hpT_orth x hxa, mul_zero, mul_zero,
              add_zero, qNormSq_smul]
          have hx_sq : qNormSq x = qNormSq pT + qNormSq (x - pT) := by
            conv_lhs => rw [hx_decomp]
            rw [qNormSq_add, hpT_orth x hxa, mul_zero, add_zero]
          have h1t : (1 - t₀) ^ 2 ≤ 1 := by nlinarith
          nlinarith [qNormSq_nonneg (x - pT)]
        linarith
  obtain ⟨p, hp_conv, hp_min⟩ := hex_min S.card S le_rfl hS
  refine ⟨p, hp_conv, hp_min, ?_, ?_⟩
  · intro s hs
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < qNormSq p - qDot p s := sub_pos.mpr hlt
    have hs_conv : s ∈ qConvHull S := mem_qConvHull_of_mem hs
    have hsp_ne : s - p ≠ 0 := by
      intro h0
      have hsp : s = p := sub_eq_zero.mp h0
      subst hsp
      exact lt_irrefl _ hlt
    have hsp_pos : 0 < qNormSq (s - p) := (qNormSq_pos_iff _).mpr hsp_ne
    let t : ℚ := min 1 ((qNormSq p - qDot p s) / qNormSq (s - p))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hdiff hsp_pos)
    have ht_le1 : t ≤ 1 := min_le_left _ _
    have ht_bound : t * qNormSq (s - p) ≤ qNormSq p - qDot p s := by
      have : t ≤ (qNormSq p - qDot p s) / qNormSq (s - p) := min_le_right _ _
      exact (le_div_iff₀ hsp_pos).mp this
    let x := (1 - t) • p + t • s
    have hx_conv : x ∈ qConvHull S := qConvHull_convex hp_conv hs_conv ht_pos.le ht_le1
    have hx_eq : x = p + t • (s - p) := by simp only [x, sub_smul, one_smul, smul_sub]; abel
    have hx_sq : qNormSq x =
        qNormSq p - 2 * t * (qNormSq p - qDot p s) + t ^ 2 * qNormSq (s - p) := by
      rw [hx_eq, qNormSq_add, qDot_smul_right, qDot_sub_right, qNormSq_smul]
      change qNormSq p + 2 * (t * (qDot p s - qNormSq p)) + t ^ 2 * qNormSq (s - p) = _
      ring
    have hmin_x := hp_min x hx_conv
    nlinarith
  · intro x hx hle
    let mid := ((1 : ℚ) / 2) • p + ((1 : ℚ) / 2) • x
    have hmid_conv : mid ∈ qConvHull S := by
      have h12 : (1 : ℚ) - 1 / 2 = 1 / 2 := by norm_num
      have := qConvHull_convex hp_conv hx (by norm_num : (0 : ℚ) ≤ 1 / 2) (by norm_num)
      rwa [h12] at this
    have hmid_ge : qNormSq p ≤ qNormSq mid := hp_min mid hmid_conv
    have hpara : 4 * qNormSq mid + qNormSq (p - x) = 2 * qNormSq p + 2 * qNormSq x := by
      simp only [mid, qNormSq_add, qNormSq_sub, qNormSq_smul, qDot_smul_left, qDot_smul_right]
      ring
    have hzero : qNormSq (p - x) = 0 := by linarith [qNormSq_nonneg (p - x)]
    exact (sub_eq_zero.mp ((qNormSq_eq_zero_iff _).mp hzero)).symm

/-- Integer separating linear functional when `0 ∉ qConvHull S` for a nonempty finite set
`S : Finset (ι → ℤ)`. Used in both Kempf's theorem and the Hilbert–Mumford criterion. -/
theorem exists_int_sep_of_zero_not_mem_qConvHull {ι : Type*} [Fintype ι]
    {S : Finset (ι → ℤ)} (hS : S.Nonempty)
    (h0 : (0 : ι → ℚ) ∉ qConvHull (S.image fun w i ↦ (w i : ℚ))) :
    ∃ μ : ι → ℤ, ∀ w ∈ S, 0 < ∑ i, w i * μ i := by
  classical
  let SQ : Finset (ι → ℚ) := S.image fun w i ↦ (w i : ℚ)
  have hSQ : SQ.Nonempty := hS.image _
  obtain ⟨p, hp_conv, _, hp_var, _⟩ := exists_closest_point_qConvHull hSQ
  have hp_ne : p ≠ 0 := fun h ↦ h0 (h ▸ hp_conv)
  have hp_pos : 0 < qNormSq p := (qNormSq_pos_iff p).mpr hp_ne
  let D : ℕ := ∏ i : ι, (p i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (p i).pos
  let μ : ι → ℤ := fun i ↦ (p i).num * ((D / (p i).den : ℕ) : ℤ)
  have hμ_cast : ∀ i : ι, (μ i : ℚ) = (D : ℚ) * p i := by
    intro i
    have hdvd : (p i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (p j).den) (Finset.mem_univ i)
    have hden_pos : (0 : ℚ) < ((p i).den : ℚ) := Nat.cast_pos.mpr (p i).pos
    have hD_eq : ((D / (p i).den : ℕ) : ℚ) * ((p i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hp_eq : p i = ((p i).num : ℚ) / ((p i).den : ℚ) := (Rat.num_div_den (p i)).symm
    simp only [μ, Int.cast_mul, Int.cast_natCast]
    conv_rhs => rw [hp_eq]
    field_simp [hden_pos.ne']
    calc ((p i).num : ℚ) * ((D / (p i).den : ℕ) : ℚ) * ((p i).den : ℚ)
        = ((p i).num : ℚ) * (((D / (p i).den : ℕ) : ℚ) * ((p i).den : ℚ)) := by ring
      _ = ((p i).num : ℚ) * (D : ℚ) := by rw [hD_eq]
  refine ⟨μ, fun w hw ↦ ?_⟩
  have hmem : (fun i ↦ (w i : ℚ)) ∈ SQ := Finset.mem_image_of_mem _ hw
  have hdot : qNormSq p ≤ qDot p (fun i ↦ (w i : ℚ)) := hp_var _ hmem
  have hcast : ((∑ i : ι, w i * μ i : ℤ) : ℚ) = (D : ℚ) * qDot p (fun i ↦ (w i : ℚ)) := by
    simp only [Int.cast_sum, Int.cast_mul, hμ_cast, qDot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hqpos : (0 : ℚ) < ((∑ i : ι, w i * μ i : ℤ) : ℚ) := by
    rw [hcast]
    exact mul_pos (Nat.cast_pos.mpr hD_pos) (lt_of_lt_of_le hp_pos hdot)
  exact_mod_cast hqpos

/-! ### Section 3: Common Adapted Basis for Two Flags -/

/-- A flag of length `a` in `Fin n → F`: a monotone chain `A 0 = ⊥ ≤ ... ≤ A a = ⊤`. -/
structure Flag (F : Type*) [Field F] (n a : ℕ) where
  /-- The filtration subspaces indexed by `Fin (a + 1)`. -/
  sub : Fin (a + 1) → Submodule F (Fin n → F)
  /-- The bottom subspace is `⊥`. -/
  bot_eq : sub 0 = ⊥
  /-- The top subspace is `⊤`. -/
  top_eq : sub (Fin.last a) = ⊤
  /-- The subspaces form a monotone chain. -/
  mono : Monotone sub

/-- Existence of a common adapted basis for any two flags in `Fin n → F` (double refinement). -/
theorem exists_common_adapted_basis {F : Type*} [Field F] {n a b : ℕ}
    (A : Flag F n a) (B : Flag F n b) :
    ∃ (v : Module.Basis (Fin n) F (Fin n → F)),
      (∀ i : Fin (a + 1),
        A.sub i = Submodule.span F (v '' {k : Fin n | v k ∈ A.sub i})) ∧
      (∀ j : Fin (b + 1),
        B.sub j = Submodule.span F (v '' {k : Fin n | v k ∈ B.sub j})) := by
  classical
  let W : Fin a → Fin b → Submodule F (Fin n → F) :=
    fun i j ↦ A.sub i.succ ⊓ B.sub j.succ
  let Wminus : Fin a → Fin b → Submodule F (Fin n → F) :=
    fun i j ↦ (A.sub i.castSucc ⊓ B.sub j.succ) ⊔ (A.sub i.succ ⊓ B.sub j.castSucc)
  have hWle : ∀ i j, Wminus i j ≤ W i j := fun i j ↦
    sup_le (inf_le_inf_right _ (A.mono (Fin.castSucc_le_succ i)))
      (inf_le_inf_left _ (B.mono (Fin.castSucc_le_succ j)))
  have hcomp_ex : ∀ i j, ∃ C : Submodule F (Fin n → F),
      C ≤ W i j ∧ Wminus i j ⊔ C = W i j ∧ Wminus i j ⊓ C = ⊥ := by
    intro i j
    let Wm_sub : Submodule F (W i j) := (Wminus i j).comap (W i j).subtype
    obtain ⟨C_sub, hC_comp⟩ := Submodule.exists_isCompl Wm_sub
    refine ⟨C_sub.map (W i j).subtype, Submodule.map_subtype_le _ _, ?_, ?_⟩
    · apply le_antisymm
      · exact sup_le (hWle i j) (Submodule.map_subtype_le _ _)
      · intro x hx
        have htop : (⟨x, hx⟩ : W i j) ∈ Wm_sub ⊔ C_sub := by
          rw [hC_comp.sup_eq_top]; exact Submodule.mem_top
        obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp htop
        have hxeq : x = u.val + v.val := congrArg Subtype.val huv.symm
        rw [hxeq]
        exact Submodule.add_mem_sup hu ⟨v, hv, rfl⟩
    · rw [eq_bot_iff]
      rintro x ⟨hx1, ⟨v, hv, rfl⟩⟩
      have hv_bot : v ∈ Wm_sub ⊓ C_sub := ⟨hx1, hv⟩
      rw [hC_comp.inf_eq_bot, Submodule.mem_bot] at hv_bot
      simp [hv_bot]
  let C : Fin a → Fin b → Submodule F (Fin n → F) := fun i j ↦ Classical.choose (hcomp_ex i j)
  have hC_le : ∀ i j, C i j ≤ W i j := fun i j ↦ (Classical.choose_spec (hcomp_ex i j)).1
  have hC_sup : ∀ i j, Wminus i j ⊔ C i j = W i j :=
    fun i j ↦ (Classical.choose_spec (hcomp_ex i j)).2.1
  have hC_inf : ∀ i j, Wminus i j ⊓ C i j = ⊥ :=
    fun i j ↦ (Classical.choose_spec (hcomp_ex i j)).2.2
  let d : Fin a × Fin b → ℕ := fun p ↦ Module.finrank F (C p.1 p.2)
  let bC : ∀ p : Fin a × Fin b, Module.Basis (Fin (d p)) F (C p.1 p.2) :=
    fun p ↦ Module.finBasis F (C p.1 p.2)
  let vec : (Σ p : Fin a × Fin b, Fin (d p)) → (Fin n → F) := fun x ↦ (bC x.1 x.2).val
  have hspan_inter : ∀ (i₀ : Fin (a + 1)) (j₀ : Fin (b + 1)),
      A.sub i₀ ⊓ B.sub j₀ =
        ⨆ (i : Fin a) (_ : i.val < i₀.val) (j : Fin b) (_ : j.val < j₀.val), C i j := by
    have hnat : ∀ s : ℕ, ∀ (i₀ : Fin (a + 1)) (j₀ : Fin (b + 1)), i₀.val + j₀.val = s →
        A.sub i₀ ⊓ B.sub j₀ =
          ⨆ (i : Fin a) (_ : i.val < i₀.val) (j : Fin b) (_ : j.val < j₀.val), C i j := by
      intro s
      induction s with
      | zero =>
        intro i₀ j₀ hs
        have hi0 : i₀ = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hi0
        rw [A.bot_eq, bot_inf_eq]
        symm
        simp only [Fin.val_zero, Nat.not_lt_zero, iSup_false, iSup_bot]
      | succ s ih =>
        intro i₀ j₀ hs
        by_cases hi0 : i₀.val = 0
        · have hi : i₀ = 0 := Fin.ext hi0
          subst hi
          rw [A.bot_eq, bot_inf_eq]
          symm; simp only [Fin.val_zero, Nat.not_lt_zero, iSup_false, iSup_bot]
        · by_cases hj0 : j₀.val = 0
          · have hj : j₀ = 0 := Fin.ext hj0
            subst hj
            rw [B.bot_eq, inf_bot_eq]
            symm; simp only [Fin.val_zero, Nat.not_lt_zero, iSup_false, iSup_bot]
          · let i1 : Fin a := ⟨i₀.val - 1, by have := i₀.isLt; omega⟩
            let j1 : Fin b := ⟨j₀.val - 1, by have := j₀.isLt; omega⟩
            have hi_eq : i1.succ = i₀ := Fin.ext (by simp [i1]; omega)
            have hj_eq : j1.succ = j₀ := Fin.ext (by simp [j1]; omega)
            rw [← hi_eq, ← hj_eq]
            change W i1 j1 = _
            rw [← hC_sup i1 j1]
            have h1 := ih i1.castSucc j1.succ (by simp [i1, j1]; omega)
            have h2 := ih i1.succ j1.castSucc (by simp [i1, j1]; omega)
            change (A.sub i1.castSucc ⊓ B.sub j1.succ) ⊔ (A.sub i1.succ ⊓ B.sub j1.castSucc) ⊔
              C i1 j1 = _
            rw [h1, h2]
            apply le_antisymm
            · refine sup_le (sup_le ?_ ?_) ?_
              · refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ ?_
                exact le_iSup₂_of_le i (by simp [i1] at hi ⊢; omega)
                  (le_iSup₂_of_le j (by simp [j1] at hj ⊢; omega) le_rfl)
              · refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ ?_
                exact le_iSup₂_of_le i (by simp [i1] at hi ⊢; omega)
                  (le_iSup₂_of_le j (by simp [j1] at hj ⊢; omega) le_rfl)
              · exact le_iSup₂_of_le i1 (by simp [i1]) (le_iSup₂_of_le j1 (by simp [j1]) le_rfl)
            · refine iSup₂_le fun i hi ↦ iSup₂_le fun j hj ↦ ?_
              have hi' : i.val ≤ i1.val := by simp [i1] at hi ⊢; omega
              have hj' : j.val ≤ j1.val := by simp [j1] at hj ⊢; omega
              rcases hi'.lt_or_eq with hlt | heq_i
              · have hlt_cs : i.val < i1.castSucc.val := by simpa using hlt
                refine le_trans ?_ (le_trans le_sup_left le_sup_left)
                exact le_iSup₂_of_le i hlt_cs (le_iSup₂_of_le j hj le_rfl)
              · rcases hj'.lt_or_eq with hlt_j | heq_j
                · have hlt_jcs : j.val < j1.castSucc.val := by simpa using hlt_j
                  refine le_trans ?_ (le_trans le_sup_right le_sup_left)
                  exact le_iSup₂_of_le i hi (le_iSup₂_of_le j hlt_jcs le_rfl)
                · have hfi : i = i1 := Fin.ext heq_i
                  have hfj : j = j1 := Fin.ext heq_j
                  subst hfi; subst hfj
                  exact le_sup_right
    intro i₀ j₀
    exact hnat (i₀.val + j₀.val) i₀ j₀ rfl
  have hC_indep : ∀ f : Fin a × Fin b → (Fin n → F),
      (∀ p, f p ∈ C p.1 p.2) → ∑ p, f p = 0 → ∀ p, f p = 0 := by
    intro f hf hsum
    by_contra hne
    push Not at hne
    let S : Finset (Fin a × Fin b) := Finset.univ.filter (fun p ↦ f p ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨p, hp⟩ := hne
      exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
    obtain ⟨pstar, hpstar_S, hpstar_max⟩ :=
      Finset.exists_max_image S (fun p ↦ p.1.val * (b + 1) + p.2.val) hSne
    have hpstar_ne : f pstar ≠ 0 := (Finset.mem_filter.mp hpstar_S).2
    have hsumS : ∑ p ∈ S, f p = 0 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun p _ hp ↦ by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        exact hp
    have hlt_ord : ∀ p ∈ S.erase pstar,
        p.1.val < pstar.1.val ∨ (p.1 = pstar.1 ∧ p.2.val < pstar.2.val) := by
      intro p hp
      have hpS : p ∈ S := Finset.mem_of_mem_erase hp
      have hpne : p ≠ pstar := Finset.ne_of_mem_erase hp
      have hle := hpstar_max p hpS
      by_cases h1 : p.1.val < pstar.1.val
      · exact Or.inl h1
      · have h1eq : p.1.val = pstar.1.val := by
          have : p.1.val ≤ pstar.1.val := by
            by_contra hgt
            have : p.1.val ≥ pstar.1.val + 1 := by omega
            have hpb : pstar.2.val < b + 1 := Nat.lt_succ_of_lt pstar.2.isLt
            nlinarith
          omega
        have h1f : p.1 = pstar.1 := Fin.ext h1eq
        have h2lt : p.2.val < pstar.2.val := by
          have h2ne : p.2 ≠ pstar.2 := fun h2 ↦ hpne (Prod.ext h1f h2)
          have h2le : p.2.val ≤ pstar.2.val := by nlinarith
          exact lt_of_le_of_ne h2le (fun h ↦ h2ne (Fin.ext h))
        exact Or.inr ⟨h1f, h2lt⟩
    let S₁ := (S.erase pstar).filter (fun p ↦ p.1.val < pstar.1.val)
    let S₂ := (S.erase pstar).filter (fun p ↦ ¬ p.1.val < pstar.1.val)
    have hsplit : ∑ p ∈ S.erase pstar, f p = ∑ p ∈ S₁, f p + ∑ p ∈ S₂, f p :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    let u₁ := ∑ p ∈ S₁, f p
    let u₂ := ∑ p ∈ S₂, f p
    have hfeq : f pstar + (u₁ + u₂) = 0 := by
      rw [← hsplit, Finset.add_sum_erase _ _ hpstar_S, hsumS]
    have hu₁_A : u₁ ∈ A.sub pstar.1.castSucc := by
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      have hp1 : p.1.val < pstar.1.val := (Finset.mem_filter.mp hp).2
      exact A.mono (show p.1.succ ≤ pstar.1.castSucc from hp1) (hC_le p.1 p.2 (hf p)).1
    have hu₂_AB : u₂ ∈ A.sub pstar.1.succ ⊓ B.sub pstar.2.castSucc := by
      refine Submodule.sum_mem _ fun p hp ↦ ?_
      have hper : p ∈ S.erase pstar := (Finset.mem_filter.mp hp).1
      have hnot : ¬ p.1.val < pstar.1.val := (Finset.mem_filter.mp hp).2
      rcases hlt_ord p hper with h1 | ⟨h1, h2⟩
      · exact absurd h1 hnot
      · refine ⟨?_, ?_⟩
        · rw [← h1]; exact (hC_le p.1 p.2 (hf p)).1
        · exact B.mono (show p.2.succ ≤ pstar.2.castSucc from h2) (hC_le p.1 p.2 (hf p)).2
    have hu₁_B : u₁ ∈ B.sub pstar.2.succ := by
      have hu₁_eq : u₁ = -(f pstar + u₂) := eq_neg_of_add_eq_zero_left (by rw [← hfeq]; abel)
      rw [hu₁_eq]
      exact (B.sub pstar.2.succ).neg_mem
        ((B.sub pstar.2.succ).add_mem (hC_le pstar.1 pstar.2 (hf pstar)).2
          (B.mono (Fin.castSucc_le_succ pstar.2) hu₂_AB.2))
    have hmem_Wm : f pstar ∈ Wminus pstar.1 pstar.2 := by
      have hfeq' : f pstar = -(u₁ + u₂) := eq_neg_of_add_eq_zero_left hfeq
      rw [hfeq']
      exact (Wminus pstar.1 pstar.2).neg_mem (Submodule.add_mem_sup ⟨hu₁_A, hu₁_B⟩ hu₂_AB)
    have hbot : f pstar ∈ Wminus pstar.1 pstar.2 ⊓ C pstar.1 pstar.2 := ⟨hmem_Wm, hf pstar⟩
    rw [hC_inf pstar.1 pstar.2, Submodule.mem_bot] at hbot
    exact hpstar_ne hbot
  have hvec_lin : LinearIndependent F vec := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hsum0 : ∑ p : Fin a × Fin b, ∑ k : Fin (d p), g ⟨p, k⟩ • vec ⟨p, k⟩ = 0 := by
      rw [← Fintype.sum_sigma (fun s : Σ p : Fin a × Fin b, Fin (d p) ↦ g s • vec s)]
      exact hg
    have hblk := hC_indep (fun p ↦ ∑ k : Fin (d p), g ⟨p, k⟩ • vec ⟨p, k⟩)
      (fun p ↦ Submodule.sum_mem _ fun k _ ↦ (C p.1 p.2).smul_mem _ (bC p k).property) hsum0 x.1
    have hblk_sub : ∑ k : Fin (d x.1), g ⟨x.1, k⟩ • bC x.1 k = 0 := by
      apply Subtype.ext
      simpa [vec] using hblk
    exact (Fintype.linearIndependent_iff.mp (bC x.1).linearIndependent)
      (fun k ↦ g ⟨x.1, k⟩) hblk_sub x.2
  have hC_span_sub : ∀ (i : Fin a) (j : Fin b),
      C i j ≤ Submodule.span F (Set.range fun k : Fin (d (i, j)) ↦ vec ⟨(i, j), k⟩) := by
    intro i j x hx
    have hrepr : ∑ k : Fin (d (i, j)), (bC (i, j)).repr ⟨x, hx⟩ k • bC (i, j) k = ⟨x, hx⟩ :=
      (bC (i, j)).sum_repr ⟨x, hx⟩
    have hx_eq : x = ∑ k : Fin (d (i, j)), (bC (i, j)).repr ⟨x, hx⟩ k • vec ⟨(i, j), k⟩ := by
      have hval := congrArg (fun y : C i j ↦ (y : Fin n → F)) hrepr.symm
      rw [Submodule.coe_sum] at hval
      exact hval
    rw [hx_eq]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hvec_span : Submodule.span F (Set.range vec) = ⊤ := by
    have htop : (⊤ : Submodule F (Fin n → F)) = A.sub (Fin.last a) ⊓ B.sub (Fin.last b) := by
      rw [A.top_eq, B.top_eq, top_inf_eq]
    rw [eq_top_iff, htop, hspan_inter]
    refine iSup₂_le fun i _ ↦ iSup₂_le fun j _ ↦ le_trans (hC_span_sub i j) (Submodule.span_mono ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨⟨(i, j), k⟩, rfl⟩
  let bSig : Module.Basis (Σ p : Fin a × Fin b, Fin (d p)) F (Fin n → F) :=
    Module.Basis.mk hvec_lin hvec_span.ge
  have hcard : Fintype.card (Σ p : Fin a × Fin b, Fin (d p)) = n := by
    have h1 := Module.finrank_eq_card_basis bSig
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : (Σ p : Fin a × Fin b, Fin (d p)) ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let v : Module.Basis (Fin n) F (Fin n → F) := bSig.reindex e
  have hv_apply : ∀ s, v (e s) = vec s := fun s ↦ by
    simp [v, bSig, Module.Basis.reindex_apply]
  refine ⟨v, ?_, ?_⟩
  · intro i₀
    apply le_antisymm
    · have hAi : A.sub i₀ = A.sub i₀ ⊓ B.sub (Fin.last b) := by rw [B.top_eq, inf_top_eq]
      conv_lhs => rw [hAi, hspan_inter]
      refine iSup₂_le fun i hi ↦ iSup₂_le fun j _ ↦
        le_trans (hC_span_sub i j) (Submodule.span_mono ?_)
      rintro _ ⟨k, rfl⟩
      refine ⟨e ⟨(i, j), k⟩, ?_, hv_apply ⟨(i, j), k⟩⟩
      change v (e ⟨(i, j), k⟩) ∈ A.sub i₀
      rw [hv_apply]
      exact A.mono (show i.succ ≤ i₀ from hi) (hC_le i j (bC (i, j) k).property).1
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hk
  · intro j₀
    apply le_antisymm
    · have hBj : B.sub j₀ = A.sub (Fin.last a) ⊓ B.sub j₀ := by rw [A.top_eq, top_inf_eq]
      conv_lhs => rw [hBj, hspan_inter]
      refine iSup₂_le fun i _ ↦ iSup₂_le fun j hj ↦
        le_trans (hC_span_sub i j) (Submodule.span_mono ?_)
      rintro _ ⟨k, rfl⟩
      refine ⟨e ⟨(i, j), k⟩, ?_, hv_apply ⟨(i, j), k⟩⟩
      change v (e ⟨(i, j), k⟩) ∈ B.sub j₀
      rw [hv_apply]
      exact B.mono (show j.succ ≤ j₀ from hj) (hC_le i j (bC (i, j) k).property).2
    · refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, hk, rfl⟩
      exact hk

/-! ### Nontrivial Witnesses -/

/-- `fun _ : Fin 2 ↦ 1` lies in its own rational convex hull. -/
lemma ones_mem_qConvHull_singleton_ones :
    (fun _ : Fin 2 ↦ (1 : ℚ)) ∈ qConvHull ({fun _ : Fin 2 ↦ (1 : ℚ)} : Finset (Fin 2 → ℚ)) :=
  mem_qConvHull_of_mem (Finset.mem_singleton_self _)

/-- `0` does not lie in the rational convex hull of `{fun _ : Fin 2 ↦ 1}`. -/
lemma zero_not_mem_qConvHull_singleton_ones :
    (0 : Fin 2 → ℚ) ∉ qConvHull ({fun _ : Fin 2 ↦ (1 : ℚ)} : Finset (Fin 2 → ℚ)) := by
  rintro ⟨c, _, hc1, h0⟩
  simp only [Finset.sum_singleton] at hc1 h0
  rw [hc1, one_smul] at h0
  exact zero_ne_one (congrFun h0 0)

/-- Standard complete flag `⊥ ≤ span {e₀} ≤ ⊤` in `Fin 2 → ℚ`. -/
def standardFlagRatTwo : Flag ℚ 2 2 where
  sub i := if i.val = 0 then ⊥ else if i.val = 1 then Submodule.span ℚ {Pi.single 0 1} else ⊤
  bot_eq := rfl
  top_eq := rfl
  mono i j hij := by
    have hij' : i.val ≤ j.val := hij
    dsimp only; split_ifs <;> first | exact bot_le | exact le_top | exact le_rfl | omega

end TauCeti.AlgebraicGeometry.KempfFlag
