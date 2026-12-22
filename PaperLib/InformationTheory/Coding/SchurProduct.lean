module

public import PaperLib.InformationTheory.Coding.ReedSolomon

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Data.Sym.Card

/-!
# Schur Products, Polynomial Evaluation Codes, and Non-Reed–Solomon MDS Codes

Coordinatewise Schur (Hadamard) products and Schur squares of linear codes, polynomial-subspace and
monomial-set evaluation codes, exact Schur-square dimension formulas for Generalized Reed–Solomon
codes, `CodingTheory.IsEquivalentReedSolomon`, the non-RS Schur-square criterion, the 1989
Roth–Lempel family of non-Reed–Solomon MDS codes, and a `[6, 3, 4]_7` witness over `ZMod 7`.

## Main declarations

* `TauCeti.LinearCode.mul_eq_span_image2`, `TauCeti.LinearCode.sq_eq_mul_self`,
  `TauCeti.LinearCode.mul_mem_mul_of_mem`, `TauCeti.LinearCode.sq_mem_sq_of_mem`,
  `TauCeti.LinearCode.sq_mono`, `CodingTheory.monomialEquiv_mul`,
  `TauCeti.LinearCode.map_monomialEquiv_mul`, `TauCeti.LinearCode.map_monomialEquiv_sq`,
  `TauCeti.IsMonomialEquivalent.sq`, `CodingTheory.reindex_mul`, `CodingTheory.reindex_sq`,
  `TauCeti.LinearCode.finrank_sq_le`.
* `CodingTheory.polySubspaceEvalLinearMap`, `CodingTheory.polySubspaceEvalCode`,
  `CodingTheory.polySubspaceEvalCode_mul`, `CodingTheory.polySubspaceEvalCode_sq`,
  `CodingTheory.natDegree_gcd_prod_X_sub_C_eq_card_filter_eval_zero`,
  `CodingTheory.card_filter_eval_eq_zero_le_iff_natDegree_gcd_le`,
  `CodingTheory.isMDS_polySubspaceEvalCode_of_card_filter_eval_le`,
  `CodingTheory.isMDS_polySubspaceEvalCode_of_natDegree_gcd_le`, `CodingTheory.monomialSpan`,
  `CodingTheory.monomialSpanBasis`, `CodingTheory.monomialSpan_mul`,
  `CodingTheory.monomialEvalCode`, `CodingTheory.monomialEvalCode_mul`,
  `CodingTheory.finrank_monomialEvalCode_of_lt_card`.
* `CodingTheory.reedSolomonCode_mul`, `CodingTheory.grsCode_mul`,
  `CodingTheory.finrank_grsCode_sq`, `CodingTheory.IsEquivalentReedSolomon`,
  `CodingTheory.isEquivalentReedSolomon_iff_exists_grsCode`,
  `TauCeti.IsMonomialEquivalent.isEquivalentReedSolomon_iff`,
  `CodingTheory.IsEquivalentReedSolomon.euclideanDual`,
  `TauCeti.IsMDS.isEquivalentReedSolomon_of_finrank_le_two`.
* `CodingTheory.not_isEquivalentReedSolomon_of_two_mul_finrank_le_finrank_sq`,
  `CodingTheory.rothLempelMatrix`, `CodingTheory.rothLempelCode`,
  `CodingTheory.mem_rothLempelCode`, `CodingTheory.finrank_rothLempelCode`,
  `CodingTheory.isMDS_rothLempelCode_iff`, `CodingTheory.two_mul_le_finrank_rothLempelCode_sq`,
  `CodingTheory.not_isEquivalentReedSolomon_rothLempelCode`,
  `CodingTheory.isMDS_rothLempelCode_zmod_seven`,
  `CodingTheory.not_isEquivalentReedSolomon_rothLempelCode_zmod_seven`.

## References

* Lingfei Jin, Liming Ma, Chaoping Xing, Haiyan Zhou, *New families of non-Reed-Solomon MDS
  codes*, arXiv:2411.14779 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Polynomial TauCeti
open scoped Matrix Pointwise

/-! ### Schur products, monomial covariance, and the symmetric-square dimension bound -/

section SchurProduct
open TauCeti
variable {R ι κ : Type*}

section Semiring
variable [Semiring R]

namespace TauCeti.LinearCode

/-- `C₁ * C₂` is the `R`-linear span of coordinatewise products `x * y` (`x ∈ C₁, y ∈ C₂`). -/
theorem mul_eq_span_image2 (C₁ C₂ : LinearCode R ι) :
    C₁ * C₂ = Submodule.span R (Set.image2 (· * ·) (C₁ : Set (ι → R)) (C₂ : Set (ι → R))) :=
  le_antisymm (Submodule.mul_le.mpr fun _ hx _ hy ↦
    Submodule.subset_span (Set.mem_image2_of_mem hx hy))
    (Submodule.span_le.mpr fun _ ⟨_, hx, _, hy, h⟩ ↦ h ▸ Submodule.mul_mem_mul hx hy)

/-- The Schur square `C ^ 2` of a linear code equals `C * C`. -/
theorem sq_eq_mul_self (C : LinearCode R ι) : C ^ 2 = C * C := by
  rw [Submodule.pow_succ, Submodule.pow_one]

/-- Coordinatewise product of codewords from `C₁` and `C₂` lies in `C₁ * C₂`. -/
theorem mul_mem_mul_of_mem {C₁ C₂ : LinearCode R ι} {x y : ι → R}
    (hx : x ∈ C₁) (hy : y ∈ C₂) : x * y ∈ C₁ * C₂ := Submodule.mul_mem_mul hx hy

/-- Coordinatewise product of codewords from `C` lies in `C ^ 2`. -/
theorem sq_mem_sq_of_mem {C : LinearCode R ι} {x y : ι → R}
    (hx : x ∈ C) (hy : y ∈ C) : x * y ∈ C ^ 2 := by
  rw [LinearCode.sq_eq_mul_self]; exact LinearCode.mul_mem_mul_of_mem hx hy

@[gcongr]
theorem sq_mono {C D : LinearCode R ι} (h : C ≤ D) : C ^ 2 ≤ D ^ 2 := by
  rw [LinearCode.sq_eq_mul_self, LinearCode.sq_eq_mul_self]; exact mul_le_mul' h h

end TauCeti.LinearCode

end Semiring

section CommSemiring
variable [CommSemiring R]

namespace CodingTheory

theorem monomialEquiv_mul (u₁ u₂ : ι → Rˣ) (e : ι ≃ κ) (x y : ι → R) :
    monomialEquiv (u₁ * u₂) e (x * y) = monomialEquiv u₁ e x * monomialEquiv u₂ e y := by
  ext j; simp only [monomialEquiv_apply, Pi.mul_apply, Units.val_mul]; ring

end CodingTheory

namespace TauCeti.LinearCode

/-- Pushing `C₁ * C₂` forward along `monomialEquiv (u₁ * u₂) e` equals the product of pushes. -/
theorem map_monomialEquiv_mul (u₁ u₂ : ι → Rˣ) (e : ι ≃ κ) (C₁ C₂ : LinearCode R ι) :
    (C₁ * C₂).map (monomialEquiv (u₁ * u₂) e : (ι → R) →ₗ[R] (κ → R)) =
      C₁.map (monomialEquiv u₁ e : (ι → R) →ₗ[R] (κ → R)) *
        C₂.map (monomialEquiv u₂ e : (ι → R) →ₗ[R] (κ → R)) := by
  refine le_antisymm ?_ (Submodule.mul_le.mpr ?_)
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]; intro x hx y hy
    rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, CodingTheory.monomialEquiv_mul]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, ← CodingTheory.monomialEquiv_mul]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)

/-- Pushing `C ^ 2` forward along `monomialEquiv (u * u) e` yields the square of the image. -/
theorem map_monomialEquiv_sq (u : ι → Rˣ) (e : ι ≃ κ) (C : LinearCode R ι) :
    (C ^ 2).map (monomialEquiv (u * u) e : (ι → R) →ₗ[R] (κ → R)) =
      (C.map (monomialEquiv u e : (ι → R) →ₗ[R] (κ → R))) ^ 2 := by
  rw [LinearCode.sq_eq_mul_self, LinearCode.sq_eq_mul_self, LinearCode.map_monomialEquiv_mul]

end TauCeti.LinearCode

namespace TauCeti.IsMonomialEquivalent

/-- Monomial equivalence is preserved by taking Schur squares. -/
theorem sq {C : LinearCode R ι} {D : LinearCode R κ}
    (h : IsMonomialEquivalent C D) : IsMonomialEquivalent (C ^ 2) (D ^ 2) := by
  obtain ⟨u, e, rfl⟩ := isMonomialEquivalent_iff.mp h
  exact isMonomialEquivalent_iff.mpr ⟨u * u, e, LinearCode.map_monomialEquiv_sq u e C⟩

/-- Monomially equivalent codes have equal Schur-square dimensions. -/
theorem finrank_sq_eq {C : LinearCode R ι} {D : LinearCode R κ}
    (h : IsMonomialEquivalent C D) : Module.finrank R ↥(C ^ 2) = Module.finrank R ↥(D ^ 2) :=
  h.sq.finrank_eq

/-- Monomially equivalent codes have equal Schur-square minimum Hamming distances. -/
theorem hammingMinDist_sq_eq [Fintype ι] [Fintype κ] [DecidableEq R]
    {C : LinearCode R ι} {D : LinearCode R κ} (h : IsMonomialEquivalent C D) :
    ((C ^ 2 : LinearCode R ι) : Set (ι → R)).hammingMinDist =
      ((D ^ 2 : LinearCode R κ) : Set (κ → R)).hammingMinDist := h.sq.hammingMinDist_eq

end TauCeti.IsMonomialEquivalent

end CommSemiring

section Field
variable {F : Type*} [Field F]

namespace CodingTheory

theorem reindex_mul (C₁ C₂ : LinearCode F ι) (e : κ ≃ ι) :
    reindex (C₁ * C₂) e = reindex C₁ e * reindex C₂ e := by
  have h := LinearCode.map_monomialEquiv_mul (1 : ι → Fˣ) 1 e.symm C₁ C₂
  rw [one_mul, monomialEquiv_one, Equiv.symm_symm] at h
  rw [reindex_def, reindex_def, reindex_def, h]

theorem reindex_sq (C : LinearCode F ι) (e : κ ≃ ι) : reindex (C ^ 2) e = (reindex C e) ^ 2 := by
  rw [LinearCode.sq_eq_mul_self, LinearCode.sq_eq_mul_self, reindex_mul]

end CodingTheory

namespace TauCeti.IsPermutationEquivalent

/-- Permutation equivalence is preserved by taking Schur squares. -/
theorem sq {C : LinearCode F ι} {D : LinearCode F κ}
    (h : IsPermutationEquivalent C D) : IsPermutationEquivalent (C ^ 2) (D ^ 2) := by
  obtain ⟨e, rfl⟩ := isPermutationEquivalent_iff.mp h
  refine isPermutationEquivalent_iff.mpr ⟨e, ?_⟩
  rw [← reindex_def (C := C) e.symm, ← reindex_def (C := C ^ 2) e.symm, CodingTheory.reindex_sq]

end TauCeti.IsPermutationEquivalent

namespace TauCeti.LinearCode

/-- **Symmetric-square dimension upper bound**: `Module.finrank F ↥(C ^ 2) ≤ min n (k*(k+1)/2)`. -/
theorem finrank_sq_le [Fintype ι] (C : LinearCode F ι) :
    Module.finrank F ↥(C ^ 2) ≤
      min (Fintype.card ι) (Module.finrank F C * (Module.finrank F C + 1) / 2) := by
  refine le_min ((Submodule.finrank_le (C ^ 2)).trans_eq (Module.finrank_fintype_fun_eq_card F)) ?_
  let k := Module.finrank F C; let b := Module.finBasis F C
  let g := Sym2.lift ⟨fun i j : Fin k ↦ (b i : ι → F) * (b j : ι → F), fun _ _ ↦ mul_comm _ _⟩
  have hle : C ^ 2 ≤ Submodule.span F (Set.range g) := by
    rw [LinearCode.sq_eq_mul_self, Submodule.mul_le]; intro x hx y hy
    have hrep (z : C) : (z : ι → F) = ∑ i : Fin k, b.repr z i • (b i : ι → F) := by
      simpa only [Submodule.coe_sum, SetLike.val_smul] using
        (congrArg Subtype.val (b.sum_repr z)).symm
    have hxy : x * y = (⟨x, hx⟩ : C).val * (⟨y, hy⟩ : C).val := rfl
    rw [hxy, hrep ⟨x, hx⟩, hrep ⟨y, hy⟩, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Submodule.sum_mem _ fun j _ ↦ by
      rw [smul_mul_smul_comm]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s(i, j), rfl⟩)
  calc Module.finrank F ↥(C ^ 2) ≤ Module.finrank F (Submodule.span F (Set.range g)) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Sym2 (Fin k)) := finrank_range_le_card g
    _ = k * (k + 1) / 2 := by
        rw [Sym2.card, Fintype.card_fin, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

end TauCeti.LinearCode

end Field
end SchurProduct

namespace CodingTheory
open TauCeti

/-! ### Polynomial-subspace evaluation codes and monomial-set evaluation codes -/

section PolySubspaceEval
section CommSemiring
variable {R ι : Type*} [CommSemiring R]

/-- Evaluation linear map from a submodule `V ≤ R[X]` to `ι → R` along `α : ι → R`. -/
def polySubspaceEvalLinearMap (V : Submodule R R[X]) (α : ι → R) : V →ₗ[R] (ι → R) where
  toFun f i := f.val.eval (α i); map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp

theorem polySubspaceEvalLinearMap_def (V : Submodule R R[X]) (α : ι → R) :
    polySubspaceEvalLinearMap V α =
      { toFun := fun f i ↦ f.val.eval (α i)
        map_add' := fun _ _ ↦ by ext i; simp
        map_smul' := fun _ _ ↦ by ext i; simp } := (rfl)

@[simp, grind =]
theorem polySubspaceEvalLinearMap_apply (V : Submodule R R[X]) (α : ι → R) (f : V) (i : ι) :
    polySubspaceEvalLinearMap V α f i = f.val.eval (α i) := (rfl)

/-- The linear code obtained by evaluating all polynomials in `V ≤ R[X]` at `α : ι → R`. -/
def polySubspaceEvalCode (V : Submodule R R[X]) (α : ι → R) : LinearCode R ι :=
  LinearMap.range (polySubspaceEvalLinearMap V α)

theorem polySubspaceEvalCode_def (V : Submodule R R[X]) (α : ι → R) :
    polySubspaceEvalCode V α = LinearMap.range (polySubspaceEvalLinearMap V α) := (rfl)

@[simp, grind =]
theorem mem_polySubspaceEvalCode {V : Submodule R R[X]} {α : ι → R} {x : ι → R} :
    x ∈ polySubspaceEvalCode V α ↔ ∃ f ∈ V, ∀ i, f.eval (α i) = x i := by
  rw [polySubspaceEvalCode_def, LinearMap.mem_range]
  exact ⟨fun ⟨⟨f, hf⟩, h⟩ ↦ ⟨f, hf, fun i ↦ congrFun h i⟩, fun ⟨f, hf, h⟩ ↦ ⟨⟨f, hf⟩, funext h⟩⟩

@[gcongr]
theorem polySubspaceEvalCode_mono {V₁ V₂ : Submodule R R[X]} (h : V₁ ≤ V₂) (α : ι → R) :
    polySubspaceEvalCode V₁ α ≤ polySubspaceEvalCode V₂ α := fun _ hx ↦
  let ⟨f, hf, hfx⟩ := mem_polySubspaceEvalCode.mp hx; mem_polySubspaceEvalCode.mpr ⟨f, h hf, hfx⟩

private def evalPiAlgHom (α : ι → R) : R[X] →ₐ[R] (ι → R) where
  toFun f i := f.eval (α i); map_one' := funext fun _ ↦ eval_one
  map_mul' _ _ := funext fun _ ↦ eval_mul; map_zero' := funext fun _ ↦ eval_zero
  map_add' _ _ := funext fun _ ↦ eval_add; commutes' _ := funext fun _ ↦ eval_C

private theorem polySubspaceEvalCode_eq_map (V : Submodule R R[X]) (α : ι → R) :
    polySubspaceEvalCode V α = V.map (evalPiAlgHom α).toLinearMap := by
  ext x; rw [mem_polySubspaceEvalCode, Submodule.mem_map]
  exact ⟨fun ⟨f, hf, h⟩ ↦ ⟨f, hf, funext h⟩, fun ⟨f, hf, h⟩ ↦ ⟨f, hf, fun i ↦ congrFun h i⟩⟩

/-- Schur product of evaluation codes corresponds to submodule multiplication in `R[X]`. -/
theorem polySubspaceEvalCode_mul (V₁ V₂ : Submodule R R[X]) (α : ι → R) :
    polySubspaceEvalCode V₁ α * polySubspaceEvalCode V₂ α = polySubspaceEvalCode (V₁ * V₂) α := by
  rw [polySubspaceEvalCode_eq_map, polySubspaceEvalCode_eq_map, polySubspaceEvalCode_eq_map,
    Submodule.map_mul]

/-- Schur square of an evaluation code corresponds to squaring `V` in `R[X]`. -/
theorem polySubspaceEvalCode_sq (V : Submodule R R[X]) (α : ι → R) :
    (polySubspaceEvalCode V α) ^ 2 = polySubspaceEvalCode (V ^ 2) α := by
  rw [LinearCode.sq_eq_mul_self, Submodule.pow_succ, Submodule.pow_one, polySubspaceEvalCode_mul]

end CommSemiring

section PolyEvalMDS
variable {F ι : Type*} [Field F]

@[simp]
theorem polySubspaceEvalCode_degreeLT_eq_reedSolomonCode (α : ι → F) (k : ℕ) :
    polySubspaceEvalCode (Polynomial.degreeLT F k) α = reedSolomonCode α k := by
  ext x; rw [mem_polySubspaceEvalCode, mem_reedSolomonCode]

variable [Fintype ι]

/-- **Root-count and nodal-`gcd` degree identity** for an injective locus `α : ι → F`. -/
theorem natDegree_gcd_prod_X_sub_C_eq_card_filter_eval_zero [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (f : F[X]) :
    Polynomial.natDegree (EuclideanDomain.gcd f (∏ i : ι, (Polynomial.X - Polynomial.C (α i)))) =
      (Finset.univ.filter fun i ↦ f.eval (α i) = 0).card := by
  classical
  let N : F[X] := ∏ i : ι, (Polynomial.X - Polynomial.C (α i))
  let Z := Finset.univ.filter fun i ↦ f.eval (α i) = 0
  let PZ : F[X] := ∏ i ∈ Z, (Polynomial.X - Polynomial.C (α i))
  let Q : F[X] := ∏ i ∈ Finset.univ \ Z, (Polynomial.X - Polynomial.C (α i))
  let g : F[X] := EuclideanDomain.gcd f N
  have hN : N = PZ * Q := (Finset.prod_sdiff (Finset.subset_univ Z)).symm.trans (mul_comm _ _)
  have hPZdvdF : PZ ∣ f := Finset.prod_dvd_of_coprime
    (fun _ _ _ _ hij ↦ Polynomial.pairwise_coprime_X_sub_C hα hij)
    fun _ hi ↦ Polynomial.dvd_iff_isRoot.mpr (Finset.mem_filter.mp hi).2
  have hcopQ : IsCoprime Q g := IsCoprime.prod_left fun i hi ↦
    (EuclideanDomain.dvd_or_coprime _ _ (Polynomial.irreducible_X_sub_C (α i))).resolve_left
      fun hdvd ↦ (Finset.mem_sdiff.mp hi).2 <| Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        Polynomial.dvd_iff_isRoot.mp (hdvd.trans (EuclideanDomain.gcd_dvd_left f N))⟩
  have hgdvdN : g ∣ PZ * Q := hN ▸ EuclideanDomain.gcd_dvd_right f N
  rw [Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated
    (associated_of_dvd_dvd (hcopQ.symm.dvd_of_dvd_mul_right hgdvdN)
      (EuclideanDomain.dvd_gcd hPZdvdF ⟨Q, hN⟩)))]
  exact Polynomial.natDegree_finsetProd_X_sub_C_eq_card Z α

/-- Equivalence between bounding evaluation roots on `α` and bounding `natDegree (gcd f N)`. -/
theorem card_filter_eval_eq_zero_le_iff_natDegree_gcd_le [DecidableEq F]
    {α : ι → F} (hα : Function.Injective α) (f : F[X]) (k : ℕ) :
    (Finset.univ.filter fun i ↦ f.eval (α i) = 0).card ≤ k - 1 ↔
      Polynomial.natDegree
          (EuclideanDomain.gcd f (∏ i : ι, (Polynomial.X - Polynomial.C (α i)))) ≤ k - 1 := by
  rw [natDegree_gcd_prod_X_sub_C_eq_card_filter_eval_zero hα f]

/-- Injectivity of `polySubspaceEvalLinearMap V α` under a uniform root-count bound `≤ k - 1`. -/
theorem injective_polySubspaceEvalLinearMap_of_card_filter_eval_le [DecidableEq F]
    {V : Submodule F F[X]} {α : ι → F} {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hroots : ∀ f ∈ V, f ≠ 0 → (Finset.univ.filter fun i ↦ f.eval (α i) = 0).card ≤ k - 1) :
    Function.Injective (polySubspaceEvalLinearMap V α) := by
  rw [injective_iff_map_eq_zero]; rintro ⟨f, hfV⟩ h0; by_contra hfne
  have hall : (Finset.univ.filter fun i ↦ f.eval (α i) = 0) = Finset.univ := by
    ext i; have hi : f.eval (α i) = 0 := congrFun h0 i; simp [hi]
  have hle := hroots f hfV (fun h ↦ hfne (Subtype.ext h)); rw [hall, Finset.card_univ] at hle; omega

/-- Dimension of `polySubspaceEvalCode V α` under the root-count MDS condition. -/
theorem finrank_polySubspaceEvalCode_of_card_filter_eval_le [DecidableEq F]
    {V : Submodule F F[X]} {α : ι → F} {k : ℕ} (hdim : Module.finrank F V = k)
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hroots : ∀ f ∈ V, f ≠ 0 → (Finset.univ.filter fun i ↦ f.eval (α i) = 0).card ≤ k - 1) :
    Module.finrank F (polySubspaceEvalCode V α) = k := by
  rw [polySubspaceEvalCode_def, LinearMap.finrank_range_of_inj
    (injective_polySubspaceEvalLinearMap_of_card_filter_eval_le hk1 hk hroots), hdim]

/-- Minimum Hamming distance of `polySubspaceEvalCode V α` under the root-count MDS condition. -/
theorem hammingMinDist_polySubspaceEvalCode_of_card_filter_eval_le [DecidableEq F]
    {V : Submodule F F[X]} {α : ι → F} {k : ℕ} (hdim : Module.finrank F V = k)
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hroots : ∀ f ∈ V, f ≠ 0 → (Finset.univ.filter fun i ↦ f.eval (α i) = 0).card ≤ k - 1) :
    (polySubspaceEvalCode V α : Set (ι → F)).hammingMinDist = Fintype.card ι - k + 1 := by
  have hrank := finrank_polySubspaceEvalCode_of_card_filter_eval_le hdim hk1 hk hroots
  have hne : polySubspaceEvalCode V α ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hrank; omega
  have hub := finrank_add_hammingMinDist_le_card_add_one hne; rw [hrank] at hub
  refine le_antisymm (by omega) ?_
  have hlb : Fintype.card ι - k + 1 ≤
      ((polySubspaceEvalCode V α).toAddSubgroup : Set (ι → F)).hammingMinDist := by
    rw [Set.le_hammingMinDist_iff_hammingNorm fun h ↦ hne (Submodule.toAddSubgroup_injective h)]
    intro x hx hx0; obtain ⟨f, hfV, hfx⟩ := mem_polySubspaceEvalCode.mp hx
    have hf0 : f ≠ 0 := by rintro rfl; exact hx0 (funext fun i ↦ by simpa using (hfx i).symm)
    have hZ : (Finset.univ.filter fun i ↦ x i = 0).card ≤ k - 1 := by
      simpa [hfx] using hroots f hfV hf0
    have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (fun i ↦ x i = 0)
    rw [Finset.card_univ] at hpart
    have hwt : hammingNorm x = (Finset.univ.filter fun i ↦ ¬ x i = 0).card := (rfl)
    rw [← hwt] at hpart; omega
  simpa only [Submodule.coe_toAddSubgroup] using hlb

/-- **MDS criterion for polynomial-subspace evaluation codes**. -/
theorem isMDS_polySubspaceEvalCode_of_card_filter_eval_le [DecidableEq F]
    {V : Submodule F F[X]} {α : ι → F} {k : ℕ} (hdim : Module.finrank F V = k)
    (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hroots : ∀ f ∈ V, f ≠ 0 → (Finset.univ.filter fun i ↦ f.eval (α i) = 0).card ≤ k - 1) :
    IsMDS (polySubspaceEvalCode V α) := by
  have hrank := finrank_polySubspaceEvalCode_of_card_filter_eval_le hdim hk1 hk hroots
  have hne : polySubspaceEvalCode V α ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hrank; omega
  rw [isMDS_iff_of_ne_bot hne, hrank,
    hammingMinDist_polySubspaceEvalCode_of_card_filter_eval_le hdim hk1 hk hroots]; omega

/-- Equivalent `gcd`-degree MDS criterion for `polySubspaceEvalCode V α` along injective `α`. -/
theorem isMDS_polySubspaceEvalCode_of_natDegree_gcd_le [DecidableEq F]
    {V : Submodule F F[X]} {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    (hdim : Module.finrank F V = k) (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card ι)
    (hgcd : ∀ f ∈ V, f ≠ 0 → Polynomial.natDegree
      (EuclideanDomain.gcd f (∏ i : ι, (Polynomial.X - Polynomial.C (α i)))) ≤ k - 1) :
    IsMDS (polySubspaceEvalCode V α) :=
  isMDS_polySubspaceEvalCode_of_card_filter_eval_le hdim hk1 hk fun f hfV hf0 ↦
    (card_filter_eval_eq_zero_le_iff_natDegree_gcd_le hα f k).mpr (hgcd f hfV hf0)

end PolyEvalMDS

/-! ### Monomial spans and monomial-set evaluation codes -/

section MonomialSpan

/-- The `R`-submodule of `R[X]` spanned by `{X ^ i : i ∈ I}` for `I : Finset ℕ`. -/
def monomialSpan (R : Type*) [Semiring R] (I : Finset ℕ) : Submodule R R[X] :=
  Submodule.span R ((fun i : ℕ ↦ (Polynomial.X : R[X]) ^ i) '' (I : Set ℕ))

theorem monomialSpan_def (R : Type*) [Semiring R] (I : Finset ℕ) :
    monomialSpan R I =
      Submodule.span R ((fun i : ℕ ↦ (Polynomial.X : R[X]) ^ i) '' (I : Set ℕ)) := (rfl)

@[simp, grind =]
theorem mem_monomialSpan_iff {R : Type*} [Semiring R] {I : Finset ℕ} {f : R[X]} :
    f ∈ monomialSpan R I ↔ f.support ⊆ I := by
  refine ⟨fun hf ↦ ?_, fun hsupp ↦ ?_⟩
  · rw [monomialSpan_def] at hf; induction hf using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, hi, rfl⟩ := hx; intro j hj
      have hj' : j ∈ (Polynomial.monomial i (1 : R)).support := by
        simpa [Polynomial.X_pow_eq_monomial] using hj
      simpa [Finset.mem_singleton.mp (Polynomial.support_monomial_subset i (1 : R) hj')] using hi
    | zero => simp
    | add _ _ _ _ hx hy => exact Polynomial.support_add.trans (Finset.union_subset hx hy)
    | smul c x _ hx => exact fun j hj ↦ hx (Polynomial.mem_support_iff.mpr fun h0 ↦
        Polynomial.mem_support_iff.mp hj (by simp [h0]))
  · rw [Polynomial.as_sum_support_C_mul_X_pow f]; exact Submodule.sum_mem _ fun i hi ↦ by
      rw [← Polynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hsupp hi, rfl⟩)

/-- On `Finset.range k`, `monomialSpan R (Finset.range k)` equals `Polynomial.degreeLT R k`. -/
theorem monomialSpan_range_eq_degreeLT (R : Type*) [Semiring R] (k : ℕ) :
    monomialSpan R (Finset.range k) = Polynomial.degreeLT R k := by
  ext f; rw [mem_monomialSpan_iff, Polynomial.mem_degreeLT]
  by_cases hf : f = 0
  · subst hf; simp
  · rw [← Polynomial.natDegree_lt_iff_degree_lt hf]
    exact ⟨fun h ↦ Finset.mem_range.mp (h (Polynomial.natDegree_mem_support_of_ne_zero hf)),
      fun h i hi ↦ Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp i hi).trans_lt h)⟩

/-- Canonical basis `{X ^ i : i ∈ I}` of `monomialSpan F I` over a field `F`. -/
def monomialSpanBasis (F : Type*) [Field F] (I : Finset ℕ) : Module.Basis I F (monomialSpan F I) :=
  have hli : LinearIndependent F (fun i : I ↦ (Polynomial.X : F[X]) ^ (i : ℕ)) := by
    have hcoe : (fun i : I ↦ (Polynomial.X : F[X]) ^ (i : ℕ)) =
        (Polynomial.basisMonomials F ∘ Subtype.val) := by
      ext1 i; simp [Polynomial.coe_basisMonomials, Polynomial.X_pow_eq_monomial]
    rw [hcoe]
    exact (Polynomial.basisMonomials F).linearIndependent.comp Subtype.val Subtype.val_injective
  have hspan : Submodule.span F (Set.range fun i : I ↦ (Polynomial.X : F[X]) ^ (i : ℕ)) =
      monomialSpan F I := by rw [monomialSpan_def]; congr 1; ext p; simp
  (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

@[simp]
theorem coe_monomialSpanBasis_apply (F : Type*) [Field F] (I : Finset ℕ) (i : I) :
    (monomialSpanBasis F I i : F[X]) = (Polynomial.X : F[X]) ^ (i : ℕ) := by
  simp [monomialSpanBasis]

@[simp]
theorem finrank_monomialSpan (F : Type*) [Field F] (I : Finset ℕ) :
    Module.finrank F (monomialSpan F I) = I.card := by
  rw [Module.finrank_eq_card_basis (monomialSpanBasis F I), Fintype.card_coe]

/-- Any polynomial in `monomialSpan R I` (for nonempty `I`) has `natDegree ≤ I.max' hI`. -/
theorem natDegree_le_max'_of_mem_monomialSpan {R : Type*} [Semiring R] {I : Finset ℕ}
    {f : R[X]} (hf : f ∈ monomialSpan R I) (hI : I.Nonempty) : f.natDegree ≤ I.max' hI := by
  by_cases hf0 : f = 0
  · simp [hf0]
  · exact Finset.le_max' I f.natDegree
      (mem_monomialSpan_iff.mp hf (Polynomial.natDegree_mem_support_of_ne_zero hf0))

/-- Multiplying two monomial spans corresponds to taking the Minkowski sumset `I + J`. -/
theorem monomialSpan_mul {R : Type*} [CommSemiring R] (I J : Finset ℕ) :
    monomialSpan R I * monomialSpan R J = monomialSpan R (I + J) := by
  rw [monomialSpan_def, monomialSpan_def, monomialSpan_def, Submodule.span_mul_span]
  congr 1; ext p; simp only [Set.mem_mul, Set.mem_image, Finset.mem_coe, Finset.mem_add]
  refine ⟨fun ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, h⟩ ↦ ⟨i + j, ⟨i, hi, j, hj, rfl⟩, ?_⟩,
    fun ⟨_, ⟨i, hi, j, hj, rfl⟩, h⟩ ↦ ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, ?_⟩⟩
  · exact h ▸ pow_add _ _ _
  · exact h ▸ (pow_add _ _ _).symm

/-- Squaring a monomial span yields the monomial span of `I + I`. -/
theorem monomialSpan_sq {R : Type*} [CommSemiring R] (I : Finset ℕ) :
    (monomialSpan R I) ^ 2 = monomialSpan R (I + I) := by
  rw [Submodule.pow_succ, Submodule.pow_one, monomialSpan_mul]

/-- The **monomial-set evaluation code** `monomialEvalCode α I`. -/
def monomialEvalCode {R ι : Type*} [CommSemiring R] (α : ι → R) (I : Finset ℕ) : LinearCode R ι :=
  polySubspaceEvalCode (monomialSpan R I) α

theorem monomialEvalCode_def {R ι : Type*} [CommSemiring R] (α : ι → R) (I : Finset ℕ) :
    monomialEvalCode α I = polySubspaceEvalCode (monomialSpan R I) α := (rfl)

@[simp, grind =]
theorem mem_monomialEvalCode {R ι : Type*} [CommSemiring R] {α : ι → R} {I : Finset ℕ}
    {x : ι → R} :
    x ∈ monomialEvalCode α I ↔ ∃ f : R[X], f.support ⊆ I ∧ ∀ i, f.eval (α i) = x i := by
  simp [monomialEvalCode_def]

@[simp]
theorem monomialEvalCode_range_eq_reedSolomonCode {F ι : Type*} [Field F] (α : ι → F) (k : ℕ) :
    monomialEvalCode α (Finset.range k) = reedSolomonCode α k := by
  rw [monomialEvalCode_def, monomialSpan_range_eq_degreeLT,
    polySubspaceEvalCode_degreeLT_eq_reedSolomonCode]

@[simp]
theorem monomialEvalCode_mul {R ι : Type*} [CommSemiring R] (α : ι → R) (I J : Finset ℕ) :
    monomialEvalCode α I * monomialEvalCode α J = monomialEvalCode α (I + J) := by
  rw [monomialEvalCode_def, monomialEvalCode_def, polySubspaceEvalCode_mul, monomialSpan_mul,
    ← monomialEvalCode_def]

@[simp]
theorem monomialEvalCode_sq {R ι : Type*} [CommSemiring R] (α : ι → R) (I : Finset ℕ) :
    (monomialEvalCode α I) ^ 2 = monomialEvalCode α (I + I) := by
  rw [LinearCode.sq_eq_mul_self, monomialEvalCode_mul]

/-- When `α` is injective and `∀ i ∈ I, i < Fintype.card ι`, `monomialEvalCode α I` has
dimension `I.card`. -/
theorem finrank_monomialEvalCode_of_lt_card {F ι : Type*} [Field F] [Fintype ι]
    {α : ι → F} (hα : Function.Injective α) {I : Finset ℕ}
    (hI : ∀ i ∈ I, i < Fintype.card ι) : Module.finrank F (monomialEvalCode α I) = I.card := by
  have hinj : Function.Injective (polySubspaceEvalLinearMap (monomialSpan F I) α) := by
    rw [injective_iff_map_eq_zero]; rintro ⟨f, hf⟩ h0; ext1
    have hdeg : f.degree < (Finset.univ : Finset ι).card := by
      by_cases hf0 : f = 0
      · simp [hf0]
      · refine (Polynomial.natDegree_lt_iff_degree_lt hf0).mp ?_; rw [Finset.card_univ]
        exact hI f.natDegree
          (mem_monomialSpan_iff.mp hf (Polynomial.natDegree_mem_support_of_ne_zero hf0))
    exact Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hα.injOn hdeg
      fun i _ ↦ congrFun h0 i
  rw [monomialEvalCode_def, polySubspaceEvalCode_def, LinearMap.finrank_range_of_inj hinj,
    finrank_monomialSpan]

end MonomialSpan
end PolySubspaceEval

/-! ### GRS Schur squares, `IsEquivalentReedSolomon`, and low-dimension MDS classification -/

section GRSSchurProduct
variable {F ι : Type*} [Field F]

private lemma finset_range_add_range {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    Finset.range k₁ + Finset.range k₂ = Finset.range (k₁ + k₂ - 1) := by
  ext n; simp only [Finset.mem_add, Finset.mem_range]
  refine ⟨fun ⟨_, _, _, _, h⟩ ↦ by omega, fun hn ↦ ?_⟩
  by_cases hlt : n < k₁
  · exact ⟨n, hlt, 0, by omega, add_zero n⟩
  · exact ⟨k₁ - 1, by omega, n - (k₁ - 1), by omega, by omega⟩

/-- Schur product of two Reed–Solomon codes with `1 ≤ k₁, k₂`. -/
theorem reedSolomonCode_mul (α : ι → F) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    reedSolomonCode α k₁ * reedSolomonCode α k₂ = reedSolomonCode α (k₁ + k₂ - 1) := by
  rw [← monomialEvalCode_range_eq_reedSolomonCode, ← monomialEvalCode_range_eq_reedSolomonCode,
    ← monomialEvalCode_range_eq_reedSolomonCode, monomialEvalCode_mul,
    finset_range_add_range hk₁ hk₂]

/-- Schur square of a Reed–Solomon code with `1 ≤ k`. -/
theorem reedSolomonCode_sq (α : ι → F) {k : ℕ} (hk : 1 ≤ k) :
    (reedSolomonCode α k) ^ 2 = reedSolomonCode α (2 * k - 1) := by
  rw [LinearCode.sq_eq_mul_self, reedSolomonCode_mul α hk hk, two_mul]

/-- Schur product of two Generalized Reed–Solomon codes with `1 ≤ k₁, k₂`. -/
theorem grsCode_mul (α : ι → F) (v₁ v₂ : ι → Fˣ) {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) :
    grsCode α v₁ k₁ * grsCode α v₂ k₂ = grsCode α (v₁ * v₂) (k₁ + k₂ - 1) := by
  rw [grsCode_eq_map_reedSolomonCode α v₁ k₁, grsCode_eq_map_reedSolomonCode α v₂ k₂,
    ← LinearCode.map_monomialEquiv_mul, reedSolomonCode_mul α hk₁ hk₂,
    ← grsCode_eq_map_reedSolomonCode]

/-- Schur square of a Generalized Reed–Solomon code with `1 ≤ k`. -/
theorem grsCode_sq (α : ι → F) (v : ι → Fˣ) {k : ℕ} (hk : 1 ≤ k) :
    (grsCode α v k) ^ 2 = grsCode α (v * v) (2 * k - 1) := by
  rw [LinearCode.sq_eq_mul_self, grsCode_mul α v v hk hk, two_mul]

/-- Exact Schur-square dimension formula for Generalized Reed–Solomon codes. -/
theorem finrank_grsCode_sq [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank F ↥((grsCode α v k) ^ 2) = min (Fintype.card ι) (2 * k - 1) := by
  rw [grsCode_sq α v hk]
  by_cases hle : 2 * k - 1 ≤ Fintype.card ι
  · rw [finrank_grsCode hα _ hle, min_eq_right hle]
  · have hlt := Nat.le_of_not_ge hle
    rw [grsCode_eq_top_of_card_le hα _ hlt, finrank_top, Module.finrank_fintype_fun_eq_card F,
      min_eq_left hlt]

/-- Exact Schur-square dimension formula for standard Reed–Solomon codes. -/
theorem finrank_reedSolomonCode_sq [Fintype ι] {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank F ↥((reedSolomonCode α k) ^ 2) = min (Fintype.card ι) (2 * k - 1) := by
  have hsq := finrank_grsCode_sq hα (1 : ι → Fˣ) hk; rwa [← reedSolomonCode_def] at hsq

@[simp]
theorem reindex_reedSolomonCode {κ : Type*} (α : ι → F) (e : κ ≃ ι) (k : ℕ) :
    reindex (reedSolomonCode α k) e = reedSolomonCode (α ∘ e) k := by
  ext y; rw [mem_reindex]; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ?_⟩
  · obtain ⟨f, hf, hfx⟩ := mem_reedSolomonCode.mp hx
    exact mem_reedSolomonCode.mpr ⟨f, hf, fun j ↦ by simpa [hxy j] using hfx (e j)⟩
  · obtain ⟨f, hf, hfy⟩ := mem_reedSolomonCode.mp hy
    exact ⟨fun i ↦ f.eval (α i), mem_reedSolomonCode.mpr ⟨f, hf, fun _ ↦ rfl⟩, hfy⟩

end GRSSchurProduct

section EquivRS
variable {F ι : Type*} [Field F]

/-- A linear code `C ≤ ι → F` is **equivalent to a Reed–Solomon code** if it is monomially
equivalent to `reedSolomonCode α (Module.finrank F C)` for some injective locus `α : ι → F`. -/
def IsEquivalentReedSolomon (C : LinearCode F ι) : Prop :=
  ∃ α : ι → F, Function.Injective α ∧
    IsMonomialEquivalent C (reedSolomonCode α (Module.finrank F C))

theorem isEquivalentReedSolomon_def (C : LinearCode F ι) :
    IsEquivalentReedSolomon C ↔ ∃ α : ι → F, Function.Injective α ∧
      IsMonomialEquivalent C (reedSolomonCode α (Module.finrank F C)) := Iff.rfl

private lemma map_monomialEquiv_symm_reedSolomonCode {κ : Type*} (u : ι → Fˣ) (e : ι ≃ κ)
    (α : κ → F) (k : ℕ) :
    (reedSolomonCode α k).map ((monomialEquiv u e).symm : (κ → F) →ₗ[F] (ι → F)) =
      grsCode (α ∘ e) u⁻¹ k := by
  ext x; rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, mem_reedSolomonCode, mem_grsCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ⟨fun h i ↦ ?_, fun h j ↦ ?_⟩
  · have hi := h (e i); rw [monomialEquiv_apply, Equiv.symm_apply_apply] at hi
    rw [Pi.inv_apply, Function.comp_apply, hi, ← mul_assoc, Units.inv_mul, one_mul]
  · have hi := h (e.symm j); rw [Pi.inv_apply, Function.comp_apply, Equiv.apply_symm_apply] at hi
    rw [monomialEquiv_apply, ← hi, ← mul_assoc, Units.mul_inv, one_mul]

/-- `C` is equivalent to a Reed–Solomon code iff `C = grsCode α v (Module.finrank F C)`. -/
theorem isEquivalentReedSolomon_iff_exists_grsCode {C : LinearCode F ι} :
    IsEquivalentReedSolomon C ↔
      ∃ (α : ι → F) (v : ι → Fˣ), Function.Injective α ∧
        C = grsCode α v (Module.finrank F C) := by
  rw [isEquivalentReedSolomon_def]; refine ⟨fun ⟨α, hα, hme⟩ ↦ ?_, fun ⟨α, v, hα, hC⟩ ↦ ?_⟩
  · obtain ⟨u, e, he⟩ := isMonomialEquivalent_iff.mp hme
    have hC : C = (reedSolomonCode α (Module.finrank F C)).map
        ((monomialEquiv u e).symm : (ι → F) →ₗ[F] (ι → F)) := by
      rw [← he, ← Submodule.map_comp, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
        LinearEquiv.refl_toLinearMap, Submodule.map_id]
    rw [map_monomialEquiv_symm_reedSolomonCode] at hC
    exact ⟨α ∘ e, u⁻¹, hα.comp e.injective, hC⟩
  · have hme := isMonomialEquivalent_grsCode_reedSolomonCode α v (Module.finrank F C)
    rw [← hC] at hme; exact ⟨α, hα, hme⟩

/-- Any code monomially equivalent to `reedSolomonCode β k` (arbitrary `k`) is RS-equivalent. -/
theorem isEquivalentReedSolomon_of_isMonomialEquivalent_reedSolomonCode [Finite ι] {κ : Type*}
    {C : LinearCode F ι} {β : κ → F} (hβ : Function.Injective β) {k : ℕ}
    (h : IsMonomialEquivalent C (reedSolomonCode β k)) : IsEquivalentReedSolomon C := by
  let _ := Fintype.ofFinite ι; obtain ⟨u, e, he⟩ := isMonomialEquivalent_iff.mp h
  let α : ι → F := β ∘ e; have hα : Function.Injective α := hβ.comp e.injective
  have hperm : IsMonomialEquivalent (reedSolomonCode β k) (reedSolomonCode α k) := by
    rw [← reindex_reedSolomonCode β e k]
    exact (isPermutationEquivalent_reindex (reedSolomonCode β k) e).symm.isMonomialEquivalent
  have hC := (isMonomialEquivalent_iff.mpr ⟨u, e, he⟩).trans hperm
  have hdim := hC.finrank_eq; rw [isEquivalentReedSolomon_def]; refine ⟨α, hα, ?_⟩
  by_cases hk : k ≤ Fintype.card ι
  · rwa [hdim, finrank_reedSolomonCode hα hk]
  · have htop := reedSolomonCode_eq_top_of_card_le hα (Nat.le_of_not_ge hk)
    have hdim_top : Module.finrank F C = Fintype.card ι := by
      rw [hdim, htop, finrank_top, Module.finrank_fintype_fun_eq_card F]
    rwa [hdim_top, reedSolomonCode_eq_top_of_card_le hα le_rfl, ← htop]

end EquivRS
end CodingTheory

namespace TauCeti.IsMonomialEquivalent
open TauCeti
variable {F ι : Type*} [Field F]

/-- Monomial equivalence preserves `CodingTheory.IsEquivalentReedSolomon`. -/
theorem isEquivalentReedSolomon_iff [Finite ι] {κ : Type*} [Finite κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsMonomialEquivalent C D) :
    CodingTheory.IsEquivalentReedSolomon C ↔ CodingTheory.IsEquivalentReedSolomon D :=
  ⟨fun hC ↦ let ⟨_, hα, hme⟩ := CodingTheory.isEquivalentReedSolomon_def C |>.mp hC
      CodingTheory.isEquivalentReedSolomon_of_isMonomialEquivalent_reedSolomonCode
        hα (h.symm.trans hme),
   fun hD ↦ let ⟨_, hβ, hme⟩ := CodingTheory.isEquivalentReedSolomon_def D |>.mp hD
      CodingTheory.isEquivalentReedSolomon_of_isMonomialEquivalent_reedSolomonCode
        hβ (h.trans hme)⟩

end TauCeti.IsMonomialEquivalent

namespace CodingTheory
section EquivRS
variable {F ι : Type*} [Field F]

/-- Every Generalized Reed–Solomon code on an injective locus is RS-equivalent. -/
theorem isEquivalentReedSolomon_grsCode [Finite ι] {α : ι → F} (hα : Function.Injective α)
    (v : ι → Fˣ) (k : ℕ) : IsEquivalentReedSolomon (grsCode α v k) :=
  isEquivalentReedSolomon_of_isMonomialEquivalent_reedSolomonCode hα
    (isMonomialEquivalent_grsCode_reedSolomonCode α v k)

/-- Every Reed–Solomon code on an injective locus is RS-equivalent. -/
theorem isEquivalentReedSolomon_reedSolomonCode [Finite ι] {α : ι → F}
    (hα : Function.Injective α) (k : ℕ) : IsEquivalentReedSolomon (reedSolomonCode α k) := by
  rw [reedSolomonCode_def]; exact isEquivalentReedSolomon_grsCode hα 1 k

/-- **Euclidean duality of Reed–Solomon equivalence**. -/
theorem IsEquivalentReedSolomon.euclideanDual [Fintype ι] {C : LinearCode F ι}
    (h : IsEquivalentReedSolomon C) : IsEquivalentReedSolomon C.euclideanDual := by
  obtain ⟨α, v, hα, hC⟩ := isEquivalentReedSolomon_iff_exists_grsCode.mp h
  have hk := (Submodule.finrank_le C).trans_eq (Module.finrank_fintype_fun_eq_card F)
  rw [hC, euclideanDual_grsCode hα v hk]; exact isEquivalentReedSolomon_grsCode hα _ _

@[simp]
theorem isEquivalentReedSolomon_euclideanDual_iff [Fintype ι] (C : LinearCode F ι) :
    IsEquivalentReedSolomon C.euclideanDual ↔ IsEquivalentReedSolomon C :=
  ⟨fun h ↦ by simpa only [Submodule.euclideanDual_euclideanDual] using h.euclideanDual,
    fun h ↦ h.euclideanDual⟩

private lemma span_add_smul_pair {V : Type*} [AddCommGroup V] [Module F V] (x y : V) (c : F) :
    Submodule.span F {x + c • y, y} = Submodule.span F {x, y} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ (rfl | rfl)
    · exact Submodule.add_mem _ (Submodule.subset_span (by simp))
        (Submodule.smul_mem _ c (Submodule.subset_span (by simp)))
    · exact Submodule.subset_span (by simp)
  · rintro _ (h1 | h2)
    · rw [h1]; simpa [add_sub_cancel_right] using Submodule.sub_mem _
        (Submodule.subset_span (by simp : x + c • y ∈ ({x + c • y, y} : Set V)))
        (Submodule.smul_mem _ c
          (Submodule.subset_span (by simp : y ∈ ({x + c • y, y} : Set V))))
    · rw [h2]; exact Submodule.subset_span (by simp)

private lemma not_linearIndepOn_pair_of_comb (G : Matrix (Fin 2) ι F) {i j : ι} (hij : i ≠ j)
    (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) (hsum : a • G.col i + b • G.col j = 0) :
    ¬ LinearIndepOn F G.col {i, j} := by
  classical
  intro hind
  let c : ι → F := fun x ↦ if x = i then a else if x = j then b else 0
  have hc : ∑ x ∈ ({i, j} : Finset ι), c x • G.col x = 0 := by
    rw [Finset.sum_pair hij]; simpa [c, hij, hij.symm] using hsum
  have hc0 := linearIndepOn_iff'.mp hind {i, j} c (by simp) hc
  exact hab.elim (fun ha ↦ ha (by simpa [c] using hc0 i (by simp)))
    fun hb ↦ hb (by simpa [c, hij.symm] using hc0 j (by simp))

private lemma mds_dim_two_basis_nonzero_first [Fintype ι] [Fintype F] [DecidableEq F]
    {C : LinearCode F ι} (hMDS : IsMDS C) (hk : Module.finrank F C = 2)
    (hcard : Fintype.card ι ≤ Fintype.card F) :
    ∃ h₀ h₁ : ι → F, C = Submodule.span F ({h₀, h₁} : Set (ι → F)) ∧
      (∀ i : ι, h₀ i ≠ 0) ∧ (∀ {i j : ι}, i ≠ j → h₁ i / h₀ i ≠ h₁ j / h₀ j) := by
  classical
  let b := (Module.finBasis F C).reindex (finCongr hk)
  let g₀ : ι → F := (b 0 : ι → F); let g₁ : ι → F := (b 1 : ι → F)
  let G : Matrix (Fin 2) ι F := Matrix.of fun r : Fin 2 ↦ (b r : ι → F)
  have hG := LinearCode.isGeneratorMatrix_of_basis b
  have hli := LinearCode.linearIndependent_row_of_basis b
  have hcols : ∀ s : Set ι, s.ncard = 2 → LinearIndepOn F G.col s := fun s hs ↦
    (LinearCode.isMDS_iff_linearIndepOn_col_of_isGeneratorMatrix hMDS.ne_bot hG hli).mp hMDS s
      (by rwa [hk])
  have hn2 : 2 ≤ Fintype.card ι := by
    have hle := Submodule.finrank_le C; rwa [Module.finrank_fintype_fun_eq_card F, hk] at hle
  have hother : ∀ k : ι, ∃ k' : ι, k' ≠ k := fun k ↦ by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (α := ι) (by omega)
    exact if hka : k = a then ⟨b, hka ▸ hab.symm⟩ else ⟨a, Ne.symm hka⟩
  have hpair : ∀ {i j : ι}, i ≠ j → g₀ i * g₁ j ≠ g₀ j * g₁ i := fun {i j} hij hdet ↦ by
    have hind := hcols {i, j} (by rw [Set.ncard_pair hij])
    by_cases hgi : g₁ i = 0 ∧ g₁ j = 0
    · have hg₀i : g₀ i ≠ 0 := fun h0 ↦ by
        obtain ⟨k', hkk'⟩ := hother i
        exact not_linearIndepOn_pair_of_comb G hkk'.symm 1 0 (Or.inl one_ne_zero)
          (by ext r; fin_cases r <;> simp [G, g₀, g₁, h0, hgi.1, Function.swap])
          (hcols {i, k'} (by rw [Set.ncard_pair hkk'.symm]))
      refine not_linearIndepOn_pair_of_comb G hij (g₀ j) (-g₀ i) (Or.inr (neg_ne_zero.mpr hg₀i))
        ?_ hind
      ext r; fin_cases r
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, G,
          Matrix.of_apply, Pi.zero_apply, neg_mul]; dsimp [g₀]; ring
      · simp [G, g₁, hgi.1, hgi.2, Function.swap]
    · have hab := if hj0 : g₁ j = 0 then Or.inr (neg_ne_zero.mpr fun hi0 ↦ hgi ⟨hi0, hj0⟩)
        else Or.inl hj0
      refine not_linearIndepOn_pair_of_comb G hij (g₁ j) (-g₁ i) hab ?_ hind
      ext r; fin_cases r <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
        G, Matrix.of_apply, Pi.zero_apply, neg_mul]
      · calc g₁ j * (b 0 : ι → F) i + -(g₁ i * (b 0 : ι → F) j)
            = g₀ i * g₁ j - g₀ j * g₁ i := by dsimp [g₀]; ring
          _ = 0 := sub_eq_zero.mpr hdet
      · dsimp [g₁]; ring
  have hCrange : C = Submodule.span F ({g₀, g₁} : Set (ι → F)) := by
    rw [← (LinearCode.isGeneratorMatrix_def C G).mp hG, Matrix.generatedBy_eq_span_rows]
    congr 1; ext x; simp [Fin.exists_fin_two, G, g₀, g₁, eq_comm]
  by_cases hall : ∀ i : ι, g₁ i ≠ 0
  · refine ⟨g₁, g₀, by rw [hCrange, Set.pair_comm], hall, fun {i j} hij hdiv ↦ ?_⟩
    rw [div_eq_div_iff (hall i) (hall j)] at hdiv; exact hpair hij hdiv
  · push Not at hall; obtain ⟨i₀, hi₀⟩ := hall
    have hg₀i₀ : g₀ i₀ ≠ 0 := by
      obtain ⟨j₁, hj₁⟩ := hother i₀; exact fun h0 ↦ hpair hj₁.symm (by simp [h0, hi₀])
    have hg₁_ne : ∀ j : ι, j ≠ i₀ → g₁ j ≠ 0 := fun j hj hgj ↦ hpair hj (by simp [hi₀, hgj])
    let S : Finset F := (Finset.univ.erase i₀).image fun j ↦ -(g₀ j / g₁ j)
    have hScard : S.card < Fintype.card F := (Finset.card_image_le).trans_lt (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]; omega)
    obtain ⟨c, -, hc⟩ := Finset.not_subset.mp fun hsub : Finset.univ ⊆ S ↦
      hScard.not_ge (Finset.card_univ (α := F) ▸ Finset.card_le_card hsub)
    have hh₀ : ∀ i : ι, (g₀ + c • g₁) i ≠ 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi; simpa [hi₀] using hg₀i₀
      · intro h0; apply hc
        refine Finset.mem_image.mpr ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩, ?_⟩
        rw [← neg_div, div_eq_iff (hg₁_ne i hi)]
        exact neg_eq_iff_add_eq_zero.mpr (by simpa [mul_comm] using h0)
    refine ⟨g₀ + c • g₁, g₁, by rw [hCrange, span_add_smul_pair], hh₀, fun {i j} hij hdiv ↦ ?_⟩
    rw [div_eq_div_iff (hh₀ i) (hh₀ j)] at hdiv
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdiv
    have h1 : g₀ i * g₁ j - g₀ j * g₁ i =
        g₁ j * (g₀ i + c * g₁ i) - g₁ i * (g₀ j + c * g₁ j) := by ring
    rw [← hdiv, sub_self] at h1; exact hpair hij (sub_eq_zero.mp h1)

end EquivRS
end CodingTheory

namespace TauCeti.IsMDS
open TauCeti
variable {F ι : Type*} [Field F]

/-- **Low-dimension MDS codes are Reed–Solomon**: over any finite field `F`, every MDS code `C` of
length `n ≤ |F|` and dimension `dim C ≤ 2` is equivalent to a Reed–Solomon code. -/
theorem isEquivalentReedSolomon_of_finrank_le_two [Fintype ι] [Fintype F] [DecidableEq F]
    {C : LinearCode F ι} (hMDS : IsMDS C) (hdim : Module.finrank F C ≤ 2)
    (hcard : Fintype.card ι ≤ Fintype.card F) : CodingTheory.IsEquivalentReedSolomon C := by
  classical
  have hne : C ≠ ⊥ := hMDS.ne_bot
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hne
  have hpos : 0 < Module.finrank F C := Module.finrank_pos
  interval_cases hk : Module.finrank F C
  · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    obtain ⟨w, hwC, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hCspan : C = Submodule.span F {w} := (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwC))
      (by rw [hk, finrank_span_singleton hw0])).symm
    have hd : (C : Set (ι → F)).hammingMinDist = Fintype.card ι := by
      have hm := hMDS.hammingMinDist_eq
      have h1 : 1 ≤ Fintype.card ι := by
        have hle := Submodule.finrank_le C; rwa [Module.finrank_fintype_fun_eq_card F, hk] at hle
      rw [hk] at hm; omega
    have hw_nz : ∀ i : ι, w i ≠ 0 := fun i hwi ↦ by
      have hsub : Function.support w ⊆ (Finset.univ.erase i : Set ι) := fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
        rintro rfl; exact hj hwi
      have hwt : hammingNorm w < Fintype.card ι := by
        rw [hammingNorm_eq_ncard_support]
        calc (Function.support w).ncard ≤ (Finset.univ.erase i : Set ι).ncard :=
              Set.ncard_le_ncard hsub
          _ = Fintype.card ι - 1 := by
              rw [Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ]
          _ < Fintype.card ι := by have : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩; omega
      have hle := Set.hammingMinDist_le_hammingNorm C.zero_mem hwC hw0; omega
    let v : ι → Fˣ := fun i ↦ Units.mk0 (w i) (hw_nz i)
    have hgrs : C = grsCode e v 1 := by
      rw [hCspan]; ext x; rw [Submodule.mem_span_singleton, mem_grsCode]; constructor
      · rintro ⟨c, rfl⟩
        exact ⟨Polynomial.C c, Polynomial.mem_degreeLT.mpr (by
          rw [Nat.cast_one]
          exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr Nat.zero_lt_one)),
          fun i ↦ by simp [v, mul_comm]⟩
      · rintro ⟨f, hf, hfx⟩
        have hle0 : f.degree ≤ 0 := by
          rw [Polynomial.mem_degreeLT, Nat.cast_one] at hf
          cases hdeg : f.degree with
          | bot => simp
          | coe d => rw [hdeg] at hf; simp [Nat.lt_one_iff.mp (WithBot.coe_lt_coe.mp hf)]
        refine ⟨f.coeff 0, funext fun i ↦ ?_⟩
        rw [Polynomial.eq_C_of_degree_le_zero hle0] at hfx; simpa [v, mul_comm] using hfx i
    exact CodingTheory.isEquivalentReedSolomon_iff_exists_grsCode.mpr
      ⟨e, v, e.injective, by rwa [hk]⟩
  · obtain ⟨h₀, h₁, hCspan, hh₀, hα_ne⟩ :=
      CodingTheory.mds_dim_two_basis_nonzero_first hMDS hk hcard
    let α : ι → F := fun i ↦ h₁ i / h₀ i
    have hα : Function.Injective α := fun _ _ hij ↦ by by_contra h; exact hα_ne h hij
    let v : ι → Fˣ := fun i ↦ Units.mk0 (h₀ i) (hh₀ i)
    have hCeq : C = grsCode α v 2 := by
      rw [← generatedBy_grsVandermonde, Matrix.generatedBy_eq_span_rows, hCspan]; congr 1; ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two]
      constructor <;> rintro (rfl | rfl)
      · exact Or.inl (funext fun i ↦ by simp [Matrix.row, v])
      · exact Or.inr (funext fun i ↦ by simp [Matrix.row, v, α, mul_div_cancel₀ _ (hh₀ i)])
      · exact Or.inl (funext fun i ↦ by simp [Matrix.row, v])
      · exact Or.inr (funext fun i ↦ by simp [Matrix.row, v, α, mul_div_cancel₀ _ (hh₀ i)])
    exact CodingTheory.isEquivalentReedSolomon_iff_exists_grsCode.mpr ⟨α, v, hα, by rwa [hk]⟩

end TauCeti.IsMDS

/-! ### Non-RS Schur-square criterion and Roth–Lempel non-RS MDS codes -/

section NonRSCriterion
variable {F ι : Type*} [Field F]

namespace CodingTheory

/-- **Non-RS Schur-square criterion**: any nonzero linear code `C` with
`2 * Module.finrank F C ≤ Module.finrank F ↥(C ^ 2)` is not equivalent to a Reed–Solomon code. -/
theorem not_isEquivalentReedSolomon_of_two_mul_finrank_le_finrank_sq [Finite ι]
    {C : LinearCode F ι} (hC : C ≠ ⊥)
    (hsq : 2 * Module.finrank F C ≤ Module.finrank F ↥(C ^ 2)) : ¬ IsEquivalentReedSolomon C := by
  let _ := Fintype.ofFinite ι; intro hRS
  obtain ⟨α, hα, hme⟩ := isEquivalentReedSolomon_def C |>.mp hRS
  have hnt : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC
  have hk1 : 1 ≤ Module.finrank F C := Module.finrank_pos
  have hdim_sq := hme.finrank_sq_eq; rw [finrank_reedSolomonCode_sq hα hk1] at hdim_sq
  have hle : Module.finrank F ↥(C ^ 2) ≤ 2 * Module.finrank F C - 1 :=
    hdim_sq.trans_le (min_le_right _ _)
  omega

end CodingTheory

namespace TauCeti.IsMDS

/-- MDS specialization of
`CodingTheory.not_isEquivalentReedSolomon_of_two_mul_finrank_le_finrank_sq`. -/
theorem not_isEquivalentReedSolomon_of_two_mul_finrank_le_finrank_sq
    [Fintype ι] [DecidableEq F] {C : LinearCode F ι} (hMDS : IsMDS C)
    (hsq : 2 * Module.finrank F C ≤ Module.finrank F ↥(C ^ 2)) :
    ¬ CodingTheory.IsEquivalentReedSolomon C :=
  CodingTheory.not_isEquivalentReedSolomon_of_two_mul_finrank_le_finrank_sq hMDS.ne_bot hsq

end TauCeti.IsMDS

end NonRSCriterion

namespace CodingTheory

section RothLempel
variable {F : Type*} [Field F]

/-- The **Roth–Lempel generator matrix** `M(β, δ, k) ∈ F^{k × (m + 2)}`. -/
def rothLempelMatrix {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ) : Matrix (Fin k) (Fin (m + 2)) F :=
  Matrix.of fun r : Fin k ↦
    Fin.addCases (fun j : Fin m ↦ β j ^ (r : ℕ))
      (fun t : Fin 2 ↦
        if t = 0 then (if (r : ℕ) + 2 = k then 1 else 0) + (if (r : ℕ) + 1 = k then δ else 0)
        else if (r : ℕ) + 1 = k then 1 else 0)

theorem rothLempelMatrix_def {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ) :
    rothLempelMatrix β δ k = Matrix.of fun r : Fin k ↦
      Fin.addCases (fun j : Fin m ↦ β j ^ (r : ℕ))
        (fun t : Fin 2 ↦
          if t = 0 then (if (r : ℕ) + 2 = k then 1 else 0) + (if (r : ℕ) + 1 = k then δ else 0)
          else if (r : ℕ) + 1 = k then 1 else 0) := (rfl)

@[simp, grind =]
theorem rothLempelMatrix_apply_castAdd {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ)
    (r : Fin k) (j : Fin m) :
    rothLempelMatrix β δ k r (Fin.castAdd 2 j) = β j ^ (r : ℕ) := by simp [rothLempelMatrix_def]

@[simp, grind =]
theorem rothLempelMatrix_apply_natAdd_zero {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ) (r : Fin k) :
    rothLempelMatrix β δ k r (Fin.natAdd m 0) =
      (if (r : ℕ) + 2 = k then 1 else 0) + (if (r : ℕ) + 1 = k then δ else 0) := by
  simp [rothLempelMatrix_def]

@[simp, grind =]
theorem rothLempelMatrix_apply_natAdd_one {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ) (r : Fin k) :
    rothLempelMatrix β δ k r (Fin.natAdd m 1) = if (r : ℕ) + 1 = k then 1 else 0 := by
  simp [rothLempelMatrix_def]

/-- The **Roth–Lempel linear code** `rothLempelCode β δ k ≤ Fin (m + 2) → F`. -/
def rothLempelCode {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ) : LinearCode F (Fin (m + 2)) :=
  (rothLempelMatrix β δ k).generatedBy

theorem rothLempelCode_def {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ) :
    rothLempelCode β δ k = (rothLempelMatrix β δ k).generatedBy := (rfl)

private lemma sum_eq_coeff_degreeLTEquiv {k : ℕ} (a : Fin k → F) (n : ℕ) (hn : n < k) (c : F) :
    (∑ r : Fin k, a r * if (r : ℕ) = n then c else 0) =
      c * ((Polynomial.degreeLTEquiv F k).symm a).val.coeff n := by
  let r₀ : Fin k := ⟨n, hn⟩
  have hsingle : (∑ r : Fin k, a r * if (r : ℕ) = n then c else 0) = a r₀ * c := by
    rw [Finset.sum_eq_single r₀
      (fun r _ hr ↦ by simp [show (r : ℕ) ≠ n from fun h ↦ hr (Fin.ext h)]) (by simp)]
    simp [r₀]
  rw [hsingle, mul_comm]; congr 1
  exact (congrFun (LinearEquiv.apply_symm_apply (Polynomial.degreeLTEquiv F k) a) r₀).symm

private lemma vecMul_rothLempelMatrix_castAdd {m : ℕ} (β : Fin m → F) (δ : F) (k : ℕ)
    (a : Fin k → F) (j : Fin m) :
    (a ᵥ* rothLempelMatrix β δ k) (Fin.castAdd 2 j) =
      ((Polynomial.degreeLTEquiv F k).symm a).val.eval (β j) := by
  rw [Polynomial.eval_eq_sum_degreeLTEquiv ((Polynomial.degreeLTEquiv F k).symm a).property,
    LinearEquiv.apply_symm_apply, Matrix.vecMul_apply, dotProduct]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.col_apply, rothLempelMatrix_apply_castAdd]

private lemma vecMul_rothLempelMatrix_natAdd_zero {m : ℕ} (β : Fin m → F) (δ : F) {k : ℕ}
    (hk : 2 ≤ k) (a : Fin k → F) :
    (a ᵥ* rothLempelMatrix β δ k) (Fin.natAdd m 0) =
      ((Polynomial.degreeLTEquiv F k).symm a).val.coeff (k - 2) +
        δ * ((Polynomial.degreeLTEquiv F k).symm a).val.coeff (k - 1) := by
  rw [Matrix.vecMul_apply, dotProduct]
  have hcol : ∀ r : Fin k, (rothLempelMatrix β δ k).col (Fin.natAdd m 0) r =
      (if (r : ℕ) = k - 2 then 1 else 0) + (if (r : ℕ) = k - 1 then δ else 0) := fun r ↦ by
    rw [Matrix.col_apply, rothLempelMatrix_apply_natAdd_zero]
    congr 1 <;> simp [show (r : ℕ) + 2 = k ↔ (r : ℕ) = k - 2 by omega,
      show (r : ℕ) + 1 = k ↔ (r : ℕ) = k - 1 by omega]
  simp_rw [hcol, mul_add, Finset.sum_add_distrib]
  rw [sum_eq_coeff_degreeLTEquiv a (k - 2) (by omega) 1, one_mul,
    sum_eq_coeff_degreeLTEquiv a (k - 1) (by omega) δ]

private lemma vecMul_rothLempelMatrix_natAdd_one {m : ℕ} (β : Fin m → F) (δ : F) {k : ℕ}
    (hk : 1 ≤ k) (a : Fin k → F) :
    (a ᵥ* rothLempelMatrix β δ k) (Fin.natAdd m 1) =
      ((Polynomial.degreeLTEquiv F k).symm a).val.coeff (k - 1) := by
  rw [Matrix.vecMul_apply, dotProduct]
  have hcol : ∀ r : Fin k, (rothLempelMatrix β δ k).col (Fin.natAdd m 1) r =
      if (r : ℕ) = k - 1 then 1 else 0 := fun r ↦ by
    rw [Matrix.col_apply, rothLempelMatrix_apply_natAdd_one]
    simp [show (r : ℕ) + 1 = k ↔ (r : ℕ) = k - 1 by omega]
  simp_rw [hcol]; rw [sum_eq_coeff_degreeLTEquiv a (k - 1) (by omega) 1, one_mul]

/-- Polynomial characterization of membership in `rothLempelCode β δ k` for `2 ≤ k`. -/
theorem mem_rothLempelCode {m : ℕ} (β : Fin m → F) (δ : F) {k : ℕ} (hk : 2 ≤ k)
    {x : Fin (m + 2) → F} :
    x ∈ rothLempelCode β δ k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        (∀ j : Fin m, f.eval (β j) = x (Fin.castAdd 2 j)) ∧
        f.coeff (k - 2) + δ * f.coeff (k - 1) = x (Fin.natAdd m 0) ∧
        f.coeff (k - 1) = x (Fin.natAdd m 1) := by
  rw [rothLempelCode_def, Matrix.mem_generatedBy_iff]; constructor
  · rintro ⟨a, rfl⟩; let f := (Polynomial.degreeLTEquiv F k).symm a
    exact ⟨f.val, f.property, fun j ↦ (vecMul_rothLempelMatrix_castAdd β δ k a j).symm,
      (vecMul_rothLempelMatrix_natAdd_zero β δ hk a).symm,
      (vecMul_rothLempelMatrix_natAdd_one β δ (by omega) a).symm⟩
  · rintro ⟨f, hf, hj, h0, h1⟩; let a := Polynomial.degreeLTEquiv F k ⟨f, hf⟩
    refine ⟨a, funext (Fin.addCases (fun j ↦ ?_) fun t ↦ ?_)⟩
    · rw [vecMul_rothLempelMatrix_castAdd]; simpa [a] using hj j
    · fin_cases t
      · change (a ᵥ* rothLempelMatrix β δ k) (Fin.natAdd m 0) = x (Fin.natAdd m 0)
        rw [vecMul_rothLempelMatrix_natAdd_zero β δ hk]; simpa [a] using h0
      · change (a ᵥ* rothLempelMatrix β δ k) (Fin.natAdd m 1) = x (Fin.natAdd m 1)
        rw [vecMul_rothLempelMatrix_natAdd_one β δ (by omega)]; simpa [a] using h1

/-- When `β` is injective and `k ≤ m`, the rows of `rothLempelMatrix β δ k` are independent. -/
theorem linearIndependent_row_rothLempelMatrix {m : ℕ} {β : Fin m → F}
    (hβ : Function.Injective β) (δ : F) {k : ℕ} (hk : k ≤ m) :
    LinearIndependent F (rothLempelMatrix β δ k).row := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  have hsum : a ᵥ* rothLempelMatrix β δ k = 0 := by
    ext i; simpa [Matrix.vecMul_eq_sum, Matrix.row_apply'] using congrFun ha i
  let f := ((Polynomial.degreeLTEquiv F k).symm a).val
  have hf := ((Polynomial.degreeLTEquiv F k).symm a).property
  have hdeg : f.degree < ↑(Finset.univ : Finset (Fin m)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Polynomial.mem_degreeLT.mp hf).trans_le (Nat.cast_le.mpr hk)
  have hf0 : f = 0 :=
    Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hβ.injOn hdeg fun j _ ↦ by
      simpa [f, vecMul_rothLempelMatrix_castAdd] using congrFun hsum (Fin.castAdd 2 j)
  have ha0 : a = 0 := by
    simpa [f] using congrArg (Polynomial.degreeLTEquiv F k)
      (Subtype.ext hf0 : (⟨f, hf⟩ : Polynomial.degreeLT F k) = 0)
  exact fun r ↦ congrFun ha0 r

/-- When `β` is injective and `k ≤ m`, `rothLempelCode β δ k` has dimension `k`. -/
theorem finrank_rothLempelCode {m : ℕ} {β : Fin m → F} (hβ : Function.Injective β)
    (δ : F) {k : ℕ} (hk : k ≤ m) : Module.finrank F (rothLempelCode β δ k) = k := by
  rw [rothLempelCode_def, Matrix.generatedBy_eq_span_rows,
    finrank_span_eq_card (linearIndependent_row_rothLempelMatrix hβ δ hk), Fintype.card_fin]

private lemma card_filter_fin_add_two [DecidableEq F] {m : ℕ} (x : Fin (m + 2) → F) :
    (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card =
      (Finset.univ.filter fun j : Fin m ↦ x (Fin.castAdd 2 j) = 0).card +
        (if x (Fin.natAdd m 0) = 0 then 1 else 0) +
        (if x (Fin.natAdd m 1) = 0 then 1 else 0) := by
  rw [Finset.card_filter, Fin.sum_univ_add, Fin.sum_univ_two, ← Finset.card_filter, add_assoc]

private lemma ncard_support_gt_iff_card_zeros_le [DecidableEq F] {n k : ℕ}
    (x : Fin n → F) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    n - k < (Function.support x).ncard ↔
      (Finset.univ.filter fun i : Fin n ↦ x i = 0).card ≤ k - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i ↦ x i = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hsupp : (Function.support x).ncard =
      (Finset.univ.filter fun i : Fin n ↦ ¬ x i = 0).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]; rfl
  omega

private lemma natDegree_le_of_coeff_eq_zero {f : F[X]} (hf0 : f ≠ 0) {d : ℕ}
    (hd : f.natDegree ≤ d + 1) (hc : f.coeff (d + 1) = 0) : f.natDegree ≤ d := by
  by_contra hgt
  exact Polynomial.leadingCoeff_ne_zero.mpr hf0
    (by rw [Polynomial.leadingCoeff, show f.natDegree = d + 1 by omega, hc])

/-- **Roth–Lempel MDS characterization**: for `Function.Injective β`, `3 ≤ k`, and `k ≤ m`,
`rothLempelCode β δ k` is MDS iff no `(k - 1)`-element subset of `β` sums to `δ`. -/
theorem isMDS_rothLempelCode_iff [DecidableEq F] {m : ℕ} {β : Fin m → F}
    (hβ : Function.Injective β) (δ : F) {k : ℕ} (hk3 : 3 ≤ k) (hkm : k ≤ m) :
    IsMDS (rothLempelCode β δ k) ↔
      ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard (k - 1), ∑ j ∈ s, β j ≠ δ := by
  have hdim := finrank_rothLempelCode hβ δ hkm
  have hne : rothLempelCode β δ k ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  rw [isMDS_iff_forall_ncard_support_gt hne, hdim, Fintype.card_fin]
  have hgt : ∀ x : Fin (m + 2) → F, (m + 2 - k < (Function.support x).ncard ↔
      (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card ≤ k - 1) :=
    fun x ↦ ncard_support_gt_iff_card_zeros_le x (by omega) (by omega)
  simp_rw [hgt]; constructor
  · intro hmds s hs heq; obtain ⟨_, hscard⟩ := Finset.mem_powersetCard.mp hs
    let f : F[X] := ∏ j ∈ s, (Polynomial.X - Polynomial.C (β j))
    have hf_deg : f.natDegree = k - 1 := by
      rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, hscard]
    have hf_mem : f ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT,
        Polynomial.degree_eq_natDegree (Polynomial.monic_prod_X_sub_C _ _).ne_zero, hf_deg]
      exact Nat.cast_lt.mpr (by omega)
    have hf_c1 : f.coeff (k - 1) = 1 := by
      rw [← hf_deg]; exact (Polynomial.monic_prod_X_sub_C β s).leadingCoeff
    have hf_c2 : f.coeff (k - 2) = -δ := by
      have hc := Polynomial.prod_X_sub_C_coeff_card_pred s β (by omega)
      rw [hscard, show (k - 1) - 1 = k - 2 by omega] at hc; rw [hc, heq]
    let x : Fin (m + 2) → F := Fin.addCases (fun j ↦ f.eval (β j))
      (fun t ↦ if t = 0 then f.coeff (k - 2) + δ * f.coeff (k - 1) else f.coeff (k - 1))
    have hx_mem : x ∈ rothLempelCode β δ k := (mem_rothLempelCode β δ (by omega)).mpr
      ⟨f, hf_mem, fun j ↦ by simp [x], by simp [x], by simp [x]⟩
    have hx_ne : x ≠ 0 := fun h0 ↦ by
      have h1 : x (Fin.natAdd m 1) = 0 := congrFun h0 _; simp [x, hf_c1] at h1
    have hzeros_le := hmds x hx_mem hx_ne
    have hzeros_ge : k ≤ (Finset.univ.filter fun i : Fin (m + 2) ↦ x i = 0).card := by
      rw [card_filter_fin_add_two]
      have hx0 : x (Fin.natAdd m 0) = 0 := by simp [x, hf_c2, hf_c1]
      have hx1 : x (Fin.natAdd m 1) = 1 := by simp [x, hf_c1]
      simp only [hx0, hx1, one_ne_zero, ↓reduceIte]
      have hsub : s ⊆ Finset.univ.filter fun j : Fin m ↦ x (Fin.castAdd 2 j) = 0 :=
        fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, by
          simp only [x, Fin.addCases_left, f, Polynomial.eval_prod]
          exact Finset.prod_eq_zero hj (by simp)⟩
      have hcard_le := Finset.card_le_card hsub; omega
    omega
  · intro hsum x hx hx0
    obtain ⟨f, hfLT, hfeval, hfc0, hfc1⟩ := (mem_rothLempelCode β δ (by omega)).mp hx
    have hf0 : f ≠ 0 := by
      rintro rfl; refine hx0 (funext (Fin.addCases (fun j ↦ by simpa using (hfeval j).symm)
        fun t ↦ by fin_cases t <;> [simpa using hfc0.symm; simpa using hfc1.symm]))
    have hf_deg : f.natDegree ≤ k - 1 := by
      have := (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hfLT)
      omega
    let S := Finset.univ.filter fun j : Fin m ↦ f.eval (β j) = 0
    have hS_le : S.card ≤ f.natDegree := by
      have himg : Finset.image β S ⊆ f.roots.toFinset := fun a ha ↦ by
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0, Polynomial.IsRoot.def]
        exact (Finset.mem_filter.mp hj).2
      calc S.card = (Finset.image β S).card := (Finset.card_image_of_injective S hβ).symm
        _ ≤ f.roots.toFinset.card := Finset.card_le_card himg
        _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
        _ ≤ f.natDegree := Polynomial.card_roots' f
    have hS_eq : (Finset.univ.filter fun j : Fin m ↦ x (Fin.castAdd 2 j) = 0) = S := by
      ext j; simp [S, hfeval j]
    rw [card_filter_fin_add_two, hS_eq]
    by_cases h0 : x (Fin.natAdd m 0) = 0 <;> by_cases h1 : x (Fin.natAdd m 1) = 0
    · have hc1 : f.coeff (k - 1) = 0 := hfc1.trans h1
      have hc2 : f.coeff (k - 2) = 0 := by
        have := hfc0.trans h0; rwa [hc1, mul_zero, add_zero] at this
      have hdeg2 : f.natDegree ≤ (k - 3) + 1 :=
        natDegree_le_of_coeff_eq_zero hf0 (by omega) (by simpa [show k - 3 + 2 = k - 1 by omega])
      have hdeg3 : f.natDegree ≤ k - 3 :=
        natDegree_le_of_coeff_eq_zero hf0 hdeg2 (by simpa [show k - 3 + 1 = k - 2 by omega])
      simp only [h0, h1, ↓reduceIte]; omega
    · have hc1 : f.coeff (k - 1) ≠ 0 := fun h ↦ h1 (hfc1 ▸ h)
      have hf_nat : f.natDegree = k - 1 :=
        le_antisymm hf_deg (Polynomial.le_natDegree_of_ne_zero hc1)
      have hS_lt : S.card < k - 1 := by
        by_contra hge
        have hScard : S.card = k - 1 := le_antisymm (hS_le.trans hf_deg) (by omega)
        have hroots_eq : f.roots = (S.image β).val :=
          Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (S := S.image β)
            (fun a ha ↦ by
              obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha; exact (Finset.mem_filter.mp hj).2)
            (by rw [Finset.card_image_of_injective S hβ, hScard, hf_nat]) hf0
        have hroots_card : Multiset.card f.roots = f.natDegree := by
          rw [hroots_eq, Finset.card_val, Finset.card_image_of_injective S hβ, hScard, hf_nat]
        have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hroots_card
        have hprod : ((S.image β).val.map fun a ↦ Polynomial.X - Polynomial.C a).prod =
            ∏ j ∈ S, (Polynomial.X - Polynomial.C (β j)) := by
          change (∏ a ∈ S.image β, (Polynomial.X - Polynomial.C a)) = _
          exact Finset.prod_image fun x _ y _ hxy ↦ hβ hxy
        rw [hroots_eq, hprod] at hfac
        have hc2 : f.coeff (k - 2) = f.leadingCoeff * (-∑ j ∈ S, β j) := by
          conv_lhs => rw [← hfac]; rw [Polynomial.coeff_C_mul]
          have hcpred := Polynomial.prod_X_sub_C_coeff_card_pred S β (by omega)
          rw [hScard, show (k - 1) - 1 = k - 2 by omega] at hcpred; rw [hcpred]
        have hlead : f.leadingCoeff = f.coeff (k - 1) := by rw [Polynomial.leadingCoeff, hf_nat]
        have heq0 : f.coeff (k - 1) * (-∑ j ∈ S, β j + δ) = 0 := by
          calc f.coeff (k - 1) * (-∑ j ∈ S, β j + δ)
              = f.leadingCoeff * (-∑ j ∈ S, β j) + δ * f.coeff (k - 1) := by rw [hlead]; ring
            _ = f.coeff (k - 2) + δ * f.coeff (k - 1) := by rw [hc2]
            _ = 0 := hfc0.trans h0
        have hsum_eq : ∑ j ∈ S, β j = δ := by
          have hsub := (mul_eq_zero.mp heq0).resolve_left hc1
          calc ∑ j ∈ S, β j = ∑ j ∈ S, β j + (-∑ j ∈ S, β j + δ) := by rw [hsub, add_zero]
            _ = δ := by ring
        exact hsum S (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) hsum_eq
      simp only [h0, h1, ↓reduceIte]; omega
    · have hdeg2 : f.natDegree ≤ k - 2 :=
        natDegree_le_of_coeff_eq_zero hf0 (by omega)
          (by simpa [show k - 2 + 1 = k - 1 by omega] using hfc1.trans h1)
      simp only [h0, h1, ↓reduceIte]; omega
    · simp only [h0, h1, ↓reduceIte]; omega

/-- **Roth–Lempel Schur-square lower bound**: for injective `β`, `3 ≤ k`, and `2 * k - 2 ≤ m`,
the Schur square `(rothLempelCode β δ k) ^ 2` has dimension at least `2 * k`. -/
theorem two_mul_le_finrank_rothLempelCode_sq {m : ℕ} {β : Fin m → F}
    (hβ : Function.Injective β) (δ : F) {k : ℕ} (hk3 : 3 ≤ k) (hm : 2 * k - 2 ≤ m) :
    2 * k ≤ Module.finrank F ↥((rothLempelCode β δ k) ^ 2) := by
  have row_mem (r : Fin k) : (rothLempelMatrix β δ k).row r ∈ rothLempelCode β δ k := by
    rw [rothLempelCode_def]; exact Matrix.row_mem_generatedBy _ r
  let row := (rothLempelMatrix β δ k).row
  let v : Fin (2 * k - 2) → (Fin (m + 2) → F) := fun s ↦
    if h1 : (s : ℕ) < k - 1 then row ⟨0, by omega⟩ * row ⟨s, by omega⟩
    else if h2 : (s : ℕ) < 2 * k - 3 then row ⟨(s : ℕ) - (k - 1), by omega⟩ * row ⟨k - 1, by omega⟩
    else row ⟨k - 2, by omega⟩ * row ⟨k - 1, by omega⟩
  have hv_mem (s : Fin (2 * k - 2)) : v s ∈ (rothLempelCode β δ k) ^ 2 := by
    dsimp only [v]; split_ifs <;> exact LinearCode.sq_mem_sq_of_mem (row_mem _) (row_mem _)
  have hv_cast (s : Fin (2 * k - 2)) (j : Fin m) : v s (Fin.castAdd 2 j) = β j ^ (s : ℕ) := by
    dsimp only [v]; split_ifs with h1 h2
    · simp [row]
    · simp only [Pi.mul_apply, row, Matrix.row_apply, rothLempelMatrix_apply_castAdd, ← pow_add]
      congr 1; omega
    · simp only [Pi.mul_apply, row, Matrix.row_apply, rothLempelMatrix_apply_castAdd, ← pow_add]
      congr 1; have := s.isLt; omega
  have hv_nat1 (s : Fin (2 * k - 2)) : v s (Fin.natAdd m 1) = 0 := by
    dsimp only [v]; split_ifs with h1 h2
    · simp [row, show 0 + 1 ≠ k by omega]
    · simp [row, show (s : ℕ) - (k - 1) + 1 ≠ k by omega]
    · simp [row, show (k - 2) + 1 ≠ k by omega]
  let em : Fin (m + 2) → F :=
    row ⟨k - 2, by omega⟩ * row ⟨k - 2, by omega⟩ -
      row ⟨k - 3, by omega⟩ * row ⟨k - 1, by omega⟩
  have hem_mem : em ∈ (rothLempelCode β δ k) ^ 2 := Submodule.sub_mem _
    (LinearCode.sq_mem_sq_of_mem (row_mem _) (row_mem _))
    (LinearCode.sq_mem_sq_of_mem (row_mem _) (row_mem _))
  have hem_cast (j : Fin m) : em (Fin.castAdd 2 j) = 0 := by
    simp only [em, Pi.sub_apply, Pi.mul_apply, row, Matrix.row_apply,
      rothLempelMatrix_apply_castAdd, ← pow_add]
    rw [show (k - 2) + (k - 2) = (k - 3) + (k - 1) by omega, sub_self]
  have hem_nat0 : em (Fin.natAdd m 0) = 1 := by
    simp [em, row, show (k - 2) + 2 = k by omega, show (k - 2) + 1 ≠ k by omega,
      show (k - 3) + 2 ≠ k by omega, show (k - 3) + 1 ≠ k by omega]
  have hem_nat1 : em (Fin.natAdd m 1) = 0 := by
    simp [em, row, show (k - 2) + 1 ≠ k by omega, show (k - 3) + 1 ≠ k by omega]
  let wlast : Fin (m + 2) → F := row ⟨k - 1, by omega⟩ * row ⟨k - 1, by omega⟩
  have hwlast_mem : wlast ∈ (rothLempelCode β δ k) ^ 2 :=
    LinearCode.sq_mem_sq_of_mem (row_mem _) (row_mem _)
  have hwlast_nat1 : wlast (Fin.natAdd m 1) = 1 := by
    simp [wlast, row, show (k - 1) + 1 = k by omega]
  let W : Fin ((2 * k - 2) + 2) → (Fin (m + 2) → F) :=
    Fin.addCases v (fun t ↦ if t = 0 then em else wlast)
  have hW_mem (t : Fin ((2 * k - 2) + 2)) : W t ∈ (rothLempelCode β δ k) ^ 2 := by
    refine Fin.addCases (fun s ↦ by simpa [W] using hv_mem s) (fun u ↦ ?_) t
    fin_cases u <;> [simpa [W] using hem_mem; simpa [W] using hwlast_mem]
  have hW_li : LinearIndependent F W := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hsplit : ∑ t : Fin ((2 * k - 2) + 2), c t • W t =
        (∑ s : Fin (2 * k - 2), c (Fin.castAdd 2 s) • v s) +
          c (Fin.natAdd (2 * k - 2) 0) • em + c (Fin.natAdd (2 * k - 2) 1) • wlast := by
      rw [Fin.sum_univ_add, Fin.sum_univ_two]; simp [W, add_assoc]
    rw [hsplit] at hc
    have hclast : c (Fin.natAdd (2 * k - 2) 1) = 0 := by
      simpa [hv_nat1, hem_nat1, hwlast_nat1] using congrFun hc (Fin.natAdd m 1)
    have hcs : ∀ s : Fin (2 * k - 2), c (Fin.castAdd 2 s) = 0 := by
      let P : F[X] := ∑ s : Fin (2 * k - 2),
        Polynomial.C (c (Fin.castAdd 2 s)) * Polynomial.X ^ (s : ℕ)
      have hP_lt : P ∈ Polynomial.degreeLT F (2 * k - 2) := by
        rw [Polynomial.mem_degreeLT]; refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
        exact fun s _ ↦ (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (Nat.cast_lt.mpr s.isLt)
      have hdeg : P.degree < ↑(Finset.univ : Finset (Fin m)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact (Polynomial.mem_degreeLT.mp hP_lt).trans_le (Nat.cast_le.mpr hm)
      have hP0 : P = 0 :=
        Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hβ.injOn hdeg
          fun j _ ↦ by
            have hj := congrFun hc (Fin.castAdd 2 j)
            simpa [P, Polynomial.eval_finsetSum, hclast, hem_cast, hv_cast] using hj
      intro s; have hcP := congrArg (fun p : F[X] ↦ p.coeff (s : ℕ)) hP0
      simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using hcP
    have hcm : c (Fin.natAdd (2 * k - 2) 0) = 0 := by
      simpa [hclast, hcs, hem_nat0] using congrFun hc (Fin.natAdd m 0)
    refine Fin.addCases hcs fun u ↦ ?_; fin_cases u <;> [exact hcm; exact hclast]
  calc 2 * k = (2 * k - 2) + 2 := by omega
    _ = Fintype.card (Fin ((2 * k - 2) + 2)) := (Fintype.card_fin _).symm
    _ = Module.finrank F (Submodule.span F (Set.range W)) := (finrank_span_eq_card hW_li).symm
    _ ≤ Module.finrank F ↥((rothLempelCode β δ k) ^ 2) :=
        Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr hW_mem))

/-- **Roth–Lempel codes are non-Reed–Solomon**: for injective `β`, `3 ≤ k`, and `2 * k - 2 ≤ m`,
`rothLempelCode β δ k` is never monomially equivalent to a Reed–Solomon code. -/
theorem not_isEquivalentReedSolomon_rothLempelCode {m : ℕ} {β : Fin m → F}
    (hβ : Function.Injective β) (δ : F) {k : ℕ} (hk3 : 3 ≤ k) (hm : 2 * k - 2 ≤ m) :
    ¬ IsEquivalentReedSolomon (rothLempelCode β δ k) := by
  have hdim := finrank_rothLempelCode hβ δ (by omega : k ≤ m)
  have hne : rothLempelCode β δ k ≠ ⊥ := fun h ↦ by rw [h, finrank_bot] at hdim; omega
  refine not_isEquivalentReedSolomon_of_two_mul_finrank_le_finrank_sq hne ?_
  rw [hdim]; exact two_mul_le_finrank_rothLempelCode_sq hβ δ hk3 hm

end RothLempel

/-! ### Concrete `[6, 3, 4]_7` Roth–Lempel non-RS MDS witness over `ZMod 7` -/

section ConcreteWitness

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

private lemma injective_zmod7_pts :
    Function.Injective (![0, 1, 2, 4] : Fin 4 → ZMod 7) := by decide

private lemma sum_ne_zero_zmod7_pts :
    ∀ s ∈ (Finset.univ : Finset (Fin 4)).powersetCard (3 - 1),
      ∑ j ∈ s, (![0, 1, 2, 4] : Fin 4 → ZMod 7) j ≠ 0 := by decide

/-- The `[6, 3, 4]_7` Roth–Lempel code over `ZMod 7` has dimension `3`. -/
theorem finrank_rothLempelCode_zmod_seven :
    Module.finrank (ZMod 7) (rothLempelCode (![0, 1, 2, 4] : Fin 4 → ZMod 7) 0 3) = 3 :=
  finrank_rothLempelCode injective_zmod7_pts 0 (by omega)

/-- Non-vacuity witness: the `[6, 3, 4]_7` Roth–Lempel code over `ZMod 7` is MDS. -/
theorem isMDS_rothLempelCode_zmod_seven :
    IsMDS (rothLempelCode (![0, 1, 2, 4] : Fin 4 → ZMod 7) 0 3) :=
  (isMDS_rothLempelCode_iff injective_zmod7_pts 0 (by omega) (by omega)).mpr sum_ne_zero_zmod7_pts

/-- The `[6, 3, 4]_7` Roth–Lempel code over `ZMod 7` has minimum Hamming distance `4`. -/
theorem hammingMinDist_rothLempelCode_zmod_seven :
    (rothLempelCode (![0, 1, 2, 4] : Fin 4 → ZMod 7) 0 3 : Set (Fin 6 → ZMod 7)).hammingMinDist =
      4 := by
  have h := isMDS_rothLempelCode_zmod_seven.hammingMinDist_eq
  rw [finrank_rothLempelCode_zmod_seven, Fintype.card_fin] at h; exact h

/-- The Schur square of the `[6, 3, 4]_7` Roth–Lempel code has dimension `6`. -/
theorem finrank_rothLempelCode_sq_zmod_seven :
    Module.finrank (ZMod 7)
      ↥((rothLempelCode (![0, 1, 2, 4] : Fin 4 → ZMod 7) 0 3) ^ 2) = 6 := by
  have hlb := two_mul_le_finrank_rothLempelCode_sq injective_zmod7_pts 0 (k := 3) (by omega)
    (by omega)
  have hub := LinearCode.finrank_sq_le (rothLempelCode (![0, 1, 2, 4] : Fin 4 → ZMod 7) 0 3)
  rw [Fintype.card_fin] at hub; omega

/-- Non-RS MDS witness: the `[6, 3, 4]_7` Roth–Lempel MDS code over `ZMod 7` is not equivalent to
any Reed–Solomon code. -/
theorem not_isEquivalentReedSolomon_rothLempelCode_zmod_seven :
    ¬ IsEquivalentReedSolomon (rothLempelCode (![0, 1, 2, 4] : Fin 4 → ZMod 7) 0 3) :=
  not_isEquivalentReedSolomon_rothLempelCode injective_zmod7_pts 0 (by omega) (by omega)

end ConcreteWitness

end CodingTheory
