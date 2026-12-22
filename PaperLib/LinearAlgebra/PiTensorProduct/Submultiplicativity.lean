module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import PaperLib.LinearAlgebra.PiTensorProduct.OrthogonalProjection
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/-!
# Indexed Tensor Bilinear Forms and Submultiplicativity

This module develops canonical bilinear pairings, bilinear forms, and function-valued bilinear maps
on indexed algebraic tensor products $\bigotimes_{i \in \iota} V_i$, establishes preservation of
symmetry and positive semidefiniteness under indexed and binary tensor products, and proves
operator-norm, scalar-pairing, and supremum-norm submultiplicativity inequalities:
1. Scalar-valued indexed tensor pairings (`PiTensorProduct.piTensorPairing`), indexed tensor
   bilinear forms (`PiTensorProduct.piTensorBilin`), and function-valued indexed tensor bilinear
   maps (`PiTensorProduct.piTensorFunBilin`, built over `PiTensorProduct.piFunEquiv` from
   `PaperLib.LinearAlgebra.PiTensorProduct.Basic`) over arbitrary commutative semirings,
   together with finitely generated submodule exhaustion
   (`PiTensorProduct.exists_fg_submodule_mapIncl_eq`).
2. Preservation of symmetry, orthogonality, $\{1, 0\}$-orthogonal bases, and real positive
   semidefiniteness under indexed and binary tensor products
   (`PiTensorProduct.isPosSemidef_piTensorBilin`, `LinearMap.BilinForm.IsPosSemidef.tmul`).
3. Heterogeneous, homogeneous, and square-root operator-norm submultiplicativity on indexed tensor
   products (`PiTensorProduct.piTensorBilin_map_self_le`,
   `PiTensorProduct.sqrt_piTensorBilin_map_self_le`).
4. Scalar bilinear-pairing and supremum-norm submultiplicativity on indexed and binary tensor
   products (`PiTensorProduct.abs_piTensorPairing_le`, `PiTensorProduct.norm_piTensorFunBilin_le`,
   `PiTensorProduct.norm_piFunEquiv_tprod`, `TensorProduct.abs_dualDistrib_map_le`,
   `LinearMap.BilinForm.abs_tmul_le`).

## Main declarations

* `PiTensorProduct.piTensorPairing`, `PiTensorProduct.piTensorBilin`,
  `PiTensorProduct.piTensorFunBilin`: indexed tensor bilinear pairings, bilinear forms, and
  function-valued bilinear maps.
* `PiTensorProduct.isPosSemidef_piTensorBilin`, `LinearMap.BilinForm.IsPosSemidef.tmul`:
  preservation of positive semidefiniteness under indexed and binary tensor products.
* `PiTensorProduct.piTensorBilin_map_self_le`, `PiTensorProduct.abs_piTensorPairing_le`,
  `PiTensorProduct.norm_piTensorFunBilin_le`, `PiTensorProduct.norm_piFunEquiv_tprod`,
  `TensorProduct.abs_dualDistrib_map_le`, `LinearMap.BilinForm.abs_tmul_le`: operator-norm,
  bilinear-pairing, and supremum-norm submultiplicativity on indexed and binary tensor products.

## References

* Terry Lyons, Andrew D. McLeod, *Higher Order Lipschitz Sandwich Theorems*, arXiv:2404.06849
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section PiTensorBilin

open scoped TensorProduct
open LinearMap (BilinForm)

namespace PiTensorProduct

variable {R ι : Type*} [CommSemiring R]
variable {M N V W : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
  [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)]
  [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- Canonical scalar-valued bilinear pairing on indexed tensor products induced by a family of
$R$-bilinear pairings $B_i : M_i \times N_i \to R$ over a finite index type $\iota$, characterized
on pure tensors by $(\bigotimes_i B_i)(\bigotimes_i m_i, \bigotimes_i n_i) =
\prod_i B_i(m_i, n_i)$. -/
noncomputable def piTensorPairing [Finite ι] (B : ∀ i, M i →ₗ[R] N i →ₗ[R] R) :
    (⨂[R] i, M i) →ₗ[R] (⨂[R] i, N i) →ₗ[R] R :=
  LinearMap.compr₂ (PiTensorProduct.map₂ B)
    (@constantBaseRingEquiv ι R _ (Fintype.ofFinite ι)).toLinearMap

/-- Unfolding definition of `PiTensorProduct.piTensorPairing`. -/
theorem piTensorPairing_def [Finite ι] (B : ∀ i, M i →ₗ[R] N i →ₗ[R] R) :
    piTensorPairing B = LinearMap.compr₂ (PiTensorProduct.map₂ B)
      (@constantBaseRingEquiv ι R _ (Fintype.ofFinite ι)).toLinearMap := rfl

/-- Evaluation of `PiTensorProduct.piTensorPairing` on pure tensors. -/
@[simp, grind =]
theorem piTensorPairing_tprod_tprod [Fintype ι] (B : ∀ i, M i →ₗ[R] N i →ₗ[R] R)
    (m : ∀ i, M i) (n : ∀ i, N i) :
    piTensorPairing B (tprod R m) (tprod R n) = ∏ i, B i (m i) (n i) := by
  rw [piTensorPairing, Subsingleton.elim (Fintype.ofFinite ι) ‹Fintype ι›]
  simp [map₂_tprod_tprod]

/-- Naturality of `PiTensorProduct.piTensorPairing` with respect to `PiTensorProduct.map`. -/
theorem piTensorPairing_map_map [Finite ι] {M' N' : ι → Type*}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    [∀ i, AddCommMonoid (N' i)] [∀ i, Module R (N' i)]
    (B : ∀ i, M' i →ₗ[R] N' i →ₗ[R] R) (f : ∀ i, M i →ₗ[R] M' i) (g : ∀ i, N i →ₗ[R] N' i)
    (x : ⨂[R] i, M i) (y : ⨂[R] i, N i) :
    piTensorPairing B (map f x) (map g y) =
      piTensorPairing (fun i ↦ (B i).compl₁₂ (f i) (g i)) x y := by
  cases nonempty_fintype ι
  suffices LinearMap.compl₁₂ (piTensorPairing B) (map f) (map g) =
      piTensorPairing (fun i ↦ (B i).compl₁₂ (f i) (g i)) from
    LinearMap.congr_fun₂ this x y
  ext m n; simp

/-- Canonical bilinear form on the indexed tensor product $\bigotimes_{i \in \iota} V_i$ induced by
a family of bilinear forms $L_i$ on $V_i$ over a finite index type $\iota$, characterized on pure
tensors by $(\bigotimes_i L_i)(\bigotimes_i v_i, \bigotimes_i w_i) = \prod_i L_i(v_i, w_i)$. -/
noncomputable def piTensorBilin [Finite ι] (L : ∀ i, BilinForm R (V i)) :
    BilinForm R (⨂[R] i, V i) := piTensorPairing L

/-- Unfolding definition of `PiTensorProduct.piTensorBilin`. -/
theorem piTensorBilin_def [Finite ι] (L : ∀ i, BilinForm R (V i)) :
    piTensorBilin L = piTensorPairing L := rfl

/-- Evaluation of `PiTensorProduct.piTensorBilin` on pure tensors. -/
@[simp, grind =]
theorem piTensorBilin_tprod_tprod [Fintype ι] (L : ∀ i, BilinForm R (V i)) (v w : ∀ i, V i) :
    piTensorBilin L (tprod R v) (tprod R w) = ∏ i, L i (v i) (w i) :=
  piTensorPairing_tprod_tprod L v w

/-- Naturality of `PiTensorProduct.piTensorBilin` along families of linear maps. -/
theorem piTensorBilin_map_map [Finite ι] (L : ∀ i, BilinForm R (W i))
    (f g : ∀ i, V i →ₗ[R] W i) (x y : ⨂[R] i, V i) :
    piTensorBilin L (map f x) (map g y) =
      piTensorPairing (fun i ↦ (L i).comp (f i) (g i)) x y :=
  piTensorPairing_map_map L f g x y

/-- Pullback of `PiTensorProduct.piTensorBilin` along `PiTensorProduct.map` equals
`PiTensorProduct.piTensorBilin` of the pulled-back forms. -/
theorem piTensorBilin_comp_map [Finite ι] (L : ∀ i, BilinForm R (W i)) (f : ∀ i, V i →ₗ[R] W i) :
    (piTensorBilin L).comp (map f) (map f) = piTensorBilin (fun i ↦ (L i).comp (f i) (f i)) :=
  LinearMap.ext₂ fun x y ↦ piTensorBilin_map_map L f f x y

/-- Restriction of `PiTensorProduct.piTensorBilin` along `PiTensorProduct.mapIncl` equals
`PiTensorProduct.piTensorBilin` of the restricted forms. -/
theorem piTensorBilin_mapIncl [Finite ι] (L : ∀ i, BilinForm R (V i))
    (U : ∀ i, Submodule R (V i)) (x y : ⨂[R] i, U i) :
    piTensorBilin L (mapIncl U x) (mapIncl U y) =
      piTensorBilin (fun i ↦ (L i).restrict (U i)) x y :=
  piTensorBilin_map_map L (fun i ↦ (U i).subtype) (fun i ↦ (U i).subtype) x y

/-- Symmetry is preserved under indexed tensor products of bilinear forms. -/
theorem isSymm_piTensorBilin [Finite ι] {L : ∀ i, BilinForm R (V i)} (hL : ∀ i, (L i).IsSymm) :
    (piTensorBilin L).IsSymm := by
  cases nonempty_fintype ι
  rw [LinearMap.BilinForm.isSymm_iff_flip]
  refine PiTensorProduct.ext ?_
  ext v w
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.BilinForm.flip_apply,
    piTensorBilin_tprod_tprod]
  exact Finset.prod_congr rfl fun i _ ↦ (hL i).eq (w i) (v i)

/-- If $b_i$ is an $L_i$-orthogonal basis of $V_i$ for each $i \in \iota$, then
`Basis.piTensorProduct` is orthogonal with respect to `PiTensorProduct.piTensorBilin`. -/
theorem isOrthoᵢ_piTensorBilin_piTensorProduct [Finite ι] {κ : ι → Type*}
    {L : ∀ i, BilinForm R (V i)} {b : ∀ i, Module.Basis (κ i) R (V i)}
    (hb : ∀ i, (L i).IsOrthoᵢ (b i)) :
    (piTensorBilin L).IsOrthoᵢ (Basis.piTensorProduct b) := by
  cases nonempty_fintype ι
  intro p q hpq
  simp only [Function.onFun, Basis.piTensorProduct_apply, piTensorBilin_tprod_tprod]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hb i hi)

/-- A tensor product of $\{1, 0\}$-orthogonal bases is a $\{1, 0\}$-orthogonal basis for
`PiTensorProduct.piTensorBilin`. -/
theorem isOneZeroOrthoBasis_piTensorBilin_piTensorProduct [Finite ι] {κ : ι → Type*}
    {L : ∀ i, BilinForm R (V i)} {b : ∀ i, Module.Basis (κ i) R (V i)}
    (hb : ∀ i, (L i).IsOneZeroOrthoBasis (b i)) :
    (piTensorBilin L).IsOneZeroOrthoBasis (Basis.piTensorProduct b) := by
  cases nonempty_fintype ι
  rw [LinearMap.BilinForm.isOneZeroOrthoBasis_iff]
  refine ⟨isOrthoᵢ_piTensorBilin_piTensorProduct fun i ↦ (hb i).isOrthoᵢ, fun p ↦ ?_⟩
  simp only [Basis.piTensorProduct_apply, piTensorBilin_tprod_tprod]
  classical
  by_cases hall : ∀ i, L i (b i (p i)) (b i (p i)) = 1
  · left; exact Finset.prod_eq_one fun i _ ↦ hall i
  · right
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (((hb i).self_eq_one_or_zero (p i)).resolve_left hi)

/-- Canonical function-space-valued bilinear map on indexed tensor products induced by a family of
$R$-bilinear maps $B_i : M_i \times N_i \to R^{U_i}$ into finite function spaces, characterized on
pure tensors by
$(\bigotimes_i B_i)(\bigotimes_i m_i, \bigotimes_i n_i)(u) = \prod_i B_i(m_i, n_i)(u_i)$. -/
noncomputable def piTensorFunBilin [Finite ι] {U : ι → Type*} [∀ i, Finite (U i)]
    (B : ∀ i, M i →ₗ[R] N i →ₗ[R] (U i → R)) :
    (⨂[R] i, M i) →ₗ[R] (⨂[R] i, N i) →ₗ[R] ((∀ i, U i) → R) :=
  LinearMap.compr₂ (PiTensorProduct.map₂ B) (piFunEquiv (R := R) U).toLinearMap

/-- Unfolding definition of `PiTensorProduct.piTensorFunBilin`. -/
theorem piTensorFunBilin_def [Finite ι] {U : ι → Type*} [∀ i, Finite (U i)]
    (B : ∀ i, M i →ₗ[R] N i →ₗ[R] (U i → R)) :
    piTensorFunBilin B =
      LinearMap.compr₂ (PiTensorProduct.map₂ B) (piFunEquiv (R := R) U).toLinearMap := rfl

/-- Coordinate evaluation of `PiTensorProduct.piTensorFunBilin` on pure tensors equals
$\prod_i B_i(m_i, n_i)(u_i)$. -/
@[simp, grind =]
theorem piTensorFunBilin_tprod_tprod_apply [Fintype ι] {U : ι → Type*} [∀ i, Finite (U i)]
    (B : ∀ i, M i →ₗ[R] N i →ₗ[R] (U i → R)) (m : ∀ i, M i) (n : ∀ i, N i) (u : ∀ i, U i) :
    piTensorFunBilin B (tprod R m) (tprod R n) u = ∏ i, B i (m i) (n i) (u i) := by
  simp [piTensorFunBilin, map₂_tprod_tprod]

/-- Coordinate evaluation of `PiTensorProduct.piTensorFunBilin` at $u \in \prod_i U_i$ equals
`PiTensorProduct.piTensorPairing` of $(m_i, n_i) \mapsto B_i(m_i, n_i)(u_i)$. -/
theorem piTensorFunBilin_apply_eq_piTensorPairing [Finite ι] {U : ι → Type*} [∀ i, Finite (U i)]
    (B : ∀ i, M i →ₗ[R] N i →ₗ[R] (U i → R))
    (x : ⨂[R] i, M i) (y : ⨂[R] i, N i) (u : ∀ i, U i) :
    piTensorFunBilin B x y u =
      piTensorPairing (fun i ↦ LinearMap.compr₂ (B i) (LinearMap.proj (u i))) x y := by
  cases nonempty_fintype ι
  suffices LinearMap.compr₂ (piTensorFunBilin B) (LinearMap.proj u) =
      piTensorPairing (fun i ↦ LinearMap.compr₂ (B i) (LinearMap.proj (u i))) from
    LinearMap.congr_fun₂ this x y
  ext m n; simp

/-- Every element of an indexed tensor product $\bigotimes_{i \in \iota} V_i$ lies in the image of
`PiTensorProduct.mapIncl` from a family of finitely generated submodules $U_i \le V_i$. -/
theorem exists_fg_submodule_mapIncl_eq (x : ⨂[R] i, V i) :
    ∃ (U : ∀ i, Submodule R (V i)), (∀ i, (U i).FG) ∧
      ∃ x' : ⨂[R] i, U i, mapIncl U x' = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    refine ⟨fun i ↦ Submodule.span R {v i}, fun i ↦ Submodule.fg_span_singleton (v i),
      r • tprod R (fun i ↦ ⟨v i, Submodule.mem_span_singleton_self (v i)⟩), by simp [mapIncl]⟩
  | add x₁ x₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨W₁, hFG₁, x₁', rfl⟩
    rcases ih₂ with ⟨W₂, hFG₂, x₂', rfl⟩
    let U : ∀ i, Submodule R (V i) := fun i ↦ W₁ i ⊔ W₂ i
    let inc₁ : ∀ i, W₁ i →ₗ[R] U i := fun i ↦ Submodule.inclusion le_sup_left
    let inc₂ : ∀ i, W₂ i →ₗ[R] U i := fun i ↦ Submodule.inclusion le_sup_right
    refine ⟨U, fun i ↦ (hFG₁ i).sup (hFG₂ i), map inc₁ x₁' + map inc₂ x₂', ?_⟩
    have h₁ : mapIncl U (map inc₁ x₁') = mapIncl W₁ x₁' := by
      simp only [mapIncl, ← LinearMap.comp_apply, ← map_comp]; rfl
    have h₂ : mapIncl U (map inc₂ x₂') = mapIncl W₂ x₂' := by
      simp only [mapIncl, ← LinearMap.comp_apply, ← map_comp]; rfl
    rw [map_add, h₁, h₂]

end PiTensorProduct

end PiTensorBilin

section TensorOperatorSubmultiplicativity

open scoped TensorProduct
open LinearMap (BilinForm)

namespace PiTensorProduct

variable {ι : Type*} {V W : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

private lemma isPosSemidef_piTensorBilin_of_finiteDimensional [Finite ι]
    [∀ i, FiniteDimensional ℝ (V i)]
    {L : ∀ i, BilinForm ℝ (V i)} (hL : ∀ i, (L i).IsPosSemidef) :
    (piTensorBilin L).IsPosSemidef :=
  (isOneZeroOrthoBasis_piTensorBilin_piTensorProduct
    fun i ↦ (hL i).isOneZeroOrthoBasis_oneZeroOrthoBasis).isPosSemidef

/-- Indexed tensor products of symmetric positive semidefinite real bilinear forms are symmetric
and positive semidefinite. -/
theorem isPosSemidef_piTensorBilin [Finite ι] {L : ∀ i, BilinForm ℝ (V i)}
    (hL : ∀ i, (L i).IsPosSemidef) : (piTensorBilin L).IsPosSemidef := by
  refine ⟨isSymm_piTensorBilin fun i ↦ (hL i).isSymm, ⟨fun x ↦ ?_⟩⟩
  obtain ⟨U, hFG, x', rfl⟩ := exists_fg_submodule_mapIncl_eq x
  have : ∀ i, FiniteDimensional ℝ (U i) := fun i ↦ Module.Finite.iff_fg.mpr (hFG i)
  rw [piTensorBilin_mapIncl]
  exact (isPosSemidef_piTensorBilin_of_finiteDimensional fun i ↦ (hL i).restrict (U i)).nonneg x'

private lemma piTensorBilin_sum_tprod_update_eq [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
    {L : ∀ i, BilinForm ℝ (V i)} {b : ∀ i, Module.Basis (κ i) ℝ (V i)}
    (hb : ∀ i, (L i).IsOrthoᵢ (b i)) (j : ι) (r₀ : κ j)
    (Q : Finset (∀ i, κ i)) (hQ : ∀ q ∈ Q, q j = r₀) (u : (∀ i, κ i) → V j) :
    piTensorBilin L
      (∑ q ∈ Q, tprod ℝ (Function.update (fun i ↦ b i (q i)) j (u q)))
      (∑ q ∈ Q, tprod ℝ (Function.update (fun i ↦ b i (q i)) j (u q))) =
      ∑ q ∈ Q, L j (u q) (u q) * ∏ i ∈ Finset.univ.erase j, L i (b i (q i)) (b i (q i)) := by
  simp_rw [LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right]
  refine Finset.sum_congr rfl fun q₁ hq₁ ↦ ?_
  rw [Finset.sum_eq_single q₁]
  · rw [piTensorBilin_tprod_tprod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · intro q₂ hq₂ hne
    rw [piTensorBilin_tprod_tprod]
    have hdiff : ∃ i, i ≠ j ∧ q₂ i ≠ q₁ i := by
      by_contra hall
      push Not at hall
      apply hne; ext i
      by_cases hij : i = j
      · subst hij; rw [hQ q₂ hq₂, hQ q₁ hq₁]
      · exact hall i hij
    obtain ⟨i, hij, hqi⟩ := hdiff
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Function.update_of_ne hij, Function.update_of_ne hij]
    exact hb i hqi.symm
  · exact fun hq₁_not ↦ absurd hq₁ hq₁_not

private lemma piTensorBilin_singleSlot_map_le [Finite ι] [DecidableEq ι]
    [∀ i, FiniteDimensional ℝ (V i)]
    {L : ∀ i, BilinForm ℝ (V i)} (hL : ∀ i, (L i).IsPosSemidef)
    (j : ι) {d : ℝ} {S : V j →ₗ[ℝ] V j} (hS : ∀ v, L j (S v) (S v) ≤ d * L j v v)
    (f : ⨂[ℝ] i, V i) :
    piTensorBilin L
      (map (Function.update (fun i ↦ (LinearMap.id : V i →ₗ[ℝ] V i)) j S) f)
      (map (Function.update (fun i ↦ (LinearMap.id : V i →ₗ[ℝ] V i)) j S) f) ≤
      d * piTensorBilin L f f := by
  cases nonempty_fintype ι
  classical
  let κ : ι → Type := fun i ↦ Fin (Module.finrank ℝ (V i))
  let b : ∀ i, Module.Basis (κ i) ℝ (V i) := fun i ↦ (hL i).oneZeroOrthoBasis
  let B : Module.Basis (∀ i, κ i) ℝ (⨂[ℝ] i, V i) := Basis.piTensorProduct b
  by_cases hκ : IsEmpty (κ j)
  · have : IsEmpty (∀ i, κ i) := ⟨fun p ↦ hκ.false (p j)⟩
    have hf0 : f = 0 := by rw [← B.sum_repr f]; simp
    simp [hf0]
  · obtain ⟨r₀⟩ := not_isEmpty_iff.mp hκ
    let Q : Finset (∀ i, κ i) := Finset.univ.filter fun q ↦ q j = r₀
    have hQ : ∀ q ∈ Q, q j = r₀ := fun q hq ↦ (Finset.mem_filter.mp hq).2
    let u : (∀ i, κ i) → V j := fun q ↦ ∑ r : κ j, B.repr f (Function.update q j r) • b j r
    have hf_decomp : f = ∑ q ∈ Q, tprod ℝ (Function.update (fun i ↦ b i (q i)) j (u q)) := by
      conv_lhs => rw [← B.sum_repr f]
      simp_rw [B, Basis.piTensorProduct_apply]
      have hbij : ∑ p : ∀ i, κ i, B.repr f p • tprod ℝ (fun i ↦ b i (p i)) =
          ∑ qr ∈ Q ×ˢ (Finset.univ : Finset (κ j)),
            B.repr f (Function.update qr.1 j qr.2) •
              tprod ℝ (Function.update (fun i ↦ b i (qr.1 i)) j (b j qr.2)) := by
        refine Finset.sum_bij (fun p _ ↦ (Function.update p j r₀, p j))
          (fun p _ ↦ by simp [Q]) ?_ ?_ ?_
        · intro p₁ _ p₂ _ heq
          refine funext fun i ↦ ?_
          by_cases hij : i = j
          · subst hij; exact congr_arg Prod.snd heq
          · simpa [Function.update_of_ne hij] using congrFun (congr_arg Prod.fst heq) i
        · rintro ⟨q, r⟩ hqr
          refine ⟨Function.update q j r, Finset.mem_univ _, ?_⟩
          have hqj : q j = r₀ := hQ q (Finset.mem_product.mp hqr).1
          ext1
          · refine funext fun i ↦ ?_
            by_cases hij : i = j
            · subst hij; simp [hqj]
            · simp [Function.update_of_ne hij]
          · simp
        · intro p _
          have hup1 : Function.update (Function.update p j r₀) j (p j) = p :=
            funext fun i ↦ by by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
          have hup2 : Function.update (fun i ↦ b i (Function.update p j r₀ i)) j (b j (p j)) =
              fun i ↦ b i (p i) :=
            funext fun i ↦ by by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
          rw [hup1, hup2]
      rw [hbij, Finset.sum_product]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [u, MultilinearMap.map_update_sum, MultilinearMap.map_update_smul, RingHom.id_apply]
    have hmap_decomp :
        map (Function.update (fun i ↦ (LinearMap.id : V i →ₗ[ℝ] V i)) j S) f =
          ∑ q ∈ Q, tprod ℝ (Function.update (fun i ↦ b i (q i)) j (S (u q))) := by
      rw [hf_decomp, map_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_tprod]; congr 1
      exact funext fun i ↦ by by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]
    have hb_ortho : ∀ i, (L i).IsOrthoᵢ (b i) := fun i ↦ (hL i).isOrthoᵢ_oneZeroOrthoBasis
    rw [hmap_decomp, piTensorBilin_sum_tprod_update_eq hb_ortho j r₀ Q hQ (fun q ↦ S (u q)),
      hf_decomp, piTensorBilin_sum_tprod_update_eq hb_ortho j r₀ Q hQ u, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.univ.erase j, L i (b i (q i)) (b i (q i)) :=
      Finset.prod_nonneg fun i _ ↦ (hL i).nonneg _
    exact (mul_le_mul_of_nonneg_right (hS (u q)) hprod_nonneg).trans_eq (mul_assoc _ _ _)

private lemma piTensorBilin_map_end_self_le_of_finiteDimensional [Fintype ι]
    [∀ i, FiniteDimensional ℝ (V i)] {L : ∀ i, BilinForm ℝ (V i)} (hL : ∀ i, (L i).IsPosSemidef)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {T : ∀ i, V i →ₗ[ℝ] V i}
    (hT : ∀ i v, L i (T i v) (T i v) ≤ d i * L i v v) (f : ⨂[ℝ] i, V i) :
    piTensorBilin L (map T f) (map T f) ≤ (∏ i, d i) * piTensorBilin L f f := by
  classical
  let partEnd : Finset ι → ∀ i, V i →ₗ[ℝ] V i := fun s i ↦ if i ∈ s then T i else LinearMap.id
  suffices ∀ s : Finset ι,
      piTensorBilin L (map (partEnd s) f) (map (partEnd s) f) ≤
        (∏ i ∈ s, d i) * piTensorBilin L f f by
    have huniv := this Finset.univ
    have heq : partEnd Finset.univ = T := by ext i v; simp [partEnd]
    rwa [heq] at huniv
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have heq : partEnd ∅ = fun _ ↦ LinearMap.id := by ext i v; simp [partEnd]
    simp [heq]
  | insert j s hjs ih =>
    let singleJ := Function.update (fun i ↦ (LinearMap.id : V i →ₗ[ℝ] V i)) j (T j)
    have hfun : partEnd (insert j s) = fun i ↦ singleJ i ∘ₗ partEnd s i :=
      funext fun i ↦ LinearMap.ext fun v ↦ by
        by_cases hij : i = j
        · subst hij; simp [partEnd, singleJ, hjs]
        · simp [partEnd, singleJ, hij]
    have hcomp : map (partEnd (insert j s)) f = map singleJ (map (partEnd s) f) := by
      rw [hfun, map_comp, LinearMap.comp_apply]
    rw [hcomp, Finset.prod_insert hjs]
    calc
      piTensorBilin L (map singleJ (map (partEnd s) f)) (map singleJ (map (partEnd s) f)) ≤
          d j * piTensorBilin L (map (partEnd s) f) (map (partEnd s) f) :=
        piTensorBilin_singleSlot_map_le hL j (hT j) (map (partEnd s) f)
      _ ≤ d j * ((∏ i ∈ s, d i) * piTensorBilin L f f) := mul_le_mul_of_nonneg_left ih (hd j)
      _ = (d j * ∏ i ∈ s, d i) * piTensorBilin L f f := (mul_assoc _ _ _).symm

private lemma piTensorBilin_map_self_le_of_finiteDimensional [Fintype ι]
    [∀ i, FiniteDimensional ℝ (V i)] [∀ i, FiniteDimensional ℝ (W i)]
    {L : ∀ i, BilinForm ℝ (V i)} {M : ∀ i, BilinForm ℝ (W i)}
    (hL : ∀ i, (L i).IsPosSemidef) (hM : ∀ i, (M i).IsPosSemidef)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {T : ∀ i, V i →ₗ[ℝ] W i}
    (hT : ∀ i v, M i (T i v) (T i v) ≤ d i * L i v v) (f : ⨂[ℝ] i, V i) :
    piTensorBilin M (map T f) (map T f) ≤ (∏ i, d i) * piTensorBilin L f f := by
  let K : ∀ i, BilinForm ℝ (V i × W i) := fun i ↦
    (L i).comp (LinearMap.fst ℝ (V i) (W i)) (LinearMap.fst ℝ (V i) (W i)) +
      (M i).comp (LinearMap.snd ℝ (V i) (W i)) (LinearMap.snd ℝ (V i) (W i))
  have hK : ∀ i, (K i).IsPosSemidef := fun i ↦ ((hL i).comp _).add ((hM i).comp _)
  let S : ∀ i, (V i × W i) →ₗ[ℝ] (V i × W i) := fun i ↦
    LinearMap.inr ℝ (V i) (W i) ∘ₗ T i ∘ₗ LinearMap.fst ℝ (V i) (W i)
  have hS : ∀ i (z : V i × W i), K i (S i z) (S i z) ≤ d i * K i z z := fun i z ↦ by
    have h₁ : K i (S i z) (S i z) = M i (T i z.1) (T i z.1) := by simp [K, S]
    have h₂ : K i z z = L i z.1 z.1 + M i z.2 z.2 := rfl
    rw [h₁, h₂]
    linarith [hT i z.1, mul_nonneg (hd i) ((hM i).nonneg z.2)]
  let inl : ∀ i, V i →ₗ[ℝ] V i × W i := fun i ↦ LinearMap.inl ℝ (V i) (W i)
  let inr : ∀ i, W i →ₗ[ℝ] V i × W i := fun i ↦ LinearMap.inr ℝ (V i) (W i)
  have hmap : map S (map inl f) = map inr (map T f) := by
    simp only [← LinearMap.comp_apply, ← map_comp]; rfl
  have hKL_eq : (fun i ↦ (K i).comp (inl i) (inl i)) = L :=
    funext fun i ↦ LinearMap.BilinForm.ext fun v₁ v₂ ↦ by simp [K, inl]
  have hKM_eq : (fun i ↦ (K i).comp (inr i) (inr i)) = M :=
    funext fun i ↦ LinearMap.BilinForm.ext fun w₁ w₂ ↦ by simp [K, inr]
  have hKL : piTensorBilin K (map inl f) (map inl f) = piTensorBilin L f f := by
    rw [piTensorBilin_map_map, hKL_eq, piTensorBilin_def]
  have hKM : piTensorBilin K (map inr (map T f)) (map inr (map T f)) =
      piTensorBilin M (map T f) (map T f) := by
    rw [piTensorBilin_map_map, hKM_eq, piTensorBilin_def]
  have hmain := piTensorBilin_map_end_self_le_of_finiteDimensional hK hd hS (map inl f)
  rwa [hmap, hKM, hKL] at hmain

/-- Heterogeneous operator-norm submultiplicativity on indexed tensor products under symmetric
positive semidefinite real bilinear forms: if $L_i$ on $V_i$ and $M_i$ on $W_i$ are symmetric
positive semidefinite, $d_i \ge 0$, and linear maps $T_i : V_i \to W_i$ satisfy
$M_i(T_i v, T_i v) \le d_i L_i(v, v)$ for all $i \in \iota$ and $v \in V_i$, then
$(\bigotimes_i M_i)((\bigotimes_i T_i) f, (\bigotimes_i T_i) f) \le
(\prod_i d_i) (\bigotimes_i L_i)(f, f)$ for every $f \in \bigotimes_i V_i$. -/
theorem piTensorBilin_map_self_le [Fintype ι]
    {L : ∀ i, BilinForm ℝ (V i)} {M : ∀ i, BilinForm ℝ (W i)}
    (hL : ∀ i, (L i).IsPosSemidef) (hM : ∀ i, (M i).IsPosSemidef)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {T : ∀ i, V i →ₗ[ℝ] W i}
    (hT : ∀ i v, M i (T i v) (T i v) ≤ d i * L i v v) (f : ⨂[ℝ] i, V i) :
    piTensorBilin M (map T f) (map T f) ≤ (∏ i, d i) * piTensorBilin L f f := by
  obtain ⟨U, hFG, f', rfl⟩ := exists_fg_submodule_mapIncl_eq f
  let U' : ∀ i, Submodule ℝ (W i) := fun i ↦ Submodule.map (T i) (U i)
  have : ∀ i, FiniteDimensional ℝ (U i) := fun i ↦ Module.Finite.iff_fg.mpr (hFG i)
  have : ∀ i, FiniteDimensional ℝ (U' i) := fun i ↦ Module.Finite.iff_fg.mpr ((hFG i).map (T i))
  let T_res : ∀ i, U i →ₗ[ℝ] U' i := fun i ↦ (T i).restrict (fun _ hx ↦ ⟨_, hx, rfl⟩)
  have hmap : map T (mapIncl U f') = mapIncl U' (map T_res f') := by
    simp only [mapIncl, ← LinearMap.comp_apply, ← map_comp]; rfl
  rw [hmap, piTensorBilin_mapIncl, piTensorBilin_mapIncl]
  exact piTensorBilin_map_self_le_of_finiteDimensional
    (fun i ↦ (hL i).restrict (U i)) (fun i ↦ (hM i).restrict (U' i)) hd (fun i v ↦ hT i v) f'

/-- Homogeneous operator-norm submultiplicativity on indexed tensor products under symmetric
positive semidefinite real bilinear forms: if $L_i$ on $V_i$ is symmetric positive semidefinite,
$d_i \ge 0$, and linear maps $T_i : V_i \to V_i$ satisfy
$L_i(T_i v, T_i v) \le d_i L_i(v, v)$ for all $i \in \iota$ and $v \in V_i$, then
$(\bigotimes_i L_i)((\bigotimes_i T_i) f, (\bigotimes_i T_i) f) \le
(\prod_i d_i) (\bigotimes_i L_i)(f, f)$. -/
theorem piTensorBilin_map_end_self_le [Fintype ι] {L : ∀ i, BilinForm ℝ (V i)}
    (hL : ∀ i, (L i).IsPosSemidef)
    {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) {T : ∀ i, V i →ₗ[ℝ] V i}
    (hT : ∀ i v, L i (T i v) (T i v) ≤ d i * L i v v) (f : ⨂[ℝ] i, V i) :
    piTensorBilin L (map T f) (map T f) ≤ (∏ i, d i) * piTensorBilin L f f :=
  piTensorBilin_map_self_le hL hL hd hT f

/-- Square-root quadratic-seminorm form of indexed tensor operator submultiplicativity. -/
theorem sqrt_piTensorBilin_map_self_le [Fintype ι]
    {L : ∀ i, BilinForm ℝ (V i)} {M : ∀ i, BilinForm ℝ (W i)}
    (hL : ∀ i, (L i).IsPosSemidef) (hM : ∀ i, (M i).IsPosSemidef)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {T : ∀ i, V i →ₗ[ℝ] W i}
    (hT : ∀ i v, M i (T i v) (T i v) ≤ c i ^ 2 * L i v v) (f : ⨂[ℝ] i, V i) :
    Real.sqrt (piTensorBilin M (map T f) (map T f)) ≤
      (∏ i, c i) * Real.sqrt (piTensorBilin L f f) := by
  have hle := piTensorBilin_map_self_le hL hM (fun i ↦ sq_nonneg (c i)) hT f
  rw [Finset.prod_pow] at hle
  calc
    Real.sqrt (piTensorBilin M (map T f) (map T f)) ≤
        Real.sqrt ((∏ i, c i) ^ 2 * piTensorBilin L f f) := Real.sqrt_le_sqrt hle
    _ = (∏ i, c i) * Real.sqrt (piTensorBilin L f f) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Finset.prod_nonneg fun i _ ↦ hc i)]

private lemma piTensorBilin_eq_zero_of_self_eq_zero [Finite ι]
    {L : ∀ i, BilinForm ℝ (V i)} (hL : ∀ i, (L i).IsPosSemidef)
    (i₀ : ι) (hL0 : ∀ v, L i₀ v v = 0) : piTensorBilin L = 0 := by
  cases nonempty_fintype ι
  refine PiTensorProduct.ext ?_
  ext v w
  simp only [LinearMap.compMultilinearMap_apply, piTensorBilin_tprod_tprod, LinearMap.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    ((hL i₀).apply_eq_zero_of_self_eq_zero_left (hL0 (v i₀)) (w i₀))

end PiTensorProduct

end TensorOperatorSubmultiplicativity

section TensorPairingAndMaxNormSubmultiplicativity

open scoped TensorProduct
open LinearMap (BilinForm)

namespace PiTensorProduct

variable {ι : Type*} [Fintype ι] {V W : ι → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]

private lemma abs_piTensorPairing_le_of_finiteDimensionalRight [∀ i, FiniteDimensional ℝ (W i)]
    {L : ∀ i, BilinForm ℝ (V i)} {M : ∀ i, BilinForm ℝ (W i)}
    (hL : ∀ i, (L i).IsPosSemidef) (hM : ∀ i, (M i).IsPosSemidef)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {B : ∀ i, V i →ₗ[ℝ] W i →ₗ[ℝ] ℝ}
    (hB : ∀ i v w, |B i v w| ≤ c i * Real.sqrt (L i v v) * Real.sqrt (M i w w))
    (f : ⨂[ℝ] i, V i) (g : ⨂[ℝ] i, W i) :
    |piTensorPairing B f g| ≤
      (∏ i, c i) * Real.sqrt (piTensorBilin L f f) * Real.sqrt (piTensorBilin M g g) := by
  let T : ∀ i, V i →ₗ[ℝ] W i := fun i ↦
    ∑ s : Fin (Module.finrank ℝ (W i)),
      LinearMap.smulRight ((B i).flip ((hM i).oneZeroOrthoBasis s)) ((hM i).oneZeroOrthoBasis s)
  have hBM : ∀ i v w, B i v w = M i (T i v) w := fun i v w ↦ by
    have hb := (hM i).isOneZeroOrthoBasis_oneZeroOrthoBasis
    have hbasis : ∀ s : Fin (Module.finrank ℝ (W i)),
        B i v ((hM i).oneZeroOrthoBasis s) =
          M i (T i v) ((hM i).oneZeroOrthoBasis s) := fun s ↦ by
      simp only [T, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.flip_apply,
        LinearMap.BilinForm.sum_left, LinearMap.BilinForm.smul_left]
      rw [Finset.sum_eq_single s]
      · rcases hb.self_eq_one_or_zero s with h1 | h0
        · rw [h1, mul_one]
        · have habs := hB i v ((hM i).oneZeroOrthoBasis s)
          rw [h0, Real.sqrt_zero, mul_zero] at habs
          rw [h0, mul_zero, abs_nonpos_iff.mp habs]
      · exact fun r _ hrs ↦ by rw [hb.isOrthoᵢ hrs, mul_zero]
      · exact fun hs ↦ absurd (Finset.mem_univ s) hs
    conv_lhs => rw [← (hM i).oneZeroOrthoBasis.sum_repr w]
    conv_rhs => rw [← (hM i).oneZeroOrthoBasis.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [hbasis s]
  have hT : ∀ i v, M i (T i v) (T i v) ≤ c i ^ 2 * L i v v := fun i v ↦ by
    set y := M i (T i v) (T i v)
    have hy_nonneg : 0 ≤ y := (hM i).nonneg (T i v)
    by_cases hy0 : y = 0
    · rw [hy0]; exact mul_nonneg (sq_nonneg _) ((hL i).nonneg v)
    · have hy_pos : 0 < y := lt_of_le_of_ne hy_nonneg (Ne.symm hy0)
      have hle : y ≤ c i * Real.sqrt (L i v v) * Real.sqrt y :=
        (hBM i v (T i v)).symm.le.trans ((le_abs_self _).trans (hB i v (T i v)))
      have hsq : y ^ 2 ≤ c i ^ 2 * L i v v * y := by
        calc
          y ^ 2 ≤ (c i * Real.sqrt (L i v v) * Real.sqrt y) ^ 2 :=
            pow_le_pow_left₀ hy_nonneg hle 2
          _ = c i ^ 2 * Real.sqrt (L i v v) ^ 2 * Real.sqrt y ^ 2 := by ring
          _ = c i ^ 2 * L i v v * y := by
              rw [Real.sq_sqrt ((hL i).nonneg v), Real.sq_sqrt hy_nonneg]
      have hmul : 0 ≤ y * (c i ^ 2 * L i v v - y) := by linarith
      linarith [nonneg_of_mul_nonneg_right hmul hy_pos]
  have hpair : piTensorPairing B f g = piTensorBilin M (map T f) g := by
    suffices piTensorPairing B = LinearMap.compl₁₂ (piTensorBilin M) (map T) LinearMap.id from
      LinearMap.congr_fun₂ this f g
    ext v w; simp [hBM]
  rw [hpair]
  exact ((isPosSemidef_piTensorBilin hM).abs_apply_le_sqrt_mul_sqrt (map T f) g).trans
    (mul_le_mul_of_nonneg_right (sqrt_piTensorBilin_map_self_le hL hM hc hT f)
      (Real.sqrt_nonneg _))

/-- Core indexed tensor bilinear submultiplicativity under symmetric positive semidefinite real
bilinear forms: if $L_i$ on $V_i$ and $M_i$ on $W_i$ are symmetric positive semidefinite and
$|B_i(v, w)| \le c_i \sqrt{L_i(v, v)} \sqrt{M_i(w, w)}$ for all $i \in \iota$, $v \in V_i$, and
$w \in W_i$, then
$|(\bigotimes_i B_i)(f, g)| \le
(\prod_i c_i) \sqrt{(\bigotimes_i L_i)(f, f)} \sqrt{(\bigotimes_i M_i)(g, g)}$
for all $f \in \bigotimes_i V_i$ and $g \in \bigotimes_i W_i$. -/
theorem abs_piTensorPairing_le
    {L : ∀ i, BilinForm ℝ (V i)} {M : ∀ i, BilinForm ℝ (W i)}
    (hL : ∀ i, (L i).IsPosSemidef) (hM : ∀ i, (M i).IsPosSemidef)
    {c : ι → ℝ} {B : ∀ i, V i →ₗ[ℝ] W i →ₗ[ℝ] ℝ}
    (hB : ∀ i v w, |B i v w| ≤ c i * Real.sqrt (L i v v) * Real.sqrt (M i w w))
    (f : ⨂[ℝ] i, V i) (g : ⨂[ℝ] i, W i) :
    |piTensorPairing B f g| ≤
      (∏ i, c i) * Real.sqrt (piTensorBilin L f f) * Real.sqrt (piTensorBilin M g g) := by
  by_cases hc : ∀ i, 0 ≤ c i
  · obtain ⟨U', hFGU', g', rfl⟩ := exists_fg_submodule_mapIncl_eq g
    have : ∀ i, FiniteDimensional ℝ (U' i) := fun i ↦ Module.Finite.iff_fg.mpr (hFGU' i)
    have hp : piTensorPairing B f (mapIncl U' g') =
        piTensorPairing (fun i ↦ (B i).compl₁₂ LinearMap.id (U' i).subtype) f g' := by
      simpa [mapIncl] using piTensorPairing_map_map B (fun _ ↦ LinearMap.id)
        (fun i ↦ (U' i).subtype) f g'
    rw [hp, piTensorBilin_mapIncl]
    exact abs_piTensorPairing_le_of_finiteDimensionalRight hL
      (fun i ↦ (hM i).restrict (U' i)) hc (fun i v w ↦ hB i v w) f g'
  · push Not at hc
    obtain ⟨i₀, hi₀⟩ := hc
    have hB0 : ∀ v w, B i₀ v w = 0 := fun v w ↦ by
      have h2 : c i₀ * Real.sqrt (L i₀ v v) * Real.sqrt (M i₀ w w) ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonpos_of_nonneg hi₀.le
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      exact abs_nonpos_iff.mp ((hB i₀ v w).trans h2)
    have hpair0 : piTensorPairing B = 0 := by
      ext v w
      simp only [LinearMap.compMultilinearMap_apply, piTensorPairing_tprod_tprod,
        LinearMap.zero_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hB0 (v i₀) (w i₀))
    have hLM0 : (∀ v, L i₀ v v = 0) ∨ (∀ w, M i₀ w w = 0) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨v₀, hv₀⟩, ⟨w₀, hw₀⟩⟩
      have hv_pos : 0 < Real.sqrt (L i₀ v₀ v₀) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne ((hL i₀).nonneg v₀) (Ne.symm hv₀))
      have hw_pos : 0 < Real.sqrt (M i₀ w₀ w₀) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne ((hM i₀).nonneg w₀) (Ne.symm hw₀))
      have hneg : c i₀ * (Real.sqrt (L i₀ v₀ v₀) * Real.sqrt (M i₀ w₀ w₀)) < 0 :=
        mul_neg_of_neg_of_pos hi₀ (mul_pos hv_pos hw_pos)
      linarith [abs_nonneg (B i₀ v₀ w₀), hB i₀ v₀ w₀]
    rw [hpair0]
    rcases hLM0 with hL0 | hM0
    · simp [piTensorBilin_eq_zero_of_self_eq_zero hL i₀ hL0]
    · simp [piTensorBilin_eq_zero_of_self_eq_zero hM i₀ hM0]

/-- Supremum-norm submultiplicativity on indexed tensor products of function-space-valued bilinear
maps: if $L_i$ on $V_i$ and $M_i$ on $W_i$ are symmetric positive semidefinite, $c_i \ge 0$, and
$\|B_i(v, w)\|_\infty \le c_i \sqrt{L_i(v, v)} \sqrt{M_i(w, w)}$ on finite domains $U_i$, then
$\|(\bigotimes_i B_i)(f, g)\|_\infty \le
(\prod_i c_i) \sqrt{(\bigotimes_i L_i)(f, f)} \sqrt{(\bigotimes_i M_i)(g, g)}$. -/
theorem norm_piTensorFunBilin_le [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
    {L : ∀ i, BilinForm ℝ (V i)} {M : ∀ i, BilinForm ℝ (W i)}
    (hL : ∀ i, (L i).IsPosSemidef) (hM : ∀ i, (M i).IsPosSemidef)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {B : ∀ i, V i →ₗ[ℝ] W i →ₗ[ℝ] (U i → ℝ)}
    (hB : ∀ i v w, ‖B i v w‖ ≤ c i * Real.sqrt (L i v v) * Real.sqrt (M i w w))
    (f : ⨂[ℝ] i, V i) (g : ⨂[ℝ] i, W i) :
    ‖piTensorFunBilin B f g‖ ≤
      (∏ i, c i) * Real.sqrt (piTensorBilin L f f) * Real.sqrt (piTensorBilin M g g) := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ ↦ hc i) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _))).mpr fun u ↦ ?_
  rw [Real.norm_eq_abs, piTensorFunBilin_apply_eq_piTensorPairing]
  refine abs_piTensorPairing_le hL hM (fun i v w ↦ ?_) f g
  exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (B i v w) (u i)).trans (hB i v w)

/-- Linear-functional evaluation form of indexed tensor bilinear submultiplicativity via
`PiTensorProduct.dualDistrib` and `PiTensorProduct.map₂`. -/
theorem abs_dualDistrib_map₂_le {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    {L : ∀ i, BilinForm ℝ (V i)} {M : ∀ i, BilinForm ℝ (W i)}
    (hL : ∀ i, (L i).IsPosSemidef) (hM : ∀ i, (M i).IsPosSemidef)
    {c : ι → ℝ} {B : ∀ i, V i →ₗ[ℝ] W i →ₗ[ℝ] E i} {φ : ∀ i, Module.Dual ℝ (E i)}
    (hB : ∀ i v w, |φ i (B i v w)| ≤ c i * Real.sqrt (L i v v) * Real.sqrt (M i w w))
    (f : ⨂[ℝ] i, V i) (g : ⨂[ℝ] i, W i) :
    |dualDistrib (tprod ℝ φ) (map₂ B f g)| ≤
      (∏ i, c i) * Real.sqrt (piTensorBilin L f f) * Real.sqrt (piTensorBilin M g g) := by
  have heq : dualDistrib (tprod ℝ φ) (map₂ B f g) =
      piTensorPairing (fun i ↦ LinearMap.compr₂ (B i) (φ i)) f g := by
    suffices LinearMap.compr₂ (map₂ B) (dualDistrib (tprod ℝ φ)) =
        piTensorPairing (fun i ↦ LinearMap.compr₂ (B i) (φ i)) from
      LinearMap.congr_fun₂ this f g
    ext v w; simp [map₂_tprod_tprod]
  rw [heq]
  exact abs_piTensorPairing_le hL hM hB f g

/-- Supremum-norm submultiplicativity for an indexed tensor product of linear maps into finite
function spaces under symmetric positive semidefinite quadratic seminorms. -/
theorem norm_piFunEquiv_map_le [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
    {L : ∀ i, BilinForm ℝ (V i)} (hL : ∀ i, (L i).IsPosSemidef)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {T : ∀ i, V i →ₗ[ℝ] (U i → ℝ)}
    (hT : ∀ i v, ‖T i v‖ ≤ c i * Real.sqrt (L i v v)) (f : ⨂[ℝ] i, V i) :
    ‖piFunEquiv (R := ℝ) U (map T f)‖ ≤ (∏ i, c i) * Real.sqrt (piTensorBilin L f f) := by
  let M : ∀ _ : ι, BilinForm ℝ ℝ := fun _ ↦ LinearMap.mul ℝ ℝ
  have hM : ∀ i, (M i).IsPosSemidef := fun _ ↦
    ⟨⟨fun x y ↦ mul_comm x y⟩, ⟨fun x ↦ mul_self_nonneg x⟩⟩
  let B : ∀ i, V i →ₗ[ℝ] ℝ →ₗ[ℝ] (U i → ℝ) := fun i ↦
    (LinearMap.lsmul ℝ (U i → ℝ)).flip ∘ₗ T i
  have hB : ∀ i v r, ‖B i v r‖ ≤ c i * Real.sqrt (L i v v) * Real.sqrt (M i r r) :=
    fun i v r ↦ by
      have hsmul : ‖r • T i v‖ ≤ |r| * ‖T i v‖ :=
        (pi_norm_le_iff_of_nonneg (mul_nonneg (abs_nonneg r) (norm_nonneg _))).mpr fun y ↦ by
          rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_left (Real.norm_eq_abs _ ▸ norm_le_pi_norm _ y) (abs_nonneg r)
      have happly : B i v r = r • T i v := rfl
      have hMr : M i r r = r ^ 2 := (sq r).symm
      rw [happly, hMr, Real.sqrt_sq_eq_abs, mul_comm _ |r|]
      exact hsmul.trans (mul_le_mul_of_nonneg_left (hT i v) (abs_nonneg r))
  have hunit : piTensorFunBilin B f (tprod ℝ fun _ ↦ (1 : ℝ)) =
      piFunEquiv (R := ℝ) U (map T f) := by
    suffices (piTensorFunBilin B).flip (tprod ℝ fun _ ↦ (1 : ℝ)) =
        (piFunEquiv (R := ℝ) U).toLinearMap ∘ₗ map T from DFunLike.congr_fun this f
    ext v u; simp [B]
  have hM1 : piTensorBilin M (tprod ℝ fun _ ↦ (1 : ℝ)) (tprod ℝ fun _ ↦ (1 : ℝ)) = 1 := by simp [M]
  have hmain := norm_piTensorFunBilin_le hL hM hc hB f (tprod ℝ fun _ ↦ (1 : ℝ))
  rwa [hunit, hM1, Real.sqrt_one, mul_one] at hmain

/-- Exact multiplicativity of the supremum norm on pure tensors under
`PiTensorProduct.piFunEquiv` ($\Phi_U$):
$\|\Phi_U(\bigotimes_i f_i)\|_\infty = \prod_i \|f_i\|_\infty$. -/
theorem norm_piFunEquiv_tprod [DecidableEq ι] {U : ι → Type*} [∀ i, Fintype (U i)]
    (f : ∀ i, U i → ℝ) :
    ‖piFunEquiv (R := ℝ) U (tprod ℝ f)‖ = ∏ i, ‖f i‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg
      (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)).mpr fun u ↦ ?_
    rw [Real.norm_eq_abs, piFunEquiv_tprod_apply, Finset.abs_prod]
    exact Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _)
      fun i _ ↦ Real.norm_eq_abs (f i (u i)) ▸ norm_le_pi_norm (f i) (u i)
  · by_cases hempty : ∃ i, IsEmpty (U i)
    · obtain ⟨i₀, hi₀⟩ := hempty
      have hf0 : ‖f i₀‖ = 0 := by rw [Subsingleton.elim (f i₀) 0, norm_zero]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hf0]
      exact norm_nonneg _
    · push Not at hempty
      have hex : ∀ i, ∃ x : U i, ‖f i‖ ≤ |f i x| := fun i ↦ by
        obtain ⟨x, _, hx⟩ :=
          Finset.exists_max_image Finset.univ (fun y ↦ |f i y|) Finset.univ_nonempty
        refine ⟨x, (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun y ↦ ?_⟩
        rw [Real.norm_eq_abs]; exact hx y (Finset.mem_univ y)
      choose u hu using hex
      refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hu i).trans ?_
      rw [← Finset.abs_prod, ← piFunEquiv_tprod_apply]
      exact Real.norm_eq_abs _ ▸ norm_le_pi_norm (piFunEquiv (R := ℝ) U (tprod ℝ f)) u

/-- Nontrivial non-vacuity witness for `PiTensorProduct.piTensorBilin` on `(Fin 2 → ℝ)` factors
indexed by `Fin 2`. -/
theorem exists_nontrivial_isPosSemidef_piTensorBilin :
    ∃ (L : Fin 2 → BilinForm ℝ (Fin 2 → ℝ)) (x : ⨂[ℝ] _ : Fin 2, (Fin 2 → ℝ)),
      Nontrivial (Fin 2 → ℝ) ∧ (∀ i, (L i).IsPosSemidef) ∧
        (piTensorBilin L).IsPosSemidef ∧ 0 < piTensorBilin L x x := by
  let L₀ : BilinForm ℝ (Fin 2 → ℝ) :=
    LinearMap.BilinForm.linMulLin (LinearMap.proj 0) (LinearMap.proj 0)
  have hL₀ : L₀.IsPosSemidef :=
    ⟨⟨fun u v ↦ mul_comm (u 0) (v 0)⟩, ⟨fun u ↦ mul_self_nonneg (u 0)⟩⟩
  let b := Pi.basisFun ℝ (Fin 2)
  refine ⟨fun _ ↦ L₀, tprod ℝ (fun _ ↦ b 0), inferInstance, fun _ ↦ hL₀,
    isPosSemidef_piTensorBilin (fun _ ↦ hL₀), by simp [L₀, b]⟩

end PiTensorProduct

end TensorPairingAndMaxNormSubmultiplicativity

section BinaryTensorPairingSubmultiplicativity

open scoped TensorProduct
open LinearMap (BilinForm)

namespace TensorProduct

private noncomputable def finTwoProdEmbed {R V₁ V₂ : Type*} [CommSemiring R]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂] :
    V₁ ⊗[R] V₂ →ₗ[R] ⨂[R] _ : Fin 2, V₁ × V₂ :=
  (PiTensorProduct.finTwoEquiv R (fun _ : Fin 2 ↦ V₁ × V₂)).symm.toLinearMap ∘ₗ
    map (LinearMap.inl R V₁ V₂) (LinearMap.inr R V₁ V₂)

private lemma dualDistrib_comp_map_eq_piTensorPairing_finTwo
    {R V₁ W₁ V₂ W₂ : Type*} [CommSemiring R]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid W₁] [Module R W₁]
    [AddCommMonoid V₂] [Module R V₂] [AddCommMonoid W₂] [Module R W₂]
    (B₁ : V₁ →ₗ[R] W₁ →ₗ[R] R) (B₂ : V₂ →ₗ[R] W₂ →ₗ[R] R) :
    dualDistrib R W₁ W₂ ∘ₗ map B₁ B₂ =
      LinearMap.compl₁₂
        (PiTensorProduct.piTensorPairing fun i : Fin 2 ↦
          if i = 0 then B₁.compl₁₂ (LinearMap.fst R V₁ V₂) (LinearMap.fst R W₁ W₂)
          else B₂.compl₁₂ (LinearMap.snd R V₁ V₂) (LinearMap.snd R W₁ W₂))
        finTwoProdEmbed finTwoProdEmbed := by
  apply ext'; intro v₁ v₂; apply ext'; intro w₁ w₂
  simp [finTwoProdEmbed, Fin.prod_univ_two]
  rfl

private lemma dualDistrib_comp_map_eq_tmul {R V₁ V₂ : Type*} [CommSemiring R]
    [AddCommMonoid V₁] [Module R V₁] [AddCommMonoid V₂] [Module R V₂]
    (B₁ : BilinForm R V₁) (B₂ : BilinForm R V₂) :
    dualDistrib R V₁ V₂ ∘ₗ map B₁ B₂ = B₁.tmul B₂ := by
  apply ext'; intro v₁ v₂; apply ext'; intro w₁ w₂; simp [mul_comm]

/-- Heterogeneous binary tensor-pairing submultiplicativity via `TensorProduct.dualDistrib` and
`TensorProduct.map` under `LinearMap.BilinForm.tmul` of symmetric positive semidefinite real
bilinear forms: if $L_1$ on $V_1$, $M_1$ on $W_1$, $L_2$ on $V_2$, and $M_2$ on $W_2$ are
symmetric positive semidefinite and $|B_i(v, w)| \le c_i \sqrt{L_i(v, v)} \sqrt{M_i(w, w)}$ for
$i \in \{1, 2\}$, then
$|(B_1 \otimes B_2)(f, g)| \le (c_1 c_2) \sqrt{(L_1 \otimes L_2)(f, f)}
\sqrt{(M_1 \otimes M_2)(g, g)}$ for all $f \in V_1 \otimes_{\mathbb{R}} V_2$ and
$g \in W_1 \otimes_{\mathbb{R}} W_2$. -/
theorem abs_dualDistrib_map_le {V₁ W₁ V₂ W₂ : Type*}
    [AddCommGroup V₁] [Module ℝ V₁] [AddCommGroup W₁] [Module ℝ W₁]
    [AddCommGroup V₂] [Module ℝ V₂] [AddCommGroup W₂] [Module ℝ W₂]
    {L₁ : BilinForm ℝ V₁} {M₁ : BilinForm ℝ W₁} {L₂ : BilinForm ℝ V₂} {M₂ : BilinForm ℝ W₂}
    (hL₁ : L₁.IsPosSemidef) (hM₁ : M₁.IsPosSemidef)
    (hL₂ : L₂.IsPosSemidef) (hM₂ : M₂.IsPosSemidef)
    {c₁ c₂ : ℝ} {B₁ : V₁ →ₗ[ℝ] W₁ →ₗ[ℝ] ℝ} {B₂ : V₂ →ₗ[ℝ] W₂ →ₗ[ℝ] ℝ}
    (hB₁ : ∀ v w, |B₁ v w| ≤ c₁ * Real.sqrt (L₁ v v) * Real.sqrt (M₁ w w))
    (hB₂ : ∀ v w, |B₂ v w| ≤ c₂ * Real.sqrt (L₂ v v) * Real.sqrt (M₂ w w))
    (f : V₁ ⊗[ℝ] V₂) (g : W₁ ⊗[ℝ] W₂) :
    |dualDistrib ℝ W₁ W₂ (map B₁ B₂ f) g| ≤
      (c₁ * c₂) * Real.sqrt ((L₁.tmul L₂) f f) * Real.sqrt ((M₁.tmul M₂) g g) := by
  let L : Fin 2 → BilinForm ℝ (V₁ × V₂) := fun i ↦
    if i = 0 then L₁.comp (LinearMap.fst ℝ V₁ V₂) (LinearMap.fst ℝ V₁ V₂)
    else L₂.comp (LinearMap.snd ℝ V₁ V₂) (LinearMap.snd ℝ V₁ V₂)
  let M : Fin 2 → BilinForm ℝ (W₁ × W₂) := fun i ↦
    if i = 0 then M₁.comp (LinearMap.fst ℝ W₁ W₂) (LinearMap.fst ℝ W₁ W₂)
    else M₂.comp (LinearMap.snd ℝ W₁ W₂) (LinearMap.snd ℝ W₁ W₂)
  let B : Fin 2 → (V₁ × V₂) →ₗ[ℝ] (W₁ × W₂) →ₗ[ℝ] ℝ := fun i ↦
    if i = 0 then B₁.compl₁₂ (LinearMap.fst ℝ V₁ V₂) (LinearMap.fst ℝ W₁ W₂)
    else B₂.compl₁₂ (LinearMap.snd ℝ V₁ V₂) (LinearMap.snd ℝ W₁ W₂)
  have hL : ∀ i, (L i).IsPosSemidef := fun i ↦ by
    dsimp only [L]; split_ifs <;> [exact hL₁.comp _; exact hL₂.comp _]
  have hM : ∀ i, (M i).IsPosSemidef := fun i ↦ by
    dsimp only [M]; split_ifs <;> [exact hM₁.comp _; exact hM₂.comp _]
  have hB : ∀ i v w, |B i v w| ≤
      (if i = 0 then c₁ else c₂) * Real.sqrt (L i v v) * Real.sqrt (M i w w) := fun i v w ↦ by
    simp only [B, L, M]
    split_ifs
    · exact hB₁ v.1 w.1
    · exact hB₂ v.2 w.2
  have hφB : dualDistrib ℝ W₁ W₂ (map B₁ B₂ f) g =
      PiTensorProduct.piTensorPairing B (finTwoProdEmbed f) (finTwoProdEmbed g) :=
    LinearMap.congr_fun₂ (dualDistrib_comp_map_eq_piTensorPairing_finTwo B₁ B₂) f g
  have hφL : (L₁.tmul L₂) f f =
      PiTensorProduct.piTensorBilin L (finTwoProdEmbed f) (finTwoProdEmbed f) :=
    LinearMap.congr_fun₂ ((dualDistrib_comp_map_eq_tmul L₁ L₂).symm.trans
      (dualDistrib_comp_map_eq_piTensorPairing_finTwo L₁ L₂)) f f
  have hφM : (M₁.tmul M₂) g g =
      PiTensorProduct.piTensorBilin M (finTwoProdEmbed g) (finTwoProdEmbed g) :=
    LinearMap.congr_fun₂ ((dualDistrib_comp_map_eq_tmul M₁ M₂).symm.trans
      (dualDistrib_comp_map_eq_piTensorPairing_finTwo M₁ M₂)) g g
  have hprod : (∏ i : Fin 2, if i = 0 then c₁ else c₂) = c₁ * c₂ := by simp [Fin.prod_univ_two]
  rw [hφB, hφL, hφM, ← hprod]
  exact PiTensorProduct.abs_piTensorPairing_le hL hM hB (finTwoProdEmbed f) (finTwoProdEmbed g)

end TensorProduct

namespace LinearMap.BilinForm

/-- Binary tensor products of symmetric positive semidefinite real bilinear forms are symmetric
and positive semidefinite. -/
theorem IsPosSemidef.tmul {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂] {L₁ : BilinForm ℝ V₁} {L₂ : BilinForm ℝ V₂}
    (hL₁ : L₁.IsPosSemidef) (hL₂ : L₂.IsPosSemidef) :
    (L₁.tmul L₂).IsPosSemidef := by
  let L : Fin 2 → BilinForm ℝ (V₁ × V₂) := fun i ↦
    if i = 0 then L₁.comp (LinearMap.fst ℝ V₁ V₂) (LinearMap.fst ℝ V₁ V₂)
    else L₂.comp (LinearMap.snd ℝ V₁ V₂) (LinearMap.snd ℝ V₁ V₂)
  have hL : ∀ i, (L i).IsPosSemidef := fun i ↦ by
    dsimp only [L]; split_ifs <;> [exact hL₁.comp _; exact hL₂.comp _]
  have heq : L₁.tmul L₂ =
      (PiTensorProduct.piTensorBilin L).comp
        TensorProduct.finTwoProdEmbed TensorProduct.finTwoProdEmbed :=
    (TensorProduct.dualDistrib_comp_map_eq_tmul L₁ L₂).symm.trans
      (TensorProduct.dualDistrib_comp_map_eq_piTensorPairing_finTwo L₁ L₂)
  have hpsd := (PiTensorProduct.isPosSemidef_piTensorBilin hL).comp TensorProduct.finTwoProdEmbed
  exact ⟨isSymm_iff.mp (heq ▸ hpsd.isSymm), ⟨fun z ↦ by simpa [heq] using hpsd.nonneg z⟩⟩

/-- Homogeneous binary tensor-pairing submultiplicativity for `LinearMap.BilinForm.tmul` under
symmetric positive semidefinite real bilinear forms. -/
theorem abs_tmul_le {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    {L₁ M₁ : BilinForm ℝ V₁} {L₂ M₂ : BilinForm ℝ V₂}
    (hL₁ : L₁.IsPosSemidef) (hM₁ : M₁.IsPosSemidef)
    (hL₂ : L₂.IsPosSemidef) (hM₂ : M₂.IsPosSemidef)
    {c₁ c₂ : ℝ} {B₁ : BilinForm ℝ V₁} {B₂ : BilinForm ℝ V₂}
    (hB₁ : ∀ v w, |B₁ v w| ≤ c₁ * Real.sqrt (L₁ v v) * Real.sqrt (M₁ w w))
    (hB₂ : ∀ v w, |B₂ v w| ≤ c₂ * Real.sqrt (L₂ v v) * Real.sqrt (M₂ w w))
    (f g : V₁ ⊗[ℝ] V₂) :
    |(B₁.tmul B₂) f g| ≤
      (c₁ * c₂) * Real.sqrt ((L₁.tmul L₂) f f) * Real.sqrt ((M₁.tmul M₂) g g) := by
  rw [← TensorProduct.dualDistrib_comp_map_eq_tmul]
  exact TensorProduct.abs_dualDistrib_map_le hL₁ hM₁ hL₂ hM₂ hB₁ hB₂ f g

end LinearMap.BilinForm

end BinaryTensorPairingSubmultiplicativity
