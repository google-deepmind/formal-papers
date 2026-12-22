module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Topology.Grassmannian.Basic

import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Fano Subspace Restriction and Hypersurface Incidence Dimension

This module defines degree-`d` homogeneous polynomial restriction along linear frames in `K^n` and
the Fano incidence subspace `I_d(W) ⊆ Pol_d(K^n)` of degree-`d` forms vanishing on a linear
subspace `W ⊆ K^n`, proving `GL_{r + 1}(K)`-invariance, basis-independence, surjectivity on linearly
independent frames over fields, and the exact Fano incidence fiber dimension formula
`(n - 1 + d).choose d - (d + r).choose r` on `TauCeti.finiteGrassmannian K (r + 1) n`.

## Main declarations

- `Module.Grassmannian.fanoFrameRestrict`: degree-`d` homogeneous polynomial restriction along an
  `(r + 1)`-tuple of vectors in `K^n`.
- `Module.Grassmannian.fanoIncidenceSubspace`: subspace of degree-`d` forms vanishing on a linear
  subspace `W ⊆ K^n`.
- `Module.Grassmannian.finrank_homogeneousSubmodule_fin_succ`: binomial dimension `(d + r).choose r`
  of `MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K d`.
- `Module.Grassmannian.finrank_ker_fanoFrameRestrict`: exact Fano incidence fiber dimension
  `(n - 1 + d).choose d - (d + r).choose r` for linearly independent frames.
- `Module.Grassmannian.finrank_fanoIncidenceSubspace`: exact Fano incidence fiber dimension on
  points of `TauCeti.finiteGrassmannian K (r + 1) n`.
-/

public section

namespace Module.Grassmannian

/-! ### Fano subspace restriction and incidence codimension formula -/

section FanoIncidence

private noncomputable def homogeneousLinearSubst {K σ τ : Type*} [CommRing K] [Fintype σ]
    (d : ℕ) (L : σ → τ → K) :
    MvPolynomial.homogeneousSubmodule τ K d →ₗ[K] MvPolynomial.homogeneousSubmodule σ K d where
  toFun F :=
    ⟨MvPolynomial.aeval (fun q ↦ ∑ i : σ, L i q • MvPolynomial.X i) F.val, by
      have hg : ∀ q : τ, (∑ i : σ, L i q • MvPolynomial.X (R := K) i).IsHomogeneous 1 := fun q ↦ by
        change _ ∈ MvPolynomial.homogeneousSubmodule σ K 1
        exact Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ (L i q) (MvPolynomial.isHomogeneous_X K i)
      simpa using F.property.aeval _ hg⟩
  map_add' F G := Subtype.ext (map_add _ F.val G.val)
  map_smul' c F := Subtype.ext (map_smul _ c F.val)

private theorem homogeneousLinearSubst_comp {K σ τ υ : Type*} [CommRing K] [Fintype σ]
    [Fintype τ] (d : ℕ) (M : σ → τ → K) (L : τ → υ → K) :
    (homogeneousLinearSubst d M).comp (homogeneousLinearSubst d L) =
      homogeneousLinearSubst d (fun i ↦ ∑ j : τ, M i j • L j) := by
  refine LinearMap.ext fun F ↦ Subtype.ext ?_
  let φ₁ : MvPolynomial υ K →ₐ[K] MvPolynomial σ K :=
    (MvPolynomial.aeval fun r : τ ↦ ∑ i : σ, M i r • MvPolynomial.X i).comp
      (MvPolynomial.aeval fun q : υ ↦ ∑ j : τ, L j q • MvPolynomial.X j)
  let φ₂ : MvPolynomial υ K →ₐ[K] MvPolynomial σ K :=
    MvPolynomial.aeval fun q : υ ↦ ∑ i : σ, (∑ j : τ, M i j • L j) q • MvPolynomial.X i
  change φ₁ F.val = φ₂ F.val
  refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun q ↦ ?_) F.val
  simp only [φ₁, φ₂, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul,
    Finset.smul_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

private theorem homogeneousLinearSubst_single {K σ : Type*} [CommRing K] [Fintype σ]
    [DecidableEq σ] (d : ℕ) :
    homogeneousLinearSubst d (fun i : σ ↦ Pi.single (M := fun _ ↦ K) i (1 : K)) = LinearMap.id := by
  refine LinearMap.ext fun F ↦ Subtype.ext ?_
  change MvPolynomial.aeval
    (fun q : σ ↦ ∑ i : σ, Pi.single (M := fun _ ↦ K) i (1 : K) q • MvPolynomial.X i) F.val = F.val
  have hg : (fun q : σ ↦ ∑ i : σ, Pi.single (M := fun _ ↦ K) i (1 : K) q •
      MvPolynomial.X (R := K) i) = MvPolynomial.X := by
    ext1 q
    rw [Finset.sum_eq_single q]
    · simp
    · intro i _ hiq
      simp [Pi.single_eq_of_ne' hiq]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  rw [hg, MvPolynomial.aeval_X_left_apply]

/-- Degree-`d` homogeneous polynomial restriction `ρ_u` along an `(r + 1)`-tuple of vectors
`u : Fin (r + 1) → Fin n → K`, sending `F(x_0, …, x_{n-1})` to `F(∑ i, t_i • u_i)`. -/
noncomputable def fanoFrameRestrict {K : Type*} [CommRing K] {n r : ℕ} (d : ℕ)
    (u : Fin (r + 1) → Fin n → K) :
    MvPolynomial.homogeneousSubmodule (Fin n) K d →ₗ[K]
      MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K d :=
  homogeneousLinearSubst d u

/-- Underlying polynomial evaluation formula for `fanoFrameRestrict d u F`. -/
@[simp]
theorem coe_fanoFrameRestrict_apply {K : Type*} [CommRing K] {n r : ℕ} (d : ℕ)
    (u : Fin (r + 1) → Fin n → K) (F : MvPolynomial.homogeneousSubmodule (Fin n) K d) :
    (fanoFrameRestrict d u F : MvPolynomial (Fin (r + 1)) K) =
      MvPolynomial.aeval (fun q ↦ ∑ i : Fin (r + 1), u i q • MvPolynomial.X i) F.val := by
  rfl

/-- `GL_{r + 1}(K)`-invariance of the vanishing kernel of `fanoFrameRestrict d u`. -/
theorem ker_fanoFrameRestrict_gl_smul {K : Type*} [CommRing K] {n r : ℕ} (d : ℕ)
    (u : Fin (r + 1) → Fin n → K) (g : Matrix.GeneralLinearGroup (Fin (r + 1)) K) :
    LinearMap.ker
      (fanoFrameRestrict d fun i ↦
        ∑ j, (g : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j • u j) =
      LinearMap.ker (fanoFrameRestrict d u) := by
  let gFun : Fin (r + 1) → Fin (r + 1) → K :=
    fun i j ↦ (g : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j
  let gInv : Fin (r + 1) → Fin (r + 1) → K :=
    fun i j ↦ (↑g⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j
  have hcomp : fanoFrameRestrict d
      (fun i ↦ ∑ j, (g : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j • u j) =
      (homogeneousLinearSubst d gFun).comp (fanoFrameRestrict d u) :=
    (homogeneousLinearSubst_comp d gFun u).symm
  have hinv : (homogeneousLinearSubst d gInv).comp (homogeneousLinearSubst d gFun) =
      LinearMap.id := by
    rw [homogeneousLinearSubst_comp]
    have hmul : (fun i : Fin (r + 1) ↦ ∑ j, gInv i j • gFun j) =
        fun i ↦ Pi.single (M := fun _ ↦ K) i (1 : K) := by
      ext i j
      have h1 : ((↑g⁻¹ : Matrix (Fin (r + 1)) (Fin (r + 1)) K) *
          (g : Matrix (Fin (r + 1)) (Fin (r + 1)) K)) i j =
          (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) K) i j := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      simpa [gFun, gInv, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using h1
    rw [hmul, homogeneousLinearSubst_single]
  have hinj : Function.Injective (homogeneousLinearSubst d gFun) := fun x y hxy ↦ by
    have hx : homogeneousLinearSubst d gInv (homogeneousLinearSubst d gFun x) = x :=
      LinearMap.congr_fun hinv x
    have hy : homogeneousLinearSubst d gInv (homogeneousLinearSubst d gFun y) = y :=
      LinearMap.congr_fun hinv y
    rw [← hx, ← hy, hxy]
  rw [hcomp]
  ext F
  simp [LinearMap.mem_ker, map_eq_zero_iff _ hinj]

private theorem ker_fanoFrameRestrict_le_of_span_le {K : Type*} [CommRing K] {n a b : ℕ} (d : ℕ)
    {v : Fin (a + 1) → Fin n → K} {w : Fin (b + 1) → Fin n → K}
    (hsub : Submodule.span K (Set.range w) ≤ Submodule.span K (Set.range v)) :
    LinearMap.ker (fanoFrameRestrict d v) ≤ LinearMap.ker (fanoFrameRestrict d w) := by
  have hw : ∀ j, ∃ c : Fin (a + 1) → K, ∑ i, c i • v i = w j := fun j ↦
    (Submodule.mem_span_range_iff_exists_fun K).mp (hsub (Submodule.subset_span ⟨j, rfl⟩))
  choose c hc using hw
  have hfun : w = fun j ↦ ∑ i, c j i • v i := funext fun j ↦ (hc j).symm
  have hcomp : fanoFrameRestrict d w =
      (homogeneousLinearSubst d c).comp (fanoFrameRestrict d v) := by
    rw [hfun]
    exact (homogeneousLinearSubst_comp d c v).symm
  intro F hF
  rw [LinearMap.mem_ker] at hF ⊢
  rw [hcomp, LinearMap.comp_apply, hF, map_zero]

/-- Any two vector tuples spanning the same submodule of `Fin n → K` have identical
`fanoFrameRestrict` kernels. -/
theorem ker_fanoFrameRestrict_eq_of_span_eq {K : Type*} [CommRing K] {n r r' : ℕ} (d : ℕ)
    {u : Fin (r + 1) → Fin n → K} {u' : Fin (r' + 1) → Fin n → K}
    (hspan : Submodule.span K (Set.range u) = Submodule.span K (Set.range u')) :
    LinearMap.ker (fanoFrameRestrict d u) = LinearMap.ker (fanoFrameRestrict d u') :=
  le_antisymm (ker_fanoFrameRestrict_le_of_span_le d hspan.symm.le)
    (ker_fanoFrameRestrict_le_of_span_le d hspan.le)

/-- The subspace `I_d(W) ⊆ Pol_d(K^n)` of degree-`d` homogeneous forms universally vanishing along a
submodule `W ⊆ K^n`. Whenever `u` spans `W` (in particular for any ordered basis of `W`),
`fanoIncidenceSubspace d W` equals `LinearMap.ker (fanoFrameRestrict d u)`. -/
noncomputable def fanoIncidenceSubspace {K : Type*} [CommRing K] {n : ℕ} (d : ℕ)
    (W : Submodule K (Fin n → K)) :
    Submodule K (MvPolynomial.homogeneousSubmodule (Fin n) K d) :=
  ⨅ (r : ℕ) (u : Fin (r + 1) → W),
    LinearMap.ker (fanoFrameRestrict d fun i ↦ (u i : Fin n → K))

/-- Definitional formula for `fanoIncidenceSubspace d W` as the intersection of restriction kernels
over all tuples in `W`. -/
theorem fanoIncidenceSubspace_def {K : Type*} [CommRing K] {n : ℕ} (d : ℕ)
    (W : Submodule K (Fin n → K)) :
    fanoIncidenceSubspace d W =
      ⨅ (r : ℕ) (u : Fin (r + 1) → W),
        LinearMap.ker (fanoFrameRestrict d fun i ↦ (u i : Fin n → K)) := by
  rfl

/-- Membership criterion for `fanoIncidenceSubspace d W` in terms of vanishing under
`fanoFrameRestrict` along all tuples in `W`. -/
@[grind =]
theorem mem_fanoIncidenceSubspace_iff {K : Type*} [CommRing K] {n d : ℕ}
    {W : Submodule K (Fin n → K)} {F : MvPolynomial.homogeneousSubmodule (Fin n) K d} :
    F ∈ fanoIncidenceSubspace d W ↔
      ∀ (r : ℕ) (u : Fin (r + 1) → W),
        fanoFrameRestrict d (fun i ↦ (u i : Fin n → K)) F = 0 := by
  simp only [fanoIncidenceSubspace_def, Submodule.mem_iInf, LinearMap.mem_ker]

/-- Basis-independence of `fanoIncidenceSubspace d W`: for any tuple `u : Fin (r + 1) → Fin n → K`
spanning `W`, `fanoIncidenceSubspace d W = LinearMap.ker (fanoFrameRestrict d u)`. -/
theorem fanoIncidenceSubspace_eq_ker_of_span_eq {K : Type*} [CommRing K] {n r : ℕ} (d : ℕ)
    {W : Submodule K (Fin n → K)} {u : Fin (r + 1) → Fin n → K}
    (hu : Submodule.span K (Set.range u) = W) :
    fanoIncidenceSubspace d W = LinearMap.ker (fanoFrameRestrict d u) := by
  rw [fanoIncidenceSubspace_def]
  refine le_antisymm ?_ ?_
  · let uW : Fin (r + 1) → W := fun i ↦ ⟨u i, hu ▸ Submodule.subset_span ⟨i, rfl⟩⟩
    exact (iInf_le (fun r' : ℕ ↦ ⨅ u' : Fin (r' + 1) → W,
      LinearMap.ker (fanoFrameRestrict d fun i ↦ (u' i : Fin n → K))) r).trans
      (iInf_le (fun u' : Fin (r + 1) → W ↦
        LinearMap.ker (fanoFrameRestrict d fun i ↦ (u' i : Fin n → K))) uW)
  · refine le_iInf fun r' ↦ le_iInf fun u' ↦ ker_fanoFrameRestrict_le_of_span_le d ?_
    rw [hu, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (u' j).property

/-- For any ordered basis `b : Module.Basis (Fin (r + 1)) K W`, `fanoIncidenceSubspace d W` equals
`LinearMap.ker (fanoFrameRestrict d fun i ↦ (b i : Fin n → K))`. -/
theorem fanoIncidenceSubspace_eq_ker_basis {K : Type*} [CommRing K] {n r : ℕ} (d : ℕ)
    {W : Submodule K (Fin n → K)} (b : Module.Basis (Fin (r + 1)) K W) :
    fanoIncidenceSubspace d W =
      LinearMap.ker (fanoFrameRestrict d fun i ↦ (b i : Fin n → K)) := by
  refine fanoIncidenceSubspace_eq_ker_of_span_eq d ?_
  change Submodule.span K (Set.range (W.subtype ∘ ⇑b)) = W
  rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]

/-- Over a field `K`, if `u : Fin (r + 1) → Fin n → K` is linearly independent, then
`fanoFrameRestrict d u` is surjective. -/
theorem fanoFrameRestrict_surjective {K : Type*} [Field K] {n r : ℕ} (d : ℕ)
    {u : Fin (r + 1) → Fin n → K} (hu : LinearIndependent K u) :
    Function.Surjective (fanoFrameRestrict d u) := by
  let f : (Fin (r + 1) → K) →ₗ[K] (Fin n → K) := Fintype.linearCombination K u
  have hker : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr hu.fintypeLinearCombination_injective
  obtain ⟨π, hπ⟩ := f.exists_leftInverse_of_injective hker
  let v : Fin n → Fin (r + 1) → K :=
    fun q j ↦ π (Pi.single (M := fun _ ↦ K) q (1 : K)) j
  have huv : (fun i : Fin (r + 1) ↦ ∑ q : Fin n, u i q • v q) =
      fun i ↦ Pi.single (M := fun _ ↦ K) i (1 : K) := by
    ext i j
    have hui : (∑ q : Fin n, u i q • Pi.single (M := fun _ ↦ K) q (1 : K)) = u i := by
      ext q'
      simp [Pi.single_apply]
    have hfu : f (Pi.single (M := fun _ ↦ K) i (1 : K)) = u i := by
      simp [f, Fintype.linearCombination_apply, Pi.single_apply]
    have hπu : π (u i) = Pi.single (M := fun _ ↦ K) i (1 : K) := by
      rw [← hfu]
      exact LinearMap.congr_fun hπ (Pi.single (M := fun _ ↦ K) i (1 : K))
    have hsum : (∑ q : Fin n, u i q • v q) j =
        (∑ q : Fin n, u i q • π (Pi.single (M := fun _ ↦ K) q (1 : K))) j := by
      simp [v]
    have hsmul : (∑ q : Fin n,
        (u i q • π (Pi.single (M := fun _ ↦ K) q (1 : K)) : Fin (r + 1) → K)) =
        π (∑ q : Fin n, u i q • Pi.single (M := fun _ ↦ K) q (1 : K)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ ↦ (π.map_smul _ _).symm
    rw [hsum, congr_fun hsmul j, hui, hπu]
  have hsec : (fanoFrameRestrict d u).comp (homogeneousLinearSubst d v) = LinearMap.id := by
    change (homogeneousLinearSubst d u).comp (homogeneousLinearSubst d v) = LinearMap.id
    rw [homogeneousLinearSubst_comp, huv, homogeneousLinearSubst_single]
  exact Function.RightInverse.surjective (LinearMap.congr_fun hsec)

/-- The space `MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K d` of degree-`d` homogeneous
polynomials in `r + 1` variables has dimension `(d + r).choose r`. -/
theorem finrank_homogeneousSubmodule_fin_succ (K : Type*) [CommSemiring K]
    [StrongRankCondition K] (r d : ℕ) :
    Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K d) =
      (d + r).choose r := by
  rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq]
  have hsub : r + 1 + d - 1 = d + r := by omega
  rw [hsub, Nat.choose_symm_add]

/-- Over a field `K`, for any linearly independent `(r + 1)`-frame `u : Fin (r + 1) → Fin n → K`,
the Fano incidence kernel `LinearMap.ker (fanoFrameRestrict d u)` has exact dimension
`(n - 1 + d).choose d - (d + r).choose r`. -/
theorem finrank_ker_fanoFrameRestrict {K : Type*} [Field K] {n r : ℕ} (d : ℕ)
    {u : Fin (r + 1) → Fin n → K} (hu : LinearIndependent K u) :
    Module.finrank K (LinearMap.ker (fanoFrameRestrict d u)) =
      (n - 1 + d).choose d - (d + r).choose r := by
  have hrn : r + 1 ≤ n := by
    simpa using hu.fintype_card_le_finrank
  have hn : n - 1 + 1 = n := by omega
  have hdom : Module.finrank K (MvPolynomial.homogeneousSubmodule (Fin n) K d) =
      (n - 1 + d).choose d := by
    conv_lhs => rw [← hn]
    rw [finrank_homogeneousSubmodule_fin_succ]
    have hcomm : d + (n - 1) = n - 1 + d := Nat.add_comm _ _
    rw [hcomm, Nat.choose_symm_add]
  have hsurj := fanoFrameRestrict_surjective d hu
  have hrng : Module.finrank K (LinearMap.range (fanoFrameRestrict d u)) = (d + r).choose r := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, finrank_homogeneousSubmodule_fin_succ]
  have hadd := LinearMap.finrank_range_add_finrank_ker (fanoFrameRestrict d u)
  rw [hrng, hdom] at hadd
  omega

/-- Over a field `K`, for every `(r + 1)`-dimensional subspace
`W : TauCeti.finiteGrassmannian K (r + 1) n`, `fanoIncidenceSubspace d W.1` has exact dimension
`(n - 1 + d).choose d - (d + r).choose r`. -/
theorem finrank_fanoIncidenceSubspace {K : Type*} [Field K] {n r : ℕ} (d : ℕ)
    (W : TauCeti.finiteGrassmannian K (r + 1) n) :
    Module.finrank K (fanoIncidenceSubspace d W.val) =
      (n - 1 + d).choose d - (d + r).choose r := by
  let b := Module.finBasisOfFinrankEq K W.val W.property
  have hb : LinearIndependent K fun i ↦ (b i : Fin n → K) :=
    b.linearIndependent.map' W.val.subtype W.val.ker_subtype
  rw [fanoIncidenceSubspace_eq_ker_basis d b, finrank_ker_fanoFrameRestrict d hb]

/-- On the coordinate `2`-plane `span {e_0, e_1} ⊆ ℚ^3`, the nonzero linear form `X 2` belongs to
`fanoIncidenceSubspace 1 W`, while `X 0` does not. -/
theorem exists_ne_zero_mem_and_notMem_fanoIncidenceSubspace :
    ∃ (W : Submodule ℚ (Fin 3 → ℚ))
      (F G : MvPolynomial.homogeneousSubmodule (Fin 3) ℚ 1),
      F ≠ 0 ∧ F ∈ fanoIncidenceSubspace 1 W ∧ G ∉ fanoIncidenceSubspace 1 W := by
  let u : Fin 2 → Fin 3 → ℚ := fun i ↦ Pi.single (M := fun _ ↦ ℚ) i.castSucc 1
  let W : Submodule ℚ (Fin 3 → ℚ) := Submodule.span ℚ (Set.range u)
  let F : MvPolynomial.homogeneousSubmodule (Fin 3) ℚ 1 :=
    ⟨MvPolynomial.X 2, MvPolynomial.isHomogeneous_X ℚ 2⟩
  let G : MvPolynomial.homogeneousSubmodule (Fin 3) ℚ 1 :=
    ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X ℚ 0⟩
  refine ⟨W, F, G, ?_, ?_, ?_⟩
  · intro hF
    have hX : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℚ) = 0 :=
      congrArg Subtype.val hF
    have h1 : MvPolynomial.eval (fun _ : Fin 3 ↦ (1 : ℚ)) (MvPolynomial.X 2) = 0 := by
      rw [hX, map_zero]
    simp at h1
  · rw [fanoIncidenceSubspace_eq_ker_of_span_eq 1 (u := u) rfl, LinearMap.mem_ker]
    ext1
    rw [coe_fanoFrameRestrict_apply, ZeroMemClass.coe_zero]
    change MvPolynomial.aeval _ (MvPolynomial.X (2 : Fin 3)) = 0
    rw [MvPolynomial.aeval_X, Fin.sum_univ_two]
    have hu0 : u 0 2 = 0 := by decide
    have hu1 : u 1 2 = 0 := by decide
    simp [hu0, hu1]
  · rw [fanoIncidenceSubspace_eq_ker_of_span_eq 1 (u := u) rfl, LinearMap.mem_ker]
    intro hG
    have hX := congrArg Subtype.val hG
    rw [coe_fanoFrameRestrict_apply, ZeroMemClass.coe_zero] at hX
    change MvPolynomial.aeval _ (MvPolynomial.X (0 : Fin 3)) = 0 at hX
    rw [MvPolynomial.aeval_X, Fin.sum_univ_two] at hX
    have hu0 : u 0 0 = 1 := by decide
    have hu1 : u 1 0 = 0 := by decide
    rw [hu0, hu1, one_smul, zero_smul, add_zero] at hX
    have h1 : MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℚ)) (MvPolynomial.X 0) = 0 := by
      rw [hX, map_zero]
    simp at h1

end FanoIncidence

end Module.Grassmannian
