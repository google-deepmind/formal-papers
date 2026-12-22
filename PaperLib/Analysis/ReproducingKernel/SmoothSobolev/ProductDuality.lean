module

public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Direct-Sum Vector-Valued RKHSs, Riesz Duality, and Sup-Norm Bounds

This module develops finite $L^2$-direct sums of real scalar reproducing kernel Hilbert spaces,
Fréchet--Riesz duality pairings, and uniform supremum-norm bounds on compact domains:

1. **Direct-sum vector-valued RKHS (`RKHS.ProductRKHS`)**:
   Hilbert space structure (`AddCommGroup`, `Module ℝ`, `InnerProductSpace ℝ`, `CompleteSpace`)
   and `RKHS ℝ (ProductRKHS F) Z (EuclideanSpace ℝ ι)` instance for finite families of real
   scalar RKHSs `F i` over a common domain `Z`.
2. **Fréchet--Riesz duality (`RKHS.rieszRep`)**:
   explicit isometric identification `(InnerProductSpace.toDual ℝ H).symm` with pairing and norm
   identities `RKHS.inner_rieszRep_eq`, `RKHS.inner_eq_rieszRep`, and `RKHS.norm_rieszRep`.
3. **Uniform sup-norm bounds**:
   pointwise Cauchy--Schwarz kernel bounds `RKHS.abs_apply_le_sqrt_kernel` and uniform supremum
   bounds `RKHS.exists_sup_bound_of_isCompact` and `RKHS.exists_productRKHS_sup_bound_of_isCompact`
   over compact subsets and compact spaces.

## References

* Andrew Bennett, Nathan Kallus, *The Variational Method of Moments*, arXiv:2012.09422 (2020)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace
open Filter Topology Metric

namespace RKHS

section ProductDuality

/-- Finite $L^2$-direct sum of real scalar reproducing kernel Hilbert spaces `F i` over a common
domain `Z`, realized as a vector-valued RKHS taking values in `EuclideanSpace ℝ ι`. -/
@[ext]
structure ProductRKHS {ι Z : Type*} [Fintype ι] [DecidableEq ι] (F : ι → Type*)
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) Z ℝ] where
  /-- Underlying `L²` direct-sum element in `WithLp 2 (∀ i, F i)`. -/
  toLp : WithLp 2 (∀ i, F i)

namespace ProductRKHS

variable {ι Z : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) Z ℝ]

/-- Extract the underlying dependent tuple `(i : ι) → F i` from an element of `ProductRKHS F`. -/
def ofLp (f : ProductRKHS F) : ∀ i, F i := f.toLp.ofLp

lemma ofLp_def (f : ProductRKHS F) : f.ofLp = f.toLp.ofLp := rfl

@[simp, grind =]
lemma toLp_ofLp (f : ProductRKHS F) : WithLp.toLp 2 f.ofLp = f.toLp := rfl

@[simp, grind =]
lemma ofLp_mk (x : WithLp 2 (∀ i, F i)) : (ProductRKHS.mk x).ofLp = x.ofLp := rfl

instance instZero : Zero (ProductRKHS F) := ⟨⟨0⟩⟩

instance instAdd : Add (ProductRKHS F) := ⟨fun f g ↦ ⟨f.toLp + g.toLp⟩⟩

instance instNeg : Neg (ProductRKHS F) := ⟨fun f ↦ ⟨-f.toLp⟩⟩

instance instSub : Sub (ProductRKHS F) := ⟨fun f g ↦ ⟨f.toLp - g.toLp⟩⟩

instance instSMulNat : SMul ℕ (ProductRKHS F) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

instance instSMulInt : SMul ℤ (ProductRKHS F) := ⟨fun n f ↦ ⟨n • f.toLp⟩⟩

instance instSMulReal : SMul ℝ (ProductRKHS F) := ⟨fun c f ↦ ⟨c • f.toLp⟩⟩

@[simp] lemma toLp_zero : (0 : ProductRKHS F).toLp = 0 := rfl

@[simp] lemma toLp_add (f g : ProductRKHS F) : (f + g).toLp = f.toLp + g.toLp := rfl

@[simp] lemma toLp_neg (f : ProductRKHS F) : (-f).toLp = -f.toLp := rfl

@[simp] lemma toLp_sub (f g : ProductRKHS F) : (f - g).toLp = f.toLp - g.toLp := rfl

@[simp] lemma toLp_smul (c : ℝ) (f : ProductRKHS F) : (c • f).toLp = c • f.toLp := rfl

@[simp] lemma toLp_nsmul (n : ℕ) (f : ProductRKHS F) : (n • f).toLp = n • f.toLp := rfl

@[simp] lemma toLp_zsmul (n : ℤ) (f : ProductRKHS F) : (n • f).toLp = n • f.toLp := rfl

@[simp] lemma ofLp_zero (i : ι) : (0 : ProductRKHS F).ofLp i = 0 := rfl

@[simp] lemma ofLp_add (f g : ProductRKHS F) (i : ι) :
    (f + g).ofLp i = f.ofLp i + g.ofLp i := rfl

@[simp] lemma ofLp_neg (f : ProductRKHS F) (i : ι) : (-f).ofLp i = -f.ofLp i := rfl

@[simp] lemma ofLp_sub (f g : ProductRKHS F) (i : ι) :
    (f - g).ofLp i = f.ofLp i - g.ofLp i := rfl

@[simp] lemma ofLp_smul (c : ℝ) (f : ProductRKHS F) (i : ι) :
    (c • f).ofLp i = c • f.ofLp i := rfl

instance instAddCommGroup : AddCommGroup (ProductRKHS F) where
  add_assoc a b c := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp [add_assoc]
  zero_add a := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  add_zero a := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  nsmul := (· • ·)
  nsmul_zero a := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  nsmul_succ n a := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp [succ_nsmul]
  zsmul := (· • ·)
  zsmul_zero' a := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  zsmul_succ' n a := by
    apply ProductRKHS.ext; apply PiLp.ext; intro i
    exact SubNegMonoid.zsmul_succ' n (a.ofLp i)
  zsmul_neg' n a := by
    apply ProductRKHS.ext; apply PiLp.ext; intro i
    exact SubNegMonoid.zsmul_neg' n (a.ofLp i)
  neg_add_cancel a := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  add_comm a b := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp [add_comm]
  sub_eq_add_neg a b := by
    apply ProductRKHS.ext; apply PiLp.ext; intro i; simp [sub_eq_add_neg]

instance instModule : Module ℝ (ProductRKHS F) where
  one_smul f := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  mul_smul a b f := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp [mul_smul]
  smul_zero a := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  smul_add a f g := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp
  add_smul a b f := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp [add_smul]
  zero_smul f := by apply ProductRKHS.ext; apply PiLp.ext; intro i; simp

/-- Pre-inner product core on `ProductRKHS F` induced by `WithLp 2 (∀ i, F i)`. -/
@[instance_reducible]
noncomputable def innerCore : InnerProductSpace.Core ℝ (ProductRKHS F) where
  inner f g := ⟪f.toLp, g.toLp⟫_ℝ
  conj_inner_symm f g := by simp [real_inner_comm]
  re_inner_nonneg f := inner_self_nonneg
  add_left f g h := inner_add_left f.toLp g.toLp h.toLp
  smul_left f g c := inner_smul_left f.toLp g.toLp c
  definite f h := by
    apply ProductRKHS.ext
    rw [toLp_zero]
    exact inner_self_eq_zero.mp h

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (ProductRKHS F) :=
  innerCore.toNormedAddCommGroup

noncomputable instance instInnerProductSpace : InnerProductSpace ℝ (ProductRKHS F) :=
  InnerProductSpace.ofCore innerCore.toCore

@[simp]
lemma norm_toLp (f : ProductRKHS F) : ‖f.toLp‖ = ‖f‖ := by
  have hsq : ‖f.toLp‖ ^ 2 = ‖f‖ ^ 2 :=
    (real_inner_self_eq_norm_sq f.toLp).symm.trans (real_inner_self_eq_norm_sq f)
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Linear isometric equivalence between `ProductRKHS F` and `WithLp 2 (∀ i, F i)`. -/
noncomputable def toLpLinearIsometryEquiv :
    ProductRKHS F ≃ₗᵢ[ℝ] WithLp 2 (∀ i : ι, F i) where
  toFun := ProductRKHS.toLp
  invFun := ProductRKHS.mk
  left_inv f := by ext; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := norm_toLp f

instance instCompleteSpace : CompleteSpace (ProductRKHS F) := by
  have hrange : Set.range (toLpLinearIsometryEquiv (F := F)).symm = Set.univ :=
    (toLpLinearIsometryEquiv (F := F)).symm.surjective.range_eq
  rw [completeSpace_iff_isComplete_univ, ← hrange]
  exact (toLpLinearIsometryEquiv (F := F)).symm.isometry.isUniformInducing.isComplete_range

/-- Inner product in `ProductRKHS F` equals the sum of component inner products. -/
@[simp, grind =]
theorem inner_eq (f g : ProductRKHS F) :
    ⟪f, g⟫_ℝ = ∑ i : ι, ⟪f.ofLp i, g.ofLp i⟫_ℝ :=
  PiLp.inner_apply f.toLp g.toLp

/-- Squared norm in `ProductRKHS F` equals the sum of squared component norms. -/
@[simp, grind =]
theorem norm_sq_eq (f : ProductRKHS F) :
    ‖f‖ ^ 2 = ∑ i : ι, ‖f.ofLp i‖ ^ 2 := by
  rw [← norm_toLp]
  exact PiLp.norm_sq_eq_of_L2 (fun i ↦ F i) f.toLp

/-- Each component norm is bounded by the `ProductRKHS` norm. -/
theorem norm_coord_le (f : ProductRKHS F) (i : ι) :
    ‖f.ofLp i‖ ≤ ‖f‖ := by
  have h1 : ‖f.ofLp i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [norm_sq_eq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖f.ofLp j‖) (Finset.mem_univ i)
  exact le_of_sq_le_sq h1 (norm_nonneg f)

/-- Continuous linear projection from `ProductRKHS F` onto its `i`-th component RKHS `F i`. -/
noncomputable def projCLM (i : ι) : ProductRKHS F →L[ℝ] F i :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.ofLp i
      map_add' := fun f g ↦ ofLp_add f g i
      map_smul' := fun c f ↦ ofLp_smul c f i }
    1 (fun f ↦ by simpa using norm_coord_le f i)

@[simp]
lemma projCLM_apply (i : ι) (f : ProductRKHS F) : projCLM i f = f.ofLp i := rfl

/-- Continuous linear embedding of `ProductRKHS F` into functions `Z → EuclideanSpace ℝ ι`. -/
noncomputable def coeCLMReal :
    ProductRKHS F →L[ℝ] (Z → EuclideanSpace ℝ ι) where
  toFun f z := WithLp.toLp 2 fun i ↦ f.ofLp i z
  map_add' f g := by ext z i; simp
  map_smul' c f := by ext z i; simp
  cont := by
    refine continuous_pi fun z ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    exact (RKHS.continuous_eval_const (H := F i) z).comp (projCLM i).continuous

noncomputable instance instRKHS : RKHS ℝ (ProductRKHS F) Z (EuclideanSpace ℝ ι) where
  coeCLM := coeCLMReal
  coeCLM_injective := by
    intro f g h
    apply ProductRKHS.ext
    apply PiLp.ext
    intro i
    apply RKHS.ext
    intro z
    have hz : coeCLMReal f z = coeCLMReal g z := congrFun h z
    exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hz

/-- Pointwise coordinate evaluation in `ProductRKHS F` recovers the `i`-th component RKHS
function evaluated at `z`. -/
@[simp, grind =]
theorem apply_eq (f : ProductRKHS F) (z : Z) (i : ι) :
    (f z) i = f.ofLp i z :=
  rfl

end ProductRKHS

/-- Inner product in `ProductRKHS F` equals the sum of component inner products. -/
theorem inner_productRKHS {ι Z : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) Z ℝ] (f g : ProductRKHS F) :
    ⟪f, g⟫_ℝ = ∑ i : ι, ⟪f.ofLp i, g.ofLp i⟫_ℝ :=
  ProductRKHS.inner_eq f g

/-- Squared norm in `ProductRKHS F` equals the sum of squared component norms. -/
theorem norm_sq_productRKHS {ι Z : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) Z ℝ] (f : ProductRKHS F) :
    ‖f‖ ^ 2 = ∑ i : ι, ‖f.ofLp i‖ ^ 2 :=
  ProductRKHS.norm_sq_eq f

/-- Coordinate evaluation `(f z) i = f.ofLp i z` for elements of `ProductRKHS F`. -/
@[simp, grind =]
theorem productRKHS_apply {ι Z : Type*} [Fintype ι] [DecidableEq ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
    [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) Z ℝ]
    (f : ProductRKHS F) (z : Z) (i : ι) :
    (f z) i = f.ofLp i z :=
  ProductRKHS.apply_eq f z i

/-- Fréchet--Riesz representer of a continuous linear functional `h : StrongDual ℝ H` on a real
Hilbert space `H`. -/
noncomputable def rieszRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (h : StrongDual ℝ H) : H :=
  (InnerProductSpace.toDual ℝ H).symm h

theorem rieszRep_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (h : StrongDual ℝ H) :
    rieszRep h = (InnerProductSpace.toDual ℝ H).symm h := rfl

/-- Riesz duality pairing identity `⟪rieszRep h, f⟫_ℝ = h f`. -/
@[simp, grind =]
theorem inner_rieszRep_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (h : StrongDual ℝ H) (f : H) :
    ⟪rieszRep h, f⟫_ℝ = h f :=
  InnerProductSpace.toDual_symm_apply

/-- Symmetric Riesz duality pairing identity `⟪f, rieszRep h⟫_ℝ = h f`. -/
@[simp, grind =]
theorem inner_eq_rieszRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H) (h : StrongDual ℝ H) :
    ⟪f, rieszRep h⟫_ℝ = h f :=
  (real_inner_comm _ _).trans (inner_rieszRep_eq h f)

/-- Isometric norm equality `‖rieszRep h‖ = ‖h‖` for the Riesz representer. -/
@[simp, grind =]
theorem norm_rieszRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (h : StrongDual ℝ H) :
    ‖rieszRep h‖ = ‖h‖ :=
  (InnerProductSpace.toDual ℝ H).symm.norm_map h

/-- `rieszRep` is left inverse to `InnerProductSpace.toDual ℝ H`. -/
@[simp, grind =]
theorem rieszRep_toDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (f : H) :
    rieszRep (InnerProductSpace.toDual ℝ H f) = f :=
  (InnerProductSpace.toDual ℝ H).symm_apply_apply f

/-- `InnerProductSpace.toDual ℝ H` is left inverse to `rieszRep`. -/
@[simp, grind =]
theorem toDual_rieszRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (h : StrongDual ℝ H) :
    InnerProductSpace.toDual ℝ H (rieszRep h) = h :=
  (InnerProductSpace.toDual ℝ H).apply_symm_apply h

/-- Pointwise Cauchy--Schwarz bound `|f z| ≤ √(RKHS.kernel F z z 1) * ‖f‖` in a scalar RKHS. -/
theorem abs_apply_le_sqrt_kernel {F Z : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F Z ℝ] (f : F) (z : Z) :
    |f z| ≤ √(RKHS.kernel F z z 1) * ‖f‖ := by
  have hev : f z = ⟪RKHS.kerFun F z 1, f⟫_ℝ := by simp
  have hcs : |f z| ≤ ‖RKHS.kerFun F z 1‖ * ‖f‖ := by
    rw [hev]
    exact abs_real_inner_le_norm (RKHS.kerFun F z 1) f
  have hnorm : ‖RKHS.kerFun F z 1‖ = √(RKHS.kernel F z z 1) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← RKHS.kernel_inner (H := F) z z 1 1]
    simp
  rwa [hnorm] at hcs

/-- Pointwise Cauchy--Schwarz bound `|f z| ≤ √(K z z) * ‖f‖` when `K` is the scalar kernel of
`F`. -/
private lemma abs_apply_le_sqrt_of_kernel_eq {F Z : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F Z ℝ] {K : Z → Z → ℝ}
    (hK : ∀ x y, RKHS.kernel F x y 1 = K x y) (f : F) (z : Z) :
    |f z| ≤ √(K z z) * ‖f‖ := by
  simpa [hK z z] using abs_apply_le_sqrt_kernel f z

/-- Uniform sup-norm bound on a compact subset `𝓩` for a scalar RKHS with continuous kernel. -/
theorem exists_sup_bound_of_isCompact {F Z : Type*} [TopologicalSpace Z]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F Z ℝ]
    {K : Z → Z → ℝ} (hK : ∀ x y, RKHS.kernel F x y 1 = K x y)
    (hKc : Continuous (Function.uncurry K)) {𝓩 : Set Z} (h𝓩 : IsCompact 𝓩) :
    ∃ kF > 0, ∀ (f : F), ∀ z ∈ 𝓩, |f z| ≤ kF * ‖f‖ := by
  have hcont : Continuous (fun z : Z ↦ √(K z z)) :=
    (hKc.comp (continuous_id.prodMk continuous_id)).sqrt
  obtain ⟨C, hC⟩ := h𝓩.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 1, by positivity, fun f z hz ↦ ?_⟩
  have h1 : |f z| ≤ √(K z z) * ‖f‖ := abs_apply_le_sqrt_of_kernel_eq hK f z
  have h2 : √(K z z) ≤ max C 1 := by
    have hnorm : √(K z z) ≤ C := by
      have hn := hC z hz
      rwa [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hn
    exact hnorm.trans (le_max_left C 1)
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg f))

/-- Uniform sup-norm bound on a compact space `Z` for a scalar RKHS with continuous kernel. -/
theorem exists_sup_bound_of_compactSpace {F Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F] [RKHS ℝ F Z ℝ]
    {K : Z → Z → ℝ} (hK : ∀ x y, RKHS.kernel F x y 1 = K x y)
    (hKc : Continuous (Function.uncurry K)) :
    ∃ kF > 0, ∀ (f : F) (z : Z), |f z| ≤ kF * ‖f‖ := by
  obtain ⟨kF, hkF, hbd⟩ := exists_sup_bound_of_isCompact hK hKc isCompact_univ
  exact ⟨kF, hkF, fun f z ↦ hbd f z (Set.mem_univ z)⟩

/-- Uniform coordinatewise sup-norm bound on a compact subset `𝓩` for `ProductRKHS F` when each
component kernel is continuous. -/
theorem exists_productRKHS_sup_bound_of_isCompact {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace Z] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) Z ℝ]
    {K : ι → Z → Z → ℝ} (hK : ∀ i x y, RKHS.kernel (F i) x y 1 = K i x y)
    (hKc : ∀ i, Continuous (Function.uncurry (K i))) {𝓩 : Set Z} (h𝓩 : IsCompact 𝓩) :
    ∃ kF > 0, ∀ (f : ProductRKHS F), ∀ z ∈ 𝓩, ∀ i : ι, |f z i| ≤ kF * ‖f‖ := by
  choose C hC_pos hC using fun i ↦
    exists_sup_bound_of_isCompact (hK i) (hKc i) h𝓩
  refine ⟨1 + ∑ i : ι, C i, ?_, fun f z hz i ↦ ?_⟩
  · have hsum_nonneg : 0 ≤ ∑ i : ι, C i :=
      Finset.sum_nonneg fun j _ ↦ le_of_lt (hC_pos j)
    linarith
  · have h1 : |f.ofLp i z| ≤ C i * ‖f.ofLp i‖ := hC i (f.ofLp i) z hz
    have hCi : C i ≤ 1 + ∑ j : ι, C j := by
      have hle : C i ≤ ∑ j : ι, C j :=
        Finset.single_le_sum (fun j _ ↦ le_of_lt (hC_pos j)) (Finset.mem_univ i)
      linarith
    have hnorm : ‖f.ofLp i‖ ≤ ‖f‖ := ProductRKHS.norm_coord_le f i
    rw [productRKHS_apply]
    exact h1.trans (mul_le_mul hCi hnorm (norm_nonneg _) (by
      have : 0 ≤ ∑ j : ι, C j := Finset.sum_nonneg fun j _ ↦ le_of_lt (hC_pos j)
      linarith))

/-- Uniform coordinatewise sup-norm bound on a compact space `Z` for `ProductRKHS F` when each
component kernel is continuous. -/
theorem exists_productRKHS_sup_bound_of_compactSpace {ι Z : Type*} [Fintype ι] [DecidableEq ι]
    [TopologicalSpace Z] [CompactSpace Z] {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, InnerProductSpace ℝ (F i)] [∀ i, CompleteSpace (F i)] [∀ i, RKHS ℝ (F i) Z ℝ]
    {K : ι → Z → Z → ℝ} (hK : ∀ i x y, RKHS.kernel (F i) x y 1 = K i x y)
    (hKc : ∀ i, Continuous (Function.uncurry (K i))) :
    ∃ kF > 0, ∀ (f : ProductRKHS F) (z : Z) (i : ι), |f z i| ≤ kF * ‖f‖ := by
  obtain ⟨kF, hkF, hbd⟩ := exists_productRKHS_sup_bound_of_isCompact hK hKc isCompact_univ
  exact ⟨kF, hkF, fun f z i ↦ hbd f z (Set.mem_univ z) i⟩

end ProductDuality

end RKHS
