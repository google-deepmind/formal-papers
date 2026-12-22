module

public import PaperLib.Optimization.ScaledRelativeGraph.Arc

/-!
# Pre-Scalar Multiplication, Complex Realizations, and Homogeneous SRG Representations

Pre-scalar multiplication on operator classes, 2D complex-multiplication and origin-supported
infinity realizations, and the nonnegative-homogeneous representation criterion for SRG-fullness.

## Main declarations

- `MonotoneOperator.srg_compSmulOp`, `MonotoneOperator.finiteSRG_compSmulOp`,
  `MonotoneOperator.classCompSmul`, `MonotoneOperator.classSRG_classCompSmul`,
  `MonotoneOperator.IsSRGFull.classCompSmul`,
  `MonotoneOperator.hasLeftArcProperty_iff_hasRightArcProperty_classCompSmul_neg`
- `MonotoneOperator.complexMulOp`, `MonotoneOperator.inftyOriginOp`,
  `MonotoneOperator.srg_complexMulOp`, `MonotoneOperator.finiteSRG_complexMulOp`,
  `MonotoneOperator.srg_inftyOriginOp`, `MonotoneOperator.opAdd_complexMulOp`,
  `MonotoneOperator.opComp_complexMulOp`, `MonotoneOperator.complexMulOpULift`
- `MonotoneOperator.IsNonnegHomogeneous3`, `MonotoneOperator.RepresentsClass`,
  `MonotoneOperator.isSRGFull_of_representsClass`, `MonotoneOperator.RepresentsClass.inter_max`,
  `MonotoneOperator.not_isSRGFull_monotoneClass_union_neg`,
  `MonotoneOperator.not_representsClass_min_monotoneClass_union_neg`

## References

* Ernest K. Ryu, Robert Hannah, Wotao Yin, *Scaled Relative Graphs: Nonexpansive operators via
  2D Euclidean Geometry*, arXiv:1902.09788 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open ComplexConjugate Set
open scoped InnerProductSpace Real

namespace MonotoneOperator

universe u

private lemma norm_sq_complex_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  simpa [Complex.normSq_apply, sq] using (Complex.normSq_eq_norm_sq z).symm

private lemma eq_or_eq_conj_of_re_eq_of_norm_sq_eq {w z : ℂ}
    (hre : w.re = z.re) (hnorm : ‖w‖ ^ 2 = ‖z‖ ^ 2) : w = z ∨ w = conj z := by
  have him : w.im ^ 2 = z.im ^ 2 := by
    linarith [norm_sq_complex_eq w, norm_sq_complex_eq z, show w.re ^ 2 = z.re ^ 2 by rw [hre]]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp him with h | h
  · exact Or.inl (Complex.ext hre h)
  · exact Or.inr (Complex.ext (by simp [hre]) (by simp [h]))

/-! ### 1. Pre-Scalar Multiplication, Complex Multiplication, and Homogeneous Representations -/

private lemma invSet_smulRealSet_inv_invSet {α : ℝ} (hα : α ≠ 0) (S : Set (OnePoint ℂ)) :
    OnePoint.invSet (OnePoint.smulRealSet α⁻¹ (OnePoint.invSet S)) =
      OnePoint.smulRealSet α S := by
  ext z; induction z using OnePoint.rec with
  | infty =>
    rw [OnePoint.infty_mem_invSet_iff, OnePoint.coe_mem_smulRealSet_iff (inv_ne_zero hα),
      smul_zero, OnePoint.zero_mem_invSet_iff, OnePoint.infty_mem_smulRealSet_iff]
  | coe w =>
    rcases eq_or_ne w 0 with rfl | hw
    · rw [OnePoint.zero_mem_invSet_iff, OnePoint.infty_mem_smulRealSet_iff,
        OnePoint.infty_mem_invSet_iff, OnePoint.coe_mem_smulRealSet_iff hα, smul_zero]
    · rw [OnePoint.mem_invSet_iff, OnePoint.extInv_coe_of_ne_zero hw,
        OnePoint.coe_mem_smulRealSet_iff (inv_ne_zero hα), inv_inv, OnePoint.mem_invSet_iff,
        OnePoint.coe_mem_smulRealSet_iff hα]
      have hne : α • w⁻¹ ≠ 0 := by
        rw [Complex.real_smul]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hα) (inv_ne_zero hw)
      have hinv : (α • w⁻¹)⁻¹ = α⁻¹ • w := by
        rw [Complex.real_smul, Complex.real_smul, mul_inv_rev, inv_inv, ← Complex.ofReal_inv,
          mul_comm]
      rw [OnePoint.extInv_coe_of_ne_zero hne, hinv]

/-- Pre-composition with nonzero real scalar multiplication scales the SRG by `α`. -/
theorem srg_compSmulOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : ℝ} (hα : α ≠ 0) (A : H → Set H) :
    srg (compSmulOp α A) = OnePoint.smulRealSet α (srg A) := by
  rw [show compSmulOp α A = opInv (opSmul α⁻¹ (opInv A)) from by
    rw [← opInv_compSmulOp hα A, opInv_opInv],
    srg_opInv, srg_opSmul (inv_ne_zero hα), srg_opInv, invSet_smulRealSet_inv_invSet hα]

/-- Finite SRG of `compSmulOp α A` for nonzero `α : ℝ`. -/
theorem finiteSRG_compSmulOp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {α : ℝ} (hα : α ≠ 0) (A : H → Set H) :
    finiteSRG (compSmulOp α A) = (α • ·) '' finiteSRG A := by
  rw [finiteSRG_def, srg_compSmulOp hα, OnePoint.finitePart_smulRealSet hα, finiteSRG_def]

/-- Pre-scalar multiplication `{A ∘ (α Id) | A ∈ 𝒜}` of an operator class. -/
def classCompSmul (α : ℝ) (𝒜 : Set HilbertOperator.{u}) : Set HilbertOperator.{u} :=
  (fun A : HilbertOperator.{u} ↦ ⟨A.Space, compSmulOp α A.op⟩) '' 𝒜

theorem classCompSmul_def (α : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classCompSmul α 𝒜 = (fun A : HilbertOperator.{u} ↦ ⟨A.Space, compSmulOp α A.op⟩) '' 𝒜 := rfl

@[simp, grind =] theorem mem_classCompSmul_iff {α : ℝ} {𝒜 : Set HilbertOperator.{u}}
    {T : HilbertOperator.{u}} : T ∈ classCompSmul α 𝒜 ↔
      ∃ A ∈ 𝒜, (⟨A.Space, compSmulOp α A.op⟩ : HilbertOperator.{u}) = T := Iff.rfl

theorem mem_onSpace_classCompSmul_iff {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {α : ℝ} {𝒜 : Set HilbertOperator.{u}}
    {B : H → Set H} :
    B ∈ onSpace H (classCompSmul α 𝒜) ↔ ∃ A ∈ onSpace H 𝒜, compSmulOp α A = B := by
  simp only [mem_onSpace_iff, mem_classCompSmul_iff]
  refine ⟨?_, fun ⟨A, hA, hAB⟩ ↦ ⟨HilbertOperator.of A, hA, by rw [← hAB]; rfl⟩⟩
  rintro ⟨T, hA, heq⟩; cases T with | mk S A =>
  have heq' : (⟨S, compSmulOp α A⟩ : HilbertOperator.{u}) = ⟨H, B⟩ := heq
  injection heq' with hS hN hI hB
  subst hS; cases eq_of_heq hN; cases eq_of_heq hI; exact ⟨A, hA, eq_of_heq hB⟩

@[simp] theorem classCompSmul_one (𝒜 : Set HilbertOperator.{u}) : classCompSmul 1 𝒜 = 𝒜 := by
  ext T; cases T with | mk H A =>
  change A ∈ onSpace H (classCompSmul 1 𝒜) ↔ A ∈ onSpace H 𝒜
  rw [mem_onSpace_classCompSmul_iff]; simp

/-- Composition law for pre-scalar multiplication of operator classes. -/
theorem classCompSmul_smul (α β : ℝ) (𝒜 : Set HilbertOperator.{u}) :
    classCompSmul α (classCompSmul β 𝒜) = classCompSmul (α * β) 𝒜 := by
  have hcomp : ∀ {H : Type u} [MulAction ℝ H] (C : H → Set H),
      compSmulOp α (compSmulOp β C) = compSmulOp (α * β) C := fun C ↦ by
    funext x; rw [compSmulOp_def, compSmulOp_def, compSmulOp_def, smul_smul, mul_comm β α]
  ext T; cases T with | mk H A =>
  change A ∈ onSpace H (classCompSmul α (classCompSmul β 𝒜)) ↔
    A ∈ onSpace H (classCompSmul (α * β) 𝒜)
  simp only [mem_onSpace_classCompSmul_iff]
  exact ⟨fun ⟨_, ⟨C, hC, rfl⟩, hA⟩ ↦ ⟨C, hC, (hcomp C).symm.trans hA⟩,
    fun ⟨C, hC, hA⟩ ↦ ⟨compSmulOp β C, ⟨C, hC, rfl⟩, (hcomp C).trans hA⟩⟩

/-- SRG of `classCompSmul α 𝒜` for nonzero `α : ℝ`. -/
theorem classSRG_classCompSmul {α : ℝ} (hα : α ≠ 0) (𝒜 : Set HilbertOperator.{u}) :
    classSRG (classCompSmul α 𝒜) = OnePoint.smulRealSet α (classSRG 𝒜) := by
  ext z; simp only [mem_classSRG_iff, mem_classCompSmul_iff, OnePoint.mem_smulRealSet_iff]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hz⟩; rw [srg_compSmulOp hα, OnePoint.mem_smulRealSet_iff] at hz
    obtain ⟨w, hw, rfl⟩ := hz; exact ⟨w, ⟨A, hA, hw⟩, rfl⟩
  · rintro ⟨w, ⟨A, hA, hw⟩, rfl⟩; exact ⟨⟨A.Space, compSmulOp α A.op⟩, ⟨A, hA, rfl⟩,
      by rw [srg_compSmulOp hα]; exact ⟨w, hw, rfl⟩⟩

/-- Finite SRG of `classCompSmul α 𝒜` for nonzero `α : ℝ`. -/
theorem finiteClassSRG_classCompSmul {α : ℝ} (hα : α ≠ 0) (𝒜 : Set HilbertOperator.{u}) :
    finiteClassSRG (classCompSmul α 𝒜) = (α • ·) '' finiteClassSRG 𝒜 := by
  rw [finiteClassSRG_def, classSRG_classCompSmul hα, OnePoint.finitePart_smulRealSet hα,
    finiteClassSRG_def]

/-- Nonzero pre-scalar multiplication preserves SRG-fullness. -/
theorem IsSRGFull.classCompSmul {α : ℝ} (hα : α ≠ 0) {𝒜 : Set HilbertOperator.{u}}
    (h𝒜 : IsSRGFull 𝒜) : IsSRGFull (MonotoneOperator.classCompSmul α 𝒜) := by
  refine isSRGFull_iff_forall_subset.mpr fun T hsub ↦ ?_; cases T with | mk H B =>
  change B ∈ onSpace H (MonotoneOperator.classCompSmul α 𝒜); rw [mem_onSpace_classCompSmul_iff]
  refine ⟨compSmulOp α⁻¹ B, h𝒜.mem_onSpace_iff.mpr ?_, by
    funext x; rw [compSmulOp_def, compSmulOp_def, smul_smul, inv_mul_cancel₀ hα, one_smul]⟩
  rw [srg_compSmulOp (inv_ne_zero hα)]; rintro _ ⟨z, hz, rfl⟩
  have hz' := hsub hz; rw [classSRG_classCompSmul hα, OnePoint.mem_smulRealSet_iff] at hz'
  obtain ⟨w, hw, rfl⟩ := hz'
  rwa [← OnePoint.extSmulReal_mul, inv_mul_cancel₀ hα, OnePoint.extSmulReal_one]

/-- Pre-negation duality: `𝒜` satisfies the left-arc property iff `classCompSmul (-1) 𝒜`
satisfies the right-arc property. -/
theorem hasLeftArcProperty_iff_hasRightArcProperty_classCompSmul_neg
    {𝒜 : Set HilbertOperator.{u}} :
    HasLeftArcProperty 𝒜 ↔ HasRightArcProperty (classCompSmul (-1) 𝒜) := by
  have hneg : (-1 : ℝ) ≠ 0 := by norm_num
  have hinv : classCompSmul (-1) (classCompSmul (-1) 𝒜) = 𝒜 := by
    rw [classCompSmul_smul]; norm_num
  have hfin : ∀ z : ℂ, z ∈ finiteClassSRG (classCompSmul (-1) 𝒜) ↔ -z ∈ finiteClassSRG 𝒜 :=
    fun z ↦ by rw [finiteClassSRG_classCompSmul hneg]; simp [neg_eq_iff_eq_neg]
  rw [hasLeftArcProperty_iff, hasRightArcProperty_iff]; constructor
  · rintro ⟨hfull, harc⟩; refine ⟨hfull.classCompSmul hneg, fun u hu w hw ↦ (hfin w).mpr ?_⟩
    exact harc (-u) ((hfin u).mp hu) (Complex.mem_leftArc_iff.mpr (by simpa using hw))
  · rintro ⟨hfull, harc⟩
    refine ⟨by simpa [hinv] using hfull.classCompSmul hneg, fun z hz w hw ↦ ?_⟩
    have hw' : -w ∈ finiteClassSRG (classCompSmul (-1) 𝒜) :=
      harc (-z) ((hfin (-z)).mpr (by simpa using hz)) (Complex.mem_leftArc_iff.mp hw)
    simpa using (hfin (-w)).mp hw'

/-! ### 2D Complex-Multiplication and Infinity Realizations -/

private noncomputable def complexMulLinOn {ι : Type*} (e : ι ≃ Fin 2) (z : ℂ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 fun i ↦
    if e i = 0 then z.re * x.ofLp (e.symm 0) - z.im * x.ofLp (e.symm 1)
    else z.im * x.ofLp (e.symm 0) + z.re * x.ofLp (e.symm 1)
  map_add' x y := by
    apply (WithLp.ofLp_injective 2); funext i
    simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    apply (WithLp.ofLp_injective 2); funext i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

private noncomputable def complexMulOpOn {ι : Type*} (e : ι ≃ Fin 2) (z : ℂ) :
    EuclideanSpace ℝ ι → Set (EuclideanSpace ℝ ι) := ofFun (complexMulLinOn e z)

private lemma norm_sq_e2On {ι : Type*} [Fintype ι] (e : ι ≃ Fin 2) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ^ 2 = x.ofLp (e.symm 0) ^ 2 + x.ofLp (e.symm 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]; ring

private lemma inner_e2On {ι : Type*} [Fintype ι] (e : ι ≃ Fin 2) (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = x.ofLp (e.symm 0) * y.ofLp (e.symm 0) + x.ofLp (e.symm 1) * y.ofLp (e.symm 1) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]; ring

private lemma opAdd_complexMulOpOn {ι : Type*} (e : ι ≃ Fin 2) (z w : ℂ) :
    opAdd (complexMulOpOn e z) (complexMulOpOn e w) = complexMulOpOn e (z + w) := by
  dsimp only [complexMulOpOn]; rw [opAdd_ofFun]; congr 1; funext x; apply (WithLp.ofLp_injective 2)
  funext i; simp only [complexMulLinOn, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_add,
    Pi.add_apply, Complex.add_re, Complex.add_im]; split_ifs <;> ring

private lemma opComp_complexMulOpOn {ι : Type*} (e : ι ≃ Fin 2) (z w : ℂ) :
    opComp (complexMulOpOn e z) (complexMulOpOn e w) = complexMulOpOn e (z * w) := by
  dsimp only [complexMulOpOn]; rw [opComp_ofFun]; congr 1; funext x; apply (WithLp.ofLp_injective 2)
  funext i; simp only [Function.comp_apply, complexMulLinOn, LinearMap.coe_mk, AddHom.coe_mk,
    e.apply_symm_apply, Complex.mul_re, Complex.mul_im]
  by_cases hi : e i = 0 <;> simp [hi] <;> ring

private lemma srg_complexMulOpOn {ι : Type*} [Fintype ι] (e : ι ≃ Fin 2) (z : ℂ) :
    srg (complexMulOpOn e z) = {(z : OnePoint ℂ), ((starRingEnd ℂ z : ℂ) : OnePoint ℂ)} := by
  let e0 : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ if e i = 0 then 1 else 0
  have he0_norm : ‖e0‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_e2On e]; simp [e0])
  have he0_ne : e0 ≠ 0 := fun h ↦ by simp [h] at he0_norm
  have hnorm_lin : ∀ u, ‖complexMulLinOn e z u‖ = ‖z‖ * ‖u‖ := fun u ↦
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp (by
      rw [mul_pow, norm_sq_e2On e, norm_sq_e2On e, norm_sq_complex_eq]
      simp only [complexMulLinOn, LinearMap.coe_mk, AddHom.coe_mk, e.apply_symm_apply]
      norm_num; ring)
  have hinner_lin : ∀ u, ⟪complexMulLinOn e z u, u⟫_ℝ = z.re * ‖u‖ ^ 2 := fun u ↦ by
    rw [inner_e2On e, norm_sq_e2On e]
    simp only [complexMulLinOn, LinearMap.coe_mk, AddHom.coe_mk, e.apply_symm_apply]; norm_num; ring
  have hpair : ∀ {u : EuclideanSpace ℝ ι} (hu : u ≠ 0) (sgn : Bool),
      srgPoint (complexMulLinOn e z u) 0 u 0 sgn = z ∨
        srgPoint (complexMulLinOn e z u) 0 u 0 sgn = conj z := fun hu sgn ↦
    eq_or_eq_conj_of_re_eq_of_norm_sq_eq
      (by rw [srgPoint_re _ _ hu sgn, sub_zero, sub_zero, hinner_lin,
        mul_div_cancel_right₀ _ (sq_pos_of_pos (norm_pos_iff.mpr hu)).ne'])
      (by rw [norm_srgPoint, sub_zero, sub_zero, hnorm_lin,
        mul_div_cancel_right₀ _ (norm_pos_iff.mpr hu).ne'])
  ext w; induction w using OnePoint.rec with
  | infty =>
    simp only [infty_mem_srg_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
      OnePoint.infty_ne_coe, or_self, iff_false, not_not]; exact isAtMostSingleValued_ofFun _
  | coe q =>
    simp only [coe_mem_srg_iff, Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe]
    constructor
    · rintro ⟨x, y, u, v, sgn, hu, hv, hxy, rfl⟩
      rw [complexMulOpOn, mem_ofFun_iff] at hu hv; subst hu; subst hv
      rw [show srgPoint (complexMulLinOn e z x) (complexMulLinOn e z y) x y sgn =
        srgPoint (complexMulLinOn e z (x - y)) 0 (x - y) 0 sgn by simp [srgPoint_def, map_sub]]
      exact hpair (sub_ne_zero.mpr hxy) sgn
    · have hp_false : srgPoint (complexMulLinOn e z e0) 0 e0 0 false =
          conj (srgPoint (complexMulLinOn e z e0) 0 e0 0 true) := (conj_srgPoint _ _ _ _ true).symm
      have hp_pair := hpair he0_ne true; intro hq
      obtain ⟨sgn, hsgn⟩ : ∃ sgn : Bool, q = srgPoint (complexMulLinOn e z e0) 0 e0 0 sgn := by
        rcases hp_pair with hpz | hpz <;> rcases hq with rfl | rfl
        · exact ⟨true, hpz.symm⟩
        · exact ⟨false, by rw [hp_false, hpz]⟩
        · exact ⟨false, by rw [hp_false, hpz, Complex.conj_conj]⟩
        · exact ⟨true, hpz.symm⟩
      exact ⟨e0, 0, complexMulLinOn e z e0, 0, sgn, rfl,
        by simp [complexMulOpOn, mem_ofFun_iff], he0_ne, hsgn⟩

/-- Complex multiplication operator `ζ ↦ z * ζ` on `EuclideanSpace ℝ (Fin 2)` identified with
`ℂ`. -/
noncomputable def complexMulOp (z : ℂ) :
    EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  ofFun fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
    else z.im * x.ofLp 0 + z.re * x.ofLp 1

theorem complexMulOp_def (z : ℂ) : complexMulOp z = ofFun fun x : EuclideanSpace ℝ (Fin 2) ↦
    WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then z.re * x.ofLp 0 - z.im * x.ofLp 1
      else z.im * x.ofLp 0 + z.re * x.ofLp 1 := rfl

@[simp, grind =] theorem mem_complexMulOp_iff {z : ℂ} {x w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ complexMulOp z x ↔ w = WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then
      z.re * x.ofLp 0 - z.im * x.ofLp 1 else z.im * x.ofLp 0 + z.re * x.ofLp 1) := Iff.rfl

private lemma complexMulOp_eq_on (z : ℂ) :
    complexMulOp z = complexMulOpOn (Equiv.refl (Fin 2)) z := rfl

/-- Origin-supported universal operator `0 ↦ Set.univ`, `x ≠ 0 ↦ ∅` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def inftyOriginOp : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun x ↦ by classical exact if x = 0 then Set.univ else ∅

theorem inftyOriginOp_def : inftyOriginOp = fun x : EuclideanSpace ℝ (Fin 2) ↦
    by classical exact if x = 0 then Set.univ else ∅ := rfl

@[simp, grind =] theorem mem_inftyOriginOp_iff {x w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ inftyOriginOp x ↔ x = 0 := by
  classical change w ∈ (if x = 0 then Set.univ else ∅) ↔ x = 0; split_ifs <;> simp_all

/-- Exact SRG of `complexMulOp z` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem srg_complexMulOp (z : ℂ) :
    srg (complexMulOp z) = {(z : OnePoint ℂ), ((starRingEnd ℂ z : ℂ) : OnePoint ℂ)} :=
  complexMulOp_eq_on z ▸ srg_complexMulOpOn (Equiv.refl (Fin 2)) z

/-- Finite SRG of `complexMulOp z` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem finiteSRG_complexMulOp (z : ℂ) : finiteSRG (complexMulOp z) = {z, starRingEnd ℂ z} := by
  ext w; simp [finiteSRG_def, srg_complexMulOp]

/-- Exact SRG of `inftyOriginOp` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem srg_inftyOriginOp : srg inftyOriginOp = {OnePoint.infty} := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have hnot_sv : ¬ IsAtMostSingleValued inftyOriginOp := by
    rw [isAtMostSingleValued_iff]; push Not; exact ⟨0, v, by simp, 0, by simp, hv⟩
  ext z; induction z using OnePoint.rec with
  | infty => rw [infty_mem_srg_iff, Set.mem_singleton_iff]; exact iff_of_true hnot_sv rfl
  | coe w =>
    simp only [coe_mem_srg_iff, Set.mem_singleton_iff, OnePoint.coe_ne_infty, iff_false]
    rintro ⟨x, y, _, _, _, hu, hv', hxy, _⟩
    rw [mem_inftyOriginOp_iff] at hu hv'; exact hxy (hu.trans hv'.symm)

/-- Pointwise addition of `complexMulOp z` and `complexMulOp w` equals `complexMulOp (z + w)`. -/
theorem opAdd_complexMulOp (z w : ℂ) :
    opAdd (complexMulOp z) (complexMulOp w) = complexMulOp (z + w) :=
  opAdd_complexMulOpOn (Equiv.refl (Fin 2)) z w

/-- Relational composition of `complexMulOp z` and `complexMulOp w` equals `complexMulOp (z * w)`.
-/
theorem opComp_complexMulOp (z w : ℂ) :
    opComp (complexMulOp z) (complexMulOp w) = complexMulOp (z * w) :=
  opComp_complexMulOpOn (Equiv.refl (Fin 2)) z w

/-- Universe-polymorphic complex multiplication operator on `EuclideanSpace ℝ (ULift.{u} (Fin 2))`.
-/
noncomputable def complexMulOpULift (z : ℂ) :
    EuclideanSpace ℝ (ULift.{u} (Fin 2)) → Set (EuclideanSpace ℝ (ULift.{u} (Fin 2))) :=
  ofFun fun x ↦ WithLp.toLp 2 fun i ↦
    if i.down = 0 then z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1)
    else z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1)

theorem complexMulOpULift_def (z : ℂ) :
    complexMulOpULift.{u} z =
      ofFun fun x : EuclideanSpace ℝ (ULift.{u} (Fin 2)) ↦ WithLp.toLp 2 fun i ↦
        if i.down = 0 then z.re * x.ofLp (ULift.up 0) - z.im * x.ofLp (ULift.up 1)
        else z.im * x.ofLp (ULift.up 0) + z.re * x.ofLp (ULift.up 1) := rfl

private lemma complexMulOpULift_eq_on (z : ℂ) :
    complexMulOpULift.{u} z = complexMulOpOn Equiv.ulift z := rfl

/-- Exact SRG of `complexMulOpULift z`. -/
theorem srg_complexMulOpULift (z : ℂ) :
    srg (complexMulOpULift.{u} z) =
      {(z : OnePoint ℂ), ((starRingEnd ℂ z : ℂ) : OnePoint ℂ)} :=
  complexMulOpULift_eq_on z ▸ srg_complexMulOpOn Equiv.ulift z

/-- Pointwise sum of `complexMulOpULift z` and `complexMulOpULift w`. -/
theorem opAdd_complexMulOpULift (z w : ℂ) :
    opAdd (complexMulOpULift.{u} z) (complexMulOpULift.{u} w) = complexMulOpULift.{u} (z + w) :=
  opAdd_complexMulOpOn Equiv.ulift z w

/-- Relational composition of `complexMulOpULift z` and `complexMulOpULift w`. -/
theorem opComp_complexMulOpULift (z w : ℂ) :
    opComp (complexMulOpULift.{u} z) (complexMulOpULift.{u} w) = complexMulOpULift.{u} (z * w) :=
  opComp_complexMulOpOn Equiv.ulift z w

/-- Norm-square scaling of differences under `complexMulOpULift z`. -/
theorem norm_sub_sq_of_mem_complexMulOpULift {z : ℂ}
    {x y u v : EuclideanSpace ℝ (ULift.{u} (Fin 2))}
    (hu : u ∈ complexMulOpULift.{u} z x) (hv : v ∈ complexMulOpULift.{u} z y) :
    ‖u - v‖ ^ 2 = ‖z‖ ^ 2 * ‖x - y‖ ^ 2 := by
  rw [complexMulOpULift_eq_on] at hu hv; dsimp only [complexMulOpOn] at hu hv
  rw [mem_ofFun_iff] at hu hv; subst hu; subst hv; rw [← map_sub]
  rw [norm_sq_e2On Equiv.ulift, norm_sq_e2On Equiv.ulift, norm_sq_complex_eq]
  simp only [complexMulLinOn, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
  norm_num; ring

/-- Real inner product of output and input differences under `complexMulOpULift z`. -/
theorem inner_sub_of_mem_complexMulOpULift {z : ℂ}
    {x y u v : EuclideanSpace ℝ (ULift.{u} (Fin 2))}
    (hu : u ∈ complexMulOpULift.{u} z x) (hv : v ∈ complexMulOpULift.{u} z y) :
    ⟪u - v, x - y⟫_ℝ = z.re * ‖x - y‖ ^ 2 := by
  rw [complexMulOpULift_eq_on] at hu hv; dsimp only [complexMulOpOn] at hu hv
  rw [mem_ofFun_iff] at hu hv; subst hu; subst hv; rw [← map_sub]
  rw [inner_e2On Equiv.ulift, norm_sq_e2On Equiv.ulift]
  simp only [complexMulLinOn, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply]
  norm_num; ring

/-- Membership of `complexMulOpULift z` in an SRG-full class with finite SRG. -/
theorem IsSRGFull.complexMulOpULift_mem {𝒜 : Set HilbertOperator.{u}} (h𝒜 : IsSRGFull 𝒜)
    (hinf : OnePoint.infty ∉ classSRG 𝒜) {z : ℂ} (hz : z ∈ finiteClassSRG 𝒜) :
    HilbertOperator.of (complexMulOpULift.{u} z) ∈ 𝒜 := by
  refine (h𝒜 _).mpr ?_
  rw [srg_hilbertOperator_of, srg_complexMulOpULift,
    classSRG_eq_image_finiteClassSRG_of_infty_notMem hinf]
  rintro _ (rfl | rfl)
  · exact ⟨z, hz, rfl⟩
  · exact ⟨conj z, conj_mem_finiteClassSRG_iff.mpr hz, rfl⟩

/-! ### Nonnegative-Homogeneous Representation Theorem -/

/-- A function `h : ℝ → ℝ → ℝ → ℝ` is *nonnegative-homogeneous* if
`h (θ * a) (θ * b) (θ * c) = θ * h a b c` for all `0 ≤ θ` and `a, b, c : ℝ`. -/
def IsNonnegHomogeneous3 (h : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ⦃θ : ℝ⦄, 0 ≤ θ → ∀ a b c : ℝ, h (θ * a) (θ * b) (θ * c) = θ * h a b c

theorem isNonnegHomogeneous3_def (h : ℝ → ℝ → ℝ → ℝ) : IsNonnegHomogeneous3 h =
    ∀ ⦃θ : ℝ⦄, 0 ≤ θ → ∀ a b c : ℝ, h (θ * a) (θ * b) (θ * c) = θ * h a b c := rfl

@[grind =] theorem isNonnegHomogeneous3_iff {h : ℝ → ℝ → ℝ → ℝ} : IsNonnegHomogeneous3 h ↔
    ∀ ⦃θ : ℝ⦄, 0 ≤ θ → ∀ a b c : ℝ, h (θ * a) (θ * b) (θ * c) = θ * h a b c := Iff.rfl

/-- Every nonnegative-homogeneous 3-variable function vanishes at `(0, 0, 0)`. -/
theorem IsNonnegHomogeneous3.apply_zero_zero_zero {h : ℝ → ℝ → ℝ → ℝ}
    (hh : IsNonnegHomogeneous3 h) : h 0 0 0 = 0 := by simpa using hh le_rfl 0 0 0

/-- Pointwise maximum preserves nonnegative homogeneity. -/
theorem IsNonnegHomogeneous3.max {h g : ℝ → ℝ → ℝ → ℝ}
    (hh : IsNonnegHomogeneous3 h) (hg : IsNonnegHomogeneous3 g) :
    IsNonnegHomogeneous3 (fun a b c ↦ max (h a b c) (g a b c)) := fun θ hθ a b c ↦ by
  dsimp only; rw [hh hθ, hg hθ, mul_max_of_nonneg _ _ hθ]

/-- `RepresentsClass h 𝒜` asserts that `A ∈ 𝒜` iff
`h (‖u - v‖ ^ 2) (‖x - y‖ ^ 2) ⟪u - v, x - y⟫_ℝ ≤ 0` on all pairs in `graph A.op`. -/
def RepresentsClass (h : ℝ → ℝ → ℝ → ℝ) (𝒜 : Set HilbertOperator.{u}) : Prop :=
  ∀ A : HilbertOperator.{u}, A ∈ 𝒜 ↔ ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x → v ∈ A.op y →
    h (‖u - v‖ ^ 2) (‖x - y‖ ^ 2) ⟪u - v, x - y⟫_ℝ ≤ 0

theorem representsClass_def (h : ℝ → ℝ → ℝ → ℝ) (𝒜 : Set HilbertOperator.{u}) :
    RepresentsClass h 𝒜 = (∀ A : HilbertOperator.{u}, A ∈ 𝒜 ↔
      ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x → v ∈ A.op y →
        h (‖u - v‖ ^ 2) (‖x - y‖ ^ 2) ⟪u - v, x - y⟫_ℝ ≤ 0) := rfl

@[grind =] theorem representsClass_iff {h : ℝ → ℝ → ℝ → ℝ} {𝒜 : Set HilbertOperator.{u}} :
    RepresentsClass h 𝒜 ↔ (∀ A : HilbertOperator.{u}, A ∈ 𝒜 ↔
      ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x → v ∈ A.op y →
        h (‖u - v‖ ^ 2) (‖x - y‖ ^ 2) ⟪u - v, x - y⟫_ℝ ≤ 0) := Iff.rfl

theorem RepresentsClass.mem_iff {h : ℝ → ℝ → ℝ → ℝ} {𝒜 : Set HilbertOperator.{u}}
    (hrep : RepresentsClass h 𝒜) (A : HilbertOperator.{u}) : A ∈ 𝒜 ↔
      ∀ ⦃x y u v : A.Space⦄, u ∈ A.op x → v ∈ A.op y →
        h (‖u - v‖ ^ 2) (‖x - y‖ ^ 2) ⟪u - v, x - y⟫_ℝ ≤ 0 := hrep A

/-- **Nonnegative-homogeneous representation theorem**: any operator class represented by a
nonnegative-homogeneous function `h : ℝ → ℝ → ℝ → ℝ` is SRG-full. -/
theorem isSRGFull_of_representsClass {h : ℝ → ℝ → ℝ → ℝ} {𝒜 : Set HilbertOperator.{u}}
    (hh : IsNonnegHomogeneous3 h) (hrep : RepresentsClass h 𝒜) : IsSRGFull 𝒜 := by
  refine isSRGFull_iff_forall_subset.mpr fun A hsub ↦ (hrep A).mpr fun x y u v hu hv ↦ ?_
  rcases eq_or_ne x y with rfl | hxy
  · rcases eq_or_ne u v with rfl | huv
    · simpa using hh.apply_zero_zero_zero.le
    · have hnot_sv : ¬ IsAtMostSingleValued A.op := by
        rw [isAtMostSingleValued_iff]; push Not; exact ⟨x, u, hu, v, hv, huv⟩
      obtain ⟨B, hB, hBinf⟩ := mem_classSRG_iff.mp (hsub (infty_mem_srg_iff.mpr hnot_sv))
      rw [infty_mem_srg_iff, isAtMostSingleValued_iff] at hBinf; push Not at hBinf
      obtain ⟨x₀, u₀, hu₀, v₀, hv₀, huv₀⟩ := hBinf; have hB_ineq := (hrep B).mp hB hu₀ hv₀
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        inner_zero_right] at hB_ineq
      have hd₀ : 0 < ‖u₀ - v₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr huv₀)
      let θ : ℝ := ‖u - v‖ ^ 2 / ‖u₀ - v₀‖ ^ 2; have hθ : 0 ≤ θ := by positivity
      have hheq := hh hθ (‖u₀ - v₀‖ ^ 2) 0 0; rw [div_mul_cancel₀ _ hd₀.ne', mul_zero] at hheq
      simpa [hheq] using mul_nonpos_of_nonneg_of_nonpos hθ hB_ineq
  · obtain ⟨B, hB, hzB⟩ := mem_classSRG_iff.mp
      (hsub (coe_mem_srg_iff.mpr ⟨x, y, u, v, true, hu, hv, hxy, rfl⟩))
    obtain ⟨x₀, y₀, u₀, v₀, sgn, hu₀, hv₀, hxy₀, heq⟩ := coe_mem_srg_iff.mp hzB
    have hdx : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    have hdx₀ : 0 < ‖x₀ - y₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy₀)
    let θ : ℝ := ‖x - y‖ ^ 2 / ‖x₀ - y₀‖ ^ 2; have hθ : 0 ≤ θ := by positivity
    have hnorm_eq : ‖u - v‖ ^ 2 = θ * ‖u₀ - v₀‖ ^ 2 := by
      have hn := congrArg (fun q : ℂ ↦ ‖q‖ ^ 2) heq
      rw [norm_srgPoint, norm_srgPoint, div_pow, div_pow, div_eq_div_iff hdx.ne' hdx₀.ne'] at hn
      dsimp only [θ]; rw [div_mul_eq_mul_div, eq_div_iff hdx₀.ne']; linarith
    have hdx_eq : ‖x - y‖ ^ 2 = θ * ‖x₀ - y₀‖ ^ 2 := (div_mul_cancel₀ _ hdx₀.ne').symm
    have hinner_eq : ⟪u - v, x - y⟫_ℝ = θ * ⟪u₀ - v₀, x₀ - y₀⟫_ℝ := by
      have hre := congrArg Complex.re heq
      rw [srgPoint_re u v hxy true, srgPoint_re u₀ v₀ hxy₀ sgn,
        div_eq_div_iff hdx.ne' hdx₀.ne'] at hre
      dsimp only [θ]; rw [div_mul_eq_mul_div, eq_div_iff hdx₀.ne']; linarith
    rw [hnorm_eq, hdx_eq, hinner_eq, hh hθ]
    exact mul_nonpos_of_nonneg_of_nonpos hθ ((hrep B).mp hB hu₀ hv₀)

/-- `monotoneClass` is represented by `fun _ _ c ↦ -c`. -/
theorem representsClass_monotoneClass : RepresentsClass (fun _ _ c ↦ -c) monotoneClass.{u} :=
  fun A ↦ by
  rw [mem_monotoneClass_iff, isSetMonotone_iff]
  exact ⟨fun h x y u v hu hv ↦ by rw [real_inner_comm]; exact neg_nonpos.mpr (h hu hv),
    fun h x y u v hu hv ↦ by rw [real_inner_comm]; exact neg_nonpos.mp (h hu hv)⟩

/-- `stronglyMonotoneClass μ` is represented by `fun _ b c ↦ μ * b - c`. -/
theorem representsClass_stronglyMonotoneClass (μ : ℝ) :
    RepresentsClass (fun _ b c ↦ μ * b - c) (stronglyMonotoneClass.{u} μ) := fun A ↦ by
  rw [mem_stronglyMonotoneClass_iff, isSetStronglyMonotone_iff]
  exact ⟨fun h x y u v hu hv ↦ by rw [sub_nonpos, real_inner_comm]; exact h hu hv,
    fun h x y u v hu hv ↦ by rw [real_inner_comm, ← sub_nonpos]; exact h hu hv⟩

/-- `cocoerciveClass β` is represented by `fun a _ c ↦ β * a - c`. -/
theorem representsClass_cocoerciveClass (β : ℝ) :
    RepresentsClass (fun a _ c ↦ β * a - c) (cocoerciveClass.{u} β) := fun A ↦ by
  rw [mem_cocoerciveClass_iff, isSetCocoercive_iff]
  exact ⟨fun h x y u v hu hv ↦ by rw [sub_nonpos, real_inner_comm]; exact h hu hv,
    fun h x y u v hu hv ↦ by rw [real_inner_comm, ← sub_nonpos]; exact h hu hv⟩

/-- `lipschitzClass L` (`0 ≤ L`) is represented by `fun a b _ ↦ a - L ^ 2 * b`. -/
theorem representsClass_lipschitzClass {L : ℝ} (hL : 0 ≤ L) :
    RepresentsClass (fun a b _ ↦ a - L ^ 2 * b) (lipschitzClass.{u} L) := fun A ↦ by
  rw [mem_lipschitzClass_iff, isSetLipschitz_iff]; have hsq : ∀ x y u v : A.Space,
      ‖u - v‖ ^ 2 - L ^ 2 * ‖x - y‖ ^ 2 ≤ 0 ↔ ‖u - v‖ ≤ L * ‖x - y‖ := fun x y u v ↦ by
    rw [sub_nonpos, ← mul_pow, sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))]
  exact ⟨fun h x y u v hu hv ↦ (hsq x y u v).mpr (h hu hv),
    fun h x y u v hu hv ↦ (hsq x y u v).mp (h hu hv)⟩

/-- `averagedClass θ` (`θ ∈ (0, 1)`) is represented by
`fun a b c ↦ a + (1 - 2 * θ) * b - 2 * (1 - θ) * c`. -/
theorem representsClass_averagedClass {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 1) :
    RepresentsClass (fun a b c ↦ a + (1 - 2 * θ) * b - 2 * (1 - θ) * c)
      (averagedClass.{u} θ) := fun A ↦ by
  rw [mem_averagedClass_iff, isSetAveraged_iff_norm_sub_le]; have hineq : ∀ x y u v : A.Space,
      ‖u - v‖ ^ 2 + (1 - θ) / θ * ‖(x - u) - (y - v)‖ ^ 2 ≤ ‖x - y‖ ^ 2 ↔
        ‖u - v‖ ^ 2 + (1 - 2 * θ) * ‖x - y‖ ^ 2 - 2 * (1 - θ) * ⟪u - v, x - y⟫_ℝ ≤ 0 := by
    intro x y u v
    have hnorm : ‖(x - u) - (y - v)‖ ^ 2 = ‖x - y‖ ^ 2 - 2 * ⟪u - v, x - y⟫_ℝ + ‖u - v‖ ^ 2 := by
      rw [show (x - u) - (y - v) = (x - y) - (u - v) by abel, norm_sub_sq_real, real_inner_comm]
    have hmul : θ * (‖u - v‖ ^ 2 + (1 - θ) / θ * ‖(x - u) - (y - v)‖ ^ 2 - ‖x - y‖ ^ 2) =
        ‖u - v‖ ^ 2 + (1 - 2 * θ) * ‖x - y‖ ^ 2 - 2 * (1 - θ) * ⟪u - v, x - y⟫_ℝ := by
      rw [hnorm]; field_simp [hθ.1.ne']; ring
    rw [← sub_nonpos, ← hmul]
    exact ⟨fun h ↦ mul_nonpos_of_nonneg_of_nonpos hθ.1.le h,
      fun h ↦ nonpos_of_mul_nonpos_right h hθ.1⟩
  refine ⟨fun ⟨_, h⟩ x y u v hu hv ↦ (hineq x y u v).mp (h hu hv),
    fun h ↦ ⟨hθ, fun x y u v hu hv ↦ (hineq x y u v).mpr (h hu hv)⟩⟩

/-- Intersection of represented classes is represented by the pointwise maximum of their
representing functions. -/
theorem RepresentsClass.inter_max {h g : ℝ → ℝ → ℝ → ℝ} {𝒜 ℬ : Set HilbertOperator.{u}}
    (h𝒜 : RepresentsClass h 𝒜) (hℬ : RepresentsClass g ℬ) :
    RepresentsClass (fun a b c ↦ max (h a b c) (g a b c)) (𝒜 ∩ ℬ) := fun A ↦ by
  rw [Set.mem_inter_iff, h𝒜 A, hℬ A]
  exact ⟨fun ⟨ha, hb⟩ x y u v hu hv ↦ max_le (ha hu hv) (hb hu hv),
    fun hab ↦ ⟨fun x y u v hu hv ↦ (le_max_left _ _).trans (hab hu hv),
      fun x y u v hu hv ↦ (le_max_right _ _).trans (hab hu hv)⟩⟩

private abbrev E2 := EuclideanSpace ℝ (ULift.{u} (Fin 2))

private noncomputable def diagOneNegOneFun (x : E2.{u}) : E2.{u} :=
  WithLp.toLp 2 fun i : ULift.{u} (Fin 2) ↦
    if i.down = 0 then x.ofLp (ULift.up 0) else -x.ofLp (ULift.up 1)

private noncomputable def diagOneNegOneOp : E2.{u} → Set E2.{u} := ofFun diagOneNegOneFun

private lemma diagOneNegOneOp_notMem_union :
    HilbertOperator.of diagOneNegOneOp.{u} ∉
      monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u} := by
  let e₀ : E2.{u} := WithLp.toLp 2 fun i : ULift.{u} (Fin 2) ↦ if i.down = 0 then 1 else 0
  let e₁ : E2.{u} := WithLp.toLp 2 fun i : ULift.{u} (Fin 2) ↦ if i.down = 0 then 0 else 1
  have he0 : ⟪e₀ - 0, diagOneNegOneFun.{u} e₀ - diagOneNegOneFun.{u} 0⟫_ℝ = 1 := by
    rw [sub_zero, inner_e2On Equiv.ulift]; simp [e₀, diagOneNegOneFun]
  have he1 : ⟪e₁ - 0, diagOneNegOneFun.{u} e₁ - diagOneNegOneFun.{u} 0⟫_ℝ = -1 := by
    rw [sub_zero, inner_e2On Equiv.ulift]; simp [e₁, diagOneNegOneFun]
  rintro (hm | hneg)
  · rw [mem_monotoneClass_iff] at hm; change IsSetMonotone diagOneNegOneOp.{u} at hm
    rw [isSetMonotone_iff] at hm
    have h := hm (x := e₁) (y := 0) (u := diagOneNegOneFun.{u} e₁) (v := diagOneNegOneFun.{u} 0)
      (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl); rw [he1] at h; norm_num at h
  · change diagOneNegOneOp.{u} ∈ onSpace E2.{u} (classSmul (-1) monotoneClass.{u}) at hneg
    rw [mem_onSpace_classSmul_iff] at hneg; obtain ⟨A, hA, hAe⟩ := hneg
    rw [mem_onSpace_iff, mem_monotoneClass_iff] at hA
    change IsSetMonotone A at hA; rw [isSetMonotone_iff] at hA
    have hmem : ∀ x : E2.{u}, -(diagOneNegOneFun.{u} x) ∈ A x := fun x ↦ by
      have hx : diagOneNegOneFun.{u} x ∈ opSmul (-1 : ℝ) A x := by
        rw [hAe]; exact mem_ofFun_iff.mpr rfl
      obtain ⟨w, hw, hwx⟩ := mem_opSmul_iff.mp hx; simpa [← hwx] using hw
    have hineq := hA (hmem e₀) (hmem 0)
    rw [show -diagOneNegOneFun.{u} e₀ - -diagOneNegOneFun.{u} 0 =
      -(diagOneNegOneFun.{u} e₀ - diagOneNegOneFun.{u} 0) by abel, inner_neg_right, he0] at hineq
    norm_num at hineq

/-- Sharpness witness: the union `monotoneClass ∪ classSmul (-1) monotoneClass` is NOT SRG-full
(even though its SRG is all of `OnePoint ℂ`). -/
theorem not_isSRGFull_monotoneClass_union_neg :
    ¬ IsSRGFull (monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u}) := by
  intro hfull
  have huniv : classSRG (monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u}) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun z ↦ mem_classSRG_iff.mpr ?_
    induction z using OnePoint.rec with
    | infty =>
      obtain ⟨A, hA, hz⟩ := mem_classSRG_iff.mp
        (show OnePoint.infty ∈ classSRG monotoneClass.{u} by rw [classSRG_monotoneClass]; simp)
      exact ⟨A, Or.inl hA, hz⟩
    | coe w =>
      rcases le_total 0 w.re with hw | hw
      · obtain ⟨A, hA, hz⟩ := mem_classSRG_iff.mp
          (show (w : OnePoint ℂ) ∈ classSRG monotoneClass.{u}
          by rw [classSRG_monotoneClass]; exact Or.inl ⟨w, hw, rfl⟩)
        exact ⟨A, Or.inl hA, hz⟩
      · have hnw : ((-w : ℂ) : OnePoint ℂ) ∈ classSRG monotoneClass.{u} := by
          rw [classSRG_monotoneClass]; exact Or.inl ⟨-w, by simpa using hw, rfl⟩
        have hw' : (w : OnePoint ℂ) ∈ classSRG (classSmul (-1) monotoneClass.{u}) := by
          rw [classSRG_classSmul (by norm_num), OnePoint.mem_smulRealSet_iff]
          exact ⟨((-w : ℂ) : OnePoint ℂ), hnw, by simp [OnePoint.extSmulReal_coe]⟩
        obtain ⟨A, hA, hz⟩ := mem_classSRG_iff.mp hw'; exact ⟨A, Or.inr hA, hz⟩
  exact diagOneNegOneOp_notMem_union ((hfull _).mpr (by rw [huniv]; exact Set.subset_univ _))

/-- Sharpness witness: `fun _ _ c ↦ min (-c) c` does NOT represent
`monotoneClass ∪ classSmul (-1) monotoneClass`. -/
theorem not_representsClass_min_monotoneClass_union_neg :
    ¬ RepresentsClass (fun _ _ c ↦ min (-c) c)
      (monotoneClass.{u} ∪ classSmul (-1) monotoneClass.{u}) := fun hrep ↦
  diagOneNegOneOp_notMem_union <| (hrep (HilbertOperator.of diagOneNegOneOp.{u})).mpr
    fun x y u v _ _ ↦ by
      rcases le_total 0 ⟪u - v, x - y⟫_ℝ with h | h
      · exact min_le_of_left_le (neg_nonpos.mpr h)
      · exact min_le_of_right_le h


end MonotoneOperator
