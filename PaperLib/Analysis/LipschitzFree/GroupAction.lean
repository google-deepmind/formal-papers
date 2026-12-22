module

public import PaperLib.Analysis.LipschitzFree.Basic
public import PaperLib.Topology.MetricSpace.BoundedLipschitz

/-!
# Isometric Group Actions on Lipschitz-Free and Pointed Lipschitz Spaces

This module develops isometric group actions and contragredient dual representations for pointed
Lipschitz spaces `LipZeroMap M o X` ($\mathrm{Lip}_0(M, X)$) and Lipschitz-free spaces
`LipschitzFree M o` ($\mathcal{F}(M)$).

Given any group `G` acting by real-linear isometries on a real seminormed space `E`, we define the
contragredient linear isometric action `StrongDual.contragredientAct g : StrongDual ℝ E ≃ₗᵢ[ℝ]
StrongDual ℝ E` sending `x'` to `v ↦ x' (g⁻¹ • v)` (avoiding a global `SMul G (StrongDual ℝ E)`
instance, which would collide with codomain scalar multiplication on `E →L[ℝ] ℝ`), together with
`G`-invariant (`StrongDual.IsContragredientInvariant`) and `δ`-almost-invariant
(`StrongDual.IsContragredientAlmostInvariant`) dual functionals.

For pointed metric and pseudometric spaces, we prove that the non-basepoint Dirac masses
`{dirac o x : x ≠ o}` are linearly independent over `ℝ` on any separated metric space, construct
the canonical isometric group actions of `G` on `LipschitzFree M o` (`g • dirac o x =
dirac o (g • x) - dirac o (g • o)`) and on `LipZeroMap M o X` (`(g • f) x = f (g⁻¹ • x) -
f (g⁻¹ • o)`) for any group acting by isometries on `M` (not necessarily fixing `o`), establish
`G`-equivariance of the canonical duality `LipschitzFree.dualEquiv :
StrongDual ℝ (LipschitzFree M o) ≃ₗᵢ[ℝ] LipZeroMap M o ℝ`, and exhibit concrete translation
invariance and sharp `2`-almost-invariance witnesses on `ℝ`.

## Main declarations

* `StrongDual.contragredientAct`, `StrongDual.IsContragredientInvariant`,
  `StrongDual.IsContragredientAlmostInvariant`,
  `StrongDual.IsContragredientAlmostInvariant.nonneg`,
  `StrongDual.isContragredientAlmostInvariant_zero_iff`,
  `StrongDual.isContragredientAlmostInvariant_two_mul_norm`: contragredient linear isometric dual
  action, invariance, and `δ`-almost-invariance on `StrongDual ℝ E`.
* `LipschitzFree.linearIndependent_dirac_ne`: linear independence over `ℝ` of
  `fun x : {x : M // x ≠ o} ↦ LipschitzFree.dirac o x.1` on any separated metric space `M`.
* `LipschitzFree.isomAct`, `LipschitzFree.eq_isomAct_of_forall_dirac`,
  `LipschitzFree.instDistribMulAction`, `LipschitzFree.instSMulCommClass`,
  `LipschitzFree.instIsIsometricSMul`, `LipschitzFree.smul_dirac`: unique action of `G` by
  surjective linear isometries on `LipschitzFree M o` satisfying
  `g • dirac o x = dirac o (g • x) - dirac o (g • o)`.
* `LipZeroMap.isomAct`, `LipZeroMap.instDistribMulAction`, `LipZeroMap.instSMulCommClass`,
  `LipZeroMap.instIsIsometricSMul`, `LipZeroMap.isomSMul_apply`: pointed cocycle action of `G` by
  surjective linear isometries on `LipZeroMap M o X`.
* `LipschitzFree.dualEquiv_contragredientAct`, `LipschitzFree.dualEquiv_symm_smul`,
  `LipschitzFree.isContragredientInvariant_dualEquiv_symm_iff`,
  `LipschitzFree.isContragredientAlmostInvariant_dualEquiv_symm_iff`: `G`-equivariance of
  `LipschitzFree.dualEquiv` and transfer of invariance and `δ`-almost-invariance.
* `LipZeroMap.absReal`, `LipZeroMap.norm_absReal`, `LipZeroMap.zpowers_addRight_smul_idReal`,
  `LipZeroMap.addRight_one_smul_absReal_ne`, `LipZeroMap.norm_addRight_one_smul_absReal_sub`,
  `LipschitzFree.isContragredientInvariant_dualEquiv_symm_idReal`,
  `LipschitzFree.not_isContragredientInvariant_dualEquiv_symm_absReal`,
  `LipschitzFree.isContragredientAlmostInvariant_dualEquiv_symm_absReal`: concrete integer
  translation witnesses on `(ℝ, 0)`.

## References

* Tomáš Raunig, *Almost-invariant elements of group actions on Lip$_0$ spaces*, arXiv:2506.06770
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Metric Set
open scoped BigOperators NNReal

/-! ### Contragredient Dual Action and Almost-Invariance -/

namespace StrongDual

section Contragredient

variable {G : Type*} [Group G]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]

/-- Contragredient (dual) linear isometry `StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E` associated with an
element `g : G` of a group acting by `ℝ`-linear isometries on `E`, sending `x'` to
`v ↦ x' (g⁻¹ • v)`. -/
@[expose] noncomputable def contragredientAct (g : G) :
    StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E where
  toFun x' := LinearMap.mkContinuous
    { toFun := fun v ↦ x' (g⁻¹ • v)
      map_add' := fun u v ↦ by rw [smul_add, map_add]
      map_smul' := fun c v ↦ by rw [smul_comm g⁻¹ c v, map_smul]; rfl }
    ‖x'‖
    (fun v ↦ (x'.le_opNorm (g⁻¹ • v)).trans_eq (congrArg (‖x'‖ * ·)
      (by simpa only [smul_zero, dist_zero_right] using dist_smul g⁻¹ v (0 : E))))
  invFun x' := LinearMap.mkContinuous
    { toFun := fun v ↦ x' (g • v)
      map_add' := fun u v ↦ by rw [smul_add, map_add]
      map_smul' := fun c v ↦ by rw [smul_comm g c v, map_smul]; rfl }
    ‖x'‖
    (fun v ↦ (x'.le_opNorm (g • v)).trans_eq (congrArg (‖x'‖ * ·)
      (by simpa only [smul_zero, dist_zero_right] using dist_smul g v (0 : E))))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv x' := by ext v; exact congr_arg x' (inv_smul_smul g v)
  right_inv x' := by ext v; exact congr_arg x' (smul_inv_smul g v)
  norm_map' x' := by
    refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg x') fun v ↦
      (x'.le_opNorm (g⁻¹ • v)).trans_eq (congrArg (‖x'‖ * ·)
        (by simpa only [smul_zero, dist_zero_right] using dist_smul g⁻¹ v (0 : E)))) ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    let y' : StrongDual ℝ E := LinearMap.mkContinuous
      { toFun := fun w ↦ x' (g⁻¹ • w)
        map_add' := fun u w ↦ by rw [smul_add, map_add]
        map_smul' := fun c w ↦ by rw [smul_comm g⁻¹ c w, map_smul]; rfl }
      ‖x'‖
      (fun w ↦ (x'.le_opNorm (g⁻¹ • w)).trans_eq (congrArg (‖x'‖ * ·)
        (by simpa only [smul_zero, dist_zero_right] using dist_smul g⁻¹ w (0 : E))))
    have hy : x' v = y' (g • v) := congr_arg x' (inv_smul_smul g v).symm
    rw [hy]
    exact (y'.le_opNorm (g • v)).trans_eq (congrArg (‖y'‖ * ·)
      (by simpa only [smul_zero, dist_zero_right] using dist_smul g v (0 : E)))

@[simp, grind =]
theorem contragredientAct_apply (g : G) (x' : StrongDual ℝ E) (v : E) :
    contragredientAct g x' v = x' (g⁻¹ • v) :=
  rfl

/-- The identity element `1 : G` acts as the identity linear isometry on `StrongDual ℝ E`. -/
@[simp]
theorem contragredientAct_one :
    (contragredientAct (1 : G) : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E) =
      LinearIsometryEquiv.refl ℝ (StrongDual ℝ E) := by
  ext x' v
  simp

/-- Group-action law for `StrongDual.contragredientAct`: `(g * h)` acts as `g` after `h`. -/
theorem contragredientAct_mul (g h : G) (x' : StrongDual ℝ E) :
    contragredientAct (g * h) x' = contragredientAct g (contragredientAct h x') := by
  ext v
  simp [mul_inv_rev, mul_smul]

/-- Bundled composition law for `StrongDual.contragredientAct`. -/
theorem contragredientAct_mul_equiv (g h : G) :
    (contragredientAct (g * h) : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E) =
      (contragredientAct h).trans (contragredientAct g) := by
  ext x' v
  simp [contragredientAct_mul]

/-- The inverse of `StrongDual.contragredientAct g` is `StrongDual.contragredientAct g⁻¹`. -/
@[simp]
theorem contragredientAct_symm (g : G) :
    (contragredientAct g : StrongDual ℝ E ≃ₗᵢ[ℝ] StrongDual ℝ E).symm =
      contragredientAct g⁻¹ := by
  ext x' v
  change x' (g • v) = x' (g⁻¹⁻¹ • v)
  rw [inv_inv]

end Contragredient

section Invariance

/-- A continuous linear functional `x' : StrongDual ℝ E` is `G`-invariant under the contragredient
action if `contragredientAct g x' = x'` for every `g : G`. -/
@[expose] def IsContragredientInvariant (G : Type*) [Group G]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]
    (x' : StrongDual ℝ E) : Prop :=
  ∀ g : G, contragredientAct g x' = x'

/-- Explicit equational unfolding of `StrongDual.IsContragredientInvariant`. -/
lemma isContragredientInvariant_def (G : Type*) [Group G]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]
    (x' : StrongDual ℝ E) :
    IsContragredientInvariant G x' = ∀ g : G, contragredientAct g x' = x' :=
  rfl

@[grind =]
lemma isContragredientInvariant_iff {G : Type*} [Group G]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]
    {x' : StrongDual ℝ E} :
    IsContragredientInvariant G x' ↔ ∀ g : G, contragredientAct g x' = x' :=
  Iff.rfl

/-- Pointwise characterization of `StrongDual.IsContragredientInvariant`: `x'` is `G`-invariant if
and only if `x' (g • v) = x' v` for all `g : G` and `v : E`. -/
theorem isContragredientInvariant_iff_forall_apply {G : Type*} [Group G]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]
    {x' : StrongDual ℝ E} :
    IsContragredientInvariant G x' ↔ ∀ (g : G) (v : E), x' (g • v) = x' v := by
  rw [isContragredientInvariant_iff]
  refine ⟨fun h g v ↦ by simpa using DFunLike.congr_fun (h g⁻¹) v, fun h g ↦ ?_⟩
  ext v
  simpa using h g⁻¹ v

/-- A continuous linear functional `x' : StrongDual ℝ E` is `δ`-almost-invariant under the
contragredient action of `G` if `‖contragredientAct g x' - x'‖ ≤ δ` for every `g : G`. -/
@[expose] def IsContragredientAlmostInvariant (G : Type*) [Group G]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]
    (δ : ℝ) (x' : StrongDual ℝ E) : Prop :=
  ∀ g : G, ‖contragredientAct g x' - x'‖ ≤ δ

/-- Explicit equational unfolding of `StrongDual.IsContragredientAlmostInvariant`. -/
lemma isContragredientAlmostInvariant_def (G : Type*) [Group G]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]
    (δ : ℝ) (x' : StrongDual ℝ E) :
    IsContragredientAlmostInvariant G δ x' = ∀ g : G, ‖contragredientAct g x' - x'‖ ≤ δ :=
  rfl

@[grind =]
lemma isContragredientAlmostInvariant_iff {G : Type*} [Group G]
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]
    {δ : ℝ} {x' : StrongDual ℝ E} :
    IsContragredientAlmostInvariant G δ x' ↔ ∀ g : G, ‖contragredientAct g x' - x'‖ ≤ δ :=
  Iff.rfl

variable {G : Type*} [Group G]
  {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E] [IsIsometricSMul G E]

/-- Any `δ`-almost-invariant dual functional forces `0 ≤ δ` by evaluating at `g = 1`. -/
theorem IsContragredientAlmostInvariant.nonneg {δ : ℝ} {x' : StrongDual ℝ E}
    (h : IsContragredientAlmostInvariant G δ x') : 0 ≤ δ := by
  simpa using h 1

/-- Monotonicity of `StrongDual.IsContragredientAlmostInvariant` in the threshold `δ`. -/
theorem IsContragredientAlmostInvariant.mono {δ δ' : ℝ} {x' : StrongDual ℝ E}
    (h : IsContragredientAlmostInvariant G δ x') (hδ : δ ≤ δ') :
    IsContragredientAlmostInvariant G δ' x' :=
  fun g ↦ (h g).trans hδ

/-- A dual functional is `0`-almost-invariant if and only if it is `G`-invariant. -/
@[simp]
theorem isContragredientAlmostInvariant_zero_iff (x' : StrongDual ℝ E) :
    IsContragredientAlmostInvariant G 0 x' ↔ IsContragredientInvariant G x' := by
  rw [isContragredientAlmostInvariant_iff, isContragredientInvariant_iff]
  refine forall_congr' fun g ↦ ⟨fun h ↦ ?_, fun h ↦ by rw [h, sub_self, norm_zero]⟩
  ext v
  have hv : ‖(contragredientAct g x' - x') v‖ ≤ 0 :=
    ((contragredientAct g x' - x').le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg v)).trans_eq (zero_mul ‖v‖))
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hv)

/-- Every `G`-invariant functional is `δ`-almost-invariant for any `0 ≤ δ`. -/
theorem IsContragredientInvariant.isContragredientAlmostInvariant {δ : ℝ} {x' : StrongDual ℝ E}
    (h : IsContragredientInvariant G x') (hδ : 0 ≤ δ) :
    IsContragredientAlmostInvariant G δ x' :=
  ((isContragredientAlmostInvariant_zero_iff x').mpr h).mono hδ

/-- Every continuous linear functional `x' : StrongDual ℝ E` is `(2 * ‖x'‖)`-almost-invariant under
any isometric linear action of `G` on `E`. -/
theorem isContragredientAlmostInvariant_two_mul_norm (x' : StrongDual ℝ E) :
    IsContragredientAlmostInvariant G (2 * ‖x'‖) x' := fun g ↦
  calc ‖contragredientAct g x' - x'‖
    _ ≤ ‖contragredientAct g x'‖ + ‖x'‖ := norm_sub_le _ _
    _ = ‖x'‖ + ‖x'‖ := by rw [(contragredientAct g).norm_map]
    _ = 2 * ‖x'‖ := (two_mul ‖x'‖).symm

end Invariance

end StrongDual

/-! ### Linear Independence of Non-Basepoint Dirac Masses -/

namespace LipschitzFree

/-- On any separated metric space `M` with basepoint `o : M`, the family of non-basepoint Dirac
evaluations `fun x : {x : M // x ≠ o} ↦ dirac o x.1` is linearly independent over `ℝ` in
`LipschitzFree M o`. -/
theorem linearIndependent_dirac_ne {M : Type*} [MetricSpace M] (o : M) :
    LinearIndependent ℝ (fun x : {x : M // x ≠ o} ↦ dirac o x.val) := by
  classical
  refine linearIndependent_iff'.mpr fun s c hsum x₀ hx₀ ↦ ?_
  let S : Finset M := insert o ((s.erase x₀).image Subtype.val)
  have hSne : S.Nonempty := ⟨o, Finset.mem_insert_self o _⟩
  have hx₀_not_mem : x₀.val ∉ S := fun hx₀S ↦ by
    rcases Finset.mem_insert.mp hx₀S with hxo | hximg
    · exact x₀.property hxo
    · obtain ⟨y, hy, hyval⟩ := Finset.mem_image.mp hximg
      exact (Finset.ne_of_mem_erase hy) (Subtype.ext hyval)
  let r : ℝ := S.inf' hSne (dist x₀.val)
  have hr_pos : 0 < r :=
    (Finset.lt_inf'_iff hSne).mpr fun z hz ↦ dist_pos.mpr fun hxz ↦ hx₀_not_mem (hxz ▸ hz)
  have hr_le : ∀ z ∈ S, r ≤ dist x₀.val z := fun z hz ↦ Finset.inf'_le (dist x₀.val) hz
  have hb_lip : IsLipschitz (fun z : M ↦ max (0 : ℝ) (r - dist x₀.val z)) :=
    (isLipschitz_const (0 : ℝ)).max ((isLipschitz_const r).sub (isLipschitz_dist_right x₀.val))
  have hb_o : max (0 : ℝ) (r - dist x₀.val o) = 0 :=
    max_eq_left (sub_nonpos.mpr (hr_le o (Finset.mem_insert_self o _)))
  let b : LipZeroMap M o ℝ := LipZeroMap.mkOfIsLipschitz _ hb_lip hb_o
  have hb_x₀ : b x₀.val = r := by
    simp only [b, LipZeroMap.mkOfIsLipschitz_apply, dist_self, sub_zero]
    exact max_eq_right hr_pos.le
  have hb_erase : ∀ y ∈ s.erase x₀, b y.val = 0 := fun y hy ↦ by
    simp only [b, LipZeroMap.mkOfIsLipschitz_apply]
    exact max_eq_left (sub_nonpos.mpr
      (hr_le y.val (Finset.mem_insert_of_mem (Finset.mem_image_of_mem Subtype.val hy))))
  have hpair : lift b (∑ x ∈ s, c x • dirac o x.val) = 0 := by rw [hsum, map_zero]
  rw [map_sum, ← Finset.add_sum_erase s _ hx₀] at hpair
  have herase_sum : ∑ y ∈ s.erase x₀, lift b (c y • dirac o y.val) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by simp [hb_erase y hy]
  rw [herase_sum, add_zero, map_smul, lift_dirac, hb_x₀, smul_eq_mul] at hpair
  exact (mul_eq_zero.mp hpair).resolve_right hr_pos.ne'

/-! ### Induced Isometric Group Action on `LipschitzFree M o` -/

section IsometricAction

variable {M : Type*} [PseudoMetricSpace M] {o : M}
  {G : Type*} [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- Pointed `1`-Lipschitz map `x ↦ dirac o (g • x) - dirac o (g • o)` into `LipschitzFree M o`
associated with an element `g : G` acting on `M` by isometries. -/
@[expose] noncomputable def isomActTarget (o : M) (g : G) : LipZeroMap M o (LipschitzFree M o) :=
  LipZeroMap.mkOfIsLipschitz (fun x ↦ dirac o (g • x) - dirac o (g • o))
    ((LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
      rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm, dist_dirac, dist_smul,
        NNReal.coe_one, one_mul]).isLipschitz)
    (sub_self _)

@[simp]
private lemma isomActTarget_apply (o : M) (g : G) (x : M) :
    isomActTarget o g x = dirac o (g • x) - dirac o (g • o) :=
  rfl

private lemma norm_isomActTarget_le (o : M) (g : G) : ‖isomActTarget o g‖ ≤ 1 := by
  refine (LipZeroMap.norm_le_iff zero_le_one).mpr fun x y ↦ ?_
  simp only [isomActTarget_apply, sub_sub_sub_cancel_right, ← dist_eq_norm, dist_dirac, dist_smul,
    one_mul, le_rfl]

private lemma isomAct_lift_one (o : M) :
    lift (isomActTarget o (1 : G)) = ContinuousLinearMap.id ℝ (LipschitzFree M o) :=
  ext_dirac fun x ↦ by simp

private lemma isomAct_lift_mul (o : M) (g h : G) :
    (lift (isomActTarget o g)).comp (lift (isomActTarget o h)) =
      lift (isomActTarget o (g * h)) :=
  ext_dirac fun x ↦ by simp [mul_smul, sub_sub_sub_cancel_right]

private lemma isomAct_lift_inv_left (o : M) (g : G) (μ : LipschitzFree M o) :
    lift (isomActTarget o g⁻¹) (lift (isomActTarget o g) μ) = μ := by
  have h := DFunLike.congr_fun (isomAct_lift_mul o g⁻¹ g) μ
  simpa [inv_mul_cancel, isomAct_lift_one] using h

private lemma isomAct_lift_inv_right (o : M) (g : G) (μ : LipschitzFree M o) :
    lift (isomActTarget o g) (lift (isomActTarget o g⁻¹) μ) = μ := by
  have h := DFunLike.congr_fun (isomAct_lift_mul o g g⁻¹) μ
  simpa [mul_inv_cancel, isomAct_lift_one] using h

private lemma norm_isomAct_lift_apply (o : M) (g : G) (μ : LipschitzFree M o) :
    ‖lift (isomActTarget o g) μ‖ = ‖μ‖ := by
  have hle : ∀ (k : G) (ν : LipschitzFree M o), ‖lift (isomActTarget o k) ν‖ ≤ ‖ν‖ := fun k ν ↦
    ((lift (isomActTarget o k)).le_opNorm ν).trans
      ((mul_le_mul_of_nonneg_right
        ((norm_lift (isomActTarget o k)).trans_le (norm_isomActTarget_le o k))
        (norm_nonneg ν)).trans_eq (one_mul ‖ν‖))
  refine le_antisymm (hle g μ) ?_
  calc ‖μ‖
    _ = ‖lift (isomActTarget o g⁻¹) (lift (isomActTarget o g) μ)‖ :=
      (isomAct_lift_inv_left o g μ).symm ▸ rfl
    _ ≤ ‖lift (isomActTarget o g) μ‖ := hle g⁻¹ _

/-- Surjective linear isometry on `LipschitzFree M o` induced by an element `g : G` of a group
acting on `M` by isometries, sending `dirac o x` to `dirac o (g • x) - dirac o (g • o)`. -/
@[expose] noncomputable def isomAct (o : M) (g : G) :
    LipschitzFree M o ≃ₗᵢ[ℝ] LipschitzFree M o where
  toLinearMap := (lift (isomActTarget o g)).toLinearMap
  invFun := lift (isomActTarget o g⁻¹)
  left_inv μ := by exact isomAct_lift_inv_left o g μ
  right_inv μ := by exact isomAct_lift_inv_right o g μ
  norm_map' μ := by exact norm_isomAct_lift_apply o g μ

@[simp, grind =]
theorem isomAct_dirac (o : M) (g : G) (x : M) :
    isomAct o g (dirac o x) = dirac o (g • x) - dirac o (g • o) :=
  lift_dirac (isomActTarget o g) x

/-- Uniqueness of the induced isometric action on `LipschitzFree M o`: any surjective linear
isometry `U` satisfying `U (dirac o x) = dirac o (g • x) - dirac o (g • o)` for all `x : M` equals
`isomAct o g`. -/
theorem eq_isomAct_of_forall_dirac {U : LipschitzFree M o ≃ₗᵢ[ℝ] LipschitzFree M o} {g : G}
    (hU : ∀ x : M, U (dirac o x) = dirac o (g • x) - dirac o (g • o)) :
    U = isomAct o g := by
  have hclm : U.toLinearIsometry.toContinuousLinearMap =
      (isomAct o g).toLinearIsometry.toContinuousLinearMap :=
    ext_dirac fun x ↦ by
      change U (dirac o x) = isomAct o g (dirac o x)
      rw [hU x, isomAct_dirac]
  exact LinearIsometryEquiv.ext fun μ ↦ DFunLike.congr_fun hclm μ

/-- The identity element `1 : G` acts as the identity linear isometry on `LipschitzFree M o`. -/
@[simp]
theorem isomAct_one (o : M) :
    (isomAct o (1 : G) : LipschitzFree M o ≃ₗᵢ[ℝ] LipschitzFree M o) =
      LinearIsometryEquiv.refl ℝ (LipschitzFree M o) :=
  (eq_isomAct_of_forall_dirac (U := LinearIsometryEquiv.refl ℝ (LipschitzFree M o))
    (g := (1 : G)) fun x ↦ by simp).symm

/-- Group-action law for `LipschitzFree.isomAct`: `(g * h)` acts as `g` after `h`. -/
theorem isomAct_mul (o : M) (g h : G) (μ : LipschitzFree M o) :
    isomAct o (g * h) μ = isomAct o g (isomAct o h μ) :=
  (DFunLike.congr_fun (isomAct_lift_mul o g h) μ).symm

/-- Bundled composition law for `LipschitzFree.isomAct`. -/
theorem isomAct_mul_equiv (o : M) (g h : G) :
    (isomAct o (g * h) : LipschitzFree M o ≃ₗᵢ[ℝ] LipschitzFree M o) =
      (isomAct o h).trans (isomAct o g) :=
  LinearIsometryEquiv.ext fun μ ↦ isomAct_mul o g h μ

/-- The inverse of `LipschitzFree.isomAct o g` is `LipschitzFree.isomAct o g⁻¹`. -/
@[simp]
theorem isomAct_symm (o : M) (g : G) :
    (isomAct o g).symm = isomAct o g⁻¹ :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Distributive group action of `G` on `LipschitzFree M o` induced by an isometric action of `G`
on `M`. -/
noncomputable instance instDistribMulAction :
    DistribMulAction G (LipschitzFree M o) where
  smul g μ := isomAct o g μ
  one_smul μ := by change isomAct o (1 : G) μ = μ; simp
  mul_smul g h μ := isomAct_mul o g h μ
  smul_zero g := map_zero (isomAct o g)
  smul_add g μ ν := map_add (isomAct o g) μ ν

/-- Explicit unfolding of the group action on `LipschitzFree M o` as `LipschitzFree.isomAct`. -/
lemma smul_def (g : G) (μ : LipschitzFree M o) : g • μ = isomAct o g μ :=
  rfl

@[simp, grind =]
theorem smul_dirac (g : G) (o x : M) :
    g • dirac o x = dirac o (g • x) - dirac o (g • o) :=
  isomAct_dirac o g x

/-- The isometric action of `G` on `LipschitzFree M o` commutes with real scalar multiplication. -/
instance instSMulCommClass : SMulCommClass G ℝ (LipschitzFree M o) where
  smul_comm g c μ := map_smul (isomAct o g) c μ

/-- The induced action of `G` on `LipschitzFree M o` is an action by isometries. -/
instance instIsIsometricSMul : IsIsometricSMul G (LipschitzFree M o) where
  isometry_smul g := (isomAct o g).isometry

end IsometricAction

end LipschitzFree

/-! ### Induced Pointed Cocycle Action on `LipZeroMap M o X` -/

namespace LipZeroMap

section IsometricAction

variable {M : Type*} [PseudoMetricSpace M] {o : M}
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  {G : Type*} [Group G] [MulAction G M] [IsIsometricSMul G M]

/-- Surjective linear isometry on `LipZeroMap M o X` induced by an element `g : G` of a group
acting on `M` by isometries, sending `f` to `x ↦ f (g⁻¹ • x) - f (g⁻¹ • o)`. -/
@[expose] noncomputable def isomAct (g : G) : LipZeroMap M o X ≃ₗᵢ[ℝ] LipZeroMap M o X :=
  let e : LipZeroMap M o X ≃ₗ[ℝ] LipZeroMap M o X :=
    { toFun := fun f ↦ mkOfIsLipschitz (fun x ↦ f (g⁻¹ • x) - f (g⁻¹ • o))
        ((f.isLipschitz.comp (isometry_smul M g⁻¹).lipschitzWith.isLipschitz).sub
          (isLipschitz_const _))
        (sub_self _)
      invFun := fun f ↦ mkOfIsLipschitz (fun x ↦ f (g • x) - f (g • o))
        ((f.isLipschitz.comp (isometry_smul M g).lipschitzWith.isLipschitz).sub
          (isLipschitz_const _))
        (sub_self _)
      map_add' := fun f₁ f₂ ↦ by
        ext x
        simp only [mkOfIsLipschitz_apply, add_apply]
        abel
      map_smul' := fun c f ↦ by
        ext x
        simp [smul_sub]
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun f ↦ by ext x; simp }
  ⟨e, fun f ↦ le_antisymm
    ((norm_le_iff (norm_nonneg f)).mpr fun x y ↦ by
      simp only [e, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, mkOfIsLipschitz_apply,
        sub_sub_sub_cancel_right]
      exact (f.norm_sub_apply_le _ _).trans_eq (by rw [dist_smul]))
    (by
      have h : ‖e.symm (e f)‖ ≤ ‖e f‖ :=
        (norm_le_iff (norm_nonneg (e f))).mpr fun x y ↦ by
          simp only [e, LinearEquiv.coe_symm_mk, mkOfIsLipschitz_apply, sub_sub_sub_cancel_right]
          exact ((e f).norm_sub_apply_le _ _).trans_eq (by rw [dist_smul])
      rwa [e.symm_apply_apply] at h)⟩

@[simp, grind =]
theorem isomAct_apply (g : G) (f : LipZeroMap M o X) (x : M) :
    isomAct g f x = f (g⁻¹ • x) - f (g⁻¹ • o) :=
  rfl

/-- The identity element `1 : G` acts as the identity linear isometry on `LipZeroMap M o X`. -/
@[simp]
theorem isomAct_one :
    (isomAct (1 : G) : LipZeroMap M o X ≃ₗᵢ[ℝ] LipZeroMap M o X) =
      LinearIsometryEquiv.refl ℝ (LipZeroMap M o X) := by
  ext f x
  simp

/-- Group-action law for `LipZeroMap.isomAct`: `(g * h)` acts as `g` after `h`. -/
theorem isomAct_mul (g h : G) (f : LipZeroMap M o X) :
    isomAct (g * h) f = isomAct g (isomAct h f) := by
  ext x
  simp [mul_inv_rev, mul_smul]

/-- Bundled composition law for `LipZeroMap.isomAct`. -/
theorem isomAct_mul_equiv (g h : G) :
    (isomAct (g * h) : LipZeroMap M o X ≃ₗᵢ[ℝ] LipZeroMap M o X) =
      (isomAct h).trans (isomAct g) := by
  ext f x
  simp [isomAct_mul]

/-- The inverse of `LipZeroMap.isomAct g` is `LipZeroMap.isomAct g⁻¹`. -/
@[simp]
theorem isomAct_symm (g : G) :
    (isomAct g : LipZeroMap M o X ≃ₗᵢ[ℝ] LipZeroMap M o X).symm = isomAct g⁻¹ := by
  ext f x
  change f (g • x) - f (g • o) = f (g⁻¹⁻¹ • x) - f (g⁻¹⁻¹ • o)
  rw [inv_inv]

/-- Distributive group action of `G` on `LipZeroMap M o X` given by the pointed cocycle formula
`(g • f) x = f (g⁻¹ • x) - f (g⁻¹ • o)`. -/
noncomputable instance instDistribMulAction :
    DistribMulAction G (LipZeroMap M o X) where
  smul g f := isomAct g f
  one_smul f := by change isomAct (1 : G) f = f; simp
  mul_smul g h f := isomAct_mul g h f
  smul_zero g := map_zero (isomAct g)
  smul_add g f₁ f₂ := map_add (isomAct g) f₁ f₂

/-- Explicit unfolding of the group action on `LipZeroMap M o X` as `LipZeroMap.isomAct`. -/
lemma isomSMul_def (g : G) (f : LipZeroMap M o X) : g • f = isomAct g f :=
  rfl

@[simp, grind =]
theorem isomSMul_apply (g : G) (f : LipZeroMap M o X) (x : M) :
    (g • f) x = f (g⁻¹ • x) - f (g⁻¹ • o) :=
  rfl

/-- The pointed cocycle action of `G` on `LipZeroMap M o X` commutes with real scalar
multiplication. -/
instance instSMulCommClass : SMulCommClass G ℝ (LipZeroMap M o X) where
  smul_comm g c f := map_smul (isomAct g) c f

/-- The pointed cocycle action of `G` on `LipZeroMap M o X` is an action by isometries. -/
instance instIsIsometricSMul : IsIsometricSMul G (LipZeroMap M o X) where
  isometry_smul g := (isomAct g).isometry

end IsometricAction

end LipZeroMap

/-! ### Equivariant Duality Between `StrongDual ℝ (LipschitzFree M o)` and `LipZeroMap M o ℝ` -/

namespace LipschitzFree

section EquivariantDuality

/-- The canonical isometric duality `dualEquiv M o : StrongDual ℝ (LipschitzFree M o) ≃ₗᵢ[ℝ]
LipZeroMap M o ℝ` intertwines the contragredient action on `StrongDual ℝ (LipschitzFree M o)` with
the pointed Lipschitz action on `LipZeroMap M o ℝ`. -/
@[simp]
theorem dualEquiv_contragredientAct {M : Type*} [PseudoMetricSpace M] (o : M)
    {G : Type*} [Group G] [MulAction G M] [IsIsometricSMul G M]
    (g : G) (ψ : StrongDual ℝ (LipschitzFree M o)) :
    dualEquiv M o (StrongDual.contragredientAct g ψ) = g • dualEquiv M o ψ := by
  ext x
  simp

/-- Inverse equivariance of `dualEquiv M o`: linearizing `g • f` equals the contragredient action
of `g` on `(dualEquiv M o).symm f`. -/
@[simp]
theorem dualEquiv_symm_smul {M : Type*} [PseudoMetricSpace M] (o : M)
    {G : Type*} [Group G] [MulAction G M] [IsIsometricSMul G M]
    (g : G) (f : LipZeroMap M o ℝ) :
    (dualEquiv M o).symm (g • f) = StrongDual.contragredientAct g ((dualEquiv M o).symm f) := by
  apply (dualEquiv M o).injective
  rw [LinearIsometryEquiv.apply_symm_apply, dualEquiv_contragredientAct,
    LinearIsometryEquiv.apply_symm_apply]

/-- Under `dualEquiv`, `(dualEquiv M o).symm f` is contragredient-invariant if and only if
`g • f = f` for all `g : G`. -/
theorem isContragredientInvariant_dualEquiv_symm_iff {M : Type*} [PseudoMetricSpace M] (o : M)
    (G : Type*) [Group G] [MulAction G M] [IsIsometricSMul G M] (f : LipZeroMap M o ℝ) :
    StrongDual.IsContragredientInvariant G ((dualEquiv M o).symm f) ↔
      ∀ g : G, g • f = f := by
  rw [StrongDual.isContragredientInvariant_iff]
  refine forall_congr' fun g ↦ ?_
  rw [← dualEquiv_symm_smul, (dualEquiv M o).symm.injective.eq_iff]

/-- Under `dualEquiv`, `(dualEquiv M o).symm f` is `δ`-almost-invariant if and only if
`‖g • f - f‖ ≤ δ` for all `g : G`. -/
theorem isContragredientAlmostInvariant_dualEquiv_symm_iff {M : Type*} [PseudoMetricSpace M]
    (o : M) (G : Type*) [Group G] [MulAction G M] [IsIsometricSMul G M]
    (δ : ℝ) (f : LipZeroMap M o ℝ) :
    StrongDual.IsContragredientAlmostInvariant G δ ((dualEquiv M o).symm f) ↔
      ∀ g : G, ‖g • f - f‖ ≤ δ := by
  rw [StrongDual.isContragredientAlmostInvariant_iff]
  refine forall_congr' fun g ↦ ?_
  rw [← dualEquiv_symm_smul, ← map_sub, (dualEquiv M o).symm.norm_map]

end EquivariantDuality

end LipschitzFree

/-! ### Concrete Translation Witnesses on `(ℝ, 0)` -/

namespace LipZeroMap

section Witnesses

/-- Concrete pointed Lipschitz witness on `(ℝ, 0)`: the absolute-value map `x ↦ |x|`. -/
@[expose] noncomputable def absReal : LipZeroMap ℝ (0 : ℝ) ℝ :=
  mkOfIsLipschitz abs isLipschitz_id.abs abs_zero

@[simp, grind =]
lemma absReal_apply (x : ℝ) : absReal x = |x| :=
  rfl

/-- Exact optimal Lipschitz norm of `LipZeroMap.absReal`: `‖absReal‖ = 1`. -/
@[simp]
theorem norm_absReal : ‖absReal‖ = 1 := by
  refine le_antisymm
    ((lipschitzSeminorm_abs_le isLipschitz_id).trans_eq lipschitzSeminorm_id_eq_one) ?_
  have h := absReal.norm_sub_apply_le 1 0
  norm_num at h
  exact h

private lemma addRight_one_inv_smul_apply (x : ℝ) :
    (((⟨IsometryEquiv.addRight 1, Subgroup.mem_zpowers _⟩ :
      Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ)))⁻¹ :
        Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ))) • x) = x - 1 := by
  change (IsometryEquiv.addRight (1 : ℝ)).symm x = x - 1
  simp [sub_eq_add_neg]

private lemma zpow_addRight_one_apply (k : ℤ) (x : ℝ) :
    ((IsometryEquiv.addRight (1 : ℝ)) ^ k) x = x + k := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, IsometryEquiv.mul_apply, ih]
    simp only [IsometryEquiv.addRight_apply, Int.cast_add, Int.cast_natCast, Int.cast_one]
    ring
  | pred n ih =>
    rw [zpow_sub_one, IsometryEquiv.mul_apply, ih]
    have hinv : ((IsometryEquiv.addRight (1 : ℝ))⁻¹ : ℝ ≃ᵢ ℝ) x = x - 1 :=
      addRight_one_inv_smul_apply x
    rw [hinv]
    push_cast
    ring

/-- The identity map `LipZeroMap.idReal` in `LipZeroMap ℝ 0 ℝ` is invariant under the cyclic group
of integer translations generated by `IsometryEquiv.addRight 1`. -/
theorem zpowers_addRight_smul_idReal
    (g : Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ))) :
    g • idReal = idReal := by
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g⁻¹.property
  ext x
  rw [Subgroup.smul_def, isomSMul_apply, idReal_apply, idReal_apply, idReal_apply]
  change ((g : ℝ ≃ᵢ ℝ)⁻¹ x) - ((g : ℝ ≃ᵢ ℝ)⁻¹ 0) = x
  have hinv : (g : ℝ ≃ᵢ ℝ)⁻¹ = ((IsometryEquiv.addRight (1 : ℝ)) ^ k) := by
    simpa [Subgroup.coe_inv] using hk.symm
  rw [hinv, zpow_addRight_one_apply, zpow_addRight_one_apply]
  ring

/-- The absolute-value map `LipZeroMap.absReal` in `LipZeroMap ℝ 0 ℝ` is not invariant under unit
translation `IsometryEquiv.addRight 1`. -/
theorem addRight_one_smul_absReal_ne :
    (⟨IsometryEquiv.addRight 1, Subgroup.mem_zpowers _⟩ :
      Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ))) • absReal ≠ absReal := by
  intro h
  have h1 := congr_arg (fun f : LipZeroMap ℝ (0 : ℝ) ℝ ↦ f 1) h
  rw [Subgroup.smul_def, isomSMul_apply] at h1
  have hinv1 : ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (1 : ℝ)) = 0 := by
    change (IsometryEquiv.addRight (1 : ℝ)).symm 1 = 0
    simp
  have hinv0 : ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (0 : ℝ)) = -1 := by
    change (IsometryEquiv.addRight (1 : ℝ)).symm 0 = -1
    simp
  change absReal ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (1 : ℝ)) -
    absReal ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (0 : ℝ)) = absReal 1 at h1
  rw [hinv1, hinv0, absReal_apply, absReal_apply, absReal_apply] at h1
  norm_num at h1

/-- `LipZeroMap.absReal` is `2`-almost-invariant under all integer translations. -/
theorem norm_zpowers_addRight_smul_absReal_sub_le
    (g : Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ))) :
    ‖g • absReal - absReal‖ ≤ 2 := by
  calc ‖g • absReal - absReal‖
    _ ≤ ‖g • absReal‖ + ‖absReal‖ := norm_sub_le _ _
    _ = ‖absReal‖ + ‖absReal‖ := by
      rw [Subgroup.smul_def, isomSMul_def, (isomAct (g : ℝ ≃ᵢ ℝ)).norm_map]
    _ = 2 := by norm_num

/-- Sharp `2`-almost-invariance witness: unit translation shifts `LipZeroMap.absReal` by optimal
Lipschitz norm exactly `2`. -/
theorem norm_addRight_one_smul_absReal_sub :
    ‖(⟨IsometryEquiv.addRight 1, Subgroup.mem_zpowers _⟩ :
      Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ))) • absReal - absReal‖ = 2 := by
  let τ : Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ)) :=
    ⟨IsometryEquiv.addRight 1, Subgroup.mem_zpowers _⟩
  refine le_antisymm (norm_zpowers_addRight_smul_absReal_sub_le τ) ?_
  have h := (τ • absReal - absReal).norm_sub_apply_le 1 0
  rw [sub_apply, map_basepoint, sub_zero, Subgroup.smul_def, isomSMul_apply] at h
  have hinv1 : ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (1 : ℝ)) = 0 := by
    change (IsometryEquiv.addRight (1 : ℝ)).symm 1 = 0
    simp
  have hinv0 : ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (0 : ℝ)) = -1 := by
    change (IsometryEquiv.addRight (1 : ℝ)).symm 0 = -1
    simp
  change ‖absReal ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (1 : ℝ)) -
    absReal ((IsometryEquiv.addRight (1 : ℝ))⁻¹ • (0 : ℝ)) - absReal 1‖ ≤
      ‖τ • absReal - absReal‖ * dist 1 0 at h
  rw [hinv1, hinv0, absReal_apply, absReal_apply, absReal_apply] at h
  norm_num at h
  exact h

end Witnesses

end LipZeroMap

namespace LipschitzFree

section Witnesses

/-- Dual translation-invariance witness: the functional `(dualEquiv ℝ 0).symm LipZeroMap.idReal`
on `LipschitzFree ℝ 0` is invariant under integer translations. -/
theorem isContragredientInvariant_dualEquiv_symm_idReal :
    StrongDual.IsContragredientInvariant
      (Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ)))
      ((dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.idReal) := by
  rw [StrongDual.isContragredientInvariant_iff_forall_apply]
  intro g μ
  rw [Subgroup.smul_def]
  have h1 : ((dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.idReal) ((g : ℝ ≃ᵢ ℝ) • μ) =
      StrongDual.contragredientAct (g : ℝ ≃ᵢ ℝ)⁻¹
        ((dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.idReal) μ := by
    rw [StrongDual.contragredientAct_apply, inv_inv]
  rw [h1, ← dualEquiv_symm_smul]
  have hid : (g : ℝ ≃ᵢ ℝ)⁻¹ • LipZeroMap.idReal = LipZeroMap.idReal := by
    simpa [Subgroup.smul_def] using LipZeroMap.zpowers_addRight_smul_idReal g⁻¹
  rw [hid]

/-- Dual non-invariance witness: the functional `(dualEquiv ℝ 0).symm LipZeroMap.absReal` on
`LipschitzFree ℝ 0` is not invariant under integer translations. -/
theorem not_isContragredientInvariant_dualEquiv_symm_absReal :
    ¬ StrongDual.IsContragredientInvariant
      (Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ)))
      ((dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.absReal) := by
  intro h
  have h1 := StrongDual.isContragredientInvariant_iff_forall_apply.mp h
    ⟨IsometryEquiv.addRight 1, Subgroup.mem_zpowers _⟩ (dirac (0 : ℝ) (-1))
  rw [Subgroup.smul_def] at h1
  change ((dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.absReal)
      ((IsometryEquiv.addRight (1 : ℝ)) • dirac (0 : ℝ) (-1)) =
    ((dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.absReal) (dirac (0 : ℝ) (-1)) at h1
  rw [smul_dirac, map_sub, dualEquiv_symm_dirac, dualEquiv_symm_dirac,
    dualEquiv_symm_dirac] at h1
  change LipZeroMap.absReal (IsometryEquiv.addRight (1 : ℝ) (-1)) -
    LipZeroMap.absReal (IsometryEquiv.addRight (1 : ℝ) 0) = LipZeroMap.absReal (-1) at h1
  simp only [IsometryEquiv.addRight_apply, LipZeroMap.absReal_apply] at h1
  norm_num at h1

/-- Dual `2`-almost-invariance witness: `(dualEquiv ℝ 0).symm LipZeroMap.absReal` is
`2`-almost-invariant under integer translations despite not being invariant. -/
theorem isContragredientAlmostInvariant_dualEquiv_symm_absReal :
    StrongDual.IsContragredientAlmostInvariant
      (Subgroup.zpowers (IsometryEquiv.addRight (1 : ℝ))) 2
      ((dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.absReal) := by
  have hnorm : 2 * ‖(dualEquiv ℝ (0 : ℝ)).symm LipZeroMap.absReal‖ = 2 := by
    rw [(dualEquiv ℝ (0 : ℝ)).symm.norm_map, LipZeroMap.norm_absReal, mul_one]
  exact hnorm ▸ StrongDual.isContragredientAlmostInvariant_two_mul_norm _

end Witnesses

end LipschitzFree
