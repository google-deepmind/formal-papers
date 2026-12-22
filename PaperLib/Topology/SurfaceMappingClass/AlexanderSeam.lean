module

public import PaperLib.Topology.Circle.MapDegree
public import PaperLib.Topology.SurfaceMappingClass.Defs

import TauCeti.Topology.Covering.Convex
import TauCeti.Topology.Covering.Homeomorph
import TauCeti.Topology.Covering.Prod
import TauCeti.Topology.Covering.Quotient
import TauCeti.Topology.Homotopy.Isotopy.Alexander

/-!
# Closed-Ball, Circle, and Annular Seam Alexander Reductions

This module establishes the Alexander reductions and explicit mapping class group structures of
the closed normed ball $(D, \partial D)$, the unit circle $S^1$, and the compact annulus
$(\mathbb{A}, \partial\mathbb{A})$ cut along its vertical seam:

1. **Closed normed ball (`thm:smc-ball-and-circle`(i))**:
   - In any real normed space `E`, every boundary-fixing self-homeomorphism `f` of
     `Metric.closedBall (0 : E) 1` belongs to `Homeomorph.relIsotopyIdentitySubgroup` via
     Alexander's radial contraction (`Homeomorph.alexanderIsotopyClosedBall`), making
     `Homeomorph.RelMappingClassGroup (Metric.closedBall (0 : E) 1) (closedBallBoundarySphere E)`
     trivial.
2. **Unit circle (`thm:smc-ball-and-circle`(ii))**:
   - Straight-line interpolation `(1 - t) x + t F(x)` of a continuous strictly monotone angle lift
     `F : ℝ → ℝ` descends along `id × Circle.exp` to show that `h ∈ isotopyIdentitySubgroup Circle`
     holds if and only if `Homeomorph.circleOrientationHom h = 1`.
   - Consequently `Homeomorph.circleOrientationHom` induces a canonical group isomorphism
     `Homeomorph.mappingClassGroupCircleMulEquiv : Homeomorph.MappingClassGroup Circle ≃* ℤˣ` of
     cardinality `2`, mapping `[Circle.conjHomeomorph]` to `-1`, with trivial oriented kernel.
3. **Annular Alexander seam lemma (`thm:smc-annulus-and-torus`(i))**:
   - Cutting `TopologicalSpace.CompactAnnulus` along `TopologicalSpace.annulusSeam` (`{0} × [0, 1]`)
     lifts boundary-and-seam-fixing self-homeomorphisms uniquely to the universal covering strip
     and restricts to boundary-fixing self-homeomorphisms of `[-1, 1]²`, whose Alexander isotopy
     descends to prove triviality of
     `Homeomorph.RelMappingClassGroup CompactAnnulus (annulusBoundary ∪ annulusSeam)`.
   - Consequently, the subgroup `TopologicalSpace.seamAlignedSubgroup` of boundary-fixing annular
     homeomorphisms isotopic rel `annulusBoundary` to some `h'` matching a power twist
     `annulusTwistHomeo k` along `annulusSeam` maps onto `annulusTwistHom.range`.

## Main declarations

- `Homeomorph.closedBallBoundarySphere`, `Homeomorph.mem_relIsotopyIdentitySubgroup_closedBall`,
  `Homeomorph.relIsotopyIdentitySubgroup_closedBall_eq_top`,
  `Homeomorph.instSubsingletonRelMappingClassGroupClosedBall`
- `Homeomorph.exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one`,
  `Homeomorph.mem_isotopyIdentitySubgroup_circle_iff`,
  `Homeomorph.isotopyIdentitySubgroup_circle_eq_ker`,
  `Homeomorph.circleOrientationLiftHom`,
  `Homeomorph.mappingClassGroupCircleMulEquiv`,
  `Homeomorph.instNontrivialMappingClassGroupCircle`,
  `Homeomorph.natCard_mappingClassGroup_circle`
- `TopologicalSpace.annulusSeam`,
  `Homeomorph.exists_ambientIsotopy_compactAnnulus_seam`,
  `Homeomorph.mem_relIsotopyIdentitySubgroup_compactAnnulus_seam`,
  `Homeomorph.relIsotopyIdentitySubgroup_compactAnnulus_seam_eq_top`,
  `Homeomorph.instSubsingletonRelMappingClassGroupCompactAnnulusSeam`
- `TopologicalSpace.seamAlignedSubgroup`, `TopologicalSpace.mem_seamAlignedSubgroup_iff`,
  `TopologicalSpace.map_mk_seamAlignedSubgroup`, `TopologicalSpace.seamAlignedRangeMulEquivInt`
-/

public section

open Topology Metric Real
open scoped unitInterval

/-! ### 1. Closed Normed Ball and Unit Circle Mapping Class Groups -/

namespace Homeomorph

section ClosedNormedBall

/-- The unit boundary sphere $\partial D = \{x \in D \mid \|x\| = 1\}$ inside
`Metric.closedBall (0 : E) 1`. -/
def closedBallBoundarySphere (E : Type*) [SeminormedAddCommGroup E] :
    _root_.Set (closedBall (0 : E) 1) :=
  {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1}

/-- Definitional unfolding of `closedBallBoundarySphere E`. -/
theorem closedBallBoundarySphere_def (E : Type*) [SeminormedAddCommGroup E] :
    closedBallBoundarySphere E = {x : closedBall (0 : E) 1 | ‖(x : E)‖ = 1} := by rfl

/-- Membership criterion for `closedBallBoundarySphere E`. -/
@[simp, grind =]
theorem mem_closedBallBoundarySphere_iff {E : Type*} [SeminormedAddCommGroup E]
    {x : closedBall (0 : E) 1} :
    x ∈ closedBallBoundarySphere E ↔ ‖(x : E)‖ = 1 := by rfl

/-- Positive and negative membership witnesses for `closedBallBoundarySphere ℝ`: `1` lies on the
boundary sphere whereas `0` lies strictly in the interior. -/
theorem one_mem_and_zero_notMem_closedBallBoundarySphere_real :
    (⟨1, by simp⟩ : closedBall (0 : ℝ) 1) ∈ closedBallBoundarySphere ℝ ∧
      (⟨0, by simp⟩ : closedBall (0 : ℝ) 1) ∉ closedBallBoundarySphere ℝ := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Alexander's theorem for the closed normed ball.** Every self-homeomorphism `f` of
`Metric.closedBall (0 : E) 1` in a real normed space `E` fixing `closedBallBoundarySphere E`
pointwise is isotopic to the identity relative to `closedBallBoundarySphere E`. -/
theorem mem_relIsotopyIdentitySubgroup_closedBall
    (f : fixingSubgroup (closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
      (closedBallBoundarySphere E)) :
    f ∈ relIsotopyIdentitySubgroup (closedBall (0 : E) 1) (closedBallBoundarySphere E) := by
  rw [mem_relIsotopyIdentitySubgroup_iff, isRelIsotopic_one_left_iff_exists_ambientIsotopy]
  have hf : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (f : closedBall (0 : E) 1 ≃ₜ _) x = x :=
    fun x hx ↦ (mem_fixingSubgroup_iff _).mp f.property x hx
  refine ⟨(f : closedBall (0 : E) 1 ≃ₜ _).alexanderIsotopyClosedBall hf, ?_, fun t a ha ↦ ?_⟩
  · ext x
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, alexanderIsotopyClosedBall_final]
  · exact (f : closedBall (0 : E) 1 ≃ₜ _).alexanderIsotopyClosedBall_apply_of_norm_eq_one hf t a ha

/-- `relIsotopyIdentitySubgroup` of `(closedBall 0 1, closedBallBoundarySphere E)` equals `⊤`. -/
@[simp]
theorem relIsotopyIdentitySubgroup_closedBall_eq_top :
    relIsotopyIdentitySubgroup (closedBall (0 : E) 1) (closedBallBoundarySphere E) = ⊤ :=
  eq_top_iff.mpr fun f _ ↦ mem_relIsotopyIdentitySubgroup_closedBall f

/-- Triviality of $\mathrm{Mod}(D, \partial D)$ for the closed unit ball in a real normed space. -/
instance instSubsingletonRelMappingClassGroupClosedBall :
    Subsingleton (RelMappingClassGroup (closedBall (0 : E) 1) (closedBallBoundarySphere E)) :=
  QuotientGroup.subsingleton_iff.mpr relIsotopyIdentitySubgroup_closedBall_eq_top

end ClosedNormedBall

section UnitCircle

/-- Every orientation-preserving `h : Circle ≃ₜ Circle` (`circleOrientationHom h = 1`) is the
time-`1` homeomorphism of a `TauCeti.AmbientIsotopy Circle` constructed by straight-line
interpolation of a strictly monotone continuous angle lift. -/
theorem exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one (h : Circle ≃ₜ Circle)
    (horient : circleOrientationHom h = 1) :
    ∃ Φ : TauCeti.AmbientIsotopy Circle, Φ.finalHomeomorph = h := by
  obtain ⟨F, hF⟩ := h.toContinuousMap.exists_isCircleLift
  have hFmono : StrictMono F := (h.circleOrientationHom_eq_one_iff_strictMono hF).mp horient
  have hd : h.toContinuousMap.circleDegree = 1 := by simpa using congrArg Units.val horient
  have hFper (x : ℝ) (k : ℤ) : F (x + k * (2 * π)) = F x + k * (2 * π) := by
    simpa [hd] using hF.add_int_mul_two_pi x k
  let L : I → ℝ → ℝ := fun t x ↦ (1 - (t : ℝ)) * x + (t : ℝ) * F x
  have hLcont : Continuous (fun p : I × ℝ ↦ L p.1 p.2) :=
    ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).mul continuous_snd).add
      ((continuous_subtypeVal.comp continuous_fst).mul (hF.continuous.comp continuous_snd))
  have hLper (t : I) (x : ℝ) (k : ℤ) : L t (x + k * (2 * π)) = L t x + k * (2 * π) := by
    dsimp only [L]; rw [hFper]; ring
  have hLmono (t : I) : StrictMono (L t) := by
    intro x y hxy; dsimp only [L]
    rcases eq_or_lt_of_le t.property.1 with ht0 | ht0
    · rw [← ht0]; linarith
    · linarith [mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.mpr t.property.2),
        mul_lt_mul_of_pos_left (hFmono hxy) ht0]
  have hLsurj (t : I) : Function.Surjective (L t) := fun y ↦ by
    have h2pi : (0 : ℝ) < 2 * π := by positivity
    let m : ℤ := ⌊(y - L t 0) / (2 * π)⌋
    let n : ℤ := ⌈(y - L t 0) / (2 * π)⌉
    have hm : (m : ℝ) * (2 * π) ≤ y - L t 0 := (le_div_iff₀ h2pi).mp (Int.floor_le _)
    have hn : y - L t 0 ≤ (n : ℝ) * (2 * π) := (div_le_iff₀ h2pi).mp (Int.le_ceil _)
    have hab : (m : ℝ) * (2 * π) ≤ (n : ℝ) * (2 * π) :=
      mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right (hm.trans hn) h2pi) h2pi.le
    have hLa : L t (m * (2 * π)) ≤ y := by have h0 := hLper t 0 m; rw [zero_add] at h0; linarith
    have hLb : y ≤ L t (n * (2 * π)) := by have h0 := hLper t 0 n; rw [zero_add] at h0; linarith
    have hct : Continuous (L t) := hLcont.comp (continuous_const.prodMk continuous_id)
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc hab hct.continuousOn ⟨hLa, hLb⟩
    exact ⟨x, hx⟩
  let q : C(I × ℝ, I × Circle) :=
    ⟨Prod.map id Circle.exp, continuous_id.prodMap Circle.exp.continuous⟩
  have hq : IsQuotientMap q :=
    (IsOpenQuotientMap.id.prodMap
      (Circle.isCoveringMap_exp.isOpenQuotientMap Circle.exp_surjective)).isQuotientMap
  let Φ₀ : C(I × ℝ, Circle) := ⟨fun p ↦ Circle.exp (L p.1 p.2), Circle.exp.continuous.comp hLcont⟩
  have hΦ₀ : Function.FactorsThrough Φ₀ q := by
    rintro ⟨t₁, x₁⟩ ⟨t₂, x₂⟩ heq
    obtain ⟨rfl, hexp⟩ := Prod.mk.inj heq
    obtain ⟨k, rfl⟩ := Circle.exp_eq_exp.mp hexp
    change Circle.exp (L t₁ (x₂ + k * (2 * π))) = Circle.exp (L t₁ x₂)
    rw [hLper, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
  let Ψ := hq.lift Φ₀ hΦ₀
  have hΨ (t : I) (x : ℝ) : Ψ (t, Circle.exp x) = Circle.exp (L t x) :=
    DFunLike.congr_fun (hq.lift_comp Φ₀ hΦ₀) (t, x)
  let Φ : TauCeti.AmbientIsotopy Circle :=
    { toContinuousMap := Ψ
      isHomeomorph_total' := by
        refine isHomeomorph_iff_continuous_bijective.mpr
          ⟨continuous_fst.prodMk Ψ.continuous, ?_, ?_⟩
        · rintro ⟨t₁, z₁⟩ ⟨t₂, z₂⟩ heq
          obtain ⟨rfl, hz⟩ := Prod.mk.inj heq
          obtain ⟨x₁, rfl⟩ := Circle.exp_surjective z₁
          obtain ⟨x₂, rfl⟩ := Circle.exp_surjective z₂
          simp only [ContinuousMap.toFun_eq_coe, hΨ] at hz
          obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp hz
          rw [← hLper t₁ x₂ k] at hk
          rw [(hLmono t₁).injective hk, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
        · rintro ⟨t, w⟩
          obtain ⟨y, rfl⟩ := Circle.exp_surjective w
          obtain ⟨x, hx⟩ := hLsurj t y
          refine ⟨(t, Circle.exp x), Prod.ext rfl ?_⟩
          simp only [ContinuousMap.toFun_eq_coe, hΨ, hx]
      map_zero_left' := fun z ↦ by
        obtain ⟨x, rfl⟩ := Circle.exp_surjective z
        simp only [ContinuousMap.toFun_eq_coe, hΨ, L, _root_.Set.Icc.coe_zero, sub_zero, one_mul,
          zero_mul, add_zero] }
  refine ⟨Φ, Homeomorph.ext fun z ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Circle.exp_surjective z
  rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
  change Ψ (1, Circle.exp x) = h (Circle.exp x)
  rw [hΨ]
  simp only [L, _root_.Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
  exact hF.exp_eq x

/-- An ambient isotopy of `Circle` ends at `h` if and only if `circleOrientationHom h = 1`. -/
@[simp]
theorem exists_ambientIsotopy_circle_finalHomeomorph_iff {h : Circle ≃ₜ Circle} :
    (∃ Φ : TauCeti.AmbientIsotopy Circle, Φ.finalHomeomorph = h) ↔ circleOrientationHom h = 1 :=
  ⟨fun ⟨Φ, hΦ⟩ ↦ by
    have hhom : (Homeomorph.refl Circle).toContinuousMap.Homotopic h.toContinuousMap :=
      homotopic_id_of_mem_isotopyIdentitySubgroup (mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, hΦ⟩)
    exact (homotopic_iff_circleOrientationHom_eq.mp hhom).symm.trans circleOrientationHom_refl,
    exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one h⟩

/-- `h ∈ isotopyIdentitySubgroup Circle` holds iff `circleOrientationHom h = 1`. -/
@[grind =]
theorem mem_isotopyIdentitySubgroup_circle_iff {h : Circle ≃ₜ Circle} :
    h ∈ isotopyIdentitySubgroup Circle ↔ circleOrientationHom h = 1 := by
  rw [mem_isotopyIdentitySubgroup_iff, exists_ambientIsotopy_circle_finalHomeomorph_iff]

/-- `isotopyIdentitySubgroup Circle` equals the kernel of `circleOrientationHom`. -/
theorem isotopyIdentitySubgroup_circle_eq_ker :
    isotopyIdentitySubgroup Circle = circleOrientationHom.ker := by
  ext h
  rw [mem_isotopyIdentitySubgroup_circle_iff, MonoidHom.mem_ker]

/-- Circle orientation character descended to `MappingClassGroup Circle`. -/
noncomputable def circleOrientationLiftHom : MappingClassGroup Circle →* ℤˣ :=
  QuotientGroup.lift (isotopyIdentitySubgroup Circle) circleOrientationHom
    isotopyIdentitySubgroup_circle_eq_ker.le

/-- Definitional unfolding of `circleOrientationLiftHom`. -/
theorem circleOrientationLiftHom_def :
    circleOrientationLiftHom =
      QuotientGroup.lift (isotopyIdentitySubgroup Circle) circleOrientationHom
        isotopyIdentitySubgroup_circle_eq_ker.le := by rfl

/-- Evaluation of `circleOrientationLiftHom` on `MappingClassGroup.mk h`. -/
@[simp, grind =]
theorem circleOrientationLiftHom_mk (h : Circle ≃ₜ Circle) :
    circleOrientationLiftHom (MappingClassGroup.mk h) = circleOrientationHom h := by
  rw [circleOrientationLiftHom_def, MappingClassGroup.mk_def]
  rfl

private lemma circleOrientationLiftHom_bijective :
    Function.Bijective circleOrientationLiftHom := by
  refine ⟨fun x y hxy ↦ ?_, fun u ↦ ?_⟩
  · obtain ⟨f, rfl⟩ := MappingClassGroup.mk_surjective Circle x
    obtain ⟨g, rfl⟩ := MappingClassGroup.mk_surjective Circle y
    rw [circleOrientationLiftHom_mk, circleOrientationLiftHom_mk] at hxy
    have hfg : circleOrientationHom (f * g⁻¹) = 1 := by simp [hxy]
    exact MappingClassGroup.mk_eq_mk_iff.mpr
      (exists_ambientIsotopy_circle_of_circleOrientationHom_eq_one (f * g⁻¹) hfg)
  · obtain ⟨h, rfl⟩ := circleOrientationHom_surjective u
    exact ⟨MappingClassGroup.mk h, circleOrientationLiftHom_mk h⟩

/-- Canonical group isomorphism $\overline{\varepsilon}_{S^1} \colon \mathrm{Mod}^\pm(S^1) \simeq^*
\mathbb{Z}^\times$ induced by `Homeomorph.circleOrientationHom`. -/
noncomputable def mappingClassGroupCircleMulEquiv :
    MappingClassGroup Circle ≃* ℤˣ :=
  MulEquiv.ofBijective circleOrientationLiftHom circleOrientationLiftHom_bijective

/-- Definitional unfolding of `mappingClassGroupCircleMulEquiv`. -/
theorem mappingClassGroupCircleMulEquiv_def (x : MappingClassGroup Circle) :
    mappingClassGroupCircleMulEquiv x = circleOrientationLiftHom x := by rfl

/-- Evaluation of `mappingClassGroupCircleMulEquiv` on `MappingClassGroup.mk h`. -/
@[simp, grind =]
theorem mappingClassGroupCircleMulEquiv_mk (h : Circle ≃ₜ Circle) :
    mappingClassGroupCircleMulEquiv (MappingClassGroup.mk h) = circleOrientationHom h :=
  circleOrientationLiftHom_mk h

/-- Evaluating `mappingClassGroupCircleMulEquiv` on `[Circle.conjHomeomorph]` yields `-1`. -/
theorem mappingClassGroupCircleMulEquiv_mk_conjHomeomorph :
    mappingClassGroupCircleMulEquiv (MappingClassGroup.mk Circle.conjHomeomorph) = -1 := by
  rw [mappingClassGroupCircleMulEquiv_mk, circleOrientationHom_conjHomeomorph]

/-- The inverse of `mappingClassGroupCircleMulEquiv` maps `1` to `1`. -/
@[simp, grind =]
theorem mappingClassGroupCircleMulEquiv_symm_one :
    mappingClassGroupCircleMulEquiv.symm 1 = 1 :=
  map_one mappingClassGroupCircleMulEquiv.symm

/-- `mappingClassGroupCircleMulEquiv.symm (-1)` is the class of `Circle.conjHomeomorph`. -/
@[simp, grind =]
theorem mappingClassGroupCircleMulEquiv_symm_neg_one :
    mappingClassGroupCircleMulEquiv.symm (-1) = MappingClassGroup.mk Circle.conjHomeomorph := by
  apply mappingClassGroupCircleMulEquiv.injective
  rw [MulEquiv.apply_symm_apply, mappingClassGroupCircleMulEquiv_mk_conjHomeomorph]

/-- Triviality of the oriented mapping class subgroup $\ker(\overline{\varepsilon}_{S^1})$. -/
@[simp]
theorem ker_mappingClassGroupCircleMulEquiv_eq_bot :
    (mappingClassGroupCircleMulEquiv : MappingClassGroup Circle →* ℤˣ).ker = ⊥ :=
  MonoidHom.ker_eq_bot_iff _ |>.mpr mappingClassGroupCircleMulEquiv.injective

/-- Subsingleton instance on `mappingClassGroupCircleMulEquiv.toMonoidHom.ker`. -/
instance instSubsingletonKerMappingClassGroupCircleMulEquiv :
    Subsingleton mappingClassGroupCircleMulEquiv.toMonoidHom.ker := by
  change Subsingleton (mappingClassGroupCircleMulEquiv : MappingClassGroup Circle →* ℤˣ).ker
  rw [ker_mappingClassGroupCircleMulEquiv_eq_bot]
  infer_instance

/-- Nontriviality of `MappingClassGroup Circle`, witnessed by `[Circle.conjHomeomorph] ≠ 1`. -/
instance instNontrivialMappingClassGroupCircle : Nontrivial (MappingClassGroup Circle) := by
  refine ⟨⟨MappingClassGroup.mk Circle.conjHomeomorph, 1, fun h ↦ ?_⟩⟩
  have h1 : (-1 : ℤˣ) = 1 := by
    rw [← mappingClassGroupCircleMulEquiv_mk_conjHomeomorph, h, map_one]
  exact absurd (congrArg Units.val h1) (by decide)

/-- `MappingClassGroup Circle` has cardinality `2`. -/
@[simp]
theorem natCard_mappingClassGroup_circle : Nat.card (MappingClassGroup Circle) = 2 := by
  rw [Nat.card_congr mappingClassGroupCircleMulEquiv.toEquiv, Nat.card_eq_fintype_card]
  decide

end UnitCircle

end Homeomorph

/-! ### 2. Annular Alexander Seam Lemma and Seam-Aligned Twist Subgroup -/

namespace TopologicalSpace

/-- The vertical cutting seam $\sigma_0 = \{[0]\} \times [0, 1]$ on `CompactAnnulus`. -/
def annulusSeam : _root_.Set CompactAnnulus :=
  {(0 : AddCircle (1 : ℝ))} ×ˢ _root_.Set.univ

/-- Definitional unfolding of `annulusSeam`. -/
theorem annulusSeam_def :
    annulusSeam = {(0 : AddCircle (1 : ℝ))} ×ˢ _root_.Set.univ := by rfl

/-- Membership criterion for `annulusSeam` on `CompactAnnulus`. -/
@[simp, grind =]
theorem mem_annulusSeam_iff {p : CompactAnnulus} :
    p ∈ annulusSeam ↔ p.1 = 0 := by simp [annulusSeam_def]

/-- Positive and negative membership witnesses for `annulusSeam` on `CompactAnnulus`. -/
theorem zero_mem_and_half_notMem_annulusSeam :
    ((0 : AddCircle (1 : ℝ)), (0 : _root_.Set.Icc (0 : ℝ) 1)) ∈ annulusSeam ∧
      ((((1 / 2 : ℝ) : AddCircle (1 : ℝ)), (0 : _root_.Set.Icc (0 : ℝ) 1)) ∉ annulusSeam) := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  refine ⟨by simp, fun h0 ↦ ?_⟩
  rw [mem_annulusSeam_iff, AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hn
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

end TopologicalSpace

namespace Homeomorph

section AnnulusSeam

open TopologicalSpace

private def annulusStripSet : _root_.Set (ℝ × ℝ) :=
  _root_.Set.univ ×ˢ _root_.Set.Icc (-1 : ℝ) 1

private theorem convex_annulusStripSet : Convex ℝ annulusStripSet :=
  convex_univ.prod (convex_Icc (-1 : ℝ) 1)

private noncomputable def annulusStripHomeoProd :
    annulusStripSet ≃ₜ ℝ × _root_.Set.Icc (0 : ℝ) 1 where
  toFun v := ((v.val.1 + 1) / 2, ⟨(v.val.2 +
      1) / 2, by linarith [v.property.2.1], by linarith [v.property.2.2]⟩)
  invFun p :=
    ⟨(2 * p.1 - 1, 2 * p.2.val -
        1), trivial, by linarith [p.2.property.1], by linarith [p.2.property.2]⟩
  left_inv v := Subtype.ext (Prod.ext (by ring) (by ring))
  right_inv p := Prod.ext (by ring) (Subtype.ext (by ring))
  continuous_toFun :=
    (((continuous_fst.comp continuous_subtypeVal).add continuous_const).div_const 2).prodMk
      (Continuous.subtype_mk
        (((continuous_snd.comp continuous_subtypeVal).add continuous_const).div_const 2) _)
  continuous_invFun :=
    Continuous.subtype_mk
      (((continuous_const.mul continuous_fst).sub continuous_const).prodMk
        ((continuous_const.mul (continuous_subtypeVal.comp continuous_snd)).sub
          continuous_const)) _

private noncomputable def annulusStripCover : C(annulusStripSet, CompactAnnulus) :=
  ⟨Prod.map (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) (@id (_root_.Set.Icc (0 : ℝ) 1)) ∘
      annulusStripHomeoProd,
    ((AddCircle.continuous_mk' (1 : ℝ)).prodMap continuous_id).comp
      annulusStripHomeoProd.continuous⟩

private theorem isCoveringMap_annulusStripCover : IsCoveringMap annulusStripCover :=
  ((AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap IsCoveringMap.id).comp_homeomorph
    annulusStripHomeoProd

private theorem eq_of_annulusStripCover_eq {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    {F F' : A → annulusStripSet} (hF : Continuous F) (hF' : Continuous F')
    (h : ∀ a, annulusStripCover (F a) = annulusStripCover (F' a)) {a₀ : A} (h₀ : F a₀ = F' a₀)
    (a : A) : F a = F' a :=
  congrFun (isCoveringMap_annulusStripCover.eq_of_comp_eq hF hF' (funext h) a₀ h₀) a

private def annulusStripOrigin : annulusStripSet := ⟨(-1, -1), trivial, le_rfl, by norm_num⟩

private theorem annulusStripCover_origin : annulusStripCover annulusStripOrigin = (0, 0) := by
  ext
  · change ((((-1 + 1) / 2 : ℝ)) : AddCircle (1 : ℝ)) = 0; norm_num
  · change (-1 + 1) / 2 = (0 : ℝ); norm_num

private theorem addCircle_half_add_one_eq_zero {x : ℝ} (hx : x = -1 ∨ x = 1) :
    ((((x + 1) / 2 : ℝ)) : AddCircle (1 : ℝ)) = 0 := by rcases hx with rfl | rfl <;> norm_num

private theorem addCircle_half_add_one_ne_zero {x : ℝ} (hx : |x| < 1) :
    ((((x + 1) / 2 : ℝ)) : AddCircle (1 : ℝ)) ≠ 0 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  intro h0
  rw [AddCircle.coe_eq_zero_iff] at h0
  obtain ⟨n, hn⟩ := h0
  rw [zsmul_eq_mul, mul_one] at hn
  obtain ⟨hx₁, hx₂⟩ := abs_lt.mp hx
  have hn0 : 0 < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
  have hn1 : n < 1 := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
  omega

private theorem exists_annulusStrip_lift (h : CompactAnnulus ≃ₜ CompactAnnulus)
    (h00 : h (0, 0) = (0, 0)) :
    ∃ G : C(annulusStripSet, annulusStripSet),
      G annulusStripOrigin = annulusStripOrigin ∧
        ∀ v, annulusStripCover (G v) = h (annulusStripCover v) := by
  obtain ⟨G, ⟨hG₀, hG⟩, -⟩ :=
    isCoveringMap_annulusStripCover.existsUnique_continuousMap_lifts_of_convex
      convex_annulusStripSet (h.toContinuousMap.comp annulusStripCover)
      annulusStripOrigin annulusStripOrigin (by simp [annulusStripCover_origin, h00])
  exact ⟨G, hG₀, fun v ↦ congrFun hG v⟩

private theorem annulusStrip_lift_apply_of_side {h : CompactAnnulus ≃ₜ CompactAnnulus}
    (hbd : ∀ p ∈ annulusBoundary ∪ annulusSeam, h p = p)
    {G : C(annulusStripSet, annulusStripSet)} (hG₀ : G annulusStripOrigin = annulusStripOrigin)
    (hG : ∀ v, annulusStripCover (G v) = h (annulusStripCover v)) {v : annulusStripSet}
    (hv : v.val.1 = -1 ∨ v.val.1 = 1 ∨ v.val.2 = -1 ∨ v.val.2 = 1) : G v = v := by
  have hhor {c : ℝ} (hc : c = -1 ∨ c = 1) (hc_mem : c ∈ _root_.Set.Icc (-1 : ℝ) 1) (x : ℝ) :
      annulusStripCover (G ⟨(x, c), trivial, hc_mem⟩) =
        annulusStripCover ⟨(x, c), trivial, hc_mem⟩ := by
    rw [hG]; refine hbd _ (Or.inl ((mem_annulusBoundary_iff _).mpr ?_))
    rcases hc with rfl | rfl
    · left; change (-1 + 1) / 2 = (0 : ℝ); norm_num
    · right; change (1 + 1) / 2 = (1 : ℝ); norm_num
  have hver {c : ℝ} (hc : c = -1 ∨ c = 1) (y : _root_.Set.Icc (-1 : ℝ) 1) :
      annulusStripCover (G ⟨(c, y.val), trivial, y.property⟩) =
        annulusStripCover ⟨(c, y.val), trivial, y.property⟩ := by
    rw [hG]; exact hbd _ (Or.inr (mem_annulusSeam_iff.mpr (addCircle_half_add_one_eq_zero hc)))
  have hm1 : (-1 : ℝ) ∈ _root_.Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hp1 : (1 : ℝ) ∈ _root_.Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  let horEmb (c : ℝ) (hc : c ∈ _root_.Set.Icc (-1 : ℝ) 1) : C(ℝ, annulusStripSet) :=
    ⟨fun x ↦ ⟨(x, c), trivial, hc⟩, Continuous.subtype_mk (continuous_id.prodMk continuous_const) _⟩
  let verEmb (c : ℝ) : C(_root_.Set.Icc (-1 : ℝ) 1, annulusStripSet) :=
    ⟨fun y ↦ ⟨(c, y.val), trivial, y.property⟩,
      Continuous.subtype_mk (continuous_const.prodMk continuous_subtypeVal) _⟩
  have hb (x : ℝ) : G (horEmb (-1) hm1 x) = horEmb (-1) hm1 x :=
    eq_of_annulusStripCover_eq (G.continuous.comp (horEmb (-1) hm1).continuous)
      (horEmb (-1) hm1).continuous (hhor (.inl rfl) hm1) (a₀ := -1) hG₀ x
  have : PreconnectedSpace (_root_.Set.Icc (-1 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hl (y : _root_.Set.Icc (-1 : ℝ) 1) : G (verEmb (-1) y) = verEmb (-1) y :=
    eq_of_annulusStripCover_eq (G.continuous.comp (verEmb (-1)).continuous)
      (verEmb (-1)).continuous (hver (.inl rfl)) (a₀ := ⟨-1, hm1⟩) hG₀ y
  have ht (x : ℝ) : G (horEmb 1 hp1 x) = horEmb 1 hp1 x :=
    eq_of_annulusStripCover_eq (G.continuous.comp (horEmb 1 hp1).continuous)
      (horEmb 1 hp1).continuous (hhor (.inr rfl) hp1) (a₀ := -1) (hl ⟨1, hp1⟩) x
  have hr (y : _root_.Set.Icc (-1 : ℝ) 1) : G (verEmb 1 y) = verEmb 1 y :=
    eq_of_annulusStripCover_eq (G.continuous.comp (verEmb 1).continuous)
      (verEmb 1).continuous (hver (.inr rfl)) (a₀ := ⟨-1, hm1⟩) (hb 1) y
  rcases hv with h1 | h1 | h2 | h2
  · rw [show v = verEmb (-1) ⟨v.val.2, v.property.2⟩ from Subtype.ext (Prod.ext h1 rfl)]; exact hl _
  · rw [show v = verEmb 1 ⟨v.val.2, v.property.2⟩ from Subtype.ext (Prod.ext h1 rfl)]; exact hr _
  · rw [show v = horEmb (-1) hm1 v.val.1 from Subtype.ext (Prod.ext rfl h2)]; exact hb _
  · rw [show v = horEmb 1 hp1 v.val.1 from Subtype.ext (Prod.ext rfl h2)]; exact ht _

private theorem annulusStrip_abs_lift_lt_one {h : CompactAnnulus ≃ₜ CompactAnnulus}
    (hbd : ∀ p ∈ annulusBoundary ∪ annulusSeam, h p = p)
    {G : C(annulusStripSet, annulusStripSet)} (hG₀ : G annulusStripOrigin = annulusStripOrigin)
    (hG : ∀ v, annulusStripCover (G v) = h (annulusStripCover v)) {v : annulusStripSet}
    (hv₁ : |v.val.1| < 1) (hv₂ : |v.val.2| < 1) : |(G v).val.1| < 1 ∧ |(G v).val.2| < 1 := by
  have hnotMem : ∀ w : annulusStripSet, |w.val.1| < 1 → |w.val.2| < 1 →
      ((G w).val.1 ≠ 1 ∧ (G w).val.1 ≠ -1) ∧ |(G w).val.2| < 1 := by
    intro w hw₁ hw₂
    have hw_off : annulusStripCover w ∉ annulusBoundary ∪ annulusSeam := by
      rintro (hA | hS)
      · rw [mem_annulusBoundary_iff] at hA; have h2 := abs_lt.mp hw₂
        rcases hA with h0 | h1
        · change (w.val.2 + 1) / 2 = 0 at h0; linarith
        · change (w.val.2 + 1) / 2 = 1 at h1; linarith
      · exact addCircle_half_add_one_ne_zero hw₁ (mem_annulusSeam_iff.mp hS)
    have hhw_off : h (annulusStripCover w) ∉ annulusBoundary ∪ annulusSeam := fun hmem ↦
      hw_off (h.injective (hbd _ hmem) ▸ hmem)
    rw [← hG] at hhw_off
    refine ⟨⟨fun he1 ↦ hhw_off (Or.inr (mem_annulusSeam_iff.mpr
        (addCircle_half_add_one_eq_zero (.inr he1)))),
      fun hem1 ↦ hhw_off (Or.inr (mem_annulusSeam_iff.mpr
        (addCircle_half_add_one_eq_zero (.inl hem1))))⟩, ?_⟩
    have hGw2 := (G w).property.2
    refine abs_lt.mpr ⟨lt_of_le_of_ne hGw2.1 fun heq ↦ hhw_off (Or.inl ?_),
      lt_of_le_of_ne hGw2.2 fun heq ↦ hhw_off (Or.inl ?_)⟩
    · rw [mem_annulusBoundary_iff]; left; change ((G w).val.2 + 1) / 2 = 0; linarith
    · rw [mem_annulusBoundary_iff]; right; change ((G w).val.2 + 1) / 2 = 1; linarith
  refine ⟨?_, (hnotMem v hv₁ hv₂).2⟩
  let clampStrip (q : ℝ × ℝ) : annulusStripSet :=
    ⟨(q.1, max (-1) (min q.2 1)), trivial, le_max_left _ _,
      max_le (by norm_num) (min_le_right _ _)⟩
  let f : ℝ × ℝ → ℝ := fun q ↦ (G (clampStrip q)).val.1
  have hf : Continuous f :=
    continuous_fst.comp (continuous_subtypeVal.comp (G.continuous.comp
      (Continuous.subtype_mk
        (continuous_fst.prodMk (continuous_const.max (continuous_snd.min continuous_const))) _)))
  let S : _root_.Set (ℝ × ℝ) := _root_.Set.Ioo (-1 : ℝ) 1 ×ˢ _root_.Set.Ico (-1 : ℝ) 1
  have hS : IsPreconnected S := isPreconnected_Ioo.prod isPreconnected_Ico
  have haS : ((0 : ℝ), (-1 : ℝ)) ∈ S := ⟨by norm_num, le_rfl, by norm_num⟩
  have hvS : v.val ∈ S := ⟨abs_lt.mp hv₁, (abs_lt.mp hv₂).1.le, (abs_lt.mp hv₂).2⟩
  have hfa : f (0, -1) = 0 := by
    have hcl : (clampStrip (0, -1)).val.2 = -1 := by simp [clampStrip]
    exact congrArg (fun z : annulusStripSet ↦ z.val.1)
      (annulusStrip_lift_apply_of_side hbd hG₀ hG (.inr (.inr (.inl hcl))))
  have hneS : ∀ q ∈ S, f q ≠ 1 ∧ f q ≠ -1 := by
    intro q hq
    have hcl : max (-1 : ℝ) (min q.2 1) = q.2 :=
      (congrArg (max (-1 : ℝ)) (min_eq_left hq.2.2.le)).trans (max_eq_right hq.2.1)
    change (G (clampStrip q)).val.1 ≠ 1 ∧ (G (clampStrip q)).val.1 ≠ -1
    rcases eq_or_lt_of_le hq.2.1 with hq2 | hq2
    · have hw_side : (clampStrip q).val.2 = -1 := by simp [clampStrip, ← hq2]
      rw [annulusStrip_lift_apply_of_side hbd hG₀ hG (.inr (.inr (.inl hw_side)))]
      exact ⟨hq.1.2.ne, hq.1.1.ne'⟩
    · exact (hnotMem (clampStrip q) (abs_lt.mpr hq.1)
        (by simp only [clampStrip, hcl]; exact abs_lt.mpr ⟨hq2, hq.2.2⟩)).1
  have hcl_v : clampStrip v.val = v :=
    Subtype.ext (Prod.ext rfl
      ((congrArg (max (-1 : ℝ)) (min_eq_left v.property.2.2)).trans (max_eq_right v.property.2.1)))
  rw [← congrArg (fun w : annulusStripSet ↦ (G w).val.1) hcl_v]
  refine abs_lt.mpr ⟨lt_of_not_ge fun hle ↦ ?_, lt_of_not_ge fun hle ↦ ?_⟩
  · obtain ⟨y, hy, hfy⟩ := hS.intermediate_value hvS haS hf.continuousOn ⟨hle, by linarith⟩
    exact (hneS y hy).2 hfy
  · obtain ⟨y, hy, hfy⟩ := hS.intermediate_value haS hvS hf.continuousOn ⟨by linarith, hle⟩
    exact (hneS y hy).1 hfy

private def ballToAnnulusStrip (x : closedBall (0 : ℝ × ℝ) 1) : annulusStripSet :=
  ⟨x.val, trivial, by
    have hx := mem_closedBall_zero_iff.mp x.property
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hx
    exact abs_le.mp hx.2⟩

private noncomputable def annulusBallCover : C(closedBall (0 : ℝ × ℝ) 1, CompactAnnulus) :=
  annulusStripCover.comp ⟨ballToAnnulusStrip, Continuous.subtype_mk continuous_subtypeVal _⟩

private theorem exists_homeomorph_closedBall_annulus {h : CompactAnnulus ≃ₜ CompactAnnulus}
    (hbd : ∀ p ∈ annulusBoundary ∪ annulusSeam, h p = p) :
    ∃ f : closedBall (0 : ℝ × ℝ) 1 ≃ₜ closedBall (0 : ℝ × ℝ) 1,
      (∀ x : closedBall (0 : ℝ × ℝ) 1, ‖(x : ℝ × ℝ)‖ = 1 → f x = x) ∧
        ∀ x, annulusBallCover (f x) = h (annulusBallCover x) := by
  have : PreconnectedSpace annulusStripSet :=
    Subtype.preconnectedSpace convex_annulusStripSet.isPreconnected
  have h00_mem : ((0 : AddCircle (1 : ℝ)), (0 : _root_.Set.Icc (0 : ℝ) 1)) ∈
      annulusBoundary ∪ annulusSeam := Or.inl ((mem_annulusBoundary_iff _).mpr (.inl rfl))
  have hbd_symm : ∀ p ∈ annulusBoundary ∪ annulusSeam, h.symm p = p :=
    fun p hp ↦ h.symm_apply_eq.mpr (hbd p hp).symm
  obtain ⟨G, hG₀, hG⟩ := exists_annulusStrip_lift h (hbd _ h00_mem)
  obtain ⟨G', hG'₀, hG'⟩ := exists_annulusStrip_lift h.symm (hbd_symm _ h00_mem)
  have hinv₁ (v : annulusStripSet) : G (G' v) = v :=
    eq_of_annulusStripCover_eq (F := fun v ↦ G (G' v)) (F' := id) (G.continuous.comp G'.continuous)
      continuous_id (fun v ↦ by rw [hG, hG', h.apply_symm_apply, id_eq])
      (a₀ := annulusStripOrigin) (by rw [hG'₀, hG₀, id_eq]) v
  have hinv₂ (v : annulusStripSet) : G' (G v) = v :=
    eq_of_annulusStripCover_eq (F := fun v ↦ G' (G v)) (F' := id) (G'.continuous.comp G.continuous)
      continuous_id (fun v ↦ by rw [hG', hG, h.symm_apply_apply, id_eq])
      (a₀ := annulusStripOrigin) (by rw [hG₀, hG'₀, id_eq]) v
  have hGs (v : annulusStripSet) (hv : ‖v.val‖ = 1) : G v = v := by
    apply annulusStrip_lift_apply_of_side hbd hG₀ hG
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hv
    rcases max_choice |v.val.1| |v.val.2| with hm | hm <;> rw [hm, abs_eq zero_le_one] at hv <;>
      rcases hv with hv | hv <;> simp [hv]
  have hGs' (v : annulusStripSet) (hv : ‖v.val‖ = 1) : G' v = v := by
    conv_lhs => rw [← hGs v hv]; exact hinv₂ v
  have hGb (v : annulusStripSet) (hv : ‖v.val‖ < 1) : ‖(G v).val‖ < 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hv ⊢
    exact annulusStrip_abs_lift_lt_one hbd hG₀ hG hv.1 hv.2
  have hG'b (v : annulusStripSet) (hv : ‖v.val‖ < 1) : ‖(G' v).val‖ < 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hv ⊢
    exact annulusStrip_abs_lift_lt_one hbd_symm hG'₀ hG' hv.1 hv.2
  have hmaps (g : C(annulusStripSet, annulusStripSet))
      (hgs : ∀ v : annulusStripSet, ‖v.val‖ = 1 → g v = v)
      (hgb : ∀ v : annulusStripSet, ‖v.val‖ < 1 → ‖(g v).val‖ < 1) (x : closedBall (0 : ℝ × ℝ) 1) :
      (g (ballToAnnulusStrip x)).val ∈ closedBall (0 : ℝ × ℝ) 1 := by
    rw [mem_closedBall_zero_iff]
    rcases (mem_closedBall_zero_iff.mp x.property).lt_or_eq with hx | hx
    · exact (hgb (ballToAnnulusStrip x) hx).le
    · rw [hgs (ballToAnnulusStrip x) hx]; exact hx.le
  let f : closedBall (0 : ℝ × ℝ) 1 ≃ₜ closedBall (0 : ℝ × ℝ) 1 :=
    { toFun := fun x ↦ ⟨(G (ballToAnnulusStrip x)).val, hmaps G hGs hGb x⟩
      invFun := fun x ↦ ⟨(G' (ballToAnnulusStrip x)).val, hmaps G' hGs' hG'b x⟩
      left_inv := fun x ↦ Subtype.ext <| by
        have hs : ballToAnnulusStrip ⟨(G (ballToAnnulusStrip x)).val, hmaps G hGs hGb x⟩ =
            G (ballToAnnulusStrip x) := Subtype.ext rfl
        change (G' (ballToAnnulusStrip ⟨(G
            (ballToAnnulusStrip x)).val, hmaps G hGs hGb x⟩)).val = x.val
        rw [hs, hinv₂]; rfl
      right_inv := fun x ↦ Subtype.ext <| by
        have hs : ballToAnnulusStrip ⟨(G' (ballToAnnulusStrip x)).val, hmaps G' hGs' hG'b x⟩ =
            G' (ballToAnnulusStrip x) := Subtype.ext rfl
        change (G (ballToAnnulusStrip ⟨(G'
            (ballToAnnulusStrip x)).val, hmaps G' hGs' hG'b x⟩)).val =
          x.val
        rw [hs, hinv₁]; rfl
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtypeVal.comp (G.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal _))) _
      continuous_invFun := Continuous.subtype_mk
        (continuous_subtypeVal.comp (G'.continuous.comp
          (Continuous.subtype_mk continuous_subtypeVal _))) _ }
  refine ⟨f, fun x hx ↦ ?_, fun x ↦ ?_⟩
  · apply Subtype.ext
    change (G (ballToAnnulusStrip x)).val = x.val
    exact congrArg Subtype.val (hGs (ballToAnnulusStrip x) hx)
  · have heq : ballToAnnulusStrip (f x) = G (ballToAnnulusStrip x) := Subtype.ext rfl
    change annulusStripCover (ballToAnnulusStrip (f x)) =
      h (annulusStripCover (ballToAnnulusStrip x))
    rw [heq, hG]

private theorem exists_mem_closedBall_annulusBallCover_eq (p : CompactAnnulus) :
    ∃ x : closedBall (0 : ℝ × ℝ) 1, annulusBallCover x = p := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let u := ((AddCircle.equivIco (1 : ℝ) 0) p.1).val
  have hu_mem : 0 ≤ u ∧ u < 1 :=
    ⟨((AddCircle.equivIco (1 : ℝ) 0) p.1).property.1,
      by linarith [((AddCircle.equivIco (1 : ℝ) 0) p.1).property.2]⟩
  have hu_coe : (u : AddCircle (1 : ℝ)) = p.1 :=
    (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply p.1
  let v : ℝ × ℝ := (2 * u - 1, 2 * p.2.val - 1)
  have hv_norm : ‖v‖ ≤ 1 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff]
    exact ⟨abs_le.mpr ⟨by linarith [hu_mem.1], by linarith [hu_mem.2]⟩,
      abs_le.mpr ⟨by linarith [p.2.property.1], by linarith [p.2.property.2]⟩⟩
  refine ⟨⟨v, mem_closedBall_zero_iff.mpr hv_norm⟩, ?_⟩
  ext
  · change ((((2 * u - 1 + 1) / 2 : ℝ)) : AddCircle (1 : ℝ)) = p.1
    rw [show (2 * u - 1 + 1) / 2 = u by ring, hu_coe]
  · change (2 * p.2.val - 1 + 1) / 2 = p.2.val; ring

private theorem norm_eq_one_of_annulusBallCover_eq {x y : closedBall (0 : ℝ × ℝ) 1}
    (hxy : annulusBallCover x = annulusBallCover y) (hne : x ≠ y) :
    ‖(x : ℝ × ℝ)‖ = 1 ∧ ‖(y : ℝ × ℝ)‖ = 1 := by
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  have hx := mem_closedBall_zero_iff.mp x.property; have hy := mem_closedBall_zero_iff.mp y.property
  have hx_abs : |x.val.1| ≤ 1 ∧ |x.val.2| ≤ 1 := by
    rwa [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hx
  have hy_abs : |y.val.1| ≤ 1 ∧ |y.val.2| ≤ 1 := by
    rwa [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at hy
  have h2 : (x.val.2 + 1) / 2 = (y.val.2 + 1) / 2 := congrArg (fun p : CompactAnnulus ↦ p.2.val) hxy
  have hx1y1 : x.val.1 ≠ y.val.1 := fun h1 ↦ hne (Subtype.ext (Prod.ext h1 (by linarith)))
  have h1 : ((((x.val.1 + 1) / 2 : ℝ)) : AddCircle (1 : ℝ)) = (((y.val.1 + 1) / 2 : ℝ)) :=
    congrArg Prod.fst hxy
  rw [← sub_eq_zero, ← QuotientAddGroup.mk_sub, AddCircle.coe_eq_zero_iff] at h1
  obtain ⟨m, hm⟩ := h1; rw [zsmul_eq_mul, mul_one] at hm
  have hm' : x.val.1 = y.val.1 + 2 * m := by linarith
  obtain ⟨hx1l, hx1r⟩ := abs_le.mp hx_abs.1; obtain ⟨hy1l, hy1r⟩ := abs_le.mp hy_abs.1
  have hm_le : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith)
  have hm_ge : -1 ≤ m := by exact_mod_cast (show (-1 : ℝ) ≤ m by linarith)
  have hm_ne : m ≠ 0 := by rintro rfl; exact hx1y1 (by linarith)
  have hnorm_of_fst {z : ℝ × ℝ} (hz : ‖z‖ ≤ 1) (hz1 : |z.1| = 1) : ‖z‖ = 1 := by
    refine le_antisymm hz ?_
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, hz1]; exact le_max_left _ _
  rcases (show m = -1 ∨ m = 1 by omega) with rfl | rfl
  · push_cast at hm'
    exact ⟨hnorm_of_fst hx (by rw [abs_eq zero_le_one]; right; linarith),
      hnorm_of_fst hy (by rw [abs_eq zero_le_one]; left; linarith)⟩
  · push_cast at hm'
    exact ⟨hnorm_of_fst hx (by rw [abs_eq zero_le_one]; left; linarith),
      hnorm_of_fst hy (by rw [abs_eq zero_le_one]; right; linarith)⟩

private theorem norm_eq_one_of_annulusBallCover_mem {x : closedBall (0 : ℝ × ℝ) 1}
    (hmem : annulusBallCover x ∈ annulusBoundary ∪ annulusSeam) : ‖(x : ℝ × ℝ)‖ = 1 := by
  have hx := mem_closedBall_zero_iff.mp x.property
  refine hx.antisymm (le_of_not_gt fun hlt ↦ ?_)
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_lt_iff] at hlt
  rcases hmem with hA | hS
  · rw [mem_annulusBoundary_iff] at hA; have h2 := abs_lt.mp hlt.2
    rcases hA with h0 | h1
    · change (x.val.2 + 1) / 2 = 0 at h0; linarith
    · change (x.val.2 + 1) / 2 = 1 at h1; linarith
  · exact addCircle_half_add_one_ne_zero hlt.1 (mem_annulusSeam_iff.mp hS)

private theorem annulusBallCover_apply_eq_iff
    {A : TauCeti.AmbientIsotopy (closedBall (0 : ℝ × ℝ) 1)}
    (hA : ∀ t (x : closedBall (0 : ℝ × ℝ) 1), ‖(x : ℝ × ℝ)‖ = 1 → A.toContinuousMap (t, x) = x)
    {t : I} {x y : closedBall (0 : ℝ × ℝ) 1} :
    annulusBallCover (A.toContinuousMap (t, x)) = annulusBallCover (A.toContinuousMap (t, y)) ↔
      annulusBallCover x = annulusBallCover y := by
  have hAs {z : closedBall (0 : ℝ × ℝ) 1} (hz : ‖(A.toContinuousMap (t, z) : ℝ × ℝ)‖ = 1) :
      ‖(z : ℝ × ℝ)‖ = 1 := by rwa [← (A.isHomeomorph_apply t).injective (hA t _ hz)]
  constructor
  · intro hxy
    by_cases hne : A.toContinuousMap (t, x) = A.toContinuousMap (t, y)
    · rw [(A.isHomeomorph_apply t).injective hne]
    · obtain ⟨hx, hy⟩ := norm_eq_one_of_annulusBallCover_eq hxy hne
      rwa [hA t x (hAs hx), hA t y (hAs hy)] at hxy
  · intro hxy
    by_cases hne : x = y
    · rw [hne]
    · obtain ⟨hx, hy⟩ := norm_eq_one_of_annulusBallCover_eq hxy hne
      rw [hA t x hx, hA t y hy, hxy]

/-- **Annular Alexander seam lemma (ambient isotopy form).** Every self-homeomorphism `h` of
`CompactAnnulus` fixing `annulusBoundary ∪ annulusSeam` pointwise is the time-`1` homeomorphism of
an ambient isotopy of `CompactAnnulus` fixing `annulusBoundary ∪ annulusSeam` at every time. -/
theorem exists_ambientIsotopy_compactAnnulus_seam (h : CompactAnnulus ≃ₜ CompactAnnulus)
    (hbd : ∀ p ∈ annulusBoundary ∪ annulusSeam, h p = p) :
    ∃ Φ : TauCeti.AmbientIsotopy CompactAnnulus,
      Φ.finalHomeomorph = h ∧
        ∀ t, ∀ p ∈ annulusBoundary ∪ annulusSeam, Φ.toContinuousMap (t, p) = p := by
  have : CompactSpace CompactAnnulus := compactSpace_compactAnnulus
  have : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  obtain ⟨f, hf, hfh⟩ := exists_homeomorph_closedBall_annulus hbd
  let A := f.alexanderIsotopyClosedBall hf
  have hA := f.alexanderIsotopyClosedBall_apply_of_norm_eq_one hf
  let B := closedBall (0 : ℝ × ℝ) 1
  let Q : C(I × B, I × CompactAnnulus) :=
    ⟨fun q ↦ (q.1, annulusBallCover q.2),
      continuous_fst.prodMk (annulusBallCover.continuous.comp continuous_snd)⟩
  have hQ : IsQuotientMap Q := .of_surjective_continuous
    (fun q ↦
      let ⟨x, hx⟩ := exists_mem_closedBall_annulusBallCover_eq q.2; ⟨(q.1, x), Prod.ext rfl hx⟩)
    Q.continuous
  let Ψ₀ : C(I × B, CompactAnnulus) :=
    ⟨fun q ↦ annulusBallCover (A.toContinuousMap q), annulusBallCover.continuous.comp A.continuous⟩
  have hΨ₀ : Function.FactorsThrough Ψ₀ Q := by
    rintro ⟨t, x⟩ ⟨t', y⟩ hxy; obtain ⟨rfl, hxy⟩ := Prod.mk.inj hxy
    exact (annulusBallCover_apply_eq_iff hA).mpr hxy
  let Ψ := hQ.lift Ψ₀ hΨ₀
  have hΨ (t : I) (x : B) :
      Ψ (t, annulusBallCover x) = annulusBallCover (A.toContinuousMap (t, x)) :=
    DFunLike.congr_fun (hQ.lift_comp Ψ₀ hΨ₀) (t, x)
  let Φ : TauCeti.AmbientIsotopy CompactAnnulus :=
    { toContinuousMap := Ψ
      isHomeomorph_total' := by
        refine isHomeomorph_iff_continuous_bijective.mpr
          ⟨continuous_fst.prodMk Ψ.continuous, ?_, ?_⟩
        · rintro ⟨t, w⟩ ⟨t', w'⟩ hww'; obtain ⟨rfl, hww'⟩ := Prod.mk.inj hww'
          obtain ⟨x, rfl⟩ := exists_mem_closedBall_annulusBallCover_eq w
          obtain ⟨y, rfl⟩ := exists_mem_closedBall_annulusBallCover_eq w'
          simp only [ContinuousMap.toFun_eq_coe, hΨ] at hww'
          exact Prod.ext rfl ((annulusBallCover_apply_eq_iff hA).mp hww')
        · rintro ⟨t, w⟩
          obtain ⟨y, rfl⟩ := exists_mem_closedBall_annulusBallCover_eq w
          obtain ⟨x, rfl⟩ := (A.isHomeomorph_apply t).surjective y
          refine ⟨(t, annulusBallCover x), Prod.ext rfl ?_⟩
          simp only [ContinuousMap.toFun_eq_coe, hΨ]
      map_zero_left' := fun w ↦ by
        obtain ⟨x, rfl⟩ := exists_mem_closedBall_annulusBallCover_eq w
        simp only [ContinuousMap.toFun_eq_coe, hΨ, TauCeti.AmbientIsotopy.map_zero_left] }
  refine ⟨Φ, Homeomorph.ext fun w ↦ ?_, fun t w hw ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_mem_closedBall_annulusBallCover_eq w
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change Ψ (1, annulusBallCover x) = h (annulusBallCover x)
    rw [hΨ, ← TauCeti.AmbientIsotopy.final_apply, alexanderIsotopyClosedBall_final, hfh]
  · obtain ⟨x, rfl⟩ := exists_mem_closedBall_annulusBallCover_eq w
    change Ψ (t, annulusBallCover x) = annulusBallCover x
    rw [hΨ, hA t x (norm_eq_one_of_annulusBallCover_mem hw)]

/-- Every `h` in `fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) (annulusBoundary ∪ annulusSeam)`
belongs to `relIsotopyIdentitySubgroup CompactAnnulus (annulusBoundary ∪ annulusSeam)`. -/
theorem mem_relIsotopyIdentitySubgroup_compactAnnulus_seam
    (h : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) (annulusBoundary ∪ annulusSeam)) :
    h ∈ relIsotopyIdentitySubgroup CompactAnnulus (annulusBoundary ∪ annulusSeam) := by
  rw [mem_relIsotopyIdentitySubgroup_iff, isRelIsotopic_one_left_iff_exists_ambientIsotopy]
  exact exists_ambientIsotopy_compactAnnulus_seam h.val ((mem_fixingSubgroup_iff _).mp h.property)

/-- Cutting `CompactAnnulus` along `annulusSeam` collapses `relIsotopyIdentitySubgroup` to `⊤`. -/
@[simp]
theorem relIsotopyIdentitySubgroup_compactAnnulus_seam_eq_top :
    relIsotopyIdentitySubgroup CompactAnnulus (annulusBoundary ∪ annulusSeam) = ⊤ :=
  eq_top_iff.mpr fun h _ ↦ mem_relIsotopyIdentitySubgroup_compactAnnulus_seam h

/-- Triviality $\mathrm{Mod}(\mathbb{A}, \partial\mathbb{A} \cup \sigma_0) = 1$. -/
instance instSubsingletonRelMappingClassGroupCompactAnnulusSeam :
    Subsingleton (RelMappingClassGroup CompactAnnulus (annulusBoundary ∪ annulusSeam)) :=
  QuotientGroup.subsingleton_iff.mpr relIsotopyIdentitySubgroup_compactAnnulus_seam_eq_top

end AnnulusSeam

end Homeomorph

namespace TopologicalSpace

/-- The *seam-aligned subgroup* $\mathrm{Homeo}_{\mathrm{seam}}(\mathbb{A}, \partial\mathbb{A}) \le
\mathrm{Homeo}(\mathbb{A}, \partial\mathbb{A})$, defined as the preimage of `annulusTwistHom.range`
under `Homeomorph.RelMappingClassGroup.mk` and characterized geometrically in
`TopologicalSpace.mem_seamAlignedSubgroup_iff`. -/
noncomputable def seamAlignedSubgroup :
    Subgroup (fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary) :=
  annulusTwistHom.range.comap Homeomorph.RelMappingClassGroup.mk

/-- Definitional unfolding of `seamAlignedSubgroup`. -/
theorem seamAlignedSubgroup_def :
    seamAlignedSubgroup = annulusTwistHom.range.comap Homeomorph.RelMappingClassGroup.mk := by rfl

/-- Geometric characterization of `seamAlignedSubgroup`: a boundary-fixing self-homeomorphism `h`
of `CompactAnnulus` maps into `annulusTwistHom.range` if and only if `h` is isotopic rel
`annulusBoundary` to some `h'` agreeing on `{0} × [0, 1]` with `annulusTwistHomeo k`. -/
@[grind =]
theorem mem_seamAlignedSubgroup_iff
    {h : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary} :
    h ∈ seamAlignedSubgroup ↔
      ∃ (h' : CompactAnnulus ≃ₜ CompactAnnulus) (k : ℤ),
        Homeomorph.IsRelIsotopic annulusBoundary (h : CompactAnnulus ≃ₜ CompactAnnulus) h' ∧
          ∀ s : _root_.Set.Icc (0 : ℝ) 1, h' (0, s) = annulusTwistHomeo k (0, s) := by
  rw [seamAlignedSubgroup_def, Subgroup.mem_comap, MonoidHom.mem_range]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨annulusTwistHomeo (Multiplicative.toAdd g), Multiplicative.toAdd g, ?_, fun _ ↦ rfl⟩
    rw [annulusTwistHom_apply, Homeomorph.RelMappingClassGroup.mk_eq_mk_iff] at hg; exact hg.symm
  · rintro ⟨h', k, hrel, hseam⟩
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    have hh'_mem : h' ∈ fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary :=
      hrel.right_mem_fixingSubgroup
    have hrel_mk : Homeomorph.RelMappingClassGroup.mk h =
        Homeomorph.RelMappingClassGroup.mk ⟨h', hh'_mem⟩ :=
      Homeomorph.RelMappingClassGroup.mk_eq_mk_iff.mpr hrel
    rw [hrel_mk, annulusTwistHom_ofAdd]
    let d : CompactAnnulus ≃ₜ CompactAnnulus := annulusTwistHomeo (-k) * h'
    have hd_mem :
        d ∈ fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) (annulusBoundary ∪ annulusSeam) := by
      rw [mem_fixingSubgroup_iff]; rintro p (hpA | hpS)
      · have h1 : h' p = p := (mem_fixingSubgroup_iff _).mp hh'_mem p hpA
        have h2 : annulusTwistHomeo (-k) p = p :=
          (mem_fixingSubgroup_iff _).mp (annulusTwistHomeo_mem_fixingSubgroup (-k)) p hpA
        change annulusTwistHomeo (-k) (h' p) = p; rw [h1, h2]
      · rw [show p = (0, p.2) from Prod.ext (mem_annulusSeam_iff.mp hpS) rfl]
        change annulusTwistHomeo (-k) (h' (0, p.2)) = (0, p.2); rw [hseam p.2]
        change (annulusTwistHomeo (-k) * annulusTwistHomeo k) (0, p.2) = (0, p.2)
        rw [← annulusTwistHomeo_add, neg_add_cancel, annulusTwistHomeo_zero]; rfl
    have hd_rel : Homeomorph.IsRelIsotopic (annulusBoundary ∪ annulusSeam) 1 d :=
      Homeomorph.mem_relIsotopyIdentitySubgroup_iff.mp
        (Homeomorph.mem_relIsotopyIdentitySubgroup_compactAnnulus_seam ⟨d, hd_mem⟩)
    have hd_bd : Homeomorph.IsRelIsotopic annulusBoundary 1 d := by
      obtain ⟨Φ, hfst, hfix, h0, h1⟩ := hd_rel
      exact ⟨Φ, hfst, fun t a ha ↦ hfix t a (Or.inl ha), h0, h1⟩
    let dSub : fixingSubgroup (CompactAnnulus ≃ₜ CompactAnnulus) annulusBoundary :=
      ⟨d, fixingSubgroup_antitone _ _ _root_.Set.subset_union_left hd_mem⟩
    have hd_mk : Homeomorph.RelMappingClassGroup.mk dSub = 1 :=
      Homeomorph.RelMappingClassGroup.mk_eq_one_iff.mpr hd_bd
    have hmul_eq : annulusTwist k * dSub = ⟨h', hh'_mem⟩ := by
      apply Subtype.ext; change annulusTwistHomeo k * (annulusTwistHomeo (-k) * h') = h'
      rw [← mul_assoc, ← annulusTwistHomeo_add, add_neg_cancel, annulusTwistHomeo_zero, one_mul]
    rw [← hmul_eq, map_mul, hd_mk, mul_one]

/-- Every power Dehn twist `annulusTwist k` belongs to `seamAlignedSubgroup`. -/
theorem annulusTwist_mem_seamAlignedSubgroup (k : ℤ) :
    annulusTwist k ∈ seamAlignedSubgroup := by
  rw [seamAlignedSubgroup_def, Subgroup.mem_comap]
  exact ⟨Multiplicative.ofAdd k, annulusTwistHom_ofAdd k⟩

/-- The image of `seamAlignedSubgroup` in `RelMappingClassGroup CompactAnnulus annulusBoundary`
equals `annulusTwistHom.range`. -/
@[simp]
theorem map_mk_seamAlignedSubgroup :
    seamAlignedSubgroup.map Homeomorph.RelMappingClassGroup.mk = annulusTwistHom.range := by
  rw [seamAlignedSubgroup_def]
  exact Subgroup.map_comap_eq_self_of_surjective
    (Homeomorph.RelMappingClassGroup.mk_surjective annulusBoundary) _

/-- Group isomorphism identifying the mapping-class image of `seamAlignedSubgroup` with
`Multiplicative ℤ` via `annulusTwistHom`. -/
noncomputable def seamAlignedRangeMulEquivInt :
    (seamAlignedSubgroup.map Homeomorph.RelMappingClassGroup.mk) ≃* Multiplicative ℤ :=
  (MulEquiv.subgroupCongr map_mk_seamAlignedSubgroup).trans
    (MulEquiv.ofBijective annulusTwistHom.rangeRestrict
      ⟨fun _ _ h ↦ annulusTwistHom_injective (congrArg Subtype.val h),
        annulusTwistHom.rangeRestrict_surjective⟩).symm

/-- Underlying relative mapping class of `seamAlignedRangeMulEquivInt.symm g`. -/
@[simp]
theorem seamAlignedRangeMulEquivInt_symm_apply_coe (g : Multiplicative ℤ) :
    ((seamAlignedRangeMulEquivInt.symm g :
        seamAlignedSubgroup.map Homeomorph.RelMappingClassGroup.mk) :
        Homeomorph.RelMappingClassGroup CompactAnnulus annulusBoundary) =
      annulusTwistHom g := by rfl

end TopologicalSpace
